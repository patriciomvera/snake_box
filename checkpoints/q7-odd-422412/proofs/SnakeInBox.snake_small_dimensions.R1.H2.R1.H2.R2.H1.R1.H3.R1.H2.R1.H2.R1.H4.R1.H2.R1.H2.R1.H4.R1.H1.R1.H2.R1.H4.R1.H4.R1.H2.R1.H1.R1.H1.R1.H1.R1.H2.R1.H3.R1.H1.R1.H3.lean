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
private def s2076594 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7315529805) (lf 141838208024582) (lf 141838208024582)) (node (lf 121506840682651) (lf 63229100089443) (lf 121506840682651) (lf 121506840682651)) (node (lf 1433647) (lf 66528306159701) (lf 1433647) (lf 1433647)) (node (lf 32989308665898) (lf 100065222246416) (lf 32989308665898) (lf 32989308665898))) (node (node (lf 112709673787531) (lf 114912656949392) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362346521) (lf 13282196226605859799080) (lf 4362346521) (lf 4362346521)) (node (lf 106114751783057) (lf 66528238829624) (lf 106114751783057) (lf 106114751783057)) (node (lf 68723839311901) (lf 1277980) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12013756563) (lf 5906251846) (lf 12013756563) (lf 12013756563)) (node (lf 127005875364007) (lf 68727060930637) (lf 127005875364007) (lf 127005875364007)) (node (lf 133053390676114) (lf 139104597278908) (lf 133053390676114) (lf 133053390676114)) (node (lf 35738154893360) (lf 131953878499386) (lf 35738154893360) (lf 35738154893360))) (node (node (lf 84122774184073) (lf 6241820701) (lf 84122774184073) (lf 84122774184073)) (node (lf 15772016811) (lf 132506789224625) (lf 15772016811) (lf 15772016811)) (node (lf 35737953558569) (lf 3342667) (lf 35737953558569) (lf 35737953558569)) (node (lf 598087) (lf 131957099724906) (lf 598087) (lf 598087)))) (node (node (node (lf 9799024774) (lf 14832771277) (lf 9799024774) (lf 9799024774)) (node (lf 8117288054694580748428) (lf 16242262243) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11812593834) (lf 13724936101522781667380) (lf 11812593834) (lf 11812593834)) (node (lf 103916399648923) (lf 136349106503696) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 385041) (lf 14228807826) (lf 385041) (lf 385041)) (node (lf 10805780625) (lf 131957033582792) (lf 10805780625) (lf 10805780625)) (node (lf 16174686353) (lf 136905574121656) (lf 16174686353) (lf 16174686353)) (node (lf 12685107357) (lf 136349911810076) (lf 12685107357) (lf 12685107357))) (node (node (lf 116558702747794) (lf 729173) (lf 116558702747794) (lf 116558702747794)) (node (lf 126455515504774) (lf 16175177963) (lf 126455515504774) (lf 126455515504774)) (node (lf 31339772796967) (lf 3350935) (lf 31339772796967) (lf 31339772796967)) (node (lf 106115557171377) (lf 131954281152576) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 7969714099905612644488) (lf 12839492372788570325020) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 129205167022219) (lf 132506722107568) (lf 129205167022219) (lf 129205167022219)) (node (lf 66524816023605) (lf 3318163) (lf 66524816023605) (lf 66524816023605)) (node (lf 14027399367) (lf 136355548954736) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13356032135) (lf 1712209) (lf 13356032135) (lf 13356032135)) (node (lf 1319067) (lf 128108608643239) (lf 1319067) (lf 1319067)) (node (lf 35737416622121) (lf 139104933028053) (lf 35737416622121) (lf 35737416622121)) (node (lf 103366643761306) (lf 105563317338136) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 936836693155217544) (lf 14832804051) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 106113677893785) (lf 130307900334251) (lf 106113677893785) (lf 106113677893785)) (node (lf 32439284424723) (lf 68727329235005) (lf 32439284424723) (lf 32439284424723)) (node (lf 139101174472861) (lf 131953073193006) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 3691175943) (lf 8120901657) (lf 3691175943) (lf 3691175943)) (node (lf 7046832169) (lf 139104396091597) (lf 7046832169) (lf 7046832169)) (node (lf 30239925518358) (lf 3309861) (lf 30239925518358) (lf 30239925518358)) (node (lf 106115490054304) (lf 1917034) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 1269787) (lf 6241853521) (lf 1269787) (lf 1269787)) (node (lf 1941675) (lf 63779392602162) (lf 1941675) (lf 1941675)) (node (lf 136902151184567) (lf 3309941) (lf 136902151184567) (lf 136902151184567)) (lf 15638077641))) (node (node (node (lf 11476885643) (lf 663569) (lf 11476885643) (lf 11476885643)) (node (lf 2214830105) (lf 1908841) (lf 2214830105) (lf 2214830105)) (node (lf 62126769446929) (lf 138555110105300) (lf 62126769446929) (lf 62126769446929)) (node (lf 35738222026781) (lf 138548666662936) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10134659219) (lf 14564368533) (lf 10134659219) (lf 10134659219)) (node (lf 30239724216359) (lf 129207784521898) (lf 30239724216359) (lf 30239724216359)) (node (lf 133602945163411) (lf 68726725247036) (lf 133602945163411) (lf 133602945163411)) (node (lf 35738222010417) (lf 136351656640566) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 100615582834823) (lf 136903761928345) (lf 100615582834823) (lf 100615582834823)) (node (lf 58827831894059) (lf 62129454063665) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167352037526) (lf 3178821) (lf 101167352037526) (lf 101167352037526)) (node (lf 1679561) (lf 2064508) (lf 1679561) (lf 1679561))) (node (node (lf 102814874558603) (lf 6174736416) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548429) (lf 134156727763122) (lf 1548429) (lf 1548429)) (node (lf 136352328261814) (lf 3219847) (lf 136352328261814) (lf 136352328261814)) (lf 13691871370)))) (node (node (node (node (lf 1138823) (lf 14027432139) (lf 1138823) (lf 1138823)) (node (lf 121506572230805) (lf 133606435250403) (lf 121506572230805) (lf 121506572230805)) (node (lf 26941189349415) (lf 68727597867093) (lf 26941189349415) (lf 26941189349415)) (node (lf 32989308665882) (lf 105562780467216) (lf 32989308665882) (lf 32989308665882))) (node (node (lf 10537246859) (lf 1728595) (lf 10537246859) (lf 10537246859)) (node (lf 4362346513) (lf 136905372803303) (lf 4362346513) (lf 4362346513)) (node (lf 132503030849681) (lf 66527433523256) (lf 132503030849681) (lf 132503030849681)) (node (lf 12953559227) (lf 126454307012636) (lf 12953559227) (lf 12953559227))) (node (node (lf 14161240211) (lf 5906251798) (lf 14161240211) (lf 14161240211)) (node (lf 127005338427527) (lf 1639371844329750604) (lf 127005338427527) (lf 127005338427527)) (node (lf 3825639475) (lf 139104060407996) (lf 3825639475) (lf 3825639475)) (node (lf 35738154893344) (lf 138550948364346) (lf 35738154893344) (lf 35738154893344))) (node (node (lf 119307817394327) (lf 8389369933) (lf 119307817394327) (lf 119307817394327)) (node (lf 15772115115) (lf 132506990739664) (lf 15772115115) (lf 15772115115)) (node (lf 35737953558553) (lf 3162451) (lf 35737953558553) (lf 35737953558553)) (node (lf 843847) (lf 136355146301546) (lf 843847) (lf 843847)))) (node (node (node (lf 1105927) (lf 15906513101) (lf 1105927) (lf 1105927)) (node (lf 8117414157133615939732) (lf 57181517660230) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11812593830) (lf 139104933028083) (lf 11812593830) (lf 11812593830)) (node (lf 102816351084699) (lf 138548129792016) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 385035) (lf 7852499029) (lf 385035) (lf 385035)) (node (lf 12953329817) (lf 136355080093896) (lf 12953329817) (lf 12953329817)) (node (lf 132504104607889) (lf 136905573990584) (lf 132504104607889) (lf 132504104607889)) (node (lf 16980091067) (lf 138548935098396) (lf 16980091067) (lf 16980091067))) (node (node (lf 1237015) (lf 729161) (lf 1237015) (lf 1237015)) (node (lf 126456052375686) (lf 139104127639757) (lf 126456052375686) (lf 126456052375686)) (node (lf 30790016974886) (lf 3178789) (lf 30790016974886) (lf 30790016974886)) (node (lf 106115557171361) (lf 136352327729216) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 7969822190145161576596) (lf 139103053717661) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450155) (lf 1990771) (lf 1450155) (lf 1450155)) (node (lf 66524816023577) (lf 3211625) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270279) (lf 138554572243056) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 84122371432583) (lf 663629) (lf 84122371432583) (lf 84122371432583)) (node (lf 1269911) (lf 127558852821190) (lf 1269911) (lf 1269911)) (node (lf 35737416622097) (lf 138555110105330) (lf 35737416622097) (lf 35737416622097)) (node (lf 102816283967642) (lf 1245208) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 936845490254913676) (lf 16443416787) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 106113677893777) (lf 129758144512202) (lf 106113677893777) (lf 106113677893777)) (node (lf 63225878470707) (lf 68727262249052) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980091037) (lf 105565330604086) (lf 16980091037) (lf 16980091037))) (node (node (lf 10268893331) (lf 8120901705) (lf 10268893331) (lf 10268893331)) (node (lf 7046897705) (lf 16980517101) (lf 7046897705) (lf 7046897705)) (node (lf 101717107957927) (lf 3326245) (lf 101717107957927) (lf 101717107957927)) (node (lf 106115489988768) (lf 1966192) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 10537361555) (lf 6241853473) (lf 10537361555) (lf 10537361555)) (node (lf 1548465) (lf 134706483716275) (lf 1548465) (lf 1548465)) (node (lf 136901614297241) (lf 3342709) (lf 136901614297241) (lf 136901614297241)) (lf 15638143177))) (node (node (node (lf 13624500363) (lf 132505178579089) (lf 13624500363) (lf 13624500363)) (node (lf 2214830097) (lf 66528037642343) (lf 2214830097) (lf 2214830097)) (node (lf 12953460911) (lf 2039929) (lf 12953460911) (lf 12953460911)) (node (lf 68723839311931) (lf 100066027552796) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10403094675) (lf 16443482325) (lf 10403094675) (lf 10403094675)) (node (lf 56628540153895) (lf 1941613) (lf 56628540153895) (lf 56628540153895)) (node (lf 133603213598867) (lf 139104664527037) (lf 133603213598867) (lf 133603213598867)) (node (lf 35738222010401) (lf 138550679928886) (lf 35738222010401) (lf 35738222010401))) (node (node (lf 12282159251) (lf 119311240331416) (lf 12282159251) (lf 12282159251)) (node (lf 58827026554891) (lf 62129655382064) (lf 58827026554891) (lf 58827026554891)) (node (lf 100617260679318) (lf 3227973) (lf 100617260679318) (lf 100617260679318)) (node (lf 1745097) (lf 131956831289446) (lf 1745097) (lf 1745097))) (node (node (lf 12550627475) (lf 6174670880) (lf 12550627475) (lf 12550627475)) (node (lf 1941693) (lf 133605831098546) (lf 1941693) (lf 1941693)) (node (lf 136351858475160) (lf 83572547584016) (lf 136351858475160) (lf 136351858475160)) (lf 1679437)))) (node (node (node (node (lf 1204359) (lf 14832738507) (lf 1204359) (lf 1204359)) (node (lf 121506572230797) (lf 15705358563) (lf 121506572230797) (lf 121506572230797)) (node (lf 26391433527334) (lf 68727597867061) (lf 26391433527334) (lf 26391433527334)) (node (lf 32989308600346) (lf 1179664) (lf 32989308600346) (lf 32989308600346))) (node (node (lf 10537279629) (lf 7718215763) (lf 10537279629) (lf 10537279629)) (node (lf 10805813401) (lf 136904835915977) (lf 10805813401) (lf 10805813401)) (node (lf 12953460881) (lf 136905641238713) (lf 12953460881) (lf 12953460881)) (node (lf 106115557187741) (lf 128653330300956) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 14161436819) (lf 5906153494) (lf 14161436819) (lf 14161436819)) (node (lf 127005875298439) (lf 139104396091627) (lf 127005875298439) (lf 127005875298439)) (node (lf 7852204085) (lf 3162371) (lf 7852204085) (lf 7852204085)) (node (lf 35738154827808) (lf 1572928) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 119307280507017) (lf 6241755165) (lf 119307280507017) (lf 119307280507017)) (node (lf 129205167055019) (lf 132506990739632) (lf 129205167055019) (lf 129205167055019)) (node (lf 66524816023607) (lf 3293523) (lf 66524816023607) (lf 66524816023607)) (node (lf 13423403142) (lf 138554169589866) (lf 13423403142) (lf 13423403142)))) (node (node (node (lf 11208302727) (lf 15906611405) (lf 11208302727) (lf 11208302727)) (node (lf 8117414157133615939724) (lf 57181517430822) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11745444006) (lf 136905641320661) (lf 11745444006) (lf 11745444006)) (node (lf 103366643826858) (lf 85772107743256) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 385031) (lf 7852433429) (lf 385031) (lf 385031)) (node (lf 12953329809) (lf 136355549880520) (lf 12953329809) (lf 12953329809)) (node (lf 1466419) (lf 136904768684216) (lf 1466419) (lf 1466419)) (node (lf 12953559197) (lf 105564793733166) (lf 12953559197) (lf 12953559197))) (node (node (lf 3691192343) (lf 991321) (lf 3691192343) (lf 3691192343)) (node (lf 3825541159) (lf 16980484331) (lf 3825541159) (lf 3825541159)) (node (lf 30790016974870) (lf 3195173) (lf 30790016974870) (lf 30790016974870)) (node (lf 106115288670369) (lf 138551351017536) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 7969822190145161576584) (lf 139103053652125) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548459) (lf 64329148424243) (lf 1548459) (lf 1548459)) (node (lf 94300641405253634983526424) (lf 3309929) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15638012103) (lf 136355683172466) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 110511187435657) (lf 663625) (lf 110511187435657) (lf 110511187435657)) (node (lf 10738679958) (lf 127558852821158) (lf 10738679958) (lf 10738679958)) (node (lf 62126769446959) (lf 136355885498580) (lf 62126769446959) (lf 62126769446959)) (node (lf 1548349) (lf 131951596797976) (lf 1548349) (lf 1548349))) (node (node (lf 5570224147) (lf 14832836821) (lf 5570224147) (lf 5570224147)) (node (lf 19596214312) (lf 129758144512170) (lf 19596214312) (lf 19596214312)) (node (lf 11289920813158069854226) (lf 68727262249020) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1135012671898730652) (lf 1490998) (lf 1135012671898730652) (lf 1135012671898730652))) (node (node (lf 10268893319) (lf 8120901657) (lf 10268893319) (lf 10268893319)) (node (lf 1400875) (lf 16175177933) (lf 1400875) (lf 1400875)) (node (lf 101167352135846) (lf 3162419) (lf 101167352135846) (lf 101167352135846)) (node (lf 106115221553312) (lf 1982578) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 10537361547) (lf 6241787937) (lf 10537361547) (lf 10537361547)) (node (lf 1450125) (lf 134156727894226) (lf 1450125) (lf 1450125)) (node (lf 136902151184537) (lf 3252619) (lf 136902151184537) (lf 136902151184537)) (lf 1486246156249423882))) (node (node (node (lf 909820593553113227) (lf 132505178546321) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 4362346525) (lf 13282160193960348811304) (lf 4362346525) (lf 4362346525)) (node (lf 11879702673) (lf 66528305946681) (lf 11879702673) (lf 11879702673)) (node (lf 68723570860061) (lf 102265050841116) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 12013707411) (lf 16443416725) (lf 12013707411) (lf 12013707411)) (node (lf 56628540203047) (lf 68727060930667) (lf 56628540203047) (lf 56628540203047)) (node (lf 102266796662930) (lf 139104597410012) (lf 102266796662930) (lf 102266796662930)) (node (lf 35738221944865) (lf 105565599039546) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 12282159239) (lf 1810525) (lf 12282159239) (lf 12282159239)) (node (lf 12550791339) (lf 62129386946608) (lf 12550791339) (lf 12550791339)) (node (lf 1515577) (lf 3293509) (lf 1515577) (lf 1515577)) (node (lf 1745101) (lf 133056342933606) (lf 1745101) (lf 1745101))) (node (node (lf 12550627467) (lf 5906235424) (lf 12550627467) (lf 12550627467)) (node (lf 1941645) (lf 2007157) (lf 1941645) (lf 1941645)) (node (lf 1531963) (lf 85771570872336) (lf 1531963) (lf 1531963)) (lf 6241755211)))) (node (node (node (node (lf 1204363) (lf 15906480331) (lf 1204363) (lf 1204363)) (node (lf 6936696433977169445004) (lf 16242229475) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96768768688294) (lf 13724918087124272185396) (lf 96768768688294) (lf 96768768688294)) (node (lf 32438948806682) (lf 131951059927056) (lf 32438948806682) (lf 32438948806682))) (node (node (lf 13758603405) (lf 1522279351851835410) (lf 13758603405) (lf 13758603405)) (node (lf 12953329821) (lf 136905372803273) (lf 12953329821) (lf 12953329821)) (node (lf 16174817457) (lf 136905574121688) (lf 16174817457) (lf 16174817457)) (node (lf 139101174472891) (lf 131951865233436) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 117108525703317) (lf 1777753) (lf 117108525703317) (lf 117108525703317)) (node (lf 100067236438150) (lf 132507057873101) (lf 100067236438150) (lf 100067236438150)) (node (lf 7852236853) (lf 3293443) (lf 7852236853) (lf 7852236853)) (node (lf 35737886392352) (lf 126456722931776) (lf 35737886392352) (lf 35737886392352))) (node (node (lf 6789122479188201341064) (lf 8389369885) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129204361715851) (lf 132506990543024) (lf 129204361715851) (lf 129204361715851)) (node (lf 66524279136281) (lf 3244381) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973352521) (lf 133057014022256) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 11208417415) (lf 5369315398) (lf 11208417415) (lf 11208417415)) (node (lf 8117414157133615890572) (lf 56631426072614) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1450033) (lf 139104664576213) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 100065759117336) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 792721505079361672) (lf 14564368595) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 88521223381137) (lf 59380809351210) (lf 88521223381137) (lf 88521223381137)) (node (lf 32439284441139) (lf 2072701) (lf 32439284441139) (lf 32439284441139)) (node (lf 16980123837) (lf 1425454) (lf 16980123837) (lf 16980123837))) (node (node (lf 3691175955) (lf 729113) (lf 3691175955) (lf 3691175955)) (node (lf 7046766631) (lf 15906726093) (lf 7046766631) (lf 7046766631)) (node (lf 30790016876566) (lf 3227941) (lf 30790016876566) (lf 30790016876566)) (node (lf 106115490054320) (lf 1884262) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 7969822190145161560200) (lf 121510263619740) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1400973) (lf 63779392733234) (lf 1400973) (lf 1400973)) (node (lf 106115288719513) (lf 3244397) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564335817) (lf 138555109113976) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 614411) (lf 925777) (lf 614411) (lf 614411)) (node (lf 1318945) (lf 127008761233574) (lf 1318945) (lf 1318945)) (node (lf 62125695688721) (lf 138554908754132) (lf 62125695688721) (lf 62125695688721)) (node (lf 35738222026805) (lf 136349643374616) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 3422773267) (lf 16443449557) (lf 3422773267) (lf 3422773267)) (node (lf 1368103) (lf 129758144315562) (lf 1368103) (lf 1368103)) (node (lf 133603213631667) (lf 68727262117948) (lf 133603213631667) (lf 133603213631667)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121))) (node (node (lf 12282175639) (lf 136903762026649) (lf 12282175639) (lf 12282175639)) (node (lf 32438747488267) (lf 16980484301) (lf 32438747488267) (lf 32438747488267)) (node (lf 101167352135830) (lf 3309881) (lf 101167352135830) (lf 101167352135830)) (node (lf 178126521466952) (lf 2031736) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 12550643867) (lf 6174736464) (lf 12550643867) (lf 12550643867)) (node (lf 1941681) (lf 134156727894194) (lf 1941681) (lf 1941681)) (node (lf 105565532897432) (lf 3187075) (lf 105565532897432) (lf 105565532897432)) (lf 15705145547))) (node (node (node (lf 86321394720907) (lf 131955422757064) (lf 86321394720907) (lf 86321394720907)) (node (lf 2214797329) (lf 13282196222757367775272) (lf 2214797329) (lf 2214797329)) (node (lf 16174686383) (lf 66528238960728) (lf 16174686383) (lf 16174686383)) (node (lf 68723839311925) (lf 105563585773596) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 14161191059) (lf 5973368855) (lf 14161191059) (lf 14161191059)) (node (lf 100617059360903) (lf 68726792478797) (lf 100617059360903) (lf 100617059360903)) (node (lf 133053122240658) (lf 139104597409980) (lf 133053122240658) (lf 133053122240658)) (node (lf 35737953509409) (lf 1523770) (lf 35737953509409) (lf 35737953509409))) (node (node (lf 1253401) (lf 8389369941) (lf 1253401) (lf 1253401)) (node (lf 11745452171) (lf 132507057856721) (lf 11745452171) (lf 11745452171)) (node (lf 35737953558581) (lf 3342661) (lf 35737953558581) (lf 35737953558581)) (node (lf 14228750536) (lf 138553901154406) (lf 14228750536) (lf 14228750536))) (node (node (lf 3394471143134332141588) (lf 1859683) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 1062952877965000844) (lf 68727597867123) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 33539064487979) (lf 95667175669776) (lf 33539064487979) (lf 33539064487979)) (lf 6241787981)))))
set_option maxRecDepth 65536 in
private def p2076594 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45e08b81190759 0x45c1bf81150705 0xdfe0f781de822f 0xd4218fc29b063d) (w 0x75c05a835d06d2 0x16405f815887e3 0xfd608a81c687e7 0x9f21fbc199074d)) (q (w 0x4ec00443f9849a 0xd2c1bb83548277 0x52a09ac0b5026a 0x66c0e0435582ca) (w 0xf4c08f82e487f7 0x4221fec2bb057a 0x100607083ff823e 0x100e07680f1067d))) (q (q (w 0x10160e880f303a9 0x6bc1a180f703a5 0x10260608106880f 0x6bc205c11b03a5) (w 0x103e060815a881b 0x55a208c24d0771 0xd640eb441382e6 0x2d41a4835286b3)) (q (w 0xd4e185832a8693 0x660c780190319 0x1f420ac07b0011 0x1066060810a882f) (w 0xb9a20dc30b064d 0x49c0e9441d85a2 0x304086441f835e 0x66c0cc83aa8843)))) (q (q (q (w 0x10960d081c48847 0xb9c17281f10555 0x3b407d82b68557 0x10a606e8108884f) (w 0x41a583770689 0x36e06d8345816a 0x122180c3010641 0x34085442b8472)) (q (w 0x58c0b28396885b 0x10c605e828e885f 0xb9417381f10441 0x10d60b281c68867) (w 0xd0221bc0e50211 0xd0221cc2fd032a 0x42221dc25d05fa 0x60a21ec0ed01e6))) (q (q (w 0xaec1a1443f8266 0x110e11d83428883 0xc821b1c37706c5 0x44c1c3437785fa) (w 0xec608081150762 0xf2a222c2bd0671 0xaf416d444782ce 0x6760ce839e857b)) (q (w 0x56a224c23503bd 0xc5c193444b825a 0x113e1288320889b 0xc9a228c2990659) (w 0x5ec0e844538552 0x115e09b815a88ab 0x64222cc1370325 0x8ec17a445b8346))))) (q (q (q (q (w 0x117e17f832088bb 0xba2230c0fb0679 0xa6417444638546 0x71c191810f08cb) (w 0x37c004446782d6 0xce2235c0c308d3 0x4b40a641bd837a 0x11be054809488db)) (q (w 0x9e2238c21504f9 0x78c122447384ba 0x11de133827888eb 0x84c1afc35f03ad) (w 0x4ee074813a88f3 0x90223dc21705b5 0x11841a0447d83c6 0xd6e1ad81d688c3))) (q (q (w 0xa4c14a801103c9 0x1206151832688ff 0x9da19ec30b0679 0xbf419b4483842e) (w 0x75e1ae81d6890b 0xa821aec21b05cd 0x33e145828f019e 0x63a150c25d04f5)) (q (w 0xb920d2c077034a 0x97413b44878532 0x122e0cd81808913 0x71a246c2a305c5) (w 0x3c0aa416382c6 0x5c4195415582ae 0x124601e8048891f 0x2d2000c3470001)))) (q (q (q (w 0xd3405a43478696 0xd361a780b48697 0xd2a05ac3510169 0xdd41a6434b86f2) (w 0xd3e1ba835a869b 0x21a8c36906c9 0xda40eb400186d2 0xd6e022822883af)) (q (w 0x64e0c980ed031d 0x11721b2c0770115 0x8cc17d43698462 0xc34240423385ee) (w 0xde60d681d286eb 0x55a22ec0c502b1 0x712240c13900b6 0x69c1a14493821e))) (q (q (w 0x125e0268242892b 0xdb224cc1670641 0xdac14e449b83ae 0x68c0e9429d8696) (w 0x7121b5c1270697 0x9b40ef449d8336 0x4a4173426b84d6 0x128605081c2893f)) (q (w 0x74a161c36f0585 0x7c4172436f8256 0x4ac17444a385ce 0x129e05381d0894b) (w 0x7f60ff81fd041d 0x9041228035044d 0xd3c1b38268806b 0x9060d884a6844f)))))) (q (q (q (q (q (w 0x5e107801703e9 0xa520fac2fd05ed 0x6420f6c29703da 0x55a03cc0e900f2) (w 0xc7419b40e98082 0x7d613f81f4841f 0x1b403780390091 0xc8421c81c28073)) (q (w 0xc761a4837284d3 0x9ea1a7c21104f5 0x126c14f4367842e 0xdce0b881ce853f) (w 0x31a21cc0f90065 0x4614a82930022 0x174062814102b5 0x574123832a80bb))) (q (q (w 0x71a063c1c304f2 0xa9c0ef414182ba 0x97c12482768937 0xa4c0f5847e894f) (w 0x96412b81de83d7 0x12ae0ba81d48953 0xdfa256c23b0899 0x11321bfc2350412)) (q (w 0x70a226c1db054e 0x10409f44af8336 0x12c60c6813f8322 0x12c259c0710129) (w 0xb9a25bc097096b 0x16422e44b98422 0x12ee012802e88bb 0xbda25ec2d3067d)))) (q (q (q (w 0x114a1adc2f506b6 0xcfa0edc1db0622 0xb2424f4453859a 0x125e1278496893f) (w 0x12fe19681730021 0xc1a09ac1430269 0x1122183c1d706e2 0xa8c25f4371840a)) (q (w 0x12fe0ae83768893 0xd22260c21104f9 0xb640e344c382d2 0xc8a16cc27d0646) (w 0x2b411044c5837e 0x132607b833e898f 0xb72265c237062d 0x1cc004445188a2))) (q (q (w 0x133e0b583b8899b 0x70a266c0750999 0xcda0b4c169033e 0x5160cf81c3028a) (w 0x2d220ec21b0839 0x8bc17a44d18222 0x48c084422f846e 0xa44170810a89a7)) (q (w 0x42c075810c85c3 0x48e091810a89ab 0x7e2184c31d0611 0xc7615c82b5040e) (w 0x23a26bc12506f1 0x75226cc08d0076 0x2dc08644db815a 0x12b6256832689bb))))) (q (q (q (q (w 0xaaa26fc0f10211 0x3040ac44e1823e 0x1396050839289c7 0x52a106c20d04dd) (w 0x40c0c044e78266 0x119610884648207 0x13a602980550011 0xf42275c2d70685)) (q (w 0xc2c1ad44ed8502 0xb340d5833e89df 0xbdc17a8045027a 0x81c15c44f18616) (w 0xb2415a4207856a 0x14c03d809489e7 0x3b6076810889eb 0x56e05f805902b5))) (q (q (w 0x13de17b82330631 0x64227cc11f0215 0x7b40f244fb887a 0x13f60d584b083cb) (w 0x138218ac4430629 0xb3415a444385a6 0x37427d44ff81c2 0xc4e18a831289f7)) (q (w 0xc561eb82550725 0xf62280c2c505c9 0xe12281c3a104ce 0xc2c19f45058052) (w 0x1b421580668a0f 0x42a215c10d001a 0xb7c10f45098186 0x9ba16fc20b03e2)))) (q (q (q (w 0x8ec13582098412 0x13ce07084f28a17 0xca419581f30551 0x3c407b81068a1b) (w 0x144617982868a1f 0xd0a289c01500d1 0xb92285c33f0a16 0x93c13e45158546)) (q (w 0x146610e81de8a2f 0x58a157c0d9055d 0xa0414741638142 0x147608d81088a37) (w 0x147e08f84df05c9 0x148608d81af039d 0x148e08d843d039d 0xa7a292c0e10211))) (q (q (w 0x110416d429f83c2 0xb6e10b848304ba 0x712165c2cb0685 0x172220c199013a) (w 0x27423b4005800a 0xa7e0f1829e80bb 0xacc15a801b03f1 0x82e10582208037)) (q (w 0xe2a110c17b039d 0x8641be42b38432 0x14a60f1828c8a4f 0x1432155c0c10555) (w 0x10c17d452b8182 0x11a609c84688087 0xab2295c52b02b1 0xfba0f6c29503da))))))) (q (q (q (q (q (q (w 0xd6a156c3df0536 0xa8c194435b86d2 0xf7e05f800886d3 0xa6e1ee829b07d9) (w 0x3a20f2c1e5052d 0x3741ff405b80b6 0xb9c187820881d3 0xa5e16983428413)) (q (w 0xc3e16983130979 0xcfa1eec1370319 0x4dc18b43138626 0x14be07b82b48a5b) (w 0x42298c1330299 0x49c0e745338546 0x14de06c81808a6b 0x6bc29a45398266))) (q (q (w 0x14ee18583288a6b 0x41a29ec0cb0215 0x12f229fc0b701aa 0x49c29a82e5064a) (w 0x9e22a0c2d3035e 0x2641bd425584aa 0x2b40e945438136 0x151e07183dc8a8b)) (q (w 0x4222a4c1150389 0x45c1e4452f8a5e 0x1c09e41178762 0xec609281d2800f) (w 0xca2a5c0c10a1d 0x75a07ec0fd01ee 0x67c1a4454d84be 0x9d613a8444833f)))) (q (q (q (w 0x153e131825f06bd 0x15322a8c25308e1 0x3040f6454d84c6 0x154e235810883db) (w 0xd242a7820f04f1 0x5a60b481c30aa2 0x252107c34d0585 0x8a2161c05300e6)) (q (w 0x9ea1a6c2fb0466 0x2c41bc45558432 0x79c11683068163 0x9ec03f83370402) (w 0x1fe13382790672 0x9ea058c11b0161 0xc5413c41e784ce 0x12a41ba81de8403))) (q (q (w 0x876231821b043a 0x3b203fc14500fd 0x9aa076c40b0236 0x51616983430946) (w 0x602116c0710305 0xd02183c4e70a7e 0x3ec19e43758616 0xfec0a48104867b)) (q (w 0x7d419a448b8916 0x94c13b41f5855e 0xabe093837884a7 0x902278c28309e1) (w 0x6bc229453f82ba 0x116022813c88a7 0xada2abc2c505cd 0x126a2acc0eb01ee))))) (q (q (q (q (w 0xb5617382e905aa 0x126e16a821b0a31 0x6140c080370269 0x254096822c826b) (w 0x5cc02b822d82ae 0x31e24280c68a33 0x61a242c2a10685 0x2dc04a80710896)) (q (w 0x612225c0d9020a 0x91c22844b38966 0x157610b82db0ab7 0x70a2afc1ad03a1) (w 0x5941cd456182ca 0x159628182788ac7 0x6422b3c11d0851 0xbc22b4c0fb01e2))) (q (q (w 0xb3c15b423f847e 0xb3e0f18430856f 0xe8203fc1a100fd 0x3cc28a42f184ce) (w 0xbcc14a443181f6 0x9341c4456b86d2 0xfe22aac55504f2 0xfe2293c3a90a4e)) (q (w 0x149c13383ef0566 0x85c1c342b38aaa 0xa8c2b545278432 0x15ae10c827c8aab) (w 0xca411a81f304b5 0x133c1c742358656 0x111c1c844cf885e 0x93c1c9442f885e)))) (q (q (q (w 0xcb411b852c888f 0xe1211bc2a306d2 0x141a1b4c27d0432 0xd0a106c375041a) (w 0xa9c13581df05a2 0xb46195832d0622 0x146a09fc0f1027d 0x9f2296c0bd03c6)) (q (w 0x149c13e456d842e 0xa5e0d582968adf 0x10ee190843b04f1 0x12223dc11508f5) (w 0x124201dc03b047a 0x45c0e34571847a 0x86c1374117875e 0x9841af426f85ce))) (q (q (w 0x8ec137426184ca 0x4a425e82d3052e 0x9be0ae832c84cb 0x11e214bc505075d) (w 0x9fc167435f8492 0x1416054829688f3 0x70a2b9c1130709 0x9e410a82610986)) (q (w 0xa8c196426184fa 0x38e07184b08987 0x9c422844f189e2 0x95c1064271848e) (w 0x94046420d86a6 0x19c11c849088a3 0x67c2a7406780da 0x564006806680db)))))) (q (q (q (q (q (w 0x1142006c05902aa 0xa9c19640598366 0x13aa033c4a903be 0x9920aac1b304da) (w 0xb2407f4145828a 0x57c02780da81ff 0x52c0a8804f82c2 0x2f41a68105025a)) (q (w 0x36e1e883cf050a 0x1fa0cfc2170579 0x1dc28183a1013a 0xf4a03fc3d900e2) (w 0xf4406d819f0aaa 0x54409d815d016e 0x12c02a812d029a 0x1fc04a818f0322))) (q (q (w 0x13d41ec831b005a 0x13a404a40db85d6 0x112203cc07700f2 0x14b41e782a303d6) (w 0xf44144819f07a6 0x274212413b87aa 0x4ec03c83a1033f 0xefc1da83d901b6)) (q (w 0x63c025846c80f3 0x36e1d08077012a 0xf5c0b2824d00ba 0x1e41df83b507b2) (w 0x13a02ec505075e 0x4b40a8814b00a2 0x13e08280d5031a 0xae4103807d03f1)))) (q (q (q (w 0xa3c06a827f0322 0x14605e81e3020a 0xaec169847b07a5 0xb7209dc50700f3) (w 0xa6415183d3042e 0xf3c09d8289052a 0xf4402780b7017a 0x12a416f8326809f)) (q (w 0xc2c28382d701fa 0x14427883ce81fb 0x27406d404f809e 0x13c1eb8165038e) (w 0x141a027c505075e 0x13c1da4051859a 0x274051837c809f 0x57407e811701b7))) (q (q (w 0x12f42b48077041a 0x3f6283830b0a0a 0x964254826b0595 0x17402783be822f) (w 0x17604e83a0809f 0x1dc006815d038e 0x25403d807d0012 0x15c04a413b80ae)) (q (w 0x1dc006841683d7 0x4ee282813a840f 0xd3414280c50011 0x115c0c7801900f6) (w 0x81c0f54019826e 0x4ec1df40c582e6 0xddc1a0404f809e 0x94a09dc25d04e6))))) (q (q (q (q (w 0x119413b41eb842a 0x93421d813b0646 0xd72106c165040f 0x4541e94239858e) (w 0x3c4243828c84a7 0xf3c0c880bd03c6 0x6f413d407f80fe 0xba417282110576)) (q (w 0x2f429441bd821e 0xbac18d807e84b3 0x44c1c2821d021e 0x4fc0c64265821e) (w 0xf3a09fc2e501e2 0xa3614c818d84b2 0x9941448533027e 0x99612983b5021e))) (q (q (w 0xf542968533079d 0xf4c1da828907a2 0xebc08a826501fa 0xd207ec04f077e) (w 0xd440f0c54d03c2 0xc0c14c84d1037a 0x9341908323060a 0x9961ec83d702ca)) (q (w 0x934191428f85d6 0xae61eb82a782ca 0x43c147813f0532 0x15a209fc3b504a6) (w 0xbf41d3833f00ee 0x93421d8321013a 0xa3e1db83e902ca 0xed410681450711)))) (q (q (q (w 0x44c08a810f051e 0x3f41df83af027e 0x87403f40fd809e 0xd9203fc31b05d6) (w 0xc9c25682f1047a 0xa8c0c6413f837a 0x11340ef813f0532 0xe1411c84a900fe)) (q (w 0x94c087811307b2 0x117c132407f876a 0xed41eb8165049a 0x77e129813f87b2) (w 0x14141d7804f00fe 0x144071407f81fa 0x2f414a83da80a3 0x4b41588355016e))) (q (q (w 0xa6403b818f0322 0x274153833f074e 0x594190843b05fa 0x1441db83e9049a) (w 0x7c42854051822a 0x38e2808557058a 0x43c1d7807f00a2 0x1461df80fd009e)) (q (w 0x1fe0df81b902d1 0x32400680770129 0x5cc0ab8159046e 0x1fc22f400d80ae) (w 0xf641ea83d7049a 0x15c00c800d0193 0x1441298111077e 0x3628283af009e)))))))) (q (q (q (q (q (q (q (w 0x31408885470191 0xcac11e806a8033 0x3160b984a900ce 0x13c0068019077d) (w 0x360288505075e 0x44c08781450709 0x13c0068253077e 0x9d42a4400d875e)) (q (w 0xd8400b4019857a 0x57c160829f0692 0x70423d82dd02c2 0x5e10b8019094e) (w 0xf4a00cc1650381 0xed40ca831b002e 0xebc12983af07b2 0x13e0d483a0802f))) (q (q (w 0x13a028c2590745 0x6a41d5404f833e 0x65402781c5013a 0x3f6014838a809f) (w 0xa6404e80510735 0x140c1728515018e 0x43c0ca81a901f6 0xb9c04e834e828b)) (q (w 0x6a407d85030756 0xebc027810f028a 0x158c1d44017802e 0xed40b283d6809f) (w 0x7040d4804e828b 0x94c0ca81c5013a 0x67c02781c082d3 0x67e25c8276831f)))) (q (q (q (w 0x63e0ca81a9031d 0x661dd801907dd 0xea20c7c195031e 0x9ec04e8277049a) (w 0x6a407d82e70422 0x5a409f818e837f 0xefc00683af002e 0x4fe16783da802f)) (q (w 0x93413b8465054d 0x85c2ad848282d3 0x340d583be831f 0x62404a4017802e) (w 0x5cc02b818982ae 0x7c600b800d0a0a 0x6540c4815d0381 0x93423b418980ae))) (q (q (w 0xe9c1f583e9013a 0x6a428181bf022a 0xebc0f88189021e 0x6ac00b800d0a0a) (w 0x312006c3bf001a 0x1d42374017883a 0x95c023806a818b 0x6a6023808e8313)) (q (w 0x9ec13e814104e1 0x2c1a24141842e 0x60c00480d70262 0x13640388075030a) (w 0x9741c28025011a 0x6ec0b0815f031e 0x2e0a080a302ba 0x3400583fb07b1))))) (q (q (q (q (w 0x2e1da8505075e 0xcac10781fb0951 0x9409480fe81af 0x3641e9838507a2) (w 0x127424580a301aa 0x624049808681ff 0x94094849b008e 0x3fc1f580fd0263)) (q (w 0xbf406b40ff82ba 0x3fc00640d781b2 0x3fe0058505075e 0x1cc03480130011) (w 0x11c043809300ea 0x4a4023c49b04ae 0xfac07e8069804a 0xebc00680ff07f6))) (q (q (w 0xe02039c00b0a0a 0xfec014815d0262 0x2c03983bb076e 0x2e0068505075e) (w 0x11a039c24b08e1 0x43c1e98573004a 0x14141d7800b022a 0x57c0c780d68017)) (q (w 0x122c19b833902c2 0x2740ae83ab0736 0x9621181c50382 0x6f428a829900a1) (w 0xaec04e839b074e 0x4540878339018e 0x108c281802507b2 0x2e00683af0016)))) (q (q (q (w 0xf64012c14507f5 0x2c0ef800d0016 0x8fc298400b875e 0x141c17e83d50266) (w 0xb6c0ae82bb067e 0xd7a023c18f08f6 0xd2413c827b00e6 0xe12028c1610376)) (q (w 0x1440e380a300d2 0x11e0cb804707a6 0x11c12e80790685 0x4140bf814a808f) (w 0xe1409883d280a3 0x63c13982da80d3 0x704051815d00d2 0x11041d08047038a))) (q (q (w 0x14141d7800d076a 0x12f4188849a808f 0x454089838507a6 0x2c1d78047021e) (w 0x1a612683d6808f 0x7ac14e407385b6 0x4ec0cb80bd0172 0xa9c21a81c100a2)) (q (w 0xed403983d7028a 0xf5c10683d280a3 0x1441da8115021e 0x341d7800b008e) (w 0x4c4288850c8017 0xc74004838b08ba 0x108c1f280750052 0x1c402d81830336)))))) (q (q (q (q (q (w 0x112c08280d5012a 0x55c0968159016e 0xe2a014c17300ae 0x66c21183eb0262) (w 0xa408a81130a32 0x3428283af02e6 0x66c1ec40298016 0x7040ae822c808f)) (q (w 0x11e02b804700a3 0x2d40de836303c1 0xc141818299068e 0x93417583210646) (w 0xf5c06483d300fe 0x16e08a811107b2 0x14141d78029008e 0xb42014c00b001a))) (q (q (w 0x5cc1d083d1022e 0x1104225855d07a6 0xe12023c05702e6 0x43c0898253002e) (w 0x9e200bc057008e 0x974023c3210376 0xb6a039c34305fa 0x1e61eb83d3049a)) (q (w 0x93425e82d300e5 0xbbc1f6407387c6 0x9fc17e812d05e6 0x28c094838880ff) (w 0x1fc0ab815d038e 0x9b4135801b0946 0x1fe16280570752 0x97403f824d008d)))) (q (q (q (w 0xb1419f834305fa 0x112c028807900e6 0xf5a023c0570882 0x1ce08781b9040e) (w 0xf4203cc0d90965 0x94c039807901c6 0x5c02b8047021e 0x14141d7800b0052)) (q (w 0x52409a400b801a 0xf4406c8537020a 0xca419684cb05d6 0x85c16e829901a6) (w 0x5e0ca81c102ba 0xfac1f080d90915 0xca00bc017076e 0x9c07984270406))) (q (q (w 0xe1414c832d0952 0xf4c0da821705ba 0x714051817d002e 0x5e0ca81c102ba) (w 0x3340b6800106ad 0xb40a180370292 0x14dc0c281050056 0x1234146400181b2)) (q (w 0x9e1c2821b05c6 0x8e2014c1c50146 0xb1c014838101e6 0x6541e881c50146) (w 0xae07c80888053 0x62411e823b0126 0xa425480670656 0x7040ae80170002))))) (q (q (q (q (w 0x5f40da819500be 0xc9403340018636 0xbdc11982e5004e 0x8740fa82850576) (w 0x4cc1ec838507aa 0xed40968113021e 0xf3a00bc3d10a6e 0x3ec218801b08f2)) (q (w 0x43c08983850472 0x41298017076a 0x65428c83af032a 0x77c01280188003) (w 0x16c0284017832a 0xebc000801700ae 0x2c0ca800d0a0a 0x5e04e82608003))) (q (q (w 0xe8200cc1b30749 0x14200dc4410366 0x6341da402580ae 0xf4c17285150532) (w 0x146408a810f01f6 0x6e1d781950036 0x9e099810309cd 0xa617a804505ed)) (q (w 0x14dc115812f0611 0x9340b48321004e 0xed41eb814507a2 0xcbc0ca8111021e) (w 0x9f2016c11507a6 0x10441dc8037898a 0x155c14c82110572 0x4fa022c10f0a02)))) (q (q (q (w 0xf9c014827f0506 0x594190802705fa 0x1141f483b7049a 0x4540ca817d005a) (w 0x93400b8018804f 0xda00cc19507c6 0xa6410883d7049a 0x43c00c85010aae)) (q (w 0x5c0d983a68033 0x1e400c83e9049a 0x4540ca802700ae 0x400d83af0222) (w 0x5e282800d0016 0x70401281b3009d 0x6c00b81950882 0x34282800b0002))) (q (q (w 0x12a4010802e8003 0x41e2400b80ca 0x360d781d08003 0xf541e881950a71) (w 0x2ac1da81d1077e 0x660d7830e802f 0x6e0e980eb0961 0x4cc29884b5030d)) (q (w 0x5c1df815d01b2 0xebc1e880010156 0x68c00d4017876a 0xf5400080170156) (w 0x4055841e802f 0x2ac0ba800c8037 0x9603482768043 0x101c092825d0a4e))))))) (q (q (q (q (q (q (w 0x6c01081af03a6 0x12aa00dc0010156 0x10140004021824e 0x962818024804f) (w 0x6b407d82e70422 0x4010812703a6 0x8600080ab0036 0x5d40e880f30955)) (q (w 0x8c40d4402d8002 0xde09e82f90452 0xc6411e823b011d 0x6b407a82c3006e) (w 0x10e40e9403786f2 0x941088527024a 0xb400b8001006e 0x4055801b0042))) (q (q (w 0x2ac1b58000802f 0x742016c0170002 0x9201bc1750346 0x3ac293819100ee) (w 0xd2c01b81a3024a 0x6c01680170002 0x101200bc0010156 0x400b816f0156)) (q (w 0x40558026802f 0x80c00a821e8037 0x109c07c8033005e 0x8405581d3002e) (w 0x26c1c440178002 0xacc13b824d0752 0x6bc28180170a4e 0x8405581d3035a)))) (q (q (q (w 0x5e000801b02ea 0x400dc125052d 0x99c1b34001802e 0x8605983b0802f) (w 0x8416981270865 0x1212012c1b102aa 0x94013c0f70a4e 0x8241a1402d8362)) (q (w 0xb4c25e8127061e 0x4942a24037835e 0x29c01681d2808b 0x15ba016c1af008a) (w 0xdca01bc315006e 0xdc0b88535004e 0x40d78045005a 0x122420340278202))) (q (q (w 0x5c418a80250a4e 0x49404b81010002 0x9c04b81b103a6 0xe3404f837c804b) (w 0x6bc022402d8a86 0x4012802d006f 0x25c00680270202 0xe12012c3c5004e)) (q (w 0x93c1cc40218042 0xe3400b8394804f 0x157a00bc027049e 0x82023c0a702e2) (w 0xc5413e81ad0432 0x8602381010002 0x3cc0ea84c705cd 0xca40f9825b03ba))))) (q (q (q (q (w 0xce417e82bb091e 0x11e0ca8171066e 0xdca027c0210ac9 0x13c0138127008e) (w 0x8428181010002 0x140c08080010402 0x5c02740478042 0x11c01081010002)) (q (w 0x25c0b88404802f 0x25c2024021802e 0x27c1c94047802e 0x4022804f870a) (w 0x140c0cf40518202 0xc540d6805b81f6 0x19602881010002 0x19e1ca8099074d))) (q (q (w 0x6b428180738906 0x11c02881c900ca 0x4040008021062a 0x1dc0c84017802e) (w 0x74c02280eb005a 0xf12010c1a3012e 0x15aa00bc025002e 0x135a012c385062a)) (q (w 0x117c1f340478166 0xe52028c3e907d6 0x93c1c64065849e 0x1ce039827880f3) (w 0xb0a03fc1b7002d 0x150400c4087814a 0x2e031800a8033 0xab2031c1a30089)))) (q (q (q (w 0xf3a044c32308be 0x74a047c24503c6 0x22414d40b381d6 0x102a028c0510646) (w 0x46c2924089835a 0xe4404f8382816b 0x2f60b5844e8173 0xdea021c0410085)) (q (w 0xe0a063c0a30142 0x32606d839f0136 0x7da066c42f0765 0x28c1e240d3840a) (w 0x13941e240d7870a 0x36e10b83d281b3 0x2e202ec05d0789 0x2741d340b9818e))) (q (q (w 0x31e13c84830792 0xdca07ac3f70791 0x38414440f9887a 0x474284810703ca) (w 0x123407b846281f7 0x216042803081fb 0x1aa07fc2ff089d 0x133c06641018ae2)) (q (w 0x40e0998186819b 0xd02082c2a308fd 0x7a414941078356 0x384086411188fe) (w 0x45608d810a8227 0x208bc07709f5 0x37428e40b18162 0xd4c25482348253)))))) (q (q (q (q (q (w 0x4c607b8436825f 0x3ac07b85070961 0x4ee065810c826b 0x144a09fc2830639) (w 0x20404240af815e 0x21604b827a8103 0x452072c0e50569 0x12fc29041418182)) (q (w 0xcfc290816f062a 0x46c26f4143835e 0x13da0a1c3d70286 0x3040a980e1050a) (w 0x51608d81150212 0x3e2032c21700c9 0xaac02840f98236 0x454084814501e2))) (q (q (w 0x148c0ae816f062a 0x3e40a183d70282 0x1fc1d740518236 0x30426a405180a2) (w 0x3e618584c880ff 0x39208ac0df07fd 0x3cc09a40e58262 0x1f603e84fa8263)) (q (w 0x1e209ac05f01b1 0x1e613e802703ce 0x13fc09f800709ed 0x13cc0f680e101ca) (w 0xac04540078506 0x22e070852e8057 0xfa2070c33d06e9 0x6841e140e58ada)))) (q (q (q (w 0xfaa09fc423073a 0x9f20a0c39908ce 0x85c1e44143813e 0x52600984ba828b) (w 0xe4a0a9c25108cd 0x2f61e283d7017a 0xe9c1d4831f0745 0x566175844c82af)) (q (w 0x4d41c6809d0721 0x4be185812e82d3 0x1e20a1c2190285 0x15c2714079865e) (w 0x5be108846282db 0x5c60b5825104d1 0x5f6028807f0759 0x2120bfc24f0ad9))) (q (q (w 0x97400c80630a4e 0x3c424a81a70166 0x88200cc05109fa 0x14420180eb0616) (w 0x4c422a4085834e 0x2ce0d3805103a6 0x116a098c1290001 0x4c404280b30122)) (q (w 0xbec1ea40198032 0x2ce07c83d4810b 0xf5207cc2230485 0x40bb41318052) (w 0x3dc16b8429025e 0x640d58107067e 0x18e031802c820f 0xe42010c0010041))))) (q (q (q (q (w 0x8406c417789ca 0x159c1c140218002 0x61e0bb80a1013e 0x3220c4c09701da) (w 0x62c03b8109023a 0x63604b8055012a 0x6340c7c41709f5 0x8601081890252)) (q (w 0x13520c4c09709e9 0xd3414280090186 0x626010807d0312 0x69401681210851) (w 0x61e0108189030e 0x2641cf80770325 0x1de00081770142 0x1dc00081a500c5))) (q (q (w 0x13a010c021030e 0xa12027c001008e 0xbf403380290862 0x6541e88337088a) (w 0x114281802107b2 0x13c014c02d00a2 0x13e00080d90002 0xa4031c0970111)) (q (w 0x422014c0d9009e 0x15c209811d08d2 0xa4027817307e6 0x25403a800880ef) (w 0x1dc06480570902 0x25c028817307e6 0x12aa03bc029009e 0x25c06b80898236)))) (q (q (q (w 0x12aa08dc029009e 0x2c19641218242 0xd3400482850522 0x1c404a8053001e) (w 0x5740dd812d030a 0x2dc04b814f02a2 0x42406a83c5077e 0x25c01481210216)) (q (w 0x2e027811b0042 0x3e027811d0235 0x1dc007800b0769 0x10b4266805c8017) (w 0x12c04a80ef005e 0x48400781090016 0x25c02780290236 0x3e14884d48017))) (q (q (w 0x41428a82c90511 0x149c281827a8043 0x13e17c83d48053 0xc5a03bc28307a9) (w 0xbac144410585d6 0x48617983d48237 0xf520a7c30b07a9 0xc341ea4137826e)) (q (w 0x4e609c83d4830b 0xf520c3c2eb050d 0xbac00241898902 0x63611783d4800b) (w 0xc3a0c9c4f707a9 0xf741ea419785d6 0x6861758312833f 0xf520d1c53b07a9))))))))) (q (q (q (q (q (q (q (w 0xbac25841a586a6 0x10e02183d4834f 0xf520d4c45907a9 0x106c1ea41b389de) (w 0x3ee17580fa836b 0xf520dbc35b07a9 0x1c1ea40e181c2 0x4be09783d4800f)) (q (w 0xf52083c10707a9 0xbac010400b8016 0x44e06081128043 0x4ea07ac0f50781) (w 0x5e2001c00301ce 0x15b41db40e7881a 0xecc0d685448373 0x6c41d841bd8142))) (q (q (w 0x2641d983810736 0xe3c04b80a1013e 0xdc04d8380837f 0x204dc09d0766) (w 0xecc120817501ce 0xe6c0df80970146 0x7c27440e78136 0xc60408031012a)) (q (w 0x13a400f811d005d 0x24c057401f812a 0xc41bf801f0106 0xe0413580150002) (w 0x6fc04d839b01ce 0x133402c401f812e 0x47425d40138026 0x7c04b80130002)))) (q (q (q (w 0x27401b83b28027 0x4e009801f8736 0xeca017c1b10089 0x4c1c7802f0142) (w 0x39c1c04013803e 0x3b400040138026 0xe6c04c838f003f 0x2741d9402f812e)) (q (w 0x18c017c39b005e 0x424235853c8063 0x16608e81490216 0x28c1c08087012e) (w 0xbc00080310766 0x13e096804e8063 0x27c1c081250379 0xe3c05083b3005e))) (q (q (w 0xfe41eb402f8062 0x18e15281b48063 0x2060a68133077d 0x64009804d0a7e) (w 0xe4c09a839300a2 0xb401b81690027 0xec03540138026 0x12401f8084806f)) (q (w 0x13a01dc23d0ae2 0x13740a5403f85fa 0x10fc08181bb01aa 0x3540c040498266) (w 0x162027c133021a 0x20e0008059810e 0x14c082803b00d5 0x87c0ee846b0a16))))) (q (q (q (q (w 0xcb400084c30522 0x404209403b8656 0xdc237406b80ae 0x18401c40378152) (w 0xec0194039847a 0x42c07780f10196 0x1ac08e843d0212 0xe4037801500aa)) (q (w 0x2a41958001006e 0xce11a8460802b 0xcc0e582a10681 0xb3408d4033812e) (w 0xd0c07881090022 0x7340e583250542 0x46019809700a2 0xde19d80f7039d))) (q (q (w 0xa8401b81af0685 0x150429380330022 0x4605580ad012e 0xc54056809706d1) (w 0x82008c0110156 0x82a010c159024e 0x8409382e503de 0x25c01482a301fa)) (q (w 0x9400880ad014e 0x4604b80ad0156 0x9c1bd821900f1 0x860168369049e) (w 0x19c095817b09b5 0x140c02883150906 0x19c2238482804f 0x140c01380450862)))) (q (q (q (w 0x19413c40278042 0x10c4100402984f6 0x140c008802906de 0x4400f80270042) (w 0x9e20080008043 0x117a014c02f0371 0xb61ec83d702ce 0xce18a8393076a)) (q (w 0x6b40a180450709 0x2c41c98021049e 0x103400040218042 0xde01080110726) (w 0xe6014804d0101 0x93c01c854102f5 0x64008800d02ba 0x14401b805f0042))) (q (q (w 0x460438008801b 0x3040f281130235 0x1352002c001000a 0x12dc0e14021816e) (w 0x66c1e2814d0306 0xed41e283d90266 0x16002815d001a 0x21c07d811d0aa5)) (q (w 0x12bc1cc40378002 0x3400281770722 0x442002c3bf02ba 0xa8c07184630236) (w 0xdc05183868073 0x341e480f5038e 0x2dc27383b4806f 0xd9a01dc0010216)))))) (q (q (q (q (q (w 0x137401b84e7005e 0x407b834304ba 0x5cc01d80eb021e 0xf1201bc19502ba) (w 0xee006810f0382 0x70a022c133060d 0xec02283b3005e 0x40ae800d006e)) (q (w 0x10c401c403782e6 0xe4c0008037023e 0x68201bc005077e 0x340bc854b01e6) (w 0x10640bc40398002 0xe601c8001001a 0xe5c01dc47304d1 0xe40bb8391062a))) (q (q (w 0x140ae800d006e 0x103c0c58420800b 0x42407981a6806f 0x24c01b803981ba) (w 0xe400040378002 0x11607984088073 0xdc00081910072 0x141c9800101ba)) (q (w 0x2a40418014800b 0xe1408c82dc802b 0x13e201bc3c507a6 0x63c00040398186) (w 0x426a80010186 0xda030c39300ab 0x91c19684c30532 0x35c1fc827d07ae)))) (q (q (q (w 0x40a01bc3850432 0x2dc06a8151096a 0x196099812309a6 0xfe4123801507ad) (w 0x6ec02740158ada 0x12c0a88531016e 0x54024807108de 0x2a403283d301b6)) (q (w 0xefc099800d078a 0x40b683b500c2 0x1401b805f000a 0x1282002c05f001a) (w 0x2e41b440158332 0x140068393049e 0x12600b817c806f 0xed41e281630725))) (q (q (w 0x3640bf83d2809f 0x18600680050726 0x93c087816f04f9 0x141c980d9009e) (w 0x5c2027c061001a 0xecc01783b908e6 0x2f4176849680c3 0x186030804d029a)) (q (w 0xcc03080050725 0x340278315019a 0x6540cb4033800a 0x392027c0d90386) (w 0x9e2030c0a102e2 0x13c030825d0026 0x13c0b583d6809f 0x13040a0404f862a))))) (q (q (q (q (w 0x5ac07f80a107ea 0x13e18a804f07ae 0x9f410880fd01b5 0x124027824f0142) (w 0x3600680050066 0xcc01b80c101f5 0xebc00683928067 0xf32002c033000a)) (q (w 0xb62006c13f033a 0xef2019c165049a 0x1582006c00d027e 0xb41c940378336) (w 0xbc02880d8809f 0xc5413c8013009e 0x6340d9401384ba 0x18606d827c809f))) (q (q (w 0xedc1f480370781 0xada01bc3eb0792 0x4bc14281f306e2 0x6dc0d181a50806) (w 0xb52032c14f01c2 0x1dc04540678422 0xffc07882e680d7 0x8428d406f823e)) (q (w 0x61c27f83d10043 0x1b419a4071879e 0xc9c1fe82fd0666 0x146c14580bb0532) (w 0x22c1e8406d8502 0x78c03883d900da 0xed40028187079e 0x71a036c001078a)))) (q (q (q (w 0x7e40ec82a904de 0x43c08e855901ae 0x1ac00184010a4a 0x10a41df4003878a) (w 0x1c60e384af021e 0xbf415f82630665 0x5840af832b07e2 0xf64005807102ba)) (q (w 0x3c142407187a2 0x6d4070814f036e 0xf141da800300e2 0xf5c1c9800100da) (w 0x934125824f0492 0x76c0d94003848e 0x74069808c801f 0x8c0528075087a))) (q (q (w 0x3a00ec00101be 0x3e142800b009e 0x8e190803f0299 0x135201fc00500d5) (w 0xbb4121404f817e 0x59c0268499029a 0x3ac079819080d7 0x100c022833e80db)) (q (w 0x89a022c0c10a1e 0x154422f83010426 0xc540b5825504fa 0x2202fc05f07ae) (w 0x2cc0e94071803a 0x3c40cf4075835e 0x53c0d5833f020e 0x5ac00a805e80ef))))))) (q (q (q (q (q (q (w 0x561eb83bf078a 0x13400a80510769 0x562238005011e 0x144017806b07ad) (w 0x56223801501b2 0xf6202fc447011d 0xf1417f801302e2 0x4e02880bd07ae)) (q (w 0x141da804d00bd 0xba009c01300bf 0x3640288019005a 0x4e22380150026) (w 0xfc200ac21102a5 0x7fc115821501a2 0x9f41918321028e 0x5ac0e381c304f2))) (q (q (w 0x14422383d7078a 0x5600a83f88033 0x9e419083310385 0x13c266402d82d6) (w 0x111c23a804b012a 0x1241e38169012e 0x2840288017075e 0xb641f540178032)) (q (w 0x56016803b002a 0x36a00cc1670769 0xa641e28025094a 0x9f410880190646) (w 0x661eb8017088e 0x64267801507ad 0x8a00ac017088e 0xf2a00cc16701f2)))) (q (q (q (w 0x27c1c483a9008e 0x6400a80a10132 0xbc0268013088e 0x4e1c98015002e) (w 0xdb424f84ed019d 0x36c10a822503ae 0x11f41c281fd0422 0x9e413e856d03c6)) (q (w 0xc6c22383cf0286 0x38200ac0050026 0x5e009844708e6 0x4c07e82110a2d) (w 0xd6200cc44700c2 0x97c10a803506c6 0x78c13c827d03fa 0x5c22383cf07b2))) (q (q (w 0x36400ac0150032 0x5c028805e802f 0x8e03a800a8033 0x49c157805b03a5) (w 0x5404b84470a82 0x114a012c0170026 0x140c039402d829e 0xb400d81d3035a)) (q (w 0x5404b8447016a 0x9400c8013002e 0x5c00a80970046 0x4e1c980190026) (w 0x400281870115 0x78c01040158026 0xf3c00983d10002 0x7a002c015000a))))) (q (q (q (q (w 0xa8c28f40158156 0x9ac2548062802f 0x1400980e102aa 0xc4108806e8033) (w 0x11ba00dc0130002 0x11ac17080530086 0x134c091806f0a3e 0x4c000801b0192)) (q (w 0x454008401b800a 0x4c000801b0072 0x39401980368037 0x1a00fc029078a) (w 0x1740304007800a 0x400d807f0006 0x59401d40218026 0x39413e801f028a))) (q (q (w 0x6c03f80030052 0x1c200dc0130002 0x408e80870a12 0x35c00d401f8026) (w 0x40038021003e 0x9c00940078026 0x143c09c83de8037 0x45422184e10326)) (q (w 0x110c0004021800a 0x9600380238026 0x140c006833707b1 0x8409882fd004a) (w 0x4002801b050a 0xaa00dc0070026 0x4f4020803d0476 0x8409881930632)))) (q (q (q (w 0x2940118401050a 0x4c00080050036 0x274030401b800e 0xf1423082fd02ae) (w 0x6c03480c704ba 0x1a40634021800e 0x8600d80210a06 0x261f981890011)) (q (w 0x8e29380d704f9 0x8c08e81490a79 0x52400840258006 0x1a4011811d018a) (w 0x29400d800100ae 0x401280130042 0x84052801b000e 0x1e00980150026))) (q (q (w 0x1c00980170001 0x5600180c68023 0x38412e8019008a 0x1c0098001029e) (w 0x5b200bc011000a 0x140c063401982e6 0x400c80030037 0x5c00880070026)) (q (w 0x8400f856e8043 0xc00280170016 0x4c0008019007e 0x8a008c011000e) (w 0x424001811f023a 0x53c201806502e6 0x1400380130002 0x5cc00440178022)))))) (q (q (q (q (w 0x19a004c0050026 0xc098827d030a 0x47c142800b0012 0x4c00081150802) (w 0x1400380170022 0x3c24983c48017 0x37c090852f0212 0x15c00484130a56)) (q (w 0x1c009800102e6 0x34008800b000a 0x5c2818015002e 0x74004400d8016) (w 0x104c29581210116 0x4c000817300ae 0x340058005000e 0xc02c80228013))) (q (q (w 0x2c00680a50012 0x222004c0130002 0x400380090156 0x15400940078026) (w 0x1403b4009800e 0x2c074801a8017 0x10540d440038006 0x14009813702b6)) (q (w 0x244215813a800b 0x424036807b0126 0x4c06e800502f2 0x1c009800100fa) (w 0x1400140098012 0x400480dd00fa 0x408b80070026 0x1c09480070026)))) (w 0x130002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076594 : (runProg 5 (evenMask 217) (s2076594,get4 s2076594 0) p2076594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h45 h55 h59 h61 h64 h79 h86 h90 h95 h111 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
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
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u39 := (R (R (R Z4104 u45 45) u103 103) u109 109)
  have u43 := (R (R (R Z4114 u45 45) u107 107) u109 109)
  have u48 := (R (R (R Z4124 u45 45) u109 109) u112 112)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u34 Z1917 34),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z701,Z2499,Z701,Z701⟩,⟨Z1129,Z2968,Z1129,Z1129⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),Z3901,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩,⟨⟨Z277,(R (R Z2059 u103 103) u112 112),Z277,Z277⟩,⟨(R u48 Z796 48),(R Z2673 u50 50),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1216,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1216,Z1216⟩,⟨Z1516,(R (R Z3951 u45 45) u109 109),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z961,Z2767,Z961,Z961⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3226 u125 125) u128 128),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R (R Z1628 u31 31) u64 64) u160 160),Z4061,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z1628 u31 31) u64 64) u160 160)⟩⟩,⟨⟨Z593,(R u48 Z2342 48),Z593,Z593⟩,⟨(R u86 Z1053 86),Z2904,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1399,Z3670,Z1399,Z1399⟩,⟨(R u43 (R u39 Z1751 39) 43),Z4158,(R u43 (R u39 Z1751 39) 43),(R u43 (R u39 Z1751 39) 43)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1942 98),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z719,(R (R (R Z2539 u81 81) u97 97) u114 114),Z719,Z719⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2990 u50 50),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1479,Z3916,Z1479,Z1479⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u39 (R u7 Z310 7) 39),(R u39 (R u7 Z310 7) 39)⟩,⟨(R u79 Z808 79),(R (R Z2696 u84 84) u114 114),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u86 Z1224 86),(R (R Z3119 u123 123) u128 128),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u86 Z1534 86),Z3959,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u48 (R u43 Z2224 43) 48),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z966 u81 81) u84 84),(R u86 Z2783 86),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1343,Z3328,Z1343,Z1343⟩,⟨Z1643,Z4075,Z1643,Z1643⟩⟩,⟨⟨Z613,(R Z2354 u45 45),Z613,Z613⟩,⟨Z1069,(R (R Z2910 u119 119) u128 128),Z1069,Z1069⟩,⟨Z1407,Z3756,Z1407,Z1407⟩,⟨(R u98 Z1826 98),Z4163,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2011,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2624,(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1187,Z3003,Z1187,Z1187⟩,⟨(R (R Z1497 u95 95) u125 125),Z3925,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z401 u71 71),(R u98 Z2148 98),(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z815,Z2733,Z815,Z815⟩,⟨Z1247,Z3196,Z1247,Z1247⟩,⟨Z1542,Z4030,Z1542,Z1542⟩⟩,⟨⟨(R u43 Z532 43),(R u43 Z2233 43),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u18 Z983 18),Z2793,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z3495,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z4128 u45 45) u109 109),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z618,(R u48 Z2446 48),Z618,Z618⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1427,Z3848,Z1427,Z1427⟩,(R u98 Z1837 98)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u48 (R u39 Z2020 39) 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u48 Z790 48),Z2647,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1202,(R (R Z3017 u90 90) u114 114),Z1202,Z1202⟩,⟨Z1503,Z3939,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z2158 98),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z922,(R (R Z2752 u119 119) u125 125),Z922,Z922⟩,⟨Z1277,(R (R (R Z3201 u61 61) u64 64) u190 190),Z1277,Z1277⟩,⟨Z1617,Z4048,Z1617,Z1617⟩⟩,⟨⟨Z546,Z2269,Z546,Z546⟩,⟨Z1038,Z2878,Z1038,Z1038⟩,⟨(R (R Z1392 u95 95) u123 123),Z3632,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),(R (R Z4132 u45 45) u109 109),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z652,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z652,Z652⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2961 u123 123) u125 125),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3868,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R Z1900 u97 97) u103 103) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1932 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z704,Z2525,Z704,Z704⟩,⟨Z1130,Z2977,Z1130,Z1130⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),Z3903,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u86 Z281 86),Z2064,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u48 Z797 48),Z2678,(R u48 Z797 48),(R u48 Z797 48)⟩,⟨Z1218,(R (R (R Z3096 u59 59) u64 64) u188 188),Z1218,Z1218⟩,⟨(R u86 Z1528 86),Z3955,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z962,(R (R Z2776 u22 22) u50 50),Z962,Z962⟩,⟨(R u18 Z1290 18),(R (R Z3227 u125 125) u128 128),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R (R Z1629 u31 31) u64 64) u160 160),Z4064,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z1629 u31 31) u64 64) u160 160)⟩⟩,⟨⟨Z598,(R u48 Z2343 48),Z598,Z598⟩,⟨(R u86 Z1058 86),(R (R Z2906 u119 119) u128 128),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1400,Z3697,Z1400,Z1400⟩,⟨(R u43 (R u39 Z1763 39) 43),Z4160,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1943 98),Z88,Z88⟩,⟨Z720,(R (R (R Z2615 u55 55) u59 59) u179 179),Z720,Z720⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2992,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1490,Z3917,Z1490,Z1490⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),(R u34 Z2134 34),(R u39 (R u7 Z316 7) 39),(R u39 (R u7 Z316 7) 39)⟩,⟨(R u79 Z809 79),(R (R Z2697 u84 84) u114 114),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1228,(R (R Z3120 u123 123) u128 128),Z1228,Z1228⟩,⟨(R u86 Z1535 86),Z3960,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨Z512,(R u48 (R u43 Z2228 43) 48),Z512,Z512⟩,⟨(R (R Z967 u81 81) u84 84),Z2787,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z3488,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩,⟨Z1644,Z4077,Z1644,Z1644⟩⟩,⟨⟨Z614,Z2374,Z614,Z614⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2912,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1413,Z3794,Z1413,Z1413⟩,⟨(R u98 Z1827 98),Z4164,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨Z172,(R u48 (R u39 Z2013 39) 48),Z172,Z172⟩,⟨(R u111 (R u79 Z763 79) 111),(R (R Z2641 u119 119) u123 123),(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨Z1190,(R (R Z3013 u90 90) u114 114),Z1190,Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3930 u45 45) u109 109),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z403 u71 71),(R u98 Z2151 98),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z817,(R (R Z2747 u119 119) u125 125),Z817,Z817⟩,⟨Z1248,(R (R (R Z3198 u61 61) u64 64) u190 190),Z1248,Z1248⟩,⟨(R u86 Z1546 86),Z4035,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u79 Z539 79),(R u48 Z2240 48),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u18 Z985 18),(R u86 Z2794 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1369,Z3496,Z1369,Z1369⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z4129 u45 45) u109 109),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),(R u48 Z2448 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2947,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1430,Z3849,Z1430,Z1430⟩,(R u98 Z1839 98)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z2053,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u48 Z792 48),Z2652,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u86 Z1210 86),Z3071,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z1504,Z3944,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2160 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z926,Z2753,Z926,Z926⟩,⟨Z1280,Z3221,Z1280,Z1280⟩,⟨Z1618,Z4049,Z1618,Z1618⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2271 u107 107) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1039,(R (R (R Z2883 u55 55) u64 64) u184 184),Z1039,Z1039⟩,⟨(R (R Z1393 u95 95) u123 123),Z3635,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),Z4154,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2964 u123 123) u125 125),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3895,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z1905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1936 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z706,(R (R (R Z2537 u81 81) u97 97) u114 114),Z706,Z706⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2978,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z3908 u45 45) u109 109),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u86 Z287 86),(R u43 Z2067 43),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u79 Z804 79),Z2681,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u86 Z1222 86),Z3112,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1529,Z3956,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z963,Z2781,Z963,Z963⟩,⟨(R u18 Z1303 18),Z3317,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z4069 u45 45) u109 109),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z1630 u31 31) u64 64) u160 160)⟩⟩,⟨⟨Z600,(R u48 Z2344 48),Z600,Z600⟩,⟨Z1064,(R (R Z2907 u119 119) u128 128),Z1064,Z1064⟩,⟨Z1401,Z3704,Z1401,Z1401⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),Z4161,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1948 98),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z721,(R (R (R Z2619 u55 55) u59 59) u179 179),Z721,Z721⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2994,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3918,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),(R u34 Z2137 34),(R u39 (R u7 Z319 7) 39),(R u39 (R u7 Z319 7) 39)⟩,⟨(R u79 Z811 79),(R (R Z2699 u84 84) u114 114),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1235,(R (R Z3122 u123 123) u128 128),Z1235,Z1235⟩,⟨(R u86 Z1540 86),Z4019,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨(R u43 Z522 43),(R u48 (R u43 Z2229 43) 48),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u18 Z972 18),(R u86 Z2788 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z3489,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,⟨Z1649,Z4078,Z1649,Z1649⟩⟩,⟨⟨Z616,Z2375,Z616,Z616⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2922,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1418,Z3799,Z1418,Z1418⟩,⟨(R u98 Z1828 98),Z4165,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨Z185,(R u48 (R u39 Z2016 39) 48),Z185,Z185⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),(R (R Z2642 u119 119) u123 123),(R (R u79 (R Z771 u71 71) 79) u95 95),(R (R u79 (R Z771 u71 71) 79) u95 95)⟩,⟨Z1191,(R (R Z3015 u90 90) u114 114),Z1191,Z1191⟩,⟨Z1500,Z3936,Z1500,Z1500⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2154 98),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R Z2748 u119 119) u125 125),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R Z1259 u17 17),(R (R (R Z3199 u61 61) u64 64) u190 190),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z1549 u90 90),(R (R Z4040 u45 45) u109 109),(R Z1549 u90 90),(R Z1549 u90 90)⟩⟩,⟨⟨(R u79 Z543 79),(R u48 Z2242 48),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1023,(R u86 Z2795 86),Z1023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),Z3553,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z4130 u45 45) u109 109),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z646 79),(R u48 Z2450 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2959 u123 123) u125 125),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1439,Z3854,Z1439,Z1439⟩,(R (R Z1877 u33 33) u45 45)⟩⟩,⟨⟨⟨(R Z244 u71 71),Z2056,(R Z244 u71 71),(R Z244 u71 71)⟩,⟨(R u48 Z793 48),(R Z2670 u50 50),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R u86 Z1211 86),Z3087,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z1510,Z3945,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2163 98),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z935,Z2755,Z935,Z935⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z3224 u125 125) u128 128),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1620,Z4050,Z1620,Z1620⟩⟩,⟨⟨(R u79 Z555 79),Z2329,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1051 86),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1394,Z3639,Z1394,Z1394⟩,⟨(R u98 Z1739 98),Z4155,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2965,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1447,Z3896,Z1447,Z1447⟩,(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1937 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z718,(R (R (R Z2538 u81 81) u97 97) u114 114),Z718,Z718⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2989 u50 50),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z3914,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z2089 u33 33) u45 45),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u79 Z806 79),Z2690,(R u79 Z806 79),(R u79 Z806 79)⟩,⟨(R u86 Z1223 86),(R (R Z3118 u123 123) u128 128),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z1530,Z3957,Z1530,Z1530⟩⟩,⟨⟨Z498,Z2223,Z498,Z498⟩,⟨(R (R Z964 u81 81) u84 84),Z2782,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u18 Z1306 18),Z3325,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R (R Z1631 u31 31) u64 64) u160 160),Z4073,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R Z1631 u31 31) u64 64) u160 160)⟩⟩,⟨⟨Z612,(R u48 Z2345 48),Z612,Z612⟩,⟨Z1065,(R (R Z2909 u119 119) u128 128),Z1065,Z1065⟩,⟨Z1404,Z3745,Z1404,Z1404⟩,⟨(R u34 Z1810 34),Z4162,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z723,(R (R (R Z2620 u55 55) u59 59) u179 179),Z723,Z723⟩,⟨Z1182,Z2997,Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),Z3923,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z400 u71 71),(R u98 Z2145 98),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z814,(R (R (R Z2722 u55 55) u61 61) u181 181),Z814,Z814⟩,⟨Z1236,Z3177,Z1236,Z1236⟩,⟨(R u86 Z1541 86),(R (R Z4024 u45 45) u109 109),(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨(R u43 Z528 43),(R u48 (R u43 Z2230 43) 48),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u18 Z974 18),(R u86 Z2789 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z3491,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z4127 u45 45) u109 109),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z617,(R (R Z2377 u109 109) u112 112),Z617,Z617⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1426,Z3813,Z1426,Z1426⟩,⟨(R u98 Z1836 98),Z4167,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u48 (R u39 Z2019 39) 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z777,(R (R Z2646 u119 119) u123 123),Z777,Z777⟩,⟨Z1192,(R (R Z3016 u90 90) u114 114),Z1192,Z1192⟩,⟨Z1501,Z3938,Z1501,Z1501⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z2157 98),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z917,(R (R Z2750 u119 119) u125 125),Z917,Z917⟩,⟨Z1274,(R (R (R Z3200 u61 61) u64 64) u190 190),Z1274,Z1274⟩,⟨Z1606,Z4046,Z1606,Z1606⟩⟩,⟨⟨(R u79 Z544 79),Z2265,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1037,(R u86 Z2799 86),Z1037,Z1037⟩,⟨(R (R Z1390 u95 95) u123 123),Z3586,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z4131 u45 45) u109 109),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2960 u123 123) u125 125),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3866,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R (R (R Z1899 u97 97) u103 103) u109 109)⟩⟩,⟨⟨⟨Z275,(R (R Z2058 u103 103) u112 112),Z275,Z275⟩,⟨(R u48 Z795 48),(R Z2671 u50 50),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u86 Z1212 86),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z1513,Z3946,Z1513,Z1513⟩⟩,⟨⟨(R u65 Z441 65),(R u43 Z2174 43),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z960,Z2761,Z960,Z960⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z3225 u125 125) u128 128),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1623,(R (R Z4055 u45 45) u109 109),Z1623,Z1623⟩⟩,⟨⟨Z565,(R u48 Z2341 48),Z565,Z565⟩,⟨(R u86 Z1052 86),Z2897,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1395,Z3641,Z1395,Z1395⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4157,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R Z694 u142 142),Z2488,(R Z694 u142 142),(R Z694 u142 142)⟩,⟨(R u86 Z1126 86),Z2966,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1452,Z3900,Z1452,Z1452⟩,(R u34 Z1916 34)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076594 ok2076594)
