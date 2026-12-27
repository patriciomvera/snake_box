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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 12953460881) (lf 48934106587159) (lf 3326257)) (node (lf 5570256915) (lf 94300641436780481642561560) (lf 1859683) (lf 85772107743256)) (node (lf 102814874558603) (lf 106115221553312) (lf 13429788193594314358860) (lf 102266795671606)) (node (lf 127005338427527) (lf 7315628109) (lf 138555110105300) (lf 16241279054))) (node (node (lf 4765048839) (lf 102816619585683) (lf 66526426882073) (lf 3211591)) (node (lf 30238247673875) (lf 32989308600346) (lf 57181517660230) (lf 136349643374616)) (node (lf 8117414155484147122316) (lf 1679561) (lf 62129655578672) (lf 13087752250)) (node (lf 10994520702000933650442) (lf 1712209) (lf 136904768684216) (lf 16643981408))) (node (node (lf 5033385995) (lf 31339772796967) (lf 6241738779) (lf 3342697)) (node (lf 1253401) (lf 68723570860061) (lf 66528037642281) (lf 133051376877596)) (node (lf 53330676293649) (lf 5436416071) (lf 63779392733266) (lf 12885729344)) (node (lf 1450125) (lf 131955422757064) (lf 139104060407996) (lf 138554169589866))) (node (node (lf 5301985291) (lf 35737953558581) (lf 68725987057741) (lf 95667175669776)) (node (lf 7969822190145161576596) (lf 1135012671898730652) (lf 58830449360938) (lf 16912449571)) (node (lf 417827) (lf 58829174317131) (lf 66528306159669) (lf 15704342595)) (node (lf 1450033) (lf 6241853525) (lf 3293463) (lf 1450033)))) (node (node (node (lf 1204359) (lf 1080969475564880016) (lf 48384350765078) (lf 3277113)) (node (lf 14161191059) (lf 136902151184537) (lf 106994141370980030466244642) (lf 102264782405656)) (node (lf 1286173) (lf 680003) (lf 139104127639757) (lf 12214452278)) (node (lf 126456052375686) (lf 15906480331) (lf 66528305946681) (lf 827478))) (node (node (lf 13355901063) (lf 102266796662930) (lf 53332287234073) (lf 3162451)) (node (lf 47832446984211) (lf 102816351084699) (lf 128108608643239) (lf 100066027552796)) (node (lf 1269911) (lf 1630279) (lf 132507057660081) (lf 12483076154)) (node (lf 12550758539) (lf 62127843434569) (lf 68727329235005) (lf 16107044965))) (node (node (lf 13624500363) (lf 30790016974886) (lf 6174687258) (lf 3309933)) (node (lf 48932092911641) (lf 11658900734477227950108) (lf 136905372803303) (lf 12214255651)) (node (lf 10805813393) (lf 7047094345) (lf 63228495937586) (lf 133053792796736)) (node (lf 1941645) (lf 63227757764691) (lf 3195139) (lf 136355683172466))) (node (node (lf 5436088337) (lf 66524816023607) (lf 139103053717661) (lf 9664225296)) (node (lf 1269787) (lf 35738221944865) (lf 129758144512202) (lf 11677491246)) (node (lf 30239724216359) (lf 58829174300683) (lf 68727597867061) (lf 16241279043)) (node (lf 62126769446959) (lf 7852433429) (lf 3326241) (lf 62126769446959)))) (node (node (node (lf 1597587) (lf 63225878454323) (lf 53332287348821) (lf 3350935)) (node (lf 12013756563) (lf 136352328261784) (lf 133056612294850) (lf 10201186328)) (node (lf 3394471143134332141580) (lf 1728707) (lf 16980517101) (lf 126456051843126)) (node (lf 3825606697) (lf 14027432077) (lf 66528238829624) (lf 16241279062))) (node (node (lf 110511187435657) (lf 3825639475) (lf 136903762026649) (lf 3318163)) (node (lf 10268893331) (lf 846779546229620890) (lf 127008761233574) (lf 13087506460)) (node (lf 35736342732825) (lf 47834057990151) (lf 132506990543024) (lf 133053390143546)) (node (lf 129205167055019) (lf 62128917192781) (lf 68727262117948) (lf 128658296356966))) (node (node (lf 9731940491) (lf 101717107957927) (lf 6510321749) (lf 3309941)) (node (lf 101715094462601) (lf 139101174472891) (lf 131957033582792) (lf 639011)) (node (lf 12953329809) (lf 15638012103) (lf 134156727894226) (lf 1597518)) (node (lf 3288719403) (lf 63227757748243) (lf 3326211) (lf 3288719403))) (node (node (lf 936845489248239752) (lf 35737953542169) (lf 53332555800657) (lf 9664462864)) (node (lf 3959660571) (lf 35738154827808) (lf 1941613) (lf 11677728814)) (node (lf 56628540203047) (lf 112163810721930) (lf 112434676557187076642734132) (lf 16912449603)) (node (lf 62126769446929) (lf 14295916693) (lf 3260709) (lf 62126769446929)))) (node (node (node (lf 319495) (lf 63225878437907) (lf 66526963769431) (lf 3260741)) (node (lf 117108525703317) (lf 33539064422427) (lf 958565) (lf 126454038577176)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 62129722695729) (lf 136351656640566)) (node (lf 32438747488267) (lf 5436465227) (lf 136904835801273) (lf 15435874400))) (node (node (lf 221195) (lf 3825639445) (lf 136354006204568) (lf 3309923)) (node (lf 100615582834823) (lf 35738222026781) (lf 62129454243881) (lf 10469810204)) (node (lf 53330676293661) (lf 98531217821732469624815622) (lf 64329148555347) (lf 13087801408)) (node (lf 1548459) (lf 62128917192721) (lf 139104664395965) (lf 138553901154406))) (node (node (lf 13758603405) (lf 101167352135830) (lf 8389369933) (lf 3219847)) (node (lf 119307280490633) (lf 12953559197) (lf 59930565173291) (lf 15704342563)) (node (lf 106113677861009) (lf 15638143177) (lf 133605831098546) (lf 1597536)) (node (lf 96768768688294) (lf 1744981) (lf 3326223) (lf 96768768688294))) (node (node (lf 1812127763) (lf 66524816023593) (lf 53332488683600) (lf 131951059927056)) (node (lf 10537361555) (lf 106115288670369) (lf 68727060930637) (lf 131953073193006)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 139104933028053) (lf 827470)) (node (lf 16174686383) (lf 16443482325) (lf 3211559) (lf 16174686383))))) (node (node (node (node (lf 548875) (lf 16174817457) (lf 48934106488855) (lf 3162419)) (node (lf 10134659219) (lf 106115288719513) (lf 63229100089443) (lf 10200834072)) (node (lf 12550627475) (lf 869298094524989600) (lf 139104396091627) (lf 105565330604086)) (node (lf 127005875298439) (lf 3984911095072614334476) (lf 2039929) (lf 16643981390))) (node (node (lf 11208302727) (lf 133603213631667) (lf 66526963769429) (lf 3342663)) (node (lf 47830433718291) (lf 32438948806682) (lf 57181517660198) (lf 138548666662936)) (node (lf 8117414157133615890572) (lf 1745097) (lf 62129655382064) (lf 12482887738)) (node (lf 12550791339) (lf 53331750412365) (lf 2072701) (lf 16912449632))) (node (node (lf 11476770955) (lf 31339772796951) (lf 5570650139) (lf 3178861)) (node (lf 31338296188951) (lf 35738221977629) (lf 108807456308923179341512744) (lf 136349911810076)) (node (lf 10625612834976674545680) (lf 5973286983) (lf 63779392733234) (lf 126456722931776)) (node (lf 1941681) (lf 114912656949392) (lf 1139544861982818492) (lf 133057014022256))) (node (node (lf 5301985287) (lf 66524279136309) (lf 53332555702301) (lf 100065222246416)) (node (lf 7969822186296669536392) (lf 1581121) (lf 130307900334283) (lf 100067235512366)) (node (lf 811043) (lf 7181279307) (lf 68727329415253) (lf 15705071722)) (node (lf 35737416622121) (lf 7852466261) (lf 3244315) (lf 35737416622121)))) (node (node (node (lf 1597575) (lf 1466419) (lf 48384350666774) (lf 3309881)) (node (lf 10403111059) (lf 105565532897432) (lf 133606435250403) (lf 105563317338136)) (node (lf 33537319477275) (lf 811075) (lf 16980484331) (lf 12214517814)) (node (lf 3288670247) (lf 13758980237) (lf 66527500640313) (lf 15435874390))) (node (node (lf 13356032135) (lf 133053390700723) (lf 66526963769369) (lf 3293523)) (node (lf 47832446984199) (lf 103366643826858) (lf 127558852821190) (lf 102265050841116)) (node (lf 10738679958) (lf 47834058006599) (lf 132506789224625) (lf 126456320278586)) (node (lf 15772115115) (lf 62128917192783) (lf 68726792364093) (lf 16241279077))) (node (node (lf 909820593553113227) (lf 30790016974870) (lf 6174621722) (lf 3342701)) (node (lf 84122774184073) (lf 11658900736126696718364) (lf 132506789404873) (lf 12482723875)) (node (lf 12953329821) (lf 7047159881) (lf 134706483716307) (lf 136352327729216)) (node (lf 1062952877965000844) (lf 7718215763) (lf 3227907) (lf 138554706460786))) (node (node (lf 5436219409) (lf 31339772715033) (lf 139103053652125) (lf 13087408144)) (node (lf 32437539397651) (lf 35737953509409) (lf 129758144512170) (lf 13087653934)) (node (lf 56628003282983) (lf 99740291179273090748661770) (lf 112434676557187077582389332) (lf 16241942642)) (node (lf 62125695688721) (lf 14564368595) (lf 3178789) (lf 62125695688721)))) (node (node (node (lf 106662426919046) (lf 32439284424723) (lf 66526426882133) (lf 3178821)) (node (lf 14161240211) (lf 1531963) (lf 827491) (lf 10201251864)) (node (lf 121506840682651) (lf 1859779) (lf 16175177933) (lf 128655075131446)) (node (lf 7046832169) (lf 15906611405) (lf 66527433523256) (lf 16643981398))) (node (node (lf 109960827576454) (lf 4094074931) (lf 136903761928345) (lf 3162467)) (node (lf 100615582834835) (lf 102816283967642) (lf 1908841) (lf 10469621788)) (node (lf 53328528777241) (lf 56630151012359) (lf 132506722107568) (lf 136351925076026)) (node (lf 129204361715851) (lf 53331750395921) (lf 68726725247036) (lf 131956831289446))) (node (node (lf 112709673787531) (lf 101717107957911) (lf 6510321741) (lf 3342709)) (node (lf 119307280507017) (lf 12685107357) (lf 136355080093896) (lf 704547)) (node (lf 88521223381137) (lf 14564335817) (lf 134156727894194) (lf 704579)) (node (lf 3288719399) (lf 7718199315) (lf 3350935) (lf 3288719399))) (node (node (lf 936845490254913676) (lf 66524816023605) (lf 53332555800609) (lf 9664503824)) (node (lf 3959644179) (lf 35737886392352) (lf 68727060930667) (lf 11677769774)) (node (lf 56628003266567) (lf 1679437) (lf 139104933028083) (lf 16913031292)) (node (lf 11216124835161333628944) (lf 14832836821) (lf 3309861) (lf 11216124835161333628944)))) (node (node (node (lf 581639) (lf 92484965266054652776169490) (lf 53332287348761) (lf 3293509)) (node (lf 116558434312338) (lf 32439015923739) (lf 1892455) (lf 128653061865496)) (node (lf 8117288054694580748428) (lf 1646787) (lf 62129722499121) (lf 138550679928886)) (node (lf 58827831894059) (lf 5436465223) (lf 136905574121688) (lf 15704342624))) (node (node (lf 352267) (lf 7852204085) (lf 136354006106264) (lf 3342691)) (node (lf 12282159251) (lf 68723839311931) (lf 66527500755017) (lf 126454307012636)) (node (lf 35736342700049) (lf 126457260597442) (lf 64329148555315) (lf 12885540928)) (node (lf 1400973) (lf 101553901350691461164236816) (lf 139104597410012) (lf 131957099724906))) (node (node (lf 3154255883) (lf 101167352037526) (lf 8389369885) (lf 83572547584016)) (node (lf 119309428007061) (lf 16980123837) (lf 59380809351242) (lf 16107044899)) (node (lf 864779649611399312) (lf 15638012041) (lf 2007157) (lf 827459)) (node (lf 11812593834) (lf 5973385299) (lf 3162391) (lf 11812593834))) (node (node (lf 3422740499) (lf 66524816023577) (lf 53332488683552) (lf 133050571571216)) (node (lf 10537361547) (lf 106115490054320) (lf 13429788193594314408036) (lf 133052584837166)) (node (lf 88859811120682653817520134) (lf 6241787981) (lf 138555110105330) (lf 15435874382)) (node (lf 106114751783057) (lf 14832803989) (lf 3326247) (lf 106114751783057))))) (node (node (node (node (lf 9518817198302440800262) (lf 16174686353) (lf 47834326425623) (lf 3277107)) (node (lf 10403094675) (lf 136902151184567) (lf 106993846205060452603936802) (lf 95667712540696)) (node (lf 12550627467) (lf 581699) (lf 132507057873101) (lf 12214362166)) (node (lf 100067236438150) (lf 14027432139) (lf 66528306077785) (lf 16912449614))) (node (node (lf 13355786375) (lf 133602945163411) (lf 53332287332377) (lf 3162443)) (node (lf 47830433718279) (lf 103916399648939) (lf 57181517430822) (lf 10469269532)) (node (lf 1319067) (lf 1745101) (lf 62129386946608) (lf 12482953274)) (node (lf 11745452171) (lf 62127843434573) (lf 68727329366109) (lf 15435874405))) (node (node (lf 11476885643) (lf 31339772698647) (lf 6174687306) (lf 3244397)) (node (lf 48930482233367) (lf 68723839311925) (lf 108807751456828358694338600) (lf 138548935098396)) (node (lf 10625756950164750401552) (lf 7047028807) (lf 63779392602162) (lf 128655746220096)) (node (lf 1548429) (lf 1728595) (lf 3162371) (lf 136355548954736))) (node (node (lf 1215997189231296518) (lf 35737953558569) (lf 68725987057693) (lf 102264245534736)) (node (lf 7969822190145161576584) (lf 35738222010417) (lf 130307900334251) (lf 102266258800686)) (node (lf 1315106070263562274) (lf 7181295691) (lf 68727329415221) (lf 16107044931)) (node (lf 62125695688745) (lf 5973385237) (lf 3326235) (lf 62125695688745)))) (node (node (node (lf 1204363) (lf 32439284441139) (lf 47834259308566) (lf 3277117)) (node (lf 12013723795) (lf 136352328261814) (lf 128658297348290) (lf 10201096216)) (node (lf 51129505521691) (lf 1630403) (lf 15906726093) (lf 12214599734)) (node (lf 3825541159) (lf 14832771277) (lf 66528238960728) (lf 15704342614))) (node (node (lf 891803995751907463) (lf 133053122240658) (lf 103972048106303450790821912) (lf 3178841)) (node (lf 10256632912558071889926) (lf 103366643826842) (lf 127558852821158) (lf 105563585773596)) (node (lf 1318945) (lf 56630687899719) (lf 132506990739664) (lf 128655343566906)) (node (lf 15771984011) (lf 53331750412305) (lf 68727262249052) (lf 16643981413))) (node (node (lf 1206980094371930122) (lf 30790016876566) (lf 5503533082) (lf 3285391)) (node (lf 101715094462613) (lf 12953559227) (lf 136904835915977) (lf 12885426211)) (node (lf 10805780625) (lf 14027399367) (lf 134706483716275) (lf 138551351017536)) (node (lf 1433647) (lf 7718232147) (lf 3260675) (lf 138555109113976))) (node (node (lf 792721505079361672) (lf 66524279136297) (lf 138553297895628) (lf 9664315408)) (node (lf 32437539397643) (lf 35738154893360) (lf 129758144315562) (lf 11677581358)) (node (lf 56628540153895) (lf 129206375243915) (lf 112434528969722038816768052) (lf 16643981379)) (node (lf 35737416572945) (lf 14832804051) (lf 3195173) (lf 35737416572945)))) (node (node (node (lf 1105927) (lf 63225878470707) (lf 48934106603545) (lf 3195205)) (node (lf 14161436819) (lf 33539064487979) (lf 860261) (lf 10201333784)) (node (lf 121506572230805) (lf 598083) (lf 16980484301) (lf 131953610063926)) (node (lf 7046897705) (lf 15906480269) (lf 136905641238745) (lf 16912449622))) (node (node (lf 109961364447366) (lf 7852171315) (lf 136354006204616) (lf 3228003)) (node (lf 10268893319) (lf 1548349) (lf 66528037642343) (lf 10469687324)) (node (lf 35736342732817) (lf 98530627489893313900199942) (lf 1085497268139327664) (lf 138550948364346)) (node (lf 129205167022219) (lf 62128917192777) (lf 139104664527069) (lf 133056342933606))) (node (node (lf 10537246859) (lf 100617327796375) (lf 8389402717) (lf 3252619)) (node (lf 119307817394325) (lf 16980091067) (lf 136355549880520) (lf 786467)) (node (lf 106113677893785) (lf 15638077641) (lf 134156727763122) (lf 1597526)) (node (lf 3154468903) (lf 102158438002440724053245970) (lf 3244301) (lf 3154468903))) (node (node (lf 936845490254913672) (lf 66524279119897) (lf 53332555735073) (lf 126453501706256)) (node (lf 3959644171) (lf 106115557171377) (lf 62129722712141) (lf 126455514972206)) (node (lf 56628540137479) (lf 5436448843) (lf 136905641320661) (lf 704590)) (node (lf 12953460911) (lf 16443449557) (lf 3326245) (lf 12953460911)))) (node (node (node (lf 2617434119) (lf 92487031301390908245950482) (lf 66526426882121) (lf 3342661)) (node (lf 116558702747794) (lf 32989308665898) (lf 57731273482311) (lf 131951596797976)) (node (lf 8117414157133615939732) (lf 1679555) (lf 62129454063665) (lf 105565599039546)) (node (lf 58827026554891) (lf 5302214727) (lf 136905574121656) (lf 16107044960))) (node (node (lf 614411) (lf 7852236853) (lf 6241804363) (lf 3211625)) (node (lf 12282159239) (lf 33539064504349) (lf 66527500754985) (lf 128653330300956)) (node (lf 53328528744465) (lf 109964519030918) (lf 64329148424243) (lf 12885606464)) (node (lf 1941675) (lf 132505178579089) (lf 139104597409980) (lf 133056611369066))) (node (node (lf 3154255879) (lf 100617260679318) (lf 68725987057749) (lf 85771570872336)) (node (lf 6789122479188201341064) (lf 139101174472861) (lf 59380809351210) (lf 16241279011)) (node (lf 319523) (lf 1663051) (lf 68727597867123) (lf 15435874371)) (node (lf 11812593830) (lf 6241820755) (lf 3211543) (lf 11812593830))) (node (node (lf 5570224147) (lf 66524279021593) (lf 53332488618016) (lf 136349106503696)) (node (lf 12550643867) (lf 106115490054304) (lf 13429734148749317144652) (lf 136351119769646)) (node (lf 100617059360903) (lf 7315529805) (lf 136355885498580) (lf 15704342606)) (node (lf 132504104607919) (lf 16443416725) (lf 3309867) (lf 132504104607919))))) (node (node (node (node (lf 1138823) (lf 132504104607889) (lf 48384350765126) (lf 3309875)) (node (lf 12013707411) (lf 136901614297241) (lf 106994141352965631956762658) (lf 100065759117336)) (node (lf 837755303000948874) (lf 614467) (lf 16175177963) (lf 13087719478)) (node (lf 126455515504774) (lf 14832738507) (lf 66528306077753) (lf 786518))) (node (node (lf 11208417415) (lf 133603213598867) (lf 66526963769417) (lf 3244369)) (node (lf 47832447000599) (lf 103916399648923) (lf 56631426072614) (lf 95667980976156)) (node (lf 1319063) (lf 116561924391106) (lf 132507057856721) (lf 12483035194)) (node (lf 15772016811) (lf 53331750412361) (lf 68727329366077) (lf 15704342629))) (node (node (lf 13624369291) (lf 30239992635415) (lf 50583038410778) (lf 3260781)) (node (lf 48932092846103) (lf 68723839311901) (lf 108807751488355205353373736) (lf 11677319203)) (node (lf 10805813401) (lf 5973352521) (lf 522480785270915122) (lf 131954281152576)) (node (lf 1941693) (lf 5839167571) (lf 3187075) (lf 138554572243056))) (node (node (lf 1216014781417340934) (lf 35737953558553) (lf 68725718556701) (lf 105562780467216)) (node (lf 7969822190145161560200) (lf 35738222010401) (lf 129207851638955) (lf 105564793733166)) (node (lf 1368103) (lf 5302214667) (lf 68727597867093) (lf 16107724912)) (node (lf 35737416622097) (lf 7852499029) (lf 3293473) (lf 35737416622097)))) (node (node (node (lf 1597579) (lf 63225610018867) (lf 1777753) (lf 3326269)) (node (lf 14161207443) (lf 136351858475160) (lf 133056343859394) (lf 13087473688)) (node (lf 3394471143134332141588) (lf 1663171) (lf 139104396091597) (lf 12214640694)) (node (lf 7046766631) (lf 15906513101) (lf 66528238960696) (lf 16107044950))) (node (node (lf 84122371432583) (lf 133053390676114) (lf 103972048137830297449857048) (lf 3211609)) (node (lf 10256777027746147745798) (lf 103366643761306) (lf 127558852591782) (lf 10469531676)) (node (lf 18143888220177) (lf 56630687948871) (lf 132506990739632) (lf 131953878499386)) (node (lf 102816082649227) (lf 62127843434513) (lf 68727262249020) (lf 16912449637))) (node (node (lf 86321394720907) (lf 30239925518358) (lf 1810525) (lf 3277173)) (node (lf 119307817394327) (lf 106115557187741) (lf 136905372803273) (lf 548899)) (node (lf 12953329817) (lf 14564270279) (lf 134706483585203) (lf 639043)) (node (lf 26941189349415) (lf 5839151123) (lf 3293443) (lf 26941189349415))) (node (node (lf 936836693155217544) (lf 66524279136281) (lf 121510263619740) (lf 9664380944)) (node (lf 1946378251) (lf 35738154893344) (lf 129207784521898) (lf 11677646894)) (node (lf 30239724199943) (lf 128656552321218) (lf 112434676543674628493180980) (lf 16644595832)) (node (lf 62126769446953) (lf 16443416787) (lf 3227941) (lf 62126769446953)))) (node (node (node (lf 188423) (lf 63225610002451) (lf 53332287348809) (lf 3227973)) (node (lf 86321931657363) (lf 33539064487963) (lf 893029) (lf 10201374744)) (node (lf 121506572230797) (lf 630851) (lf 1974385) (lf 133053121708086)) (node (lf 1400875) (lf 44535523139655) (lf 136905641238713) (lf 827488))) (node (node (lf 1812045835) (lf 4094107701) (lf 119311240331416) (lf 3260771)) (node (lf 12282175639) (lf 35738222026805) (lf 62129454243913) (lf 10469769244)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 1990771) (lf 12885450816)) (node (lf 1450155) (lf 53331750363153) (lf 139104664527037) (lf 136354877866086))) (node (node (lf 10537279629) (lf 101167352135846) (lf 6510321693) (lf 3187075)) (node (lf 101715094446217) (lf 139100906021021) (lf 1925227) (lf 15435874339)) (node (lf 106113677893777) (lf 14027399305) (lf 1099011914909499570) (lf 786499)) (node (lf 26391433527334) (lf 116562394103954) (lf 3162383) (lf 26391433527334))) (node (node (lf 1204243) (lf 35737953443865) (lf 53332287299617) (lf 128652524994576)) (node (lf 10404224881745549475850) (lf 106115557171361) (lf 68726792478797) (lf 128654538260526)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 139104664576213) (lf 786510)) (node (lf 11879702673) (lf 14564368533) (lf 3162407) (lf 11879702673)))) (node (node (node (lf 4764917767) (lf 92487031319405306755432466) (lf 48934106505241) (lf 3162439)) (node (lf 1237015) (lf 32989308665882) (lf 57731273482279) (lf 133051108442136)) (node (lf 8117414157133615939724) (lf 1745091) (lf 62129655578704) (lf 12482797626)) (node (lf 58827831861259) (lf 43985767317574) (lf 136905573990584) (lf 16241279072))) (node (node (lf 2885902347) (lf 1499191) (lf 6241804315) (lf 3309929)) (node (lf 819738705199775878) (lf 68723570860085) (lf 66528037642313) (lf 131951865233436)) (node (lf 53330676293657) (lf 1646665) (lf 63228563054643) (lf 12885688384)) (node (lf 1548465) (lf 132505178546321) (lf 139104597278908) (lf 136355146301546))) (node (node (lf 5301985297) (lf 1515577) (lf 53332555767837) (lf 9663963152)) (node (lf 7969714099905612644488) (lf 16980091037) (lf 59380809154602) (lf 16643981347)) (node (lf 352291) (lf 5302231115) (lf 66528306159701) (lf 15436636262)) (node (lf 11745444006) (lf 7852433491) (lf 3277079) (lf 11745444006))) (node (node (lf 3422773267) (lf 94300641405253634983526424) (lf 53332220182560) (lf 138548129792016)) (node (lf 102814874558611) (lf 106115489988768) (lf 13429788191944845590604) (lf 138550143057966)) (node (lf 127005875364007) (lf 5436448781) (lf 138554908754132) (lf 16107044942)) (node (lf 132503030849681) (lf 48934106587207) (lf 3244337) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9a3e7c49709fd 0x199a3e8c1eb03e2 0x1f4e3e8866103d2 0x1e0c3eac3ab073d) (w 0xc9a3ebc7c50f42 0x12d43d047d986a6 0x122c25547db8f32 0x1f7e25a858c8fbb)) (q (w 0x1f863d983b90ce9 0x59430d86310be5 0x13a23f2c3190fc7 0x1f623f3c30f0626) (w 0x195432247e9870a 0x59427f85ef0fd7 0x13fc3f586168fdb 0x6c40ef44ff8632))) (q (q (w 0x1fbe0b881d68fd7 0x1fc605c817d04b5 0x1afa3f9c1e905e5 0xae435f47f588ae) (w 0x1fe604f82588fef 0x1fee253816704b9 0x14923fec41908fd 0x1ffe179847f0b16)) (q (w 0x180a400c2270025 0x8742f586038cae 0x9a4124421d82ca 0x201615d82ec9007) (w 0x201e0f284c10a41 0x76a404c0230069 0x20360d3880b83f2 0x203e0dc81bd0b79)))) (q (q (q (w 0x1552408c5030a59 0xb3c39a48138ae6 0xb5c38e48158e9a 0x4a40ac81505ba) (w 0x1dcc00948178eaa 0x206e39c80129033 0x4a40ec7590025 0x6fc180481f8e42)) (q (w 0x70c17f482185fa 0x209616d85c11047 0x4a413c17f03b1 0x7d417f48298e0e) (w 0x1e4a416c2db1057 0x20be39e870b04d2 0x1c62418c17f04b9 0x20ce386870b0832))) (q (q (w 0x1c3439f82690f41 0x20de1438258906b 0xc6241cc2cd0e01 0x174c2fa483b8c26) (w 0x8e43f145d382ca 0x9440ef42398632 0x167a2fac1a30556 0x6dc15547e38ae6)) (q (w 0xab241ec2cd05f6 0x114155483f85a2 0x163c3d64841855a 0x15cc2a94843892a) (w 0x211e24584ea908b 0x1f1a424c17f03b9 0x166a425c7b90992 0x13243c5484d8ae6))))) (q (q (q (q (w 0x143c298484f8f1e 0xb6c10182fe90a3 0x21560bf84ae90a7 0x1ed242bc17f03bd) (w 0xae43624859879a 0xb1c178485b8576 0x1b0415c873090bb 0xc3418984b090bf)) (q (w 0x218e25a84a490c3 0x2141fd81150139 0x219e3a8801290cb 0x134a434c4830f35) (w 0x21ae298852f06aa 0x21b6059822104b1 0x21be1a983590a65 0x3c02384ed0921))) (q (q (w 0x1bbc20c86fc90e3 0x1adc22d87a290e7 0x6e40e384ec90eb 0xb040cd82a090ef) (w 0x21ee0f382f290f3 0x14ba021c04300d9 0x82c155487d89e2 0x68c0ed487f832e)) (q (w 0x220e32b85c49103 0x22160b280050bd6 0x12cc2c74887833a 0x222e2af85909113) (w 0x272446c42b0b21 0x1714002488f87ee 0x156c2d745c58b8e 0x224601181dc8b8f)))) (q (q (q (w 0x224e13382690d41 0x2256399819b0df9 0x225e37182690dcd 0x223244cc55d0b61) (w 0x5c4253488d84de 0x85415987269137 0xd541e1489d8416 0xbca44fc52f0a62)) (q (w 0x140c27548a184d2 0x22962ad85ba9147 0x1e72453c3f908dd 0x6c40ed48a983e2) (w 0x156c15a85be9157 0x22be28185ba915b 0x16fa452c4f11149 0x22ce22788b18ab6))) (q (q (w 0x6e445ac1bf03b5 0x22e610a829e916f 0x1a4a45dc19b09bd 0x8fc417826f029e) (w 0x22fe27885c0917b 0x132c29648c1856a 0x2316278852c9187 0x18a2463c3f90b81)) (q (w 0x232630986298cae 0x1282465c55b0b21 0x195c31248cd8966 0x233e25985928c4b) (w 0x79c33c48d18a66 0x7340f488d38df2 0x234e3e988d291ab 0x16ca46bc1670499)))))) (q (q (q (q (q (w 0x9bc3a548d989e6 0x2376279852291b7 0xc9a46fc2c10d59 0x1140ed48e187e6) (w 0x239602f873a91c7 0x972269c4d30a59 0x15fc2cd48e78416 0x23ae210859091d3)) (q (w 0x1682476c20b0565 0x13442cd48ef8966 0x23ce0d981de91e3 0xc0247ac68f0025) (w 0x220c30948f783c2 0x2212309c319000a 0x1602441c20d0426 0xa3c17e48f98b72))) (q (q (w 0x23f6240855291f7 0x167247fc22304b9 0x88c15949018966 0x241616682ae9207) (w 0x16ea483c2b50b81 0x3c435a490987ea 0x24361a7833c9217 0x1542487c3b908fd)) (q (w 0x16fc37f491187f2 0x245611185589227 0x111248bc55d0b21 0xf34224491988aa) (w 0xd7c1b386129237 0xd541a684ae923b 0x24860e385ba923f 0x1522491c2c705dd)))) (q (q (q (w 0xf3438549258536 0x24a627984da924f 0xbf2495c4c90a65 0xe64225492d82aa) (w 0xf3c1e38612925f 0x24ce25985329263 0x9ec179859303c2 0x24de1b284e0926b)) (q (w 0x60449cc1a50025 0x14bc28983269277 0x10ac2c9493d90de 0x1154225493f896a) (w 0x250e17485b29283 0x16844a2c50b0b01 0x15442ac818504a2 0xc8c1a883d7095a))) (q (q (w 0x122c275833d121a 0x251e28384d4921b 0x167c4a349498aea 0x15442a983eb04a2) (w 0xf5a4a3c3271292 0x25142a8494b8dd6 0x251c19184cd1296 0x1bac25584b1030a)) (q (w 0x4b417749458916 0xdb44868944928f 0x122c37584ef09d6 0x6d4114436d801a) (w 0x34245836d0ab2 0xeac28386f8921b 0x252e43b82fc928b 0x102a4a6c20b0495))))) (q (q (q (q (w 0x534095494f814e 0x254e4a2847e92a3 0x208a4aac09f0815 0x10844a7495790ee) (w 0x1bd434286ef065e 0xf024acc6e3121a 0x13c036806f0a52 0x255e4ab86e68a53)) (q (w 0xeb423f812d0282 0x255437889510cc2 0x1bbc378832f10e6 0x1bb448686f512b2) (w 0x81c37349558b06 0x18e424484a092b3 0x141c478495b8c62 0x10c4053868492bb))) (q (q (w 0x1bbc197895f8816 0x1b8c2ba895d081e 0x255437e49618dea 0x255648686ed12c2) (w 0x257a4b1c3ab0a3d 0x1b8c2ba895d081e 0x259622b847a92bf 0x255a4b3c0fb0d4e)) (q (w 0x4b407d86a70272 0x4cc07d86a692af 0x21cc4ab896692d3 0x1bbc197895f0de2) (w 0x243437a86ed12aa 0x25560d6836c921b 0x1a9a4abc3a708fd 0x4f409986610a52)))) (q (q (q (w 0x1a1401a8953025a 0x257420784310de2 0x255437683250aea 0x257e4a986ec8a53) (w 0x257a4b5c44f08f5 0x4aa4afc6f110e6 0xcbc205896d813e 0x4b437a86ef0dda)) (q (w 0x257e4af86f110e6 0x254a294c9550a52 0x10c4378868512d2 0x25542ba895d081e) (w 0x1bc4439896692ab 0x1b9c141894a92cf 0x1a1407d86a70272 0x259c378812d12d2))) (q (q (w 0x243429486ed12aa 0x15442ba895e8a53 0x12402384e306da 0xcbc205436d8a52) (w 0x1a1405386ed0a53 0x257437a840f0862 0x15d42a886ef0916 0x255622a85ac921b)) (q (w 0x1bc24b3c46508f5 0x156c2bb86ff12aa 0x257c04889698aaa 0x1bac1b6801309e2) (w 0x6f4277490d921a 0x1b8c112896892bf 0x13c44af848b121a 0x2436375836d0026))))))) (q (q (q (q (q (q (w 0x24344afc6eb06e1 0x1a9a1b6c36d064a 0x115422b86ff05ae 0x244e22a8913121b) (w 0x4fc37382851295 0x254c378494b825a 0x2584378894b0dda 0x103c21886850dda)) (q (w 0x3824a5c57512ba 0x1bfa4a9c685013e 0x25562ad857712aa 0x244a4b0c45508f5) (w 0xb3c4964913889e 0x187630e831892d3 0xe7c308896f8746 0x12ec0bb891d0bf6))) (q (q (w 0x128425383cf097a 0x25542a88481080e 0xf6437986c70dd2 0x11d42254971865e) (w 0x13c44b84973873e 0x25c637686ef002a 0x2554489894508f1 0x25542aa822909e2)) (q (w 0x8fc376800909e2 0x1bc437e887312e2 0x251637a836d1296 0x1c4a2832512bd) (w 0xac256494586da 0x15444a484ab1297 0xdb61b689450916 0x166a068c0d100d9)))) (q (q (q (w 0x12d425049458a4e 0x25c60da88009293 0x92a4bac3a1073d 0x11ea4bbc0a704de) (w 0xa1c2cf4979827e 0x25f6160829e92f7 0x148a4bfc2ab0dc9 0x103c23c49818756)) (q (w 0x96401381869307 0x1434193498584ae 0x25fa1b6c6eb06da 0x101a4bfc2b50576) (w 0x26263768987865e 0x1bf425a89630dd9 0xc9c1f583ef11e2 0xdb427886eb0a1a))) (q (q (w 0x262e37886f90dea 0xc9c1f783eb12b9 0xdb4375898b0a0a 0x2574439898892bb) (w 0x1bd41b686ef078a 0x24842df495d8de2 0x15cc19383ed1313 0x185c18c498b8a12)) (q (w 0x26361ae84448c2f 0x122c1e281bd09de 0x262c37f845512ba 0x262e37886eb06da) (w 0x12ac256802b0679 0x12aa4c8c4b3131f 0x21cc203499389aa 0xca41b683c50dde))))) (q (q (q (q (w 0x2574245898b1326 0x13242cd436d8de2 0xdb6283836c92bb 0x13b24c5c5730b75) (w 0x504330499386ba 0x2474054840c932b 0x122425381751262 0xc6430d86310c72)) (q (w 0x1f5420b841106ce 0x265e1d5832f08f2 0x16824ccc3ab08f1 0x2676143899b89a2) (w 0x1bb24cfc55b0b61 0x265c37149a19332 0x267437986c70dd2 0x2664207841b0d0a))) (q (q (w 0x1be437a86f108aa 0x12824cbc6ed0dde 0x14dc4cb499d8902 0x1bac193837309ae) (w 0x103c4d086f09347 0x15cc4c588f1089e 0x1be41b689a30dfe 0x268e30d83189343)) (q (w 0x15424d2c4810aa1 0x156c2c649a78b02 0x1bd425a84810aa2 0x252437a49a98df2) (w 0xcbc4d489ab8df2 0x1bf437a88730dda 0x26864d086f10dde 0x131a4d4c3bd0a61)))) (q (q (q (w 0x63e25084a7031e 0x262c2de838710ed 0x256c30d49ad8ae6 0xf1c29683190966) (w 0x11e420383a1074e 0x1bcc36386e9065e 0x11541b984d70a6e 0xc9c4d686ff0de2)) (q (w 0x256e377836d0dd6 0x18e431f8489031d 0x104418c861b0c62 0x1bbc197895b082e) (w 0x1b1c37486f10dda 0x1bd426b85370de6 0x26842c1851706e6 0x225a4adc6eb064e))) (q (q (w 0xbbc205825f0ff2 0x153415a86e70282 0x1a9c2dd85c105ba 0x11e422a84570dfe) (w 0x19843778873065e 0xef437684e90de2 0x134c1d08385071a 0x1bd41b6895b0dfa)) (q (w 0x1fe64d086eb064e 0x1f52464c8c90631 0x1bb44cb832f06be 0x1bbc37a85370df2) (w 0x166c1d0898292b7 0xcbc25084b30a5a 0xdb426b895b0dda 0x1fe42ba85510902)))))) (q (q (q (q (q (w 0x1bc422a86f50dde 0x260e078844a92b7 0x21dc372899786ba 0x113c23486a705aa) (w 0x256c37f898b0b7a 0x256e3fc857506da 0x26624d0c7df0df1 0x268437a49ad88aa)) (q (w 0x26be27c851e9343 0x13ac274804906e1 0x18c432484fc9363 0xe8c30dc3190c36) (w 0x1bb44d68479074e 0x115426b86f30dd2 0x26ce19789488c93 0xcbc2a884811355))) (q (q (w 0x16ec37f49ab8dea 0x26de2278455136b 0x26e626983a108f2 0x1bb437888731356) (w 0xdb44ad86ef0dfa 0x12041ae84e89357 0xf6432489549377 0x1bc443985770dfe)) (q (w 0x19264ad87f91356 0xab23fcc44f08f9 0x14ba4aac0fd059e 0x113c23c495b8966) (w 0x26f6197839e9357 0x16324dfc32f0fa9 0x1bac4c788730966 0x1244af49c18dfa)))) (q (q (q (w 0x122c2748847064a 0xa724afc64906da 0x1b9437389c38576 0x165c0db81ab05f6) (w 0x269c4c7820b032e 0x6e42a885c10dfe 0xc9c1c388470ab2 0x122c27486eb12be)) (q (w 0x14b2324c64906da 0x99c179495f8992 0x9640138256938b 0x272615086e4938f) (w 0x123a4e5c2850b3d 0x21c04e448f8626 0xf5e18883d6939b 0xcf219dc30d0675))) (q (q (w 0xc3c1b8433d861a 0xdbe187836e86e3 0x234a3f4c30f0fd1 0xfe447c48d385c6) (w 0x130e24a84c291f3 0xce22b7c4990add 0xc1c1b54339860a 0x131624a84c486d7)) (q (w 0x15c2263c495098d 0x12642b645718932 0x15ae24c856a8adb 0x86a10fc161043d) (w 0x5740bb421b82c2 0x13ee24b84fa82ef 0x13f2280c4970a01 0xc241ea44fd892e))))) (q (q (q (q (w 0x6860af81a087ab 0x5e20bdc15d02f5 0xc1419b417982ba 0xcd61828334866f) (w 0x1212243c163090d 0x58c244448582c6 0x20e614188388913 0x87245ec8bd0f25)) (q (w 0x57c443421d82c2 0x2476183891c910f 0x253a498c3091261 0x173c002494f8836) (w 0x17462e880048b9f 0x122e4c5c90009 0x173400245cb8b96 0x17362f58164800b))) (q (q (w 0x5922f5c5ed02c9 0x17c40b245ed8bde 0x5962f981648bdf 0xc622f8c6150631) (w 0x195c31943198c32 0x185632b861e8be7 0x176a2ebc6570bad 0x195c2fb45db8cae)) (q (w 0x172632c85c88bef 0x17c22f5c6590bd5 0x195431a45f18cb2 0x172e32a85ca8c33) (w 0x185a2f6c6550bd9 0x193431b46178caa 0x18ce32686468c3f 0x17ba002c64d0009)))) (q (q (q (w 0x193418c45ef8c9a 0x178631885e08633 0x18aa2f3c6310bcd 0x18c42e7462b8c62) (w 0x18c631889a28b9f 0x17922ecc6110bb1 0x18442f445e58c22 0x17ee30885fa8bd3)) (q (w 0x183a300c6110c01 0x18442e8460f8c22 0x121e18584868ba3 0x1222242c30b0909) (w 0x124c24344898616 0x12162498484890f 0x1232244c4930911 0xc4c00946118626))) (q (q (w 0x18de3af80128c6b 0x4a323c76b0025 0x1ac4009464d8ece 0x195e3b780128cab) (w 0x4a32cc7630025 0x11443846b18cd6 0x1074209863090e3 0x273e04a83d69347)) (q (w 0x25f24dec3651379 0xae4177497d81e2 0x274e1b2844493a3 0x1f924eac3930a61) (w 0x12f43f249d7868e 0x6e415649d98976 0x173c30349db8566 0x277601c89308c0f)))))))) (q (q (q (q (q (q (q (w 0x1562488c3ed1221 0x6824efc55307de 0x20ec2fe85c501e6 0xcc419583810c62) (w 0x1384222844d0076 0x1ba4379839f09b6 0x16fa4f0c3650d8e 0x3f415649e3838e)) (q (w 0xb0422d85b293cb 0x27a62ba895c93cf 0x27ae198832b0c25 0x1f924f6c2d905fd) (w 0xf144d249ef897e 0x27ce24084da93e3 0x96a4c8c4811321 0x64c2e949f58306))) (q (q (w 0x27e61e2855493ef 0x9624fdc0e90899 0xbc24fec2250176 0x132429989ff83c2) (w 0x280e16885c09403 0x2472502c55b0aa1 0xca41cf4a0787a6 0x25f429e84489413)) (q (w 0x82c2a2453d8b62 0x283627884e89417 0x1022507c25f05f5 0xe42264a11814e) (w 0x285613785909427 0x18fa50bc32b1239 0x18f42614a198c62 0x1bfa50ec5eb1437)))) (q (q (q (w 0x13e43f24a1f8aba 0x288e16682fe9443 0x13cc28f4a258406 0x28a61e686ee944f) (w 0x14ba515c5791311 0x156c2cf4a2d8a0e 0x28c62d8825f145f 0x14f2519c2bb05e1)) (q (w 0x128229ec45b01e2 0x15744da4a35865e 0x82c15649b58ab6 0x151251cc0e9146f) (w 0x15f42dd4a3b8486 0x113c4f189b6947b 0x1bac1938577147f 0xeac37d84791483))) (q (q (w 0xec4984a438df2 0x278427087d50662 0xeac36386f306ca 0x1bdc24589c093c3) (w 0x18c431c848713c2 0x163423c84bf08a2 0x1bf437486f30dde 0x126c37683ab0df6)) (q (w 0xdcc37c86fd1342 0x234a4d0c6ed1486 0x148c37381e100e6 0x13c41ca838f05ba) (w 0x115c4db85bf0d4e 0x1be41d58479089e 0x291e1c384e8948b 0x290c4d0855b1489))))) (q (q (q (q (w 0x265417849a18dda 0x14bc29681e1077a 0x1a9c15a82dd0dce 0x143c22784570b82) (w 0x290e1d0852c932b 0x2656287899508f2 0x18c4243832d080d 0x15440b285f3078a)) (q (w 0x1b9c24082730b9a 0x1a9c27882dd09b6 0x114c22b89b70b7e 0x1b1c37486f3089e) (w 0x126c2614a458df6 0x17c42a8863d091a 0x11141a483a3078a 0xf642bb8a4508f2))) (q (q (w 0x12cc0ca8995064e 0x1bdc1b285910b1a 0x1bb437486f30dd6 0x1a9a4cac5170df6) (w 0x113c22b85c105be 0x122c2a589b8948b 0x26324dcc64906da 0xf144dc84e9148a)) (q (w 0x1bf44ca836d0c92 0x27aa4cac6ef0df6 0xf1414f840701e6 0x12044ef85510416) (w 0x137c26d8327033e 0x13c428786e5056a 0xf9c4db89130b7e 0x1bcc375844f08a6)))) (q (q (q (w 0xd942ad86c70dd2 0x291628084da9227 0x154430b84810c8a 0xf141e383a70746) (w 0xd94489844508f2 0x145c37f86e90de6 0x291c4d849138ab6 0x1bdc1b689b9115e)) (q (w 0x1bbc4ca855b1226 0x1bec37f86ed0dd6 0x26e627889f2932b 0x11ea4f9c2df0b81) (w 0x6fc2984a498272 0x232646483d49497 0x268637f89951341 0x2436227890d0b81))) (q (q (w 0x97c1058259112d 0x17042c8854505ba 0x1bbc204809f136a 0x293603c85d0912f) (w 0xd9426f844d007e 0x247450985d0949f 0x293c242854900f6 0x1a9c31c889709e2)) (q (w 0x114422b86310c3a 0xcac198844f08a6 0x101c2048479065e 0x1ba437986f90756) (w 0x1bbc1e686ed0d8e 0x114c527861c912f 0x1024222832b0662 0x1bdc1ec8365080e)))))) (q (q (q (q (q (w 0x13c42878503064e 0x1b1c37486f30dd6 0x9ec4a984089427 0xb74373859104be) (w 0x26d42e086a707fa 0x113c22b89b7147a 0x1bf41e68a130a6e 0x11e24a9c6f10dda)) (q (w 0x26d62038445072e 0x1bbc1e6889712a6 0x254e37e86ed0de2 0x1f5419cc01b0671) (w 0x16340ca84c2936f 0x291424185390b22 0x17c430b863d0c8a 0x29461b289d30796))) (q (q (w 0x26d24a9c9530dfd 0x254c4d04a53879a 0x174431149538de2 0x26dc1e980390036) (w 0xf4e222844b0faa 0x188e234846b064d 0x12042a449a18b82 0x26364c684e894ab)) (q (w 0x295e324848b078a 0x254e378887312a5 0x1be4378840f1331 0x296e2e9864a94b3) (w 0x1bf4378840f112d 0x29761928434912f 0x296444b86fb1482 0x225e37f86ed0de2)))) (q (q (q (w 0x1bdc514ca2913a5 0x14c2520c6ff0a06 0xeb43308a59840a 0x298623c8a5f8742) (w 0x2982484c3f31211 0x290620786f11482 0x26961b289a509b5 0x1bdc193857707d6)) (q (w 0x1bac278836d0a1e 0x2996484843494c7 0x1bb452086fb14c6 0x29064a988970dfe) (w 0x284e37783cd1425 0x14dc50989091479 0x103c4ca4a13881e 0x225c520844f1426))) (q (q (w 0x1bfc37686f112a6 0xe7c3108338912f 0x254e21384710be2 0x11e41d383a314a1) (w 0x284e09f82ee932b 0x130429281910b1d 0x163c25a84849483 0x59411982370a86)) (q (w 0x13e431886391482 0x109c21185ad0b62 0x29061d5855d1332 0x2904528c4f30b59) (w 0x254a520c4550aba 0x15042c883cd087a 0x594242856104e6 0x130425f86310c72))))) (q (q (q (q (w 0x114c1d5851f096a 0x290444b495388a2 0x1bcc37486c70dfa 0x1b9c3e987fe94c7) (w 0x1a9c342815502a6 0x11f423f84570856 0x21cc4cc4a67825a 0x1b9c16e82fe94d3)) (q (w 0x13c4291895303c2 0x298c1918537147a 0x1a9c22783ab14ce 0x290437f8a6908ae) (w 0x1bcc37486c70dfa 0x29060c5816492a7 0x1f7c25185250ac2 0xeac4db84b50906))) (q (q (w 0x113401c8a4c936f 0x6c4db83cd0812 0x21cc4a983650faa 0x17c4318861d0c42) (w 0xcfc534845308a2 0x1bcc1d58a6714c6 0x254e37e86c70dd2 0x298227ec64509f9)) (q (w 0x23124dbc6ff0a06 0x16342d68a4d8966 0x11e41d089b70aba 0x8dc0ca8164936f) (w 0x245c318858d0b62 0x274c4ca83cb0aba 0xe9c1d189b70dee 0x1ba4379887308f2)))) (q (q (q (w 0x254c37c86fd0d8e 0x26de2408542932b 0x2562530c20705fd 0x1bda4acc531126a) (w 0x1ba42788503149e 0xc8c51e4a4f8d8e 0x54c4ac8684947b 0x11fc1d083ad0cc2)) (q (w 0x293c51e8897025a 0x101c198832b0c3a 0x1bcc37783cd0812 0x113c37e85370dd2) (w 0x115c353845108a6 0x1be44ca84550dfe 0x26c244bc87312a6 0x2041ea49538642))) (q (q (w 0x14b24acc9191282 0x14ba4cac351069a 0xe7a51ec53106aa 0x254c52b43398672) (w 0x269a4a9c6eb0916 0xe42254a4f8916 0x129c00e891d0b8a 0x20ec31c84890816)) (q (w 0xf3c23c83a30c62 0x295e19789b5078e 0xcfc5278a638dea 0x135c281836d0646) (w 0x1bec36386e90de6 0xf1453486f9112e 0x293e43986ef136a 0x299e19880170815))))))) (q (q (q (q (q (q (w 0xfc1d383a31262 0xd9422584df08f2 0x1bcc2788a4f0dee 0x21cc37789b50d8e) (w 0x295c24586f4949f 0x1924190833f1362 0x1ba437986eb09ae 0x26d41e286fb0d8e)) (q (w 0x29a601c85c494af 0xe9c1d1883b14ce 0x1bdc1b2844b08f2 0xf3c1e38a4f14ae) (w 0x1ba437986ef136a 0x293e43988970d8e 0x13a252bc7dd0ded 0x8ec2b74a6b8916))) (q (q (w 0x1f52536c58d0b26 0x295a537c407087a 0x1bec37a848713c2 0x1ba437986310c72) (w 0x193c53684b3065e 0x29bc194832b0632 0x115422986e90de6 0x244c4e049e188a2)) (q (w 0x121c31c8631067e 0x1bdc1b284db0902 0x1ba437984f10a06 0x115437f845108a6) (w 0x278437c86f50df6 0x225c52788730dde 0x1a9c22789f30dfa 0x293c22a86ff08ae)))) (q (q (q (w 0x140c26f86f69227 0xad44e449c189e2 0xec4e085c1121a 0x299c1cf83a71262) (w 0xcbc203843d087e 0x1bbc4f086f91226 0x113c37e86c70de6 0x293c22a86ff08a6)) (q (w 0xbf2439c873112e 0xddc1cf48978296 0x5c2e8437786f6 0x18c2489c39f007a) (w 0x6fc29749c1874e 0x27861e285509393 0x13fa44bc2dd112d 0x12d428f84ff8702))) (q (q (w 0x295e2e98640949f 0x12b2502c3c51409 0x20421a8c4b106a2 0xe1c4d84a71919a) (w 0xaca539c48b14d6 0xd644084a75845a 0x4041574a7786a6 0x96253dc1b514f3)) (q (w 0xf142034a7d8122 0x16262c485b094ff 0x13ba540c3ff073d 0x6ac1574a838356) (w 0x1502543c2cd150b 0x21cc3784a898902 0x2a2e198891c90e7 0x20444d884cb091d))))) (q (q (q (q (w 0x88c12b4a8d8a06 0x39c041809c951f 0x22b4177408381ca 0x174c3294a918b22) (w 0x2a560c984c49527 0x11f254bc25f05dd 0x28065008a998742 0x131254dc3ab08f9)) (q (w 0xa1417d4a9d9432 0x2a860e28072953f 0x12b4255802b0309 0x2a8e117825c8057) (w 0x167a552c0bd0306 0x11ec12f8aa7881e 0x97c1794aa985de 0x2ab626783269557))) (q (q (w 0x2abe22e841108f1 0x2ac6255834f131d 0x2ace2198431064d 0x1f6255ac2890601) (w 0x23a23ecc3f3071a 0xbf255bc323099e 0xa242d04ab98512 0x2af615d82ee9577)) (q (w 0x187255fc1931539 0xb542e04ac187ba 0x8b2562c50b1587 0xaac563c2af0122) (w 0x2b2e25984aa9593 0xcc41d589130819 0x1fc4ae891d0df2 0x12142a085490ab6)))) (q (q (q (w 0x18741e686c70936 0x1bcc1af86310c72 0x12cc2524acd8dd2 0x24742ad801d0b36) (w 0x103427880790b5a 0x1bd4247832f09d2 0x24641ae8449159a 0xf3452984170822)) (q (w 0x1bec43986c70de6 0x1bc437f845509ae 0x142c4f94acf8dde 0x113c22b86a713e7) (w 0x105c2088acc95a3 0x2b445298449088a 0x135c37d8873079a 0x2b363778acf0de2))) (q (q (w 0x2b4e5678ad10de1 0x129437c84b31021 0x244c00e83a10756 0x1e41af861d123a) (w 0x111420684170822 0xf341978a530892 0x1bec36386e90de6 0x2b3437a8ad30dde)) (q (w 0x13aa566c6f1159e 0x28a437d4acf8902 0x1bfc22a8a298dee 0x1742569cacd0de2) (w 0x113430e803901e6 0x1bbc00d83cd0656 0x1bcc228890d0dca 0x2b5637d86c70dd2)))))) (q (q (q (q (q (w 0x26641e6834307a5 0x13c427a8ad513a6 0x1be41d587d50a3e 0x1b1c374849b0992) (w 0x2b4c378836510e6 0x1bec56686f70966 0x128419786ee8687 0x1bec1a186f50906)) (q (w 0xd0e2598acd0dee 0x148c28f8345157d 0x144437c83ab0faa 0x160c37486f309e2) (w 0xe8450443d38936 0x1f52504c52d0956 0xf4c50486f915aa 0x1b9a1e9c45108a6))) (q (q (w 0xa1c14286851426 0x150c14a82150dc6 0x166c2d0855b04be 0x1384278890d0dca) (w 0xf4c37a848309b6 0xd9437584910df6 0x2b4c3788acd0dee 0x28a21a1c34310e6)) (q (w 0x281a1a1c343159a 0x294c37743d38796 0x11541a1840f0df6 0x1b9616f85c28dc7) (w 0x113c22b84f10d4e 0x1be41d589990a3e 0x103c25985950992 0x21cc37186ff0686)))) (q (q (q (w 0x1bbc5688a52921b 0x1bfc1a1840f0df6 0x124455846e38dc6 0x24341a186eb0dc6) (w 0x2436074812a8dc7 0x28260968a07813e 0xcac514c0a91239 0x1b8c3784a538662)) (q (w 0x2afe1e689868dc7 0x103c37186f50dde 0x2ac21a1c3430df6 0x14c2371c6eb0916) (w 0x29cc4c54acd8742 0xdb637584cd06da 0x144c568c2050a69 0x2b5627885bc95a7))) (q (q (w 0x1a9c16d81390dcd 0x2e44fa4ad785be 0x2b6611182ac93eb 0x25041d383a313b9) (w 0x1bdc1b2847914ce 0x1bcc1ac864913bb 0x26d41e283430d8e 0x103c37884550dde)) (q (w 0x1b8c19f8a6295b7 0x1ba437984d70c92 0xf141a185370d8e 0x298e20786f1136a) (w 0x1bbc4da8adb13ba 0x1bc436386f308aa 0xeac51349b5881e 0xcbc53f855093bb))))) (q (q (q (q (w 0x1bfa513c6f5091a 0xf144c349b5936a 0xd641b686490dea 0x298a1b6c6ef081e) (w 0xcbc20786f114de 0x26d41b686e30dea 0x1b8e377834310e6 0x1b8c22788af0df1)) (q (w 0x21cc2b9836d14c6 0xdb63778343136a 0x132437c8a3f1331 0x21cc2b9840f0de2) (w 0x2692371c343136a 0xf141d086f9118a 0x1bc44e984791332 0x26d44398573081e))) (q (q (w 0x1b8c1b686f70686 0x21cc2b986f1147e 0x1bbc5138343136a 0x21cc2b9840f0dd6) (w 0xdb61b68343136a 0x11e42d683a11189 0x13c44a946e388aa 0xeac4ee851f0dee)) (q (w 0x21cc25984c90df2 0x231637884550686 0xba409683030dcd 0xeac292847d03c2) (w 0x152c4c64303856a 0x1b9a2a5c649078a 0x6dc101854d12fe 0x152c1908a3d1362)))) (q (q (q (w 0x19261a184550dd6 0x105c208835f0c61 0x18e41e28407088a 0x14dc26b84890aa2) (w 0x64309497f8902 0xf3c1d383a30072 0x274c4de8941078e 0x152a4c6c45506ca)) (q (w 0xc0c37c454b899e 0x16b42d884f10a96 0x1bdc4bf855b0b2e 0xcbc25084a5131a) (w 0x1bcc25988c50dea 0x21cc1a186c70dd2 0x21ca181c6f108aa 0x28822a5c36d0b36))) (q (q (w 0x1b9c25082c50972 0x1a1431c82890912 0x2abc20b841b0c62 0x1be41d5899909f2) (w 0x1ba437985a10c92 0xdb443985370d8e 0x1bd419784d70b62 0x16b4278834312a6)) (q (w 0x1154181854b0ab6 0xffc4ba46498de2 0x16b427886e30a5a 0x82c12446c788aa) (w 0x13cc36386f88dc7 0x192437b836513a6 0x11542a5855b0b5a 0x1bfc37783030de2))))))))) (q (q (q (q (q (q (q (q (w 0x152e02b806c8607 0x11f428f8ad715a9 0x166c25986f10756 0xc0c1a1836d0ae6) (w 0x14442de464990e6 0x274a379cad70d8f 0x1bac37b848d13c2 0x166c32486f90992)) (q (w 0xc0c1a1836d0ae6 0x140c52f436d90e6 0x1be4379847d06da 0xc0c2b986f10c92) (w 0x262a1b6c8730686 0x15cc1b6844f13c6 0xc0e43983430606 0xd0e2a889cf0aa5))) (q (q (w 0x1e42e7436d8902 0x192616682fa891b 0x1bae24485f30b99 0x23c229ec2c10a79) (w 0xc9a379c3230af2 0x13240c343ef87de 0x152411a85708deb 0x142c2de46f78a82)) (q (w 0x21ce24286f68df3 0x2842462c50714b1 0xa1c01548f18836 0x28ac19349538b42) (w 0x101c00f833692eb 0x29dc53243378812 0x17c4310497f8a06 0x2636191846e8c43)))) (q (q (q (w 0x128a4d2c1ef0ba5 0x8724d8c4bd02da 0xa1417e421d8462 0x18c4328856c936b) (w 0x23861c388e0939f 0x15b24f0c25f0491 0xf8c4e749e39526 0x15d42a84a11847a)) (q (w 0x16cc50885ac944f 0x28ae03f85c49423 0x140c53b8909064d 0x28fe1908a5c9213) (w 0x80c29881c705fd 0x297e0a582fe94bb 0x86a531c2270565 0x13244a9421b8c0a))) (q (q (w 0x299610585488c0b 0x232a537c6310ca1 0xe45154a7784be 0x67e0cf84e09457) (w 0x138253fc3a108fd 0x9cc2e94a93890e 0x164c28e82f295ab 0xf34204451d88fe)) (q (w 0x2b6e1e6840695af 0xab256ec2eb0b25 0x16d42cd4adf9002 0x180e301821e8b6b) (w 0xf0a181c3030dd9 0x16542964ae182a2 0x16f22cac50f0b76 0xfd42bf4ae38386))))) (q (q (q (q (w 0x174a573c59d15cb 0x2ec1174ae98972 0x16c2575c25704b6 0x12042514aed88ca) (w 0x2bc6477852495df 0x1492579c0f10891 0x23c0094af58966 0xf9411c408f804e)) (q (w 0x444087819106fe 0x2be607c882895ef 0xaca57dc27b0e31 0x122c2774afd8362) (w 0x2c060cb81da95ff 0xbba57cc0fb15f1 0xb141774b0384f6 0x8ec2d84b0584e6))) (q (q (w 0x1732583c2c505de 0xdf42804b0983c6 0x2c3622b8a489617 0x2c3e15b827105dd) (w 0x592428c3bd10a1 0xae41784b1183c6 0x2c5613c85d29627 0x154258bc3d70aa9)) (q (w 0x76a58cc3f507d6 0x15742c64b1b83fe 0x12a429581dc963b 0x2c7e1f583d68a57) (w 0x2c860ee81b703bd 0xdc2591c1ff03b9 0x2c9627784eb0712 0x10e621c83230875)))) (q (q (q (w 0x27b221dca6f14d9 0x89c1564a6f8402 0x47c0428122964f 0x2cae0a883009653) (w 0x2cb615780910555 0x221a43cc0f110f1 0x59c0ef4b2f80fe 0x2cce10a85429663)) (q (w 0x12c259ac4f109b9 0x6f40ed48d791ae 0x2ce60fc886a966f 0x4a59dc3850785) (w 0x8a42ac4b3d811a 0x29d60d78a74967f 0x12c25a0c17f04b5 0x66c0eb4b43830a))) (q (q (w 0xae409a82f0968b 0x2d2604b80e0968f 0x13825a5c3f101c1 0x6f42744b4d8902) (w 0x5c431b4b4f89de 0x2d4e0c38aa296a3 0x5ce0b9816b1109 0x15125aac39308dd)) (q (w 0x13c42764b57842a 0x65c4764b5986ba 0x156c207859a91db 0x2d7610a824896b7) (w 0x22125afc1e91389 0x19225b0c30b0926 0x73c14e4b638406 0x19c25b3c24916cb)))))) (q (q (q (q (q (w 0x16e42bf4b6980be 0x2dae25985208b73 0x2db605e80bb102d 0x2dbe003800d017d) (w 0x2cf25b8c8bf09bd 0x2dce12d8257017a 0x1e7a5bac1710f31 0xe844994b778aaa)) (q (w 0x83415f829c9267 0x2dee28a85c096f3 0x166a5bec16711cd 0x120c2a14b7f919a) (w 0x2e0e267852c9703 0x16f25c2c5730685 0x8a45c3c50b05aa 0x15cc2a98551012a))) (q (q (w 0x13ac1c484ee9713 0x1dfc02f86788713 0x2e361d785249717 0xc9a5bacb750e19) (w 0xb1c35b4b8f8712 0x2e4e28384ea9723 0x13bc157804706e1 0x6ac1c484eb038e)) (q (w 0x154c04a8229172b 0xcf45a14b978aa2 0xb25ccc371000e 0x7a439d402d816a) (w 0x2e6e28f85210756 0x6860d085cf0bf9 0x17f605881030255 0xbfc5cec1b903b5)))) (q (q (q (w 0x2e8608282ae973f 0x15f22fac1bf0be9 0x2e962de8ba387f2 0x2e9e0be80b904b9) (w 0x2ea62a989df0b01 0x1cfa5d5c1f903b9 0x206a5d6c73d0832 0xaba5d7c103020a)) (q (w 0xd4419e4bb1916e 0x13ac0e382aa9767 0x2ede24584b0976b 0x2ee63a1832f0e79) (w 0x2eee39e832f0e75 0xb542858ba51589 0x2ef619484b0974b 0x15f25dfc2d51591))) (q (q (w 0x144459c48c7918e 0x69c28584ea9783 0x2ec60d18bb09787 0x1dfa2bdc8c70af5) (w 0x1b12463c3ad0772 0x20725e2c45508ae 0x2f1e39381050206 0x1a125e4c17d03b9)) (q (w 0x1c8a353c6a70266 0x115c3554bcb80be 0x115c3544bcd8e4e 0x2f46281852e979f) (w 0x2f4e2e9863b090d 0x198a5eac365073d 0x8b41564bd780be 0x2f6e2b985bc97b3))))) (q (q (q (q (w 0x223e072888f01b9 0x2f761b3835f1261 0x223e0ef8023111d 0x2c925efc18103bd) (w 0x156c4fc4be18362 0x21d65e2887493f3 0xf025f1c18103b9 0x149e1c783550a4e)) (q (w 0x11ba5f2c02703b9 0xfe43118be7871a 0x2fae0d38b9297d3 0x167c5f6c35909a1) (w 0xc8c4cd4bef8b3a 0x266e5f7857f07ea 0x7625f8c3250785 0x14825f9c1bd0386))) (q (q (w 0x2fde0f48bf5896a 0x37a5fcc54d091d 0x2fa42e04bfb8062 0x13242974be98b7a) (w 0x2ffe20d847e97fb 0xc9a600c3650895 0xd6426a4c03877e 0x66c26e45998b32)) (q (w 0x301e22785c0980b 0x1b92604c4cd064d 0x4fc4e246e58c46 0x302e24184a6938b) (w 0x1a52606c1f503b5 0x1e82607c4190842 0x304660786a10836 0x304e3c3842b0d25)))) (q (q (q (w 0x8ba60acc110f26 0x14ba2a7c54f012a 0x1f0260bc1f9166e 0x106c3ba4c1986ca) (w 0xd6c0384c1b8d22 0x1e6c20d869a80e3 0x1a7c20d879e983b 0x308616d82fa983f)) (q (w 0x22dc17d4c2383ea 0x69c0ed4c2583ea 0x30a60d981da984f 0x3052615c1f10a45) (w 0x1112616c40f0b42 0xcac54e4c2f88e2 0xbf254ec495060a 0x16c2618c289059e))) (q (q (w 0x11544b0859105ce 0x113c45f85229867 0x30d61d58999117f 0xbc261bc4570895) (w 0x30ee15c8c398272 0x30f605880b51051 0x124261fc325086d 0xc4404744918626)) (q (w 0x16e61fc85b8811f 0x2382607cc0f1825 0x55461848e1861e 0x30c605b8c3c9827) (w 0x2d82569c3bd15a5 0xc244644b6182c6 0x2a960048aa49193 0x6824e7c499139d))))))) (q (q (q (q (q (q (w 0xcbc54e41a182be 0x288624b8a20953b 0x5ca546c31b1519 0x12544ec417382ba) (w 0x13ac024837093b3 0x3453a4c3d89d2 0x2a361908a8c94eb 0x1922581c13f1605)) (q (w 0x5f45514c41851e 0x31161e3891c9887 0xcf2623c5030e29 0x1f763ee848b1296) (w 0x128a4a5c38f0785 0xa3c17d4c498906 0x8601081769897 0x31363c283ad0cfd))) (q (q (w 0x313e32e83ad0d65 0x314600780111035 0x1222629c32f0949 0xe141b84c558c76) (w 0xf0e61f83c298af 0x61a61fc3cd0ee9 0x1ee262cc22f0012 0x21aa62dc785065e)) (q (w 0x10f423c4c5d82fe 0x5fc5f74c5f880e 0x318e049855898c3 0x24e662882251271) (w 0x1ab2628cc6104b5 0xd4426a4c618266 0x12d43e64c65895a 0x1140954c678f72)))) (q (q (q (w 0xebc3bb4c6983b6 0x24441a14c6b8ce2 0x31be02b807298db 0x1312638c1b7108d) (w 0x13242ce4a5794ae 0x31d60be801298e7 0x12d43e44c7796e6 0x2ecc2584c798f6a)) (q (w 0x29f605d8a7c9767 0x1e7c63dcad70f0d 0x1e442ae879498fb 0x1ed4197878098ff) (w 0x320e0d1880a9903 0xab2642c35b0069 0x15dc5f3408b8116 0x14442e04be78a62))) (q (q (w 0x32261e68540990f 0x322e288857b0d8d 0x1922646c1bd0555 0x17bc3064c8f83ea) (w 0x14e629c89289923 0x2a0a649c4b50b1d 0x2b2541c313061e 0xaba64ac5c90bba)) (q (w 0x88c1554c9785a6 0x326e1d080729933 0x88c547802704b1 0x32764d2861c951f) (w 0x167a64fc57b0b79 0x1682650c57907e6 0x15fa651c35506a6 0x70c64f4ca58446))))) (q (q (q (q (w 0x32a60e184ea994f 0x11244fcc9f90b61 0x32b657285a09957 0x8541254caf8b3a) (w 0x2ec05e88f49963 0x1dec0b887088177 0x32d6264802a9967 0xa7265bc20305f5)) (q (w 0xb6c65b4cb98336 0x32ee2b9859c996f 0x199250cca19098d 0xd943bb4bcb9796) (w 0x32fe16882aa997b 0x16f2660c17116b9 0x6240ee4cc385a2 0x59c0cb81d8998b))) (q (q (w 0x332620d8ad6998f 0x32dc29785970d8d 0x332e28882db0406 0x11ea666c5970a5d) (w 0x333e3cf869f0856 0x334632a84571039 0x334e09b81330cb5 0x335638c81710f6d)) (q (w 0x335e0eb803b1109 0x326266cc15105fd 0x2da43bb4cdb8356 0x337e0f482f099bb) (w 0x1e4670c213049d 0x339665481da99c7 0x1cfc673cb470d6d 0x2d5a674c14f028e)))) (q (q (q (w 0x127c5ae4b57879a 0x156c553449f8b1e 0x23543e9874699d7 0x1f0440287448fa7) (w 0x33b6006822891ab 0xaac677c25103b1 0xc4418f89a699e3 0x80417f49a78626)) (q (w 0x33d61d788dc99e7 0x1ca67bc17f17e5 0x47a67cc1c90386 0x2d40954cfb889e) (w 0x15742b486ea99fb 0x2c140b246eb8b62 0x1bac23084730c62 0x174a375c4270846))) (q (q (w 0x3ec40b4cff858a 0x14941d887e49a03 0x26be1d889ae9a07 0x8f42b789a50ca5) (w 0xbbc2c9858f0846 0x28cc23a88d89a0b 0x1872683c8dd0576 0x255a22ec46108ba)) (q (w 0x14dc5754d09884e 0x15742b48bd29a17 0x343641782ee97a7 0x3192687c3490b19) (w 0x640bd4d1182fe 0xec43e7417b83ae 0x76a3e7c5250a42 0xadc58a4d139276)))))) (q (q (q (q (q (w 0x2c560f482f10fe6 0x345613682630ba5 0x345e275819716f1 0x5ea464c0811191) (w 0x1f7a68cc5cd0bee 0x17dc23d817b07ce 0x2c5430e85cd0846 0x1fcc13c82730336)) (q (w 0x1e4463f8b3282f7 0x347607489409a37 0x16ae29185ab08f9 0x12d44a480210945) (w 0x17342fb81788043 0xbbc5ae82b7003a 0x11f268fc2150496 0x119435a4d2188aa))) (q (q (w 0x348e15a82cf11b2 0x11ea5e4cbc9102d 0x174c22e85898b12 0x2c1658282ef1a12) (w 0x9322c4c58905dd 0x17b427e40198032 0x34960de8bfc89fb 0x76a43ec4b310f9)) (q (w 0x12a40ef4d2783c2 0x34ae0f88b8c9a53 0x7740958c29011d 0x156c2a985550c22) (w 0x32ac2d8812d01d2 0x1e1c0f0845505de 0x1c9439e82bb100a 0x11e41cb84a0811f)))) (q (q (q (w 0xf1420784b31232 0x15542cf859d0902 0x11542d8855b0aa6 0x97c41787750f0e) (w 0x1cf415d878b011e 0x3e4095408f8e4a 0xf5a697c0b11a5b 0x2462698c55913be)) (q (w 0xd944fcc45513f2 0x34bc698848b0f1a 0x4e43498d338d6a 0xaec177812d027e) (w 0x1e3a69ac7870eea 0xaec500ca011536 0x4e46994d3788aa 0x99c3498d37025a))) (q (q (w 0x1dd43c38d35105e 0x1cf415d870b011e 0x65c693408f8e4a 0x11f2699c9c31466) (w 0x34cc39e4d35875a 0x1c943858791042a 0x77c05a81889a73 0x65c09f86930256)) (q (w 0xa7c4e1878701d2 0x1c9438582150576 0x1e4439e8d39025a 0x34ee0b3824e9a73) (w 0x34f609581df013e 0x22643c98d37025a 0x1e1c074819708aa 0x34e414f89c30eea))))) (q (q (q (q (w 0x1c2c0478791042a 0x23e392873d0576 0x32aa69bcceb0b61 0x5544f64d3988aa) (w 0xd1c1f489ce9a7f 0x11f408785b106fa 0xfa6232847b0b66 0x16aa4e7c1f51a7d)) (q (w 0x11f22d5c7870772 0x1e1c1dc8d4188ca 0x1e1c60a847e9a87 0x351e1dc8d209a8b) (w 0x11ea6a4c1f5011d 0xeb46a24d4b982a 0xeb43ba4d4d8f0e 0x19bc35a846508fa))) (q (q (w 0x353e0a8814b0f0e 0x35460478d49173e 0x35440968d49173d 0x27a4193408f811e) (w 0x24ac1de83bf1566 0x1cf41058d32973f 0x34f2699c725011e 0xa7c4e180e9032e)) (q (w 0x82c38587250576 0x34cc096873d011e 0x20ac0fa8b9c9a67 0x234048812a9a93) (w 0x353c6994d518452 0x3542699cd331a92 0x23e0478d33025a 0x14442e08a3d0c45)))) (q (q (q (w 0x353e2ad88889a67 0x163a6a8c2970495 0x115c5794d538326 0xf7e1ef85709aab) (w 0x243a6abc5f70b99 0x11f26acc66f081e 0x7240904d5b88a6 0x153c59f8091010e)) (q (w 0x8ac2df85c10a9a 0x15cc16f85be8457 0x1e54177882f0a9f 0x8543c8873d011e) (w 0xbba6aec7250e16 0x2c0414e4d5f84ce 0x1cf439289ff1ac3 0x5043c34d5d9aba))) (q (q (w 0x3596074829e9ac7 0x358c6b3c1f70cdd 0xa84503824c9ad3 0x76c0cb854f105e) (w 0x35a409681dd02ce 0x23c3ca873d1aba 0x35826b5c7250e16 0x35a46b58791042a)) (q (w 0x1cf438587251aba 0x35860e185c09abb 0x18746adc3a31ab5 0x108c2c781930ba6) (w 0x20bc4508591084e 0x1e243a9854f0f26 0x1cf415b870b0da6 0x16fc2ad87870e4a)))))))) (q (q (q (q (q (q (q (w 0x1e543ba8d5d056a 0xb9468f454f811e 0xe7c2918193093a 0x2a6c1d58963087a) (w 0x14442a185450f1e 0x13c42a78791042a 0x16fc2e087870ab6 0x1c2c36987890eea)) (q (w 0xad40478795039a 0x127639e87251aba 0xa8a2a7c1e105e5 0xfdc0914d1f81ea) (w 0x35b659b85c09ad7 0x12746b4808f0f2a 0x127639e8d5d056a 0x1e1a589cb130d69))) (q (q (w 0x331c14e4d5d8272 0x15cc2df4cc796ba 0x4e415c8d0c9ad3 0x71c4c54d6f8e7a) (w 0x35ce45c87909ae3 0x1e543858d6f1ae2 0x242c35a82b9011e 0x1cf43c38725093a)) (q (w 0x35d46b48d729aeb 0xae448587871ade 0x1c2c392849d0d6a 0x127639e808f0f2a) (w 0x7846b38d6305e5 0x112c14d84de9ae7 0x1e340b383651006 0x28f4278850303ba)))) (q (q (q (w 0x25b41264d758e4a 0x7740368167022e 0x51c6b1866f0062 0x26641d58c1508fa) (w 0x188c6b98d750f1e 0x1e4c3c3844f0eaa 0x35cc6b786b49ae7 0x23c3ca870b105e)) (q (w 0x1e1c3ba849d0e7a 0x13c42914d6f8e4a 0x19bc6b1847c9ae7 0x7e43c783ab03ee) (w 0x16d451e4d75889e 0x152a6bbc4cf10de 0x4fc33786930062 0xeac23e812d1ac6))) (q (q (w 0x1d543118d770f1e 0xdfc4eb4d63889e 0x11ec132826107ca 0xbbc087811108fa) (w 0x1ad448582b90272 0x1e1c6b78d751ac6 0x1cf424e844f0eea 0x1c9436987890ea6)) (q (w 0x44604787950e16 0x4b40a78d4d0cdd 0x1dd416d82ff19b2 0x23c3ca811103ea) (w 0xf961dc847c86ff 0x35b224ec45708f9 0x1e5408881f505b6 0xf9433749d7811e))))) (q (q (q (q (w 0xbfc66c812d1a9b 0x1e3c3c382db03ea 0xdfc4eb844f1996 0x23e04787950222) (w 0x31cc2d083f51279 0x1e2c3aa878f109e 0xdfe0f48a328223 0x211c5cb84f10b8d)) (q (w 0x24f607c8d008b8f 0x176c4ebc017015d 0x93410682131612 0x30f2680c1710492) (w 0x16cc2788531077a 0x245a6b1c48b08aa 0x358c3c88d1b0dd6 0x1b4c3c4875309ae))) (q (q (w 0x20140f087870576 0x1dd2375c78b0f2a 0x2c242f98487126e 0x66c4e18b79042a) (w 0x19bc0f186eb0f1a 0x1e1c5098d0103ce 0x1e3c3c486d30576 0x20bc3ca880503d2)) (q (w 0x23c377873d0f26 0x131a375c7250e16 0x122425189610696 0x270a6b1c5830a6e) (w 0x1e4410a8d6d83a2 0x174c2f986411ac6 0xbbc0f182611612 0xaec36987891466)))) (q (q (q (w 0x3cc14f4d6382e2 0x18c2e685c50426 0x75c13282610332 0x1b4c3c48753100a) (w 0x34026b7c1710576 0x1e2409f8d6f05d6 0x7a46b14d6f8da6 0x135c3ba8d6f1466)) (q (w 0x18c3ba4d638f16 0x84c58480390b8a 0x75c4e18b790542 0x1d4c6b1878d0336) (w 0x5c415d86d30f12 0xd142634d638f16 0xa7a6b7c4a3094e 0x442671c21319c6))) (q (q (w 0xbbc0f081e904be 0x4463ca82bb1466 0x2acc28283bd12bd 0x1d543c7884f0b42) (w 0x115423c4d758936 0x149425985a1081e 0x201412f8d750756 0x35ee2838bfc9af3)) (q (w 0x35e40f081e90f1e 0x19bc09f86930eea 0x358c24d81110282 0x9040eb41118f2a) (w 0x30126bcc9c3100a 0x2ff42438d7d89e2 0x7a4584878f0be6 0x2de410a8d7903c2)))))) (q (q (q (q (q (w 0x4443c6819b1386 0x358c24d86d30f12 0x1c943c386eb0f2a 0x1cf404786ef0e16) (w 0x21bc1c983268223 0x122c2e346eb8a62 0x12142b285428b8f 0x17442e7863b02ca)) (q (w 0x32c40b7816900f2 0x19ba6b1c21516ba 0x5a41244d7f840e 0x360e2e68d8184da) (w 0x220a6c2c4890945 0x361e0cc816f02d2 0x362635a8c1512cd 0x1e1c096814b029e))) (q (q (w 0x363621384789b17 0x159c4fc8399123a 0x115414e85b10416 0x363c14b8d829b1f) (w 0x1dd403180f30b8a 0x1b4c3c487530072 0x220a6c1c78716f2 0x5bc0b48941007a)) (q (w 0xad417f81e103ae 0x1d4c6c182a30542 0x360e3c386d30f12 0xd7431483d50889) (w 0x159c2b484ed0b9a 0x3cc2d985b109e2 0xa6c14c8d8108aa 0x1e1c29b86d30f12)))) (q (q (q (w 0xf560cd878d032e 0x18a614f820b1a71 0xad414a89e105f9 0xf54314c1d50c52) (w 0x1bbc3858d8b1b06 0x1e1c0888725011e 0x2bb21eac7930f2a 0x1e1c0a586b50582)) (q (w 0x92c0b780ae95db 0x78412f85db03ae 0xad417f82fd0b9a 0x226269ccb79053a) (w 0x34e414c8d8388aa 0x360436987890102 0x121269cc2150f0e 0x173412f85f3093e))) (q (q (w 0x66c15a82bf05fa 0x223469c82a31172 0x2bb468d85451b02 0xf543c88c7f042a) (w 0x1c2c36987890f26 0x444392808f0dde 0x242a1eac7950f0e 0x6c441449f8296)) (q (w 0x128c25381d70326 0x2e5c3c5848102e2 0xd742ad84f114d6 0x3d44fc85b10b66) (w 0x1b4c3c4875308aa 0x2bb614e820b0e16 0x1e3c68dc20313d9 0x1e34485845511b2))))) (q (q (q (q (w 0x1e44424aed95da 0x92c0b781690072 0xbf40f0825f03ae 0x2bb415a829705fe) (w 0x1b4c3c4875316f2 0x25b41274aed8e16 0x171c3c581711a73 0x66c14c829b0f1a)) (q (w 0x3a424f8aed032e 0x19ba576c7870e16 0x5a4100888300b6 0x27b40f081d702de) (w 0xa8416086b50296 0x1b4c3c487530546 0xa7c11a85b09b1f 0x1ad4160846507d2))) (q (q (w 0x18a43a9812d0296 0x1c943858aed1b1e 0xf542c187950f0e 0x23c37781110a6e) (w 0xecc30d85b287d3 0x11ec23e8429084a 0x1e243a984d71a86 0x1ad4349878708ca)) (q (w 0x5440a5814f0cde 0x18a665c878d025a 0x34e40b781691109 0x3d407985b10aca) (w 0x1b4c3c4875308aa 0x85431480e9042a 0x2ff2314c7870f22 0x18a414f4aed89e2)))) (q (q (q (w 0x16aa314c791042a 0x1a4c100866f027a 0xbf43c781e10512 0x1ad40a58d1b05fe) (w 0xfa431482b50582 0x1c2c392878707aa 0x4443ca808f0dde 0x6c24484a68223)) (q (w 0x31544d843d58c76 0xfa610988830ba2 0x12122d5c03d09c1 0x169c29146298be6) (w 0x34041764c558a86 0x1e243c9882f1606 0x1c2c39e87870da6 0xbb45098d009b1f))) (q (q (w 0x1e341058cb89b23 0x36565c488451b27 0x167425984a30902 0x365e38581710ae6) (w 0x36660b280170b9d 0x85414e824f0332 0x9941308d970f22 0x1d4c6718d9104be)) (q (w 0x5c43c386d30f12 0x1bbc3928d8f0e16 0x363e39e8111011e 0x8340b285e113ad) (w 0xbb4401824d03c6 0x1b4c3c48ce31606 0x23c377870b0e4a 0x3d444149d78f0e))))))) (q (q (q (q (q (q (w 0x73c14e8d918542 0x1b4c3c4875305da 0x1c2c0b4816f0e4a 0xbb26cdc08f0dde) (w 0x366c4eb4d9d839e 0x275e39e8793105e 0x7840f48bfd0f1d 0x66c26e81d709e2)) (q (w 0x3654240848b0f1a 0x367e28783269b2b 0x211a6cacd950f15 0x65c559878d0a12) (w 0xa743f186931972 0x366c12f82670482 0x1e2c6ca870b0eaa 0x1c9404786ef0222))) (q (q (w 0x150c1ef85489b2b 0x366e329848507bf 0x36862e685d30be6 0x9226d1c26504c2) (w 0x32e414e8da31b3a 0x1e246ca8791042a 0x1bbc38587250da6 0x160c08885a3011e)) (q (w 0x36762458b889b2b 0x1cf46c78d9513ad 0x25e41f3856e93af 0x194c680842b111a) (w 0xa540eb81e30ba6 0xadc0b8880316ba 0x220c03087749a03 0xa540eb801703c6)))) (q (q (q (w 0x1e243a98803049a 0x353c2564d8f8da6 0x1e326a7c48b0aa6 0xa544418d4f0b56) (w 0x1b4c3c487530416 0xd44311822a9b2b 0xad43aa848b1a9e 0x1c944eb82b90d6a)) (q (w 0x44441787930e7a 0xa8c020848c8457 0x8ac3c6819b09c2 0x17cc2438d950496) (w 0x5bc0b481650b9a 0xadc29b8d8f02ce 0x1e4c4178d010f16 0x168c3c3873d13ae))) (q (q (w 0x1c2c04786ef0222 0x1d4c3c486d30e4a 0x173c0cc8d1e8457 0x137a246c54900fa) (w 0x1046a28b5f1616 0x2bc2e780c1027e 0x12140cd82a300f2 0x17842f9864b091a)) (q (w 0x5bc0b285cd0ba6 0x8541258b5d1b02 0x1d4c680822b0f22 0x1bbc38586d30f12) (w 0x1e1c08885a3011e 0x1cf439289d7056e 0x1a4a115c82f0f26 0x166c0f48ab3138a))))) (q (q (q (q (w 0x128c28184b30f1e 0x11ac1a184810c22 0x15cc5ed8d6908d2 0x5c424d87870eaa) (w 0x15c41f38448891b 0x5c2e7807d0a8a 0x75c32981990532 0x99417281650ba6)) (q (w 0x1e4410a8b5d049e 0x1e243a98171091a 0xadc15a85a30da6 0x12362c182b90d6a) (w 0x12042458c050f19 0x35a427884690686 0x2c2e3c5857317b6 0x9241728b451b45))) (q (q (w 0x3cc2e74b45842a 0x66c1518d0181ea 0x17cc32983df090a 0x5a40b285cd0ba6) (w 0x1e4410a8b4502de 0x1e243a9848d1616 0xadc15a85a30da6 0x8ac2c182b90d6a)) (q (w 0x1c2c392873d13ae 0x8ae088808f0dde 0x1e243a9801707d1 0x3082246c0390da6) (w 0x12344ebc24d04be 0x5c415081d703c2 0x93468a83d4891b 0x12340cc83e9002e)))) (q (q (q (w 0x5c436987890ea6 0x27c24f812a87ab 0x7844eb83e981d2 0x66c246c2a103ae) (w 0x6641318d98893f 0xa746c08249049e 0x5c436987890ea6 0x275c10a83d493af)) (q (w 0xf560b88ce3093e 0xa6c57f835d0899 0x15641e2848d032e 0x127c3c6848b0416) (w 0x93a246c3d50f16 0x123414f849f87d2 0x247e48f88c2891b 0x1e243a98d871b21))) (q (q (w 0x275e0b4816f0da6 0x13c425985210f1d 0x122c42384ad1146 0x1e340cb81cf168b) (w 0x59c4eb8cb9053a 0x12361ea878b091a 0x150a4ebc215093d 0x18e40b284850ac2)) (q (w 0x338e12f88969843 0x3ac03c86b50496 0x275c0b78c210b9e 0x32e414e8d810332) (w 0x12343c882151172 0x1b4c3c4875307aa 0x23c377870b0e4a 0xf563c9822b0222)))))) (q (q (q (q (q (w 0x108c30f864f0add 0x128c2c785930912 0x1e3c1018bd0891b 0x19ba4ebc4b3096a) (w 0x142c3084c2199b2 0xb6c1058bdb108a 0x126c6cb825f0492 0x22e268fc70b02e2)) (q (w 0x1e4424fc215093e 0x347e38581711a3e 0x120416d8d7d17b5 0x35f63c688451a8b) (w 0xc8c192891112e9 0x36746c94d878686 0x23c37787250222 0x347c3c58d9d1afa))) (q (q (w 0x23c37781110456 0x1be26c7c3d50e4a 0x150c2ad8d9185b6 0x2daa6c9c78d0902) (w 0x364c27584ad09e2 0x65c24f8167039e 0x85465c878d053a 0x347c3c58d8f0f22)) (q (w 0x23c377870b0e4a 0x4441ea8ccb0f1e 0x345424643d58456 0x128c244863b041a) (w 0x1e2426b89d702e2 0x123629b85a30da6 0xe4c1f68d3f08dd 0x30542df85bd0aae)))) (q (q (q (w 0x1e4c2c785930ab6 0x17fc02d81f2893f 0x12d425e85ed1106 0x1d4c1268017093e) (w 0x5c417186d30f12 0x784106820b0f26 0x7842468611141e 0x126c15a829503ae)) (q (w 0x12360b887870f26 0x14dc26b89d71b09 0x12f61f482a2893f 0x18ec24f878d0336) (w 0x1234124824f1a2a 0x5c436987890f26 0x127e04a8228891b 0x18442abc8450aa2))) (q (q (w 0x12342b98bdb0a16 0xad411581110e4a 0x1bbc385849b07aa 0x22f417e448d811e) (w 0xad45ae85ff84be 0x190c30a833493af 0x14943e783ab076a 0x2841404335894a)) (q (w 0x12e42f78cd70c12 0x8dc0b88017066a 0x93c25e819b03a2 0x160c665878f16ba) (w 0x12343c8821513ae 0x1b4c3c4875302e2 0x23c377870b0e4a 0xb8c3c381110b46))))) (w 0x50c3d50456 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(12,30790016745479),(16,727945317275275029472891748392),(21,1044962122311057582),(22,891803995953234055),(33,6494024117452704669832),(56,8597119597583875055756),(65,65289816507427531120648328),(69,846779546229465235),(71,102266796630102),(80,102266796040278),(93,824242304827080728),(104,55919313131750608245760140),(136,138550948839510),(178,1819509228529057826),(185,255045873673483133110011969546),(187,10846928735012546469894),(188,10847144907794660253702),(189,741812408192726993117202841955650102755032391075051618336),(199,891353100192596835057327996998),(207,481939041164943371),(208,19949416053143155257720838),(269,14757656497436332810258),(270,34458075464566542386397202),(271,11289920815357093109778),(277,105565600006230),(284,2028448957264014187374390848798741),(385,1425454),(396,14794739153262386675778),(411,98531217830747915955060808),(412,98531217821736868208263240),(413,15436677319),(414,13423403142),(417,134156727894228),(424,127008761258150),(437,12175328513094859710474),(438,134156727779427),(439,15705145547),(440,13691871370),(443,51132592922694),(447,4612194960923368480800),(452,129207784546474),(481,977396031527518352),(489,284756435243643170799032221702),(490,102266795900988),(491,14228807826),(495,112434676557185976996626482),(498,508960090381090833),(500,869242011042144279),(503,1103497920874348738),(540,16644776088),(541,20605488388510002600252167781001789506),(558,123315045737123898500644930),(578,194620672491619),(579,194621209362531),(580,194621209395299),(583,16242229475),(584,16242262243),(590,53331682918429),(591,116010960470195),(606,7120830554458789593111),(609,13282160193960348811304),(610,13282196222757367775272),(611,13282196226605859799080),(617,9150670557827942711496),(637,1639378441600868458),(638,277331515939669825596508405794),(639,307042076882518961542083969090),(640,1639378441600868428),(654,36574175444400737622622240),(659,15906709713),(660,463919145969901590),(661,8892380109250009637039),(668,37783248919046496480550986),(670,68727194738717),(677,792721505884709000),(679,97311141593120),(683,76473745668185917566173366),(693,13724936103172250681428),(694,13724918087124272185396),(695,13724936101522781667380),(696,13724936103172250435636),(701,1117027414004564156),(708,37783396411922745173442592),(714,76473745654662473696542925),(716,131957033476281),(725,58830449098763),(730,9335174027911947329752),(732,134706416558269),(738,14351864145614343323654),(739,73450914551734946742902844),(740,14499438098204019736582),(741,14647012050793696149510),(742,1747451634491129890),(743,14942159955973048975366),(744,15089733908562725388294),(745,1842027226665910306),(747,3186959),(748,3350799),(749,3186967),(752,3318039),(754,3350811),(755,3318049),(756,3350817),(757,1769969632627982370),(758,1787984031137464354),(759,1805998429646946338),(760,14499591248083033849922),(761,3187043),(762,842274847426224303),(763,3186983),(765,3350823),(766,102815075868819),(767,9150454358647884947511),(768,3350833),(769,14352080331592878678034),(770,75264524642109967362801817),(771,11326598117525976858630),(775,3350845),(776,15705358563),(777,2028448957264014187361744988487686),(778,3187015),(779,14647165200672710262850),(780,3252579),(781,277331515939669829996165791810),(782,15052993570294320398402),(783,3285347),(784,12064621030353373036610),(785,1139532215182966941),(786,3187019),(788,213862125977699),(789,3318099),(792,14942313105852063088706),(793,3285357),(794,124804368777350),(795,1035908187906162790),(803,1089951383434608754),(804,106115422945456),(806,1080944184179867760),(810,702641815480746012),(811,1116972981198831736),(812,1053922586415644778),(851,6420169582762187407393),(856,657604719695413264),(867,139104597450940),(881,98410049232934),(882,9335151509361906958493),(885,72845935070059668730036400),(889,9335174029561080512725),(890,9187564044322335940742),(891,112434676557185976996888658),(892,139104597401788),(1000,864786793550454801),(1001,8855301942176215605295),(1002,508960089509019718),(1003,1117024657036886086),(1004,121510599205058),(1005,1117019159009239136),(1006,1094503917638443208),(1007,544999334170386520),(1008,8855473062466563088465),(1009,1139547611231617208),(1010,247613398103517356856889901090),(1011,15839617219),(1012,119311240405195),(1013,129205167055014),(1014,307042076882518952194087387170),(1015,463901001410535466),(1016,828762948495417479),(1017,508942495779250208),(1018,1080949679992873053),(1019,8855139778499468304443),(1020,121502545084448),(1021,6752310054181652938822),(1022,544988887064903712),(1023,36574175444396339576045600),(1024,8965991420966902775942),(1025,544971292731129894),(1026,562985691509096496),(1027,544997684566941737),(1028,109962371203209),(1029,16174669994),(1030,16175161519),(1031,16980541611),(1032,1139543212648366288),(1033,1139547611231568050),(1034,851266649557827642),(1035,80273610948694),(1036,1134987379708313724),(1037,864771402066083904),(1038,80273610948704),(1039,837749804301860922),(1040,12953518240),(1041,130305081442464),(1042,139102986444960),(1043,1040432131049119914),(1044,819735405792378934),(1045,106115489980576),(1046,139101174358176),(1047,1116998272918667321),(1048,1040432131183337622),(1049,136351656386614),(1050,1116998272918749241),(1051,1121496924475826326),(1052,7121294494496553648182),(1053,14315123807345938333762),(1054,106115422945458),(1055,1139516821147631770),(1056,103366643826827),(1057,136347227299896),(1058,1139547611231699122),(1059,1094504467595583658),(1060,127005875372207),(1061,9298280537558256320614),(1062,1139547611231748312),(1063,1121524407836917846),(1064,1139543210634641553),(1065,139104395731104),(1066,1044962120432017583),(1067,127005875364010),(1068,1089997560506671187),(1069,1134992872366907451),(1070,562985690770702365),(1071,8929061886975671803965),(1072,15503745190),(1073,544997684231585830),(1074,14832328853),(1075,80273610948686),(1076,1053905541636317280),(1077,1117025214578606256),(1078,842274297670213779),(1079,132505715417264),(1080,1090000867430719627),(1081,7545932871587363591546438876299346),(1082,16912711773),(1083,15772238013),(1084,563008781253206045),(1085,292764765259038737),(1086,132502963200105),(1087,103366642786347),(1088,12550799535),(1089,2028404386284037923460473700827142),(1090,247607957051741242705001398278),(1091,2170465435547780508135207559380998),(1092,128101225758776),(1093,544998782736703544),(1094,544999333096251417),(1095,3732396697470908235473500488482951),(1096,96768768417927),(1097,1116976274834137143),(1098,9150422825756194070571),(1099,139101174431901),(1100,563016481593065532),(1101,463924642386993199),(1102,6272586602632224104499),(1103,1085497266260017296),(1104,544971292731113504),(1105,1139543212648317098),(1106,139102985822317),(1107,134705007132828),(1108,1080916691489529873),(1109,129205167063215),(1110,139102985822269),(1111,1139544862318485724),(1112,139102986403957),(1113,139100838338653),(1114,12685009066),(1115,1548463),(1116,517946946456313882),(1117,486447588594638895),(1118,1116981224045748279),(1119,9334899240155627520048),(1120,139102985756733),(1121,1085497268072218825),(1122,132506923434129),(1123,131947905556497),(1124,282280555275775397087943393307),(1125,134698295296056),(1126,128100017651782),(1127,128101225529400),(1128,8892267489015641079864),(1129,1080959577744744497),(1130,76170960576697540607934512),(1131,8523413684425008275478),(1132,563012083009683516),(1133,9150449786876590481433),(1134,563012083009585200),(1135,7084252354570109820987),(1136,121510599155912),(1137,96768768565387),(1138,105557411618833),(1139,100616455241779),(1140,9298280542513307254996),(1141,544999332425170969),(1142,102814672379947),(1143,136903694680169),(1144,436896998114123801),(1145,129204361674891),(1146,684627416971264024),(1147,106115221422129),(1148,136355885326525),(1149,9150454358654328242328),(1150,134156727500899),(1151,1094477526070509718),(1152,136905573728361),(1153,1094477526070542490),(1154,106115422830746),(1155,139104060407869),(1156,9335137998014409965762),(1157,85767678812187),(1158,10738647067),(1159,508960090112655377),(1160,133605831188693),(1161,1012659133566734209357168435218),(1162,1094498968359362743),(1163,563016481593032760),(1164,68725986967626),(1165,63228093325338),(1166,247613398214211335395356065798),(1167,1085497268072161446),(1168,139104597278909),(1169,562985691307573277),(1170,4243192534800615694363),(1171,100063276326966),(1172,563012083009732682),(1173,1121528813870252208),(1174,869298094524833945),(1175,50582971342874),(1176,247614305056154502556540813318),(1177,132502963167313),(1178,72845455022300008735309849),(1179,58830449401898),(1180,601696894284350887331099623488),(1181,8523269556600267137170),(1182,86322065752150),(1183,4464621029226963206169),(1184,68725986902042),(1185,4612172457769041272865),(1186,9187577559523492823249),(1187,88515048603704),(1188,544997684231815238),(1189,130306155282576),(1190,98410049232918),(1191,436896997308817433),(1192,84672664223889),(1193,75264192600716640590872729),(1194,106115422896285),(1195,436897547668758560),(1196,102158843956918282256810058),(1197,132506990280809),(1198,1121530463808970968),(1199,1121528814205984976),(1200,68725987016736),(1201,508966138500882511),(1202,53332219789341),(1203,563003285641101341),(1204,869297544769020057),(1205,121502545149984),(1206,10738679831),(1207,1010189298781407367250928271426),(1208,73450914385104509913620614),(1209,3579024175356843401242),(1210,9335174018564219273410),(1211,544983387359035417),(1212,436899747295928345),(1213,1121530462130856089),(1214,68723436568605),(1215,1139547061341741273),(1216,508966138030972976),(1217,50582501416989),(1218,1035929081647349934),(1219,463919145969926223),(1220,16980541660),(1221,1139547611231781084),(1222,121509726724252),(1223,1044962122311205058),(1224,1040441478105342051),(1225,129758144053323),(1226,132506990485703),(1227,111606604718109),(1228,508960090381549647),(1229,9298280542513844240568),(1230,124801549918278),(1231,134698563764284),(1232,9335115460773275992221),(1233,122408203798455938494070850),(1234,123616834470152191827386402),(1235,138555110088899),(1236,1085497266327126161),(1237,121502545150032),(1238,563012082338562127),(1239,563012082808397901),(1240,544992186337779753),(1241,4464621029227030569039),(1242,1121502422705299616),(1243,124802355322930),(1244,130307362480202),(1245,129758143471691),(1246,481941790816600143),(1247,4169428084752130891850),(1248,1002761658545695085601533558850),(1249,562985691509047338),(1250,436884901674221593),(1251,101167352135815),(1252,132506990739645),(1253,1121530462130938039),(1254,116560246309013),(1255,106114617417881),(1256,292766415130460189),(1257,58830046773327),(1258,1085489020191482032),(1259,614076594399483502267860443174),(1260,299613227610234533880162320418),(1261,12550815898),(1262,4612194984016132972623),(1263,133605831123122),(1264,101708516966438),(1265,297140974715023048830643142690),(1266,103366643826845),(1267,68726724976669),(1268,9187573055923462799573),(1269,16617114724944771795730637837180223498),(1270,106114684551325),(1271,20106865608529699711243525526577807394),(1272,134156726853715),(1273,139103993299101),(1274,1040432681274515591),(1275,15089909585234358575138),(1276,8965919329282500935740),(1277,10402545738),(1278,133603012305043),(1279,97311141625888),(1280,5050891948927261495167192035459104),(1281,1139540462862344379),(1282,133605830336595),(1283,10737639447),(1284,2214813719),(1285,98414076256338),(1286,129207784521837),(1287,106115489988665),(1288,20771621605574722358532351492748804162),(1289,436884902009831449),(1290,544999332492271641),(1291,2028456387322359833842423351623686),(1292,2434166482744992868098160277864488),(1293,14462751814677760114728),(1294,277330306866276256178634031138),(1295,9297942706013082640430),(1296,2535581007851665260734022372622370),(1297,106115422879904),(1298,132504104689824),(1299,1121529913046376658),(1300,16617114724944771758841647242074578950),(1301,14351864154961266040838),(1302,132506923630768),(1303,136903694680181),(1304,9187451394952519974969),(1305,562985691509030944),(1306,468430992672743503),(1307,103366643630131),(1308,103366642786331),(1309,4280162584141565976599),(1310,132506990485680),(1311,16644776141),(1312,14905419600110645731362),(1313,132506990739537),(1314,110016824881923523581935690),(1315,1062978719844114637),(1316,436899747295928349),(1317,132506990543037),(1318,132505110683753),(1319,168800160858396484364908356664655144878146),(1320,563013732679901276),(1321,2028456387322359833842424761040919),(1322,124802287943730),(1323,297137347494842340577020018722),(1324,132506990542993),(1325,1643868843061608482),(1326,132505111371936),(1327,106115489988765),(1328,1085473625686147217),(1329,1094477525197996179),(1330,98414009008210),(1331,48384350740487),(1332,14351864145614947368966),(1333,1094504467595583690),(1334,112434676561689027271131220),(1335,106113610784913),(1336,76473450479729091858415686),(1337,8966180598543021744322),(1338,8929066404873044705419),(1339,134702590533720),(1340,846779545692643467),(1341,1058449279075721355),(1342,101167351947411),(1343,114905475383328),(1344,3283912303922983329866),(1345,15772180667),(1346,129205234262170),(1347,129205569806490),(1348,124802355322962),(1349,2028456387322359833842975590596626),(1350,9335142504913780211913),(1351,1094477526137757831),(1352,76472675203001665288863776),(1353,13060808273374600577066),(1354,13282196222757367775281),(1355,101709188136992),(1356,114905475416096),(1357,508960090381475872),(1358,297137346941367964621597106216),(1359,1121502422705299632),(1360,936852638154358929),(1361,8929061901822569136274),(1362,1089998115900416135),(1363,136905573728345),(1364,75264634719018382139031584),(1365,101709188038688),(1366,9187564044324886380738),(1367,563003285574426704),(1368,1044962122311344322),(1369,1121515617918664857),(1370,1121502421899804825),(1371,9298280542513911234761),(1372,1121502422705111193),(1373,1121523865061171353),(1374,562985691509096480),(1375,517970587902730319),(1376,123314123368387317909225538),(1377,139104060407995),(1378,139103993299131),(1379,8929070911221921112234),(1380,1089974476467519658),(1381,127008761233513),(1382,132506990280785),(1383,129758144053347),(1384,1085497268139327633),(1385,132506722082961),(1386,123617129618057371515682850),(1387,63227824889878),(1388,1094478076094898330),(1389,63227824889926),(1390,4464580488581832122401),(1391,73449401725068866288173190),(1392,941364485729820833),(1393,139104597016753),(1394,138554908754137),(1395,9298280542513307263160),(1396,123616834492691083906416674),(1397,1089973376754573478),(1398,1121528813869989997),(1399,124801549918246),(1400,9187451427389522444336),(1401,50583038287901),(1402,128100688592944),(1403,9135411188751258165245873797788206449078548275226),(1404,819741454247182390),(1405,9150404751430072582169),(1406,1058448728716075162),(1407,1094503917571096746),(1408,11812593707),(1409,544988885588344857),(1410,170161290062386623195773580339346078449696),(1411,563000535318700064),(1412,117269494144196338226946082),(1413,5132066197312616961117213856063535),(1414,53332220059677),(1415,292766414929133593),(1416,122105197422654854925770786),(1417,5755771496303421685792),(1418,8295805143538884311115381986312224),(1419,1099011913969713298),(1420,133605831155925),(1421,132502896590993),(1422,563016481593163864),(1423,14564352146),(1424,1433766),(1425,132502896558225),(1426,129207784259722),(1427,1094478076094660755),(1428,8117414157133615882380),(1429,106115221553297),(1430,103366643761299),(1431,17780452848007418070235588965379039238),(1432,11745443879),(1433,522480785270726711),(1434,130299309342762),(1435,15906242735),(1436,1117025214578606255),(1437,114912589840528),(1438,873796744135131270),(1439,8966135548799832473746),(1440,1040432681274695830),(1441,8523413684433464967302),(1442,626471110792954147448361238576),(1443,292766414593564689),(1444,65288783381671362860073107),(1445,65289853522526062886723734),(1446,124801751007274),(1447,15772434634),(1448,69518621698681120282239015),(1449,599232499111764944048062873734),(1450,130306960687260),(1451,522480784532529207),(1452,129204025663563),(1453,136904767873113),(1454,517946396499173414),(1455,4169256924873861890073),(1456,3652689535766555082758),(1457,132504104689848),(1458,2213875028714240466983),(1459,18136064262251954406039599),(1460,79171280298031),(1461,128100688822320),(1462,100615448510550),(1463,100065759912075),(1464,9335043396576328892458),(1465,873799495061913738),(1466,1035927976296177703),(1467,1098993769745629280),(1468,562982392705753130),(1469,139102986543292),(1470,100615380688935),(1471,9187577545770603921478),(1472,522480785875066930),(1473,1121528814205796553),(1474,1139547611231699156),(1475,139104597401787),(1476,9335174031210683580598),(1477,131951059927087),(1478,508963937799503889),(1479,8670987644720930898090),(1480,702630267789516861),(1481,132506923581610),(1482,15772434619),(1483,1099011915513610422),(1484,69823804929912089393676462),(1485,7084058690442968703023),(1486,12685017263),(1487,616567590700032047328494035089),(1488,103366643761291),(1489,136355885498589),(1490,1139547061408850107),(1491,824256600088977543),(1492,1135043461848514738),(1493,16174669990),(1494,105561237168192),(1495,864793943195304000),(1496,12550791322),(1497,127008760971398),(1498,1058470169796821162),(1499,1094503917571063974),(1500,1035933472713662528),(1501,105560029061184),(1502,127008760971335),(1503,1139543759182545066),(1504,1139547061341700271),(1505,139103993348271),(1506,138548934877277),(1507,85221144526906),(1508,6752301060729179553878),(1509,102264245534767),(1510,102265051127866),(1511,819740900598718518),(1512,1139543212648366256),(1513,309521584144385946649568280610),(1514,58829241442374),(1515,819734302320672815),(1516,8929070911221920907410),(1517,1139547611231781052),(1518,247614305056168015007240699910),(1519,127005338452103),(1520,1058470169796796554),(1521,127005405601927),(1522,96768768532615),(1523,626471715551056932226150563996),(1524,9335115465721481019580),(1525,132506923581615),(1526,131957033582809),(1527,1121530463741853880),(1528,117112015749264),(1529,15906234534),(1530,544997684567400496),(1531,4464621031976145002543),(1532,134705611301043),(1533,65289410570967669760229521),(1534,1121528814205984944),(1535,436896997979717657),(1536,58830046748698),(1537,8892285521561663324305),(1538,486447590205251631),(1539,139104060145757),(1540,9187528014428355788994),(1541,517972787932479526),(1542,12953444522),(1543,10201538649),(1544,136349643120727),(1545,1121502422637977753),(1546,16644243545),(1547,16175136943),(1548,1135035757279961163),(1549,83569393999950),(1550,1053925882802675799),(1551,1089954680358510679),(1552,869298093987381264),(1553,139101174431919),(1554,12953518255),(1555,15772025007),(1556,129204428857483),(1557,508966136890007569),(1558,127555698098265),(1559,436898097625964618),(1560,84122774093878),(1561,4612231017760484425793),(1562,76471494575357100204613680),(1563,53331280240666),(1564,436884902009765917),(1565,436884901942657053),(1566,129758144512204),(1567,7718199374),(1568,9150454358104572559512),(1569,73146875099735434166681735),(1570,2028456387020128378939315813761030),(1571,9335119983613550919734),(1572,517972787999858726),(1573,9150454358654328373400),(1574,1134986279256858705),(1575,702640713217220636),(1576,75264635363083714307678358),(1577,468430991934480422),(1578,309519770608064546719953993776),(1579,14027415690),(1580,8929260061856313491623),(1581,1135033558256771143),(1582,74962293209700666021634215),(1583,3579064714900986748998),(1584,7084252339176946802713),(1585,1094498966211616915),(1586,1117024664487215270),(1587,9298276032309361516649),(1588,792729752423284875),(1589,79172421288017),(1590,134156727894237),(1591,936845490255011985),(1592,1094504467595583665),(1593,1121530463808970936),(1594,7158160955549590634634),(1595,7158165463547801387146),(1596,9150675058121249792105),(1597,63228361768982),(1598,133047350132758),(1599,1135040155125456982),(1600,1089997561311977543),(1601,16174768303),(1602,128103306305670),(1603,139104395952316),(1604,63779392733271),(1605,1139547061408899260),(1606,130304745889970),(1607,106115422945455),(1608,1427696060947824674),(1609,544999334170386488),(1610,163424406938721689829441093638),(1611,102815746990234),(1612,1094478076094898346),(1613,792721505079361617),(1614,18777373889419200718953653516160606242),(1615,1139547061408858300),(1616,1139547609755197624),(1617,136903225057464),(1618,9298262511619103187123),(1619,1139547061408465073),(1620,129207784317098),(1621,8965919329282165276698),(1622,9298280544163245916344),(1623,1135044011537268920),(1624,517946396499173398),(1625,1035927975088218151),(1626,9187564043226314096814),(1627,139104395731128),(1628,481918149437308975),(1629,1139547611231748280),(1630,7181434955),(1631,1139516821147631786),(1632,4243215040154167599151),(1633,1139544861982597307),(1634,1035927981665935494),(1635,435807788576083382161075789874),(1636,517967289300230166),(1637,139104932995265),(1638,9187582063123052830896),(1639,8928908745346887942176),(1640,702641815480746077),(1641,684626314707345437),(1642,9150620988537844391975),(1644,106115489988753),(1645,1094503914685292727),(1646,9664462895),(1647,508942496047685664),(1648,265742617134940179),(1649,139101174210617),(1650,129207784300714),(1651,5755816532299695390737),(1652,5940540695257981255697),(1653,136901546647641),(1654,102266796662923),(1655,6826119564422446178474),(1656,56826413437437686773571754),(1657,106115489857681),(1658,4612194984014454849553),(1659,130307631538351),(1660,130306087846033),(1661,6936696433977169379421),(1662,87971266240647),(1663,123617277192009961460531234),(1664,14942159969718018203654),(1665,153824911840690535514680318538991209349154),(1666,1382810917918279478733549529661930011007139872),(1667,37783101309056310873382960),(1668,544988886527975456),(1669,837770698042949747),(1670,74960485185533728843595808),(1671,544999332492484681),(1672,9150666051479267631279),(1673,8523269557150291386514),(1675,71335294344860004019265589),(1676,2069053383902744701677382563856418),(1677,132504104468637),(1678,85220540555338),(1680,68725986951200),(1681,477901983808778872989948846166),(1682,1121528813869990059),(1683,11745443889),(1684,1049465722005479594),(1685,508963937799643153),(1686,87971467542675),(1687,87971467567251),(1688,133605830836370),(1689,9335137975472475209885),(1690,436899746691678225),(1691,9187307279764444356668),(1692,720660606466015270),(1693,91812912316438),(1694,6457126125706261487666),(1696,563003285104230429),(1697,4612194972466428485649),(1698,626472924476813472813390716975),(1699,563012082338103313),(1700,12953444512),(1701,1116976276981907488),(1702,5313171253318732398624),(1703,73450914551732747451179064),(1704,2250768520160596942870),(1705,544999330344738857),(1706,53331817357341),(1707,1328616869145673762),(1708,8006535508465203986464),(1709,53331616178208),(1710,47283362340893),(1711,292766964819165209),(1712,139102986404017),(1713,11419263978793267819125478529321830429804783165450),(1714,85216178167858),(1715,97318523813904),(1716,1139547611231649980),(1717,66498926925102680015872140),(1718,4611978784842115850287),(1719,108807751488354105707266086),(1720,1139547611231649981),(1721,130299711848496),(1722,616565172479246244871398096982),(1723,9335174030110232223920),(1724,37781330205429361757511722),(1725,1121528814138876080),(1726,5132066197314314223743363162005551),(1727,1085473624947343376),(1728,544965794837422121),(1729,563016481593106492),(1731,9335174031760976265410),(1732,74959156884873875559202848),(1733,1116998821265514582),(1734,544988887400448073),(1736,139104597401793),(1741,8276099617318823726808539922333746),(1742,9335174031210683621558),(1743,9335137999113586016450),(1744,20605468108576883563903313594571620386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c441803d0899 0x15642ad83c50b1e 0x1e243a9848b0aa6 0x5c0eb820b0da6) (w 0x23c377870b049a 0x156c6a942818e4a 0x13c401e85bd1106 0x2ba19acc0509c2)) (q (w 0x18e42ad85e1111a 0xcd424084870aa6 0x93400b82810f1a 0xa540eb81e1141e) (w 0x1d4c1058213052e 0x1e4c15a86d30f12 0x2843c589d70f22 0x1bbc3c3822b07aa))) (q (q (w 0x444392870b011e 0x2bc2ff8248815f 0xf5415a822b0e16 0x17cc24385aa815f) (w 0x353c3c688830b9a 0x82c10682950482 0x1e2c36987890ea6 0x14dc0b4816f02ce)) (q (w 0xcd62bb85be8503 0xb2a246c3e90495 0x17142d5c60d01d6 0x178613185cd0bde) (w 0x1d4c15180f5091a 0xb8c2d186d30f12 0x73c5a2878c891b 0xa0424681970336)))) (q (q (q (w 0x5a40b781670f16 0x17841f48cb08503 0x1e243a982a301ea 0x85417185a30da6) (w 0x5a414081d50f22 0x1c943c980af02de 0x44404786ef0e16 0x2be05083d50456)) (q (w 0x8543c88d9d1af9 0x155a140c70b0416 0x36742b9878d1a8a 0x44404786ef0e4a) (w 0x2843c580af0456 0x155e31d8d9a891b 0xeac1dc801700cd 0x174c0c881950a4a))) (q (q (w 0x66c0cc85570bb2 0x9241278237097a 0x174a00bc6d30f12 0x1312033c6d30f12) (w 0x16ac5b044bd8692 0x194c1ef80f50bde 0xfa46a8823700ce 0x1c2c36987890546)) (q (w 0xa042c182e30b46 0x1f465840678f16 0x121431d85d1046e 0x368411e85430a8a) (w 0x5a4033819b0332 0x12343c8801702de 0x1b4c3c487530502 0xf542d1870b0e4a))))) (q (q (q (q (w 0x1bbc05085830f16 0x2bc665878f011e 0x5e3c3822b0222 0xb2c07680eb0b9d) (w 0x19e0b285ef0c1a 0x1baa047c5030a61 0x7ac61040a187e6 0x17c33740af83c2)) (q (w 0x8ae65c878c81db 0x2f22140c0ed0ee9 0x4e435a8d2f1852 0x20142c481e1025a) (w 0x1c9415d8b030d26 0x270a1eac0170f0e 0x27e40f0820b1602 0xf543c68365100a))) (q (q (w 0x11543ba87250576 0xce21eac7930f0e 0x18c41bc886b0936 0x18541d08479084e) (w 0x13c45848b110a62 0x16cc3c785670ad2 0x20140f081e90b62 0x1e4c36987890ea6)) (q (w 0x1dd422a87870576 0x1e543c383d50dde 0x360c3c843d58e4a 0xf5439287870576) (w 0x2eca1eac7930f2a 0x359409543e98916 0x11542c4812d091b 0x5c05b82590416)))) (q (q (q (w 0x1c943ca82bb0f0e 0xf5413d869304be 0x18bc21643d58f26 0x70c276442d8be2) (w 0x144c55644c5836e 0x300a2abc5310a66 0x17662ab85ab877a 0x16ca2f0c1a503b5)) (q (w 0x78454c853109e2 0xaec3c384551466 0x19ba2f8c7250f2a 0x8722ffc05f040a) (w 0x876150829d00fe 0x37410283f70bb1 0x3ec40b802f01ca 0xa1c05b89fd0256))) (q (q (w 0x50435a86930cde 0x17c40968139027e 0x5c1ea87870eaa 0x27f42f08c768be3) (w 0xbbc519825f03c2 0x5c39282bb0eaa 0xdfc37745e18f2a 0x1e3c3ca87250bc2)) (q (w 0x3ec63b45e18be2 0x4ac1058d648be3 0xa1c05b860984b2 0x4b409f86930c5f) (w 0x1e5415d87870bc2 0x178600b83d50e4a 0x31ba321c99f1551 0xaec32146eb83ee)))))) (q (q (q (q (q (w 0xf543ca878708aa 0x4aa3e7c73d0e4a 0x17c605b8d2f0be2 0x65c2d984f109d5) (w 0xaec6ba848f1386 0x82c3c384550e4a 0x5c14380b704b2 0x82c39282bb0456)) (q (w 0x5c14380b704b2 0xeac69b84788457 0x17c4377822b0576 0x19bc14384550eea) (w 0x4fc0a086b50d26 0x17843e7812d0272 0x1c943aa879507aa 0x8ae3c3873d002e))) (q (q (w 0x30541eaca7f1269 0x17863c387930d26 0x17c60fc88491781 0x2fa23e7c4830a91) (w 0x267e298888d947a 0x1e3c11585f1002d 0x1b944e886b48be3 0x14442978a3d0b2e)) (q (w 0x1c943aa825f03f2 0x283e15a82f093af 0xf5a556c1f90f1d 0x1f8c2a88b19044a) (w 0x256a581c5730aa6 0x120c0b384a30a22 0x1844581879115d6 0x1e3400b88490f16)))) (q (q (q (w 0x17c44eb880d155a 0x17c6115873d0f1e 0xbca4ebc25f0a9d 0x109c5274aad9a0a) (w 0x1e2c23e847f08a2 0x293e3c987890ea6 0x1e1c3ba83ab1092 0x275c26b80170b46)) (q (w 0x2f264248016968b 0x7bc15b8d570041 0x2ab417982ef0906 0x1b4c3c4878b096a) (w 0x1c943c98017047e 0x2ab44eb8bc8955b 0x1cf412f8b450f1a 0x17c411585a30f0e))) (q (q (w 0x9e43f64b458dde 0xadc1798bf50762 0x293a3f6c2f10ffe 0x293e26b87750756) (w 0x1ffc5e4c3ab0ee9 0x293c42481e10f0e 0x1e4c00b86ef0f0e 0xee46b34a4f8b46)) (q (w 0x1f7a601c1e10ffe 0x340c2de84230ab6 0x2fd415a83b509e2 0x308625a82f10ffe) (w 0x842418b010439 0x1e2417285eb0bf2 0x5c377823f0da6 0x3084392827304f2))))) (q (q (q (q (w 0x2ab413c82731806 0x1b4c3c487530f16 0x1e4c37785a30f0e 0xbc415a8ae28043) (w 0x3444248854d03c2 0x5fc28b884904ae 0x293c3c68021002e 0x17c4115873d168a)) (q (w 0x22fc23e40218dde 0x78417882b51792 0x1f8c5f68cba8bf3 0x35a41ac8622949f) (w 0x309a556c7e31976 0x188c23745f98bf2 0x17e62fc8786968b 0x15cc422880f19dd))) (q (q (w 0x300e3fc85c097db 0xa5426e84f10a36 0x269415a865307be 0x120c17982ef161e) (w 0x1b4c3c48bed0f22 0xa1c34985830b46 0x1c9412f80170a9e 0x2fb63c6878b0c22)) (q (w 0x2fb40bf854f03b9 0x2b025f6c01704be 0x174c23f847b0762 0x15042d08211081e) (w 0x12cc25b84b90a86 0x59c5f784a30ab6 0x1b4c3c4875315d6 0x1e2c3c880170a2e)))) (q (q (q (w 0x293c3c884830e4a 0x293e28b87870f16 0x2b063f181f71ab1 0xd4425880290679) (w 0x2d044248ac10922 0x1e345f68a4f02fe 0x1bbc2f880210bf2 0x8ac39e8787002e)) (q (w 0x140c4eb886a8043 0x17e60df8c8a8be3 0x22ba4ebc50318e2 0xad41774a4f889e) (w 0x23c51e8be91583 0x1d5428185f113ae 0x1fb43c545f184be 0x1e3a3f6c6d30f12))) (q (q (w 0x17c612f85f10fe6 0x228c363854d1309 0x8ac0e681b7037e 0x17c443580170042) (w 0x8411585030e7a 0x228c0dc8c8a93af 0x275e11589d7091e 0x2c4e3aa86231625)) (q (w 0x2fa25f6c3bf1185 0x211c0478a3d0372 0x3086281875518e2 0x12a457545f98bf2) (w 0x28f45f481b91146 0x30842fc808f17a2 0x5c3aa850313ae 0x1cf411580210be2))))))) (q (q (q (q (q (q (w 0x1e1c3f687248be3 0x8ac26b87930b46 0x1cf42f8878f03d2 0x65c0eb45f98042) (w 0x142c632884702ce 0x1fb63c781e90916 0x108c2a083dd08f5 0x18ec30e84850abe)) (q (w 0x1ffc58a83b1076a 0x17e424d87ed0f22 0x135c2f8878f03d2 0x1c9436987890ea6) (w 0x84115873d0f0e 0x81414043dd8f26 0x17e6288886b0be3 0x5ea3f6ca5b0a01))) (q (q (w 0x7a43ff83b1076a 0x1d4c2fc817b8f1e 0x5c11f86d30f12 0x1e3439287930f0e) (w 0x13841bc85008bf3 0x9e468c47ff980a 0x1e2417882b705e6 0x1e4c00b823f0da6)) (q (w 0x275e24d87250336 0x296e26583bf0a65 0x16ec485844f1801 0xb7c3ba83270aee) (w 0x14442988be9077a 0x2c5652d87250eaa 0xa84485c90b0e49 0x308639282b505be)))) (q (q (q (w 0x15c3118153023d 0x1d5415080e91216 0x242e52d87250336 0x1b9409183fd0af9) (w 0x188c0a9851100ae 0x308448582b90d6a 0x19bc52d8b150bc2 0x1d544eb81e103ce)) (q (w 0x17e4392878d0336 0x1e4c1ee878d02f6 0x1c9436987890ea6 0x1e1c39e8017047e) (w 0x2f6a0bdc0210456 0x34ca1eec503141e 0xad415c86b5036e 0xf7424788a305e2))) (q (q (w 0x1ad21eec7250eaa 0xe845f482df093a 0xf740f0808f147a 0x1b1a1eec7550a06) (w 0x5ac3f645e18ae6 0x301427081d706f2 0xadc2f087910906 0x1b4c3c482f1056a)) (q (w 0x1c940cd85170b46 0x5c54b8b028bf3 0xde432585009217 0x84460284e10ba6) (w 0x242c3c884831972 0x145c2d186d30f12 0x17e40f187250336 0x1e4424187fe9217))))) (q (q (q (q (w 0xadc2e985e10c96 0x17e40f1890b056a 0xf743c686110336 0x1c9436987890f16) (w 0x2f421eec5170b46 0x17861ee84c90be2 0xbc40f0851117f9 0x14444ca898e8be3)) (q (w 0x1ad458584910956 0x17842f882b50572 0x1d541ee849b0992 0x211a1eec7870e4a) (w 0x7a450745e18372 0x5ec1ee878f0be3 0x17e611580210e7a 0x19bc12f80710b41))) (q (q (w 0xe841dc840f05e6 0x11f423d81b70376 0x123c2278b1309d6 0x1c942858bdb0b82) (w 0xf743c781e90f0e 0x192e0f48aaa80e3 0x192c2d0840f08f5 0x17042278b13099a)) (q (w 0x1c942fc80710a16 0xf743c781e90f0e 0x8439e822b02f6 0x86432983de80e3) (w 0x63401e81730ba6 0x120c17984e103ae 0x1b4c3c487530f22 0x15cc6c341738336)))) (q (q (q (w 0x184417882b702e6 0x160c2d187550f16 0x5ce3c6878f03d2 0x7a4256816703ad) (w 0x26822fcc3dd0f1e 0x17e63aa85f9099a 0x75c0b38b6b0959 0x2c2c24885f909e2)) (q (w 0x126c66f82b90d6a 0x1e340cd85f102e6 0xf743c781e900e2 0x1cf4392802102f6) (w 0x7dc0ee40218456 0x3ec40b817d00e3 0x5ce05b8d2f0256 0x170431182051479))) (q (q (w 0x14920bdc7550a06 0x1e4c3c583dd896a 0x17045398ba28be3 0x35cc3aa85f98b7a) (w 0x1dd40bd878f0756 0x1e3c0f483ab0be2 0x5cc37782df02f6 0xa8a2f8c775002e)) (q (w 0x59c09580e911ce 0xa82325c19b03ae 0x192c17487ff921a 0x4fc34980b7025a) (w 0x1c940cd8787002e 0x2fb44d048e78dde 0x17c4473878c9217 0x1a4c0a0866f02e6)))))) (q (q (q (q (q (w 0x4b409c86b5027e 0x2d222f8c787002e 0x2ab461a822f081e 0x1e3c3aa8017050e) (w 0x133421985a091cf 0x7a447349d7850e 0x5ee3ba817b0f1e 0x2e6a473c48309c1)) (q (w 0x1704259884f09e2 0x1e2c4eb8623131e 0x12440cd836511ce 0x9643c8817b0f1a) (w 0x1bbc2f88287155a 0x2dc3ba82df02e6 0x50435a86930cde 0x840968139027e))) (q (q (w 0x1e1c00b87250eaa 0x32ea010c22b0e7a 0x19046b741738966 0x103c578417b8ba6) (w 0x283e1d58c350be3 0x8245dc3651175 0xb6417e4b0394de 0x1b042ae86c49617)) (q (w 0x1d34401871a9627 0x2d2613482ee962b 0x1aa25b5c9610e99 0x13dc4984ba384d2) (w 0x106469a878297db 0x4b443a8c2188f6 0x87e303821e98df 0x592303c4550f99)))) (q (q (q (w 0x31c6177826104ca 0x29e263bc1e71141 0x51c63741af835e 0x31be43a847a94f3) (w 0x335e20c812d028e 0x19f2677c48b1a61 0x220253cca7919ae 0x173c5884cd783ee)) (q (w 0x34160de82ae9a07 0x302c3df4d15838e 0x53453c4d19865e 0x1cfc41a892294f3) (w 0x88c44c879e9a3f 0x49443a8d1f13b6 0x4b40a386b7058e 0x29e43d187a10e7e))) (q (q (w 0xc14184840c94f3 0x74c0ee83029a3f 0x87a69bc1e102ce 0x16b210fc16100fe) (w 0x117430e847d06fa 0xbca69fc4170822 0x31c20f6c26503da 0x7b430e863119fe)) (q (w 0x11f420b84110766 0xb22638c45512c2 0xb4c1564c919922 0x353e24583889a8b) (w 0x76a286c50d09d9 0xb1c3594d5183ee 0x355e16386429aa7 0x16826acc32f1135))))) (q (q (q (q (w 0x11ec54d840f1096 0x359e559859e9acb 0x35ce0e381bf17f9 0x5346bacc4d08f9) (w 0x190a6bec875025a 0x2f1423e4d8388ca 0xb1c0a6812d189e 0x4b45e286429b0b)) (q (w 0x29e40a38d7d1b0a 0x35f60d5850c94f3 0x1ab42328d350e75 0x51c09686670e9a) (w 0x151253cca79029a 0x97c2048ceb99d6 0x79c1784d858496 0x361c5d883029b0f))) (q (q (w 0x51c09286b7058e 0x19c43d1873f025a 0x1f2253cc14d14f2 0x106433e4d8f879a) (w 0x1ff2610cc2108f6 0x1ff26c9c6c3189e 0x364c23287cd189a 0x132438a4d959842)) (q (w 0xd6c0194d978e22 0x19b41d586789b33 0x6dc4824d9b918e 0x53c53c46498c92) (w 0x368e1fc8ca494f3 0x306a6d2c41b0d15 0x369e23e847b075a 0x16741f98359086d)))) (q (q (q (w 0x11542d84da98b3e 0x224c57d86869b57 0x224c46d868a95f7 0x1a8c6ab868a9127) (w 0x258246dc41b0d02 0x11546d34d578836 0x106c35181490cb6 0x32926d3ca79025a)) (q (w 0x132463985a107ea 0x369c09689609b5b 0x36c6626847e9b5f 0x4b46d38daf0292) (w 0x36be47286669b4f 0x369c43a88db08f5 0x36c246dca79025a 0x30540a48da792c2))) (q (q (w 0x30540968c6f025a 0x2f6a46dca7911b6 0x17025aacd6916aa 0x143e31183270a1e) (w 0x1efa603c503180d 0x15126d8c7c50a06 0x32326d9c44f1162 0x6f45634c8d85aa)) (q (w 0x36d61978c0a958f 0xb545424db782e2 0x36ee1d5847e9b73 0x11fa6dec2d51a09) (w 0xeb424e4dbf9b36 0x14c46cd847c9b83 0xfe40db846f071a 0x17042de82af089e)))))))) (q (q (q (q (q (q (q (w 0x34d43334dc385aa 0x36f46e14dc58e76 0x371e1e689d29b87 0x197433d867708ae) (w 0xe840474dc99b0e 0xbc423e81e111a6 0x29e40968dc291a7 0x29e60a68125028e)) (q (w 0x1e6c2278dc70f3d 0x36e46de85c117b6 0x29e466e4db985aa 0x321a53cc303029a) (w 0x115c6c94dc385aa 0x9a43314c219842 0xbbc0f38d938cfa 0x22cc23d4dcb85e2))) (q (q (w 0x7a44c04dcd8b22 0x88c6de8c9e9303 0x19626dec2d5055a 0x36d632386371b6a) (w 0x34663e48d190f6d 0x373e04283fd0139 0x27326e8c4550cfd 0xb1c3e34dd387fa)) (q (w 0x1f4c1794dd58d7e 0x18c45884dd78606 0x14c41de846e9bb3 0x118c22f861c9bb7) (w 0x370c1fc8dda9bbb 0x376e10286c70a22 0x377e18489d30ec1 0x1f926f0c2c30ba5)))) (q (q (q (w 0xa041814de38746 0xe8c3184a7994f2 0x29e60a68a789bcb 0x379e111848b1751) (w 0x112c22280810b89 0x37a603180610732 0x1cd26f5c25f0b41 0x1c7c394866518e2)) (q (w 0x31c638087270d96 0x21d442d86431ae9 0x361a6bac12d028e 0x35d43d186710576) (w 0x31c6010812d18e2 0xae46bac05f0d65 0x37226f6c1e705e2 0x115c55488d30ae6))) (q (q (w 0x37b432e866d0572 0x2f2c09681470606 0x29e4181802118e2 0x19c40f38ce891a7) (w 0x29e41818bcb11a6 0x1e146c186b291a7 0x10444b74c7190b6 0x33a62408d5892df)) (q (w 0x1e82469c14d11a5 0x51c610867118ee 0x2c343544d83825a 0x360c3868833028e) (w 0x234c53c80210606 0x239418148d3829a 0x234e0a688d30cce 0x239653c8bcb0605))))) (q (q (q (q (w 0x2bac395816718a5 0x16843f184b30992 0x5344724d83850e 0x10c4189834291cb) (w 0x37263f18573155a 0xa8a6f6c20b053d 0x140c35e4def8336 0xad415c885f17b6)) (q (w 0x37c616f8c8690bf 0x35d615c8d750cb9 0xbc26f9c0f10d65 0x3c414f4d759aea) (w 0x35d40f3865d0572 0x51c09382590416 0x234c4728287025a 0x1f92469c14d0606))) (q (q (w 0x12542c648e588a2 0x51c6104d758932 0x2b541774c21825a 0x11fc23d83a71bba) (w 0x840a68c2095ab 0x361a469c8d314f2 0x53435b86710572 0x4b44698727028e)) (q (w 0x2962469ca790606 0x5346d74a598a22 0x18c2469c30311a6 0x168253cc45308a2) (w 0x29ec31b4c218992 0x301c23d4d878f62 0x301e41987150e26 0x12aa6d7cac71919)))) (q (q (q (w 0x23a6fac313061a 0x6ac5644df7840a 0x2bc26fdcd9d1bf3 0x1b2578c40f08e2) (w 0x6a40db8013005e 0xb4c02b82af164e 0x1f8c2188b549bfb 0x11f41ba844a9bff)) (q (w 0x1f745724e0188a6 0x132463985a10866 0x381622b86c09c07 0x47a703c1a9055d) (w 0x1fcc6ea4e0980ae 0x6ac2754dd585de 0x2732706cd151c17 0x37607280dd07ee))) (q (q (w 0x20024e6c2d31c0d 0x245a703c2ad14f6 0x8c06e4e0f8832 0x37605c89c704b6) (w 0x271e51e8b3b0a61 0x72a708c9610e35 0x8145164e13856a 0x385e16f8e089c2b)) (q (w 0x2acc19384cf0b41 0x20a45a88db49c33 0xc3c5a78b3f1686 0xc44186800f0022) (w 0xc3e18183130016 0x392414c099064d 0x275c1ad898504aa 0x16842cf8579064e)))))) (q (q (q (q (q (w 0x2dea5a8c2871566 0x2baa5bdc2df08d6 0xb7c5bd8b51155a 0x15d45754e1b850e) (w 0x10c42d0859f0dea 0x373270ec2870bb2 0x22543df4e1f85ca 0x9cc13c8164912b)) (q (w 0x1ea43b28d029c43 0x12cc5214d0383d2 0x388e16a8cda9487 0x242a6edcd331bb5) (w 0x30f26cfca5b1b3e 0x11542c44e258626 0x389e6ce87b28b13 0x38a628582df17b5))) (q (q (w 0xbb2715c1e91141 0x8ec2d74e2d83a6 0x9640598d309c5f 0x151445984488167) (w 0x2e7c33848b3879a 0x7840f481e70f3a 0x27d470e4e318eb2 0x132470a4e1d850e)) (q (w 0x38d628381ca9c67 0x38de3ac82d51bb5 0xc9a71ccca50b3d 0x20d44024e3b96f6) (w 0x14444468a589c7b 0x2a4443488d8eb2 0x181252cc26504c2 0x2172302c4c91562)))) (q (q (q (w 0x27c4a64e3f8272 0x253607e812b055a 0x92c2b480a91109 0x2962720c2690b22) (w 0x82c12782490156 0x29660eb81970556 0xed429082c514ad 0x390e46e84f311b2)) (q (w 0x29ec09580b510cd 0x1aca722c5fd01fa 0x2d409c812b01fa 0x26541d0833d08fa) (w 0x120426e84f112be 0x1dfc26484ad095e 0x5c40b4877b1c86 0x160c52c816703aa))) (q (q (w 0xcf63bc86d10e9e 0xcf43598e450ef9 0x3f435e433d9c7e 0x65c24982af14b2) (w 0x5c419781d7094e 0x172c2f180f6932b 0xab46fe822c8b97 0x19dc3b186bd01fa)) (q (w 0x18645494dfd8bfa 0x3dc15785e3032e 0x25041e683cf01d2 0x26546fe836513a6) (w 0x178e71f84551bbe 0xe2430cc10506e1 0x120415784ef89de 0xcbc0eb84a7032e))))) (q (q (q (q (w 0x33f46c3499582e2 0x2a4e2fe86bb01fa 0x34e431a81671765 0xab4095820b016a) (w 0x361e2fe80fd14f6 0xe64622841708f1 0x11542248941079e 0x6d405a8654988b)) (q (w 0x311407482af0256 0x2a4c6c386a50d72 0x17c2f184d7132a 0x38fc19e806100c6) (w 0x172a19ec4550bfa 0x38fc4e989410102 0x1e34040c36508aa 0x178e3ba86d30ea6))) (q (q (w 0x37f609580b5102d 0x1ad2721c0fd14f6 0x18c2f18e431c7e 0x17f419e877500c2) (w 0xca43ea884a867b 0x1ee424084b1095a 0x59c0ea817109c2 0x1dc43d7836514b2)) (q (w 0xbcc12f8d648bc7 0x361c5e286c50272 0x178c3e089950f72 0xcf619e87950f0a) (w 0x1c2438286c90101 0x30c409545e38e36 0x1aa253dc0fd14f6 0x178c3898a7b1c7e)))) (q (q (q (w 0x1c2438d806100c6 0xe34037433d867a 0x47c04c80cb08da 0x2d440f804f0232) (w 0x311469780e90256 0x17c71f86650d56 0x1ca4391873500c6 0xc0c19e80210d96)) (q (w 0x9a44a6433d91a6 0x1efa2f1c7830d66 0x92c0ae82690102 0x4ac105809f1a72) (w 0x178c22a8ddf055a 0xd9435e4d659c7e 0x359407480fd1282 0x25c26b2ce3f0bc6))) (q (q (w 0x4ac58980b5134e 0x3a461982ad055e 0x1ae43618c450832 0x26545498d870d4a) (w 0x1840318d6509ae 0x1c4a4b8ce3f0bc6 0x1840318a7b0102 0x1b2438287090d52)) (q (w 0x390c6b24a939c7e 0x25c403080630d6a 0x17f471f8a930bc6 0x4e44a686c48bc7) (w 0x1f3438d82691142 0x360472045e38bc6 0x245c2b48c45043e 0x18c20c82691866))))))) (q (q (q (q (q (q (w 0x1c0439a873300c2 0x1b2c38f87290e46 0xc0c19e85e30042 0x24c4223421f91a6) (w 0x11f420b83a30732 0x2d4703433d88f6 0x1aa21ccc0fd0256 0x674040444794f6)) (q (w 0x25361d585248bc7 0x33e455985270b35 0x149e2b98bdb0a2a 0x113c205839b08f1) (w 0x29ee2858bda92e3 0x2a4e09c81410cb9 0x97c18f85271bae 0x345407e8dff16aa))) (q (q (w 0x2f6c2b988d30d8e 0x91c07488b2863f 0xca4014840d0256 0x5c43bd84b11766) (w 0x1e0452c83cd02ce 0x12443a787790efa 0x170456382ac8a4f 0x274c226844f01d2)) (q (w 0x2c4e3d8885906ca 0x1af409c84570679 0x381219ec7a70db2 0xd94226844b079a) (w 0x2f6407480fd067a 0x149c030806316ab 0x1f5442745278bfa 0x12c425683650652)))) (q (q (q (w 0x149c3ba878b0f1a 0x12440eb816702e2 0xc7c56481970356 0x2282293c8d30606) (w 0x1e0c3598d658272 0x106413485909baf 0x16fc361855b1c0b 0xd94225844f08ae)) (q (w 0x359435a433d867a 0x184031833d0f26 0xcf607480fd1bae 0x1edc1b28b4d1765) (w 0x5c413487830f7e 0x2d40eb824b02ce 0x82c0cb812b013e 0xcf619e82ad055e))) (q (q (w 0x2d36592854d0df1 0x6ac15582af020a 0x234c1818527067a 0x1f2422b891a867b) (w 0x2b5a6b2c7930d86 0x1b0420c88b3048e 0x75c45081390d6a 0x2f6407480fd1aca)) (q (w 0xcf456481970bfa 0x91e46983030a4e 0x17f40d58b550e11 0xc7c564806100c6) (w 0xc0c12387090e16 0x2f3c225433d91a6 0x25c2293c0e901fa 0x13c409585c1013e))))) (q (q (q (q (w 0x149c157819709be 0x111a4b8c70906ca 0x1c4c61a8c070272 0x1c2419e883312e2) (w 0x91e46982470e16 0x113c26d89f113a5 0x15cc5ed8d6909e2 0x72408f433d86ca)) (q (w 0x113c5e680e90b82 0x1cc41e689d3089a 0x111e3968365067a 0x13c428189810e5d) (w 0x15044dd844492e3 0x16f42e0855b089e 0x29ec39883cd12e2 0x6742e549bb888e))) (q (q (w 0x274c22584df079e 0x16fc2de844f09e2 0x16441b2855b14ce 0x1c8c38f86cb0e5a) (w 0x156c4b885bc8b97 0x120425349f18b22 0x4e44f885ca96ab 0x1ccc134841905e6)) (q (w 0x8438087231376 0x234c181821f048e 0x37431a8b24843f 0x1a9435c8c44848f) (w 0xbcc09c86c50d66 0x3a400a80dd04be 0x38fc32a45cb81fa 0x40c08285cb1032)))) (q (q (q (w 0x38fc3ca45cb81fa 0x4ac07e85cb0d6a 0x2dc09545cb816e 0x301e64685c097b3) (w 0x22cc224820b089e 0x191c40b8d65879a 0x3a407e810501ba 0xa1c18f886d0256)) (q (w 0x205e46980b70b96 0x375e30881830c69 0xab442081031a62 0x30da420c22311fe) (w 0x1ef43608c3786ca 0x1ad2703cd650f02 0x381c3ba878d186e 0x210409580e901fa))) (q (q (w 0x30de46985cb016e 0x3f408282a9048d 0x91e05b825910da 0x4aa703c28717b2) (w 0x336c5d24e41848e 0x234c2e58c37102e 0x75c03185e28b97 0x205e07d812a8bc7)) (q (w 0xa1c12d81670bc5 0x2dc38f86cb0606 0x172c39a872d0e46 0xe40404c37843e) (w 0x1ccc20c8a670896 0x8439a8455186e 0x1cb41b2871f0d96 0x30de10f85cb0e46)))))) (q (q (q (q (q (w 0x3a4225844f190d 0x4ac391872d06ca 0x1ccc20c8c350e5e 0x2dc0108c37088e) (w 0x234c10f85cb0e46 0x4ac0748c44986f 0x1ca43658c8780c6 0x1cd4721c723016e)) (q (w 0x13b421988e09c8b 0x65c4b88d830b82 0xa1c50781d70e5e 0x360e143825b02ce) (w 0x384723c8650255 0x1cbc4b8897f0b82 0x2dc4f88c3504be 0x1ccc20c87330e46))) (q (q (w 0x391439180b71b06 0x87c2e58021186e 0x250210fc8d30606 0x178c0b780810072) (w 0x232c2df408186ca 0x178e22784730b97 0x75c2518197159d 0x21fc0eb497182e2)) (q (w 0xe9c6c6487f9006 0x112c1e9844892ff 0x164c499847887a7 0x10644f8cdcd0bc6) (w 0x26a261bc269159f 0x34fc23d49a98a0a 0x156c6d582e919fe 0x65c27084810aa2)))) (q (q (q (w 0x1f0c4a080e9055e 0xd944e983c5079a 0x1b6c3d4876508aa 0x1f1c3dd878f0efe) (w 0x278269fc1e303d2 0x15d44ef859f0416 0x1dec0b885d90862 0x277e3a88b9f0c22)) (q (w 0x120c0748a370a91 0x32d41e6877b0892 0x11544ef84910f02 0x1c243c2877d0cda) (w 0xe844de867493bf 0xabc0de853117fa 0x19dc1b2894101d2 0x13c44a1847c93c3))) (q (q (w 0x784299852f0742 0x28de0b88c529287 0x6a42ec800b0c6d 0x15441578b270aea) (w 0x274c4a083c501d2 0x12cc51b87b106ca 0x278430884551286 0x32d2593c1e103ce)) (q (w 0x2c9c5cfcb9f0626 0x7840f389df13c2 0x28dc49989bc93c3 0x2c9c5cf87b8964f) (w 0x277c4f0867f0f82 0xaaa4f0c1e103ce 0x14bc563c1bd158e 0x274c22a87b8973f))))) (q (q (q (q (w 0x12cc51b87b110b2 0x27842488cb5173e 0x21660f081e713be 0xabc4de81bd1599) (w 0xd944a185271b2e 0x2164389871b08aa 0x7840f381e913be 0xbac1cd847c8a4f)) (q (w 0xab4252820b0492 0x12cc42780e902e2 0x11541b289430896 0x1dd4385878d0f2a) (w 0x149e69f81e90a4e 0x21664e9844f16e1 0x1dfc3e18365079a 0x19b24efc7bb0f1e))) (q (q (w 0x19da4f0c7511bb6 0x2c4a5b8c7631bb6 0xd9459384df15da 0x32d4473878a95db) (w 0x2162473c79106ca 0x2bb438b8365124e 0x277c4f08b7111ce 0xc7c5648491032e)) (q (w 0x79c0f481e10a4e 0x1324395431f8606 0x11544a18b270a4f 0x1c8c39689bb0e6a) (w 0xc7c01087010e5e 0xc0c10f81e903c2 0x233c4a1431f91a6 0x216622a82690832)))) (q (q (q (w 0x1dd438487850f06 0x1f0442c87be91cf 0x156c67f8daa9377 0x121c2a889df8c76) (w 0x138424081630926 0xf1407482af032e 0x278629b89191282 0x12cc29789b9131d)) (q (w 0x106452d85931373 0x19fc3e687b904d2 0x269c1b28b2713c2 0x2bb60f181e703c2) (w 0x2c4e13484190b25 0x1f241b283cd1231 0x2e7c2598b130f9a 0x239c0f089bb15da))) (q (q (w 0xbac4674aed9a7e 0x11544b08d839286 0x363638d88330e32 0x31fc401817113c1) (w 0x12cc156858f0416 0x11544a0894301d2 0x1e543c9882f06ca 0x239c6c68aed0f1a)) (q (w 0x34524f0cd3f03c6 0x156c35f85bd01fa 0x10646e685910272 0x1c543e2878f04d2) (w 0x1dbc6ed867c95db 0x29e45884d3f986e 0xbac139847b1a12 0x20cc38c8e4593e2))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c36487050e12 0x376c3374e4983c2 0x392469f8ddb8eaa 0x79c0f481e115da) (w 0x1cd24f0c30313c2 0x1cbc3998c3710b2 0xc7c4f080210e02 0xc0c10f81e903c2)) (q (w 0xb141b984fc863f 0x15d46d585ad064e 0x122c2668b970ab6 0x78c2598a370f66) (w 0x11543d486db09ae 0x2e5a42cc1e90e2a 0x135c240848913be 0xcbc25349df8a6e))) (q (q (w 0x1ecc245802a93c3 0x78c42c89df1ab2 0x1c543d486db0efe 0x340a42cc1e90f1e) (w 0x36142b280ab0152 0x3a4156820b0a8a 0xf3448c844906ce 0x1b6c22a88590f86)) (q (w 0x2a0c3e3878f0efe 0x30f22b2c1e90e2a 0x128c24089df8a0e 0x12cc264877b02e2) (w 0x19b422a89a91286 0x2a0e0f081e70f0a 0x78451b84b31459 0xabc30c84ec95db)))) (q (q (q (w 0x18664d481ab0a0e 0x250a681c4c90cea 0x2bb45414d3f88aa 0x79c0f08d0295db) (w 0x15940f08aed145a 0xcbc0e984a4945b 0x1c6c69f84b31b2e 0x15940f48a2d0e12)) (q (w 0x28b430c866e945b 0x15960f381e10aca 0x25fc23c8de51621 0x10642c885690ace) (w 0x1ea43b2845504d2 0x1f143c7877f0db6 0x18660f487150f8e 0x1eda516c48b13bd))) (q (q (w 0x317a576ca371626 0x1f3462d839f0832 0x12cc2998d3f0742 0x28b262fc1e115da) (w 0x2c4c33e8d039352 0x296c33f4de58966 0x122c6f28d3f131e 0x2c226f2c1e1134e)) (q (w 0x3a45424e4b8be6 0x1f2422a83cd0892 0x2a162598b130f9a 0x1584229832b1bb1) (w 0x222c2c8847915b6 0x1f343e582690832 0xe8437087af0ee2 0x379454285331a7e))))) (q (q (q (q (w 0x2a160f381e118be 0x18ac318835f12b1 0x15a42ae85671622 0x34fc4bf84b30b1e) (w 0x1e543c9882f08aa 0x2a143a987890da6 0x159430c88e71b1a 0x159618f8303043e)) (q (w 0x1eca315ca7b1bf1 0x200c0b38171095a 0xab4157820b09ca 0x16f435f84b301fa) (w 0x37342ad81391626 0x1e3c20c82690b22 0x7a431587150f8a 0x2fa41c68e248c57))) (q (q (w 0x140c1aa89598b82 0x18ac542cbd1011e 0x87c0f083030aca 0x149c3994565863e) (w 0x34fc2598b13146e 0x2fa2293c1e90e5e 0x2f44047850306aa 0x1cbc39185270e6a)) (q (w 0x159401087010e42 0x87c0f481e1063e 0xb94582431f8606 0x371c3e1435585d6) (w 0x1dfc3c787bb1082 0xf3448684488acb 0x159466d87c30c57 0x1cbc3e3878f08aa)))) (q (q (q (w 0x4aa582c0b703d2 0x36b40c380dd01fa 0x2dc143825904b6 0x1e0c20c8b1c9b5b) (w 0xd542c94b1d8f02 0x1eac3e48de58832 0x37943df4e258dba 0xf344e987a70db2)) (q (w 0x12cc58e8ddf1c4a 0x382258ecd3f08aa 0x1134227887501d2 0x1f2c1b283cd13a6) (w 0x2c7433f87850f82 0x108c27b861c963b 0x30cc2d68cff084e 0x1e4463f84551132))) (q (q (w 0x1b4c3c687950f26 0x36b458e87530f12 0x152a211c0b71082 0x96c0c380dd0046) (w 0x233a06ec2871c3a 0x1ccc69f841906aa 0x1c8c39a80dd084f 0x1c7c39487210cca)) (q (w 0x78421180210d96 0x2c1405b81e303ce 0x234c181821f063e 0x2dc31587c881bb) (w 0x164c17589608847 0x34fc25984230832 0x91c157442388aa 0x12cc2c9825f0356)))))) (q (q (q (q (q (w 0x19fc3e684191c2a 0x34fa211ccdb0846 0x1e4c63f83551112 0x1e2436987750f2a) (w 0x78c0f384230ea6 0x3821aace0719b6 0x2acc70c859f07fa 0x26a42138423850e)) (q (w 0x1c8433287230e6a 0x84365871f0e52 0x2dc58280dd06aa 0x87c0f181e703c2) (w 0x37618f88d30606 0x17042ad8a0b1919 0x1f0c22783cd0b7e 0x1e3c05b88410aca))) (q (q (w 0x1f0c4868d6486ab 0x1cbc3c7835519b6 0x274a1aac0b703d2 0x19ec33683cd1b66) (w 0x1bd42558db4884f 0x2c186800f0ea2 0x59c21388510846 0x21b412c825b0416)) (q (w 0x1596248828716e2 0x19dc2138a391ac9 0x106472244278cf6 0x1da43d587c90c57) (w 0x1bd60f087810dba 0x3594444c0e912a1 0x7842b284270dea 0x21046ed80b703ce)))) (q (q (q (w 0x109e05b81e703c2 0x1c8c223862b0e65 0x84365871f0e52 0x3741aa81e1084e) (w 0x234c181821f063e 0xc7c06e8355150a 0x87c0f088d30606 0x87e13482ec81bb)) (q (w 0xc7e3be84f30efd 0x1afa1aac2d30d65 0xd544cc842785a6 0x36ac2ad859f081e) (w 0x97c178813908aa 0x34e21aac2b505da 0x102a223c1d711da 0x114454e8447048a))) (q (q (w 0x1684207847908a6 0xeac07e85250966 0x1f1c3c286c504ca 0xbb412f83550e36) (w 0x160c15a82f10272 0x2bd42cd43558606 0xeac4cc855b081e 0x1e3c3ca84551b56)) (q (w 0xd5615a83550eea 0x11543218139084d 0xc0c1aa81e90f8e 0x28dc35d4355856a) (w 0x11e41d08a4a884f 0x156c278859f081e 0x97c22a8dab0b66 0x1b122b2c2b505da))))) (q (q (q (q (w 0x1594178813905a6 0x17c33f4565856a 0x1ad421386b28c57 0x190c25981390d52) (w 0x71c5e2852f17fa 0x1bd60f082b505a6 0x233e29881391531 0xb4c0e38bc50d8a)) (q (w 0x15940f086f511db 0x3444a845658606 0xd562b2835481a3 0x1e0a2b2cba30d85) (w 0x159237ac70904d2 0xbc409c82ed05a6 0xbb2505c619056a 0x11e251cce3f0aca))) (q (q (w 0xb4c51c4a9d959a 0x87c3e64acd856a 0xad4566821f8e36 0x1b0c20c86b4959b) (w 0xe8423e813908f2 0x2c1616981c70a62 0x23b258ec1e108aa 0x282c5668b1d03c2)) (q (w 0x374469830306aa 0x1cbc639872a86ab 0x103c259899912e2 0x13c4399859f0b3a) (w 0xbb42d9825f04d2 0x1154040855b0e5a 0x1c8c39a85271b56 0x84365871f0e02)))) (q (q (q (w 0x37415a830306aa 0xf3451d8ad68103 0x1684360855b081e 0x14942598cbb0b3a) (w 0x1afc359825f0756 0xd56178813905da 0x2a6a293c41908f5 0x35643d948ed88ae)) (q (w 0x11e44998b1292e3 0x17c44cc49338832 0x30e435545f18756 0x2922505c2b505be) (w 0x233a524c6ab179a 0xb7c0e386ab179a 0x282c0f081e90e5e 0x20406e830305aa))) (q (q (w 0x964153812a8103 0x234c14380b7054f 0xbb2467c08101ba 0x2dc15a82a704be) (w 0x4e420c8966959b 0x1afc3e3878f0f8a 0xb4c5e28b0503d2 0xc0c4678acd03c2)) (q (w 0xb5404080dd11a6 0x37a441d48cf81ba 0x25fc23c83a3159b 0x282c39a4b058ace) (w 0x234c18180211c86 0x282e06e8081119e 0x199458ec8510845 0x7840f481e70e5e))))))) (q (q (q (q (q (q (w 0x1cd405b87211416 0xc0c04080211c86 0x2922505c8cf11a6 0x282c399841905be) (w 0x233c0108e430e6a 0x20406e88d30606 0x37607d89508103 0x233e218809901c1)) (q (w 0x2682505c0990245 0x15c0378cf90062 0x18741e383369343 0x13042e685d30c2a) (w 0xec415b8a49896a 0x11e41768b13076a 0x9a420c82f30bc6 0x11fc5558af096e3))) (q (q (w 0xdfc3c283ab08fa 0xf341e3856c95e3 0x13e41b5856d9232 0x16cc312864f0332) (w 0x17bc6838d791b56 0x1de43c284550b9a 0x347c2e2436b8da2 0x84c12180150b9a)) (q (w 0xa7c31a815f0332 0x3ec1148d310542 0x47c5948ae501d2 0x12cc02b859d0b42) (w 0x149424b844f1ba2 0xdac1d589810be2 0x97c173826504c2 0x2bc40a085830526)))) (q (q (q (w 0x13e60cd89368427 0xe14286862591aa 0x1b40378481036e 0x2ca406c82291a62) (w 0x113c5728ab30246 0xa4c2f8859d0b42 0xeac29284b300ae 0x2f541ff89d281b3)) (q (w 0x1b41ae84c49747 0x47c06b80e90896 0x187261cc0570246 0x29cc1b987b915d2) (w 0x2e8c46a8c3908da 0x156c5ab87cb0aea 0x103c20b84110b36 0x1dc43d786e11332))) (q (q (w 0x12cc3c283ab0ee6 0x1ee4423862491ab 0x2cfc0db84811ab2 0x36c1eb88e900da) (w 0x48c594809901ae 0x12cc06c88d5089e 0x260402b852509e2 0x1dcc33f82b70756)) (q (w 0x84c40282ed0f0a 0x2bc40a082930042 0x35e46983030102 0x201422a825f0be1) (w 0x20406b87090e36 0x81421885d881af 0x5042ad866d0b3e 0x1dfc15d8a331b56))))) (q (q (q (q (w 0x2aca06cc7510f0a 0x36e2cf84fd06e6 0x1154109c55b0b66 0x38d2312c7a91b56) (w 0x84a46ac057040a 0x66c6d584550932 0x99415d8d7902be 0x462109c25f04c2)) (q (w 0x176404c88cf0252 0x18ac574c057040a 0x36418782130f8e 0x36a06cc25f0526) (w 0x16cc06dc19b0ab6 0x115415d8d790b62 0x1b443bc87510f0a 0x84e12f826104ca))) (q (q (w 0x20414980d90041 0x36606b88d30606 0x4a578c77315d1 0x3ec07c80df005e) (w 0x10c404c81190252 0x15c1028c398bb2 0x1dcc3e3862b19f3 0x20406c88050f0a)) (q (w 0x36606b88d30606 0x17c12f8ae90cc5 0x1c6c38a830f100a 0x8406b80d90e12) (w 0x20446983030526 0x36622a864281af 0x105c4ab4d078f0a 0x1f1c578862a9b5b)))) (q (q (q (w 0xb941758d0701b2 0x1e0206cc1e904be 0x32e4660820b0aa6 0x1df4308855b0ef6) (w 0xaec54185b10992 0x1e143bf84551a7e 0x28dc33a4a8383d2 0x79c69f84b30992)) (q (w 0x26404b8b169b67 0x82c10a81190f86 0x65c15089c301d2 0x13c415d80570396) (w 0x11546d585b30ab6 0x30e258bc2bb0cf2 0x2c5c6d98c3980ae 0xc3c0f381e903c2))) (q (q (w 0x8406b80d91506 0x234c18180810526 0x1f1c61c862a962f 0x364541830f162e) (w 0x78404082930042 0x234c18180d703d2 0x198c1878c3881b3 0x79c06c87090e2a)) (q (w 0xc0c06b81e103d2 0x204149802111a6 0x36609c86b281af 0x98418785f101b5) (w 0x35e42d885b304ca 0x1aa435c86a50d66 0xbb409c825f0d8a 0x36e42d829305e2)))))) (q (q (q (q (q (w 0x2c5e359813918e1 0x250c5fe84b3084d 0x13c409c86a90d7e 0x7a40f085b30c86) (w 0xbbc6d68238884f 0x4e4700810f078e 0x1dc436280f115e6 0x2c5c21386e10f5e)) (q (w 0x216c5e280db03c6 0xa4c010830301ae 0x239c30c40d78102 0x36e3c286f5100a) (w 0x193c276835d0ad9 0x65c0cd85ef0f7e 0x9946bc826902be 0xaec6d5823b0932))) (q (q (w 0x20cc5828718821f 0x13c408786c90e0a 0x11546d585b30932 0x2392087c2bb100a) (w 0x266426084bf08a6 0x17ac0b88a1a8473 0x1b8438d8d81162a 0xa5c497423b8f5e)) (q (w 0x8e44bf84790476 0x8ee37087af0ee2 0x2b4c0918a5b1051 0x1522213c057040a) (w 0x15b610a84c1879a 0x109c3dc48298902 0x113c229845113b2 0xadc11c87c70476)))) (q (q (q (w 0x106458982ed0966 0x1dc431587cd04d2 0x43c38d86e10f5e 0x8406b80db061e) (w 0x234c18180810526 0x122c6c789188477 0x26ec30d8c3d06be 0x2abc23c84171746)) (q (w 0x19f429883a1077a 0x24cc24c84f10eda 0xaec22a8dab0b66 0x113c21348e583c2) (w 0x1f3458989330966 0x363462f88e50c56 0x7840f481e70c32 0x35c06d830f0476))) (q (q (w 0xc0c04082930042 0x4e4362423b91a6 0x1f32213ca3905e2 0x363462f893311ca) (w 0x7840f481e70c32 0x8ec42d8bc5084e 0x8418180d701b6 0x2d5a06bc0810526)) (q (w 0x1e0432784110ae2 0xb9c55685ef08f6 0x160c2d1825f04ca 0xadc3a887790da2) (w 0x156c5ab87808477 0x13c42cd8bdb084f 0x11dc29285230966 0xe844d04571881e))))) (q (q (q (q (w 0x504336857108f2 0x1dfc3a8823b0fe6 0x239e2ad8b568ae3 0x24be6b484270b7d) (w 0x35dc0a082050cd9 0x113c11d857105e6 0x8ee3a8892f0c46 0x97c55684270b3d)) (q (w 0x11ac559823b05da 0x1c24359892f0ea2 0x36b44b7423b9876 0xb9c2e9847b08fa) (w 0x1ea43b2842784ca 0x15c612f85f10db6 0x250e0eb82950491 0x149424b841714ad))) (q (q (w 0x25be1d58981186a 0xe0c22580370099 0x2e8c30e84fb06be 0xde23b84170822) (w 0x191401b8de908f1 0x17342f685d30baa 0x25bc3d48765009b 0x250c0ae817102d2)) (q (w 0x168c2b882f30282 0xe0e15b8c3b0b06 0x167c2bc8b7b1c31 0x97c173847b081e) (w 0xc14183839e89f7 0x101a01bc477006e 0x37a42b8c3050612 0x1754322803708f2)))) (q (q (q (w 0xde2e685ed0ba6 0x3014485850b0f4d 0x124c24b86730f4a 0x5740b88169006e) (w 0x13ec17989430282 0x30ec2d183830a2e 0x175615b8293061e 0x1f0c2f6c5030f79)) (q (w 0x13c45ab88bb1302 0x35a42df85c10ab6 0x2d822eac5d5089e 0x152407a80f30156) (w 0x8541e688b31b0a 0x1f0c574867a92df 0xa4c1878aad12de 0x17c42398c349343))) (q (q (w 0x97c13282611342 0x175417882ed0282 0x5040b480368bab 0x109c28b82f31286) (w 0xadc61d85a30706 0x16fc47386c08707 0x25bc36049a19ad2 0x97c13282611bfe)) (q (w 0x2684227838305da 0x175435c86a50d5e 0x17c438a43839876 0x2a2227dc25f09f6) (w 0x156c38b8c3d124e 0x16f45ed871316f6 0x260461a84f11746 0x33e438a45d58756)))))))) (q (q (q (q (q (w 0xbcc0a086630baa 0x311c38944fb89f6 0x1abe27888bb1302 0x1c54176825f1c31) (w 0x113c23585d509f6 0x1abc2de85c10af2 0x8ec18783830d52 0xc0c04082931876)) (q (w 0xae4554423b91a6 0x11bc35985790272 0x35dc428844f0c46 0x1c243bf866d125e) (w 0x1d943f243838ea2 0x14c227dc6db0f52 0xe8c27d85d58a22 0x11f46d684110742))) (q (q (w 0x78415b82e908f6 0x1eea497c1e303d2 0x2d724d0ca7b067a 0x25bc14e81cf04c2) (w 0x1f0a4b7c1e3042a 0xc3c69989a19342 0x10446f149bb8526 0x36b436e87690f56)) (q (w 0xbac6ff847b08fa 0xcf435e4a1b84be 0x286a51cc6c114f6 0x28e409c82ef04c2) (w 0x78c497896f1376 0x7840f481e70706 0x22ec2f689a0925f 0x17042ad84f116ae)))) (q (q (q (w 0x24bc2278d690b7e 0x7840f481e70706 0x1abc4cf87148bdb 0x79c1c1830f0bda) (w 0xc0c11d81e103d2 0xa4c01080810526 0x287211dc0d70102 0x2dc415b817102d2)) (q (w 0x11e41a482ed1286 0x2c4c20c8dcd0bc6 0x7a461b877e8707 0x1e0c37a838303c2) (w 0x1d3c36887790e12 0x12046ac87b68707 0x1efc3e48c3d14e6 0x113c5d1846b16ae))) (q (q (w 0x16f42e086c30ab6 0x260461a84f10832 0x109a2f6cc3b0756 0x9a43b687ad0dbe) (w 0xdc24c8842884f 0x250c0a0815d02d2 0xadc61d842705e6 0x109e20c8590806f)) (q (w 0x13c445d8e051b61 0x210e2df85c10ab6 0x9941788c3b0099 0x1b7c3d6876d04c2) (w 0xdc176826900be 0x17b42d18843089e 0x290c23c40378706 0x1c542ad844f0b1a))))) (q (q (q (q (w 0x1abc61a85bd0b82 0xe0c01b88330e32 0x1eb436f8dd8806f 0x13620883a30eda) (w 0x11ec23e8dad0832 0x1322f6c2b705d2 0x98423d847d1b5a 0x2bb2026c2eb04d2)) (q (w 0x18f46cf833f098e 0x1b0c2f584690c46 0x1eb436f87c50cfa 0x130c1e38986898f) (w 0x17ac1d1863d0c62 0x11e436d87651622 0x2c4c61b897f1aea 0x7a40f084c70832))) (q (q (w 0x130e22781e303ce 0x4e4261820d16cd 0x113c2f6804d05de 0x1c52026c1e91086) (w 0xdc0f4804d1c92 0x8ec1498383061e 0xa4c010830301ae 0x2fe45f740378102)) (q (w 0x4c33f89f515e2 0x1f0407d805f164a 0xaec42d87850ee6 0x4ac0748a7d053e) (w 0x59c32581d7032e 0x2dc12c820b04b6 0x2bc433f404d850e 0x18bc15d885b0f8e)))) (q (q (q (w 0xa1c02681e903ce 0xdc04088d30606 0x16cc1d184fc809b 0x8e429240d788f2) (w 0x15c0e542398756 0x17c46a867e8477 0x96c0b381d7032e 0x19fa1c1c785016e)) (q (w 0x164c0a084b31c2a 0x1f1c1c1825f05e6 0x1f043e684190472 0x1b843d787710f0a) (w 0x192c15b82bb10b6 0x97c3044239816e 0x2dc11c838385da 0x114c228861c8473))) (q (q (w 0x1e142e985ed1b5a 0xaec37087af0ee2 0x130e0f182b705d2 0x11542c484191b05) (w 0x131e3c187850efe 0x15c1af8d1d0231 0x2e8c361861b0132 0x11e41938139082e)) (w 0xe841de8aaf08fa 0x19f43e28531147a 0x13c422a876d0ede 0xb13)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(11,12483739734),(12,30790016745479),(16,12886425686),(21,1044962122311057582),(22,891803995953234055),(27,58035376137024715138801729),(33,6494024117452704669832),(38,623997042516499165917477609537),(51,168796670681530297930579578663081989070854),(56,11745411217),(64,7084333434758779904058),(65,65289816507427531120648328),(69,846779546229465235),(71,1139543212648169648),(80,8892326058356624605360),(87,7121289951310011310127),(89,8966135534505979953305),(93,824242304827080728),(104,55919313131751158135791756),(107,1393949039022843952076290629080174433856192546),(108,702614873418768417),(109,623996739915699500437438160943),(110,707149264204210315),(118,79170609209391),(135,41209759577394586146595189684804386863),(136,138550948839510),(178,1819509228529057826),(185,1139547611231354985),(187,10846928735012546469894),(188,10847144907794660253702),(189,2434166482140530021328044186452002),(199,891353100192596835057327996998),(207,481939041164943371),(208,19949416053143155257720838),(215,846779546028187787),(246,292764215100571665),(265,2810232841676069059989179153024219610263978031),(269,14757656497436332810258),(270,282280554316432100969234645032),(271,76171477040505504209010736),(277,138551351525462),(284,2810231486363414064879305001873460866366963759),(285,8707709976289287053457),(291,71031291813405978875093145),(320,9664380975),(339,6973711534159880781974),(385,1425454),(391,7195067958344651825231),(396,14794739153262386675778),(399,1080992561818869838),(410,1139544311153205436),(411,98531217830747915955060808),(412,98531217821736868208263240),(413,15436677319),(414,9335174031207528489039),(417,134156727894228),(424,127008761258150),(426,42041886280947644289526162841718415408),(437,188579749777386547622480934173609063682202519485145128),(438,134156727779427),(439,15705145547),(440,13691871370),(443,51132592922694),(447,4612194960923368480800),(449,55314259881048554059817008),(452,129207784546474),(460,601709890642780653209315942553),(481,977396031527518352),(489,284756435575684562473986506758),(490,72842245180744792216436761),(491,14228807826),(494,544997684231667760),(495,112434676557185976996626482),(498,508960090381090833),(500,1094503917570801798),(503,1103497920874348738),(529,616566984871896539324799459478),(531,544999333096513592),(534,2434136767347830231678982132613144),(540,16644776088),(541,20605488388510002600252167781001789506),(547,56523185718672083380461606),(558,123315045737123898500644930),(578,194620672491619),(579,194621209362531),(580,194621209395299),(582,720658407778377778),(583,16242229475),(584,16242262243),(590,53331682918429),(591,116010960470195),(606,13282196222757367849000),(608,63228495978546),(609,5111781267699367647342155081850927),(610,15772238001),(611,5111781272233208504867026731761713),(617,9150670557827942711496),(631,1058470169796755611),(636,481939041500487727),(637,72539681625894416395173928),(638,277331515939669825596508405794),(639,307042076882518961542083969090),(640,1639378441600868428),(646,129206375235754),(647,76473450376141908490027165),(654,36574175444400737622622240),(659,544988887400505376),(660,463919145969901590),(661,8892380109250009637039),(668,37783248919046496480550986),(670,68727194738717),(677,792721505884709000),(679,97311141593120),(683,9187564032779745771696),(690,9150404801458388541468),(693,13724936103172250681428),(694,517967839056322615),(695,13724936101522781667380),(696,5906292803),(701,1117027414004564156),(708,1520376270918866949412169592127183570047182294976144351248),(714,76473745654662473696542925),(716,131957033476281),(725,1085484072456175761),(730,9335174027911947329752),(732,134706416558269),(738,14351864145614343323654),(739,73450914551734946742902844),(740,14499438098204019736582),(741,9335043396577268531256),(742,1747451634491129890),(743,14942159955973048975366),(744,15089733908562725388294),(745,1842027226665910306),(746,139104395854000),(747,3186959),(748,9187564032778806100113),(749,3186967),(752,1094504467595583677),(753,76471494611385897558933537),(754,3350811),(755,3318049),(756,3350817),(758,41208035490871210552014061679006851119),(759,1805998429646946338),(760,75262421181789881621930032),(761,3187043),(762,842274847426224303),(763,3186983),(764,76473708738664575417204924),(765,3350823),(766,102815075868819),(767,1085464822747357231),(768,3350833),(769,14352080331592878678034),(770,75264524642109965886406809),(771,1135043453593067613),(775,3350845),(776,15705358563),(777,2028448957264014187361744988487686),(778,3187015),(779,14647165200672710262850),(780,623996742055904629401433022511),(781,277331515939669829996165791810),(782,15052993570294320398402),(783,3285347),(784,12064621030353373036610),(785,1139532215182966941),(786,22747295584475692417391318430356370994264986157090),(788,213862125977699),(789,1134986279256711215),(791,9187302795410363875387),(792,14942313105852063088706),(793,3285357),(794,124804368777350),(795,1035908187906162790),(801,75260244393928839265746976),(803,1089951383434608754),(804,106115422945434),(805,55314259881071643736801327),(806,1080944184179867760),(810,702641815480746012),(811,1116972981198831736),(812,1053922586415644778),(851,6420169582762187407393),(856,657604719695413264),(867,139104597450940),(881,98410049232934),(882,9335151509361906958493),(885,936844940499198097),(889,9335174029561080512725),(890,1116992768381034553),(891,112434676557185976996888658),(892,139104597401788),(999,517972787932577842),(1000,864786793550454801),(1001,8855301942176215605295),(1002,508960089509019718),(1003,1117024657036886086),(1004,121510599205058),(1005,1117019159009239136),(1006,1094503917638443208),(1007,544999334170386520),(1008,8855473062466563088465),(1009,1139547611231617208),(1010,247613398103517356856889901090),(1011,15839617219),(1012,119311240405195),(1013,129205167055014),(1014,307042983687564127608225726498),(1015,463901001410535466),(1016,828762948495417479),(1017,508942495779250208),(1018,1080949679992873053),(1019,8855139778499468304443),(1020,121502545084448),(1021,6752310054181652938822),(1022,544988887064903712),(1023,720658407778377770),(1024,8965991420966902775942),(1025,544971292731129894),(1026,562985691509096496),(1027,544997684566941737),(1028,109962371203209),(1029,16174669994),(1030,16175161519),(1031,16980541611),(1032,1139543212648366288),(1033,1139547611231568050),(1034,851266649557827642),(1035,87971467542667),(1036,1134987379708313724),(1037,864771402066083904),(1038,80273610948704),(1039,837749804301860922),(1040,12953518240),(1041,130305081442464),(1042,139102986444960),(1043,1040432131049119914),(1044,1022380343170654263),(1045,106115489980576),(1046,139101174358176),(1047,1116998272918667321),(1048,1040432131183337622),(1049,136351656386614),(1050,1116998272918749241),(1051,1121496924475826326),(1052,7121294494496553648182),(1053,14315123807345938333762),(1054,106115422945458),(1055,1139516821147631770),(1056,8966171565502290649238),(1058,1139547611231699122),(1059,1094504467595583658),(1060,127005875372207),(1061,9298280537558256320614),(1062,1139547611231748312),(1063,1121524407836917846),(1064,1139543210634641553),(1065,139104395731104),(1066,1044962120432017583),(1067,127005875364010),(1068,2776773571559316453487765442276937321989677103),(1069,1134992872366907451),(1070,562985690770702365),(1071,42041886283432593488581453538317017147),(1072,15503745190),(1073,544997684231585830),(1074,14832328853),(1075,80273610948686),(1076,1053905541636317280),(1077,1117025214578606256),(1078,842274297670213779),(1079,132505715417264),(1080,1090000867430719627),(1081,7545932871587363591546438876299346),(1082,16912711773),(1083,15772238013),(1084,563008781253206045),(1085,292764765259038737),(1086,132502963200105),(1087,465521976517774797329270169638),(1088,12550799535),(1089,2028404386284037923460473700827142),(1090,247607957051741242705001398278),(1091,2170465435547780508135207559380998),(1092,84122707042331),(1093,544998782736703544),(1094,9335137972173134766176),(1095,3732396697470908235473500488482951),(1096,96768768417927),(1097,1116998270905163831),(1098,9150639005139001606187),(1099,139101174431901),(1100,563016481593065532),(1101,463924642386993199),(1102,6272586602632224104499),(1103,1085497266260017296),(1104,544971292731113504),(1105,1139543212648317098),(1106,139102985822317),(1107,134705007132828),(1108,1080916691489529873),(1109,129205167063215),(1110,139102985822269),(1111,1139544862318485724),(1112,139102986403957),(1113,9334899241254736248858),(1114,12685009066),(1115,1548463),(1116,517946946456313882),(1117,486447588930183215),(1118,1116981224045748279),(1119,9334899240155627520048),(1120,139102985756733),(1121,1085497268072218825),(1122,132506923434129),(1123,131947905556497),(1124,282280555275775397087943393307),(1125,134698295296056),(1126,128100017651782),(1127,75263491412736369298186390),(1128,8892267489015641079864),(1129,105564794527897),(1131,8523413684425008275478),(1132,563012083009683516),(1133,9298023807093211668567),(1134,563012083009585200),(1135,7084252354570109820987),(1136,121510599155912),(1137,96768768565387),(1138,188591443217915285214978728868171186734475207854399504),(1139,1103445136463323191),(1140,9298280542513307254996),(1141,544999332425170969),(1142,508960089508675613),(1143,136903694680169),(1144,436896998114123801),(1145,129204361674891),(1146,684627416971264024),(1147,106115221422129),(1148,136355885326525),(1149,9150454358654328242328),(1150,134156727500899),(1151,1094477526070509718),(1152,136905573728361),(1153,1094477526070542490),(1154,106115422830746),(1155,139104060407869),(1156,9335137998014409965762),(1157,626470506366937841476809498769),(1158,10738647067),(1159,508960090112655377),(1160,133605831188693),(1161,1012659133566734209357168435218),(1162,1094498968359362743),(1163,563016481593032760),(1164,68725986967626),(1165,63228093325338),(1166,247613398214211335395356065798),(1167,1085497268072161446),(1168,139104597278909),(1169,562985691307573277),(1170,4243192534800615694363),(1171,100063276326966),(1172,563012083009732682),(1173,1121528813870252208),(1174,869298094524833945),(1176,247614305056154502556540813318),(1177,596740296136165301770005258295),(1178,72845455022300008735309849),(1179,58830449401898),(1180,601696894284350887331099623488),(1181,8523269556600267137170),(1182,86322065752150),(1183,4464621029226963206169),(1184,68725986902042),(1185,18438295717155611565482022),(1186,9187577559523492823249),(1187,88515048603704),(1188,544997684231815238),(1189,130306155282576),(1190,508963939007717424),(1191,436896997308817433),(1192,84672664223889),(1193,75264192600716640590872729),(1194,106115422896285),(1195,436897547668758560),(1196,9335115480015736209596),(1197,132506990280809),(1198,1121530463808970968),(1199,1121528814205984976),(1200,68725987016736),(1201,508966138500882511),(1202,53332219789341),(1203,563003285641101341),(1204,869297544769020057),(1205,121502545149984),(1206,10738679831),(1208,594280736224122446237604962351),(1209,3579024175356843401242),(1210,9335174018564219273410),(1211,544983387359035417),(1212,436899747295928345),(1213,1121530462130856089),(1214,68723436568605),(1215,544988887400439881),(1216,4169450602749730758703),(1217,50582501416989),(1218,1035929081647349934),(1219,463919145969926223),(1220,16980541660),(1221,1139547611231781084),(1222,121509726724252),(1223,1044962122311205058),(1224,1040441478105342051),(1225,129758144053323),(1226,4766831778833996340730666189979695),(1227,111606604718109),(1228,508960090381549647),(1229,9298280542513844240568),(1230,124801549918278),(1231,9335137998562622144688),(1233,122408203798455938494070850),(1234,123616834470152191827386402),(1235,138555110088899),(1236,1085496716571312273),(1237,121502545150032),(1238,563012082338562127),(1239,563012082808397901),(1240,544992186337779753),(1241,4464621029227030569039),(1242,1121502422705299616),(1243,124802355322930),(1244,596756921781207461911952433226),(1246,481941790816600143),(1247,4169428084752130891850),(1248,1002761658545695085601533558850),(1249,562985691509047338),(1250,436884901674221593),(1251,1085497266192908432),(1252,132506990739645),(1253,1121530462130938039),(1254,102814874550411),(1255,106114617417881),(1256,292766415130460189),(1257,58830046773327),(1258,1085489020191482032),(1259,1121523314298642585),(1260,299613227610234533880162320418),(1261,12550815898),(1262,4612194984016132972623),(1263,132506923581644),(1264,463924643528040486),(1265,297140974715023048830643142690),(1266,103366643826845),(1267,68726724976669),(1268,9187573055923462799573),(1269,16617114724944771795730637837180223498),(1270,106114684551325),(1271,20106865608529699711243525526577807394),(1272,626470504595802672282905280568),(1273,139103993299101),(1274,1040432681274515591),(1275,15089909585234358575138),(1276,8965919329282500935740),(1277,10402545738),(1278,133603012305043),(1279,97311141625888),(1280,5050891948927261495167192035459104),(1281,1139540462862344379),(1282,133605830336595),(1283,10737639447),(1284,2214813719),(1285,66498779238544706291048588),(1286,129207784521837),(1287,626472922447477925940227072048),(1288,20771621605574722358532351492748804162),(1289,436884902009831449),(1290,544999332492271641),(1291,2028456387322359833842423351623686),(1292,2434166482744992868098160277864488),(1294,277330306866276256178634031138),(1295,9297942706013082640430),(1296,2535581007851665260734022372622370),(1297,106115422879904),(1298,132504104689824),(1299,1121529913046376658),(1300,16617114724944771758841647242074578950),(1301,14351864154961266040838),(1302,1094507216374653132),(1303,136903694680181),(1304,9187451394952519974969),(1305,562985691509030944),(1306,468430992672743503),(1307,3837386685927263756335),(1309,4280162584141565976599),(1310,132506990485680),(1311,16644776141),(1312,14905419600110645731362),(1314,110016824881923523581935690),(1315,1062978719844114637),(1316,1349348909589096867789526328560582645665660962),(1317,132506990543037),(1318,132505110683753),(1319,1139544862318485597),(1320,563013732679901276),(1321,2028456387322359833842424761040919),(1322,124802287943730),(1323,297137347494842340577020018722),(1324,255923412799412638828144482296189241647142),(1325,1085494517279621265),(1326,132505111371936),(1327,106115489988765),(1328,1085473625686147217),(1329,1094477525197996179),(1330,98414009008210),(1331,48384350740487),(1332,14351864145614947368966),(1333,1094504467595583690),(1334,112434676561689027271131220),(1335,106113610784913),(1336,76473450479729091858415686),(1337,8966180598543021744322),(1338,8929066404873044705419),(1339,134702590533720),(1340,14942313113000029519938),(1343,114905475383328),(1344,3283912303922983329866),(1345,41875732427400103335594216614011478063),(1346,1139543212648005808),(1347,129205569806490),(1349,2028456387322359833842975590596626),(1350,9335142504913780211913),(1351,1094477526137757831),(1352,76472675203001665288863776),(1353,702640713217089569),(1354,13282196222757367775281),(1355,101709188136992),(1356,114905475416096),(1357,508960090381475872),(1358,8892393589803596873816),(1359,1121502422705299632),(1360,936852638154358929),(1361,8929061901822569136274),(1362,1089998115900416135),(1363,136905573728345),(1365,101709188038688),(1367,563003285574426704),(1368,1044962122311344322),(1369,1121515617918664857),(1370,1121502421899804825),(1371,9298280542513911234761),(1372,1121502422705111193),(1373,1121523865061171353),(1374,562985691509096480),(1375,517970587902730319),(1376,103908211359776),(1377,139104060407995),(1378,139103993299131),(1379,1090001414569550006),(1380,1089974476467519658),(1381,127008761233513),(1382,16617216136993394627695550629100773410),(1383,626470504595802672282905272376),(1384,1085497268139327633),(1386,1349331213576545571999998492754858910251483165),(1387,63227824889878),(1388,1094478076094898330),(1389,63227824889926),(1390,4464580488581832122401),(1391,73449401725068866288173190),(1392,941364485729820833),(1393,139104597016753),(1394,138554908754137),(1395,9298280542513307263160),(1397,1089973376754573478),(1398,5030607065559335910252632764506159),(1399,124801549918246),(1401,50583038287901),(1402,128100688592944),(1403,9135411188751258165245873797788206449078548275226),(1404,819741454247182390),(1405,1116992773347090489),(1406,1058448728716075162),(1407,1094503917571096746),(1408,11812593707),(1409,837757502158413910),(1411,563000535318700064),(1412,117269494144196338226946082),(1413,106115221422237),(1414,53332220059677),(1415,292766414929133593),(1416,122105197422654854925770786),(1417,4464580493531110973495),(1420,133605831155925),(1421,132502896590993),(1422,42041886283435012336624115646599446673),(1423,14564352146),(1424,1433766),(1425,132502896558225),(1426,129207784259722),(1427,596740295619683486554586013743),(1428,8117414157133615882380),(1429,106115221553297),(1430,103366643761299),(1431,17780452848007418070235588965379039238),(1432,11745443879),(1433,522480785270726711),(1434,130299309342762),(1435,15906242735),(1436,1117025214578606255),(1437,114912589840528),(1438,873796744135131270),(1439,8966135548799832473746),(1440,1040432681274695830),(1441,8523413684433464967302),(1442,9335047913376606388418),(1443,292766414593564689),(1444,544971293066715168),(1445,65289853522526062886723734),(1446,76473524266694396681207946),(1447,15772434634),(1448,5132066185525811697936642084176025),(1449,599232499111764944048062873734),(1450,124801482539046),(1451,522480784532529207),(1452,129204025663563),(1453,136904767873113),(1454,517946396499173414),(1455,4169256924873861890073),(1456,3652689535766555082758),(1457,132504104689848),(1458,2213875028714240466983),(1460,79171280298031),(1461,9298023757610289201184),(1462,100615448510550),(1463,100065759912075),(1465,873799495061913738),(1466,1035927976296177703),(1467,1098993769745629280),(1468,562982392705753130),(1469,16980222109),(1470,100615380688935),(1471,9187577545770603921478),(1472,522480785875066930),(1473,1121528814205796553),(1474,1139547611231699156),(1475,139104597401787),(1476,9335174031210683580598),(1477,131951059927087),(1478,508963937799503889),(1479,8670987644720930898090),(1480,702630267789516861),(1481,132506923581610),(1482,15772434619),(1483,1099011915513610422),(1484,69823804929912089393676462),(1485,7084058690442968703023),(1486,12685017263),(1487,73148904462267073267417264),(1488,103366643761291),(1489,3948017611873668694095),(1490,1139547061408850107),(1491,824256600088977543),(1492,1135043461848514738),(1493,16174669990),(1494,105561237168192),(1495,864793943195304000),(1496,12550791322),(1497,127008760971398),(1498,1058470169796821162),(1499,1094503917571063974),(1500,1035933472713662528),(1501,105560029061184),(1502,127008760971335),(1503,1139543759182545066),(1504,1139547061341700271),(1505,139103993348271),(1506,138548934877277),(1507,85221144526906),(1508,62128917233745),(1509,102264245534767),(1510,102265051127866),(1511,819740900598718518),(1512,1139543212648366256),(1513,309521584144385946649568280610),(1514,58829241442374),(1515,819734302320672815),(1516,100616052621465),(1517,1139547611231781052),(1518,247614305056168015007240699910),(1519,127005338452103),(1520,1058470169796796554),(1521,127005405601927),(1522,96768768532615),(1523,626471715551056932226150563996),(1524,9335115465721481019580),(1525,132506923581615),(1526,20771398481735503308867247304284913670),(1528,117112015749264),(1529,15906234534),(1530,544997684567400496),(1531,4464621031976145002543),(1532,134705611301043),(1533,65289410570967669760229521),(1534,1121528814205984944),(1535,436896997979717657),(1536,58830046748698),(1537,9335115454169695780896),(1538,486447590205251631),(1539,1139531664621789362),(1540,9187528014428355788994),(1541,517972787932479526),(1542,12953444522),(1543,10201538649),(1544,136349643120727),(1545,1121502422637977753),(1546,16644243545),(1547,16175136943),(1548,1135035757279961163),(1549,83569393999950),(1550,1053925882802675799),(1551,1089954680358510679),(1552,1121528813870317752),(1553,139101174431919),(1554,12953518255),(1555,15772025007),(1556,129204428857483),(1557,508966136890007569),(1558,127555698098265),(1559,436898097625964618),(1560,84122774093878),(1561,4612231017760484425793),(1562,76471494575357100204613680),(1565,436884901942657053),(1566,129758144512204),(1567,7718199374),(1568,9150454358104572559512),(1569,73146875099735434166681735),(1570,309515236545895641354374168582),(1572,517972787999858726),(1573,9150454358654328373400),(1574,1134986279256858705),(1575,702640713217220636),(1576,75264635363083714307678358),(1577,468430991934480422),(1578,309519770608064546719953993776),(1579,14027415690),(1580,8929260061856313491623),(1581,1135033558256771143),(1582,74962293209700666021634215),(1583,343045836812805499780926684351523535069231),(1584,7084252339176946802713),(1585,1094498966211616915),(1586,1117024664487215270),(1587,9298276032309361516649),(1588,792729752423284875),(1589,79172421288017),(1590,134156727894237),(1591,1134992874514612256),(1593,1121530463808970936),(1594,7158160955549590634634),(1595,4464404830053214715921),(1596,9150675058121249792105),(1597,63228361768982),(1598,133047350132758),(1599,1135040155125456982),(1600,1089997561311977543),(1601,16174768303),(1602,128103306305670),(1603,3245556956378674530582931475652642),(1604,63779392733271),(1605,1139547061408899260),(1606,139104127246514),(1607,106115422945455),(1608,307039355139028688265290203164),(1609,544999334170386488),(1610,163424406938721689829441093638),(1611,102815746990234),(1612,1094478076094898346),(1613,792721505079361617),(1614,18777373889419200718953653516160606242),(1615,1139547061408858300),(1616,1139547609755197624),(1617,136903225057464),(1618,9298262511619103187123),(1619,1139547061408465073),(1620,129207784317098),(1621,8965919329282165276698),(1622,9298280544163245916344),(1623,1135044011537268920),(1624,517946396499173398),(1625,1035927975088218151),(1626,9187564043226314096814),(1627,139104395731128),(1628,481918149437308975),(1629,1139547611231748280),(1630,7181434955),(1631,1139516821147631786),(1632,4243215040154167599151),(1633,1139544861982597307),(1634,1035927981665935494),(1635,435807788576083382161075789874),(1636,517967289300230166),(1637,139104932995265),(1638,9187582063123052830896),(1639,8928908745346887942176),(1640,702641815480746077),(1641,684626314707345437),(1642,9150620988537844391975),(1643,12550791313),(1644,106115489988753),(1645,1094503914685292727),(1646,9664462895),(1647,508942496047685664),(1648,265742617134940179),(1649,139101174210617),(1650,129207784300714),(1651,5755816532299695390737),(1652,8375285728059813453871),(1653,9187307274266684833842),(1654,102266796662923),(1655,1094503917570900114),(1656,56826413437437686773571754),(1657,106115489857681),(1658,4612194984014454849553),(1659,130307631538351),(1661,6936696433977169379421),(1662,87971266240647),(1663,123617277192009961460531234),(1664,14942159969718018203654),(1665,8966203116541158228113),(1666,130304745889946),(1667,76171513551162394534182944),(1668,544988886527975456),(1669,837770698042949747),(1670,74960485185533728843595808),(1671,544999332492484681),(1672,9150666051479267631279),(1673,8523269557150291386514),(1674,15906332826),(1675,71335294344860004019265589),(1676,614091408131747421801937494054),(1677,132504104468637),(1679,5839020054),(1680,68725986951200),(1681,477901983808778872989948846166),(1682,1121528813869990059),(1683,11745443889),(1684,1049465722005479594),(1685,508963937799643153),(1686,87971467542675),(1687,87971467567251),(1688,133605830836370),(1689,9335137975472475209885),(1690,436899746691678225),(1691,401447),(1692,720660606466015270),(1693,91812912316438),(1694,6457126125706261487666),(1695,8892375547367540662321),(1696,563003285104230429),(1697,4612194972466428485649),(1698,102816283861146),(1699,563012082338103313),(1700,12953444512),(1701,1116976276981907488),(1702,5313171253318732398624),(1703,1094503917571121322),(1704,11745443985),(1705,702630266581557309),(1706,53331817357341),(1707,563003285573992473),(1708,3800470679781707800623),(1709,53331616178208),(1710,47283362340893),(1711,292766964819165209),(1712,139102986404017),(1713,11419263978793267819125478529321830429804783165450),(1714,9334899280839034200090),(1715,9187577539179641766041),(1716,1139547611231649980),(1717,66498926925102680015872140),(1718,4611978784842115850287),(1719,108807751488354105707266086),(1720,1139547611231649981),(1721,136905372786877),(1722,8121000024),(1724,37781330205429361757511722),(1725,1121528814138876080),(1726,129206375235771),(1727,1085473624947343376),(1728,544965794837422121),(1730,75259875414005870571700246),(1731,581901640867029506854004924471),(1732,74959156884873875559202848),(1733,1116998821265514582),(1734,623996742092798117548852166705),(1736,139104597401793),(1737,9150404794861318774800),(1738,76171476923422911161360416),(1739,9187527987483609186358),(1740,128102769434758),(1741,131951059804241),(1742,9335174031210683621558),(1744,20605468108576883563903313594571620386),(1745,9298262516566905512115),(1746,7084234324780115484736),(1747,1134986277444845600),(1748,1121530462466408600),(1749,68727262158908),(1750,436896997912944672),(1751,9335142502711602667702),(1755,34760565381070958293868591),(1756,76473745411431801813655631),(1757,508960090113040416),(1758,1139547057717436570),(1759,1080943081916399648),(1760,436892596711956497),(1761,139104395952315),(1762,7084198295983297658912),(1763,517972787194421327),(1764,76473745663652078550229145),(1765,74960116079503923604742176),(1767,134700644655253),(1768,1134986277444886544),(1769,134702188167317),(1770,76171181775474298347446304),(1771,8634098644228005576842),(1774,123314123386407213708361757),(1776,123616354697178088592392221),(1779,76171477315286115515064503),(1781,136904768684089),(1782,98410317701146),(1783,481917599077490714),(1784,139104395952285),(1785,85767141941275),(1786,15571148995),(1787,1139543212648169617),(1788,1090000315057922230),(1789,76473745627646921299943606),(1790,5903651742052110123094),(1792,53331481591834),(1793,76171514199767063679402137),(1797,129758144512187),(1798,129207784399002),(1799,4612231017210728603704),(1800,9297978721614015414304),(1801,1062946280492335165),(1802,132506923630737),(1803,9335043381186522202257),(1804,75264524556529478338543769),(1805,5132066182503202000994889324798105),(1807,5131915131752229028287354264494112),(1808,14905514202092173467682),(1809,1139544312159625399),(1811,626472924476872042703324315750),(1812,1139547611231772829),(1813,4464621008333423632416),(1814,292766964886396967),(1815,563009331076210741),(1816,616567590330745831199848407087),(1817,1121528814138876049),(1819,9335137971623378952288),(1820,623997043402050974995499638963),(1821,1139527267380641949),(1822,614076294640067964114970304560),(1824,71031291813405978875076758),(1827,121506773516437),(1829,107295856132375647535620130)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe841d1853109f5 0x25fc2b4856708f2 0x126427885890832 0x78422a8dab0b66) (w 0x16261d088d08acf 0x78423d847905d6 0x38846d686308bd7 0x38543e0460985d6)) (q (w 0x12cc29784f11176 0x114c22886090b26 0x19fc3e384190bd6 0x1b843d787710f9a) (w 0x78c26184c70ace 0x8e40f081e903ce 0x844698303009a 0x13601b80810526))) (q (q (w 0xed41d88a490b25 0x106423d847905ce 0x163440389ee8473 0x16fc2e0855b09e2) (w 0x8e4227845308a2 0x386c35942398832 0x130e3a882931876 0x79c3bf8b1d0cd9)) (q (w 0x1d4426181e103d2 0x37243e144c3816e 0x8ba2b3c6bf1166 0x159c459885f1b92) (w 0x4ac0748091053e 0xa4c61d864b141e 0x2dc14382590416 0xae448685668c7b)))) (q (q (q (w 0xa1c12c820b091a 0x19da2b3c1e9016e 0x1fe2357c763163a 0x140c04785c10742) (w 0x3cc0318b608ff3 0xd9415184e101ea 0xba43fc86af0336 0xa1c12c820b056e)) (q (w 0x12340f181e703c2 0x82c261863d0ace 0x123605b828704b2 0x11ea11cc2b70471) (w 0x113c261c59105ce 0x16f42b3c5c10ab6 0x106411c877f0a06 0x1b443bc87830efa))) (q (q (w 0x391c06f42398e9e 0x188c0a0867d0062 0x1b0c27f85c11536 0x13c424b876d0ede) (w 0x103c20c84170822 0x2dc2d18c351302 0x3ec5a687c289ff 0x65c14c812b1166)) (q (w 0x9640b3820b03ae 0x2dc32587bb04b6 0x16442ad86f88c7b 0x1eec20c863d04be) (w 0x2dc32587c50d7e 0x1b1c28885668c7b 0x1f222b3c7bf0832 0x156c105854d0a86))))) (q (q (q (q (w 0x81433e46af8902 0x96412f82f30282 0x188c61e8a3d0d5e 0x2dc3b786c308d6) (w 0x106426146af8a06 0x17042ad844f0d5e 0x18f42b385030b7a 0x192c1c1823909fe)) (q (w 0x343a11cc0b71876 0x16fc23f86310ab6 0x114c22882eb1c42 0x10642f589f1089e) (w 0x1b443bc87830efe 0x130e0f481e10e9e 0x96227fc2e91c3d 0x13c410585bd14ee))) (q (q (w 0x11ea2b3c8bb1972 0x156c227859105d6 0x1eec28585bd0b82 0x1f1420c84ff0ace) (w 0x1efa27fc1e9016e 0x17042788acf1176 0xb942f687f9089e 0x18222b3c1e105d2)) (q (w 0x17ac567845308a2 0x1d843d386d90832 0x1ffa2f6c1e10f7e 0x2a142f6463d8336) (w 0x130c27f85670c7a 0x123405b823903c2 0x234c1818037009a 0xde04082930042)))) (q (q (q (w 0x1c24132826106d5 0x1f02026c2ed0efe 0x90410e423988aa 0x8e40cd8cb903ae) (w 0x16742d08ae50a6e 0x149424b84b3032a 0x97c1d585f11302 0x35e21b5c2b505da)) (q (w 0x1c543e387bb0336 0xe14039436b86d6 0x2acc02c81bf10ee 0x14946e884b30b42) (w 0x16617083ab0be2 0x1b6c13282610c49 0x135c02c87150f8e 0xa4c026830f06d6))) (q (q (w 0x97c17881410b06 0x1c22026c2b505da 0x2a9c06b40598426 0x9941308dab0ab6) (w 0x1f043d386d90472 0x84e176825f0e26 0x9fc38285cf0c15 0x8c403f8241031a)) (q (w 0x75c030806302c2 0x9fe0cd8cb90542 0x57c2d9849909f9 0x9946bc84551b56) (w 0x212a1b5c2ed04c2 0xef429684b3146e 0xbc40a0836b0cfe 0x26a21b5c3730a2e)))))) (q (q (q (q (q (w 0x14141b58663037e 0x145c10982f10282 0x71408d4213856a 0xff41fc812906d7) (w 0x2acc70c859f119e 0x164187827f0426 0xbb412f804d0a2e 0xa4c17082b50182)) (q (w 0x27e43e1404d8b06 0x32e41b2820b042a 0x2d740e789c280b3 0x1eec42c87c3042a) (w 0xc3c32182eb00b2 0x1c543e3877f08aa 0x2a0a02cc1e90526 0x84e683870905d6))) (q (q (w 0x1324175ca370f61 0x1c4c3e08d3f0966 0x125c7258486877b 0xd9445d8b2709c2) (w 0x66c0f08215041a 0x249c38b448d82c2 0x1c6c1b2891913f2 0xef465c820b091a)) (q (w 0x2a0448c43bd8426 0xe841ae8479091b 0x16cc278853110ee 0x130e0f082b508aa) (w 0x35cc61e8ce90f71 0x130c33f89a9038e 0x30f2261c1e103ce 0x365c278832f133a)))) (q (q (q (w 0x34fc4d485b30966 0x130c38d866308aa 0x79c02c8213077a 0xad402681e103d2) (w 0x18bc18182930042 0x43c10f404d856a 0x43e0e3852e80b3 0x23943e68b130966)) (q (w 0x79c30c8d8d18be 0x36c02c81e103d2 0x15a406b4059856a 0x1ea420c8c3308aa) (w 0x35e3e287c70db6 0x1efc11c84190bd5 0x186c1af848c81b7 0x2abc20c84170eda))) (q (q (w 0x13c429883a108f2 0x11546d585b30932 0x87e2598e148427 0x114422986090b26) (w 0x1f3433f84190bd6 0x84c37087af0ee2 0x78c26380d701b6 0x18f40f081e903ce)) (q (w 0x13402c80b70706 0xa4c01088d30606 0x13601b82b50102 0x359a02cc13915a9) (w 0x1aca06bc5b70a12 0xb7c35e40db85be 0x123c650898a8427 0x6e46b985d91726))))) (q (q (q (q (w 0x1aa432e8355037e 0x9fc10980d705be 0xbb412f80db061e 0x30461d82f10282) (w 0x160c15a82930606 0x9fe05b838281b7 0x37ca06dc2b501b6 0x1df40cd82a105be)) (q (w 0x12044224355856a 0x82c10a84e10f86 0x1c540cd8cb906ca 0xbac38943bd8f76) (w 0x125c441871085d7 0x347c17588bb137a 0x3a40b0812b013e 0x18403182a1053a))) (q (q (w 0x2ff425983a103a2 0x71c1de852f0a62 0xd560f082b506aa 0x21dc22789970d75) (w 0x30f4247898b05be 0x2ff40f386751352 0x12921dec50303c2 0x12cc1de832f1a6e)) (q (w 0x1f0a246c1e117a2 0x1c542b68d591c4e 0x131e0dc84ea8987 0xa7412f81cf16b9) (w 0x1f0c263821501ae 0x1c5426184811712 0xad4149830f091a 0x12cc57740d783d2)))) (q (q (q (w 0x140c5e88171187a 0x19b43bf83bd1352 0x7841aa80d70e12 0x35e0f181e703d2) (w 0xa4c01080db0c5e 0x1c4a06dc303056a 0x121a187c7bf1626 0x17445b0863b0422)) (q (w 0x1384182833101ea 0x2f54150816100fe 0x66c65c8365137a 0x14c425983a1061e) (w 0xc3e0f181e10a5e 0xd5610a8b6516b9 0xef62a8849f0aa5 0xc3e15a81c7061d))) (q (q (w 0x114c22087ed09bd 0x32e449982a1041a 0x1c243be87830336 0xad418786d10ef2) (w 0x78c0f481e10b46 0x156c47e87c2861f 0x16441aa820b09c2 0x9a40cd8cb906ca)) (q (w 0x1dfc3dd87150832 0x7a415a830f0f8a 0x15b424587c8861f 0x11062408b1315da) (w 0x1c64246cadd08fd 0x11043c1449f9066 0x12cc1d0849f1626 0x140c5e8808f098e))))))) (q (q (q (q (q (q (w 0x122c4b8444183c2 0x156c3e183bd0902 0x1064134859106aa 0x11043e2877f0e2a) (w 0x7a415a8293061e 0x106402c8212861f 0x1df43b087a70db2 0x2992109c2b50f7e)) (q (w 0x12a43e4825d079a 0x1106240886b0916 0xe8422084190919 0x2f4404784c70966) (w 0x23e0f082130a06 0x106402c82df0d7d 0x1dfc36d87a90eca 0x2dc31e808f0f8a))) (q (q (w 0x78c0f482b5061e 0x36c18182930042 0x234c0408037009a 0x9fc16f856480b3) (w 0x16415a8c3b05da 0x234c01b804d01b6 0xfe45a240378102 0x1362de85c1147a)) (q (w 0x34c559805300d9 0x10c4254834280a7 0x223202cc59f0b3a 0x7a43ce878701ae) (w 0x78437881e70ce2 0x2a407a85ce8103 0xad44598b1102de 0x14ec2b08b5d1962)))) (q (q (q (w 0x23e5ab856d06aa 0x28dc3cd84b317a1 0x24442dd40d3964e 0x22ec27084f10902) (w 0x15dc3bb8cbd0336 0x140c2458c3c81af 0x296c19380d70f36 0x23c3cf80d30f32)) (q (w 0x1c3404087a1106a 0x1d5c36a879711a6 0x21443bb87870eb2 0x79c33881e90f3a) (w 0x2060f080370de2 0x13c428188bb0f35 0x122c260879e811f 0x1204254825d0416))) (q (q (w 0x18f43cd886b098e 0x23c297804d056a 0x214404080b70846 0x7a40f3879d0ce2) (w 0x1e1c3ac88d303c2 0x20601b86f10eee 0xad42638cb90f35 0x166a069c6f10b7a)) (q (w 0x148428484b31566 0x23c45d879d0f36 0x156c24080d309e2 0x1d645ab856d042a) (w 0x12041de40d38de2 0x138206dc5731ab2 0x32f40cd80d706da 0x36c3cc8d9d0f36))))) (q (q (q (q (w 0x1e1c069879f0ae6 0x1c3414986f10eee 0x13a41c385c081a7 0x51206bc4c7187a) (w 0x36e0b285e700be 0xae415b894302d2 0x1e8441a88a105da 0x1e5c060870d01a6)) (q (w 0xdc37887770daa 0x1d6470d40d38102 0x12142af85408427 0xea41d285f30c62) (w 0x2fdc29181650b9a 0x13c4047879d100e 0x1e5c3cf83cd193e 0x1e8437887570daa))) (q (q (w 0x12045fc87fa811f 0x11ac3cc8c3d065e 0x1d642de85c114e6 0x84c047850b0eee) (w 0xae415b879b0d6e 0x1e1c1c1864b056a 0x2dc14986f10eee 0x84e3028798811f)) (q (w 0x234c040808f01a5 0x281c6c24081806e 0x1e1c1e682151172 0x87c3cd408f8576) (w 0x19c43cc8b27146e 0x7a40f38e310f3a 0x34e38686f103c2 0x17cc3cc84891ab1)))) (q (q (q (w 0x9943cd85cd0b8e 0x20140cb819b04c2 0x23c3cf80d31af2 0xaec3c386d50f2e) (w 0x23e38686f10eee 0x200c244820d1c95 0x7840b88d59164e 0x5142f38b10841b)) (q (w 0x79c0cd887916f2 0x26a45cc8b4e828b 0x296c0a2879b0916 0x19c43cf820d0f32) (w 0x7a40f383550f3a 0x20d471e82ef03c2 0x304386808f0f42 0x1e1c36a879711a6))) (q (q (w 0x1ddc04087a30576 0x13f2047c0370de2 0x16bc22c85450422 0x5162ae8899079a) (w 0x8365d4820b1ad9 0x83424081d3094d 0x28b43cc41d3865e 0x1e840a2879f03a6)) (q (w 0x1e7433889a90846 0x7a40f381e30f36 0x2dc13f863d03c2 0x1b543cb88d3011e) (w 0x1bc43bb87870eb2 0xdc04087a30576 0x1e7471b86708103 0x23e0f081e903ce)))))) (q (q (q (q (q (w 0x1e6c0a2c19709dd 0x5c46db81d7088e 0x1e1c3bb8799091e 0x3a46dc41d38f3e) (w 0xf343cd8cbd089a 0x8363c387770f3e 0x5160eb8145088d 0x87e12082451b09)) (q (w 0x83413fc2d51bf5 0xcf2106c70d03a6 0x33a43cc430f85aa 0xc3c3cd8d9d172e) (w 0x1e1c047820d0ae6 0x84a047c70d0eee 0x1d643cd84911b6e 0x1e7c3bb87870de2))) (q (q (w 0x38cc24789de841b 0x1e74338820d1352 0x7840f481e701a6 0x1e1c38686f10eee) (w 0x1484259802a81a7 0x834109c79d09e6 0x836386879b0922 0xad41638d870d6d)) (q (w 0x51410f830f85da 0x257a10fc787079a 0x144c6be8e151676 0x13244ae84331566) (w 0x994510433d8eb2 0x14942d383a905da 0xad46fc43558a42 0x12cc2ce825f05da)))) (q (q (q (w 0x158c19e879d06aa 0x15242a0820f0ab6 0xf34106821f0902 0x1d5c36a879f03a6) (w 0x1ddc04787a301a6 0x74e3c3870d0de2 0x136407e88750b65 0x29640eb8447056a)) (q (w 0x84a106c1711ab2 0x111a109c7590c0a 0x75410fc93113f6 0xe845ea83310656) (w 0x6743ce84c90a5a 0x138449484f109ee 0x1e64109848109b6 0x1b543cb8cbd041a))) (q (q (w 0x23c3d180d30eae 0x1e1c38686f10eee 0x35642408144811f 0x6ac5c7420d82e2) (w 0x5142ba816706a2 0x8343cc848b172e 0x34c0e9808f0f36 0x1c3437887770eb2)) (q (w 0x20439388d30f0e 0xb54458408f806e 0x274c259844f0b1e 0x1e7c24883cd131e) (w 0x1e6c3bb87870eb2 0x5164888dc281a7 0x51424081d109c1 0x1d64428832701a6))))) (q (q (q (q (w 0x74e0f08a5b0f36 0x2c4426d84f70c61 0x104c20e856917a6 0x26e40f185930b1e) (w 0x1e6452d81d30f46 0x1e5c3cd8cbd164e 0x1ddc3ac87570daa 0x7a43ce81e10f0e)) (q (w 0x1320e9c1e70ce2 0x26a43ac850305aa 0xc9c1ec891c809b 0x14cc1d083bf073e) (w 0x12cc25d807b0156 0x5c451b8803049a 0x26442a04213865e 0x1e7c2ae83cd0b1e))) (q (q (w 0x84c3cc8a5b1a06 0x74c4d4804d0f46 0x7a40f3879d0ce2 0x1d6436a879703c2) (w 0x1363d087870eee 0x9421a828d01c9 0x12c40698145016a 0x20d43d083511766)) (q (w 0xaac2a685bc804b 0x136c0cb84f101a7 0x516240849109c2 0xd44256802509a9) (w 0x963cd8cbd028a 0x1e8c16382c501b5 0x5c40b48799004a 0xbb415a887f02ce)))) (q (q (q (w 0x1b543cb80c11142 0x20d402687a10eee 0x8343cc40258e1a 0x36e02687870eee) (w 0x2b220e9c7590bf1 0x12cc256848b09ca 0x13c4281879d0a42 0xad443f816703a6)) (q (w 0x36c02687a105da 0x228a0e9c6f10e1a 0x1c9a109c48b0356 0xc3c3d141d383a6) (w 0x13401280db03a6 0x234c386808f106a 0xdc04087270de2 0x6a415382ae804b))) (q (q (w 0x1e644fa8bc70026 0x21b43ac879b0f9e 0x88c3cf83cd0416 0x1c9c05b828704b2) (w 0x1c9c1438e410f0e 0x24543cf404d816e 0x3a422683c5079a 0x1e7a047c6110256)) (q (w 0x36f442080e91aca 0x36e05b878705aa 0x21d4074820b1a89 0x15744e9844d0a8a) (w 0x2f1c4ed41d3879a 0x1e7c11188ff0306 0x23c06d87a303a6 0x1ddc3c3879b197a)))))))) (q (q (q (q (q (q (q (w 0x1343d080b70e4e 0xdc4698081004a 0x36e7118ba4811f 0x2d520e9c48f1729) (w 0x88c47f8ba902ce 0x1e6419780b703a6 0x74e06d87770f0e 0x150410584811769)) (q (w 0x1e7c1e6855d0a8a 0x6ac06d87a31bce 0x1343d0808f03a6 0x1e1c0408727004a) (w 0x1d1a012c8d3006e 0x75c0f087d5164e 0x66c01bc17106ca 0x136381873f0e3a))) (q (q (w 0xe9c03181d1043d 0xdc0ce89bd0746 0xd9439e86cd0e82 0x2ee402681710e76) (w 0x1cf4381873f0e86 0x113201bc7450e76 0x24c405a804d921a 0xcc419580611686)) (q (w 0xd943ea84f50652 0x36042b080668103 0x2d5c48c844d1972 0x2d0a033c3cd042a) (w 0x27c05a840b0652 0x115c4a082ca811f 0xa8422582a30466 0x18e431d860f1a02)))) (q (q (q (w 0x2eb45338067090e 0x2043a386050e96 0x1d0445d84e10902 0x1c0c39c87370d9a) (w 0x126c39d83650e7a 0x258a06dc6e70336 0x1f5404083291596 0x1d0430287470103)) (q (w 0x1cf439c86e70d9a 0x5120e9c73b06ca 0x35cc157421f85aa 0x250427980e90e8e) (w 0x136c0cb821f0e9a 0xd940e9848109c2 0x1320e9c73b0e8a 0xd94040404d879a))) (q (q (w 0x154458c8b4a8103 0x163412f855b0686 0x1d2401584b30b26 0xd9439e808f009a) (w 0x24c210fcbad0e76 0x274c153c4790746 0xb5c0a2430f92fe 0x115422b874d0d5a)) (q (w 0x1204270819d061e 0x1d2c5d68a67043e 0xdc06d871d03a6 0x1d04469874506ca) (w 0x1cf4373873f0d9a 0x2d5a01bc0250e76 0x250a06dcabf16b6 0xafc2e981950326))))) (q (q (q (q (w 0x18ec3a6855b1b56 0x1d242448b89172e 0x135c366874101b6 0x12cc6ac848102e2) (w 0x17420a2c703146e 0xf3c055863b00c2 0x101c20581d38912 0x5143a58bad157e)) (q (w 0x1c0c39b86cd1ab2 0x2ee43a184d70e7a 0xe9c49841458e76 0x18410fc0630746) (w 0x1c7215fc39f088a 0x1b9c01b873f028a 0x30bc1cf4145804a 0x2ac054891d067b))) (q (q (w 0x2afc20684170822 0x14640f94355879a 0x156c30084550b5a 0x2e245cb863b0e9a) (w 0x64c1aa87490912 0x17c6ac8a370902 0x1c0c3668741041a 0x7ce26b873b0e7a)) (q (w 0x101c20581d31ab1 0x7cc3a58bad157e 0x1cf438187370d9a 0x1cec5dc874309ae) (w 0x1b9c39f88d3028a 0x254a0a2c037004a 0x14244b18ab30966 0x5920e9c0d709e2)))) (q (q (q (w 0x18c427881e51a2e 0x12cc4d78b9b0a4a 0x2664207841712a6 0x74c3a68455155e) (w 0x1d0430287470756 0x1ce437387370d9a 0x1c7439d873d0e06 0x122c2b6874883a7)) (q (w 0x17a430e41e58902 0x114c25f87d10286 0x11fc291845708a2 0x1d1c1d5899912c6) (w 0x1d0406b84f10a06 0x199a0a1c73b0e6e 0x1d1c1d083ad118a 0x1d3422a899908f2))) (q (q (w 0x1d2c5d6814303e7 0x30438e81e503a6 0x74e39d873d0e06 0x2b5c026845114a5) (w 0x796047899915b6 0x12cc5cd84f11c15 0x11544cc840f12a6 0x18143a3827f0e9a)) (q (w 0x74c39d87390dce 0x16fc40a86ac841b 0xdb62d1844f08ae 0xd7407488770559) (w 0x1d3422a89190892 0xf342a4820b04fe 0x834240848b0e92 0x132106c1d30e7a)))))) (q (q (q (q (q (w 0x140c3a484e906ba 0xe62026c73d0426 0x1d2422b86ad05ae 0x1343a381e51332) (w 0x1ce43668741011e 0x74c39d873d0e06 0x514106874b175a 0x94469873f006e)) (q (w 0x24741b68444809b 0xcac054855b0abe 0x2b6c56b85410662 0x12042458749079a) (w 0x1c0c3668741009a 0x74c149873b0e7a 0x514106874b175a 0x7cc012873f006e))) (q (q (w 0x8343a58bad0e76 0x9439f8037028a 0x139c27180d2806f 0x14c41028666809b) (w 0x254a047c3a1075a 0xad42de40d39562 0x59c5de41458ab6 0xf3410587ce83a7)) (q (w 0x9405b873d04b2 0x1c720f2c037050e 0x82c11180e91bde 0x2dc05981f38256) (w 0x7943a480b38dce 0x1d0c01b88d3050e 0x79601286110e8a 0x1cec5d68abf0e79)))) (q (q (q (w 0x1644502844c841b 0x97c095836501d2 0x1cec05980b7175a 0x7943a5820d0e92) (w 0x1d143a1803711a6 0x392059c611004a 0x91c2078b530046 0x4ac12d8abf0122)) (q (w 0x1d0c05b873d04b2 0x234c14387490e76 0x2ce01280b3006e 0x1cec3a18419157d) (w 0x2cc39e874b0e92 0x1d32059c0250e7e 0x59c64384a502e6 0x2dc5dd873d04b6))) (q (q (w 0xa1c39d86cd0e82 0x94373873f11a6 0x1f464a4173806e 0x2eb439e840b080e) (w 0x30403080631776 0x1cec11f87370d9a 0x1b9c05981730e96 0x1f60128743006e)) (q (w 0x113c4b188a50a89 0x2dc12c820b13a6 0x1cf406983cd0966 0x1cec01b82870e7e) (w 0x1f430287470e92 0x1d1424880250e72 0x15cc02c40b3804a 0x1f405b825b0166))))) (q (q (q (q (w 0x1112059c037050e 0xd943a4873d079a 0x1cfc22a87450e76 0x12cc4ee4173804a) (w 0x153430280d30e8e 0x2dc12c825b00b2 0x1cfc39d82870e72 0xdc059874d02e6)) (q (w 0x2ce012874500fa 0x35a0b9c4570d59 0x1ce45a8850914aa 0x2dc12d82590416) (w 0xa1c70140d7850e 0xd74506896283cb 0x1ce406984b31232 0x12a465740d38e76))) (q (q (w 0x7943a380d3041b 0x2dc12d80d70e9a 0x1cfc469873d079a 0x2cc01b828700fa) (w 0x2e3a069c0250e92 0x206c02c81ad0aea 0x34c24589fd1766 0x1f414389f513ae)) (q (w 0x2cc0128739006e 0x2b42ed883a80b3 0x1134533832b00f2 0x11442298ad715b6) (w 0x2ce1e6836513a6 0x8fc39b87410182 0x1cf420c873b006e 0x9439f80590e96)))) (q (q (q (w 0x34e01287450e92 0x234c05b81f304b1 0x34c01286e7006e 0x2b6a069c0250e8a) (w 0x164c25984ab0652 0x12b206bc7490922 0x164c2a984b304a2 0x79612f85910ab6)) (q (w 0x7ce28889c90d8d 0x11fc22789210bc5 0x7cc3a383ab1332 0x16442ad85930966) (w 0x1064069825f03e7 0x1643a5873f0e7a 0x23a109c0250e76 0x23e1d587470a22))) (q (q (w 0x299c270819d061d 0x120420c836508aa 0x34c12f80d703ca 0x1b343a0873d0832) (w 0x1d2c03e80370e7e 0x1d3439d86e700b2 0x34e01287450426 0x12042ae81430e99)) (q (w 0x96410585490a8a 0x245c0f9874c81af 0xf3405b80d704be 0x1cec06980370182) (w 0x1d2c39e84190e92 0x35e012873f00b2 0x50e20c848b0285 0x206c3a381ad1725))))))) (q (q (q (q (q (q (w 0x1cfc22a89fd1332 0x3040a1874d0e76 0x1643a5873d0832 0xdc4fa80250e7e) (w 0x1f406980d70916 0x1cfc39e841903ca 0x9402c874b006e 0x34c03e80d70916)) (q (w 0xde16d82fc804b 0x53c17e4059829e 0x1e646db878680fb 0x1ddc3cd870d0f3e) (w 0x335468c878281a7 0x16602c802481af 0x1ec20a1c1711891 0x19a0cec77d157e))) (q (q (w 0x2cc1b2872b0dae 0x7c1828d75157e 0x19e20c8adb15ae 0x1c8c3848cc10ef5) (w 0x19e20c819d00ce 0x1f0c0eb81e1164d 0x1ef463c819b02e2 0x1cc438b87b50f02)) (q (w 0x35c20c859300ce 0x36bc64f4067802e 0x330439340b385a2 0x19c386879f0f32) (w 0x35e16d8c8a80cf 0x97c14480b300cd 0x9417180c100b2 0x12cc06d40598606)))) (q (q (q (w 0x2ce396877d05d6 0x2cc6db819b0e45 0x44418081e103ae 0x24da059c171029e) (w 0x1c4c0cd80db8906 0x2cc0cec7010e12 0x53c47b81d68167 0x1c5c3de819b02e2)) (q (w 0x2ce05981ad8e62 0xad4160892d0d75 0x1ed43dc82151972 0x79639587110f62) (w 0x36ac35e82b51259 0x1efc3e0855d0a7a 0x110c2a442138e5a 0x66c10a82a309c2))) (q (q (w 0x13845978542848f 0x98c2c3845507a6 0x1ccc39a833306ca 0xc1412387230d96) (w 0x65424a8c0b068a 0x84c0b884830946 0x2cc03381ad033a 0x2ce17180c103ca)) (q (w 0x1e9c3c6832f06a9 0x2aea0cec77d0db2 0x31240ce41ad95ce 0xcbc38541e582e2) (w 0x1c2438984830942 0xf343c541e583ca 0x1ee435d846513a6 0x7943bd87b10427))))) (q (q (q (q (w 0x1e0451b879083cb 0x12cc0f287170f6a 0x6b61818c13035a 0x676389819d0f61) (w 0x3a422483d3187d 0x75c223801b02be 0x5c40a7830103c2 0x5c46058969178a)) (q (w 0x12540b88c0b068a 0x150c105883c8037 0x6c38c871b0aba 0x6740f281ad0906) (w 0x9402c80b312d2 0x84c3bd401b8606 0x2cc4b4819d0036 0x6e012830300b2))) (q (q (w 0x3a40a788f7088d 0x5c423283650896 0x1e043de87cb0d82 0x25a400d87170f6a) (w 0x16418180250166 0xbfc0db8ac88037 0x55616781550167 0x1e4c27089b1110d)) (q (w 0xc142418db706ca 0x1e120d6c1711816 0x6b43ba87831c1e 0x85c1268c0b003e) (w 0x128c24a8249041e 0xa240ce848302e2 0xc0c02c801b04be 0x2e7c38a401f804a)))) (q (q (q (w 0x163c0db84b3096a 0x1c6c41c855d1592 0xa4c02c801f0e32 0x6c12f828900ce) (w 0xc0c060802505c6 0x245c20c878a803f 0x16400f87b70f72 0x9400d825f0512)) (q (w 0x67616682ac803f 0x11940ce80e91801 0x92410581550d82 0x1e043de87cb02e2) (w 0x19c00f87170f6a 0x30400d825f0512 0x164181802505c6 0x16f200dc30301a6))) (q (q (w 0x156c35e82dd1046 0x5c1e68b571aaa 0x7e389872d029e 0x16fc08e80990af9) (w 0x53c44b82dd0512 0x22ec460829c80b3 0x164355819b042a 0x1134227845701d2)) (q (w 0x9400b83cd13a6 0x2d72033c3650606 0x97c1a8809982ce 0x37cc02c88970c46) (w 0x66c10a82a301d2 0x124403387230ea2 0xc0c012801f0036 0x3a402c86a880cf)))))) (q (q (q (q (q (w 0x274c2268d55089e 0x1c043848365124e 0x7e012801f00ce 0x8546588a070545) (w 0x361405585ce80b3 0xd9c07987bf0c72 0x2464224855d090a 0x1d841e68b570ada)) (q (w 0x8e408882150db2 0x1cb4389877d0f82 0x1404319860c80cf 0x2d5c14e823d0596) (w 0x2040cd82151176 0x114c37087af0e6a 0xd944e9891908ae 0x1e0a069c3cd0606))) (q (q (w 0xa742ae82b51572 0x1e140cd821516ae 0x53c08880d30e46 0x34e181802505c6) (w 0x1c6c1b289271231 0x124403380d30e12 0x7e00f801b0936 0xbfc17e8289194d)) (q (w 0xb34059406785a2 0x7e012801f029e 0x29b468083c70899 0xac20c84b314ce) (w 0x2043e18ccb0f92 0x1eac012814f002e 0xd9439886dd0ed2 0x193c31c84910b46)))) (q (q (q (w 0xd9427084870c3e 0x1ef418187310336 0x18c68040818936 0x18e404087cb1282) (w 0x126c1b284e1090e 0x1cc40cd86dd0ed2 0x1e0400d83030f7a 0x2fb42d9401b803e)) (q (w 0x1f2c15a832b0662 0x1e4403380b3057e 0x274c22580ef029e 0x1eac181836508ae) (w 0x55436087bd0dba 0x9400f87810036 0x327c2d387a28037 0x24b43c3828916ae))) (q (q (w 0x22ec07884f10d6e 0x32e415182b50f3e 0x94393819b042a 0x1c34181879b0eee) (w 0x274a00fc01b0f3e 0x1e1c03383cd10ea 0x5543cf879b029e 0x9400d8777003e)) (q (w 0x7e0a788528037 0x1ec43dd8c930f7d 0x7e00f802480cf 0x2060a78289006d) (w 0x10643df8ba30f05 0x8042278d9b08f2 0x20416d82ff104a 0x940a78017003e))))) (q (q (q (q (w 0x9246008cb2803f 0x20460087088103 0x9c06f406780ce 0x166426a818506b6) (w 0x1534033802b18ca 0x3a4432820b0ab6 0x24142278cbf1986 0x289441281b70386)) (q (w 0xbf417f825f0512 0x6c0a782d10606 0x2ad200fc025003e 0x21e436140678406) (w 0x20639987bf0f9a 0x202059c8210049 0x5c43a84790832 0x71c29883a10103))) (q (q (w 0x19c10182ff05b2 0x53c00f8303004a 0x6fc55a4067804a 0x34e012828905fa) (w 0x15541eb83ed1415 0xfe409140ef8452 0x34bc077858107fa 0x4464f682d90382)) (q (w 0x366c1008aa105fd 0x9408880810742 0x19c069801b0606 0x6e012814f003e) (w 0x940a78a250049 0xbf2040c01b00cf 0x44614480d3859a 0x10043df89d30f05)))) (q (q (q (w 0x23743c641558832 0x92c0aa878f0f2a 0x82c43a84791066 0xabc155825f01fa) (w 0x8040db82fd1b36 0x288c0f08111059a 0x7c040801b004a 0xbfa00dc025029e)) (q (w 0x3c4150401f85b6 0xbfc4f682b50d6e 0x8045b440818e4e 0x337200fc777003e) (w 0x66c0a780810402 0x1e6c18180250e4e 0x33d433840818036 0xb3417f81e10402))) (q (q (w 0x7c3d18a250f3a 0x1e6c3bb8303004a 0x940a780810036 0xa0c0a788208037) (w 0x6e012801b003f 0x21da040c05f0605 0x2ca088c507138e 0x342059c025029e)) (q (w 0x21ac1b8848b10e2 0x6e40e288771726 0x81c66c89a90a0e 0xbfa068c14f0512) (w 0x53c06882030222 0x346012801b0166 0x1b41c280310781 0x6c43b81c500e6))))))))) (q (q (q (q (q (q (q (q (w 0x94068814f05fe 0x1b0c09b867c8223 0x366c6ca84790832 0x1c9c4c186b682ab) (w 0xd7408881ad82aa 0xb6443b82db10ea 0x6c0a7801705fe 0x94059828901a2)) (q (w 0x1f144df87b68223 0x15ec213848b0f06 0x358c62241e58ab6 0x19fc339865f0cf6) (w 0x18c03083050cc6 0x1e02109c39f00be 0x2f2c10987090ada 0x16f4077848f0936))) (q (q (w 0x366c24084d703ca 0x464066812a83cb 0xf342a340cd81f6 0x1e843d182150aba) (w 0x7943cf870d0e4e 0xc945bd858101de 0x97c69780cd06e2 0xbd417c80d10606)) (q (w 0x8040e08289002e 0x13ac24084c506ba 0x9405981c3036e 0x229a066c01b0222) (w 0x3be41285bd070e 0x33407788750359 0x70c10084c506ba 0xa24068801b002e)))) (q (q (q (w 0x2cc08882f505f2 0x19e03380b3804a 0x2cc012814f01a5 0x19bc09b8a9a819b) (w 0x5543c786b50eea 0x1e1c4ca879881a3 0x21d406887770e1a 0x1314592804d108e)) (q (w 0x2b240f081c30402 0x6ac17f80fd020a 0xa240a782cd150e 0x94181801b019a) (w 0x2a6a00dc0670166 0x7c00d404d88ca 0xb34679401b804a 0x966d485be803f))) (q (q (w 0x19e34e813f0e8d 0x2ce348842b0f05 0x227a066c15719e5 0x2dec06685110406) (w 0x366c60140d185ba 0xb7406880d38386 0x19f4215865a81df 0x11ec23e80b3075a)) (q (w 0x322c5f385c08223 0xb6c28886c70406 0x6b61008cd882ab 0x6b40a580ef05fd) (w 0x5546df40ef85b6 0x34c54f4155982a 0x3bc0aa8285196e 0x73400d82db035a))))) (q (q (q (q (w 0x1a4c09e866e81a7 0x366c4d5882481df 0x6c1428c1501a2 0xbfc100812d039a) (w 0x556069812d05ba 0x334c340813d0cb9 0x84e16d81ac83cb 0x73400d815503ca)) (q (w 0x34c096803701a6 0x2ca42bc809a81a7 0x48e4d585bf0246 0x23c39e8bff0d15) (w 0xcac53c41558e76 0x9d4205816508f2 0x1d2c0f980c304fa 0x106c3a087370d9a))) (q (q (w 0x48c39d808f0e7a 0x106c39d808f00ae 0x4cc356812d0e7a 0x1a2c0aa813d0cce) (w 0xb7c24e86ac8247 0xb7c356408f811e 0x1cec091808f0266 0x34c0e6801b0d16)) (q (w 0x2bfc0de8a6a811f 0xeb40668dd081a7 0x1f32066c47f08f6 0x44422a86a30856) (w 0x1a8c20d87948223 0x4460888da68247 0x136340804d0d39 0x106c3c788751535)))) (q (q (q (w 0x2c2a026c123009a 0x3320aac14b050a 0x6c60a878505b2 0x6c60a8961039a) (w 0x14c2066c155039a 0xc940df830115c2 0x272c2ce8359086e 0x16c42d9855b09e2)) (q (w 0x31ba0aac2b5050a 0x106c34c41f3819a 0x80c0aa8a9e848f 0x73400d81f30246) (w 0x6c6a580cd10ea 0x5560668875039a 0x6c0f9804d1835 0x1360aa80cd039a))) (q (q (w 0x4b4066c2851041 0x4cc3594155809a 0x4b441041f38d22 0x11543514263809a) (w 0x11e413acdd1027a 0x80c0d68c151b36 0x73400d812d05fe 0x71c43a8a9c84fb)) (q (w 0x73400d8c1505b2 0x4cc35f427f84fa 0x7cc4cc82bf8d3a 0x9fc16c88750597) (w 0x3054131827d05ea 0x1340e6801b02aa 0x55607e82ae809b 0xbfc0d681b703ca)))))) (q (q (q (q (q (w 0x2f2a131c2cd025a 0xc7c2d9427d82a2 0x81464d427f8f0a 0x15c4cc874708f2) (w 0x4cc09e86ad0cce 0x115420d8961025a 0x1a2c3a6822b0e76 0x73400d808f009a)) (q (w 0x47c1fd809a8457 0x88446d81198232 0xb4c15782ad0376 0x106c5b542cf81fa) (w 0x73400d873d0d16 0x1ab4099808f009a 0x1a2c115873d059e 0x73400d808f009a))) (q (q (w 0x8041018d9a809b 0x8ae0ab8b02811f 0x1f0a167c15714dd 0x1f02175c7c7122e) (w 0x187217ac7350336 0xc3e1d883b5084a 0x164a175c2eb0f89 0x15ec6c8431f896a)) (q (w 0x1a42199c2db0a16 0x316457543458756 0xee446e4355930a 0x1a7420d878e86db) (w 0xe6660e878c8707 0xf4e344841b0e49 0xf66340841b0d69 0xfee009818316e5)))) (q (q (q (w 0xbfa165c2cb08f5 0xd2087c203021e 0xd6036807306ae 0x1e0a1abc2e30099) (w 0x1f4a211c67d00be 0x2dc05d4433839a 0x40608089cc8177 0x34ba115c22b0041)) (q (w 0x332c06b4441828e 0x22e046808a81af 0x1fb2223c49514ad 0x584441448d892e) (w 0x14e0078052892f 0x176221dcd750875 0xb7c699449f840a 0x14e0678052895b))) (q (q (w 0x1d4a067c32317e1 0x12fe182876915b6 0x1a22260c2cd0359 0x1e6a261c665027a) (w 0xc442a844c789e6 0x139e07886c489c7 0x13be2c9891718cd 0x326427bc1b705fd)) (q (w 0x3c435d44fd85a2 0x1406110801289ff 0x141639284190e4d 0x31e2002c0050435) (w 0x21aa10dc59309de 0x2cdc62e44ef966e 0x86e10d82ea8a13 0xbae3d184190f29))))) (q (q (q (q (w 0x19c2289c2d91055 0x7d4613451980d6 0x151e14183008a77 0x1f143c784190f39) (w 0x141628287328acf 0xb4417f84fd194d 0x76c0dd803489fb 0x15ee09e86668ad3)) (q (w 0x15f638e813f0d11 0x2f522c6ccff0c39 0xb5415745998756 0x3f432a45a78352) (w 0x15ec34545c78206 0x176e15a8a968bb3 0xed41ed82311939 0xbbc23d8e01053e))) (q (q (w 0x30ec078849d1aaa 0xbba1edc2b908ae 0xff409045e39c5e 0x5840b185488bcf) (w 0x17ae0cb8b348bd3 0x102a2f6c3cd0f9d 0x1cea2f8cad71902 0x24463145f99772)) (q (w 0x50409f865a8c03 0x41409c85c68c0b 0x4dc33345c7975e 0x1482304ca930d5a) (w 0x4ec32e460b83d2 0x287c37d460d8262 0x186e16388d88c33 0x1c52312c1751109)))) (q (q (q (w 0x18be38486631a56 0x1e52319c4c91561 0x1ad43c6878f0c36 0x170e4a285c28c37) (w 0xc4c1888011167d 0x18f62818c3c8c77 0x1e12321c8930e05 0xdba325c7c11802)) (q (w 0x13cc4f346af870e 0x1d1c35687450e9a 0x1cec0a0866c8df3 0x50433b47258eee) (w 0x300414c88d88f9f 0x1f461b284f309be 0x1f4e3a2813f0d35 0x11b23f6cded1955))) (q (q (w 0x1e6a236c3210646 0x4ec33847cf8f9e 0x2752302c6050d2a 0x30043cd47f9871a) (w 0x13143fc47fb8eee 0x3c43f647ff870e 0x5b412642c18582 0x131c3ce47ed84da)) (q (w 0x200e1678cdc898f 0x1e6a403c3651251 0x32f44c147d38fa6 0x296a40ac79b0d6e) (w 0xc844c6482383fe 0x20f60f482ec9073 0x176630285d90e7d 0x1afa06cc0d90e75))))))) (q (q (q (q (q (q (w 0x3644cc87470272 0x1fdc3a3484188f6 0x210e6a987848fef 0x216633a81710cc5) (w 0xaba42fc1af15bd 0x20044ed48658346 0xac60cb82b090db 0x6bc42f80ff0025)) (q (w 0x131e26387a281ff 0xbca42fc197126d 0x3643bb48719a4e 0xb445718c4081b3) (w 0x21fe0ed801a90f3 0x220e56c80451931 0x31cc26485111959 0xc4c271488797fa))) (q (q (w 0xbec166822889c7 0x192c2738734911b 0x229645b8a9e9127 0x1492453c1671add) (w 0x68c0e548b1888e 0x1094214861c9167 0x230642483029177 0x23461788cdf03c2)) (q (w 0x7645d981a70921 0x148a469c1f717c6 0xe061d8847d0702 0xfba46ac8ef0a41) (w 0xfbe2d0859f099e 0x236e16980571165 0x11742e98cff0bc5 0x178e2888a4a88bb)))) (q (q (q (w 0x24aa472c57912b9 0x34d2477c95f0386 0x65422348f788aa 0x23f620c8478888f) (w 0x1bea490c11700dd 0x46a494c67b00be 0x1a7a496c04f01f6 0x33fa497c13f0036)) (q (w 0x62e17982ef0316 0x1cfa497c92f0f3d 0x13439f49339b4a 0x9640be8500809b) (w 0x7fc3a3494184b6 0x2c7c2cf49438cce 0x23ae2ae88ea928b 0x74e12781d30819))) (q (q (w 0x254e1e283cd16ed 0x1e624b4c1f90101 0x25be194832f095e 0x3824b8c3cd0899) (w 0xe1c1b849819ba6 0x1e7c660870c9307 0x13246fa498d8f32 0x1a2c05387029323)) (q (w 0x190e57d8642932b 0xdc24cbc2150545 0x1f9c3b1499d801a 0x26a66fa898e9343) (w 0x4435849ab8992 0x16d429a400f801e 0x7e443d86ec8b6b 0x127c5fe866d0e4a))))) (q (q (q (q (w 0x37d4472873b0a22 0x2396610825f0992 0x10322d3c1050b4d 0x274435b49af879a) (w 0x26ee39f89b98e4e 0x21ea4acc50312b1 0xe1461e413b8276 0x306c4bc438589d2)) (q (w 0x170400d844f0d22 0x14c43bb85e303f2 0x4c456086c6938f 0xa1c37286910d66) (w 0x166c2cf84cf04be 0x19b24e5c5110ea2 0x2fac24f86ed0276 0x5ac0eb49cd8ea2))) (q (q (w 0x13841bc848d03c6 0x27420b5c19b180a 0x127c25686b30c1a 0x8440b586ed03f2) (w 0x27343be84830a86 0x1b443a885170b46 0x82c2cb89848423 0x8142d585430b6a)) (q (w 0x1df4241813b0cda 0x1bb428885c1139a 0x84439182d51906 0x15e42b9848f0f02) (w 0x1d443bd89cb0ab6 0x8460dc85c08277 0xde628888a30ffe 0x1d442888be9138d)))) (q (q (q (w 0x4ec12f85a1099e 0x772246c8e50e76 0x1c8c0b586ed114e 0x120c24681bf05aa) (w 0x190419383790efa 0x9c42d085d3099e 0x160c09d825f04ee 0x1de43a885170b46)) (q (w 0x1e042bc877b0da2 0x1cec4e58573091e 0x59c575413b91ca 0x5ae3c084830946) (w 0x320c4c2820b0a85 0xde43be848302d6 0x168425984cf064e 0x1d4409d8691050e))) (q (q (w 0x123c2bc855b0ef6 0x1cec4e585730f02 0x10143ba413b91ca 0x12cc12f84a10496) (w 0x15242ad859b0b3e 0x1c243bd82150a86 0x16fa0b5c8e50276 0x30fc2a0437985aa)) (q (w 0x16f2202c7810ab6 0xbbc15a88710bd6 0x188c65980d90dda 0x12cc267825f0946) (w 0x10141bc859b0b3e 0x1d443c0816b0e46 0x239409d873b0ef6 0x1b1c16a822882d7)))))) (q (q (q (q (q (w 0x15cc2a88553012a 0x120c0b540958276 0x135c30880950f02 0x84204ac8e50ef6) (w 0x228c27480491306 0x2543be80498a06 0xbbc37280d88277 0x2f6c12f84cf056a)) (q (w 0x123c3f1884d0ae6 0x2543be85030276 0x256472873b0ea2 0x4ee4c7834d0955) (w 0xb020b5c6f50e75 0x69c0ef421188b6 0xd360d38d508583 0x1512202c1f503b9))) (q (q (w 0x17c377445b879a 0x842a38016891b 0x16d66ae873c8a8f 0x151a2f5c01b0d25) (w 0x4cc181869303f6 0x8ac35a801706ae 0x4b400f8787025a 0x2ec22dac5b50a8f)) (q (w 0x1a4c00d860d81fa 0x16d435a8787027e 0x151e2a380210e7a 0x1ad42dac9cf0035) (w 0x50409b80ef0e7a 0x3be2a3866f0f0e 0x6c0d784411bf9 0x5c169815301fa)))) (q (q (q (w 0x1e5416a8bda835f 0x167a2a3c4f109e6 0x1a4a372c0ef1556 0x68c60646f5835e) (w 0x239609282fc914f 0x16824c7c01b086d 0x119c4f149c78516 0x248c30d85af04c2)) (q (w 0x1ad43ca82f103de 0x1e24169854705aa 0x145c29b80ef0da6 0x1cf43c682b50b06) (w 0x17860e385e088cf 0x1c2c2f082cd08cd 0x33d43ba4467802e 0xee40d6866e8bc3))) (q (q (w 0x1bbc05788dd0f0e 0x13046a68786815f 0x2bc3ca8d69089e 0x119c00b80ef0f1a) (w 0x32a42cb888c815f 0x2e5c01582ab165a 0x5c057848b0356 0x15d460440af88ce)) (q (w 0x6ac5cb802b1a9e 0x190425e488d8916 0xb1413285d30a42 0x7a446e8cdf05e6) (w 0x1f8c5598da8858b 0x272e2b98755097b 0x272c3728ab30515 0x15cc6b48bdb0726))))) (q (q (q (q (w 0x1e342a382c50f2a 0x2bc39e81e9111a 0x1b4c3c480170dde 0x126c38580ef0eaa) (w 0x1e52057c4670b06 0xb165ed878d0bc2 0x7dc0e1866f108e 0x2bc0d181db03c2)) (q (w 0x2372057c01708ce 0x119e3c687871792 0x3fa2a3cd0d0e79 0x248c18186b517c6) (w 0x1d5439e882f03d2 0x784057801701de 0x1ad44e78c1481ff 0x7ac6a1890f0606))) (q (q (w 0x36220f5c78701de 0x7ac337815902ae 0x2bc07780ff05fe 0x151a07fc78703c2) (w 0x1e1c07f82b51a46 0x2bc00b80ef08ce 0x21e207fc7950f1a 0x53c45e8c151196)) (q (w 0x2bc3c980170e16 0x30043ba415781fe 0x2094157844f01d2 0xb440ab82ff036e) (w 0x3fe07f878d002e 0x3bc71581a30605 0x56671586ee82af 0x1e4c077815710e1)))) (q (q (q (w 0x3fc39e882f02b2 0x1e4c00b870b01de 0x30546dd40ff815e 0x3bc3ba87870036) (w 0x70c45540af815e 0x2bc0d8884702af 0x21c2057c01701fe 0x1cf40d180ef105e)) (q (w 0xb1207fc017114e 0x7dc0e1866f09d6 0x3fc0ed81e1037e 0x1e1a07fc0170346) (w 0x2fe45c387951a8e 0x6fc0fb82ab0cde 0x5c30881b101de 0x6c40ed80af01fe))) (q (q (w 0x2bc00b80ff0c22 0x17c260866e815f 0x3fe37780170eea 0x1a4c39e81e91389) (w 0x1c2c3c3801b01fe 0xc3c23e40ff8dde 0x1dd422a8a9a82b3 0x99c37a41eb81de)) (q (w 0x3bc42e82f30d6a 0x2f6c56442c58e16 0xc7a187c1b70386 0x6c44384467981e) (w 0x103c6dd87868a8f 0x2bc3c845e181de 0x22d456440af81fe 0x1b9600b80ff0362)))))))) (q (q (q (q (q (w 0x156c2d782e511a9 0x1b943c684f30b3e 0x1e5439e882f04be 0x1dd2172c0af0a6e) (w 0x2b0a172c2e50bc2 0x10b41a5896309e2 0x118c3ba83ab08fe 0x1e2400b844f08be)) (q (w 0xb9413480ef0ea6 0x117e39e870b04ce 0x1e1c22f8a9b0ee9 0xbc222fc6b501de) (w 0x6bc33781f11922 0xb942d1845f0212 0x99c13282610d26 0x1c2c07786d30f12))) (q (q (w 0xb9639e80170526 0x324422fc2330491 0x42417782f303de 0xa4c07786d30f12) (w 0xf2c31844638b46 0x380423e8449076a 0xab4074878708ae 0x7bc0b282490416)) (q (w 0xbbc17982b50586 0x3bc3a986d30f12 0x2bc17284630d6a 0x2be00b870b0e7a) (w 0x2bc3ca81eb0f0d 0x7ae4aa8016815f 0x3bc3ba88ed0f0d 0x82c0f586b50587)))) (q (q (q (w 0x7ae057870b0492 0x3fc0f5825f191d 0x1272057c0af002e 0x1fac07f41eb81de) (w 0xb960578167002e 0xee40a581eb0d69 0x20ac3c381510cde 0x348c3c341eb81fe)) (q (w 0x1e340f582d10f2a 0x186a0f5c01705ca 0xb9635a879508ca 0x19bc0d7878705aa) (w 0xbc413381f10d26 0x3bc00b82b505de 0x135c39e85170e16 0x1c407f43cb83d6))) (q (q (w 0x25e2231c0af02ce 0x10a423f415982b2 0x22fc1f243b5876a 0x19bc1dcc1f10772) (w 0x7ac39e80ef08c6 0x7c41b643cb8796 0x5641da845c86db 0x99c4e2818b03de)) (q (w 0xdb433781af0d26 0xf2c3ca82e509e6 0x3bc3a986d30f12 0x1cf405785170e16) (w 0x5663c384d703d6 0x59c0ac87eb0f19 0x2be00b80ff015e 0x21c207fc1931439))))) (q (q (q (q (w 0x220400b41598346 0x62e057878f03f2 0x7ae2c1882f0b1d 0x14c20f7c2411add) (w 0x37e424842e58a9e 0xdb600b82cd002e 0xed66398ae51841 0xad45a48d730f25)) (q (w 0xf2e39e848f01de 0x12440d58ac9002d 0x5c385836d0796 0x284a1b6c0af0f1e) (w 0x1a4c13388bb19fe 0x118423286b5035e 0x1c2c3a986d30f12 0x16fc2ed859e8797))) (q (q (w 0x37846ee43e58af2 0x342417781af0d6a 0xf943c9882f182a 0x1e240f183cb0f2a) (w 0x1bbc07787530da6 0x1e3c3c387550b56 0xb8c207844f015e 0x1e541f287928797)) (q (w 0x1c2c1e582c51142 0x11f422787550b56 0x1e3c3c3847f081e 0x62c1d080ef015e) (w 0x35c22a87948797 0x1e1c23e83cb0e7a 0xe84057878f01de 0x62c377877501da)))) (q (q (q (w 0xf9602f8d7e8797 0x3b20f5cc7f03d5 0x6ac00b40ed858a 0x62c07686ee858b) (w 0x1e3c1628b9281db 0x1e3a162c36d015e 0x62c37780af07ca 0x14c40e38ac686db)) (q (w 0xf2c057878f06da 0x1e3a1b6c0170eea 0x2bc3c785d50bfe 0x62c37787750796) (w 0x50c427879287cb 0x2bc38584b303d6 0x50e0c586ef0f22 0x50c29981e101d9))) (w 0xdb439e83e50f2a 0x1e3c3ba82c50f1a 0x76c3cb015e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(7,107212048482320),(11,12483739734),(12,30790016745479),(13,1425561),(15,106115422748817),(16,12886425686),(18,9335174031757284933784),(21,1044962122311057582),(22,891803995953234055),(26,6493974573458757091462),(27,139101174431904),(33,6494024117452704669832),(36,139104396075234),(38,105565397712943),(41,75263638950656313262219403),(44,5903476049983555690538),(51,8855301930079440609313),(56,11745411217),(62,106115490054297),(64,11677589521),(65,65289816507427531120648328),(69,103366643605651),(71,106114751144017),(74,9335174030109896605774),(76,752164363649351735),(80,8892326058356624605360),(87,12214739030),(89,1116976276981882958),(93,100615448510488),(102,136902151168160),(103,14295900304),(104,139104395731101),(105,133606435250378),(107,139104463233217),(108,105563585888289),(109,517972787932553258),(110,707149264204210315),(118,16241836118),(119,704545),(127,277330306866276256178634104866),(128,12550643851),(135,132506721984672),(136,9298275989429750079520),(140,56825417187140972361957516),(145,1134990677303369817),(157,1044962122311278786),(162,139104059564093),(170,103366643761309),(171,130307900006575),(172,842269341948248096),(178,1819509228529057826),(181,1116998272918601785),(185,864776896872423488),(187,10846928735012546469894),(188,10847144907794660253702),(189,2434166482140530021328044186452002),(199,891353100192596835057327996998),(206,106115422896282),(207,481939041164943371),(208,19949416053143155257720838),(214,12953550993),(215,819741454113054806),(233,69823804402924402805981206),(242,702645114417979425),(246,292764215100571665),(247,7301964596777753263759890567290920),(249,702645111263707169),(262,76171514204268464015081639),(264,133599051866141),(265,16980123793),(269,623996742129952887595940380728),(270,282280554316432100969234645032),(271,2028481147029987507137479574831114),(277,102265118662742),(284,1135035756072149085),(285,8707709976289287053457),(291,8486186877131357364311),(305,869297542621044769),(314,9297843639464321851425),(318,869296993468891183),(319,9298240005709218037820),(320,9664380975),(339,136129065524023864770375799523218146017286),(344,846779546229489707),(351,8855139800492855271457),(352,15772016806),(353,7584006173),(357,8855139800491848597592),(359,12953297041),(370,8892393607393635139616),(373,138546787590233),(378,9298212957725321977899),(385,1425454),(391,9335174000970892230833),(396,14794739153262386675778),(399,544997684231733304),(409,1139547061408850113),(410,1139544311153205436),(411,98531217830747915955060808),(412,98531217821736868208263240),(413,15436677319),(414,3579069215751767932998),(417,134156727894228),(418,684609272277508120),(422,15772016785),(424,127008761258150),(426,8929260061856649109678),(427,106115153797167),(437,8117418660733243310228),(439,15705145547),(440,13691871370),(443,51132592922694),(444,139104597278907),(447,4612194960923368480800),(448,508960089374588960),(449,1080947480969617497),(450,129758144512209),(452,129207784546474),(460,128653061865561),(474,9298280542513911357624),(476,76471494575357098660724753),(478,1099011914909302966),(481,977396031527518352),(489,837753100084912186),(490,72842245180744792216436761),(491,14228807826),(492,702645111263797276),(493,2292159902539382222599920021667869),(494,544997684231667760),(495,112434676557185976996626482),(500,1094503917570801798),(503,75264524574547725809893560),(509,8523269561548874596490),(514,12953444518),(529,136349106503727),(531,544999333096513592),(534,2434136767347830231678982132613144),(537,1080969473349263407),(540,16644776088),(541,2515318406800537372743199611224130),(544,10537345171),(547,36271648864101102483046434),(557,63779392643122),(559,274750367286599718),(563,684613671397941304),(566,16913244361),(578,194620672491619),(579,194621209362531),(580,194621209395299),(582,95663283626001),(583,16242229475),(584,16242262243),(587,247607957310063223078670909446),(590,53331682918429),(591,1121528812595069073),(598,1139543209896444061),(606,626472924513779033954521202872),(607,16241066051),(608,12953542801),(609,6862873421734660751393),(610,15772238001),(611,1135039063197065312),(617,9150670557827942711496),(625,16376553667),(627,1134992876326314011),(631,1117025214175510703),(635,106115489947808),(636,481939041500487727),(637,72539681625894416395173928),(638,9335169500120043937952),(639,1035913683047768091),(640,7158178974346951868550),(642,136351924822074),(644,9150670528687260426407),(646,129206375235754),(647,76473450376141908490027165),(649,106114617442461),(652,79171280314417),(654,36574175444400737622622240),(659,544988887400505376),(660,463919145969901590),(661,8892380109250009637039),(668,37783248919046496480550986),(669,15772164271),(670,68727194738717),(675,8670811983985437507616),(677,792721505884709000),(679,97311141593120),(683,9187564032779745771696),(690,9150404801458388541468),(691,136355548889177),(692,6494042131851683963014),(693,13724936103172250681428),(694,517967839056322615),(695,13724936101522781667380),(696,5906292803),(701,7084198295981418356761),(702,7084387477404552478753),(708,8892123343588780810296),(710,20771215883096574528309364107185029154),(714,76473745654662473696542925),(716,508965588275159110),(723,16980074635),(725,1085484072456175761),(730,12953297049),(732,134706416558269),(737,626472924513770026206316077244),(738,14351864145614343323654),(739,7084391982655930638369),(740,14499438098204019736582),(741,9335043396577268531256),(742,1747451634491129890),(743,14942159955973048975366),(744,15089733908562725388294),(745,1842027226665910306),(746,139104395854000),(747,3186959),(748,105563317993505),(753,139104395854013),(754,3350811),(755,74054823978158554413744268),(756,7718191139),(757,11677646872),(758,517972787932618802),(759,1805998429646946338),(760,1089997559567147030),(761,3187043),(762,842274847426224303),(763,3186983),(764,126456722677824),(765,3350823),(766,102815075868819),(768,133605830647955),(769,14352080331592878678034),(770,83572547919905),(771,1135043453593067613),(772,864776900026572833),(773,508966138500620335),(774,12550791325),(775,3350845),(776,15705358563),(777,2028448957264014187361744988487686),(778,3187015),(779,14647165200672710262850),(780,9298248979925070422062),(782,15052993570294320398402),(783,3285347),(784,12064621030353373036610),(785,1139532215182966941),(786,17115838850115866865010357157721423882),(788,213862125977699),(789,1134986279256711215),(791,8855256889684583260214),(792,14942313105852063088706),(793,9187564043226314383554),(794,124804368777350),(795,1035908187906162790),(797,133603750527158),(798,1139543212648317132),(801,1116998272919207993),(803,1089951383434608754),(804,106115422945434),(805,1135035757280067610),(806,1080944184179867760),(810,702641815480746012),(811,1116972981198831736),(812,1053922586415644778),(851,6420169582762187407393),(855,15705284811),(856,657604719695413264),(867,139104597450940),(881,98410049232934),(885,936844940499198097),(889,9335174029561080512725),(891,112434676557185976996888658),(892,76171182126824894981734459),(914,105562780581921),(999,1053921484755968033),(1000,4612194984015327518779),(1001,1053947876122378273),(1002,508960089509019718),(1003,1117024657036886086),(1004,121510599205058),(1005,1117019159009239136),(1006,1094503917638443208),(1007,544999334170386520),(1008,8855473062466563088465),(1009,1139547611231617208),(1010,247613398103517356856889901090),(1011,15839617219),(1012,119311240405195),(1013,129205167055014),(1014,544992183451983894),(1015,463901001410535466),(1016,828762948495417479),(1017,508942495779250208),(1018,1080949679992873053),(1019,8855301932278463569979),(1020,132505983885488),(1021,128649303654426),(1022,544988887064903712),(1023,132506923540685),(1024,8965991420966902775942),(1025,106113408958511),(1026,562985691509096496),(1027,563012083009732687),(1028,109962371203209),(1029,16174669994),(1030,16175161519),(1031,16980541611),(1032,1139543212648366288),(1033,1139547611231568050),(1034,1053928081154867259),(1035,87971467542667),(1036,1134987379708313724),(1037,864771402066083904),(1038,80273610948704),(1039,837749804301860922),(1040,12953518240),(1041,1085494517279613073),(1042,139102986444960),(1043,1040432131049119914),(1044,1022380343170654263),(1046,139101174358176),(1047,1116998272918667321),(1048,1040432131183337622),(1049,136351656386614),(1050,1116998272918749241),(1051,1121496924475826326),(1052,14832705692),(1053,14315123807345938333762),(1054,508942496047759407),(1055,1139516821147631770),(1056,8855301932277457191000),(1057,1134992873239355453),(1058,1139547611231699122),(1059,1094504467595583658),(1060,127005875372207),(1061,9298280537558256320614),(1062,1139547611231748312),(1063,1121524407836917846),(1064,1139543210634641553),(1065,139104395731104),(1066,1044962120432017583),(1067,127005875364010),(1068,8486322008206566809616),(1069,1134992872366907451),(1071,94015425626191),(1072,15503745190),(1073,544997684231585830),(1074,103366643802266),(1075,80273610948686),(1076,1053905541636317280),(1077,1117025214578606256),(1078,8965991420965225054342),(1079,132505715417264),(1080,788223397640732704),(1081,7545932871587363591546438876299346),(1082,16912711773),(1083,15772238013),(1085,292764765259038737),(1086,132502963200105),(1087,11812552857),(1088,12550799535),(1089,1094478076094898315),(1090,247607957051741242705001398278),(1091,9187568552323835166896),(1092,84122707042331),(1093,544998782736703544),(1095,3732396697470908235473500488482951),(1096,96768768417927),(1097,9298212957727470092380),(1098,9150639005139001606187),(1099,139101174431901),(1100,563016481593065532),(1101,463924642386993199),(1102,6272586602632224104499),(1103,1085497266260017296),(1104,544971292731113504),(1105,1139543212648317098),(1106,1121502422369697967),(1107,12953542831),(1108,1080916691489529873),(1110,139102985822269),(1111,1139544862318485724),(1112,2434168957717639150328398534213666),(1113,8707709982337003806860),(1115,1548463),(1116,517946946456313882),(1117,123314123386405014953541657),(1120,127005875372078),(1121,1085497268072218825),(1122,132506923434129),(1123,131947905556497),(1124,282280555275775397087943393307),(1126,128100017651782),(1127,75263491412736369298186390),(1128,8523219982912391184416),(1129,1089998115162079377),(1131,8523413684425008275478),(1132,563012083009683516),(1133,8707705472689995227281),(1134,563012083009585200),(1135,7084252354570109820987),(1136,121510599155912),(1137,96768768565387),(1138,106115490054299),(1139,1103445136463323191),(1140,9298280542513307254996),(1141,4612231017210057261081),(1143,136905372786896),(1144,436896998114123801),(1145,129204361674891),(1146,684627416971264024),(1147,563003285037121553),(1148,136355885326525),(1149,9150454358654328242328),(1150,544988887400505424),(1151,1094477526070509718),(1152,136905573728361),(1153,1094477526070542490),(1154,106115422830746),(1155,139104060407869),(1156,9335137998014409965762),(1157,626470506366937841476809498769),(1158,10738647067),(1159,508960090112655377),(1160,133605831188693),(1161,1012659133566734209357168435218),(1162,1094498968359362743),(1163,563016481593032760),(1164,68725986967626),(1165,63228093325338),(1166,247613398214211335395356065798),(1167,1085497268072161446),(1168,66800826099905187521110152),(1169,562985691307573277),(1170,4243192534800615694363),(1171,100063276326966),(1172,1089966776999886927),(1173,1121528813870252208),(1174,8117288054694178070667),(1175,1089966774986219553),(1176,247614305056154502556540813318),(1177,864774697312247872),(1178,72845455022300008735309849),(1179,58830449401898),(1180,601696894284350887331099623488),(1181,8523269556600267137170),(1182,86322065752150),(1183,4464621029226963206169),(1184,58639802162356030840946826),(1185,7084346957653296545808),(1186,1121530461795319954),(1187,88515048603704),(1188,544997684231815238),(1189,130306155282576),(1190,508963939007717424),(1191,436896997308817433),(1192,84672664223889),(1193,1098976172056436819),(1194,106115422896285),(1195,436897547668758560),(1196,9335137998013873062076),(1197,132506990280809),(1198,1121530463808970968),(1199,1121528814205984976),(1200,68725987016736),(1201,508966138500882511),(1202,53332219789341),(1203,563003285641101341),(1204,132503030063121),(1205,121502545149984),(1206,10738679831),(1207,8560036900521772703815),(1208,63227757674522),(1209,3579024175356843401242),(1210,9335174018564219273410),(1211,544983387359035417),(1212,436899747295928345),(1213,1121530462130856089),(1214,68723436568605),(1215,544988887400439881),(1216,606655908033303576105819775126),(1217,14832722058),(1218,1035929081647349934),(1219,463919145969926223),(1220,16980541660),(1221,1139547611231781084),(1222,73148498408666884162912303),(1223,119311240331438),(1224,136905372786883),(1225,129758144053323),(1226,7084369463005371957271),(1227,517946396431958042),(1228,508960090381549647),(1229,9298280542513844240568),(1230,13691871379),(1231,9335137998562622144688),(1232,15839289450),(1233,122408203798455938494070850),(1234,123616834470152191827386402),(1235,138555110088899),(1236,127558852821192),(1237,1121528813870399688),(1238,563012082338562127),(1239,63227757641750),(1240,544992186337779753),(1241,4464621029227030569039),(1242,1121502422705299616),(1243,124802355322930),(1244,6862891409742743666720),(1245,7084387479603508609056),(1246,481941790816600143),(1247,4169428084752130891850),(1248,1002761658545695085601533558850),(1249,562985691509047338),(1250,436884901674221593),(1251,9187523502581048852632),(1252,132506990739645),(1255,106114617417881),(1256,292766415130460189),(1257,58830046773327),(1260,299613227610234533880162320418),(1261,12550815898),(1262,4612194984016132972623),(1264,463924643528040486),(1266,103366643826845),(1267,68726724976669),(1268,9187573055923462799573),(1269,16617114724944771795730637837180223498),(1273,139103993299101),(1275,15089909585234358575138),(1278,133603012305043),(1279,97311141625888),(1280,5050891948927261495167192035459104),(1281,1139540462862344379),(1284,2214813719),(1288,20771621605574722358532351492748804162),(1289,436884902009831449),(1290,544999332492271641),(1291,2028456387322359833842423351623686),(1292,2434166482744992868098160277864488),(1298,132504104689824),(1299,1121529913046376658),(1300,16617114724944771758841647242074578950),(1301,14351864154961266040838),(1303,136903694680181),(1304,9187451394952519974969),(1305,562985691509030944),(1306,468430992672743503),(1307,3837386685927263756335),(1309,4280162584141565976599),(1310,132506990485680),(1311,16644776141),(1312,14905419600110645731362),(1314,110016824881923523581935690),(1315,1062978719844114637),(1318,132505110683753),(1319,1139544862318485597),(1320,563013732679901276),(1322,124802287943730),(1325,1085494517279621265),(1326,132505111371936),(1327,106115489988765),(1328,1085473625686147217),(1329,1094477525197996179),(1330,98414009008210),(1331,48384350740487),(1332,14351864145614947368966),(1336,76473450479729091858415686),(1338,8929066404873044705419),(1339,134702590533720),(1343,114905475383328),(1346,1139543212648005808),(1347,129205569806490),(1349,2028456387322359833842975590596626),(1350,9335142504913780211913),(1351,1094477526137757831),(1352,76472675203001665288863776),(1354,13282196222757367775281),(1355,101709188136992),(1356,114905475416096),(1357,508960090381475872),(1361,8929061901822569136274),(1362,1089998115900416135),(1369,1121515617918664857),(1370,1121502421899804825),(1371,9298280542513911234761),(1373,1121523865061171353),(1374,562985691509096480),(1375,517970587902730319),(1376,103908211359776),(1378,139103993299131),(1380,1089974476467519658),(1382,16617216136993394627695550629100773410),(1384,1085497268139327633),(1387,63227824889878),(1388,1094478076094898330),(1389,63227824889926),(1393,139104597016753),(1399,124801549918246),(1401,50583038287901),(1402,128100688592944),(1403,9135411188751258165245873797788206449078548275226),(1404,819741454247182390),(1405,1116992773347090489),(1406,1058448728716075162),(1408,11812593707),(1411,563000535318700064),(1412,117269494144196338226946082),(1414,53332220059677),(1415,292766414929133593),(1416,122105197422654854925770786),(1417,4464580493531110973495),(1420,133605831155925),(1421,132502896590993),(1423,14564352146),(1424,1433766),(1425,132502896558225),(1426,129207784259722),(1429,106115221553297),(1432,11745443879),(1433,522480785270726711),(1435,15906242735),(1436,1117025214578606255),(1437,114912589840528),(1438,873796744135131270),(1439,8966135548799832473746),(1440,1040432681274695830),(1441,8523413684433464967302),(1443,292766414593564689),(1444,544971293066715168),(1447,15772434634),(1451,522480784532529207),(1452,129204025663563),(1454,517946396499173414),(1455,4169256924873861890073),(1457,132504104689848),(1461,9298023757610289201184),(1462,100615448510550),(1463,100065759912075),(1465,873799495061913738),(1466,1035927976296177703),(1468,562982392705753130),(1469,16980222109),(1470,100615380688935),(1471,9187577545770603921478),(1472,522480785875066930),(1473,1121528814205796553),(1474,1139547611231699156),(1477,131951059927087),(1478,508963937799503889),(1480,702630267789516861),(1481,132506923581610),(1483,1099011915513610422),(1486,12685017263),(1488,103366643761291),(1491,824256600088977543),(1492,1135043461848514738),(1493,16174669990),(1496,12550791322),(1497,127008760971398),(1499,1094503917571063974),(1503,1139543759182545066),(1504,1139547061341700271),(1505,139103993348271),(1507,85221144526906),(1510,102265051127866),(1511,819740900598718518),(1514,58829241442374),(1515,819734302320672815),(1516,100616052621465),(1517,1139547611231781052),(1518,247614305056168015007240699910),(1519,127005338452103),(1520,1058470169796796554),(1521,127005405601927),(1522,96768768532615),(1524,9335115465721481019580),(1525,132506923581615),(1529,15906234534),(1530,544997684567400496),(1532,134705611301043),(1533,65289410570967669760229521),(1534,1121528814205984944),(1535,436896997979717657),(1536,58830046748698),(1538,486447590205251631),(1539,1139531664621789362),(1541,517972787932479526),(1543,10201538649),(1544,136349643120727),(1546,16644243545),(1547,16175136943),(1548,1135035757279961163),(1549,83569393999950),(1550,1053925882802675799),(1551,1089954680358510679),(1552,1121528813870317752),(1553,139101174431919),(1554,12953518255),(1555,15772025007),(1556,129204428857483),(1557,508966136890007569),(1558,127555698098265),(1560,84122774093878),(1562,76471494575357100204613680),(1565,436884901942657053),(1566,129758144512204),(1569,73146875099735434166681735),(1572,517972787999858726),(1573,9150454358654328373400),(1574,1134986279256858705),(1575,702640713217220636),(1576,75264635363083714307678358),(1577,468430991934480422),(1578,309519770608064546719953993776),(1579,14027415690),(1581,1135033558256771143),(1582,74962293209700666021634215),(1584,7084252339176946802713),(1586,1117024664487215270),(1588,792729752423284875),(1589,79172421288017),(1590,134156727894237),(1591,1134992874514612256),(1593,1121530463808970936),(1594,7158160955549590634634),(1595,4464404830053214715921),(1597,63228361768982),(1598,133047350132758),(1601,16174768303),(1602,128103306305670),(1604,63779392733271),(1605,1139547061408899260),(1606,139104127246514),(1607,106115422945455),(1608,307039355139028688265290203164),(1609,544999334170386488),(1611,102815746990234),(1612,1094478076094898346),(1615,1139547061408858300),(1617,136903225057464),(1618,9298262511619103187123),(1621,8965919329282165276698),(1623,1135044011537268920),(1624,517946396499173398),(1625,1035927975088218151),(1626,9187564043226314096814),(1627,139104395731128),(1628,481918149437308975),(1629,1139547611231748280),(1630,7181434955),(1634,1035927981665935494),(1635,435807788576083382161075789874),(1636,517967289300230166),(1637,139104932995265),(1638,9187582063123052830896),(1639,8928908745346887942176),(1640,702641815480746077),(1643,12550791313),(1644,106115489988753),(1645,1094503914685292727),(1646,9664462895),(1647,508942496047685664),(1648,265742617134940179),(1649,139101174210617),(1650,129207784300714),(1651,5755816532299695390737),(1653,9187307274266684833842),(1654,102266796662923),(1655,1094503917570900114),(1656,56826413437437686773571754),(1657,106115489857681),(1659,130307631538351),(1661,6936696433977169379421),(1662,87971266240647),(1663,123617277192009961460531234),(1664,14942159969718018203654),(1666,130304745889946),(1669,837770698042949747),(1672,9150666051479267631279),(1673,8523269557150291386514),(1674,15906332826),(1677,132504104468637),(1680,68725986951200),(1682,1121528813869990059),(1684,1049465722005479594),(1685,508963937799643153),(1686,87971467542675),(1688,133605830836370),(1690,436899746691678225),(1691,401447),(1692,720660606466015270),(1693,91812912316438),(1694,6457126125706261487666),(1696,563003285104230429),(1700,12953444512),(1701,1116976276981907488),(1704,11745443985),(1706,53331817357341),(1707,563003285573992473),(1708,3800470679781707800623),(1709,53331616178208),(1711,292766964819165209),(1712,139102986404017),(1716,1139547611231649980),(1717,66498926925102680015872140),(1720,1139547611231649981),(1721,136905372786877),(1722,8121000024),(1725,1121528814138876080),(1730,75259875414005870571700246),(1733,1116998821265514582),(1736,139104597401793),(1737,9150404794861318774800),(1740,128102769434758),(1741,131951059804241),(1742,9335174031210683621558),(1744,20605468108576883563903313594571620386),(1745,9298262516566905512115),(1746,7084234324780115484736),(1748,1121530462466408600),(1749,68727262158908),(1757,508960090113040416),(1758,1139547057717436570),(1759,1080943081916399648),(1760,436892596711956497),(1761,139104395952315),(1762,7084198295983297658912),(1763,517972787194421327),(1765,74960116079503923604742176),(1767,134700644655253),(1768,1134986277444886544),(1769,134702188167317),(1770,76171181775474298347446304),(1771,8634098644228005576842),(1776,123616354697178088592392221),(1781,136904768684089),(1783,481917599077490714),(1784,139104395952285),(1786,15571148995),(1787,1139543212648169617),(1798,129207784399002),(1799,4612231017210728603704),(1800,9297978721614015414304),(1801,1062946280492335165),(1802,132506923630737),(1803,9335043381186522202257),(1812,1139547611231772829),(1814,292766964886396967),(1820,623997043402050974995499638963),(1821,1139527267380641949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e65b814f051d 0x1e3c6658017144a 0xd9426f418b815e 0xb1663b866e83d7) (w 0x3bc3aa82e50b56 0x15dc3778793105e 0x14443638c8317b6 0x2bc3c7870b05aa)) (q (w 0x62c39e801701da 0x1e5407789228317 0xb4c35a873d06db 0xf9613385ea8797) (w 0x62c385873d0796 0x5c16681cd002e 0x117664183028797 0x5c057878f0796))) (q (q (w 0x1e546c582fe8797 0xdb2230c3cb0316 0xb121b6c73d0316 0x3bc1b686b5035e) (w 0x164a0d7c73d0e16 0x20bc3c984b3182a 0x11744178793035e 0x5c057878f08c2)) (q (w 0x155c1c881ca835f 0x15d419381ab0a0e 0x2bbc5cb42c58eaa 0x12cc00b80ed058a) (w 0x5c43c784cf0796 0x2bc0d7884f0e16 0x92412f8944858b 0x154c2a8820b044e)))) (q (q (q (w 0x3b607680170e16 0x89e38581cd07c9 0x248c10589e50d69 0x2d8c39e82270492) (w 0xb1430880ed0b2e 0x1e5438580ef02e2 0x13241e580170316 0x2bc0d7884f0f1e)) (q (w 0x5c057878f08ba 0xb1c0aa86b481db 0x6dc101873d05e2 0x5c0c5879501de) (w 0x3b400bc1e10796 0x1e3a076c0af0f1e 0xbc200bc0af002e 0x34843c341af81de))) (q (q (w 0x1e3c07785330742 0x3b40c58795015e 0x18bc3814017802e 0x3b609682f0815f) (w 0x62e20884170c39 0x89e1d483a50c39 0xb1607882b90541 0x16ca1b6c18903bd)) (q (w 0x24c420343918576 0xea62458b24874b 0xf2e39982690e39 0x21aa1f2c40310c5) (w 0x7a40eb445d8a22 0x68c1668cf088c3 0x1a22231cc8f03ea 0x1d8226fc72717fe))))) (q (q (q (q (w 0x16ce183830b09b6 0x14920a9c15317f5 0x52c27b45db83d2 0x178607e82d7055e) (w 0x27920aac2d702a9 0x6d45d045eb85ae 0x44e0898920836b 0x38e2050c7d90141)) (q (w 0x32bc268832306b2 0x7e40ec45ff8446 0x191c664881c8c37 0x2ec1108223013e) (w 0x17b43ba40bb96da 0x1e04317c77d0ef6 0x1b9643487988c8f 0x62a377c41b0cb5))) (q (q (w 0xcbc4d746f58ba2 0x20ae56b873c8e17 0x2f405d482f8e92 0x21765c086bc8177) (w 0x179e6d185e71949 0x49c03680cf0a61 0x32145d081c7037e 0x2ec0d48007016e)) (q (w 0x218e1118253195e 0x10dc43181c5055d 0x6a42678105016e 0x88c1298caf0176) (w 0x7040e4853090c7 0xdbe1b7804a8393 0x2e4c08280cf0392 0xed424780bb0352)))) (q (q (q (w 0x167c65283250446 0xdba0e4c25310c6 0x7240d4810500a2 0x218c2cf8ca5064a) (w 0xed424781a91726 0x169c05d82530446 0x131c30540518176 0x48c0e4c73f0f3a)) (q (w 0x182e1c1879c86df 0x94c2d38bb30bfd 0x2ec028800704aa 0x1e3a431c2230922) (w 0x27740e448699b76 0x726305839906de 0xd120d7c1e9035d 0x32463e4345827e))) (q (q (w 0x12cc616436f8d2a 0xdbc1a28ad70a4a 0x6bc66f82ed125e 0x6d415a830303d2) (w 0xf34675882e835f 0x6be0d787490e7a 0x1f0c3c7860b15ad 0x218c4798a87035e)) (q (w 0x94c04f82230416 0x41405b805104aa 0xfdc04d40518176 0x48408f859f01aa) (w 0x1cfa05dc2210bce 0x31ac3ce40d59722 0x10cc17941af9b36 0x96c1da818684a7)))))) (q (q (q (q (q (w 0x4ac0968dd4830f 0x404706848f1ae6 0xdbe08281a9055e 0x9fc0e4847b0f39) (w 0x97c65781870966 0x61e15a8cdf05de 0x1c09680350c09 0x97c106825a8393)) (q (w 0x61c706836f091e 0x6c181804d0392 0x21d40e281bf03b6 0x1440d48101055e) (w 0x24141118105000e 0x6a080c1050352 0x26f43cc41a99762 0x191c23e87870f36))) (q (q (w 0x14c41d0812b025a 0x82c24785ff1726 0xabc0df88751a2a 0x8360288223192e) (w 0x1f9c32a8139030d 0x60c18187590e72 0x96c1068b4107f6 0xabc43a81a91a2a)) (q (w 0x8840288101192e 0x251c09541878446 0x371c49741a9856a 0xc0c0d4804c841b) (w 0x61c12f825103b2 0x61e02882af037e 0x11ea0d4cc010fa5 0x6a4600879b0732)))) (q (q (q (w 0x6a60e6801b0c8e 0x77c40582511335 0x2c940d483030446 0x404111820b091e) (w 0x61c07e887501d2 0x76635386f08353 0x764026891b125d 0x1e1a13fc01b01de)) (q (w 0xed63cf836f9236 0x246c34f8c1f12f1 0x1dd41638a008867 0x10cc2f3c7950d6a) (w 0x9fc181804d076a 0x21d40d488570036 0x88c0c380e901fa 0x30746e38c1a830f))) (q (q (w 0x1e2a0d4c47b183e 0x1dd42f3878d01b6 0x1e6a13fc1a90f22 0x1e7c3c384339b8e) (w 0x21d4026827f0eee 0x13213fc01b0606 0x3bc0ec87d3041a 0x6c43a827f01b2)) (q (w 0x1ddc219879e83b3 0x34d433741a98352 0x6a60d487870eea 0x26c067853104a5) (w 0x113c05d812104be 0x4b4111804d0352 0x2ee11081190292 0x1bfc37888f70cc1))))) (q (q (q (q (w 0x4b40a480bb0dda 0x6ac00d81d90232 0x68c0de81bb036e 0x61c0cb82a50552) (w 0x192205dc2230442 0xa140668121824a 0x239432440bb8176 0x23ac3c340cd859a)) (q (w 0x1e843cf87a30d2a 0x1bf430c8590830f 0xa1460a818706ae 0x6c11180cd04be) (w 0x49427e418788c6 0x4844da41a99b7a 0xb340c381a9050a 0x61e0d884ea8243))) (q (q (w 0xb34155812509ed 0x48609081a9833a 0x308a0d8c17f0809 0x308c1418c1514ee) (w 0x2cda0ecc2db0b7a 0x7660ec820d83ea 0xeac52f849d0d85 0x4b40fa87c50f06)) (q (w 0x94e16d81d9105a 0x94c25687f908dd 0x8342de85c107f2 0x7643b781f505b6) (w 0x8360a5851283b3 0x4b40ec814f0221 0xa0c410425382a2 0x1b0c3e68967182a)))) (q (q (q (w 0xa0c0fd8b2a84ff 0x4cc09b86a10cfa 0x834361825304fe 0x18445d4420d83b2) (w 0x76c0bf8251034e 0x1f1a129c1f5080a 0xeac60d427f8756 0x7d445242858c16)) (q (w 0x10ce2848404854b 0x94c0de8c5d0435 0xa0c60a840503b6 0x8340d88c2504be) (w 0x7660fa82a503b2 0x6c43d084670f31 0x1e74612825f0506 0x10ca0d8c2a503b2))) (q (q (w 0x6c615281b103ea 0x1adc07882110769 0x21d41ab87270f46 0x84c09081b10606) (w 0xc0c1ab8cdd059e 0x10c414541218362 0x127c2ba89e918e6 0x7660bf8b208363)) (q (w 0x10da106c9910ecd 0x31cc61083f510de 0x94e2b98ae28437 0x240a028c05104b5) (w 0xc4448a42838372 0x22e04580130c6a 0x1d22141c28315b1 0xa963a287431702))))))) (q (q (q (q (q (q (w 0x1542028c05104ad 0x332c04a43578ae6 0xfd60d58b92812b 0x24b2202c1a51015) (w 0x220c04544318292 0x55e0ab81868117 0xfba09dcdf50275 0x125407f41878622)) (q (w 0xc3e0df830e81ff 0x2ec20d8c9910361 0x4e41ed43ef820a 0x10ce4c8863287b7) (w 0x128a21bc1f70ad1 0x3c435b4463892a 0x128e1058d3088cf 0x113422280e919f5))) (q (q (w 0x1cb410886bc89fb 0x1adc6dd86be8a13 0x179e0d58b248ad3 0x1e8c39382110d6d) (w 0x48c6a083d88bff 0x32e43b1461988fe 0xc0c4c2820b0e42 0x19c45ff865a8c67)) (q (w 0x8430282f103ce 0x13400d86330b56 0xad45fc85751726 0x6fc29883a10372) (w 0x26141aa8303038e 0x263a319c1211ae6 0x11fc3cc46479632 0x11fc51a87768c93)))) (q (q (q (w 0x11c62b46498c92 0x8ac324812d0236 0x13b43f48b3b07ee 0xe8432384810c22) (w 0x11fc3934047881e 0x6e43ec80468457 0x6fc29884b3038a 0x35cc1aa82e1038e)) (q (w 0x133c319859f0242 0x35cc1aa863309c6 0x11e6b989850176 0x11e02381c71391) (w 0x1f8c4c584e30141 0x11c16a83550ae6 0x22dc0e38d73037e 0x11f422a8122808f))) (q (q (w 0x15f439340a188fe 0xea46768ba88177 0x34440d381571786 0x4720e2c48b17d6) (w 0xb5460342e186d6 0x96400d829086d7 0x13a2319c1211062 0x33921c5c3950716)) (q (w 0x131c0f54395834e 0x35a2274c7770f36 0xf2c38046479ae2 0x1a2c49f87468797) (w 0x192639f87430e96 0xaaa330cdbb0f89 0x2582353c2cd09ee 0x1e12059c7850166))))) (q (q (q (q (w 0xb1c39a46ed88aa 0x1f1a378c85b0d56 0x3fa37ec6a3126a 0x9dc17946ff93b2) (w 0x18740b289a50ecf 0x11fa216c42d0c62 0x2acc55d478d827a 0x8409080168fcf)) (q (w 0x1cfc09a86708043 0x1cea09ac6090d6e 0x2f6a304c7470756 0x38a3f4c50b10ee) (w 0x14a439d435b86b6 0xd1c57b48218e86 0x216e017854a905f 0xf3456d80c70819))) (q (q (w 0xcbc2418948818f 0x21ae4c184ec90c7 0x23ea43bc4211269 0x46a43cc12105ba) (w 0x46e1178091010e 0x220e34f8abf0d31 0x22363ba845b0f01 0x1afc36187df0d75)) (q (w 0xebe1d78c2a914b 0x9ec35481210d59 0x19843d048ab84de 0x50433e46618f06) (w 0x115c62748b58f42 0x313a45ec47b08fe 0x2ada45fc14b02a2 0x2ff430848cb8a6e)))) (q (q (q (w 0x173246ac55103f2 0x3382472c26104ca 0xdf426d48ed8152 0xe3c495437586ea) (w 0x11a419a438f97fa 0xbcc40280ba866b 0x23de4bc8c6091e7 0x1a0434a81390d15)) (q (w 0x23dc09f81729243 0x4c609886b691ef 0x23de49088f70e7e 0x248e39684830e55) (w 0x18f23f7c19b0fdd 0x12f2496c503148e 0x256440844bd8ae6 0x24be22a88fc9023))) (q (q (w 0x1e3204dc00d0135 0xfac06f478d875a 0x1eac644878881bf 0x101a1f5c4990926) (w 0xdfc3d149358832 0x310a1bfc7270f3a 0x784709493f8012 0x1d1a4a2c2f305de)) (q (w 0x243e39f8667121e 0xa0a06fc3f101bd 0x88c48a8d310126 0x5f40d1861a8127) (w 0x186e28384ec87e3 0x24fa48ac18118c9 0xf942c940b98172 0x12d413687ed02da)))))) (q (q (q (q (q (w 0xf9660087be84db 0x195e07d80f90cad 0x1e623f6c2d914bd 0x24042524247848e) (w 0x24fe1d08a4c9203 0x5343938d350cc9 0x29c00b4947825a 0x58c49b86d892b3)) (q (w 0x168c30c415f82be 0x261658088948c33 0x26124c5c0f10d85 0x1c624c2c89503ea) (w 0x26f43db817f049e 0x1e8401081670756 0x4ac3c1809f03be 0x1f1458081e101da))) (q (q (w 0x65c3df867d1636 0x1ccc14c829b01d2 0x3b64c2874b112a 0x78417881410f41) (w 0x26143a580ed03b6 0x1ccc14c8895032e 0x24c4229847881db 0xcac19880610736)) (q (w 0x1a7c60f894f11e2 0x1c5c3d586dd0036 0x1e7c3c087910242 0xe8c37f42998df6) (w 0x11fc11e83e70692 0x333c17985910b26 0x4fc3b486dd05de 0x1a7c215874904f6)))) (q (q (q (w 0x1e040e781ea8dff 0x78c64882330492 0x140c3de89c505de 0xa4c16b85c109e2) (w 0x1b0422787ab0dba 0x1f0c22a87cb08ae 0x4fc37d82670fe6 0x255a0e7c2990e92)) (q (w 0x2c442e986311176 0x271417781e3056e 0x1cc43c08267027e 0x1b742288453039e) (w 0x1d2437d87ab0ed2 0x5c422f41cf8532 0x24ac30e87b50ba6 0xe841d181e103c6))) (q (q (w 0xbbc3e484250852 0x1bfc23d847d138a 0x1f0c3d587690dba 0x4fc37d82670fe6) (w 0x1e0414c87490d3e 0x10b20e7c69f039e 0x7a43f982710702 0x1bec3d587690dba)) (q (w 0x109414c8749027e 0x22ea1c0c42b0852 0x10ae09f896119fe 0x15e4227840f0b85) (w 0xe842d5847d08fe 0xad421587cb0baa 0xbcc50981e103c6 0x1eac3b486dd04be))))) (q (q (q (q (w 0x1d2409f86fb0ed6 0x10a4464442b8532 0x274c6008425183e 0xfd422787bd08f6) (w 0x144424783550b82 0x1f2421587ab110e 0x4fc6ad85170dfe 0x1c5c3c082990e92)) (q (w 0x1f2c15a869f039e 0x11444e041cf83c2 0x174c45d847b08fe 0x73c17782711622) (w 0x1eac3b486dd03c6 0x1a7c09f86fb1ab6 0x73e14c87810e92 0x11fc22883a70c39))) (q (q (w 0xd566ad88bb08f6 0xbcc5098cff039d 0xd5436e85d304e2 0x4fc3c087690f56) (w 0x73e14c87490d3e 0xe021fac1e30ecd 0x73c3e18dbb183e 0x4fc37d878107ea)) (q (w 0x73e14c87490d3e 0x1e0214cc27b10f5 0x73e3cf81cf1252 0x259c6a0882f05dd) (w 0x2c4c38b438188ca 0x162c50c442b8f92 0x73a0cac1950696 0x10f41cf41cf8036)))) (q (q (q (w 0x117e2278a90885b 0xb7c4e783b90e91 0x115422b87cb0d82 0x1e041d681cf08fa) (w 0x132409d43b98f3e 0x26f43da458b91de 0x203424887bd0b16 0x170e3c88781039e)) (q (w 0x4dc3a485130d81 0x1e7c0e7812d0282 0xee460f8dba8bab 0x17543cf87910f02) (w 0x170c3fe87c88773 0x1e442ea83b90f86 0xee63cf8781075a 0x35222e1c0b71681))) (q (q (w 0x73c1dc867b02a2 0x5fc5fe842a8bab 0xe8425989bd0f6a 0x7ac27885310a5e) (w 0x1e7c3c887810f7a 0x2c6c0cb8b2303fe 0x1d241dc867b039e 0x73c58d81a70baa)) (q (w 0x73a215c3b90cf6 0xee61dc867b069a 0x266224ec1390939 0x18e4318841108a2) (w 0x76c0cb8937090e 0x258c29284f503c2 0xca419584ab0966 0x1ef44de8bd50f6a)))))))) (q (q (q (q (q (q (q (w 0x1f0c1d583b90922 0x1e043c8879f0856 0x73e0e787ab0ed2 0xee613d84211521) (w 0x108609081d90dcd 0x1ab2215c1210099 0x42c44c44f581e2 0xfb42aa410b821a)) (q (w 0x28c455e410d87f2 0x5fc02843ed8576 0xefc404854a8bab 0x4b449081ff1646) (w 0x321233dc60505c6 0x19ec29980750046 0x181409681ff1646 0x12dc5ee840c8047))) (q (q (w 0x12bc34c832f137e 0x1a5c34185250966 0x103c4e38c1080eb 0x1a7e5db81ce8cf7) (w 0x1b0607d80f90025 0x181436ec12d086d 0x17440c583a48dcf 0x129401e835f096e)) (q (w 0x1a6419788ed137e 0x59c0be81810d0e 0x4ac07e80bb1642 0x248434b868d0d06) (w 0x1a4434982e3025a 0x5434a80230d3a 0x78403a403d8dce 0x27c5f280270052)))) (q (q (q (w 0xd143738015007a 0x1a4434980230d3a 0x2f741cf40238d2a 0x14a4206841708ee) (w 0x2474222403d865e 0x1a741a285da80eb 0x12cc58986a10992 0xf434c8345895e)) (q (w 0x2f401380290d0e 0x1a4c34b8683013e 0x8c34286950d22 0x128c4414029802a) (w 0x12cc472867b0492 0x129447685c50902 0xcbc0b880611ab2 0x1a0c11f83450d32))) (q (q (w 0x1a4434986970d1a 0x5400480230d0a 0x4b409580fd0176 0xa434a82e31242) (w 0xaec71486a2868b 0xa446f7829f0d36 0x96c12e8aa30416 0x8c34283450d0e)) (q (w 0x3f405d80e90012 0x248409680290256 0x65c1d4425d85c6 0xd166f782a30d36) (w 0x122c251c4f90d35 0xd141058d310902 0x11cc48d43458d22 0xd140e78adb0ba3))))) (q (q (q (q (w 0x4ac07486930d32 0x174444145db825a 0x100422445d1839e 0x2f744b946e788e6) (w 0xcec19f86e7130e 0xca42ed849b007a 0x1a4c34b868304ba 0x1c01186850d22)) (q (w 0x2ec07480150012 0x4b4014812b01fa 0x97634a82e31242 0x37bc2ef861f0911) (w 0x34c411f820b015a 0x12041e283cf167e 0x14dc37384a7130e 0x126c197803d0ba2))) (q (q (w 0xcee34986970d06 0x73c5ae82e71171 0x1a640c18687068a 0x2ec12e81670676) (w 0xa409580e901fa 0x24840038009002a 0x1a1434a8691025a 0x73a00ac2e30046)) (q (w 0x1a6c1ae897119de 0x75c0cb819b0096 0x2fc12a803503c2 0x23d407d804f0256) (w 0x1a6a014c1670d26 0x2fe0cb819b0752 0x97615082e903ad 0x11cc2b680ad15ad)))) (q (q (q (w 0x2c942ee891b0902 0x2fc34d85c9039e 0x9740cb819b0332 0x1a0c014800d00ee) (w 0x59c349812d0d1a 0x11cc1ce8ada8053 0x4aa03bc9711236 0xacc481880116de)) (q (w 0x2024021886c817f 0x75c34e81e114b6 0x73c05f819708c2 0xa42be80fd00ee) (w 0x1a4c096868f02ce 0xa617186850d22 0xfa405f885f0d35 0x1a8a021c6910d1e))) (q (q (w 0x152422a820b0bd6 0x10c0e783cd1236 0x2b6a03bc69301fa 0x11cc2288219142e) (w 0xf344b8891b0a92 0x73c1f484a2817f 0x120403b80bb017e 0x1a5c34180291766)) (q (w 0x5434286910d26 0x181417189210046 0x1a440318695025a 0x10a014c0230d0a) (w 0xa0c0c28bb30902 0x25b456b404381d2 0x1fc2a4407781d2 0x17942f980f7090a)))))) (q (q (q (q (q (w 0xd7c1b3818b1076 0x104423989d3088a 0x2fe1e68139082e 0xa4c02181cf00ee) (w 0x1a4c09686970d1a 0x1a5400a80230d22 0x38b2021c6990052 0xa5c343825704be)) (q (w 0x12042a4856d0416 0x73c1e681671766 0x18c48e40778d26 0x105c2088473088a) (w 0x2b44728b5c81ef 0xcc42e285c90bba 0x1dc07b8adb15ae 0x1a3434181cf079a))) (q (q (w 0x3cc34886930d2e 0x114c41d407781ea 0xd745a740ad88a2 0x13e434d848b088a) (w 0x11e210cc6850d22 0xa9c10c42578746 0x171431c8487015a 0x1a0c19583311a02)) (q (w 0x1a4434986970d1a 0x14dc07a80f30d32 0x10fc10f84788433 0x1a4434986970d06) (w 0xd94069869a843f 0x101a12ec69106ba 0x3d43498219043e 0x86634c868500ee)))) (q (q (q (w 0x11cc1cf83ff0889 0x1dc12e821908ee 0x1a6401480430176 0x8c34286910d26) (w 0x561718695002a 0x3dc20680790dcd 0xf2014c32f130e 0x10e014840100c6)) (q (w 0x2b3203bc42d08f1 0x1dc1d383a308ea 0xcbc01483c70086 0x1a440118685002a) (w 0x1a5c34686830d26 0x26c21840158d2a 0x10c41fb809a8047 0x10e22982568053))) (q (q (w 0x73c41f820b08b5 0x2efc407855b002e 0x4b423e409b8242 0x3de0d780e9076a) (w 0x3da10cccdd0605 0x26c22780d70982 0x6f450182d109ee 0x312a04dc121177e)) (q (w 0x48440781b70ae6 0xc3c47d40f785a2 0x87e168812105fe 0x241212bc8a70035) (w 0x95c07b821f024a 0x29c38a409b8136 0x29c63e40f78d3a 0x1534248421f8d2a))))) (q (q (q (q (w 0x2d0a12bccb518e6 0x15640e7425d800e 0x3ac15e8884854f 0xace12981ce81d7) (w 0xa9a15ec4970539 0xb461e284810a7e 0x102219dcdf50ebd 0x204c0e7433f878a)) (q (w 0xed61de81ce868b 0x484384820117ad 0x274c2d2854087d3 0x73a1fbc36509b6) (w 0x31b4323442d94c6 0x6c14544318ae6 0x70c28a8881097a 0xc4c16a83790b7a))) (q (q (w 0x13040f243798136 0x98e00d8262887f 0x11de05380151329 0x95a242c0150d15) (w 0x92c3a1806704be 0x1c0c4ca85291332 0x106c3a6873b08aa 0x6c1318485027e)) (q (w 0x95e111820b01de 0x4fc09e8cd70ccd 0x4b46a48263890a 0x76c0fb81348947) (w 0x2d409582a901fa 0x171c5d84515825a 0x128c45385150a7f 0x4b42fe425784ae)))) (q (q (q (w 0x18d40c08b208947 0xfbc2518d310c22 0x7ec44044a384ae 0x128c131895503ca) (w 0x3f44ed426384ae 0x4fc09986ad0947 0x10fa28ac01b090a 0x98c28a801b12aa)) (q (w 0x1f441c1425784ae 0x11e460d83990246 0x346c2618275035e 0x95c00d812d059e) (w 0xef46b9861084c7 0x16c446c855b057e 0x95c44982b50a12 0x79409081ad10ea))) (q (q (w 0x98e00d826304eb 0x19c41084811969 0xd943e8899509c2 0x1cec3a6804d08aa) (w 0x2ec09f841b0336 0x6c13187d3090a 0x98e12b80ef0606 0x30041d380f51261)) (q (w 0x274c23c804314ce 0x1b343a0874d08aa 0x2ec09f841b0e76 0x10fe07787d3090a) (w 0x9d4261c12d0a25 0x9d612b843f04c6 0x24e440f89c31031 0x7dc0ed88e3032e))))))) (q (q (q (q (q (q (w 0x27f441b812b0416 0xa1c3f88121016e 0x9d41318257025a 0x206c0a086b0887f) (w 0x2dc4fe812b01f6 0xa1c3f8843f026a 0x9d4131812d0242 0x156c27888d4887f)) (q (w 0x36ac1c883c50cf2 0x37444e987d10576 0x1f3c39286650cfe 0x95c13182e30282) (w 0x2f541ff847885c7 0xd9422a83ad1232 0x1c943a2874d0cce 0x14560fa8ab48a13))) (q (q (w 0x3bc09682e30a12 0x2ad2171c27504c6 0x15d424f41fb83f6 0x18ec0d88611077a) (w 0x11543e887468363 0x1d3438e873b0362 0x14c2d041b18e8a 0x34c400986110952)) (q (w 0x3a409580b1004e 0x97c173820b0542 0x59c096824d049e 0x82c16889d2804f) (w 0x1c8c1278455126e 0x6c401387350e5a 0x7740ed8167032e 0x4b413a81fb0c76)))) (q (q (q (w 0x98c171843f04ae 0x98c0fb82e2804f 0x24dc2408d3080a7 0x270c354820b0882) (w 0x1c4c38d87010e12 0x65c0d880270272 0xb8c0fd805303b6 0x95c096826304ea)) (q (w 0x1b9c23c4027887e 0x22441d086c110ea 0x3a40dd806d00e6 0x76c013809f0256) (w 0x10fc31d82e300a6 0x3bc096825704c6 0x14e37c871c804f 0x26ac5fe85070921))) (q (q (w 0x7ee0dc84f68363 0x95e0108093002d 0x98e36b87a51239 0x9d6074896d0495) (w 0x73c129801b10f1 0x52c0e683e900b2 0x225c16e8a5f04be 0x73400d88fa80b3)) (q (w 0x36ea129c2db0242 0x26c13e42e3881e 0x17c0d6866484fb 0x94a1dec2db0e46) (w 0x48413e83bd061e 0x216402f8cb284a7 0x21d423e8cdc84fb 0x97c17e812d035e))))) (q (q (q (q (w 0x484423827d0492 0x82c10080fd0386 0x80c0db82cd0556 0xef60d788dc861f) (w 0x78414982530cfe 0x80433b82031716 0x164075865c887f 0x37bc0d788dd0cfe)) (q (w 0x75c0b48497057a 0x19dc21f86650336 0x18c32f86730cd2 0x2e2c0f0805f00c2) (w 0x10fe1f482010406 0x1e1402c80eb0d65 0xaf46f781af11ba 0x66c0eb8169092e))) (q (q (w 0x1de43a78b8b0e46 0x16c02e877d0da2 0xef43c240598cda 0x1df402c829304a6) (w 0x80c5c581e1087e 0x2a1a02cc3e90402 0x3ae02c83e9061e 0x52c3388d410cb9)) (q (w 0x92412f82fd025a 0x12e40758665092e 0x6fc0f085a30a4a 0x18c03082031716) (w 0x9f41f486690ce6 0x6dc42386750242 0x80402f81c300b2 0x2f6c1ee842281d7)))) (q (q (q (w 0x6fc0f080eb0cfe 0x211c33a82031716 0x17c0e18059036e 0x80410181af0402) (w 0x17343148c5481d7 0x5c40ea8b79057a 0x196a0ebc21502d2 0x75c12789590036)) (q (w 0x19a4339865f039a 0x3146584253842a 0x1f9c23e865b0192 0x13b461a844f070e) (w 0x94c33f85c10666 0x6bc33885250966 0x3ac0e78ac90cca 0x17c03080630cd6))) (q (q (w 0x6dc0e181e10242 0xfa41018b8b037e 0x17e02c84d70402 0x8dc19985831b41) (w 0x7540eb82bd0f0a 0x93c0c681af02e2 0x2b2439182151962 0x135c5c58121039e)) (q (w 0x17436887790e9e 0x1a42075c66d00b6 0x1c8c24b826b00fa 0x934105825f0556) (w 0x3ac423827d049e 0x1743bc874f0242 0x1a4202dc66d00b6 0x17600d8775014e)))))) (q (q (q (q (q (w 0x70c0f081cd00b6 0x80c1f481bf036e 0x166100805f00b2 0x1c6c38684651331) (w 0x16e38487150d52 0x73a02fc537045d 0x15440e7407d8aa6 0x7562aa81ce81d7)) (q (w 0x15fa0ebc48b039d 0x14dc248422f8a6e 0x9ae2a681ce84a7 0x73a116c5370459) (w 0x15dc0e7427d8ae6 0x88e11181ce857b 0x73a187c575039d 0x14dc2474225844a))) (q (q (w 0xef629b88e88667 0x73a1eec8ff039d 0x27f40e743e993d2 0x122e48881ce887f) (w 0x73a247c5371549 0x14dc54643438686 0x125e58c81ce8923 0x16e227bc53714e9)) (q (w 0x21140e745098a6e 0x15465d481ce8a9b 0x322a2a9c7dd039d 0x2a3c0e745558a6e) (w 0x15ce64c81ce8ab3 0x73a2bacbdb039d 0x14dc64f4577934e 0x15fe65d81ce8afb)))) (q (q (q (w 0x73a2d2cb3f039d 0x336c0e745b99956 0x17266b481ce8b8f 0x73a2e8c7e3039d) (w 0x36740e745db9a62 0x177e29b8ac88bbb 0x35a069c0d3039d 0x14dc25f40d78a6e)) (q (w 0x179629b85f0897f 0x73a2f8c601039d 0x18ec0e746019c52 0x84610881ce8c3f) (w 0x2632314c903039d 0x2e140e7463b8a6e 0xd5e1ab81ce8cbb 0x73a271c4e3039d))) (q (q (w 0x14dc469465f909a 0xea61d481ce8cd7 0xa92339cc6d039d 0xa0c0e742a58a6e) (w 0x22e04581ce8507 0x2efa2ffc5ff039d 0x289c0e746858a6e 0x191e32381ce8dcf)) (q (w 0x73a37cc7e9039d 0x14dc44641c5838a 0x46e29b811a8df7 0x73a19ac335039d) (w 0x14dc1f544bd897a 0x2e629b80b887d7 0x73a049c093039d 0x14dc10f410d821a))))) (q (q (q (q (w 0x10c621881ce843f 0x73a1bcc379039d 0x14dc0d84027804e 0x73e12b81ce8363) (w 0xb0212bcd930ccd 0x1fdc397453782fe 0x38c0a680328dff 0x234043800901c2)) (q (w 0xdfc39f403384a2 0xcc043835a81c7 0xce14385a100be 0x34aa02fc13f0af5) (w 0x314c3c342518fb6 0x5fc3cc835b8eee 0xbca1bfcb2102ce 0x19c4302857b83e2))) (q (q (w 0x1cfc406834d0f3a 0x1b74179434d8242 0x1ddc3c389bd18d6 0x1e64090873f0012) (w 0x4b40a489b88dbb 0x7c4338843719ae 0x48439f80090dba 0x1b7460b879c8dbb)) (q (w 0x97c143834d0f36 0xdfc2598b2102fe 0x16842078abe869b 0xd3421f87770f0e) (w 0x5fc3cc837f0966 0x14e4216434d9642 0x7ac3938bc7032e 0x32f44f38a5113a6)))) (q (q (q (w 0x1ddc004879b098e 0x17fa1bfc7a30f3a 0x1e8c39381090a7a 0x14f622b87a08a73) (w 0xfde26b86e507ed 0xdb236ec2f1121d 0x2eca38bc0070366 0x241a0d9c1b304a6)) (q (w 0x7ac3844731889e 0x137624184dc8e93 0x1d9e60a811118f5 0x1b0a3a4c7490e25) (w 0x1da639987a11aaa 0x1dae39382c50d6d 0x523c0c8f71375 0x8541524791827e))) (q (q (w 0x2f3423d42a58e06 0x36ec391479f8e4e 0x1c223d5c72f0e4e 0x166638987150b32) (w 0x246a3dac82d0519 0x4cc4b347bd81e2 0x1f260d186848f87 0x1c0a3e5cdbb0e29)) (q (w 0x11ec38081390136 0x1aa42078bcf0f7a 0x16a3e8c70d002e 0x1c0c3318ab5040e) (w 0x1a1c0968139026e 0x103c38687c312ce 0x16e3e8871b0d52 0x259c232810b1235))))))))) (q (q (q (q (q (q (q (q (w 0x1f4438d86a9081e 0x1c3402d8719002e 0xbf412f85ca80b7 0xbca085c40f05ba) (w 0x15842c3861d13ee 0xb6466c42fd8abe 0x33ca232c13f0e06 0x1c0c33186a905ba)) (q (w 0x4b409f813d0266 0x1c322c3c6870e1a 0x4de1098663026e 0x1c0a2e5c1390e19) (w 0x6a09bc5cb026e 0x1c0c44b82890f6a 0x1c342c3812d0282 0x30c2144c1370d52))) (q (q (w 0x44c037812b009e 0x13c0fb806c80df 0x54a027c12b1862 0x1f6402781150252) (w 0x188c018801b00de 0x1aa414486630e0e 0x13e0968587026e 0x1be0178af91c2d)) (q (w 0x1bc00d81f70a95 0x1c0a027c04f025a 0x1be35485cb0426 0xb740d6404f809e) (w 0x1c0c09f870c8227 0x1bc02786870226 0x13c1448662809f 0x1be6a4801a809f)))) (q (q (q (w 0x1aa438681330d0e 0x7841764113825a 0x44c2e58702822b 0x4de26181138d52) (w 0x76c0a9c93b1989 0x7dc42d81dd0513 0x198c220812d0e0e 0x4dc381870d0282)) (q (w 0x75209bc1130036 0x80423241d58416 0x1c0c089813d0cc6 0x4dc343870d027e) (w 0x44c55e871a8227 0x132405741378e02 0x2f3423e40af8966 0x3b414e42018e4e))) (q (q (w 0x5cc14f82ef04d2 0xbbc39f42dd88fa 0x4d410082dd106a 0x187c1d085ab1146) (w 0xad416d85e30372 0xaf42e08df11b86 0xbcc39f420184fa 0x132c3118135106a)) (q (w 0x81410181f90056 0x9f447c899f03c2 0x7b46f042dd8eb2 0x1d2c33e818b05e2) (w 0x1db43d686df0d86 0x119609a847b0832 0x130e193862306e6 0x7e4459811710c9))))) (q (q (q (q (w 0xc7430f8b4308de 0x130a08bc00b061a 0x80c0fc802b0996 0x267c00b81e1040a) (w 0x113c15e82dd022e 0x9f4105820111f2 0xeb412b4201854e 0x1064213847f02d6)) (q (w 0x1cfc41a82e484af 0x50c429425784ae 0x199c12f89448287 0x8140db81c10b42) (w 0x11f41d083ad0a6a 0x37ac2a742dd899e 0xb9626785110a6a 0x15f2186c3bf15a1))) (q (q (w 0x305447b43bf85aa 0x6e409a8b1b0036 0x214c2aa842785be 0x214c21344c3825a) (w 0xc4c08b4427825a 0x1704102845d133e 0x45e28885bd057a 0x30543028a150e95)) (q (w 0x227c0fc801b090a 0x156c08b813516f6 0x8fc42984270b7a 0x1d2a08bc12d0a22) (w 0x1d644cf42bd916a 0x130c08b44278a22 0x32431d85d0822f 0x5c47b840f0836)))) (q (q (q (w 0xc0c242828b0176 0x35cc6658b9d10fe 0xb540dc81bf05be 0x1aac09c87268987) (w 0x8fc26144cb8e3a 0x217c0e544c3822e 0x3c10280570ea2 0x1ce43af81410906)) (q (w 0x2c10689a10eb2 0x14442ba8ccb0a2e 0x6c1458ca28017 0x12b419381f91706) (w 0x15e46658b7b0016 0x2142005c5110b7a 0x2c09a846f040a 0x8fc2e085bd0af2))) (q (q (w 0x130c08b8ccb0a22 0x1c842418b328017 0x145c10689a10ebe 0x7e465a400f8a22) (w 0xb7439f411797fa 0x254665851105ca 0x3a415884e08397 0x8b41b28c010906)) (q (w 0x444d0875f001e 0x16f42ad81cb0c46 0x15d4005823f11de 0x37c422782df0a22) (w 0x26f400b400f812a 0x24b423e879b0f32 0xb7c28885750666 0x315a008c095089e)))))) (q (q (q (q (q (w 0x247c2628185000e 0x45c31181f904a6 0xe84008899117fa 0x15d4005823f001e) (w 0x1e6f882df0a22 0xe843ec847d0eb1 0x11ec3ac400f889e 0x5c23d821e8023)) (q (w 0x1c20780111566 0x15d46f8844f08d6 0xb7c0058511047e 0x1c16f8554800f) (w 0x1cfc29380168023 0xb7c28885c1089e 0x109a0c2c23f0016 0x12cc29a83a108fa))) (q (q (w 0x614134858f0a9e 0x156c2e0844f0016 0x61628882df0b7a 0x1e0c2598a37002d) (w 0x32420e5c23f061a 0x79c0f682610fde 0x72c6e5867d10f6 0x1d2c3df87b70a1e)) (q (w 0x6143d686df0ede 0x8fc2d18bc10606 0xcd400381090016 0x42616f85110022) (w 0x12b40fc84230605 0xb7c288876f1216 0x228423e873e830b 0x230c51e83a103c2)))) (q (q (q (w 0xc4c18882008397 0xb7c00885bd047e 0x72c28742018a22 0x2c08481850402) (w 0x17042278335000e 0x4628882df0022 0x108c4508dc50e7d 0x78410281f90606)) (q (w 0x1c0058011150a 0x144416f85c1089e 0x332c0a1400781a2 0x119439f4011847e) (w 0x14f436140d185e6 0x1c8a084c47d0ffa 0x50e39d86b313a2 0x22e20c2cd3705e5))) (q (q (w 0x7bc1ef41cb8572 0x17bc2e9864f0c82 0x267a0f7c26104ca 0x7bc2a782ef056a) (w 0x145c39087290d96 0x80600585110b46 0x118c0b881e302f5 0x153c440830302e2)) (q (w 0x118a0b8c51705e6 0x83c0b881ef0482 0x16f42ad854302c2 0x168c28b820105aa) (w 0x19da0b8c00b0a22 0x14444cf849f12d2 0x16f42bc877d0ec6 0x5c4241892305aa))))) (q (q (q (q (w 0xccc02485830a22 0x24dc0cb85de82e3 0xb54241873b0e8a 0x1240b8871d0e8a) (w 0x5c60088333047e 0xad40bdc2ef0e39 0x14442aa83bf0796 0x274c1e6801683c7)) (q (w 0xb542e0844f0ef6 0x1240b8872b0f62 0x2c288823f03c6 0x1d0a0b8c3330022) (w 0x78e27f86bb0396 0x5c415c80f11171 0x16f42ad82a48403 0x22e40cb82b51146))) (q (q (w 0x8fc10080f1132e 0x5c419980110a22 0x83e24186bc8403 0x16f42ad804910b9) (w 0x83c0f742418a22 0x6e417788a304d2 0x1ab435c8241056a 0x8540f182010d4a)) (q (w 0x168c28b833302e2 0x5c600880070016 0xbc42b281e117f9 0x26dc08b41e385de) (w 0x14442de85550ab6 0x80641a89ba83df 0x16ec107c44f08fa 0xe8424085430ab6)))) (q (q (q (w 0x83e11f820e8483 0x156c2c7826909e9 0x228c076820f1312 0x14bc1d084b30482) (w 0x6e42f188b9053a 0x7bc15a8d73037e 0x144411f8293042a 0x440b880070016)) (q (w 0x204441c85c081db 0x45c2648d7304a6 0xf2c0bd41178a22 0x5ac2c7878282f7) (w 0xad4076817a82d7 0x5c408b8555077e 0x1c0058511047e 0x9a42c740ed8022))) (q (q (w 0x14c20b8c98b022f 0x1444323844f1532 0x45c29e81e282f7 0x2c11f847d02e6) (w 0x14bc2598011000e 0x144422e85310742 0x1e8408b873e8373 0x144429784b30372)) (q (w 0x178c2ba41b98022 0x267411441e38a22 0x11bc308810d0df2 0x9f40f1838d076a) (w 0x8fc0dc8bfd0c8e 0xa4c07680070a22 0x5ac12b83e4821b 0x814005852d0966))))))) (q (q (q (q (q (q (w 0x5c3ff844f0022 0x11bc0768575071a 0x6fc2e085bd07f2 0x8fc0038511021a) (w 0x5ac0b884f482d7 0x15d4008852d0966 0xfe4237838d01da 0x6fc2e080070b7a)) (q (w 0x45a086c511021a 0x170439981bf12b6 0x256a0b5c5111b86 0x1ccc1e581170a9e) (w 0x27fc3fc4117847e 0xb542de83f908de 0x1c0058511022e 0x45e086816b0022))) (q (q (w 0xdcc0b5c465002d 0xfe40f0820508de 0xb542e085bd133e 0x1ce438e873f02e6) (w 0x1c288823f022e 0x1c9a08bc10d0022 0x15d416a81bf02f6 0x2c288810d022e)) (q (w 0xe84107410d81da 0x1c0df82d50a62 0x156c36385110b76 0x45e0058011021a) (w 0x3c4dd825f0ba1 0xb5428885bb03c6 0x6fc08b817b0d8e 0x2c086855b0d8e)))) (q (q (q (w 0x3e0768011000e 0x7841b9844f02d5 0x44102823f106a 0xfe4237838d0a62) (w 0x15d400385c10b7a 0x3b4288800f056a 0x4340688016821b 0xe3429881e1040a)) (q (w 0x113c1fc846f06e6 0xad42e085bd0aea 0x1c00880ed001e 0x1e11f85110016) (w 0xc7a005c4cd0cbd 0x9d448d400f8832 0x13c12f8689042a 0x12142f08121112e))) (q (q (w 0x106c3934011825a 0x29c6718ad71962 0x44090809b009e 0x2b5a027c44f01de) (w 0x31ea068ccb10192 0x342086c82b027e 0x346077823f08ee 0x11140798a8b0eed)) (q (w 0x1e5c36a840d0892 0x106c20f8415079a 0x43422780ef0022 0x13c22780ef0022) (w 0x1d142d58490822f 0x1cec4cc89d300ce 0xf34193816b8e72 0x5c609f805f0e72))))) (q (q (q (q (w 0x123c40b8d2d1039 0x5c43bb8abf0f32 0x44c08b809f018a 0x4409680bb01a2) (w 0x113c234846b01de 0x274c3cd40d1809e 0x45e3ac8b3d036a 0x23408b80bd0459)) (q (w 0x4b43c887770256 0xf3416b80fd0bd6 0x236077844f01a2 0xc9c20d816b00bd) (w 0xf3404687390e7e 0x113c0778011009e 0x4c2008c46b08d2 0x318439f404f827e))) (q (q (w 0x44027c485009e 0x2360538ad680bf 0x1ada02fc21300bd 0x7943388695025e) (w 0x46008805f017b 0x1e643a181390d75 0x3466e780e080bf 0x374c04e8089054d)) (q (w 0x156c0ea408987fa 0xc3c2408b7e813b 0x44c4b041178dce 0x1c42097c70d081e) (w 0x94c2198131957e 0x103c1d587151212 0x1c6c38380170e1a 0x44c23f812f0e12)))) (q (q (q (w 0xcda097c70d081e 0xd043f2416b879a 0x9e4139801715b6 0x11fc38286c90e1e) (w 0x4bc38c845308a2 0x44c207870d08f6 0xd2417e41718e06 0x1c0c0b885930b22)) (q (w 0x11fc38286c90e1e 0x11ec097871908a6 0x5c6089840f0e1a 0x16c0b8814b0215) (w 0x4bc38c847b089e 0x103c38689610e36 0x165438d405b8226 0x258438a844f0742))) (q (q (w 0x1c246dd847b08fe 0x44c386805b147e 0x17ac391405b881e 0x1c72085c20b042a) (w 0x4be5ab86650282 0xb9c0cb8b310491 0x5c610a88b9132e 0xab408e80870459)) (q (w 0x11540a0874c823b 0x2fc224417b9ba2 0x1c7423980bf879a 0xf020dcc7270e3e) (w 0x62425489ab063a 0x216c039803102a6 0x15c2a581db03ba 0x6c2d0844103ee)))))) (q (q (q (q (q (w 0x8bc04480e082a7 0xc7449d8be90162 0x308425483c1064a 0x2262cf85a10036) (w 0x75605b8981106d 0x3460a680d112a1 0x20e1fe80cb0105 0x6f40c4808900e5)) (q (w 0x22dc0ed81dd0376 0xc405a81d503ee 0x6c068808301ce 0x1ada018c14d0b3e) (w 0x36a44c440838a72 0x1adc3de87268113 0x16fc065c44f08fa 0x48400b808905ee))) (q (q (w 0x5a068c09b025a 0x142c12940cb8196 0x17040de81db0056 0xbe417b85970196) (w 0x34404d812d0242 0x16dc0e182fa8057 0x32c16d85c08197 0x7d423e82188197)) (q (w 0x32c227850905f6 0x332c0d780d10056 0x52c0a78151025a 0x32e10f870c8057) (w 0x484068c017117a 0x30540a58151025a 0x1aa2015c02b029e 0x39e493870d1aaa)))) (q (q (q (w 0x21d40d7847d0105 0x232c10181b08377 0x8b4543837e83ab 0x6ec23e819d0d6e) (w 0x6760d788750242 0x80c29783531295 0x67426488ef03aa 0x4940a8814b025a)) (q (w 0x3054068402b8056 0x52c0a8814f0056 0x1862015c121025a 0x48c60d865b075a) (w 0x54600b80d10836 0x3a444e8a5503a5 0x1a541b783cd014e 0x5c0fd81510e1a))) (q (q (w 0x2f443a802b0242 0x1ef42608726817b 0x21d400b81518d6e 0x2caa0cec121017a) (w 0x266415f8207051e 0x7cc43a8121182a 0xf643de83d28377 0x7c6b982bf1332)) (q (w 0x6740f981bb035a 0x21d40158121002e 0xa1423d401f817a 0x35cc6a5419d88fa) (w 0x21d4015819d14c2 0x2f40a8801f017a 0x1bc43a8121002e 0x203400d401f8056))))) (q (q (q (q (w 0x1a440468708817b 0x1c243e5870c82a3 0x144c00f41ad8226 0x28ec48b41bb8056) (w 0x1a841e68ad70aba 0x1c320eac6870d46 0x75404681131c22 0x1c6a0eac017182a)) (q (w 0x78e089870d1aae 0x7be0908ad7002d 0x29c0f7841b1005 0x7c0dd830303c6) (w 0x1a6a0ddc121002e 0x274c1ae8a5f098a 0xf3422a891905b2 0x6ec34a86910d46))) (q (q (w 0x48400b801f0b6a 0x440ce8694803f 0x20b4412801b089e 0x6ee00f802b1996) (w 0x1a240f1c4570f79 0x6a0f7c6810d2a 0x21e20f9c1ef105a 0x5c0dd81f30b6a)) (q (w 0x7c04d802b0242 0x7ce04681ac8377 0x1c3439380a71961 0x7cc665828e83eb) (w 0xdc12f81f50836 0x30400f809b0056 0x7e09080170376 0x1ca417981b91869)))) (q (q (q (w 0xa22015c7270e3a 0x2f8c33580378882 0xac0f081f10cca 0xeac24e86ab05be) (w 0x8424d80ed0e5e 0x1c8c390801f0e3a 0x764380801b0e4e 0x3482015c01b04be)) (q (w 0x11541d58999017e 0x2fc406872e817f 0x1cd422a89d30e5a 0x1a241e6801b0056) (w 0x1c7c38e87230e4e 0x8400f849b0e52 0x11ec504891a8057 0x110400941b995ae))) (q (q (w 0x7845f18c290377 0x24720f9c76f100a 0x1efa0fac0a90156 0x8544be86c303e6) (w 0x6c0dc84191066 0x1d2a0dcc3cd13a6 0x6e600f81b91c1e 0x1cfc3d082bb1131)) (q (w 0x2ecc29b825283e7 0x83e00d848f02fe 0x6e600f81b903e5 0x59c5ae81370e05) (w 0x247209bc01f0582 0x3cc2b180ab082e 0x24646d5824b1332 0x85415d87bb1236)))))))) (q (q (q (q (q (q (w 0x1d1436c87a70b16 0x7c09b82530e26 0x4de01083cd13a6 0x1c340d3882919c9) (w 0x83c0dc81370f36 0xf344e9801b04be 0x2ac03a41378042 0x92c20b841101e6)) (q (w 0x8541e689991236 0x2b6c50b844480eb 0x151407980ab0abe 0x8541e6891b0496) (w 0x1c6c22a81368373 0x2c8209bc20f0e1a 0x85412481f382ce 0x4de00d825f026e))) (q (q (w 0x110433581f71a25 0x1c9455e421f8036 0x8544be86b3043e 0x1d4439d87090f0a) (w 0x97c00f820f026e 0x1a2c55e86a2826f 0x97c00f8137090a 0x94c09d41378056)) (q (w 0x4ee2648a851256 0x1a746dd89a50315 0xadc0f08d5b0276 0x1a5c17782f3056a) (w 0x1a2c34a868d0d06 0x62e010825f090a 0x15145ab82950e91 0x17042ad84f10a16)))) (q (q (q (w 0x83e1e682b50b7e 0x44c17486cd00e9 0x2d3a116c3ab08fa 0x1524116879b0902) (w 0x246c222829706ba 0xf34107844f13a6 0x59c2408350845b 0x83c5ae856d0c46)) (q (w 0x8b410687150dfe 0x19e2107c02107d6 0x1bfc179821f0282 0x7c106879d0e8e) (w 0x2a6c0978112845b 0x4bc5ab870c825f 0x166c2e0855b089e 0x149429184b309e2))) (q (q (w 0x7c10f8ab3035e 0x2182097cb7b0042 0x39a04cc7070132 0x4bc0ee816716ba) (w 0x7c107822d0132 0x2a6a04cc2b50036 0x8b45ae870d0226 0x70c2e0844f1662)) (q (w 0x2640db81e10036 0x26615a825f050e 0x1c0c39f80750e8d 0x113c1f582ed0d9a) (w 0x7840e181bf0b82 0x8546634075803e 0x1c0c08982ee825f 0x7c04c8075025e))))) (q (q (q (q (w 0xa1c00d802104be 0x2666b9813a80eb 0x62c00d807503f2 0xae09b802b003e) (w 0xa3467b81bf0af9 0xa3203ac01b003e 0x4be00d801f1092 0x4ee18d84d50675)) (q (w 0x2a4203ac075025d 0x3054350818b92d6 0x1d4242868b0d2a 0x4dc12f801f0056) (w 0x1c9410f80d88057 0x1ddc3a8844f0a4e 0x51c08d4075803e 0x1acc0e080b71062))) (q (q (w 0x1d40978b0d051a 0x1ddc01087830832 0x1d600d801f0e76 0x87c392857b0cd9) (w 0x1dfc00f873b0ea2 0x3640a140ed81da 0x1d4143870901da 0x7c09b802b0d22)) (q (w 0x3640ac402b84be 0x177a03ac73b05a6 0x7c0d1807510ae 0xac12f86910036) (w 0x20c4154885680eb 0x76c0df85de81db 0x4a4076811b8346 0x46c00d40ed8036)))) (q (q (q (w 0x4be0df88268237 0x3b400d82af0236 0x186a076c01b0346 0x94c0da81ab18ae) (w 0x46e477858b1ae6 0x1a8c23e8cf70e61 0x1fcc05f830305de 0x1a5c34682930936)) (q (w 0xa4408d869d0756 0x1a2c34a86930516 0xac03a80ed090a 0x25d2015c01f04be) (w 0x113c34084cd16f6 0x12743518c15185a 0x126c05f8dbb08fa 0x1a3c34b868d0526))) (q (q (w 0x1a5434e83ab0d26 0xb541698c6e80eb 0x3b64b086a2817f 0x46c60a80bf0aaa) (w 0x1a2c242802b00ea 0x1d63488695003e 0x1a146dd89610f8d 0x6c2e181a30236)) (q (w 0x4de08d879d017f 0x2f1c0c0802f0059 0x22c2016c01b12a2 0x7c40f682f304c2) (w 0xcac01681af0ce2 0x2b5c04f8adb0652 0x2fc36a873f0e1a 0x5c149801f0936)))))) (q (q (q (q (w 0x6c08d85830b86 0x54c018402d826e 0x7c42924031829a 0x5cc2f5874c817f) (w 0x11f42a281f10416 0x212a09bcd210a4a 0xdaa0a1c7c91a42 0x15146e8844f0416)) (q (w 0x156c0a1813708fa 0x5c25981af079a 0x1cfc05f879c826f 0xc40d781370ce2) (w 0x103c2cf85a10966 0x170c00f849b005a 0x1e12016c01b0236 0x2fe4638d210f92))) (q (q (w 0x1ddc05f8cd70cd9 0x6c2e1811b005a 0x2fe08284f6805b 0x6a09bc1811755) (w 0x1fac12941439906 0x2ec20a9c9150302 0x54c09d80130206 0x2fc24d802d0286)) (q (w 0x2072016c01b0b86 0x6c05f85fd0a7e 0x6c00f8181025a 0xb400d85c31642) (w 0x4a016c02b00ea 0x51c09580b1016a 0x1c8c16286b282a7 0x1dac39f41598e76)))) (q (q (q (w 0x115c6aa8946836b 0x1b0c5178b56841f 0x106410786ab0d52 0x6d445e8159081e) (w 0xac00d85c3032e 0xb401083cd003e 0x5660a3812d0182 0x9944588c210fe9)) (q (w 0x424207841704c2 0x22f445082f308fa 0x1aa4627820f8936 0x78401086ad0d4a) (w 0x1ef44a38722843f 0xac2e1821f08ae 0x3040168021003e 0x5640ed8147025a))) (q (q (w 0x339c338422d8036 0x784116873f0e4e 0x7c0a3815903b6 0x566060801b005a) (w 0x16743ce84b31719 0x7842a2855b18e6 0x2d72116c6710eee 0xb4393870d1662)) (q (w 0xac00d85c3106a 0x854116801f0182 0x6c2e187270e1a 0xb401083cd0056) (w 0x22d8182 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(3,16980516919),(5,9335174024612338540658),(7,4464621029226963460152),(8,1139532211961094177),(10,83567246057496),(11,1491030),(12,30790016745479),(13,1425561),(15,15503728755),(16,1523798),(17,8117522241875069771915),(18,9335174031757284933784),(19,9298280538107340922913),(20,8117544759873206624395),(21,127006009090072),(22,127006143307800),(24,9187451427394153554065),(25,5050854837628040146489009100734579),(26,6493974573458757091462),(27,480375747861562147988619600006),(30,2089335806503640344648194130624518),(33,53332220174413),(35,1121528811051483319),(36,139104396075234),(38,105565397712943),(39,105563586494497),(40,1121499123901980838),(41,76171182126824896995754048),(44,12953460783),(45,119309226369078),(46,95662746558487),(47,1035933477881298977),(51,8855301930079440609313),(55,12953321625),(56,11745411217),(58,1040434328461271064),(59,3579064712701963526214),(62,134155586650226),(64,11677589521),(65,138550948626528),(68,1139547611298463896),(69,6936818045460558168178),(70,517962341498150937),(71,106114751144017),(73,124257364795506),(74,1139547611097399374),(76,9335174030110903107699),(77,16980123835),(78,115456573587507),(80,1134990675491291168),(86,14315123814493904764994),(87,75264229494186094030356534),(89,9298275989426595807264),(92,6863013050369298194547),(93,864793393237540897),(94,16175161497),(95,842273197621600371),(99,517961790601502745),(101,6715299453201998872663),(102,12953542840),(103,14295900304),(104,55011880861242940744990752),(105,129208120066162),(106,864776898751496253),(107,139104395731059),(108,105563585888289),(109,517972787932553258),(110,707149264204210315),(111,7859263322892843270280),(113,76171181937670408070619168),(115,819740901806399542),(117,134155586912370),(118,9297843613625194119192),(119,704545),(123,8855256894083166822423),(127,33853797224871843798065186),(128,9298280512273448853643),(132,9150287675433960472608),(133,9334759629665683824691),(134,7084067686642341847062),(135,132506721984672),(136,9298275989429750079520),(137,12214255649),(138,97311141625912),(139,75263602223832685653844038),(140,56825417187140972361957516),(141,1121528813870080115),(142,544750443698991235197847158899),(144,1581239),(145,1134990677303369817),(151,1040435430053765290),(152,69519949760646349320740918),(154,105563586428961),(155,132506654728327),(157,136355549569126),(161,16174768281),(162,139104059564093),(168,6715299453201461993550),(169,873784649708675210),(170,139100771664029),(171,129207784399023),(172,1040420034877456499),(175,15704121379),(178,1819509228529057826),(181,98531697509144777277947976),(184,52894747652043394653626394),(185,864776896872423488),(187,10846928735012546469894),(188,10847144907794660253702),(189,9298023783449416671265),(194,35737886318624),(195,9187564034978970435768),(197,76469022639588679740751904),(199,891353100192596835057327996998),(202,277330306792439746886575341625),(206,1080947479962943520),(207,481939041164943371),(208,19949416053143155257720838),(212,12953542834),(214,131953609867318),(215,16107307089),(216,9187564043224569217139),(217,69821923213377438257037427),(218,864793393506287658),(220,164715775270642392413919975396251131109410),(221,873784649641443462),(226,1117021915707727986),(228,6493938538064265093153),(229,4243043903368260198426),(231,15167537238),(233,69823804402924402805981206),(234,1135043457754267763),(235,129208120270962),(236,15503646895),(241,517967289300508701),(242,702645114417979425),(245,59380809195562),(246,292764215100571665),(247,6862891440532424941592),(249,1433639),(250,2028456387322359833842974516854807),(253,12953411744),(256,74960485203600910018412576),(262,136904701403248),(263,2575986544175207608531934576079449139074842656),(264,68727127629853),(265,16980123793),(268,11678122080),(269,9187564043223495475352),(270,282280554316432100969234645032),(271,314452812279829781447431189940186019790876),(273,102816619585650),(274,100617327632498),(275,123314603015258981840576578),(277,837717914571718688),(278,69821996995842986977681504),(284,1135035756072149085),(285,8707709976289287053457),(291,1035911484024758359),(296,74961886827340454978658321),(297,15705333875),(302,8523413684433464967307),(305,569483248779083929487837118470),(309,134705409581170),(310,4464621029226292109353),(318,139104933027954),(319,9298239945236414079055),(320,9664380975),(321,102816619380850),(322,1080947479962918993),(332,4464404825654161514513),(339,124258908258418),(345,1139547607540310130),(350,1116998270368808993),(352,15772016806),(353,7584006173),(354,35738087669789),(357,8855139800491848597592),(359,12953297041),(360,97863179329587),(368,990879889489084564),(369,977343248056573984),(373,138546787590233),(378,9298212957725321977899),(385,1425454),(391,136905641074802),(396,14794739153262386675778),(409,15436898419),(410,1139527816330846322),(411,98531217830747915955060808),(412,98531217821736868208263240),(413,15570853990),(414,3579069215751767932998),(415,116004383023126),(417,134155586928754),(418,1139547609016713330),(422,1121496924274450528),(426,123314123386399516724035609),(427,1139547610090717298),(429,57181517643814),(438,1035927981598785670),(440,13691871370),(442,58830449418317),(443,51132592922694),(444,76473745668177118855872626),(448,170157800777973702466754701344952490893338),(449,1080947480969617497),(450,129758144512209),(452,129207784546474),(453,129207784546445),(455,1121528813870227632),(456,563009333223759931),(458,15772434607),(460,128653061865561),(466,2028458864109022075338154135601158),(468,1058472917434712178),(471,508966136822898705),(474,1099002566376079474),(476,76472675203001115532853273),(478,9298280537014675341427),(481,977396031527518352),(489,837753100084912186),(490,72842245180744792216436761),(491,14228807826),(492,702645111263797276),(493,279804675602951931469716799517),(494,842273746773524594),(500,9187564043225643262066),(501,942181),(502,75263601827451043970506784),(503,12550791307),(504,1085470326815842439),(506,292759817054060569),(507,69517846831832392396324943),(509,8523269561548874596490),(514,16174669963),(528,127005874454574),(533,12281446447),(534,842266599142613106),(536,139104932872306),(539,788217905921794182),(540,16644776088),(541,2515318406800537372743199611224130),(543,101167351881842),(544,10537345171),(547,36271648864101102483046434),(557,63779392643122),(559,76469022621574281231269920),(560,508942495175229478),(563,85768349900827),(566,16913244361),(571,58035154640940006470066199),(578,105563317084184),(579,194621209362531),(580,194621209395299),(581,124259646742642),(582,95663283626001),(583,1040433780785995891),(587,124259378307186),(590,53331683188765),(591,1121528812595069073),(593,12550815901),(606,76473745564581683512410226),(607,7718240323),(608,12953542801),(610,15772238001),(611,1135039063197065312),(613,864793393505976353),(617,9150670557827942711496),(622,517973337956999210),(623,6862873390397438509088),(625,16376160370),(627,1134992876326314011),(628,1135039063196958762),(631,1117025214175510703),(636,481939041500487727),(637,72539681625894416395173928),(638,6936696433976229380170),(640,7158178974346951868550),(642,136351924822074),(646,129206375235754),(649,106114617442461),(650,1121502421832695961),(652,79171280314417),(654,36574175444400737622622240),(660,463919145969901590),(661,8892380109250009637039),(669,15772164271),(670,136347495669789),(675,8670811983985437507616),(678,1139547610090455154),(680,1135043460707270770),(681,1058473471284674674),(682,1139547061341356147),(683,9187564032779745771696),(684,842274297670066290),(690,9150404801458388541468),(691,136355548889177),(692,8855139765306268057628),(693,13724936103172250681428),(694,517967839056322615),(695,13724936101522781667380),(696,5906292803),(697,846779546565165170),(698,1139547610761625714),(699,138555109695602),(701,508942495779127313),(703,1139547610493157490),(708,8892123343588780810296),(709,136905372786914),(710,20771215883096574528309364107185029154),(716,8855491097755457732662),(722,8338874179505261527154),(723,16980074635),(729,15704358979),(732,6567603902872358977562),(737,1040432681274695833),(738,14351864145614343323654),(739,1058449279075934322),(740,1139547609687883890),(742,1747451634491129890),(743,14942159955973048975366),(744,1139547609419415666),(745,1842027226665910306),(746,9187518983037966016687),(747,3186959),(748,105563317993505),(749,124256760512626),(750,9335174026812368273522),(754,1035891142120103958),(755,129207784398986),(756,7718191139),(758,517972787932618802),(760,124255217016946),(761,3187043),(762,842274847426224303),(763,3186983),(764,126456722677824),(765,3350823),(766,102815075868819),(767,1135009371148664928),(768,1139547610694262898),(769,14352080331592878678034),(771,1135043453593067613),(772,1080969470195408960),(773,131951596798041),(774,12550791325),(775,3350845),(776,15705358563),(777,2028448957264014187361744988487686),(778,3187015),(779,14647165200672710262850),(782,15052993570294320398402),(783,107214867447922),(784,12064621030353373036610),(785,1139532215182966941),(786,17115838850115866865010357157721423882),(788,842273747041992818),(789,1134986279256711215),(791,1053968764360048690),(792,14942313105852063088706),(793,1117019713463271574),(794,124804368777350),(795,1035908187906162790),(798,1139543212648317132),(801,1116998272919207993),(803,139104932823154),(804,74962256289195867029110840),(805,1135035757280067610),(806,1080944184179867760),(810,702641815480746012),(811,1116979029653635192),(812,1053922586415644778),(814,1139547610090733682),(815,1139547610493419634),(816,1117024657037000736),(821,1040427732331274355),(825,134155587002482),(829,8560154041395446489175),(847,1058472919313989746),(851,106115422896288),(855,15705284811),(856,657604719695413264),(864,106663165255814),(878,72542633375168783830089760),(881,98410049232934),(882,1053968764360220768),(883,1121520566325100658),(885,936844940499198097),(886,138544975421518),(887,5608458770086332391440),(888,1135009371148263485),(889,9335174029561080512725),(890,16617317561422626556905373725637033990),(891,112434676557185976996888658),(893,63779392569394),(894,5111682249120320147912387436486688),(901,517970587835555862),(907,1058472368484507787),(914,105562780581921),(947,76171476905408513859387414),(948,1116994972639232082),(960,58035302232942731535777848),(966,436897547668365329),(968,83569393803297),(975,837755298503933984),(981,1080966171056357408),(999,1053921484755968033),(1001,1053947876122378273),(1002,508960089509019718),(1003,1117024657036886086),(1005,1117019159009239136),(1007,544999334170386520),(1008,8855473062466563088465),(1014,12953452701),(1016,828762948495417479),(1017,508942495779250208),(1018,1080949679992873053),(1021,128649303654426),(1022,544988887064903712),(1026,562985691509096496),(1027,563012083009732687),(1029,16174669994),(1030,16175161519),(1031,16980541611),(1034,1053928081154867259),(1035,87971467542667),(1036,1134987379708313724),(1037,864771402066083904),(1038,80273610948704),(1039,837749804301860922),(1040,8486367013419199496214),(1041,1085494517279613073),(1042,139102986444960),(1049,136351656386614),(1050,1116998272918749241),(1051,1121496924475826326),(1053,14315123807345938333762),(1054,508942496047759407),(1056,8855301932277457191000),(1057,1134992873239355453),(1060,127005875372207),(1063,1121524407836917846),(1066,1044962120432017583),(1069,6493974576208073072775),(1071,94015425626191),(1072,15503745190),(1073,36574249303445074409611343),(1074,103366643802266),(1075,80273610948686),(1076,8854874052928723345440),(1077,1062978719508152458),(1079,132505715417264),(1080,788223397640732704),(1081,7545932871587363591546438876299346),(1082,16912711773),(1083,72845455022299458979495961),(1084,9335169500118231785624),(1085,292764765259038737),(1086,132502963200105),(1087,11812552857),(1092,84122707042331),(1093,544998782736703544),(1095,3732396697470908235473500488482951),(1096,96768768417927),(1099,139101174431901),(1101,463924642386993199),(1104,544971292731113504),(1106,74962256289176073404088348),(1107,12953542831),(1108,1080916691489529873),(1109,702628066148712473),(1110,139102985822269),(1111,1139544862318485724),(1115,1548463),(1118,702640713217277984),(1119,869283245278765084),(1120,127005875372078),(1122,132506923434129),(1126,128100017651782),(1127,75263491412736369298186390),(1128,8523219982912391184416),(1131,8523413684425008275478),(1132,563012083009683516),(1133,8707705472689995227281),(1135,7084252354570109820987),(1136,121510599155912),(1139,1103445136463323191),(1141,4612231017210057261081),(1143,136905372786896),(1144,436896998114123801),(1145,58035302214913487538683952),(1150,544988887400505424),(1152,9187577528178417647654),(1154,106115422830746),(1158,10738647067),(1161,1012659133566734209357168435218),(1164,68725986967626),(1165,63228093325338),(1166,247613398214211335395356065798),(1170,4243192534800615694363),(1173,1121528813870252208),(1175,563016480385065040),(1176,247614305056154502556540813318),(1177,864774697312247872),(1178,544988887064920134),(1179,58830449401898),(1181,8523269556600267137170),(1182,86322065752150),(1183,132498466873425),(1184,58639802162356030840946826),(1185,7084346957653296545808),(1188,544997684231815238),(1190,508963939007717424),(1191,436896997308817433),(1192,84672664223889),(1193,1098976172056436819),(1198,1121530463808970968),(1199,1121528814205984976),(1200,68725987016736),(1202,53332219789341),(1205,121502545149984),(1207,8560036900521772703815),(1208,63227757674522),(1211,544983387359035417),(1212,436899747295928345),(1213,1121530462130856089),(1215,544988887400439881),(1217,14832722058),(1219,463919145969926223),(1220,16980541660),(1224,136905372786883),(1225,129758144053323),(1226,7084369463005371957271),(1227,517946396431958042),(1228,508960090381549647),(1233,122408203798455938494070850),(1236,127558852821192),(1238,563012082338562127),(1240,544992186337779753),(1241,4464621029227030569039),(1245,7084387479603508609056),(1246,481941790816600143),(1247,4169428084752130891850),(1250,436884901674221593),(1251,9187523502581048852632),(1257,58830046773327),(1261,12550815898),(1264,463924643528040486),(1266,103366643826845),(1269,16617114724944771795730637837180223498),(1273,139103993299101),(1279,97311141625888),(1288,20771621605574722358532351492748804162),(1291,2028456387322359833842423351623686),(1298,132504104689824),(1300,16617114724944771758841647242074578950),(1301,14351864154961266040838),(1305,562985691509030944),(1306,468430992672743503),(1307,3837386685927263756335),(1312,14905419600110645731362),(1314,110016824881923523581935690),(1319,1139544862318485597),(1320,563013732679901276),(1325,1085494517279621265),(1326,132505111371936),(1327,106115489988765),(1330,98414009008210),(1331,48384350740487),(1332,14351864145614947368966),(1336,76473450479729091858415686),(1343,114905475383328),(1347,129205569806490),(1354,13282196222757367775281),(1355,101709188136992),(1369,1121515617918664857),(1374,562985691509096480),(1375,517970587902730319),(1376,103908211359776),(1378,139103993299131),(1387,63227824889878),(1389,63227824889926),(1393,139104597016753),(1401,50583038287901),(1402,128100688592944),(1404,819741454247182390),(1405,1116992773347090489),(1406,1058448728716075162),(1408,11812593707),(1411,563000535318700064),(1412,117269494144196338226946082),(1415,292766414929133593),(1416,122105197422654854925770786),(1421,132502896590993),(1423,14564352146),(1424,1433766),(1425,132502896558225),(1426,129207784259722),(1436,1117025214578606255),(1443,292766414593564689),(1444,544971293066715168),(1447,15772434634),(1451,522480784532529207),(1452,129204025663563),(1454,517946396499173414),(1455,4169256924873861890073),(1457,132504104689848),(1461,9298023757610289201184),(1465,873799495061913738),(1466,1035927976296177703),(1469,16980222109),(1470,100615380688935),(1491,824256600088977543),(1493,16174669990),(1496,12550791322),(1497,127008760971398),(1504,1139547061341700271),(1507,85221144526906),(1510,102265051127866),(1514,58829241442374),(1516,100616052621465),(1518,247614305056168015007240699910),(1519,127005338452103),(1520,1058470169796796554),(1521,127005405601927),(1529,15906234534),(1530,544997684567400496),(1534,1121528814205984944),(1535,436896997979717657),(1536,58830046748698),(1538,486447590205251631),(1541,517972787932479526),(1543,10201538649),(1546,16644243545),(1547,16175136943),(1548,1135035757279961163),(1549,83569393999950),(1550,1053925882802675799),(1552,1121528813870317752),(1555,15772025007),(1558,127555698098265),(1560,84122774093878),(1565,436884901942657053),(1566,129758144512204),(1572,517972787999858726),(1574,1134986279256858705),(1575,702640713217220636),(1576,75264635363083714307678358),(1579,14027415690),(1581,1135033558256771143),(1586,1117024664487215270),(1588,792729752423284875),(1589,79172421288017),(1593,1121530463808970936),(1594,7158160955549590634634),(1601,16174768303),(1606,139104127246514),(1609,544999334170386488),(1611,102815746990234),(1617,136903225057464),(1630,7181434955),(1634,1035927981665935494),(1637,139104932995265),(1638,9187582063123052830896),(1640,702641815480746077),(1643,12550791313),(1646,9664462895),(1647,508942496047685664),(1650,129207784300714),(1662,87971266240647),(1663,123617277192009961460531234),(1664,14942159969718018203654),(1666,130304745889946),(1669,837770698042949747),(1674,15906332826),(1677,132504104468637),(1680,68725986951200),(1682,1121528813869990059),(1684,1049465722005479594),(1685,508963937799643153),(1690,436899746691678225),(1691,401447),(1692,720660606466015270),(1693,91812912316438),(1694,6457126125706261487666),(1704,11745443985),(1706,53331817357341),(1708,3800470679781707800623),(1709,53331616178208),(1711,292766964819165209),(1712,139102986404017),(1717,66498926925102680015872140),(1721,136905372786877),(1722,8121000024),(1725,1121528814138876080),(1730,75259875414005870571700246),(1736,139104597401793),(1740,128102769434758),(1746,7084234324780115484736),(1748,1121530462466408600),(1749,68727262158908),(1757,508960090113040416),(1759,1080943081916399648),(1760,436892596711956497),(1761,139104395952315),(1768,1134986277444886544),(1771,8634098644228005576842),(1784,139104395952285),(1787,1139543212648169617),(1802,132506923630737),(1821,1139527267380641949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb419d8af50419 0x83624d88670026 0x60410680fb1a71 0x6c0ef844102ce) (w 0x83611681e102b2 0x8be00d81591a79 0x77c10681810d61 0x6c11780fb01f2)) (q (w 0x840f1821e841b 0xb4015801b0b86 0x7c09a822d0182 0x87e1d6847e83c7) (w 0x219c40d84190282 0x34e407d86570d62 0x77c22081670302 0x6c10a81e3041a))) (q (q (w 0x3040168021003e 0x2b5a0f1c22d02b2 0x2bc2d0420d9066 0x2be4095809f041a) (w 0x8400f81df0302 0x170c02d8159005a 0x2be060802b0036 0x1c0c0578c3b0d51)) (q (w 0x6c2e1801f03c6 0x8b40f080c10056 0x1b2c0f0820e815f 0x50439183ad0e02) (w 0x1c8a0f1c71d0cca 0x1c7433281411a6a 0x1cd416f8d60841b 0x78c106844f08aa)))) (q (q (q (w 0x170c010822d015e 0xb400f802b0036 0x6cc00940af8182 0x6dc05741b390c2) (w 0x18d410a81d2815f 0x841e681a51862 0x2c404f80c1005a 0x24ea0f1c01b016a)) (q (w 0x2d40d981e30e42 0x304016801b0162 0x3944488d988367 0xc42d08159015e) (w 0x304015801b0b86 0x6d420c876883c7 0xcec6348013012e 0x2bc07080e51b32))) (q (q (w 0x6c00f849b02b2 0xb401083cd0056 0x6cc0f181970182 0x53401780e483c7) (w 0x6c0c081dd015e 0x207a106c0c10056 0x8b657c820f932e 0x3a40228085020e)) (q (w 0x65c0a6895101c2 0x4d445e81b4810b 0x366419d8013012e 0x78c07080e518d2) (w 0x6c24d8159015e 0x304016801f0056 0x2140d9820d032e 0x6c2e1802d041a))))) (q (q (q (q (w 0x2160d980c10056 0x3e44cb8bcd0891 0xf340748045041e 0x132c3cf4045832e) (w 0x25440ac812a812f 0x6cc0168021008a 0x6c2e1808500b6 0x2ba022c0c10056)) (q (w 0x6040ee808583ee 0x1ada022c01b008a 0x1cfc393870d0396 0x76a070c467015f) (w 0x11600d8045010a 0x2160788d55015d 0x21604285690d65 0x10d44c8838f064d))) (q (q (w 0xf6422b819c815f 0x5c1e6808501c2 0x1c9c1e987aa810b 0x2ffa042c08501c3) (w 0xf346aa8681189e 0x32e00b85d90196 0x5c60a84c90cf5 0x19941d684de81cb)) (q (w 0x39406587230e4e 0x32e00b85d9010a 0x15ea068c5d901a1 0x1cfc386867104ce) (w 0x344072841b0c16 0x176400b80cb00ea 0x111a065c045003e 0x149417982f1046e)))) (q (q (q (w 0x33c04c83bc81a3 0x1dda04cc4c91256 0x97c61640f19836 0x7c469582f30966) (w 0x5660268420820f 0x41c0cec6ef0ce1 0x305404c860b01e2 0x1d9a0d9c1590bb2)) (q (w 0x2dcc12d85a7013e 0x7c02285d910c2 0x72e09489da836b 0x334448d41e38c66) (w 0x95409580e9020a 0x6d40c181e30442 0xa4400f804502b6 0x2d1a0adc01f008a))) (q (q (w 0x19c435b872703ce 0x2124181815b117a 0x32c0d981590bb2 0x31a0adc01f008a) (w 0x7c406882f30656 0x1ddc34a86710f3a 0x26445e81af0daa 0x126c0d9815b0b06)) (q (w 0x32c0ac80450bb2 0x37043ba40cb803e 0x32c35a87870cde 0x32e00f80450bb2) (w 0x19bc3ba88490919 0x19c414c87a081a3 0x113c6f8811082b7 0x176423f847b035e)))))) (q (q (q (q (q (w 0x4440ad86948223 0x3372088c1590bb2 0x4420adc1af08fe 0x6cc2ec815b0132) (w 0x7c02280d11182 0x41c34540998196 0x3c40ce841b0706 0x32e00b85d901ca)) (q (w 0x198a068c21f0cb5 0x5c068878d011a 0x1142ec80cb02a2 0x32e00f8099002e) (w 0x1a5400b808d0e19 0x394083860a81a3 0x1cfc3bb867101a2 0x7c02285d90196))) (q (q (w 0x24ac0d740998132 0x11fc06840cb8742 0x32c207801f0bb2 0x32e02280990872) (w 0x21bc49580cf015d 0x21240ad8302815f 0x7c2ec80cb015e 0x11404c8439081e)) (q (w 0xfac310816a8133 0xedc1d98451097e 0x2be23f847b075a 0x2bc336839b15b5) (w 0x33742ec849b08fe 0x21ec02689c6815f 0x67461084c904be 0xa04057840f182a)))) (q (q (q (w 0x1142ec81cd0412 0x24ca026c099003e 0x2be2ec819d020e 0x840bf85f500a1) (w 0x7e430580af002e 0x11400f8c1501e2 0x2be02683030132 0x17643c388690ee9)) (q (w 0x32e00f80af008a 0xbcc0bf896f018d 0x1cfc34a80d10966 0x33e2ec8dbb0a4a) (w 0x1dda068c47f0f39 0x32c06880cf08fe 0x7c02285d9035e 0x134181809903c2))) (q (q (w 0x13418181f9015e 0x13c042404d8132 0x2660fb804c810b 0x212057c0bb01c1) (w 0x3e4116408599ae 0x4ac63480e901fa 0x32e0ed81970292 0x30543218b5d012d)) (q (w 0x34669281da819f 0x305406780e7012d 0x2f8c06581dd02ce 0x7c022804d0132) (w 0x32c04280d119ae 0x11400f809917c6 0x106c0d64085809a 0x2f8c21b40978d0e))))) (q (q (q (q (w 0x11404281270132 0x25c3864085809a 0x3dc17180e2812f 0x942cf847700ba) (w 0x2d5c240855b03a6 0xc0c12f83cd0ada 0x2bc00b8097042a 0x17600f8045010a)) (q (w 0x11dc4ca87f301ed 0x337c07b40998496 0x12040e98477132a 0x1741e6856d056a) (w 0xc0c05782150132 0x5c00f8085012e 0x23c439f405d808a 0x2be1338099879a))) (q (q (w 0xad4074844f0239 0x25c4222812d009e 0x182c48e8b5f107a 0x2b5c078841f082a) (w 0x92c10b8161079a 0x25c053824d02de 0x1d40578099002e 0x1141f5809700ba)) (q (w 0x7c0428303002e 0x5c33d8ad680bb 0x2162648017014e 0xb434488e718e5) (w 0x5c02280850056 0x271a042c05d003e 0x174264808500b6 0xee202dc01f008a)))) (q (q (q (w 0x1c3438c805d92d6 0x2b5a042c7030226 0x21604280a7182a 0x1a24350845f0371) (w 0x1a4434186970d0e 0x5c01684850d16 0x16c0ea8643182a 0x7540428045003e)) (q (w 0x7c00b805b182a 0x4fc02e405b808a 0x155202ec7770f06 0x12aa042c2ef056a) (w 0x156c25988af04a6 0x4fc3d085910b26 0x222c50b4085810a 0x11ec22286d50f42))) (q (q (w 0xca4042844f0022 0x2b5c56d80a50146 0xee43304085879a 0x20f44568590812f) (w 0x25c09f879d0f42 0x11ec3f9879c812f 0x21404b844f0022 0xe6c23f408580ba)) (q (w 0x9ec3d08adb027e 0x30541f5805d010a 0x25e30387a0810b 0x4fc3f98a7f0df9) (w 0x26613d88eb0f46 0x2643d0809712f1 0x1e3a042cc15010a 0x1dd43c98dbb07aa))))))) (q (q (q (q (q (q (w 0x3054042878701de 0x25e1028532810b 0x1e3c42780998742 0x2be0778dbb08fe) (w 0x32e1d088ef0509 0xce421e836510e5 0x1854065847d1a42 0xc6441d864f0be6)) (q (w 0x356c0578429084a 0x1e243a985830936 0x2be3ba80ef0f0e 0x6ac285886b1589) (w 0x212067c0210b4e 0x13402d8159015e 0x1f1a057c01f008a 0x15146dd855b0112))) (q (q (w 0x96430a820b066e 0x11441a0809f1076 0x2b6c56b84bf08a6 0x4fc23d847f12c2) (w 0x3461e6849b0836 0xabc40e82d50201 0x11844ed81970442 0x344149879d178e)) (q (w 0x1440b3818307d6 0x16c0ac80850236 0x386057801f008a 0x2492072c2050435) (w 0xd7427589710902 0x65c1e684c50386 0x38c02a81c881cf 0x36a44c48b250106)))) (q (q (q (w 0x15142a4855b0902 0x27c064810c81ef 0xa5412c88d1107a 0x1e6c07380f70416) (w 0x1c9c23081970336 0x3941f580d10f3a 0xf340708d0b02ce 0x564022804d010a)) (q (w 0x346057801f00b6 0x1e8c28580110b81 0x1fcc41e88f3056a 0x3866bd879d03d2) (w 0x66c3ce816708c1 0x94c3cd858b1766 0x114247872701c2 0x38600f805b02b2))) (q (q (w 0x15c4ed82210231 0x4b402782b501fa 0x46c3ce87f3107a 0x564026804501c2) (w 0x13f2070c01f00b6 0xad40a48057123a 0x1fd41d380a50146 0x11fc56b82ef08a2)) (q (w 0x1dfc36d87a908f6 0x4fc3f9841b079a 0x39c52d81b081cf 0x13404280af01c2) (w 0x7c02d8159008a 0x1e6a042c0d104be 0x13f41ae8cbd09da 0x39c179812d009e))))) (q (q (q (q (w 0x6fc0db81c30382 0x97c04281e1040a 0x16c0ac83cd01a2 0x2bc00f8045009a) (w 0x1340bf866a810b 0x37c434e404d80b6 0x25846dd844f0d46 0x15e471d405b88f6)) (q (w 0x30b42cf80a1099a 0x16c2078c150196 0x1a44347869303de 0xac01684850d2a) (w 0x11400f8303010a 0xd94433401f809a 0x3a408189710cb2 0x1bc446f874c8057))) (q (q (w 0x9a420c851c805b 0x13617587cc808b 0xb601686f10e39 0x2b4118829b0c05) (w 0x1114126824f00fe 0x236a02dc4e1089a 0xf141a2408583ee 0x29c125820b0812)) (q (w 0x215460283028143 0x12041a780a10e1a 0x1e1c32e83270d2a 0x97c20783f31566) (w 0x9f43ac857f0b36 0x15d41c984f10f36 0x188c40a40a18b92 0x1c9c3ac80a1099a)))) (q (q (q (w 0x2052050c5c9089e 0x191c16f80af889e 0xed2065c2930142 0xa4c06580d18c22) (w 0x2ac20540cb84fa 0x11242258bdd072e 0x2ff2070c475074e 0xa3c5b140e78406)) (q (w 0x13840cd871f0036 0x160c11f830b060e 0x229c37440f7839a 0x49451240f781ee) (w 0x1db407381bd120a 0x66c27040e781ee 0x1c7c18583070606 0xc1c58084e081ef))) (q (q (w 0x3dc0fe81078616 0x257c3b640e781ce 0xe8403484f11142 0xc1c182839f0b66) (w 0x19a4073873709ae 0x3de08381e103fe 0x6c3ab89c50d19 0xc2c18384e103a2)) (q (w 0x39c07b83030e6e 0xaec5a440e78e9e 0x12448c877081ef 0xc2418381d70eae) (w 0x39e00f80e70ec2 0xc14406889b0dd1 0x41e073875d0616 0x12841cf893f09b5)))))) (q (q (q (q (q (w 0x1d741858307060a 0x1d3c083876101ce 0xc1c48c875681cf 0xc1449a41078612) (w 0x1f543ab410d8612 0x1d9418383050e9e 0x25ec34640e781ce 0x39c382840f0836)) (q (w 0xe94086876d04fa 0x1d4c08387710eae 0x1b3c3ad8317060a 0x618a80030002) (w 0x1d4a001c14717b1 0x299441b41078ae2 0x106c3b6868d016e 0xc2418581070832))) (q (q (w 0x43a980e70e0a 0x115413f40018eae 0x39e23f847b0dda 0x158407f410789d2) (w 0x1e8a07fc5930b22 0x11fc36e873f0576 0x22a4338410d8456 0x6bc086847f0e7e)) (q (w 0x44624b865c821b 0x4663cc85290eed 0x2af208dc7f30605 0x36ec3c2411d84ce) (w 0x1f1407b872e824f 0x3de3e387470e2a 0x17120a8c9651149 0x2c24000806300c2)))) (q (q (q (w 0x7c55f87b280c3 0xfd42e940638efe 0x116a0adc00106aa 0x264a0b0c233047a) (w 0x14320b5c1a70a16 0x12f4308835911c2 0x19cc2bf85d1101e 0x96a0b7c27d0c8e)) (q (w 0x28ac05640338066 0x1b5c3db844d1b0a 0xcc420187110f4a 0xd942388bd5137a) (w 0xf3420b841913a6 0x69c59241838002 0x1ec40d5c7170337 0x24720d8c01f0666))) (q (q (w 0x2ac1f5833d0bd2 0x6c4197840d0152 0x60c1e68411082e 0x1c4a0d8c017003e) (w 0xccc0c181b10356 0x5da0d5c017003e 0x12e40ae801d1452 0x122425084a7031e)) (q (w 0x18c42fd86390c7e 0xd7c1b2832f0c3a 0x124c25041778002 0x103419e8177092a) (w 0xcbc20884170832 0x5de0d58017039a 0x120425381670581 0x1c5c0cd8017065e))))) (q (q (q (q (w 0xe842ab418f8936 0x240c48b208337 0x126c30881a30b4a 0x2f5469087c08313) (w 0x76c0fc81f7035e 0x18441ab80270312 0x5c197849b031e 0x63e0fc84ee8313)) (q (w 0x126c3df83650fae 0x18920d8c017065e 0x93c11b80f5031a 0x65c14e82a30496) (w 0xa9c59285050416 0x6120c6c00102ae 0xf43ea8d5b032a 0x12842538175123a))) (q (q (w 0x6c438b818d0902 0x1c643a587ad0dbe 0xf141e784010312 0x106424d832f02ee) (w 0x6ac00b8411082e 0x7b40bc403d8002 0xe4243806500b6 0x100c2f985d70bee)) (q (w 0x113423980ad0662 0x1eb420b89d3067a 0x420c87bf06ca 0x2c6c243885e80b7) (w 0xeb4318867d0c72 0xffc5ea87d70746 0x7143df836500b6 0x1c643db874b0f5a)))) (q (q (q (w 0x104420b8419039a 0x401e81ab002e 0x24c412f801880b7 0x6bc1c180390062) (w 0xe8c23888ef0896 0x103c3ea839f0742 0x5c1ff8401082e 0xeac47787ba8033)) (q (w 0x133431140318742 0x1af4032c65f0c8e 0xc423e849d004e 0x5de1b2843d0ec6) (w 0x23bc3d480190b31 0x5dc3ea839f0742 0x5c1ff840f02be 0x1714079873482ef))) (q (q (w 0x1ebc01c80ad1762 0x113c19880e90c8e 0x274c48c833d089a 0x5e6000841706ca) (w 0x62622786470471 0x62423e8065004d 0x1d8c018849d0d7a 0x103c0bb815f02f2)) (q (w 0x640bc4031802e 0x1d14366870306ca 0x16c00b80310e82 0x7e42ab40198356) (w 0x2f543ea83a10f66 0x5e41e283ff0dce 0x1b5c3d8861106ca 0xf400b80190ebe)))))))) (q (q (q (q (q (q (q (w 0xe5200cc1ab00b6 0x34843dc403183ae 0x15d433a87e10282 0x20340df81c303ee) (w 0x640188743184e 0x660d5803d00b6 0x1314635835d073d 0x1e641978c2703ee)) (q (w 0x1e7201ec0170062 0x14c202dc03d101a 0x1960fc880b037a 0xed40cb827d09d1) (w 0x6bc0fb8cd703b6 0x26f41d0861100ca 0x5de00b879b0f32 0x2ff20bccd290b35))) (q (q (w 0x5e413e84c703f2 0x136c49b84f1032e 0x5e63cd83650902 0xebc0c4cd510ce1) (w 0x13a43ce84c7032e 0x5dc0bc84310b16 0x6ba02dc73f00b6 0x10045ea844d1112)) (q (w 0x59c126809f0806 0x5de1b28c1518ca 0x163c105855b00f9 0x26a40b384b30492) (w 0xbca03ec8231646 0x1a65ea806900d6 0x1a4194840311ad 0x1e840bb807d0ce2)))) (q (q (q (w 0xa6c0d0406b8f36 0x92c226807f007e 0x4198840307fe 0xfc0348188807f) (w 0xd940e68937032e 0x2fd42b3403f8f36 0x1f60ed8b1b03c2 0xbb203fc19709b2)) (q (w 0x146c64985d3047a 0x185c31383bb04da 0x1fc0f5837d0c3a 0xcbc4de80690ce2) (w 0xfc240806b0f32 0x10743cb86d50f36 0xfe00087a10826 0x30f431c83731345))) (q (q (w 0x426b84810912 0xe2c0fb807280d3 0x1ae0a68385187a 0x1ce3cc89490f41) (w 0x25240b38b230acd 0x75c3cc832f094e 0x5c3cb806900d6 0x1e62034cc150f42)) (q (w 0x1e840eb84e500fa 0x8a42ed406b89e2 0x305416286b70882 0x1b8c2ed407d8a0a) (w 0x2c940ef800d02ce 0x1ac0ab807d032e 0x5c386803f00d2 0x18f440282ea801b))))) (q (q (q (q (w 0xe240ed856703c2 0x1e8403e8197075e 0x55c282800d0ce2 0x13c400b870d007e) (w 0x13ac0cb807c80d3 0x1c3401f815700d2 0x134c2b34069802e 0x315c1b8832100e6)) (q (w 0x1ac0d384ec80d7 0x1632035c799065e 0x16142d685af06ee 0x1ce00084a11362) (w 0x140c2b381f117e9 0x1ac2788073009a 0x75c38b8799065e 0x3433880690902))) (q (q (w 0x20d420e8413007e 0x1cfc207805b0f42 0x6438687970daa 0xddc309400d802e) (w 0x2474222844d0072 0x41e6841d0826 0x1134534862c8073 0xfe000891d085e)) (q (w 0xbb42e281610b99 0x9140b68d3706ce 0xd2c1a384a5073e 0x2ac05487970daa) (w 0xf343cc832f081a 0x2bf4393405b8002 0x2d5c074879b0416 0xf8c48d89d308b6)))) (q (q (q (w 0xe402d803f07c2 0x103405380a90156 0xf3400f8799065e 0x1cfc36a8797001a) (w 0x3600b80190e1a 0x1cfc1338b750499 0x5c3868695014e 0x33fc2ba87a28033)) (q (w 0x89c27882ed056a 0x934292852102d2 0x12cc264879d03d2 0x105400c801f138e) (w 0x1e5c34a8267014e 0x103c386873f0daa 0x6c60a80170606 0x253200cc001001a))) (q (q (w 0x28dc123403983d2 0x12cc01c83830992 0x5c20d8687182a 0x6420d868b138e) (w 0x34181801b182a 0x2f82006c017081e 0x1c8c3be8019817e 0x1bec2a082150906)) (q (w 0xf3400f83330ef6 0x219201cc0170e12 0x210c15d872301fa 0x16c402dc785056a) (w 0x197c034c7850dda 0x1cec2cd855b0072 0x1cea035c01b0eee 0x1842039c77700d2)))))) (q (q (q (q (q (w 0x1acc3008623099a 0x1dfc1bc872307b6 0x1cc32380070ce6 0x1b443bc87510b2e) (w 0x438487770e76 0x1cc2e8806880e7 0x1ac00d87770e76 0x1ce08a8c2680d3)) (q (w 0x16c039802705dd 0xb7c11d405b8eee 0x1acc39281e109e2 0xf6c23e85250a3e) (w 0xde418c87230762 0x113c339877f0c9e 0x191c003880f0ad6 0x167c12f805b0b46))) (q (q (w 0x1b443bc80690ab6 0x6c38487770e76 0x43c1806b0966 0x76c0df8ae280b7) (w 0x5d437a4069901e 0x18bc6248363042e 0xd740208b4f0efa 0x1e1437689191236)) (q (w 0x1b443bc859700d2 0x1e0c078801b0e12 0xf3425987770832 0x7c3bd8333002e) (w 0x156c01c40418002 0x1ac02d80410b3e 0x106420b84110f06 0x3407887770036)))) (q (q (q (w 0x302a006c017081e 0x1bcc32e403983e6 0x58c4f086d68083 0x1abc08f405b82ba) (w 0x51c07d88b70096 0x12e00d81a500aa 0xec452884991421 0xd1c477860b09e6)) (q (w 0xe646078c150742 0x5643c8847b08fa 0x15600084550242 0xf4c20d83ed0d15) (w 0x4843088093039e 0x16e2034cc15081e 0x171c4ed82b501d2 0xfb41e9806b8446))) (q (q (w 0x1ce60a840f08aa 0x1cf203ec2470f15 0x48403480731b4a 0x78443f406988aa) (w 0xa7c0cb824305da 0x29a4056407f8542 0xf344e987a50dae 0xcac1b28a6712e2)) (q (w 0x43c587b115b6 0x2b4201833c815b 0xd944b883cd00f2 0x1e63d8878b0f32) (w 0x2b5c0c1800300f9 0x1e6422b86bb00f2 0xf344e9897101d2 0x1ec43bd83650f16))))) (q (q (q (q (w 0x1aec38b81528007 0x1a6407484570036 0xc4788971088a 0x1e2c1e687110ebe) (w 0x105c208826280f3 0x103420380ab0152 0xf343888079073a 0x44f540798f16)) (q (w 0xbbc0c8821c8153 0x2c3c0ad40ab85e2 0x1e3c3058062815b 0x3c61b28a44817f) (w 0x185a08ac0010b9d 0x4318411f8002 0x55e000883a82a7 0x17120aec0010c39))) (q (q (w 0x448941638002 0x5b6000843a82d3 0xf6a0bac0011a01 0x41aa41778002) (w 0x16000800482f3 0x102000c0010701 0x10630880270222 0x2762c8809d0495)) (q (w 0xc2088c12102b1 0x58c0ab4031803e 0x5660be8b2082af 0x1dcc373849f0c55) (w 0x15cc17a41638f0a 0x18442708d73032e 0x1e1460c81630902 0x58e0ac83030f82)))) (q (q (q (w 0x103425280c50309 0x97c35184b3130e 0x25ec2cd87b918b6 0xc9418783e9030e) (w 0x58c1e283d7163e 0x1e1400481210e9a 0x2b042e341638f2a 0x9620bec1210e9a)) (q (w 0x22e11185590116 0x60e11181cb04b1 0x40c0948dd707b9 0x97c4ed817d020a) (w 0x5f611180930306 0x3f436281390f45 0x4843a6817d0506 0x60e006847e82fb))) (q (q (w 0x49a0c2c1410f45 0xda40cf4127801a 0x81c1478300830f 0x1a7423c83ad0cb6) (w 0x1154242812d1332 0x417841898d46 0x6fc1574001858e 0x4bc2de418d836e)) (q (w 0x4be0bf8bf3101e 0x19fa0c8c55b1b55 0x1e620c2c74d030a 0x5063a186750282) (w 0x19620cac3ef0035 0x3f467e81950bfa 0x2c40258658832b 0x3e432c419f92a2))))))) (q (q (q (q (q (q (w 0xf5a07cc19f01f6 0x1ec455f85a501be 0x3459081810c22 0xbc3be801b02b2) (w 0x65407c8009016a 0x1f4c3e781390d7a 0x26077812d0e8a 0x2902017c58908fd)) (q (w 0xa1434a40b582a6 0x11f434a40df8a2e 0x37c227801101f3 0x1212008cc1504fa) (w 0x147a07dc12d104a 0x15042418523152a 0x18fc60e85c109e2 0x1a040a989f305be))) (q (q (w 0xf3407c845708a6 0x105c2088697181e 0x9f406f86930d2a 0x4407d855b182a) (w 0x3e2008c6950246 0x9f406b8485089e 0x15e424f819d075a 0x305404a86930d1e)) (q (w 0x11a04ac695081e 0x2542e081bf199a 0x182c00385110d0e 0x1a540918c150022) (w 0x129400e870a800f 0x1a4403e891d065e 0x1a0c34b80f3003e 0x246c34a84170822)))) (q (q (q (w 0x34142de40118d26 0x111400883d305aa 0x1a54091891b01d2 0x3054003859b0966) (w 0x113c34983cd081e 0x1a5409180071312 0x4bc08d860a8023 0x1a54091825f12ba)) (q (w 0x103c60a80070b3e 0x11e090868b090a 0x1a440238a3500f9 0x12042cd84b30d26) (w 0x1c4c480110ce6 0x305420786950246 0x346658284808f 0x1c4c4844f08fa))) (q (q (w 0x11c60a86950246 0xb6c15982fe800f 0x2560968485008f 0xde406bc1bd0ae5) (w 0x37e33982d50b7a 0x48c0088095000d 0xe62003cc150d2a 0x1a4419989d3169e)) (q (w 0x1a2c1f683d300ea 0x30542078121090a 0x11541e6891906ba 0x4634980070d2a) (w 0x1a4403e81f50e15 0x10443418697003e 0x1a1c3498695082e 0x1c34a89190022))))) (q (q (q (q (w 0x1402008c693079a 0x15403440758202 0x1a54090868b00e6 0x1fb2034c011000e) (w 0x8446908681011e 0x1c34a8069001a 0x130432d40738022 0x1a40068d21075a)) (q (w 0x1a54348807307a6 0x2040ce4069800e 0x4b434982cf0a26 0x1ce03484850d22) (w 0x79410884c107a5 0x1a54003807307b2 0x1e03484850022 0xf62000c00107b1))) (q (q (w 0x65c07881550586 0x47c24180db0c8a 0x33c6ad807d0732 0x10a40918775003e) (w 0x106c3c48021084a 0x24f40004011800e 0x8403a89db01d2 0x1cf43c486d30eaa)) (q (w 0x62d180170242 0xa140ad83f10605 0x348458380010eea 0x1b4c010801108aa) (w 0x5c090873d0f12 0x6003841b182a 0x111407a837702ad 0x28c052891d12e2)))) (q (q (q (w 0x7c03e832f0e16 0x107c3cb86d50eee 0x1e1c1e68007082a 0x8cc00240118002) (w 0x36c2f682ef0076 0x307406380a3014a 0xccc2f3832f0e16 0x1ddc00f85a700fa)) (q (w 0x1cfc11f86d5000e 0x4439387870242 0x58403040058002 0x151c17982ef0606) (w 0x1c2c1cc80c70146 0x7c03e83f7065e 0x1c3cb86d50eee 0x443938787079a))) (q (q (w 0x1cfc00287a30002 0x1f2002c0010242 0x1e1c3bb832f003e 0x29c008c3cd081a) (w 0x1e1c00380050e1a 0x31400840018002 0x407780070836 0x191c13e80de8003)) (q (w 0x375a008c021000b 0x4a408283dd00d6 0x276c04984550206 0x48c01080170446) (w 0x3054003841b0022 0x28430840118002 0xad44dd86010077 0x9f412f867305de)))))) (q (q (q (q (q (w 0x1cfc20786470ba2 0x4460a80010242 0x174c22c815c80c3 0xbbc13b827107da) (w 0x1cfc03087a30576 0x1e5c36a840f0242 0x1c3c38415083e 0x1860088727182a)) (q (w 0x1a613e8d910195 0x52c039c5130431 0x1e8c10886b7059e 0x1c9c030800d00d2) (w 0x18660a80010022 0x1d616a8c8d0ae9 0x3f42ac80d5152d 0x276c03a87a3178e))) (q (q (w 0x4409082230e7e 0x1841498c150002 0x92c10581a880eb 0x29c00680cd04be) (w 0x1c03080750e1a 0x127a030c0110f0e 0x19ca03ac60b07d2 0x9f430082df0076)) (q (w 0x20f403a403b8c8e 0x305420781d90606 0x1c06487590002 0x1e8c15d80610bb2) (w 0x44090873f0e4e 0x10dc448806c80eb 0x20624088cc80db 0x20f43058117093d)))) (q (q (q (w 0x10341e2806d0606 0x78403a807d065e 0xec3d182bb11e6 0x13c39f80570eee) (w 0x1d6420781210bb2 0x324062812d0f0e 0x3054000800700c2 0x1ca01dc0110e4e)) (q (w 0x1e8c10886b7059e 0x1c9c01d800d00d2 0x40088061025a 0x128c0274011982a) (w 0x1a9a01dc1210446 0x44c006824b0416 0x4b400080110076 0x1c03080c9018a))) (q (q (w 0x1e10582d08003 0x9ec28e80ff05e5 0xcac2fc87990f6e 0x4602d8adb157e) (w 0x1e6201dc05d0165 0x17e409f8777157e 0x176000801f15b6 0x174090808d0225)) (q (w 0x9ec22f879480c3 0x1e1c39e896108f6 0x456b40698f26 0x4401d877680e7) (w 0x1a400f8adb0bf2 0x1c22008c0010242 0x29c039403b8262 0x4400b801f0076))))) (q (q (q (q (w 0x18407740118002 0x21da008c0010022 0x37c436140618742 0x11ec3e6844f08ae) (w 0x1d1a034c66112c2 0x1cec1818dbb1782 0x48413d842b0222 0x250c017407380d2)) (q (w 0xc0c3248dbb0f1a 0x62c21581110e76 0x4034812100e6 0x64c01784fa80e7) (w 0x8f41bd83e7074e 0x11fc2c9859103c2 0xbcc177851d08f6 0x1cc5b580b304f6))) (q (q (w 0xbe090800100d2 0xbba030c0610ff9 0x9ec23d85910b52 0x1124052817480d3) (w 0x15bc1e383e70812 0x22a039c23d0576 0x194c03987270522 0xad411e85d302ca)) (q (w 0x164417982ef0326 0x1b5400880010b26 0x1e8413d87870f2e 0xbe090802f0e7e) (w 0x27c09581590d81 0x3bc09680010a52 0x1d0c39d8739009e 0x48421583030222)))) (q (q (q (w 0x154c191834280e7 0x2641cf407583ae 0x261c3ce80a517ba 0x1f6c19785290976) (w 0x1e843cb86d50f32 0x120427c407d8966 0x22e42a84ab0606 0x12040c383751261)) (q (w 0x2f541e2834901d6 0x299c0458329080e 0x156c03e80750f36 0x1b542c985910966) (w 0x1c9c3bb87a10f2e 0x9ec2ec80ef0002 0x484039813f0f42 0xa0a03ac011005e))) (q (q (w 0x13c03a807d81fa 0xbe0088121005e 0x62c030851d0f8d 0x22fc43c406180d2) (w 0x11fc3e6853d0d86 0x43a5896108f6 0x1c6c44b88aa80d3 0x9bc321896108ae)) (q (w 0x80c299407584be 0x8d44bb8703035a 0x22c4b0856e8117 0xd241f381530ca2) (w 0x1d42c985910966 0x11fc1bd83a11aea 0x5c008800108f6 0x2d2034c069005e))))))))) (q (q (q (q (q (q (q (q (w 0x253c1268b0f0682 0x1c643998451014e 0xbcc03087ad0dbe 0x11fc034837b15f6) (w 0xbc00b800108f6 0x14f430782c880eb 0x92c23d81790466 0x1e0c4b080a71abe)) (q (w 0x403087ad0e32 0x2bec03a8293002e 0x272030c069005e 0x9bc0538069867e) (w 0x403087a10e1a 0x18601780170022 0x1a203ac00100d1 0xb3c3a5406984de))) (q (q (w 0x4cc09e867d0d86 0x40348061027e 0x5c08980a70022 0x1d2034c061005e) (w 0x9bc00b80a70022 0x18408980690f42 0x7c34c4011805e 0x1a443498001157e)) (q (w 0x11fc1d08a70805f 0x12040eb8699065e 0x46dd869d0092 0x1a2c00a86950d26) (w 0x3b4008802f0d22 0x1a2c00a86950002 0x356434c40618022 0x203424081d70606)))) (q (q (q (w 0xbc024c69d0092 0x1a1c34980011b76 0x4434a80610242 0x1a02034c0110d22) (w 0x12203ac45710f2 0x401780751332 0x18409086870d26 0x1a409680110d2a)) (q (w 0x2582024c0110d22 0x48400086950312 0x4402486a300c2 0xba024c0110d22) (w 0x12cc04b40618022 0xe9c228865b02da 0x1a741d083a3075a 0x46dd847f08f6))) (q (q (w 0x1a542d180610d42 0x1a44008868b002a 0x44b040158022 0x1a5400880150d46) (w 0x5600884850022 0x1a8c22b88bf00e9 0x1a544b0847f08f6 0x18600880150002)) (q (w 0x3d453380a90749 0xf3c07083a3074e 0x274c47e8689078e 0x1a440c480750136) (w 0x1a1c030812d0d2a 0x12434d80150242 0x1a5c34186930d42 0xf0a008c0010022))))) (q (q (q (q (w 0x23bc0728c211946 0x370c05f40158022 0x11ec6dd8795089e 0x843ba878712c2) (w 0x37dc62d40498002 0x258433a83a100c6 0xc3c6847f1b76 0x456d8abf0f32)) (q (w 0x27cc3be40618092 0x1acc32886f70906 0x1144229845702a6 0x2584196844f0dda) (w 0x1dec1e68adb08f6 0xfac02480610eee 0x7c00885830002 0x15400287948093))) (q (q (w 0x840e7878703ae 0x191a02ac011002e 0x186008800112d6 0x1c9c05082df1029) (w 0x10c422780df03ae 0x1a6008827d0c8e 0x1e7403ac2bb11a1 0x75c049858b0e4e)) (q (w 0x6dc5fe408b8f46 0x1c9c11180d70556 0x546b9825f157a 0x1d4393408f8022) (w 0x256030877680eb 0x226008827d0111 0x36ec1d088ef0f8d 0x2584008806108fe)))) (q (q (q (w 0x2543c240978002 0x2560008961012e 0x1d440384810125 0x22c3cd808f0f3a) (w 0x2543bb80690f46 0x1f1a03ac0110222 0x2792045c961024e 0x1c9c15a80d50416)) (q (w 0x99c08e82ef0496 0x1cfc38687a3014e 0xa2c00a80890116 0x12402a800100ea) (w 0x1ebc056873480ab 0x25843c2817d0dc2 0x1d6000880d0606 0x15c0a482050069))) (q (q (w 0x11fc0b18875189a 0x403a896108f6 0x2dac00080e70022 0xd6024800100c2) (w 0x97c30886010f01 0x191c0b7867301be 0x1d64008800104fa 0x2c440cc811480eb)) (q (w 0xaec5198b0f0156 0x171c16988748113 0x224393806b80d6 0x1b5411f880d0606) (w 0x28ca044c7a30f2e 0x2f54393849f0a32 0x18443cd80930dce 0x1ddc19787590112)))))) (q (q (q (q (q (w 0x2263c387990f46 0x52418181e100d9 0x4340718a3300ae 0x1cfc00087270bfe) (w 0x1842045c0750f46 0x224045809300d6 0x28c0528987078a 0x1e6403a87a30a52)) (q (w 0xd43c3873f0eee 0x15402480110002 0x2260538528806b 0x5c3dc871b0f0a) (w 0xd4000806112c2 0x1c32024c04900aa 0x2263bb87990112 0x5c02a80010092))) (q (q (w 0xfcc6b54035806a 0x15c24f8d7307d2 0x122c1c383268093 0xc3c011405588da) (w 0x4421f859f07f6 0x8c01483fa8047 0x97c41e4023887e 0xaec02a80238046)) (q (w 0x24c0ec80bb0606 0x1e8c08881d701a6 0x1d64024879d00d2 0x4409685d9009e) (w 0x2ec15d88d88053 0x8a02ac7a30222 0x15415d8303089e 0x1e6c03e80bb03b2)))) (q (q (q (w 0x1e8c024879d0052 0x44409f875900d2 0x13c2ec8011025a 0xb7c0124023806a) (w 0x1d32012c01104fa 0x4fc033873b135a 0x1a7c40387d28053 0x10240b38329000e)) (q (w 0x99c125824d0816 0x1e8c39f87770f3a 0xa2c00a80250052 0x13c011811308ee) (w 0xd40778001003e 0xd402e80ee802b 0x385404083848047 0x7a43ce88c50a0e))) (q (q (w 0x23cc0f0806d0606 0x16ba012c7a300d6 0x156c24f82bb098e 0x24c07586e70176) (w 0x261c1e280250c22 0x1e8c19785290186 0x1d43cc87590eee 0x4039813f00ae)) (q (w 0x176400a80ef025a 0x4401a8023009e 0x208409f81188047 0x4011811308ee) (w 0x5600a803501de 0x332c23f8213035d 0x3742011c0110002 0x21d4376878d059e))))) (q (q (q (q (w 0x54011800108f6 0x177416d80a08047 0xc0a012c1210136 0x144c52f802980b2) (w 0x41a01ac14b05b2 0x63454381971a4a 0x112c39380e9120a 0xd435b88750422)) (q (w 0xf3c50b80250f46 0x102c2048331078e 0x1b543cb8777014e 0x400f80230e1a) (w 0x5409080170022 0xd6046803a804b 0x5c00080230111 0x8e01280150242))) (q (q (w 0x12040038d3b0961 0x400f8034800f 0x9600a8121002e 0xea201ac4c9021d) (w 0x1260eb803104ba 0x1e8c3ce88070f35 0x12402380270eee 0x1024194800703f6)) (q (w 0x44c05380010816 0x9401a8121002e 0x4400a8023025a 0x93423c8b74800f) (w 0xc0c0e385310742 0x76c17f887504be 0x332c1018d1b0602 0x5c08980a70002)))) (q (q (q (w 0x4b40fd80070242 0xd600a80110046 0x20a024c27d1b21 0xb6416688750596) (w 0x14ec024802905fe 0x54011812d0002 0xa601a80250022 0xa402380270231)) (q (w 0x44c053812d0002 0x5409080170046 0x1e0128011000e 0x1843514015805e) (w 0x8e34a800112c2 0x9600a8007090a 0x8e00380150045 0x113c22a86470d45))) (q (q (w 0x4400380150d2a 0x11e41d08a5c8023 0x1a4400889990d3a 0x1a540008023025a) (w 0x212000c007004a 0xa1c2ea40079a2a 0x7c19983948023 0x6a00ac0010036)) (q (w 0x2402011c001031e 0x18bc22d832f0ab6 0x20dc685820b02ce 0xc05b8023050e) (w 0x7c00a80010042 0x8c0a180008047 0x18bc08586ec8047 0x14c41d08182804b))))))) (q (q (q (q (q (q (w 0x6c0fc887f037a 0x2afa014c0230002 0x5c3bb802f801a 0x7c01487990046) (w 0x1efc1b289be8047 0x10642b387830053 0xa1c0198836806b 0xc000840f006a)) (q (w 0x53437540338042 0x36ec1d081af0d66 0xcc031896508fe 0x405b801b0042) (w 0x250412f88708067 0x11e0d187550e7a 0x16844a0831b09a1 0x6c2078035050e))) (q (q (w 0x335c0d740498002 0xfbc023804908fe 0x6c05b80030066 0x5400f80230002) (w 0x59c1438d0a8067 0xcbc4318c0b0f42 0x11e3bb87870002 0x1e840b3828700a1)) (q (w 0x1ddc19788631816 0x1e6c3cc879d008e 0x8c00080330f0e 0x1aca019c015003e) (w 0x259423d8dbb004a 0x8c006803b00c6 0xcc00b8015003e 0x1e6401780168047)))) (q (q (q (w 0x1ddc0198023003e 0xcbc01c40178046 0x37422088668047 0x2e401180d90e4a) (w 0x5c00480ef0036 0x7c0018001016e 0x325c09a4023802a 0x68c1f88b1b0056)) (q (w 0x1c9407e8006804b 0x940248abf01b2 0x2dc001802307de 0x3bc00f80010036) (w 0xfa003c015002e 0x1ec1f085850696 0x302c2508541003a 0x1c2c55f89d30bda))) (q (q (w 0x3043bb832f079a 0x1b5400b80ef0002 0x1b943cd87990f2e 0x1c00f8015802a) (w 0x7655f8724800f 0x5c2011c0790ef5 0x1cec391809f1112 0x44c0778abf0bca)) (q (w 0x1c006801f002e 0x74012c0010036 0x6c00680190046 0x3bc00f83330002) (w 0x312200cc017000e 0x65c0b384dd10fa 0x8e58d81ff1646 0xd840b484b702b9))))) (q (q (q (q (w 0xeac25083d10792 0xcbc4c38ad7137e 0x2542015c48300b6 0x9456b80fd013e) (w 0x8c031802b01b2 0x3400183eb003a 0x3bc00f80010036 0x5c00c8009000e)) (q (w 0x1ba001c01f002a 0xc0008007829e 0x562648c168007 0x2dec3118ab30015) (w 0x2e00180010c8e 0xc13e860101a1 0x660bf8baa802f 0x6c08483a100c9))) (q (q (w 0x6410080210002 0x254200ec0010036 0x24ec29580b10be2 0x2c6c5918065182e) (w 0x6430f801d026a 0x7600180010036 0xeb449880f50cc9 0x24bc6ba897f14ce)) (q (w 0x57c4e98c010086 0x1c940c282bd02f6 0x10140dd401f8012 0x6430f801d026e) (w 0x66000801b0006 0x198435680450d7d 0x3da00ec1ad12ca 0x6b45b58661008a)))) (q (q (q (w 0x71200fc01f0047 0x15942c840258006 0x262424e855b0d86 0x113c23a887502e6) (w 0x7640068841003a 0x84000801b0032 0xb140fb8b008057 0x80439386b7026a)) (q (w 0x6c0ec802b0e7e 0x9a40c5402b8002 0x198423f80230c12 0x7640068021035a) (w 0x8e000801b0032 0x2f8c017c04b0025 0x400d81f70882 0x12bc0c0802e8067))) (q (q (w 0x1144220816d0966 0x168c02183290656 0x1c9415e8bd508f2 0x340118009003e) (w 0xac01981af0042 0x6c0ec861f004a 0x2600c80030002 0x13c4263814505d9)) (q (w 0x1e741d781f10b22 0x1cfc41a87770f42 0xac01980090ce2 0x76430f800d004a) (w 0x400d80030032 0x6605e80008013 0x15445f9822518e9 0x10145e08b390aee)))))) (q (q (q (q (q (w 0x2f0400d401f8006 0x9600480238002 0x16c426584e70c95 0x9443a802d08f6) (w 0x7c00683b50ab6 0x6c00180190c22 0x1e8a00cc0090002 0x1c9c35b82111782)) (q (w 0x400d80030032 0xfe417040198012 0x16041148091010e 0x184400f83b50aa2) (w 0x640a38023101a 0x24000801b0006 0x159400786c28033 0x5cc3fa805f0272))) (q (q (w 0x1e72007c841003a 0x1ddc3cc87a11366 0x5dc361400f801e 0x159c3a587ad0dbe) (w 0x7601085050832 0x156c452813902a1 0x210422781731312 0x7e0048019003a)) (q (w 0xae414f8b7d06b5 0x1e7435b8467096a 0x1cfc3cc87270f42 0x6400080b7003e) (w 0x1f7c3ce40238012 0x156c00f87990f42 0x340078481076a 0x2401080030046)))) (q (q (q (w 0x74420400f8032 0x6400788750106 0x26fc0b58034801f 0x10642b387830f6e) (w 0x2401080010036 0x205c4c1401d8032 0x69c28589f309da 0x1eda00fc001028e)) (q (w 0x8e3c187c50052 0x10fc31b87df0c99 0x8c2c8825f0fe2 0x184402583430ab6) (w 0xb7c19a801d003e 0x400d8003016e 0x2400c800f0042 0x261c1978076803b))) (q (q (w 0x6bc23f81410e4a 0x7dc42d8cc4803f 0x74012c00d003e 0x6400480210036) (w 0x76000800f028e 0xe444df81a716b1 0x1e0c30387b70046 0x10642b3804d0e96)) (q (w 0x84000801b0a0a 0x8e0048019003a 0x7dc06e885b0375 0x6c05b8023003e) (w 0x51c00c80090042 0xc2bb8001001e 0x8400d8025003a 0x3c0a380190012))))) (q (q (q (q (w 0x1c4338400f8002 0x12d41ad816704a2 0x1ddc3cc87a10f3a 0x2400c800f0e7e) (w 0x400380010036 0x400a801a800f 0x344204009800e 0x113c005812f001f)) (q (w 0x6c13e864709c6 0x2400180070002 0x6614385c2802b 0x3400ec8751081) (w 0x1c000801b0032 0x36fa011c0150012 0x5401380230066 0xc400680030c3e))) (q (q (w 0x1c000801b0032 0x2c05740158012 0xc4001861f0c8e 0x6c00380190e4e) (w 0xebc338400b8002 0x2c04184c70066 0x5439f87770f3a 0x2400c861f0062)) (q (w 0xc00380010036 0x7e40fb801e8013 0x5bc14381db001a 0x6c13e84e3101e) (w 0xc00380210002 0x84440c400b8012 0x1fc421f8655103e 0x560018001050e)))) (q (q (q (w 0x21d400a800d08f5 0x6c4068027080a 0x1c00580030002 0xd0c15d81908033) (w 0x233c40d881f1032 0xa1c05b87f1087e 0x8e00081470006 0xed423f830f0335)) (q (w 0x64011861f001a 0x20340fc8611004e 0x24000801b080a 0x6600180070016) (w 0x76c02089ff00a5 0x31440d2826b19ca 0xa1c05b8015106e 0xc00380010036))) (q (q (w 0x2c01680090032 0x640058875001e 0xe540258022801f 0x2dc41b8c5104d6) (w 0x2c000801b050e 0x3c00c8003000e 0x216c01b81dc8017 0x187c006801f03ee)) (q (w 0x6400781470016 0xc01080010036 0x293c579400b8012 0x9f42a689530c22) (w 0x84414f87a30416 0xc35b84670572 0x2c01087270e7e 0x5ba007c0070012)))))))) (q (q (q (q (w 0x560018001050e 0x101440e4019802e 0x6c143834d0fe2 0x1fa00fc0070002) (w 0x1c34294809f121a 0x1e8c15d801f001a 0x400781470032 0x1c9c3bb87590e7e)) (q (w 0x2400580210f32 0xe54025400f800e 0x314440e808304d6 0xd3400a87f1106e) (w 0x400d8287016e 0x2c3ac8003000e 0x1fa00ac00f0012 0x435b84670572))) (q (q (w 0x14a438687270e7e 0x1e643bb8015001a 0x6601080090016 0x110c4a881af073d) (w 0x1e8c15d807f01d2 0x261c04f8019002e 0x54006870d0a52 0x1e64393832f001e)) (q (w 0x24005873f0eee 0x2600380210002 0x1c004814f0a29 0x320c003c0010036) (w 0x10b2004c0010036 0x68c5ef80130206 0xfbc24d80030276 0x1c000801b0012)))) (q (w 0x1600180048013 0x340028c830039 0x6c00480110017 0x6c3068001000e) (w 0x18d2006c0070002 0x88c5d386290206 0x3e00180010126 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,115),(2,16980582587),(3,186),(4,2031847),(5,75262716663008168215019617),(6,15503720545),(7,842273747377668234),(13,1425561),(24,15772475567),(30,71031107305394908827484239),(106,864776898751496253),(198,12550807706),(438,1035927981598785670),(503,12550791307),(774,12550791325),(1021,128649303654426),(1082,16912711773),(1095,3732396697470908235473500488482951),(1107,12953542831),(1132,563012083009683516),(1601,16174768303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2076594 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x4a4092888f06d9 0xa340ed818d0206 0xfbc00081a3001e 0x1c000801b0023) (w 0x3c005400d801a 0x6c00681a307de 0x6c30680070002 0x2362005c0070002)) (q (w 0x21d43d1879d01aa 0xc43cd80051906 0x1c000801b0012 0x400d860d0016) (w 0xf43fd4009800e 0x63443a879d01d2 0x3c0ed80051906 0x1ddc00180110346))) (q (w 0x1c00483ef0016 0x6c30680010036 0x1c45380070002 0x10036) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h7 h31 h45 h55 h59 h61 h64 h79 h86 h90 h95 h111 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u109 := (R u45 Z2276 45)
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
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u86 Z1222 86),Z2174,Z3551⟩,⟨(R u1 Z424 1),Z1420,Z2488,Z3918⟩,⟨Z652,(R (R Z1657 u95 95) u128 128),(R Z2779 u22 22),Z4034⟩,⟨Z962,(R u34 Z1922 34),(R (R Z3017 u90 90) u114 114),(R Z4111 u103 103)⟩⟩,⟨⟨(R u1 Z104 1),Z1273,Z2233,Z3644⟩,⟨Z515,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3938⟩,⟨Z722,(R u98 Z1735 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4052⟩,⟨(R Z1044 u22 22),Z2011,(R (R Z3122 u123 123) u128 128),(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1343,(R u45 Z2285 45),Z3800⟩,⟨Z565,Z1510,Z2665,Z3958⟩,⟨Z797,(R u34 Z1800 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4071⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2058 u103 103) u112 112),(R (R Z3227 u125 125) u128 128),Z4161⟩⟩,⟨⟨(R u7 Z316 7),Z1395,Z2343,Z3900⟩,⟨Z614,(R Z1549 u90 90),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4015⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,Z2969,Z4093⟩,⟨Z1182,(R u34 Z2128 34),Z3428,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1233 u84 84),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3585⟩,⟨(R u65 Z441 65),Z1439,Z2513,Z3924⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2787,(R Z4038 u103 103)⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z1937 98),Z3087,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1282 u81 81) u90 90),Z2241,Z3697⟩,⟨Z528,Z1490,Z2624,Z3944⟩,⟨(R u111 (R u79 Z763 79) 111),Z1746,Z2901,Z4057⟩,⟨(R u86 Z1057 86),Z2017,Z3196,Z4145⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3816⟩,⟨Z584,(R Z1525 u22 22),Z2678,Z3983⟩,⟨(R u79 Z805 79),(R u34 Z1811 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4076⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2067,Z3319,Z4165⟩⟩,⟨⟨(R u7 Z362 7),Z1401,Z2374,Z3904⟩,⟨Z618,Z1620,(R (R Z2747 u119 119) u125 125),Z4020⟩,⟨Z922,Z1868,Z2978,Z4097⟩,⟨Z1191,(R u34 Z2137 34),Z3475,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1242,Z2224,Z3613⟩,⟨(R u65 Z449 65),(R (R Z1446 u84 84) u90 90),(R (R Z2539 u81 81) u114 114),(R Z3928 u103 103)⟩,⟨(R Z695 u142 142),(R u98 (R u65 Z1694 65) 98),(R u86 Z2794 86),Z4044⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4121 u107 107)⟩⟩,⟨⟨Z185,(R u18 Z1290 18),Z2265,Z3756⟩,⟨(R u79 Z539 79),(R Z1498 u125 125),(R (R Z2646 u119 119) u123 123),Z3948⟩,⟨Z789,Z1764,(R (R Z2909 u119 119) u128 128),Z4062⟩,⟨Z1064,Z2025,(R (R (R Z3200 u61 61) u64 64) u190 190),Z4153⟩⟩,⟨⟨(R u86 Z276 86),Z1369,(R u45 Z2330 45),Z3848⟩,⟨Z599,Z1530,(R (R Z2696 u84 84) u114 114),(R Z3993 u103 103)⟩,⟨(R u79 Z811 79),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),(R Z4080 u103 103)⟩,⟨(R u7 Z1132 7),Z2080,Z3327,(R u7 Z1132 7)⟩⟩,⟨⟨(R Z402 u71 71),Z1406,Z2446,(R Z3909 u112 112)⟩,⟨(R u45 Z628 45),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2753,(R Z4025 u112 112)⟩,⟨Z935,(R (R Z1900 u103 103) u109 109),Z2991,Z4101⟩,⟨Z1202,(R u98 Z2152 98),Z3493,Z1202⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1254,Z2229,Z3637⟩,⟨Z498,Z1455,(R u34 (R u18 Z2561 18) 34),Z3934⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),Z2872,Z4048⟩,⟨Z1037,(R u7 Z1962 7),Z3117,(R Z4135 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1302 18),(R (R Z2272 u107 107) u112 112),Z3773⟩,⟨Z546,Z1503,Z2654,Z3953⟩,⟨Z793,Z1770,Z2920,Z4066⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2031,Z3222,Z4157⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1390 u95 95) u123 123),(R u45 Z2337 45),Z3868⟩,⟨Z606,(R u86 Z1540 86),Z2707,Z4007⟩,⟨Z820,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),(R Z4086 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2117,Z3390,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z1412,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3914⟩,⟨(R u79 Z645 79),Z1649,Z2767,Z4030⟩,⟨Z940,(R u34 Z1911 34),Z3003,(R Z4106 u103 103)⟩,⟨(R u86 Z1212 86),(R u98 Z2160 98),Z3500,(R u86 Z1212 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u86 Z1223 86),Z2179,Z3553⟩,⟨(R u65 Z434 65),Z1426,Z2499,Z3920⟩,⟨(R u79 Z656 79),(R Z1658 u128 128),Z2781,Z4035⟩,⟨Z963,(R Z1929 u166 166),Z3071,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z117 65),Z1274,Z2235,Z3651⟩,⟨Z516,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3939⟩,⟨Z723,(R u98 Z1736 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4053 u103 103)⟩,⟨(R u86 Z1051 86),Z2013,Z3177,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1344,(R u45 Z2294 45),Z3810⟩,⟨Z571,Z1512,Z2670,Z3959⟩,⟨(R Z798 u15 15),(R u34 Z1801 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4073⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2059 u103 103) u112 112),(R Z3229 u128 128),Z4162⟩⟩,⟨⟨(R u7 Z319 7),Z1398,Z2344,Z3901⟩,⟨Z615,Z1606,Z2732,Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),(R u45 Z1860 45),Z2971,Z4094⟩,⟨Z1187,(R u34 Z2131 34),Z3445,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3586⟩,⟨(R u65 Z443 65),(R (R Z1441 u84 84) u90 90),Z2525,Z3925⟩,⟨Z674,(R u34 (R u1 Z1669 1) 34),(R u86 Z2788 86),(R Z4039 u107 107)⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z3091,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1283 u81 81) u90 90),Z2242,Z3704⟩,⟨Z532,(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3945⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z1751,Z2904,Z4059⟩,⟨(R u86 Z1058 86),Z2019,Z3197,Z4147⟩⟩,⟨⟨(R Z244 u71 71),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3817⟩,⟨Z593,(R Z1526 u22 22),Z2679,Z3985⟩,⟨(R u79 Z806 79),(R u34 Z1813 34),Z2946,Z4077⟩,⟨(R u86 Z1126 86),(R u45 Z2070 45),Z3321,Z4166⟩⟩,⟨⟨(R u7 Z363 7),Z1402,Z2375,Z3905⟩,⟨Z624,Z1623,(R (R Z2748 u119 119) u125 125),Z4021⟩,⟨Z924,Z1875,Z2986,Z4098⟩,⟨Z1192,(R u98 Z2145 98),Z3488,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1247,Z2226,Z3632⟩,⟨(R u65 Z450 65),Z1447,(R u34 (R u18 Z2551 18) 34),(R Z3929 u107 107)⟩,⟨Z701,(R u98 (R u65 Z1695 65) 98),(R u86 Z2795 86),Z4045⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4122 u107 107)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1293 18),Z2269,Z3765⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),Z2647,(R Z3949 u103 103)⟩,⟨Z790,Z1765,(R (R Z2910 u119 119) u128 128),Z4063⟩,⟨Z1065,Z2026,(R (R (R Z3201 u61 61) u64 64) u190 190),Z4154⟩⟩,⟨⟨Z277,Z1370,(R u45 Z2331 45),Z3849⟩,⟨Z600,(R u86 Z1534 86),(R (R Z2697 u84 84) u114 114),(R Z3995 u107 107)⟩,⟨Z814,(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),(R Z4081 u107 107)⟩,⟨(R u7 Z1135 7),(R u45 Z2083 45),Z3328,(R u7 Z1135 7)⟩⟩,⟨⟨(R Z403 u71 71),Z1407,Z2448,Z3910⟩,⟨(R u45 Z637 45),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2755,Z4026⟩,⟨Z936,Z1905,Z2992,Z4102⟩,⟨(R Z1208 u22 22),(R u98 Z2154 98),Z3495,(R Z1208 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1256,Z2230,Z3639⟩,⟨(R (R Z509 u66 66) u90 90),Z1464,Z2594,Z3935⟩,⟨Z719,(R u98 Z1730 98),Z2875,Z4049⟩,⟨Z1038,(R u7 Z1965 7),(R (R Z3118 u123 123) u128 128),(R Z4136 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1303 18),(R (R Z2274 u107 107) u112 112),Z3774⟩,⟨(R u79 Z550 79),Z1504,Z2655,Z3955⟩,⟨Z794,(R (R Z1793 u103 103) u107 107),Z2921,(R Z4067 u103 103)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2037,(R (R Z3224 u125 125) u128 128),Z4158⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1392 u95 95) u123 123),(R u45 Z2339 45),Z3895⟩,⟨Z607,(R u86 Z1541 86),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4009⟩,⟨(R Z829 u112 112),(R u98 Z1841 98),Z2965,Z4087⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2119 34),Z3422,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),Z1413,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3915⟩,⟨(R u79 Z646 79),(R (R Z1654 u95 95) u128 128),(R Z2775 u22 22),Z4031⟩,⟨Z941,(R u34 Z1916 34),(R (R Z3013 u90 90) u114 114),(R Z4108 u103 103)⟩,⟨Z1216,(R u98 Z2161 98),Z3506,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u86 Z1224 86),Z2185,Z3559⟩,⟨(R u65 Z437 65),Z1427,Z2511,Z3922⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1663 1) 34),Z2782,Z4036⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1932 98),Z3085,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z118 65),Z1277,Z2236,Z3661⟩,⟨Z521,Z1478,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3941⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z1739 98),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4054 u107 107)⟩,⟨(R u86 Z1052 86),Z2014,Z3194,Z4141⟩⟩,⟨⟨(R u65 Z237 65),Z1349,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3813⟩,⟨Z572,Z1513,Z2671,Z3960⟩,⟨(R Z799 u15 15),(R u34 Z1802 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4074⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2064,Z3317,Z4163⟩⟩,⟨⟨(R (R u7 Z321 7) u15 15),Z1399,Z2345,Z3902⟩,⟨Z616,Z1617,Z2733,Z4018⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u45 Z1866 45),Z2972,Z4095⟩,⟨Z1189,(R u34 Z2132 34),Z3449,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1236,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3602⟩,⟨(R u65 Z446 65),(R (R Z1442 u84 84) u90 90),(R (R Z2537 u81 81) u114 114),Z3926⟩,⟨Z675,(R u98 (R u65 Z1689 65) 98),(R u86 Z2789 86),(R Z4041 u112 112)⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4119 u107 107)⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1285 u81 81) u90 90),Z2247,Z3725⟩,⟨(R Z533 u15 15),(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3946⟩,⟨Z777,Z1754,(R (R Z2906 u119 119) u128 128),Z4060⟩,⟨(R u86 Z1059 86),Z2020,(R (R (R Z3198 u61 61) u64 64) u190 190),Z4149⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3823⟩,⟨Z594,(R u86 Z1528 86),Z2681,Z3987⟩,⟨(R u79 Z808 79),(R u98 Z1826 98),Z2947,Z4078⟩,⟨Z1129,(R u45 Z2076 45),Z3323,Z4167⟩⟩,⟨⟨(R Z400 u71 71),Z1403,(R (R Z2376 u109 109) u112 112),(R Z3906 u103 103)⟩,⟨Z626,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2750 u119 119) u125 125),(R Z4022 u103 103)⟩,⟨Z926,Z1888,Z2989,Z4099⟩,⟨Z1199,(R u98 Z2148 98),Z3489,Z1199⟩⟩⟩,⟨⟨⟨Z88,Z1248,Z2227,Z3633⟩,⟨(R u65 Z452 65),Z1452,(R u34 (R u18 Z2557 18) 34),(R Z3931 u112 112)⟩,⟨Z704,(R u34 Z1714 34),(R u86 Z2799 86),Z4046⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3111,(R Z4123 u107 107)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1297 18),(R (R Z2270 u107 107) u112 112),Z3769⟩,⟨(R u79 Z543 79),Z1500,Z2652,(R Z3950 u107 107)⟩,⟨Z791,Z1768,(R Z2911 u128 128),Z4064⟩,⟨Z1069,Z2028,Z3220,Z4155⟩⟩,⟨⟨(R u86 Z281 86),Z1381,(R u45 Z2332 45),Z3854⟩,⟨Z604,(R u86 Z1535 86),(R (R Z2699 u84 84) u114 114),(R Z3999 u112 112)⟩,⟨Z815,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),(R Z4082 u107 107)⟩,⟨(R u7 Z1141 7),Z2088,Z3375,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z404 u71 71),Z1410,Z2450,Z3912⟩,⟨(R u45 Z638 45),Z1643,Z2756,Z4028⟩,⟨Z937,(R u34 Z1906 34),Z2994,(R (R Z4103 u103 103) u107 107)⟩,⟨(R u86 Z1210 86),(R u98 Z2157 98),Z3496,(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1259,Z2231,Z3641⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2597,Z3936⟩,⟨Z720,(R u98 Z1731 98),Z2878,Z4050⟩,⟨Z1039,(R u7 Z1971 7),(R (R Z3119 u123 123) u128 128),(R Z4137 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1306 18),(R u45 Z2281 45),Z3794⟩,⟨(R u79 Z555 79),Z1506,Z2656,Z3956⟩,⟨Z795,(R (R Z1794 u103 103) u107 107),Z2922,(R Z4068 u107 107)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2053,(R (R Z3225 u125 125) u128 128),Z4159⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1393 u95 95) u123 123),Z2341,Z3896⟩,⟨Z612,Z1542,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4011⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2966,Z4091⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2122 34),Z3424,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),Z1414,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3916⟩,⟨(R u79 Z647 79),(R (R Z1655 u95 95) u128 128),(R Z2776 u22 22),Z4032⟩,⟨Z960,(R u34 Z1917 34),(R (R Z3015 u90 90) u114 114),(R Z4109 u103 103)⟩,⟨Z1217,(R u98 Z2163 98),Z3524,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1228,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3560⟩,⟨(R u65 Z440 65),Z1430,Z2512,Z3923⟩,⟨(R Z669 u109 109),(R u34 (R u1 Z1666 1) 34),(R u86 Z2783 86),Z4037⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z1936 98),Z3086,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1280,Z2240,Z3691⟩,⟨Z522,Z1479,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3943⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2897,(R Z4056 u112 112)⟩,⟨(R u86 Z1053 86),Z2016,Z3195,Z4143⟩⟩,⟨⟨(R u65 Z238 65),Z1355,(R (R (R u45 Z2298 45) u47 47) u173 173),Z3814⟩,⟨Z575,Z1516,Z2673,Z3981⟩,⟨(R u79 Z804 79),(R u34 Z1810 34),(R (R Z2937 u61 61) u185 185),Z4075⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u45 Z2065 45),Z3318,Z4164⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1400,Z2348,Z3903⟩,⟨Z617,Z1618,Z2745,Z4019⟩,⟨Z917,(R u45 Z1867 45),Z2977,Z4096⟩,⟨Z1190,(R u34 Z2134 34),Z3473,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1239,Z2223,Z3604⟩,⟨(R u65 Z447 65),(R (R Z1444 u84 84) u90 90),(R (R Z2538 u81 81) u114 114),Z3927⟩,⟨(R Z694 u142 142),(R u98 (R u65 Z1692 65) 98),Z2793,Z4042⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4120 u107 107)⟩⟩,⟨⟨Z172,(R (R Z1286 u81 81) u90 90),Z2249,Z3726⟩,⟨(R Z534 u15 15),(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3947⟩,⟨Z788,Z1763,(R (R Z2907 u119 119) u128 128),Z4061⟩,⟨Z1063,Z2021,(R (R (R Z3199 u61 61) u64 64) u190 190),Z4151⟩⟩,⟨⟨Z275,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2329,Z3847⟩,⟨Z598,Z1529,Z2690,Z3989⟩,⟨(R u79 Z809 79),(R u98 Z1827 98),Z2948,(R Z4079 u103 103)⟩,⟨Z1130,(R u45 Z2077 45),Z3325,Z1130⟩⟩,⟨⟨(R Z401 u71 71),Z1404,(R (R Z2377 u109 109) u112 112),(R Z3907 u107 107)⟩,⟨(R u45 Z627 45),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2752 u119 119) u125 125),(R Z4023 u107 107)⟩,⟨Z934,(R (R Z1899 u103 103) u109 109),Z2990,Z4100⟩,⟨Z1200,(R u98 Z2151 98),Z3491,Z1200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1251,Z2228,Z3635⟩,⟨Z486,Z1453,(R u34 (R u18 Z2560 18) 34),Z3932⟩,⟨Z706,(R u34 Z1715 34),Z2859,Z4047⟩,⟨Z1023,Z1959,Z3112,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),(R u18 Z1299 18),(R (R Z2271 u107 107) u112 112),Z3771⟩,⟨(R u79 Z544 79),Z1501,Z2653,(R Z3952 u112 112)⟩,⟨Z792,Z1769,Z2912,Z4065⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2029,Z3221,Z4156⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1389 u95 95) u123 123),(R u45 Z2333 45),Z3866⟩,⟨Z605,Z1536,Z2700,Z4005⟩,⟨Z817,(R u98 Z1838 98),(R Z2963 u125 125),(R Z4085 u112 112)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2112 u107 107) u109 109),Z3382,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z406,Z1411,Z2453,Z3913⟩,⟨(R Z639 u15 15),Z1644,Z2761,Z4029⟩,⟨Z938,(R u34 Z1910 34),Z2997,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u86 Z1211 86),(R u98 Z2158 98),Z3498,(R u86 Z1211 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1260,Z2232,Z3642⟩,⟨Z512,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2598,Z3937⟩,⟨Z721,(R u98 Z1732 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4051⟩,⟨Z1043,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R Z3120 u123 123) u128 128),(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1341,(R u45 Z2283 45),Z3799⟩,⟨(R Z562 u107 107),Z1507,Z2664,Z3957⟩,⟨Z796,Z1799,Z2932,(R Z4070 u112 112)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2056,(R (R Z3226 u125 125) u128 128),Z4160⟩⟩,⟨⟨(R u7 Z310 7),Z1394,Z2342,Z3898⟩,⟨Z613,(R u86 Z1546 86),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4013⟩,⟨(R u18 (R u1 Z836 1) 18),(R u45 Z1854 45),Z2968,Z4092⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2125 34),Z3427,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z423 1),Z1418,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3917⟩,⟨Z650,(R (R Z1656 u95 95) u128 128),(R Z2778 u22 22),Z4033⟩,⟨Z961,(R u34 Z1918 34),(R (R Z3016 u90 90) u114 114),(R Z4110 u103 103)⟩,⟨Z1218,Z2172,Z3547,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
