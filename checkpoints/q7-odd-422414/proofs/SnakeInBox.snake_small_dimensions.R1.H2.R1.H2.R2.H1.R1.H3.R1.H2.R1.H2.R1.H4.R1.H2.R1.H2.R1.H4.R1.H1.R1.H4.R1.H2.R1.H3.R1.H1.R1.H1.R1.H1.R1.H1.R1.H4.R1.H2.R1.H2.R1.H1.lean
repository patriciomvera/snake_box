import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105565330604086) (lf 90119) (lf 90119)) (lf 129204361715851) (lf 7583965257) (lf 139104597409980)) (node (node (lf 1171471) (lf 15704342618) (lf 1171471) (lf 1171471)) (lf 2007189) (lf 136354006106264) (lf 3277117)) (node (lf 47832447000599) (lf 68723570860061) (lf 62129454243913) (lf 3309929)) (node (lf 10805797007) (lf 5973286983) (lf 1085497268139327664) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 12482986042) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 63228026183699) (lf 3547567)) (node (node (lf 82209907429036952849072140) (lf 131957099724906) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 100617327796375) (lf 8389369933) (lf 3293509)) (node (lf 84628054252200188107210772) (lf 4362592311) (lf 136355080093896) (lf 3506545)) (node (lf 2214797329) (lf 14564270217) (lf 1099011914909499570) (lf 133051108442136))) (node (node (node (lf 110511187435657) (lf 133053792796736) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607889) (lf 16443416787) (lf 3375389)) (node (lf 5570224147) (lf 11511308765289750265880) (lf 193520221224992) (lf 3424597)) (node (lf 1269787) (lf 106115490054320) (lf 62129722712141) (lf 3506553)) (node (lf 417827) (lf 6241755211) (lf 16980582645) (lf 133051376877596))) (node (node (node (lf 10403045515) (lf 15435874382) (lf 10403045515) (lf 10403045515)) (lf 16308986035) (lf 5973401685) (lf 3326251)) (node (lf 46731190542357) (lf 11584834534455804051482) (lf 958565) (lf 3375457)) (node (lf 1286173) (lf 1745101) (lf 1974385) (lf 83572547584016)) (node (lf 126456052375686) (lf 15906480269) (lf 136905574121688) (lf 16912449571)))) (node (node (node (node (lf 9518817198302440800262) (lf 12214550582) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 128654538793098) (lf 132505178546321) (lf 3129406)) (node (node (lf 9731956875) (lf 16912449626) (lf 9731956875) (lf 9731956875)) (lf 31339772796967) (lf 1558296054712647754) (lf 3309887)) (node (lf 10268893331) (lf 11658900734477227884572) (lf 57731273269289) (lf 3457387)) (node (lf 1319055) (lf 7047094345) (lf 63228563054643) (lf 11678187544))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 16242082003) (lf 3211535)) (node (node (lf 114910844559501) (lf 133057014022256) (lf 114910844559501) (lf 114910844559501)) (lf 101167352037526) (lf 139103053717661) (lf 3424585)) (node (lf 101715631349911) (lf 35738356162593) (lf 1630362445917470794) (lf 3424627)) (node (lf 10805813393) (lf 58829174317131) (lf 66528306159701) (lf 11678220316))) (node (node (node (lf 109961364504713) (lf 704579) (lf 109961364504713) (lf 109961364504713)) (lf 1466419) (lf 16443482325) (lf 3195173)) (node (lf 10134659219) (lf 106115288719513) (lf 1859683) (lf 3473751)) (node (lf 50031738724379) (lf 869298094524989600) (lf 68727060930637) (lf 3391869)) (node (lf 1368103) (lf 5436448781) (lf 66528306077785) (lf 12214255651))) (node (node (node (lf 13624369291) (lf 16643981390) (lf 13624369291) (lf 13624369291)) (lf 133602945163411) (lf 66526426882073) (lf 3309875)) (node (lf 117108257235091) (lf 103916399648923) (lf 1612345848116297766) (lf 3490145)) (node (lf 85835946946058649289785356) (lf 56630151028807) (lf 1657386792527921232) (lf 100065222246416)) (node (lf 3825606697) (lf 1504246261309063182) (lf 1121530463204868280) (lf 1425475)))) (node (node (node (node (lf 9799024774) (lf 131953610063926) (lf 9799024774) (lf 9799024774)) (lf 7315234859) (lf 50033618231379) (lf 3227907)) (node (node (lf 11745239183) (lf 16241279077) (lf 11745239183) (lf 11745239183)) (lf 34638307581975) (lf 1810525) (lf 3440961)) (node (lf 100615582834823) (lf 12685107357) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 87971266216078) (lf 14027399367) (lf 1666395090623021106) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 35737416572945) (lf 7852433491) (lf 3178773)) (node (node (lf 7674566190327676371080) (lf 138554706460786) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737953558553) (lf 138553297895580) (lf 3440973)) (node (lf 101715631349897) (lf 11806208975238779568176) (lf 130307900334283) (lf 3277173)) (node (lf 12953329809) (lf 50033081278475) (lf 13724936101522781798484) (lf 10469531676))) (node (node (node (lf 5033287691) (lf 15704342595) (lf 5033287691) (lf 5033287691)) (lf 63225878437907) (lf 48934106587159) (lf 3326245)) (node (lf 12013723795) (lf 16711688377) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 10537361555) (lf 811075) (lf 110016824881924623227781164) (lf 3506557)) (node (lf 10846928731713944436742) (lf 14027432139) (lf 1693419988130267224) (lf 639011))) (node (node (node (lf 24740957888523) (lf 15435874390) (lf 24740957888523) (lf 24740957888523)) (lf 1548467) (lf 5973286937) (lf 3424567)) (node (lf 14295441557) (lf 103366643826858) (lf 128108608643239) (lf 3309923)) (node (lf 121506840682651) (lf 56630151012359) (lf 132507057856721) (lf 9664315408)) (node (lf 1400875) (lf 5436465229) (lf 68727329235005) (lf 1425509)))) (node (node (node (node (lf 4764852231) (lf 105565599039546) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 63227623530515) (lf 3350935)) (node (node (lf 26939175854093) (lf 131956831289446) (lf 26939175854093) (lf 26939175854093)) (lf 11437260579666835849238) (lf 6241869853) (lf 3178821)) (node (lf 1253401) (lf 16980123837) (lf 132506789404873) (lf 3408241)) (node (lf 2214830105) (lf 14564335817) (lf 133605898215603) (lf 10201374744))) (node (node (node (lf 22541666230281) (lf 12885729344) (lf 22541666230281) (lf 22541666230281)) (lf 11215908654132547092496) (lf 7852499029) (lf 3375385)) (node (lf 1204243) (lf 66524816023593) (lf 6241787937) (lf 3440975)) (node (lf 7969822190145161576596) (lf 11806208974138999439392) (lf 129758144315562) (lf 3375481)) (node (lf 106113677861009) (lf 129206375243915) (lf 139104664576213) (lf 10469810204))) (node (node (node (lf 80396297311661228071944203) (lf 16912449603) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12550856883) (lf 1540279456911474710) (lf 3326247)) (node (lf 14161436819) (lf 1531963) (lf 16242262243) (lf 3490139)) (node (lf 102814874558603) (lf 827469) (lf 139104396091597) (lf 3441023)) (node (lf 127005338427527) (lf 14832771277) (lf 136905641238745) (lf 15704342563))) (node (node (node (lf 112709673787531) (lf 16643981398) (lf 112709673787531) (lf 112709673787531)) (lf 1515669) (lf 136903761928345) (lf 3359035)) (node (lf 30238247673875) (lf 1548349) (lf 127558852591782) (lf 3424615)) (node (lf 8117414157133615939732) (lf 15436677319) (lf 132506990739664) (lf 126453501706256)) (node (lf 10994736881380184383522) (lf 7583965263) (lf 1711436585662906428) (lf 16241770610))))) (node (node (node (node (node (lf 286727) (lf 12214362166) (lf 286727) (lf 286727)) (lf 129205167022219) (lf 5436416017) (lf 139104597278908)) (node (node (lf 43431850270731) (lf 16107044954) (lf 43431850270731) (lf 43431850270731)) (lf 1098981675520901268) (lf 51133398278219) (lf 3162431)) (node (lf 47832446984211) (lf 68723839311917) (lf 62129454243881) (lf 3342697)) (node (lf 1319067) (lf 7047028807) (lf 1990771) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 12483076154) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 102158438002440724053245970) (lf 3383707)) (node (node (lf 82209907429036952849072136) (lf 133056611369066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 828762948696850582) (lf 6241755165) (lf 3342661)) (node (lf 84628054252200188107210760) (lf 4228341815) (lf 136355549880520) (lf 3539313)) (node (lf 4362346521) (lf 15638012041) (lf 133605831098546) (lf 136349643374616))) (node (node (node (lf 900803498022609030) (lf 136352327729216) (lf 900803498022609030) (lf 900803498022609030)) (lf 105564995960976) (lf 14295916693) (lf 3391773)) (node (lf 3422773267) (lf 12953526455) (lf 193520221159456) (lf 3359063)) (node (lf 32437539397651) (lf 106115490054304) (lf 68726792478797) (lf 3187075)) (node (lf 811043) (lf 7315497035) (lf 16712114389) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 15704342606) (lf 11476787339) (lf 11476787339)) (lf 16308920467) (lf 5973401673) (lf 3211569)) (node (lf 1243039678253408274) (lf 11584834534455803985946) (lf 1892455) (lf 3408225)) (node (lf 33537319477275) (lf 14228750536) (lf 62129722695761) (lf 85771570872336)) (node (lf 3288670247) (lf 44535523139655) (lf 136905574121656) (lf 12215238710)))) (node (node (node (node (lf 1138823) (lf 12214640694) (lf 1138823) (lf 1138823)) (lf 128655344099466) (lf 131955422757064) (lf 3162371)) (node (node (lf 96216999387275) (lf 15435874405) (lf 96216999387275) (lf 96216999387275)) (lf 31339772796951) (lf 1558296054712647706) (lf 3350935)) (node (lf 100615582834835) (lf 12953559227) (lf 66528037642313) (lf 3506539)) (node (lf 1269911) (lf 7047159881) (lf 1666395641519816786) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 14228807826) (lf 3375377)) (node (node (lf 114910844559497) (lf 136355548954736) (lf 114910844559497) (lf 114910844559497)) (lf 100617260679318) (lf 139103053652125) (lf 3162443)) (node (lf 119307817394327) (lf 35738222010417) (lf 1630362445917470762) (lf 3506547)) (node (lf 12953329821) (lf 43435877294091) (lf 68727329415253) (lf 100066027552796))) (node (node (node (lf 1138699) (lf 737347) (lf 1138699) (lf 1138699)) (lf 32439284424723) (lf 14832803989) (lf 3227941)) (node (lf 10403094675) (lf 136902151184567) (lf 63229100089443) (lf 3490135)) (node (lf 50031738707987) (lf 581699) (lf 68727060930605) (lf 3416479)) (node (lf 30239321546759) (lf 7315628109) (lf 66528306077753) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 16912449614) (lf 13624500363) (lf 13624500363)) (lf 133603213598867) (lf 8120901717) (lf 3326259)) (node (lf 10537312403) (lf 103916399583387) (lf 13208337187768711561254) (lf 3514795)) (node (lf 85837127537679366701088780) (lf 56630687899719) (lf 1657386792527921200) (lf 102264245534736)) (node (lf 7046832169) (lf 1504246261309030414) (lf 2072701) (lf 1425486)))) (node (node (node (node (lf 1105927) (lf 133053121708086) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 63227757764691) (lf 3260675)) (node (node (lf 11745222795) (lf 16643981413) (lf 11745222795) (lf 11745222795)) (lf 11437260579666835947558) (lf 6241869909) (lf 3506497)) (node (lf 12282159251) (lf 16980091067) (lf 108807751456828358694338600) (lf 3342701)) (node (lf 1318945) (lf 14564270279) (lf 134706483716307) (lf 10201186328))) (node (node (node (lf 7305658333200028598407) (lf 12885540928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446953) (lf 6241853525) (lf 3277077)) (node (node (lf 7674638247921714299016) (lf 138555109113976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524816023607) (lf 138553297830044) (lf 3457357)) (node (lf 119309428072601) (lf 11806208975238779568160) (lf 130307900334251) (lf 3309941)) (node (lf 88521223381137) (lf 58829174300683) (lf 139104933028083) (lf 10469621788))) (node (node (node (lf 2885902347) (lf 16107044931) (lf 2885902347) (lf 2885902347)) (lf 11289668611578869858322) (lf 48934106488855) (lf 3162407)) (node (lf 14161207443) (lf 16711622809) (lf 133606435250403) (lf 3391835)) (node (lf 10537361547) (lf 598083) (lf 139104396091627) (lf 3359103)) (node (lf 10847144904496058220550) (lf 14832738507) (lf 1693419988130267192) (lf 704547))) (node (node (node (lf 24740957921293) (lf 15704342614) (lf 24740957921293) (lf 24740957921293)) (lf 1466517) (lf 8120901657) (lf 3506487)) (node (lf 14295474325) (lf 103366643826842) (lf 128108608413863) (lf 3342691)) (node (lf 121506572230797) (lf 56630687883271) (lf 132507057856689) (lf 9664380944)) (node (lf 58827831877675) (lf 62127843434573) (lf 68726792364093) (lf 15436464230)))) (node (node (node (node (lf 2617434119) (lf 12482797626) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 63228026216531) (lf 3449251)) (node (node (lf 18143082831881) (lf 133056342933606) (lf 18143082831881) (lf 18143082831881)) (lf 11437260579116744491030) (lf 68725718605853) (lf 3195205)) (node (lf 48929945346069) (lf 139101174472861) (lf 136904835915977) (lf 3441009)) (node (lf 35736342732817) (lf 15638077641) (lf 134156727894226) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 126456722931776) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783057) (lf 102762974726248130400632852) (lf 3522841)) (node (lf 5570207763) (lf 66524816023577) (lf 5973352481) (lf 3457359)) (node (lf 7969822186296669536392) (lf 106115557171377) (lf 129207784521898) (lf 3408249)) (node (lf 864779649611399312) (lf 13691871370) (lf 16980549875) (lf 126454307012636))) (node (node (node (lf 10403029131) (lf 704590) (lf 10403029131) (lf 10403029131)) (lf 12282388627) (lf 1540279456911376406) (lf 3162411)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 827491) (lf 3539291)) (node (lf 12550627475) (lf 11953940565911115726914) (lf 131957302051020) (lf 3473791)) (node (lf 127005875298439) (lf 15906513101) (lf 136905641238713) (lf 16107044899))) (node (node (node (lf 112710479126669) (lf 16912449622) (lf 112710479126669) (lf 112710479126669)) (lf 2007225) (lf 136354006204616) (lf 3391803)) (node (lf 47830433718291) (lf 35738222026797) (lf 127008761233574) (lf 3457383)) (node (lf 8117414157133615939724) (lf 13423403142) (lf 132506990739632) (lf 128652524994576)) (node (lf 10994736873683535806474) (lf 5436465169) (lf 1711436585126035516) (lf 16644423800))))) (node (node (node (node (node (lf 548871) (lf 12214452278) (lf 548871) (lf 548871)) (lf 102266259726474) (lf 7583965201) (lf 139104060407996)) (node (node (lf 43431850270727) (lf 16241279066) (lf 43431850270727) (lf 43431850270727)) (lf 1499191) (lf 51133398278171) (lf 3211583)) (node (lf 47832446984199) (lf 68723839311901) (lf 66527500755017) (lf 3359083)) (node (lf 10805764239) (lf 4899528713) (lf 64329148555347) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 126456320278586) (lf 13355786375) (lf 13355786375)) (lf 96768768688270) (lf 102158438020455122562727954) (lf 3358987)) (node (node (lf 97316510998665) (lf 136355146301546) (lf 97316510998665) (lf 97316510998665)) (lf 101167352135846) (lf 8389369885) (lf 3342663)) (node (lf 84628054252200188107194376) (lf 1432179870104240182) (lf 1925227) (lf 3359091)) (node (lf 4362346513) (lf 1663051) (lf 2007157) (lf 138548666662936))) (node (node (node (lf 109960827576454) (lf 138551351017536) (lf 109960827576454) (lf 109960827576454)) (lf 131953275027600) (lf 14832836821) (lf 3522845)) (node (lf 5570256915) (lf 12416639129) (lf 193519952724000) (lf 3408215)) (node (lf 50029725442067) (lf 106115489988768) (lf 68726792478765) (lf 3219847)) (node (lf 335907) (lf 6241787981) (lf 16980549845) (lf 138548935098396))) (node (node (node (lf 13624270987) (lf 16107044942) (lf 13624270987) (lf 13624270987)) (lf 102816619585683) (lf 8120901719) (lf 3162419)) (node (lf 86321931657363) (lf 11584834533905444192282) (lf 57731273482279) (lf 3440993)) (node (lf 51129505521691) (lf 1630279) (lf 62129722695729) (lf 9663963152)) (node (lf 3825541159) (lf 43435743043599) (lf 136905573990584) (lf 12483674170)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 114912656949392) (lf 3187075)) (node (node (lf 9731956871) (lf 15704342629) (lf 9731956871) (lf 9731956871)) (lf 34638441930775) (lf 1558296054712582170) (lf 3375425)) (node (lf 10268893319) (lf 106115557187741) (lf 66528037642281) (lf 3539307)) (node (lf 1269903) (lf 7047028745) (lf 1666395641519816754) (lf 102264782405656))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 62126769446957) (lf 1744981) (lf 3490065)) (node (node (lf 114910844690577) (lf 138554572243056) (lf 114910844690577) (lf 114910844690577)) (lf 1515577) (lf 138553297895628) (lf 3342667)) (node (lf 101715094462601) (lf 35738222010401) (lf 1630362445917274154) (lf 3539315)) (node (lf 10805780625) (lf 58829040082955) (lf 68727597867093) (lf 102265050841116))) (node (node (node (lf 1812062219) (lf 827459) (lf 1812062219) (lf 1812062219)) (lf 63225878470707) (lf 16443416725) (lf 3260709)) (node (lf 12013707411) (lf 136901614297241) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 50031738707979) (lf 614467) (lf 68726792233005) (lf 3441021)) (node (lf 56628540153895) (lf 7315496973) (lf 66528305946681) (lf 12885426211))) (node (node (node (lf 7453250302387237781643) (lf 737366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1089973376620322962) (lf 5973385241) (lf 3359031)) (node (lf 10537345173) (lf 102816351084699) (lf 1612345848116068390) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 1657386792527724592) (lf 105562780467216)) (node (lf 7046897705) (lf 1504245711217672206) (lf 68727329366109) (lf 1425494)))) (node (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 63228026200147) (lf 3293443)) (node (node (lf 11745222791) (lf 16912449637) (lf 11745222791) (lf 11745222791)) (lf 11437260579666835947542) (lf 6241869901) (lf 3522881)) (node (lf 12282159239) (lf 139100906021021) (lf 108807751488355205353373736) (lf 3285391)) (node (lf 18143888220177) (lf 15638012103) (lf 134706483716275) (lf 10201251864))) (node (node (node (lf 1122313) (lf 12885606464) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 7852466261) (lf 3162391)) (node (lf 7674638256168252850316) (lf 31339772715033) (lf 6241853521) (lf 3359055)) (node (lf 6789122479188201341064) (lf 11806208975238779502624) (lf 129758144512202) (lf 3342709)) (node (lf 106113677893785) (lf 99740291179273090748661770) (lf 136905641320661) (lf 10469687324))) (node (node (node (lf 5033385995) (lf 16241279043) (lf 5033385995) (lf 5033385995)) (lf 11289920813158002606098) (lf 47834326425623) (lf 3211559)) (node (lf 12013756563) (lf 136902151184537) (lf 15705358563) (lf 3440987)) (node (lf 12550643867) (lf 630851) (lf 132507057873101) (lf 3383707)) (node (lf 100617059360903) (lf 15906480331) (lf 1693419988130136120) (lf 737315))) (node (node (node (lf 42333143965709) (lf 16107044950) (lf 42333143965709) (lf 42333143965709)) (lf 2007219) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 954848893111279762) (lf 103366643761306) (lf 127558852821190) (lf 3359079)) (node (lf 6936696433977169445004) (lf 98531217821732469624815622) (lf 132507057660081) (lf 9664413712)) (node (lf 58827831861259) (lf 5436465225) (lf 1711436585663037532) (lf 15704899690)))) (node (node (node (node (lf 4764917767) (lf 12482887738) (lf 4764917767) (lf 4764917767)) (lf 97318524510351) (lf 50033618214931) (lf 3482023)) (node (node (lf 26940249612303) (lf 136354877866086) (lf 26940249612303) (lf 26940249612303)) (lf 101717107957927) (lf 8389369941) (lf 3227973)) (node (lf 31338296188951) (lf 16980091037) (lf 136905372803273) (lf 3457393)) (node (lf 2214830097) (lf 14027399305) (lf 134156727894194) (lf 128653061865496))) (node (node (node (lf 84122371432583) (lf 128655746220096) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607919) (lf 14564368595) (lf 3244315)) (node (lf 1812127763) (lf 66524279021593) (lf 193520221225040) (lf 3490127)) (node (lf 7969822190145161576584) (lf 106115557105825) (lf 1941613) (lf 3424633)) (node (lf 319523) (lf 1679437) (lf 16443662549) (lf 128653330300956))) (node (node (node (lf 11476770955) (lf 737358) (lf 11476770955) (lf 11476770955)) (lf 16308953267) (lf 1540278906820018198) (lf 3244331)) (node (lf 1220629) (lf 32439015923739) (lf 860261) (lf 3244381)) (node (lf 12550627467) (lf 1679561) (lf 138554371817676) (lf 3506559)) (node (lf 100067236438150) (lf 14027432077) (lf 136905641107641) (lf 16241279011))) (node (node (node (lf 112159850864778) (lf 827482) (lf 112159850864778) (lf 112159850864778)) (lf 1548437) (lf 119311240331416) (lf 3506491)) (node (lf 30238247673863) (lf 35738222026781) (lf 1908841) (lf 3506535)) (node (lf 8117414157133615890572) (lf 1646665) (lf 132506990543024) (lf 131951059927056)) (node (lf 102816082649227) (lf 62127843434513) (lf 139104664527069) (lf 16912859260))))) (node (node (node (node (node (lf 548875) (lf 12214517814) (lf 548875) (lf 548875)) (lf 128655344124075) (lf 132505178579089) (lf 1139544861982818492)) (node (node (lf 1215980696489771014) (lf 16643981402) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 34638441930803) (lf 51133398212635) (lf 3277119)) (node (lf 10256632912558071889926) (lf 68723570745373) (lf 66527500754985) (lf 3391851)) (node (lf 1319063) (lf 5973352521) (lf 64329148424243) (lf 10200834072))) (node (node (node (lf 10134610055) (lf 128655343566906) (lf 10134610055) (lf 10134610055)) (lf 96768768655502) (lf 133604958691475) (lf 3162383)) (node (node (lf 97317584773261) (lf 138554169589866) (lf 97317584773261) (lf 97317584773261)) (lf 101167352135830) (lf 105181121517887267174711324) (lf 3375433)) (node (lf 119307280507029) (lf 1581121) (lf 59930565173323) (lf 3391859)) (node (lf 10805813401) (lf 50033081294923) (lf 68727597867123) (lf 10469269532))) (node (node (node (lf 109961364447366) (lf 639043) (lf 109961364447366) (lf 109961364447366)) (lf 131954281685136) (lf 16443449557) (lf 3178789)) (node (lf 5570453523) (lf 16711622839) (lf 1585317652275527712) (lf 3424599)) (node (lf 50029725442059) (lf 106115221553312) (lf 59930564993069) (lf 3375485)) (node (lf 1315106069726691362) (lf 7315529805) (lf 2039929) (lf 1425443))) (node (node (node (lf 11476885643) (lf 16241279054) (lf 11476885643) (lf 11476885643)) (lf 133603213631667) (lf 5973401625) (lf 3277107)) (node (lf 10268876947) (lf 103916399648939) (lf 1612345848116297798) (lf 3473761)) (node (lf 33537051025429) (lf 47834058006599) (lf 62129454063665) (lf 11678122000)) (node (lf 7046766631) (lf 1504246261309063238) (lf 136904768684216) (lf 12886327360)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 1728595) (lf 3195139)) (node (node (lf 96216999387271) (lf 16107044965) (lf 96216999387271) (lf 96216999387271)) (lf 34638307680279) (lf 1558295504352788506) (lf 3408193)) (node (lf 12282175639) (lf 139101174472891) (lf 62129453998121) (lf 3178861)) (node (lf 1237135) (lf 99135754527527676485877768) (lf 1666395641519685682) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (lf 62125695672337) (lf 5973385299) (lf 3522833)) (node (node (lf 6493974569610265067656) (lf 136355683172466) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737953558569) (lf 121510263619740) (lf 3391821)) (node (lf 119307280507017) (lf 35738221944865) (lf 1630361895557480490) (lf 3178869)) (node (lf 12953329817) (lf 58829979639883) (lf 13724918087124272316500) (lf 105563585773596))) (node (node (node (lf 2885804043) (lf 15435874371) (lf 2885804043) (lf 2885804043)) (lf 63225610002451) (lf 48934106587207) (lf 3309861)) (node (lf 10403111059) (lf 12953526425) (lf 106994141352965631956762658) (lf 3293529)) (node (lf 10404224881745549475850) (lf 680003) (lf 110016824868412175078228012) (lf 3473789)) (node (lf 56628540137479) (lf 100344827939109294114947084) (lf 66527500640313) (lf 548899))) (node (node (node (lf 15944059559947) (lf 827478) (lf 15944059559947) (lf 15944059559947)) (lf 1515699) (lf 8120901705) (lf 3408183)) (node (lf 117108525703317) (lf 846779546229620890) (lf 1612345298024710182) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 47834057990151) (lf 1657386792259289136) (lf 9664225296)) (node (lf 7046766601) (lf 1712209) (lf 68727329366077) (lf 1425498)))) (node (node (node (node (lf 2617368583) (lf 138550679928886) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 50033483997203) (lf 3326211)) (node (node (lf 1187857) (lf 128658296356966) (lf 1187857) (lf 1187857)) (lf 11437233557518980268054) (lf 8389369947) (lf 3547567)) (node (lf 819738705199775878) (lf 12953559197) (lf 136905372803303) (lf 3375473)) (node (lf 35736342732825) (lf 13490512009) (lf 134706483585203) (lf 10201284632))) (node (node (node (lf 13745036271623) (lf 12885639232) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446929) (lf 5973385237) (lf 3326231)) (node (lf 7674638256168252850312) (lf 66524279136281) (lf 6241853473) (lf 3408207)) (node (lf 7969714099905612644488) (lf 11806208975238511067168) (lf 129758144512170) (lf 3252619)) (node (lf 106113677893777) (lf 99740291233316286277107722) (lf 16712114419) (lf 10469720092))) (node (node (node (lf 5033517067) (lf 16643981379) (lf 5033517067) (lf 5033517067)) (lf 11289920815357025861650) (lf 1540279456911474758) (lf 3309863)) (node (lf 14161240211) (lf 1116998273120780440) (lf 16242229475) (lf 3473755)) (node (lf 102814874558611) (lf 696387) (lf 139104127639757) (lf 3408255)) (node (lf 127005875364007) (lf 13758980237) (lf 1693419987324829752) (lf 15435874339))) (node (node (node (lf 86321394720907) (lf 16241279062) (lf 86321394720907) (lf 86321394720907)) (lf 1548473) (lf 136903762026649) (lf 3211577)) (node (lf 1237015) (lf 102816283967642) (lf 127558852821158) (lf 3408231)) (node (lf 8117288054694580748428) (lf 127007083520135) (lf 132506789224625) (lf 9664503824)) (node (lf 10994520700901422022666) (lf 62127843434569) (lf 1711436585663037500) (lf 16107552880)))) (node (node (node (node (lf 4765048839) (lf 12482953274) (lf 4765048839) (lf 4765048839)) (lf 97318524477583) (lf 63227757748243) (lf 3514795)) (node (node (lf 44532435656719) (lf 138553901154406) (lf 44532435656719) (lf 44532435656719)) (lf 101717107859607) (lf 6241820701) (lf 3260741)) (node (lf 84628054144109948558278664) (lf 4362592315) (lf 131957033582792) (lf 3482023)) (node (lf 4362346525) (lf 15638143177) (lf 134156727763122) (lf 131951596797976))) (node (node (node (lf 110510650499207) (lf 131954281152576) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 14832804051) (lf 3326235)) (node (lf 3422740499) (lf 11511056563710617518104) (lf 1585317652275527712) (lf 3162451)) (node (lf 7969822190145161560200) (lf 869298094524989600) (lf 68727060930667) (lf 3449251)) (node (lf 352291) (lf 5436448843) (lf 139104933028053) (lf 131951865233436))) (node (node (node (lf 13624254603) (lf 827470) (lf 13624254603) (lf 13624254603)) (lf 12550824083) (lf 1777753) (lf 3309867)) (node (lf 15944596496403) (lf 11584834534455804051498) (lf 893029) (lf 3318163)) (node (lf 837755303000948874) (lf 1745097) (lf 138554573168844) (lf 3539327)) (node (lf 126455515504774) (lf 15906611405) (lf 136904835801273) (lf 16643981347))) (node (node (node (lf 112160656171146) (lf 15435874394) (lf 112160656171146) (lf 112160656171146)) (lf 2007229) (lf 136354006204568) (lf 3522875)) (node (lf 47830433718279) (lf 68723839311931) (lf 66528037642343) (lf 3211625)) (node (lf 10805797015) (lf 5436416071) (lf 132506722107568) (lf 133050571571216)) (node (lf 129205167055019) (lf 7583965261) (lf 139104597410012) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a45ac4df0a9d 0xf9a45bc767046e 0x22ac43488b987f2 0xd2c1a884e69177) (w 0x6f40e184e8917b 0x23061cc8362917f 0x1a32461c7550de9 0x188434a48c58eaa)) (q (w 0x231e39f873c8d2b 0x1cfc38d46918d22 0x232e2b788c98e7a 0x1f8a466c4d309e9) (w 0x1cfc37248cf8642 0x1314469c73d11a3 0x174246bc5d511ab 0x1d4c30448d989fe))) (q (q (w 0x1d5437048db8c46 0x237e3aa875291bb 0x1314470c6090dc2 0x2396461873891c7) (w 0x239e27f88d909ce 0x1de233cc7550cf1 0x193a474c899080a 0xd6c0e386a10dbe)) (q (w 0x23b60d284c491d7 0x13bc477c61d0df5 0x237e46f873891e3 0x23d646c88f38c12) (w 0xbc247bc7390ba5 0x1d5438b48f983fe 0x175247ec75311f7 0x187c3a048ff91a6)))) (q (q (q (w 0x1a7439b87109203 0x18b2481c35b0a9e 0x7fc114462d8dd6 0x232e46588d8920b) (w 0xaa2483c267054d 0x1efa484c11103aa 0x1822485c8830932 0x18843af490d8eba)) (q (w 0x3dc153490f8c12 0x10140d084c49223 0xc7c19087fe9227 0x245e18f87e4922b) (w 0x1e5424c81a70f69 0x130c232847310da 0x15ba48cc193098a 0xcdc262891b8b9e))) (q (q (w 0x247634686e10e2e 0x199248fc26b0021 0x95432386658e86 0xacc1494921838e) (w 0x249617f83309247 0x1bd2493c023008d 0x14e2494c56911f6 0x1a32495c22500ca)) (q (w 0x154c2bc492d8cf2 0x24c628b857a925f 0x20ba499c5b30b3d 0x206249ac845061a) (w 0x24d649a831b062a 0x24de3a4874b0dc5 0x4249cc31505e5 0x1d1a49dc7e30126))))) (q (q (q (q (w 0xc7c19a493d8c46 0x250637586e8927f 0x251626189438d26 0x1af24a3c71f0d75) (w 0x186c33846bd8dd6 0x1d243a5868e9293 0x25363aa86d09297 0x187c33e494f8dc2)) (q (w 0x19ee3a5867a8cfb 0x1d1a33ec67d0db1 0x251419a4951929a 0x25560a9801092a7) (w 0x1d64304495782a2 0x243e487867492b3 0x1752336c7550cd9 0x1a442ea49019202))) (q (q (w 0x2576336868c92b7 0x1b1a30fc61f0ce5 0x1d54361495f8e7e 0x1b2a4b1c73912c3) (w 0x257c35c49019202 0x201c159887892cb 0x75c1554967906a 0x201c232881492d3)) (q (w 0x25b64b086e092d7 0x20da4b7c74b0e91 0x1b0a4b8c40f0916 0x1d143244973918a) (w 0x1ffa4bac1c70cee 0xc2c40f49778616 0x25ee34c835a92f3 0x18660e386190ca1)))) (q (q (q (w 0x1792328c6c308b5 0x16dc2f2497d8b66 0x260618782f292ff 0x260e179806705e1) (w 0x424c2c9430669 0x24c3f5498783fa 0x5740ad80109313 0x20cc19088049317)) (q (w 0x263e0ff8538931b 0x19ba4c8c23d0681 0x264e14d82e10cf6 0x1b844cac7550d69) (w 0x1b4a4ccc3eb132f 0x266e36286d38e96 0x145c456499d8916 0x1be4276499f913e))) (q (q (w 0x1ff411e88ac9343 0x26962d985e09347 0x21c24d0c61b1341 0x1b224d3c8750a2e) (w 0x116c27689a991de 0x26b613f85e49357 0x1ae24d7c2710549 0x75c4d749b18e7e)) (q (w 0x26ce0eb84f8935f 0x21fa4dac1d70451 0x1f124dbc89b0836 0x1d4a4dcc2ff05fa) (w 0x23163048335118a 0x26ee3e082fd1055 0x1ff24dec1fd0451 0x13b24dfc7a9060a)))))) (q (q (q (q (q (w 0x25d416049c189fe 0x25d60fe82248583 0x15f42bd839b0a41 0x2716375875c9387) (w 0x15fa4e3c265054d 0x1c724e4c399073e 0x11943fd461d8c3a 0xf6c2af471d8fda)) (q (w 0x1c163aa87049397 0x1ca24e6c8c90bad 0x18c05747298e7e 0x1d5439249cf80ba) (w 0x274e29e857a93a3 0x27562fc894b0665 0x175a392c93d0e49 0x186c3a6493d8e72))) (q (q (w 0xbca4ebc73d0bf2 0x1cea4ecc26f04ee 0x1a3419949db92de 0x277e3a1860a93bb) (w 0x27860e380090c8e 0x17524f1c5a90ba9 0x1d2c39349e588e6 0x279e0e484ee8e4f)) (q (w 0x4e44f4c3a10089 0x182c00449eb826a 0x44c008460b8c1a 0x1c624f6c1150c1b) (w 0x169c2c749ef92de 0x27ce105822893e3 0x27d615882b30f45 0x1f9a496c92d05c5)))) (q (q (q (w 0xd0a4fbc7e30566 0x188433f49f98356 0x19fe2d385f88c43 0x14ea4f2c2b713c9) (w 0x14ea034c06700d2 0x175a032c06300ca 0x154c29b49fb91a6 0x23ee47d86b493fb)) (q (w 0x180a4ffc1ff0449 0x15ba500c5a505f2 0x27342b74a03880a 0x28162a985fe939b) (w 0xa52503c24d0b21 0x16943014a0992ba 0x1c22506c4911417 0x9fc2ff4a0f8e3e))) (q (q (w 0x19c1144a118c0a 0x9341704a1393e6 0x1c1e3a58706942b 0x259c15b81af0f29) (w 0x14f43024a17850a 0xb7a50dc2f91433 0x14642bc4a1d8c42 0x186c3388292943f)) (q (w 0x19c629e85788c37 0x1a6435fc7430d7d 0x288e27e84e69443 0x21aa355c7430d55) (w 0x8ac1134a258b4e 0x28a61878602944f 0x17ea515c8b70fed 0x258438b4a2d8a7e))))) (q (q (q (q (w 0x28c615b8842945f 0x15b2519c1d50fcd 0x1cfc37c4a358a7e 0x28e618087ae946f) (w 0x15e251dc44506c5 0x9ec2f34a3d8a42 0x1d2c3624a3f8bc2 0x290e17988189483)) (q (w 0x1752522c53f107d 0x147c2f04a4788d2 0x292e10082289493 0xd12526ca0f0a59) (w 0x15ba527c34704ee 0x1d1c2fd4a518e36 0x277c34c46238c46 0xdc34cc35b0012))) (q (q (w 0x48c07080df0076 0xaaa4efc1950242 0x13f42f14a5384ce 0x295e13382f694ab) (w 0x17fa4d6c9ad0685 0x5243da4a59888e 0xe4c1bd4a5b90da 0x26164c284c094bb)) (q (w 0x12c625883610965 0x1c82259c4050989 0x11242cd4a5f8dd6 0xa544ae833694c3) (w 0x1f8c3f387fb13ee 0x299630187fc94c7 0xa9a533c2670b45 0x237c2ea4a6984b6)))) (q (q (q (w 0x29ae2d388df8c12 0x1d5a536c8e10981 0x18242448a6f8da6 0x48a539c49714e3) (w 0x1a6253ac039057a 0x13e253bc3a70762 0x179253cc39b0722 0xc141994a7b84ee)) (q (w 0x256e4ad833294fb 0x1b4253fc8cf0c11 0x201a311c4890c46 0x12f2540c8090836) (w 0xfe41f48a83932e 0x941cb8046950b 0x2a2628b857e950f 0x2a2e22d896d0989))) (q (q (w 0x2a3620e84110d31 0x8ac547c4fd0afd 0x2a4615d83370bae 0x1224384871f0dad) (w 0x2a4e1d787098a5e 0x2a5613a827f05e1 0x235623988d50bad 0x125c2464a9789fe)) (q (w 0x2a6e4a784c09533 0x1bac3954a9d8916 0x1ab254fc6d90b16 0x241da86170d16) (w 0x1ab652f86e8876b 0x166c52fc2750b45 0x2a8e12e859c9543 0x134c552c5bd0b35))))))) (q (q (q (q (q (q (w 0x2aa6124859e954f 0x8ac12085bd14c6 0xfbc1fc87f70afe 0xc642af4a638b8e) (w 0x2aae1a183470482 0xa52556c5bd0b3d 0x18e40914aaf921e 0x64436181930eaa)) (q (w 0xadc080808908b6 0x3c3c481170086 0xd63f680350fc6 0x224021c1ad0321) (w 0x13144cb83e68c73 0x1f9c4678a629563 0x18e42908aab01ee 0x2ac41fd8767035a))) (q (q (w 0xdb42e3871d06c2 0x1b2a531c7f30fda 0x116c46782950c3e 0x3dc3f389f70492) (w 0xd8431c8aab155a 0x11430fc7ed0fc6 0xdb401a8a630326 0x2a9c3f987ed0e3a)) (q (w 0x182201ac5c70fd6 0x1aec38f8a638eb6 0x9ec137859e955b 0x29c0364035806a) (w 0x6443b3857f0a66 0xfbc1fd87f70b36 0x22e42d284fd0102 0x27942eb83ed07ce)))) (q (q (q (w 0x1d5439f87390d72 0x40422d86c30d8e 0x1fb408b836d08d2 0x1fcc0078789056e) (w 0x102a053c7e3154e 0x15d605780b10aea 0x1ea416780ef0269 0x64c0d2819d0fce)) (q (w 0x18e43b383fb1562 0x1f9c0cf84c081df 0x1dc12084970f52 0x154c2ba80b70ffa) (w 0xfbc1fd87f70ece 0x1b8435c83e71172 0x1b0c36387550e7e 0x3dc0c3818f08b6))) (q (q (w 0x1fb41b6871d01de 0x1fcc1b08035014e 0x171c3f787eb154e 0x1f9417c82f4806b) (w 0x1ff419184970bf6 0x14cc1248553052a 0x13fc2cd859f0fee 0x19cc4f285d70b4a)) (q (w 0x1d5437587390e8e 0x40422d86c30d96 0xadc3f6836d08d2 0x2a9c3f9853d0f12) (w 0x154c3fe40a78fc6 0x18e4096861e81df 0x1fbc0538045035a 0x1fcc3f587ed06da))))) (q (q (q (q (w 0x187e2e3871d154e 0x1fdc05b82410fcd 0x130427f83ef033e 0x1b8437e84e7097a) (w 0x1d5437584c90932 0x1b0c365853b0f52 0x15d422d805d00ee 0x6b431c808901ee)) (q (w 0xfaa4f2c7eb06da 0x1ae41c784c50136 0x1d5439f86a70dc2 0x134427386f50df2) (w 0x185428286df0de2 0x40c082800914ee 0x1ff204dc3fb06da 0x12f418d86a7892e))) (q (q (w 0x1ea437082cf0686 0x6940ce87550fce 0x116c54586c30326 0x27943b383fb0136) (w 0x1fb41b6871d0c3e 0x1fa42e38035014e 0x14942c187f10f8e 0x1f8c025842d06c2)) (q (w 0x1fbc55387eb0fe6 0x26e13785e4806b 0x13f4053c26f0bc5 0x1bac37e84e70c3f) (w 0x1e224f2c45b0d96 0x279423b8ab38202 0x117c3f6836d13cb 0x166c2cf84c90136)))) (q (q (q (w 0x2ad63f987e30b6a 0x1302077c0ef0fed 0x1fea468c6c711a2 0x2a9c3f58ab5006a) (w 0x2ade1fc8568806b 0x279255cc2cf1555 0x16d42cf809b08be 0x29b24f2c7e30fe6)) (q (w 0x1f943d483230932 0x2aee4c581530fde 0x67c3b38ab90fcd 0x1e240a987a9033a) (w 0x1ea255cc1930202 0x182255ec19902a6 0x1d744c587e50646 0x2ae422d86cb0dd6))) (q (q (w 0x27943f6871d1576 0x1f8c1b087ed06da 0xd4033853b0992 0xd655387f30fd6) (w 0x13123aec20314ad 0x11cc26049e587ea 0x13141fc87f69573 0x1d543fe86e10aa6)) (q (w 0x18245368753092e 0xfd407f8a8c9577 0x131422d8457092a 0x1c7c37086c90982) (w 0x139c37a86fb0eaa 0x1f9c16585e309fa 0x1f1c3f48abb122e 0x15d255fc36d0fe2)))))) (q (q (q (q (q (w 0x1d9c3d4808900ee 0x2afc0c981a10332 0x11dc3c480470fde 0x167c264809b08be) (w 0x12c1b085b50b36 0x1fac3ae87ed0fe6 0x642560c035154e 0x139a561c0890362)) (q (w 0x1bc42688a770a0a 0x3ec00486150dbe 0x642562c36d01fe 0xfac3c48081035e) (w 0x1d5437e86b5158a 0x2ac437486e10dd6 0x2b0c3b383fb098a 0x1fc43e387e901ee))) (q (q (w 0x1302562c36d0096 0x1fdc37085530d4e 0x2a2c36183f90eaa 0x245c3f38ac508b6) (w 0x1fac1b685251576 0x10b438e87ef0fda 0x1d9a353c5830ff6 0x20404483eb07f6)) (q (w 0x1aec22d80f70322 0x1d6c39f871f0d8e 0x77c15440898eb2 0x1d9c0d087890592) (w 0x11c2ba4ac39586 0x6643b387a900ee 0x43c0c787890342 0x182448b87e71586)))) (q (q (q (w 0x1fb43f5836d0112 0xd8438e81930fe6 0x1bc426884e68113 0x2b0404486a68aeb) (w 0xd455387f30eba 0x2af455f87ee8113 0x99c22f84770f12 0x12c2da859f0136)) (q (w 0x29da353caa70fe6 0x116c246801b0a0a 0x1b0c36884ef09ce 0x107437587550dfa) (w 0x130454e86e90dc2 0x54c3f787a90932 0x1fc43e387e90e3a 0x1fb43f5836d0282))) (q (q (w 0x1b7c32b46d18ff6 0x240f381d10c2a 0x1b4232bc4ef09ce 0x19c29d84c9085a) (w 0x2aaa368caa70fe6 0x67c3b387e70592 0x1e240a987a9033a 0x1a9c3688193157a)) (q (w 0x19c29d84c90fd6 0xd41b087ed0112 0xd42988aa4806b 0x18244e286ca806b) (w 0xdb4298c45b0113 0x1e2408087eb0d4f 0x1f9422f84770646 0x134c48f809b0fe6))))) (q (q (q (q (w 0x16d42cd859f0fda 0x14cc17b46d1806a 0x1fba3aec91f0b46 0xfd453b49c59576) (w 0x64404083eb07da 0x1aec22d80f7020a 0x1d6c39f871f0d8e 0x1fbc19186090eb2)) (q (w 0x1fa438e89c50326 0x1fb421687f10f8e 0x1fac1b687eb0646 0x4405c875d0fca) (w 0x1822216c7ed0fe6 0x1d2c191875d8eae 0x17d44c587490fca 0x129453649c5892e))) (q (q (w 0x1ff44e287ee954b 0x3542cf85a50b72 0xd4008853d085a 0x247c102442d8da2) (w 0xa92368c5a30a76 0x1cec2ea82ad03be 0x125c2fa87490e96 0x1ff43fd871d0fde)) (q (w 0x167c2d285b50b72 0x134c21687e304d2 0xd4008853d0da2 0xd601a83610776) (w 0x12643fe83150f51 0x1d54328442d892e 0x125c2168a648ca3 0x15cc0d880b68da3)))) (q (q (q (w 0x1fdc3b380290046 0xfe41fd82a90bc6 0x1f9c55882cb07de 0x2aec55f89170762) (w 0x271600589ed06da 0x1d9c3f382cb1555 0x29960c981a10346 0x1fbc3f589c50fd9)) (q (w 0x13242cf826714ca 0x1e243f58ab50b36 0x167c04d845f08ee 0x1fcc01a83610b6a) (w 0x299624b8a6c938b 0x1d5a368c4910da1 0x1d5e30487490e96 0x1a8c1ad4aab8bea))) (q (q (w 0x64c09c87888d47 0x130422d82ad023a 0x1cec37186c50baa 0x125c2fa87490e96) (w 0x111c2dc844d0ffa 0xfe4077444d8b4a 0x3be26084c5092e 0x113439dc25d0b3d)) (q (w 0x2c29e87ef13da 0x1f8c3f587ed06da 0x1d24520845a956b 0x125c22685f501ee) (w 0x11362d285b90ffa 0x1b0c277829108b5 0x1b8437587550dfa 0xf409a45b98dd2)))))))) (q (q (q (q (q (q (q (w 0x68c07b87670f12 0x1b2c3f3845b034a 0x24340c986eb0686 0xc8c13982711576) (w 0x167c13087e504de 0xdb429e87ef089a 0x1c7455a87eb0fda 0x1fcc01a89c50ff6)) (q (w 0x252c2fd4035954e 0x24a649484e6889b 0x252e3a988dd0979 0x24a627f83f91251) (w 0xf9a365c6eb0d95 0x18843af49c587de 0x2a9e30482e51483 0x13fc46c88c90ad1))) (q (q (w 0x19d2464c7f30fee 0x68c53646758d2e 0x179255dc917156b 0xc041704abd859a) (w 0x1fdc1fc88c8957f 0x2b0635684bc9193 0x233c3f34ac38ad2 0x2b1e0d58344958b)) (q (w 0x1ba437587510bf5 0x2b2e33a829a9593 0x64c11580b50ecd 0xaa204ec081013a) (w 0x166a566c031005e 0x187c5614acf84ea 0x187e3fb8a4908be 0x1fec27f871d1585)))) (q (q (q (w 0x16543f583f90c3e 0x125c3f987f7159e 0x155c2aa853d0ffa 0x1fea30fc03506c6) (w 0xfe42b484ff0b6e 0x1d243a587190fd6 0x187c2cf85a50bea 0x1fcc3fb853d092e)) (q (w 0xd8c2ab87fd0aaa 0xb40ef4035806a 0x1fba30fc2a5054e 0x134c5504035806a) (w 0x12f201ac0350e33 0x253c261474988be 0x15a45178456959f 0x1ea2517c3f906da))) (q (q (w 0xbe40a0816302f2 0x3bc2fd848b0326 0x1cfc37087470daa 0x115c36186c70eaa) (w 0xfaa077c7eb06da 0x1ae4262856d013a 0x1d5439f86e10e2e 0xfe422b86c30d8e)) (q (w 0x2b462db8a48813b 0x1c7247ec8fd0c11 0xdb404e845f15a2 0x14f41ed83e10fd6) (w 0x1fdc3f98035081e 0x1b7c399409d8fda 0x2b461ad85b10d42 0x1c7427f8a2f0fd5))))) (q (q (q (q (w 0x10f42208a490ff6 0x14f43f6809d06c6 0x1fdc3f98035081e 0x28be27f84e6813b) (w 0x14cc23382f11575 0xb442ce87890fce 0x179404d827705a6 0x125c3f68441087a)) (q (w 0xd8c3f785530ffa 0x2aee01a809d0aaa 0x2b4e372895f08b1 0x125c55d871d01dd) (w 0x10fc221840f0a7a 0x1fb42a987fd0fde 0xd404e855506c6 0xb442f2409d8fe6))) (q (q (w 0x2aee06982a681df 0x2a8a56ac2050a75 0x29ec3014aa38b6e 0xd8c21e843f15af) (w 0xd6a56cc5570b66 0xfe43f5469d8d3a 0x157a56ec4bd15b7 0x167406c842b06c2)) (q (w 0x2b6404e84d30b6e 0x9bc2ce4ad9806a 0xdea570c97f15bf 0x13d4571c4f70062) (w 0x2b9e29184f495cb 0x2b941fc84fd0ad1 0x1b0c3aa87170fd6 0x14f43f6871d08ae)))) (q (q (q (w 0xd943fb8035081e 0x2742698ad915ce 0x2ba628b85e095b3 0x13ea56ac3bb15a9) (w 0x2b54005837b03ba 0x1674269825d04c2 0x2b642aa83630882 0xd604e84d3006a)) (q (w 0x1f9a04ec5b30bfd 0x6943b34ad5922e 0x2bae37084c295b3 0x2a3453b810308b9) (w 0x1bc426884ef039e 0xec41ad86a10dbe 0x12f445c846308c2 0x1b8436386f90d76))) (q (q (w 0x1d6c3aa873f0e3e 0xfe41b687530eb2 0x2bb628f85e68d77 0x1b7c2ba4aef85aa) (w 0x2a3430a85010aeb 0xec420e80150012 0x22e41f5845708b6 0x1d5437e86b50d86)) (q (w 0x12f437486e10dd6 0x2bb2578c3f906da 0x16942fc4aed859a 0x1cee2db873a95e7) (w 0x29fa57acaf10fd5 0x1f1c3f487e30d76 0x2bbc3f38aed0fe2 0x2bc422f84670f12)))))) (q (q (q (q (q (w 0x1fc43e387e9092e 0x1fac3f687f70fe6 0xef429285830d77 0x25b425e4a7f86c6) (w 0x1fba577c45b15db 0x2bd43f74a7f94fe 0x274524849108be 0x1fb453f87fd0b66)) (q (w 0x160c3f887c70fd2 0xef43f980350a4a 0xd6a53fc7f706c6 0x1b7c1b48af58d42) (w 0x71c264864f09ce 0x16942d681e90b36 0x1c8446c85d70ade 0x1ba437587410dfa))) (q (q (w 0x13fc56184bd0a96 0x85c5284af787f2 0x1c3c39e854f0e7e 0x16943a185d11192) (w 0x1324268859b0dde 0x160c3f887c70fd2 0xfe43f984ff0a4a 0x12442ff454f8fee)) (q (w 0x16943aa86e1097a 0x13fc27388e70dea 0x1c3e3fb83f90fe6 0x153e3f5836d0a9e) (w 0x174239ec2171205 0x2bdc3f548c991a6 0x1fc43e387e9092e 0x240e3fd83bd0fe6)))) (q (q (q (w 0x1c74481854f0ff9 0x1fec3fb83bd0fe6 0xd41b18a7f0fda 0x101c2be454f8fde) (w 0x13bc0f385149207 0x252c30441e789ce 0x294613886009297 0x130a53fc5b30b3e)) (q (w 0x1a8257cc3e9132e 0x15e41ad84fd0aea 0x115c1f783f50822 0x1b8436386f9097a) (w 0x1d4c3ac87550e7e 0x176c154457586da 0x3dc148859b0fc6 0x13b422d84c90392))) (q (q (w 0x1d5437e86c309ce 0x13f437486e10dd6 0x1f9c39d88ce8523 0x12f41fd87670482) (w 0xdb42bc857d0522 0x16e439d87e28d8f 0xf4425e85350992 0x15d430486c707de)) (q (w 0x160c3f887c70fd2 0x1ff424b83bd0a4a 0xdb401a836314fe 0x6bc4d645758fda) (w 0xb344834a7f85aa 0x241e4678917021e 0x18244838a7f0fcd 0x79c37d871f0eb6))))) (q (q (q (q (w 0x1b7c378870109a2 0x11843c4835b0d42 0x15d422f846308ce 0x1fa43f587ed06da) (w 0x14942c187f10f8e 0x171c2b083bd0fe6 0x29da2bac3630a9e 0x141400d841d0822)) (q (w 0x139c27783e708ae 0x1d5437e86b50d86 0x2bbc37486e10dd6 0x27da350c36d097a) (w 0x256c54582ad1222 0xbe43f38917034a 0xc5418d85a50b2a 0x1ff43d485ff0c0a))) (q (q (w 0xdb435084970932 0x1d9c26487ed0e3a 0xf6420387eb0a6a 0x1fec51e83ef07a2) (w 0x1fc43e387e90aea 0x153c1b187f3006a 0x15d6510835a8a9f 0x1fba35ac9990989)) (q (w 0x1bac36c454f8a9e 0x1b6652086088d87 0xfe41d38a831171 0x117c3f586bb06da) (w 0x1fcc2c187f71492 0x1aee24b87ed0b6a 0x15e42f083ef0e91 0x1b8437c84e709fa)))) (q (q (q (w 0x1d4c3ac87550e7e 0x12f414880a68dd3 0xdb42cf86c707de 0x241c3f340a78fd6) (w 0x119c2f2878905aa 0x1ba430480a708be 0x166c26487eb06da 0x149435d84970fe6)) (q (w 0x1fb42a785b5006a 0x29c52887fc814f 0x153c2da859f006a 0x152456140a78fde) (w 0x245c13388ce8523 0x14d403583ba8b6b 0x1b64170406b8a6e 0x2bdc1fc82908d77))) (q (q (w 0x17b4473429189fe 0xa461b682911252 0x1ff22f6c9b10df1 0x1fa43fb82910e1e) (w 0x166c26487f10f8e 0x1ff2148c7f306da 0x1b1e24884970bfe 0x1fc43e387e90d42)) (q (w 0x1b6646e86f48d43 0x28f41f786a10fdd 0x1fcc3f5871d0522 0x166c26487ed0ff6) (w 0x14d2053c035014e 0x16f40534291874a 0x238426140a78a9e 0x1824537848a8a9f))))))) (q (q (q (q (q (q (w 0x55418682f28b7b 0x1ba61b683e68d43 0x1742375c36d1171 0x1fec572871d09fa) (w 0x29e38c80a68deb 0xa9237cc5170af1 0x1f9237dc2a7005a 0xb2c2f2470f85c6)) (q (w 0x1d4e1938a2a8e93 0x7e20fdc1bf03f5 0x137428841f9837e 0x16c627085b08a23) (w 0xeda1bac34b06e9 0x137428943b7869a 0x145626e85148a27 0x95a2d7c4e10b5d))) (q (q (w 0x70412a42578382 0x94e0e0825284ab 0x15420e8c1bd03a1 0xd3c212455189be) (w 0x108e1a78422884b 0x74a0fbc1bf03ed 0x70c26741d3837a 0x13360e184cc899f)) (q (w 0x292a268c1c309a1 0xc7c49247598126 0x237619089228eb7 0x2482470ca1710f1) (w 0xcec4d748e78382 0xed61a683b4920f 0x29da488c3231325 0xd3c5464921869a)))) (q (q (q (w 0x185630a80089247 0x2230bc6170011 0x1844004460f8c1e 0x2630980088c23) (w 0x71a02cc62500b1 0x19240e346138c8e 0x191e32581c68c4b 0x71a324c64d038d)) (q (w 0x1a1c19241c78c9e 0x193634283248c97 0xc92327c6890649 0x1a6c1ad43258d06) (w 0xd6e34f835a8d07 0xf3a1c7c6a9071d 0x1abc1e746858d66 0xf3e35883ce8d0f))) (q (q (w 0x182221dc6c10875 0x1d2c32146098ebe 0x1a1e3a586868c87 0x10ea1c7c73f071d) (w 0x1c7c342443b8e7e 0x1663aa80588d0b 0x18ea317c6970c5d 0x1a5c322463b8d2e)) (q (w 0x1a263a186ee8c8b 0x18d2313c7430c4d 0x1d0c32946358e86 0x196e3a1865a8ca7) (w 0x183a192c7430649 0x1d14312460f8e8a 0x1a0e3a286828c4b 0x191a308c7370c21))))) (q (q (q (q (w 0x1cdc34e46478e6e 0x2638a80088d2f 0xd6a324c7150c91 0x1b7c367435b8e2a) (w 0x185636f86148d37 0x18da34ec6df15e9 0x1a2c31f46378d16 0x196634586588c7f)) (q (w 0x19aa330c68b0cc1 0x1a2c30b466b8d16 0x133e1a884ce8c2f 0x1342266c3510999) (w 0x136c26744d186a2 0x133626d84cc899f 0x25c2268c4db09a1 0x364215468b8282))) (q (q (w 0x1aa61d786e88d3f 0x28f2357c6d30d6d 0x52455f46b18aba 0x1b0617e83328d67) (w 0x29c2367c6d30eb9 0xe1c47546df875e 0x141428388ea8dd3 0x1bbe03382088a0f)) (q (w 0x1a3238ac20905ed 0x23f42b6471f91b6 0x17544b184588e6f 0x1d0e4b283ec8e7f) (w 0x29823a2c04d1245 0x11042d1474b887e 0x266c24744418b3a 0x1d7e0a581f68eab)))) (q (q (q (w 0x298a492c55d0af1 0x1d7c3054929941e 0xf2c34e897b0cbe 0x13c1b783670422) (w 0x14a42978489091e 0x283c36183e907ce 0x1fc4531890d128e 0x1d7e1d787c70fd2)) (q (w 0x18624adc15505e5 0x254424643038606 0xc0424d81490bf6 0xdbc1b3869892c7) (w 0x264e264852892e3 0x10aa226c44d0669 0x7ac30c499981a6 0x26c638f8336935f))) (q (q (w 0x175a4fbc68d127d 0x8ac27e83370d22 0x167a348c57d0af2 0x28861248a17881e) (w 0xa9a515c00d02bd 0x29261348a418226 0x292e2f184f10549 0x15fc29e822b0899)) (q (w 0x1cda226c5170af2 0x25bc2fc4a518a7e 0x2141b883ea94c3 0x29be210892086e3) (w 0x116253bc6af0911 0x1cfa53fc48b1336 0xebc311473f8202 0x1b0c37e46238a7e)))))) (q (q (q (q (q (w 0xebc1b684e70912 0x2a3638f83329507 0x17d2530ca610eb9 0x25bc244858b0a4e) (w 0x2bd60808458957f 0x1cfa57bc0290021 0x275c2ea473f856e 0x169c24d830513af)) (q (w 0x2bf61b3892095f7 0x16942c54aff86de 0x2c0e34e87009603 0x1752582c55300d5) (w 0x1a5439c83331402 0x1442583c6cd12c2 0x1b22288c6250dfe 0x132c22b8529141e))) (q (q (w 0x2c2620d83af06da 0x2c2e2a5854911d5 0x1fb2586c53f0ad1 0x145c5724b0f8836) (w 0xab42d285e49623 0xbfc4624b138bf2 0x2c5e1b684e6962b 0x248a54fca9f0911)) (q (w 0x22e41f4836f009e 0x1fc41d7875f0a5e 0x1d7438383f90f8e 0x14d23afc90d0d7a) (w 0x2b6449f4b1987a6 0x15ec2bc822b080e 0x115c0a5897095b3 0x166c124840f05c2)))) (q (q (q (w 0xd8c0fa84c90882 0x1f9417c852d0a52 0x1b44301853d0ab2 0x124424a84390d8e) (w 0x16943e387e90fe2 0x8442a846c7875e 0x1324388852f0a52 0xfd41f8859b0d2e)) (q (w 0x122425e840f0822 0x1b4c38389410d8e 0x1d74486862112be 0x1fc41d7860912b2) (w 0x16942b087fd0fd2 0x1b1e29e89928aa3 0x1a4c3b3894111d9 0x1b462bc8ad9080e))) (q (q (w 0x108a388c19f1309 0x10b430244238aea 0x2f430b442d8922 0xebc296848f00a6) (w 0x23b62488a108aeb 0x115c24483e30979 0x24344af86d31282 0xdd24c9c9590eba)) (q (w 0xfe41f488b90032 0x2b664a084bc86eb 0x264a58dc3f91295 0x185c3524b1d8836) (w 0xdd4210804d0032 0x122424688b907d2 0x12ac1b1437587f2 0x103c24446a58952))))) (q (q (q (q (w 0x14d41d28488963f 0x29c269840f1643 0x2c961d78ab09647 0x1b7a593c36108f5) (w 0x111452c4b29961e 0x14a4264859a94b3 0x2cae1d7875d0e0e 0x174a596c1a30665)) (q (w 0x71c286856f03d2 0x17d42a585490d3a 0x25bc30e846f08d6 0x1d745318b1b118e) (w 0x2cbe1fc85a712b2 0x2cba598c53f0be9 0x8b44754b2f892e 0x15a42b6850d0a16))) (q (q (w 0x1254531861d07f2 0x22dc48e4b338926 0x1e240da81b30fce 0x131424c84730f52) (w 0x2c6a45bc1930986 0xc6c1a24b358e3a 0x2ccc11587e7166f 0x1874508853d0ada)) (q (w 0x24344a088b714c6 0x1ea424883f911b6 0x2cbc3fe8b350932 0x1fc43f487c70ff6) (w 0x2cbe0f181c6916f 0xbca599c4fd0ce1 0x2c743f64b3584ea 0x1fd259dc71d1673)))) (q (q (q (w 0x1fa429e85530aea 0xd9c3518a110f8e 0x106c22c845706de 0x1b2c36187070fda) (w 0x1fa43f8890d0eba 0x1ff424984950922 0x22dc3fb8b3b092e 0x154c50845758e3a)) (q (w 0x2cee269806a916f 0x15ea59ec35d00d5 0x2c8a59fc57d0736 0x15fa591c4d3167a) (w 0x1341f64b3d8482 0x6c490860b091a 0x1bc4268845b09de 0x12f41f8869d12f6))) (q (q (w 0x28dc36986bd1282 0x25643ae890d12be 0xdb44c98411083a 0x1c645a1c7f31683) (w 0x1fc4292803506fa 0x15d43fc87c70fd2 0x1c743f68993081e 0x116c00a83ec968b)) (q (w 0xfc44918b4786de 0x14b425e805307ea 0x1c1c35e8941091a 0x1d74486895f0da6) (w 0x2d143fa83af12b2 0x264c3e387f10a7a 0x1fca5a2c71d0fda 0xdf40358b4109a6))))))))) (q (q (q (q (q (q (q (q (w 0x1fc429280a706ba 0x103c3fc87c70fd2 0xdb42674b419326 0x14c5a4c3ed0a5e) (w 0x1bc45a3860b009a 0xfd41f8869d12f6 0x1af44a0848d097a 0x24344af86d30e0e)) (q (w 0x1fd41d789590eba 0x10742088b451682 0x1fa43f887ed1326 0x2d0638e85750f8e) (w 0x14d25a2c8cd0fe9 0x16c42e84b4b89a6 0x115c24188b8969b 0x133c3af8b44969f))) (q (q (w 0x1a7437887f90fe6 0x13f41b687e90fe2 0xd9c1ad8731169a 0x231c35e8b4f06ca) (w 0x1fc44ac890d12be 0x124c24b84950fd2 0xdf42a886f48ebf 0x132426786f10d3a)) (q (w 0x154c3fa83af0a52 0x12543f487f10a7a 0x1fe424b87fd0926 0x1fb43af87f70fe6) (w 0x1fec2ba8b410e3a 0x1d743838959118e 0x154418e86048aa3 0x1ff424c87a90922)))) (q (q (q (w 0x1fd22a8cb41092e 0x1bd629e85530a5a 0x181421682f90e1d 0xfd4491804f0dea) (w 0x12145a383e707da 0x1c1c35e84570906 0x1d74486862112be 0x15441b6860912b2)) (q (w 0x1fc43f6875f0fee 0x125424887fb0f8e 0x15d45a084970ffa 0x16ec2ce44858e3a) (w 0xf141e083e68aa3 0x15d60e884ee8783 0xf9c02880150c2d 0x304212401587d6))) (q (q (w 0x94a212c45708b6 0x6dc1a246f58516 0x1d7e18b89f88e1f 0x129e34b86dd094d) (w 0x27e234bc40f0b35 0x9041a346dd8636 0x1441db49f9836e 0x1cf21dbc3eb07ce)) (q (w 0xf2e2b4856f0796 0x1864381473d89fe 0x121624287ee9683 0x2d162fc89370981) (w 0x2d4619989430981 0x157a598c5a71661 0x2d4e5a5803506ba 0xe5627d839509ed))))) (q (q (q (q (w 0x1c42569cad30981 0x288c497471185fa 0x2d2c1e9806a9447 0x194c0e84b5589a6) (w 0x2d6613882f496af 0xe7c4974b5b85ee 0x56417a43998732 0x1c641d28b1e82b3)) (q (w 0xdb422b4b1f96a6 0x2d7e207845696bb 0x133a2e6c5cd0bf1 0x15242b44b618d12) (w 0x146426b4b6387e6 0x2d962a9892f00d6 0xcca5b3c2670549 0x178a5b4c8df1402))) (q (q (w 0xccc2fc82ad0b4a 0x1bb4371869512de 0x145c22683ef0986 0x2dae1fc854e889b) (w 0xede1db86ab12f5 0x15b2355cb030a25 0xb2c1a048fb91f6 0xc0456484c296db)) (q (w 0x15642ff4b6f894a 0xaac13782a896e3 0x2dd608a81db16e7 0xab45bbc45f0bc9) (w 0x2dee1998a6d16f3 0x12f25bec2ad0bc5 0x2b925bfc49d08c2 0xd8a5c0c4f50726)))) (q (q (q (w 0xd1a5c1c47908ee 0xf644604b8585aa 0x147451f48c1888a 0x2e262e085e0970f) (w 0x10cc23183cb09fa 0x1fa43f884c3098a 0xb542f344338bd6 0x2e3617f83329717)) (q (w 0x178a5c7c2ff127d 0x180a5c8c5c1058e 0x2e562e08b938626 0x2e5e309865b03ed) (w 0x2e664ac87290b15 0xaaa5cdc517147d 0x5422e4b9d84ca 0x24843fb836f07f2))) (q (q (w 0x16442d280c315d2 0x1f1c27184cd0b16 0x1a7437886a30836 0x2e7e3f487f1074e) (w 0x6c2f084fd09d9 0x2f42fa89210b4a 0xdb429a845d0a7a 0x122c5cf87f309ae)) (q (w 0x1b0c51b8729074a 0x29cc3a386bd0d96 0x118446d890d12b2 0x1fc420d8b1d08c6) (w 0x14943fc84850f8e 0x2e863f787fd092e 0xbca5d1c2c70bc9 0x1fb25d2c31104b2)))))) (q (q (q (q (q (w 0x17045744ba19742 0x17842668b00974f 0xf2c34e84fd0de2 0x10cc25b8b4f06ce) (w 0x1fa43f884950926 0x106c27185eb0a4a 0xf2e5d387f707f2 0x12242318461173d)) (q (w 0x1ca41e58b1d0916 0x1c5c35e86cb0d86 0x236c48689590dc2 0x1fe43f784850836) (w 0x180a1e5cba10a4a 0xf2c3f64433863a 0x163c2d284328797 0x118c3518015017e))) (q (q (w 0xdb422b845d096a 0x1f1c3f487f10836 0x1ea424984950922 0x1af45d087ed0932) (w 0x2564394890d0d96 0xf2c3f987f90fde 0x1fdc27e892e9603 0x6c1f783f909da)) (q (w 0xe9c3518921002a 0x11742318461017a 0xdb458e848b0912 0x1f1c3f487f10836) (w 0x243436186cb0d7a 0x1fe43f78959146e 0xf2c3f98b010fda 0x2ca43fc43cb9742)))) (q (q (q (w 0x1ff43f784970fea 0x52c30b4b018796 0xd9c24786a3009a 0x1f943f680190836) (w 0x1fa43f88493085a 0xdd2594c7f90f8e 0x1b7c58d841b0702 0xfa429e85411652)) (q (w 0x1fdc1fc88b90ad2 0x1f1c3f484e30a2e 0x13f458083af090a 0x1b0c35e88db0e2e) (w 0x1fbc1e587f5121a 0xdb43f643758ff2 0xdd43f984cb09ce 0x1fd43fc8959146e))) (q (q (w 0x2c021bac4fd0796 0xdd61ba84851712 0x1fe21c0c41514dd 0x125c1ba845f1672) (w 0x99400843cb8fde 0x2c0617f898494df 0x2ca6260894f0919 0x14f43d4831d0c0d)) (q (w 0x2c6c2b484910932 0x236c3fb871707f2 0x1fbc27e85d90a2e 0xf2c3fe837508be) (w 0x24bc3fb4b39890a 0x15fa5c4c3ef07f2 0xbc52e4b9f87de 0x1ff459c8b909743))))) (q (q (q (q (w 0x2e025d3c4850796 0x5040c84ba989b2 0x2045d6c0f71757 0xfa422c848f0326) (w 0x1af436586c3098a 0x2ebe46d890d0dc2 0xd8c3f286d10fcd 0x296421682f90636)) (q (w 0x117c1cc85530c0a 0x10b624c87a90922 0xd9c368c1031241 0x1b2c5a7845906de) (w 0x1fdc4868baf0d7a 0x106c58e8493085a 0x1f1c3f88b890fda 0xdd422f87f90fde))) (q (q (w 0x1f8c59c83cb0ffa 0xdd459c8ba9174e 0x10b620d8b5c8797 0x1fcc48686cb0fda) (w 0x1fe43f7845f0796 0x224216437586ea 0x2c762698b808797 0x27259cc5b71745)) (q (w 0xd628d803516aa 0x1ea204ec2ff0899 0x124424c8603063a 0x2e2635684c296ab) (w 0x1c2a5d3c53d0c01 0x99c1794ba99282 0xfd41f88744975f 0x12f45a38a9907da)))) (q (q (q (w 0x1b2c361836d075e 0x1fcc3fa86e10d7a 0x145c05388db121a 0x12143e387f1073e) (w 0x103c58d87f706ea 0x117c24b87ed1326 0x2c741be8b428e8b 0x1fa43f88525014e)) (q (w 0x103c1ba85830f8e 0x2d225a1c45f1326 0x1a74029804d0de2 0x2a641fa83f11246) (w 0x1b0c38384bd168e 0x1d7437086bd0d96 0x1fd41d788db121a 0x264c20887451686))) (q (q (w 0x1fa43f884970fda 0x117c1ba85830f8e 0x264e1fc8b0c8e8b 0x13541b68b5f0b35) (w 0x9842cf4b498fe6 0x1d143f74b5f8b6e 0x23bc27347458ffa 0x115c2ce86c90992)) (q (w 0x10f4215836d01b2 0xd405387f3081e 0x16cc22f84fd073e 0x1b2c5a740358fda) (w 0x117c4868b430d7a 0xd458e87f306da 0x1fb41ba84850e8a 0x124450287f6969f))))))) (q (q (q (q (q (q (w 0x16cc01a8b43169e 0x1fb41ba8745090a 0x2d5458d40358fde 0x16cc22f85170fee) (w 0x2d0e1ba8745090a 0xfbc3fb86711655 0x1b7c25e8b1b081e 0x1d1424285b308be)) (q (w 0x1fd446d86e106ea 0x16cc5aa8b43006a 0x2d241ba8745090a 0x117c48686cb0fda) (w 0xdd43a284850b66 0x2c8a01ac7ef006a 0x264c2b487f50a7a 0x1fdc38b86c307f2))) (q (q (w 0x13f428b88db121a 0x19c624b8375090a 0xcbc0c983490fcd 0xfe42b784c30456) (w 0x164c590434985f2 0x12122c9c0a7081e 0x1a723a2c3750b6e 0x12242318461074e)) (q (w 0x166c378840f08ae 0x13242c1852509a2 0x13400b86989643 0x104420e83f507e2) (w 0x1b7c3548a9907da 0x1b0c35e8497075e 0x164a595c36d121a 0xd243fb45938a3a)))) (q (q (q (w 0x17d42fc853d0b26 0x1fd459085a50bb6 0xdb427384ed1656 0x1d1c36586c3146e) (w 0x25643f986e10e2e 0x13f433888db121a 0xdd43e387e90fe2 0x12121a4c497090a)) (q (w 0xd243a280350bc2 0x164e2db8ae88693 0x1fbc3fe83490fd9 0x15a413b8ba68693) (w 0x17941fc88db0e2e 0xd42d985e109fa 0x19c6242834906ea 0x1fd426a86970dbd))) (q (q (w 0x178433887f70a2e 0xd241ba80350b66 0x9dc3004697890a 0x1fba590c5530e8b) (w 0x19c43fb8b210d2e 0xd41a485b30bca 0x180a338c48506ea 0x19c4248869784ee)) (q (w 0xd41a485b30bca 0x167201ac48506ea 0x1ea21a4c59b0d3e 0x15541b143758356) (w 0x19c617c8af2890b 0x179234fc46715e9 0x6742614af585aa 0x1ab42b64b21880a))))) (q (q (q (q (w 0x2d0e0ce87669657 0x12ba469c8d30981 0x8cc30c4b4986be 0x1ccc2d74b4f845a) (w 0x10f423e4b558d3a 0x2ec6061860a974f 0x154c1cc8a5906c5 0x29661ae8b268733)) (q (w 0xa9a593c1af068d 0x9ac17b4bb3821e 0x23ce47985d6976b 0x167a333c66704a5) (w 0x1312338c2f30ce2 0x13125dbc5690d5a 0x1345d84bb988ca 0x7d60fa852e9763))) (q (q (w 0x13125ddc7390ba1 0x100428588c99192 0x2efe365872a977b 0xcda5e0c037023d) (w 0x1a3426285d70ace 0x256446d8941118e 0xfbc4714bc3921a 0x2f1e356856e978b)) (q (w 0x11625e4c4050966 0x106c22b4bcb8836 0x2f3e48f82f2979b 0x2f462d3841b0e7d) (w 0x95a5e9c67d05c5 0xd43f542578cca 0x2f5618c8342806b 0x180a5ebc5c10bc9)))) (q (q (q (w 0x2f6e18c8bd98b82 0x1aa25eec5c10c01 0x180a5efc3af14ee 0x16ec3004be18b76) (w 0x2f9631082e297c7 0x2f9e1b183df0af1 0x15642ff85d90af1 0x2fa613d86008bb3)) (q (w 0x2b262528ac90981 0x1fac1fc8ac10add 0x8ac18b87a9094a 0x2b0627e83470686) (w 0x1f940a48b0f1539 0x6ac3d484a50616 0x18742b7822b0682 0x2b040c984c50dce))) (q (q (w 0x1fb2587c4fd07f2 0x2c8c3f98beb95e2 0x1fa43f88b0f0ff2 0x2d8c370894d0f8e) (w 0x15a429e89930fea 0x18740d587a9094a 0xfe40c984c50dce 0x177c56084fd0fd6)) (q (w 0x1ff43fb87ef08be 0x177c1cf85228bbf 0x101459584b28bbf 0x2c3e13f85e29583) (w 0x1ea4591c4a51689 0x2d8e17c81930356 0x2fb6252819d1689 0x37c07e83b30c29)))))) (q (q (q (q (q (w 0xe0c09281231562 0x1d43434bef871a 0x2fbe5f786a30752 0x1fba5f8c1b10489) (w 0x1fac58e87f317d6 0x2fc65f8834297d7 0x1fe25f9cb0f0682 0x103c20d82971552)) (q (w 0x258427c869f0392 0x1bb437087f30cea 0x2bbc25e836506da 0x1fac24b810107f2) (w 0x1f8c3c487ef0fda 0xab42ee82cb05aa 0x117c3fe87f717e6 0xc1c47542978bbe))) (q (q (w 0xffc200850d0b5a 0x15b42b585f50bf6 0x1b9c371861d12de 0x6dc3d484a50982) (w 0x1fa43f88ac10ece 0x2aa60c9822b0f8e 0x94a465c4ff1195 0x162c2c68419050e)) (q (w 0x184c3798665099a 0x1434129cb0b0c32 0x174446c85d50602 0x27444b788c70bf2) (w 0x130437086e30dca 0x2ef40d587a9094a 0x1f1c3f487f10b4e 0x152c29f8193006a)))) (q (q (q (w 0xaf40dc87888833 0x10042028b0b0ece 0x23642eb856f0b5a 0x231c58e87f309fe) (w 0x130437386e50c3a 0x1fe40d587a9094a 0x2aa429f87f50832 0xd041a1822b0326)) (q (w 0x1fdc3e387e90fe2 0x250456e466588be 0x1ea425285f90ea2 0xbe43fc83170b4e) (w 0x1fcc269859c9553 0x231c46c827104fe 0x129417c85f90e9a 0x10ac52487e28e9b))) (q (q (w 0x1f942cf8323087a 0x1d342d2830b04e2 0x117c3fd8aa9006a 0x2aa656d856c8e9b) (w 0x14fc2fd874f0c3a 0x1ea4252874d0fea 0x1d3617c822b062e 0x14fc2a48beb0fe9)) (q (w 0x1304371896f0bf6 0x1ea42d384a50ff2 0xd1c0c981ab16c6 0x1fc433282f90e9a) (w 0x117c3fb87c70fd2 0x1a843f246658ff6 0xb0c13787e30646 0x7c4295474d806a))))) (q (q (q (q (w 0x14ac1d681f68e9f 0x16b45858aa8875b 0x175c2ea850d0a16 0x1b9c372861d118e) (w 0x2aa63e387e90fe2 0x1ea42528b1d95ba 0x117c1a2822b0e9a 0x175a3a6c7f7055a)) (q (w 0x231c55485fb0aca 0x2ef637186e512de 0x2fbc3fa4beb95ba 0xe945a9864d0fd6) (w 0x1a8c11c80750d0a 0x189430c81c70cc6 0x17ec2b382130602 0x1fcc3fc8b0b1552))) (q (q (w 0x143428585a70b5a 0x231c2eb85d509fe 0x1b8c372863b12de 0x129456e86ed0dce) (w 0x4cc3c481ab0f52 0xab413b874d0326 0x177c14b87fb0cca 0xd43e387e90fe2)) (q (w 0x117c19387fd0fee 0xa5e2d68b0a8267 0xc04286850b04a5 0x17542e888d9060e) (w 0x169c2fc8b310bea 0x1b8c4b786e113a2 0x17d2129c6e5118e 0x175a20cc5a70832)))) (q (q (q (w 0x1fd22efc50d057a 0x1a141d28b53075a 0x15ba1d6c23900ea 0x15ba326c4010a16) (w 0x193414b850d15b6 0x17ec2d285e50ff6 0x1b8c30e896f0bf2 0x1f1c3f487f10dce)) (q (w 0xd0c17c83470456 0x125c3f7466595ba 0x19944d6871c8e9b 0x179a332c7f70e9a) (w 0x2b762b78adb89fa 0x18740d88767080a 0x8ac0c984c10dce 0x2c7c3f74b538682))) (q (q (w 0x106427f87f90fe6 0x14fc3fa8b530ff6 0x1d9c2028ac10ade 0x1fdc1a0822b0362) (w 0x1b9c30e86e1129a 0x64c26086e312de 0x2c7e3fe81330cca 0x1fbc5a9c1490915)) (q (w 0x175c20782b7064a 0x184c1be850b014e 0x6bc3c485df052e 0x17943fd84190ff2) (w 0x169429f854b0fea 0x6ac5b185fb0f52 0x25bc4638b1f05f2 0x1b8437186e5129a)))))))) (q (q (q (q (q (q (q (w 0x1f1c3f487f10982 0x64c19387f7006a 0x10663fe81330cca 0x2c7e3c484670fd9) (w 0x4cc3328419035e 0x12941ba44198ffa 0x1ff4332841906eb 0x2c743fd41338266)) (q (w 0xab41a2822b05a2 0xb445f587fa8833 0x1d34156841905f2 0xb5458f44198fee) (w 0xeb220cc4190e3a 0x1a8c331865b099e 0x189430987f30de6 0x142c2b385ad0c32))) (q (q (w 0x1fe40f5856509fe 0xc0412985d70baa 0x1ea438288c70426 0x1b8437386e51552) (w 0x1fc42608bbd0356 0x1fdc01a87c70fd2 0x64c15683270ffa 0x4cc20c82d10ff6)) (q (w 0x4cc20c83750ffa 0xb443fd43758ffa 0x6bc3c4837508e6 0x4ce3fe81330832) (w 0x421bac4d315cd 0x13521d6c02d01a6 0x10660ff822703b2 0x126440b83150f55)))) (q (q (q (w 0x125c5804567892e 0x1c760fe82f48ccb 0x20523a6c59f1025 0x6743d54aa98576) (w 0x2c760ff82f69603 0x8925b1c71f0eb5 0x18c40714bbd83e2 0x2a7420e84110c16)) (q (w 0x19140b7806f02da 0x2c2a318c4c10dda 0xbda5f5c50b0a1a 0xaec5a84bef8406) (w 0x8fc4084b5188e6 0x2e3a5f9c3f90ed2 0x1c425fac2ff125a 0x9c417b4bf78932))) (q (q (w 0x236c17e89f697f3 0x2fee24b881693ef 0x166a5fec4991539 0x89a5ffc447087a) (w 0x8fc1124c01811e 0x30160ff82f49807 0x301e2788577044d 0x8a2604c43d0855)) (q (w 0x30361008c0b83c2 0x2672607c2710c05 0x89a4cecbcd0836 0x55417a4c11847e) (w 0x174260ac1ff1827 0x10f44cc4c17918e 0x24f64b0893c9833 0x2ac260dc0831245))))) (q (q (q (q (w 0x253c2444c1d87f6 0x1d0c2164c1f8982 0x1d54216474386da 0x266c22b47558836) (w 0x9841784c21891e 0x14dc1ea83ba9847 0xd7c2404c258a76 0xe3c372447f88fe)) (q (w 0x120601d81a1098a 0xc5c613c2cf0685 0x30ae11d87e29853 0xd0a616c26b05e5) (w 0x2a1c0584c2f862e 0x175c47284ec950f 0x30c615d84ff11cb 0x30ce13085b70b39))) (q (q (w 0xbc261ac1b1068d 0x1da261bc2f501aa 0x266c2444c3987f6 0x20441fe87689337) (w 0x2bd62d28af49877 0x28fa61ec1c90451 0x14f42b64c3f8a3e 0x310e29c87171883)) (q (w 0x24fa622c5770449 0xa8417b492d925a 0x31260688010988f 0xaa2625c1fd16b5) (w 0x8f40dd4c4d83ae 0x31460d18796989f 0x92412682f71039 0x31561cf84f898a7)))) (q (q (q (w 0x131a62bc4050ee5 0x12ba263ca350d5a 0x3166301860107be 0x178262dc24d0b1d) (w 0x1c9c2c74c5d88be 0x3186126829298bf 0x318e1a884db13c1 0x13bc29787070ded)) (q (w 0xa401584fa98cb 0x31a6393859098cf 0x31ae005800f022d 0xaa415281151891) (w 0x276e4ed85f698db 0x275e2d3847313ad 0x42547c3ef151d 0x31c60848c6f821a))) (q (q (w 0x2782242c9c90909 0x5b2037c06f00e6 0x1632039c14501be 0x16cc1a44c738996) (w 0x16cc2ce809b17fe 0x14dc1ea853a8137 0x31d61fe856e87ab 0x20da5dbc3f9176d)) (q (w 0x2ffc1a44c7794ca 0x31ee25284c098f3 0xfa263ccc7915c1 0x268435c4c7d87f2) (w 0x18224d0c36d0dd6 0x31fe17f8a1d943a 0xe9429e88fb1171 0x23ee1fc853b0a6e)))))) (q (q (q (q (q (w 0x320624c8acf0919 0x197e0fb86150cbd 0x320e3bf823b1081 0x321641083231011) (w 0x892357c6af07d1 0x2a72643c1fd0126 0x18457b4c8988ca 0x2a72030c2250446)) (q (w 0x6341124af78836 0x323661b80609917 0x276c2e94c8f85ea 0x324613d859c93b7) (w 0x1572649c0950021 0x15ec2bf8c9587b6 0x3266173859c992f 0x4da64dc3af106d))) (q (q (w 0x11943aa4c9d88be 0x324441a83af1082 0x149426a883b1066 0xb3c169884304de) (w 0xebc1fd8c80993f 0x50464f88369943 0x9dc13782f3059e 0xb3c40083231032)) (q (w 0x328e0498c92993f 0x246264fc2c5193d 0x6b43b6883307f6 0x119441a4ca58322) (w 0x32a61378c90994f 0x1db4655c1491941 0x64c0d381ad0f5e 0x234e46985d4995b)))) (q (q (q (w 0x210a657c19d1941 0xfec57c4cb185a6 0x9bc13b8a429967 0x1f9a521c8010646) (w 0xb3c5218cb583ae 0x14f42678528996f 0x20fc4bd85790d12 0xfbc1fc83f507e2)) (q (w 0x12f427e85ad0b4e 0x231c37085d70baa 0x1b5c36a894d141e 0x329c65b81411532) (w 0x125c1d782d31086 0x20c41568833106e 0x327c27182cf1072 0xc8c4c588189973))) (q (q (w 0x32d4562880103b2 0xfec1d78af8996b 0x504650883695f3 0x7f448f86709977) (w 0xd9411488410066 0xf9c3f3840f0836 0x32b41d788190912 0x265465d8835106e)) (q (w 0x1b8c4b786e1129a 0x1db441983fb0986 0x1ebc2528193035a 0x9a426c4671834e) (w 0x1f9c65184fb0556 0x19c2656c3231002 0xb3c09481310312 0xe541bd41299972))))) (q (q (q (q (w 0x19c627d802b0263 0x32e42928a5309b2 0x327425e4cbb993e 0x26543d786e101ca) (w 0xebc57c83e9033a 0x1db41fd8837092e 0x32ec5628ca30122 0x20cc04081291032)) (q (w 0x297409b4c9d859e 0xac65182ab019a 0xc8c65688010fce 0x32e40948525193a) (w 0x112015c2cf193e 0x32b43f383970122 0xe5c27c4c9d8042 0x2b1404880450746))) (q (q (w 0x8464e88191976 0x327c29282cf0056 0x328c56240219972 0x8408781090057) (w 0x7f440c4021859e 0x200400882290646 0x43c0868109158a 0x13f465385d6993b)) (q (w 0xb4c1ca8ae51086 0x8a40f8852f0992 0x20cc41b83af055a 0x283c46387e7059e) (w 0xebc54c86d70daa 0x6440a08833106e 0x32e40948021193a 0x23fa010c2cf193e)))) (q (q (q (w 0x1f9a094cca5194e 0x2b643a048ff859e 0x20dc2ea83fb092e 0x1db441982ad194e) (w 0x327616788ff0122 0x26541f48aff07d5 0xfec24b84bd0dc2 0x20e46538835106e)) (q (w 0x134c27d4aff8f9a 0x32742d68afe993f 0x328c05c88330102 0xb3c47f80910eda) (w 0x20ec1b6883495ff 0xb3c57f8cb0993b 0x329626984f695ff 0x10744904cb1996e))) (q (q (w 0xdb428283e708ae 0x13f4658883b06e2 0x169c2d685d71082 0xb4c4218129194e) (w 0x1b944ca8961118e 0xfec24d84c30dc2 0x20cc41b87af0eda 0x64c0d381ad106a)) (q (w 0x20e41568aff0322 0xb3c010883d0f9a 0xc8c16288008253 0x8a457fc1ff1032) (w 0xbc440c4cb1859e 0xb14400832304ee 0xb3c13788ff0436 0x2bfe1678afe996f))))))) (q (q (q (q (q (w 0x20d465cc36d1065 0x2bfc65b82249977 0xb3c010883d1962 0x32d441d402191fe) (w 0x4a40c6802091ff 0x20644c58a428043 0x43c08688010646 0xbc2010c2cf0042)) (q (w 0x2064094c26f04ee 0x2bfc16788010646 0x32c606b859e95ff 0xb3c3f382c515fd) (w 0x32de1b284fa95ff 0x2c241d78c211076 0x329c41a88330836 0x32fe2d18840997b))) (q (q (w 0x1b5a644c41b1911 0x2be44c64cc191e2 0x60c1794cc38102 0x32f2662c26f04ee) (w 0xebc29e875511fe 0x329c4198601106a 0x9dc4218a430282 0xb1441e827b05a6)) (q (w 0x13644208021108a 0x330a47fc2cf15fe 0x10fc2154aff8932 0x180c661c59f197b) (w 0x9ec13b8a4302b6 0x206441b88ff04de 0x211416288010646 0x2be2010c2cf0042)))) (q (q (q (w 0x69435a48ff8932 0x207c232836d07f6 0x27643ff4a43863e 0xb14010831f0642) (w 0xc7c09487fe998f 0x2a6a664c0210642 0xebc169848d12d6 0x67c66481ff101e)) (q (w 0x233c0a088050932 0x1ffc0aa87ab1012 0x841908cc7063e 0xfec2028864919f) (w 0x125c24c87c49537 0x332e0ea82289993 0x1dac3d68ca11041 0x574666c827103a))) (q (q (w 0x56c6664ccf8282 0x333666780110282 0x1e22667c2c5119d 0x258a668c7a90332) (w 0x11cc3c24cd3875e 0x11cc3cb4cd58f86 0x32843fa4cd7910e 0x336e1fd86b499b3)) (q (w 0xaaa66ec405152d 0x2b540ea8cdf84de 0x338e0d08cdc99c3 0x245440c83231001) (w 0x201457c876899cb 0x2be43b54ce7901e 0x339c191881d104e 0x33ae24c87ac99d3))))) (q (q (q (q (w 0x782676c5530af5 0x33be1128223012a 0x133a678c0fd13bd 0xf9a679c6190de6) (w 0xebc1f44cf5875e 0xaac176822899ef 0x13045d4852e99f3 0x203a5d4c499075e)) (q (w 0x1f0a67dc83d0642 0x33f63dd878519ba 0x220c1688cdd110d 0x33fe156879710fe) (w 0x21941688cdd10d1 0x3376156879310c2 0x340637088c309dd 0xfec6508cd51561))) (q (q (w 0x125c57c4cd5875e 0x1ea2681c837108a 0x1d9c3f787eb19b2 0x29de53b83ec99b3) (w 0x33243db84a51111 0x229465087809a0b 0x219a683c8690f86 0x11a45e84a25944a)) (q (w 0x34262dc84c097a3 0x2032468c8d11795 0xf7403f4d0b8996 0x1faa1eec0af016e) (w 0x116c24683851242 0x18ec4b0894d0246 0x107420886ed0dc2 0x119c6688a7f0982)))) (q (w 0x4043e387f1055a 0x5043f68ccf0f12 0x4400987ef02aa 0x12640ad87e302ba) (w 0x27640aa87ef0f52 0xd0c1858ac4870b 0x1c2c385158a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(10,8296332496021207130562548075782162),(16,101715093749823),(21,864791193812328511),(26,1425470),(33,693638465322098830),(44,124824321182498850242396171),(48,792729753094414482),(50,129207784038539),(52,129207784136843),(53,129758144512204),(55,2028404380540865417948601748922374),(57,703177750965524787600633831443),(68,2809918),(77,139104933011682),(78,5050916748228279671985533182500896),(83,1094503916161794222),(119,136905573990593),(148,12550873258),(152,1040455772092547206),(153,138554572808366),(172,846779545692643467),(227,1819509227992186914),(232,1324087979945549830),(233,1324114368224616454),(243,7302553858654636807934968194465862),(250,13355924648406880313355),(251,1342104577746755594),(252,1342130966965354539),(253,1342130966025822218),(297,3936251688831021646868733900778557884997058589),(298,1378164161762451474),(299,1751962931102638098),(328,129758144512075),(331,20771641895413477735266988153133924386),(352,297135834677153674679864803352),(385,123617277192009961460531234),(402,1751935443647545398),(420,134156727894228),(429,14794739153262386675778),(440,12322888955985366491143),(442,74962367014719950362837190),(448,2332724719933924086383570313297926),(450,842273197554663487),(455,127243279833567804797796360),(458,127008761258150),(460,1139543212648243404),(470,116009685147786),(474,262466865186225991416331452422),(475,454634856505781752285016908601761049657410),(480,1504253408134668358),(485,34760417753075723381891134),(487,126941195970631135958482956),(490,129207784546474),(494,53198639723788536736989320),(524,68613440138143526198296711),(529,2312442308819152052944432278290450),(530,846853145309220565352855535686),(534,103367400792108542938767439),(537,139104597278877),(541,127243722573444371188432916),(544,133605831123122),(550,5050916748228279671985533182509088),(575,16644776088),(576,31435318297265438485323793),(578,8892398125846871310512),(595,2515266406971510306941989988876316),(600,16913244316),(601,1585329197147226129),(611,309519165923766793322409361440),(614,194620672491619),(615,194621209362531),(616,194621209395299),(643,2454431560583631633390943951224866),(648,277330306866276256178097160226),(649,13282196222757367775272),(650,13282196226605859799080),(664,396364600662540310),(679,50582904094752),(680,139104530219186),(691,6973711533054328791094),(698,886453927976544622506294968326),(713,1121529914053157080),(727,1675405039932162132),(728,1675407238955417684),(730,1094473127419191359),(732,874016801191291753827765051447),(734,414381199000584218),(742,114852565094394337404878905),(748,76473745654662473696542925),(751,13872496541112807530521),(758,2941263),(772,3539006),(773,14351864145614343323654),(774,100615448510598),(775,14499438098204019736582),(776,14647012050793696149510),(777,1747451633954258978),(778,14942159955973048975366),(779,15089733908562725388294),(780,1842027226129039394),(781,15532437764030356406310),(782,3481969),(783,1035929081647349934),(784,3547451),(785,309519165923766794971811274812),(786,1769969632091111458),(787,3186959),(790,3514641),(791,3547409),(792,8404649218353074772436224685300406158489425158150),(794,3186967),(795,3350807),(796,693638465322098827),(797,3547417),(799,3350811),(801,3416349),(802,3547421),(803,1787984030600593442),(804,1805998429110075426),(805,1801475039548620854),(806,1657391190909722672),(807,1819489438058102838),(808,1860035030454681622),(809,3186983),(811,59485042142221567771490253207658119174),(812,3350823),(813,3186987),(815,163425616233561760373040824326),(816,3350827),(818,309512516130661026575986065440),(819,1801471740409700370),(821,3350835),(822,3383607),(824,127008760971407),(826,3547447),(828,3383611),(829,3416379),(830,2842939),(831,14020088512500852293692),(833,14499591248083033849922),(834,128452353245149422426865676),(835,126034501605920164077453324),(836,3187043),(837,12766097264091903787072),(840,4888645085047202400040100240490528),(842,3547457),(843,139104597278905),(844,2028448957264014187361744988487686),(845,3318105),(846,14942313105852063088706),(847,1540278906819895321),(848,106115422896285),(849,15052993570294320398402),(850,139103053611165),(851,3800425643785434152982),(852,100949254004974105169363023),(853,2434149150677748508063339809095720),(854,3023201),(855,1562793056464879630),(856,623996742093032377856596476104),(857,94905288935628472513347613),(858,3246987288378477903886),(861,279256166205636634),(862,3514703),(863,3187027),(864,96716463925155532466552861),(865,3514715),(867,1630433372470599754),(869,3514711),(871,2842686),(872,136128068501605072126751667837006543773702),(873,3416411),(876,2941281),(878,139101174431901),(879,3948017612972844769342),(884,2028461339082590766840669305896994),(885,12322934004626561294410),(887,128654538793115),(890,11289668613228137209874),(892,1121528814205984976),(893,101167352135815),(898,3383659),(899,3416427),(900,32342381650910976496189482),(903,869298093987963025),(904,27808540770861508498685981),(906,8633918497494601515146),(908,133606435250386),(910,846779546028163211),(911,2629694),(914,3121523),(915,3416435),(916,3449203),(923,508966136889983024),(925,136905506832567),(926,4103505916690493054526937070523963172245274690),(927,36574286084332234618626073),(929,284757342233196325944452268046),(930,139104597409977),(932,1121530462130938039),(933,133605831188693),(934,9002956963959513432118),(935,1630397080600928354),(937,1080959577744744497),(938,284757342233196325944452268058),(939,3121214),(940,129204361674891),(941,11806479192865622130736),(942,3407934),(943,12953518237),(1114,13429788191944845393964),(1115,139104396075228),(1116,1504264403250921542),(1117,12323542065895017365574),(1118,196819561537603),(1119,196819561537571),(1120,14832836817),(1121,3383655),(1122,292768064666468384),(1123,3449209),(1124,4464634540574997348384),(1125,36574286196931021798768688),(1126,1094503917638443206),(1127,101717040635967),(1128,34760011924706101771370518),(1129,4464634533977927385120),(1130,4464580484183181492249),(1131,4464634531778367258656),(1132,13872496542763753201752),(1133,3383358),(1134,11437526296992653131814),(1135,544999332492329016),(1136,1116981224045748279),(1137,48383880839200),(1138,36573843430029008950460454),(1139,34458075451054093767082002),(1140,1080990364070625361),(1141,247613398103517356856353030178),(1142,16980475997),(1143,3481959),(1144,1914086473058533414),(1145,544992735422562360),(1146,4464634545523806371902),(1147,1855549574715605048),(1148,1058449279075893423),(1149,71032730596354845093445680),(1150,3022910),(1151,32342123337914710256394254),(1152,1544801200426909752),(1153,1085497266327126161),(1154,1058448728514674830),(1155,8523265060698026549423),(1156,828762948495417479),(1157,131951865233501),(1158,3506238),(1159,2547774),(1160,18136064257745605194104854),(1161,1585329197147168785),(1162,102266795728959),(1163,102266258858047),(1164,193524852006992),(1165,111225640025567413313937456),(1166,1020099166546521173416250572832),(1167,1094477525801844870),(1168,2028466290842674116885172300431366),(1169,2028466291749516060052333485178886),(1170,9298244509318241714380),(1171,109962371203209),(1172,2973758),(1173,8707921645472109117579),(1174,160950945671178490103353049114),(1175,1139543212648366288),(1176,1121528814205984944),(1177,1139547611231568050),(1178,851266649557827642),(1179,3121505),(1180,1139513522008596634),(1181,819735406127923254),(1182,1544801199621603384),(1183,11806208974139200765984),(1184,3514721),(1185,2892097),(1186,176477790928928),(1187,3481935),(1188,3449143),(1189,50583441113150),(1190,3383643),(1191,2892123),(1192,3121499),(1193,27808245622956329212968992),(1194,86322065850502),(1195,10537361542),(1196,3440702),(1197,103366643826845),(1198,2629943),(1199,3449175),(1200,3383639),(1201,4612172457219889520669),(1202,2810191),(1203,1116998272918667321),(1204,1040432131183337622),(1205,136351656386614),(1206,2892119),(1207,3416445),(1208,16617114724944771795730637837180223498),(1209,2810177),(1210,842269899086741643),(1211,869298644145618998),(1212,106115556360250),(1213,14315123807345938333762),(1214,1139547611231617208),(1215,136905506881720),(1216,1139516821147631770),(1217,103366643826827),(1218,27808540770861508565794848),(1219,842269349062525062),(1220,9597706318),(1221,12550627462),(1222,105565330718783),(1223,1062978718233223343),(1224,1085473625686343855),(1225,13577366650333239771215),(1226,3383631),(1227,2892111),(1228,14228807831),(1229,1544785255830536266),(1230,34760011924706101771681818),(1231,9298280537558256320614),(1232,34155991790799201449361446),(1233,1135013220848730224),(1234,1139547611231748312),(1235,1121524407836917846),(1236,2941271),(1237,31435871735624143372337174),(1238,1121515067424571552),(1239,15089909585234157207586),(1240,292768064398032928),(1241,1044962120432017583),(1242,1040432130981970062),(1243,1089997560506671187),(1244,1134992872366907451),(1245,8929061886975671803965),(1246,842269348726947979),(1247,1135002774078496829),(1248,13208413754460270542886),(1249,1117025214578606256),(1250,1504317179809054790),(1251,842274297670189203),(1252,132505715417264),(1253,138554573168849),(1254,36574175475925936020848688),(1255,6494024117452704669832),(1256,3383667),(1257,132506721845357),(1258,309520072064607570598071566368),(1259,37783396492987538130534425),(1260,12550873242),(1261,37783396497499936803749944),(1262,15200409884801337065504),(1263,3122240455364105195389349438561857214248787978),(1264,247607956756593337525648572422),(1265,13872496542212319518776),(1266,1585315452648235040),(1267,1612380482732572742),(1268,119306676412550),(1269,55616491349509745386061958),(1270,12282159242),(1271,3121521),(1272,13651153631026661179442),(1273,8633913992245169733770),(1274,1116976274834137143),(1275,2398355985197953187869),(1276,1085473625417687185),(1277,1589837195895308344),(1278,1139543212648317098),(1279,1058448728581857422),(1280,139102985822269),(1281,1657386792259026961),(1282,1139544862318485724),(1283,13651108582383788974135),(1284,11843088949288446083094),(1285,139102986403957),(1286,139100838338653),(1287,3481963),(1288,16980476124),(1289,8633913992245169840270),(1290,94904919870141509616984090),(1291,134156727500883),(1292,139102986403949),(1293,139102985756733),(1294,279256166205636650),(1295,1085497268072218825),(1296,134156726722611),(1297,886441541578812005919631360070),(1298,1135040155125456974),(1299,96218408665137),(1300,1139544860908855483),(1301,837755303000883335),(1302,14020088508102268911676),(1303,13208413754460270772294),(1304,9150449786876590481433),(1305,864791744977363008),(1306,13577366650333239574576),(1307,3449191),(1308,7084252354570109820987),(1309,121510599164104),(1310,9150670557827942711496),(1311,16712007896),(1312,101167352135827),(1313,460550268420589904088094875662),(1314,8855301915235832389696),(1315,13872496542762007986201),(1316,133603012305043),(1317,75264635322574957228515506),(1318,1914089222441615402),(1319,12953452704),(1320,4612194984014522073136),(1321,1094477526070509718),(1322,136905573728361),(1323,1094477526070542490),(1324,16644776141),(1325,85767678812187),(1326,14564253830),(1327,134706483708114),(1328,563013731270246460),(1329,3473470),(1330,562999987106463776),(1331,1094498968359362743),(1332,101167351906451),(1333,4612231017210124419128),(1334,50583440965664),(1335,842273747645841542),(1336,414381199000682558),(1337,562999986703908926),(1338,693282995252667918627511648273),(1339,27808651527896491276943374),(1340,127007620407462),(1341,136905573990589),(1342,96718677547956825762299933),(1343,27808651554922487624187926),(1344,100063276326966),(1345,2170475350252355925755882562535503),(1346,4169378540207890579470),(1347,62871485144761566481203340),(1348,1121528813870252208),(1349,3247018814125625311254),(1350,292768064666533920),(1351,132502963167313),(1352,62480206769714182103696266515259326489),(1353,32342381650910976496230442),(1354,16443203754),(1355,36574175471417936736157721),(1356,1558314196654440474),(1357,16106790929),(1358,3394610785512663023642),(1359,35063091961364546388115530),(1360,16309305554),(1361,136905506963639),(1362,562998336093945885),(1363,279255615845777434),(1364,9150404751430072582169),(1365,563013732344234046),(1366,2744382),(1367,279253966913945622),(1368,3246987288378746650656),(1369,783709903885099031),(1370,414379548592291865),(1371,1657386792527921231),(1372,1585333595462172697),(1373,950360688727310483),(1374,1121530462130856089),(1375,69293514628534381390676508779802746962),(1376,4169450597799847788561),(1377,4169450606598894059600),(1378,105565331505215),(1379,106115489988765),(1380,4612172455569682333725),(1381,15975159621249294188566),(1382,109413756493959),(1383,190771442090016),(1384,307044495029306091031447011394),(1385,3394597274164025098262),(1386,105565599940671),(1387,1139547611298758872),(1388,235851418894416),(1389,136903694680169),(1390,111230362855973273595412528),(1391,134156727894201),(1392,1121530463943147736),(1393,1044962122311205063),(1394,127558852821192),(1395,9150666051479267770566),(1396,1121530463808970968),(1397,226505569992736),(1398,188572418900048),(1399,3394597274163891191830),(1400,10414459302383239685801159340225358626141002809378),(1401,1711502556964552764),(1402,1121515067424317557),(1403,34760011924706101771370522),(1404,32342160285471891928522766),(1405,309521584070549424159477661725),(1406,16617195862012337906097615151594356742),(1407,3894673297298466664134905222635537),(1408,819740897712545809),(1409,13318999627365622546498),(1410,1139543212648317132),(1411,6957492958207785945055953966006304),(1412,284758853980834210783664201807),(1413,2535581007852255610590876081127458),(1414,13577366650333239771216),(1415,136904768463032),(1416,1121528813870399688),(1417,114857140314784724117061689),(1418,4611978786491987263520),(1419,13208337187768711700559),(1420,1062978719844114637),(1421,508957341333971006),(1422,1058448728716075162),(1423,11678187609),(1424,1585329197415637009),(1425,4612208484366701297693),(1426,32342123378473498537672736),(1427,106115221553305),(1428,3394610785512126152730),(1429,1589832798117167152),(1430,11806208975238779568153),(1431,14905419598461042745378),(1432,114852565094406983399596124),(1433,132505110683753),(1434,134702792401050),(1435,1139516820409286813),(1436,136905506881719),(1437,1094504467595583692),(1438,1085495067505336465),(1439,132506990485680),(1440,1625854444015255586),(1441,95667175563293),(1442,4612208486567603830816),(1443,103375480398456633684475911),(1444,121509726724252),(1445,1094504467595583690),(1446,931043344219167655751412547668),(1447,15089945614032249954338),(1448,36573400537020159758696473),(1449,12765561280206010277917),(1450,297140974715023048832254017602),(1451,1751929944545746950),(1452,102816351076506),(1453,12550750362),(1454,12618036865563303231567),(1455,136905506832571),(1456,213862662848611),(1457,4611978786491987329072),(1458,76473487400253687496016073),(1459,1094477526137757862),(1460,6490997537323797525305167186427936),(1461,508957340729851936),(1462,1121502422705299632),(1463,4612172451171568713757),(1464,1139544862318362829),(1465,12282282134),(1466,15503646855),(1467,136905573728345),(1468,136905572950073),(1469,792356889777339861475833380896),(1470,136905574121529),(1471,1585335794150318160),(1472,127558852821209),(1473,136903761952921),(1474,1121502421899804825),(1475,136905372664009),(1476,202866069995552),(1477,1121523865061171353),(1478,96718677547956825963823136),(1479,11806479192865622065184),(1480,139104932921527),(1481,139104597278907),(1482,139104932823227),(1483,30225285510860305464573962),(1484,522480785270915134),(1485,136905372786904),(1486,842273746773524627),(1487,132506721845329),(1488,14564253847),(1489,136905573990583),(1490,102816619405466),(1491,119311173222552),(1492,264948790447355718859068014621),(1493,87970997714971),(1494,87970459901975),(1495,1094478076094898330),(1496,117570471157442691406618630),(1497,101167352135833),(1498,1094477525197996179),(1499,4169450606598625550368),(1500,1585333595127021600),(1501,1855549574715605080),(1502,96768768458795),(1503,3039575),(1504,693273019548548698589418889223),(1505,36574175403855696391241760),(1506,114904871190560),(1507,1589832797848731696),(1508,4169432583401338306577),(1509,12618090910408166268950),(1510,12618090910408166268998),(1511,8965964399367460831366),(1512,37783396492986990186651673),(1513,12802319643320634392602),(1514,139101174431904),(1515,139104932790456),(1516,139104932823228),(1517,139104932823233),(1518,139104932954300),(1519,264950301641537240492568870991),(1520,139104530170044),(1521,139104530301116),(1522,15975159623998677270554),(1523,8892375600151817486536),(1524,139104060145849),(1525,2535600816102142132274216959492130),(1526,4612208484366701273105),(1527,1058448728715903115),(1528,8855306453475109773486),(1529,55012655728042190943207440),(1530,309504657153575810357967192090),(1531,27506309315957851205009437),(1532,103916399575194),(1533,1135007167897362486),(1534,3357703783264471457818),(1535,133605831155925),(1536,792729752825897095),(1537,1085463728873414798),(1538,1058449279075868826),(1539,72846377854976078946623630),(1540,14564352146),(1541,8486322025257252274310),(1542,71032878224384719387189382),(1543,139104597278899),(1544,1085463728604979342),(1545,103366643761309),(1546,1058449279075868829),(1547,1896081971361939544),(1548,14564352151),(1549,136128068501602596246709990553058151620614),(1550,3246982782030071463953),(1551,3394610785512663367712),(1552,27506309415048039130251290),(1553,133603280773290),(1554,129207784259722),(1555,106115489857689),(1556,106113610784921),(1557,869294795520090166),(1558,1094478076094660755),(1559,106115221422237),(1560,299615645461891774238419107865),(1561,136905506963643),(1562,106115221553297),(1563,103366643761299),(1564,819734302455095350),(1565,8855256889683039871030),(1566,96218677100583),(1567,1121528264047395016),(1568,1657454962584191024),(1569,124528030299842039285153840),(1570,8892380097151891751054),(1571,6899906535768877908119),(1572,98416425255046),(1573,102816082509963),(1574,1040432681274695830),(1575,72844311567401956903420048),(1576,83568924041249),(1577,6272586602631016144947),(1578,1040450824424702118),(1579,79172421206097),(1580,1139544860371943580),(1581,13651113095329265180727),(1582,136905574121561),(1583,1878064824006098994),(1584,93695994050526330485137446),(1585,29922537529103236515053574),(1586,32342566145363964701524006),(1587,127008760782983),(1588,1878064273109434418),(1589,100065759912075),(1590,101167352037514),(1591,84122774159498),(1592,10268893322),(1593,13651113095330943262770),(1594,13577312602188029493265),(1595,7084112722640696229920),(1596,136905574211810),(1597,1585335794216992797),(1598,1504264403250921486),(1599,4611978786491987279914),(1600,3357667750069405982746),(1601,8929021365024385925136),(1602,102266795933759),(1603,102816149790859),(1604,36574249208860685067616282),(1605,96768768688283),(1606,6936818041613878378651),(1607,846779546095444138),(1608,133605830893746),(1609,96217066496138),(1610,138554371817681),(1611,1135039612953886896),(1612,9003105606937211265195),(1613,864749957629435968),(1614,1035933472713662528),(1615,1094503917571063974),(1616,32342123337914710256467985),(1617,11745247375),(1618,1094503917638443174),(1619,105561237168192),(1620,16309305529),(1621,32342123337929553864794129),(1622,38884604603609522939651030423739818043),(1623,3948013102772590428177),(1624,1099011911687823507),(1625,3394556734617197617166),(1626,8523260545001891299391),(1627,127008760971335),(1628,864747759143018560),(1629,105560029061184),(1630,14832787602),(1631,8338874182803527712832),(1632,1562805702123634726),(1633,1099011914573693074),(1634,12550873249),(1635,101715161587775),(1636,138548934844507),(1637,824254950485901447),(1638,70727916529743920173105184),(1639,12416393279),(1640,95667981844513),(1641,37782916841612276182507549),(1642,41209232301596675786697693810403786769),(1643,136349643128921),(1644,8633859938602803527706),(1645,3246982779828497948686),(1646,594280739212886835080194162705),(1647,101717107851414),(1648,58035302363564166784016447),(1649,4464621029224211488785),(1650,105565600006207),(1651,579410949823427108705711423502),(1652,4746544415960542909805972800405518),(1653,837755298839748666),(1654,1139543212648366256),(1655,1035927981665935530),(1656,25577393810342749760629556947743772732714110763015),(1657,34458149445222359743397922),(1658,12322906976431257542726),(1659,12322906976431257542670),(1660,56524034363536096271450254),(1661,1053947878135644223),(1662,5030607081277400824171863799463953),(1663,594280739212886835080999469073),(1664,1589827299887857702),(1665,623979812187132212080470532110),(1666,16912711773),(1667,614088987402028807477212217370),(1668,2089330853232362858145545726648352),(1669,8486321992267675230262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c841f583830add 0x28c315862d132a 0x1e72315c3fd0076 0x67420281ff098e) (w 0x984185876105e2 0xd0a263c22b0476 0x3436167862d8616 0x23e2687c23d0f3e)) (q (w 0x210417c8cfb04c2 0x50464486311942 0x4343b68191033a 0x20d43e68831047e) (w 0x20dc41f88330f1e 0xe1404a80131a1e 0xec41d389228c63 0x1234245864d11f3))) (q (q (w 0x1b9c0a0894d0c3a 0x43425e81910dc2 0x20d43e6883907f2 0x4c41b88330f1e) (w 0x1e8412984bc8c9b 0x1e443c984c707f2 0x193468687990f0e 0x8ac1c280950c62)) (q (w 0x1e1468687ae898f 0x1d5465f44c7898e 0x8409e83af1812 0x1e3c41a883d1076) (w 0xbac1a288371066 0x7640c8814105da 0x7fc20c8023005a 0x2540068225044e)))) (q (q (q (w 0x1e8c68688428833 0x10661c28419098e 0x13ea263c2d10c59 0x1ca42c881d90992) (w 0x32ec36a828f1076 0x26742458a7f06ca 0xc8441a88370836 0x1794604859e8c5b)) (q (w 0x18b442085b704c2 0x43401081910282 0x341420c84c70f1e 0xc841c28095001a) (w 0x211468687a48833 0x1e8c23287948c5b 0x1792263c4c71a1a 0x4e465388430502))) (q (q (w 0x131c3c7810d0042 0xc84316841908be 0x131e1ef855a8833 0x18b6301860103fe) (w 0x1e72318c27b0252 0x1e5c3c28793195e 0xd0c11d8ccf0ec2 0x12bc52c81388c9b)) (q (w 0x18142e085c50502 0x283c296853d0c02 0x841d7848d0dae 0x20dc419883d0932) (w 0xd12687c78f0f5e 0x7fc1758d0f0c9a 0x19360c5814103e2 0x343e1a1826f05e1))))) (q (q (q (q (w 0xc4c1784d11861e 0x1e3c010813504e6 0x193411480231a22 0xc8420c80950316) (w 0x9bc1794021870a 0x1e3c187864d8686 0x10640108191021a 0x861c280950642)) (q (w 0x4d220cc9770685 0xbac114802304fa 0x2540868191119e 0x9cc1784977870a) (w 0x3446011821b026a 0xebc6508bf31901 0x7fc688822897e7 0x5044678bf319f6))) (q (q (w 0x67c40488050322 0x25408687ab1002 0x1d325f9c977070a 0x117c60482810eaa) (w 0x4f409a880d075e 0xbb401181d9101e 0x2fcc646822703fe 0x2024403841912ee)) (q (w 0x233c0c88141100a 0x254010878b021a 0x86006838505b2 0x1da40cd8aff1011) (w 0x331c20c88010122 0x66e16c83851316 0x64408489870449 0x27aa3a6c98b070a)))) (q (q (q (w 0x7fc066c2f7019a 0x24ec0cd810919f6 0x331c20c874d0122 0x66e16c83851316) (w 0x87449d8bf9186d 0x4220cc98b070a 0x10640c881091896 0x1eac4c5878b0336)) (q (w 0x312a0cdc021070a 0x1d361c2841982ba 0x4240c847558022 0x2bfe3aa897782b6) (w 0x3325f9cca30709 0xe042c840cd843a 0xd9c1b788410492 0xfac5da82f70992))) (q (q (w 0x27440ff8c2507d2 0x2be43708cfb132a 0x6741fd84990986 0x20d441b88330eda) (w 0xd1c3d787cd1072 0x2fcc0ad8109019a 0x2bfc04080930122 0xbba066c385119e)) (q (w 0xe0610e830b04be 0x23fa57fc19d15f1 0x1e743cb88ff833a 0x1e4c04082f703fe) (w 0x9bc048876102b6 0x440ad8381068e 0x1e143c783850126 0x840cd8321019a)))))) (q (q (q (q (q (w 0x34418582f297e7 0x1d52646c15b0322 0x1e3c5f98c8d0042 0x840cd8321019a) (w 0x441c083448043 0x1932066c0950126 0xe060aa819b861a 0x843c583210f1e)) (q (w 0x42407289ea8eab 0x2540108755119e 0xe1465183850122 0x6443a68c6e919f) (w 0x1d54467815512ee 0x106c4cd40218042 0x21042488bcb0e9b 0xbcc139826102f2))) (q (q (w 0x20cc23383af0622 0x1d560aa8835106e 0x1244467ca8115a5 0x9cc13081791026) (w 0x119c0aa831105e6 0xc840d188070042 0x8a40ff8cfb0eaa 0x64407b8117005a)) (q (w 0x8408c83851946 0x66e0aa819b02aa 0x19323aac1ff1849 0xc84406464d8616) (w 0x132465f4bf39076 0x2b4c5d4840f0836 0x20d441b883308ce 0x13242d18812997f)))) (q (q (q (w 0x2b4c5d4840f1502 0x201c404880508ce 0x233a65fccbf0642 0x233e403881308ce) (w 0x20dc420846711a1 0x233e4678321106a 0x331e3d583210f5d 0x12644678261197d)) (q (w 0x2022688c837119f 0x6646888321119e 0x7c40ff8cfb198e 0x3dc08b802d0452) (w 0xe143268ca30322 0x19360cd80210232 0x134c0e484ef17e5 0x7fc29d82290992))) (q (q (w 0xebc4908cfb06ce 0x2534461848d074a 0x107420886e11026 0x126454e84c11502) (w 0x202c3e4880508ce 0x20240098801032e 0x504010898b100e 0xebc59448cf870a)) (q (w 0x20cc0cc84670932 0x20dc41a81410042 0x3422688c8cf0642 0x13240cc84670932) (w 0x7645f98c251976 0x344467d81ff120a 0xc8441a88370022 0xe146518cc7119e))))) (q (q (q (q (w 0x19340ae819b0042 0x34261858d0e919f 0x3424175821b0689 0x344613d859e9a1f) (w 0x228c17582ed0686 0x343e68789050452 0x343a689c1ff0a75 0x119c54e840f0836)) (q (w 0x3422687c1410332 0x345e3de8d1583fe 0x343a68ccd1510e5 0x34544404d0f8932) (w 0x63468b8d191a1e 0x345604a82289a1f 0xe1268bc5a5142d 0x19340cd80211a1e))) (q (q (w 0x6646504d0f919e 0x14fc30088889a33 0xf940504d1b8a7a 0x116429680bb00de) (w 0x1c140908a7508b6 0x1c5c317863b12c2 0x11a468d856d0e46 0x21b442e819507fa)) (q (w 0x21f43ba8883110e 0x2863db87d51096 0x2192391c4731a0d 0x3222683c7bf1a32) (w 0x1e043b98c830332 0x328466e4c898ec6 0x46464481a119fa 0xab411e823b064e)))) (q (q (q (w 0x1dd40ca8cfe9943 0x322266ec1190f6e 0x33746828ca11a0e 0x10ac27c86010b3e) (w 0xd741af83a30ab6 0xc9c08c80330092 0x12611e823b0a4a 0x216c644c1011515)) (q (w 0x68466a8723100a 0x1c8e29281191536 0x66423483f91911 0x1e043b8877d0ee6) (w 0x282644c7630ed2 0x286404886d0202 0xd9405087231911 0x34240f8821b0092))) (q (q (w 0xb44137827b0316 0x841858343055a 0x343c32681410336 0x8ec11580950026) (w 0x1261c288cf047a 0x12403082eb0689 0x441c288cf0c9a 0x20da024c64d02ba)) (q (w 0x1264050c8090642 0x66e67d8199197e 0x331a326cc8d0091 0x3dc010864d0336) (w 0x34417b81ff03e2 0xe14024815b0322 0x211419088168337 0x1da4190876c8c9b))))))) (q (q (q (q (q (q (w 0xbcc188819a8e47 0x1240ad819101a2 0x20242b38ce68337 0x1c8c0d08d030642) (w 0xbcc17b81ff19f6 0x204024815b0042 0xe140cd8091131a 0x24e432640218bd6)) (q (w 0x86024815b0042 0x28457f8499198d 0x56c17b81ff19f6 0x1c8c4c680810092) (w 0x331c1c2819b0122 0x86024825f0042 0xe14185815b0199 0x86010819b0092))) (q (q (w 0x244c2d68beb178d 0x6542028bed1582 0x3366588c2c8093 0x66e30084c70c05) (w 0xe1618586310685 0x131e23981a11581 0x16b663381d9044d 0xf6c1cd85710815)) (q (w 0x9c01682268ae3 0xa94467cc490c63 0xf6425749398552 0x147a57fc4490d4a) (w 0x178c644c5e5073e 0x32861b0840c991b 0x9fc54a806705e5 0xfe42614cb184ea)))) (q (q (q (w 0x335627f856a997f 0x337622b896507cd 0xd0237ac0bf0de9 0x2bfc3024ce7861e) (w 0x1af41f44aff8c02 0x89267ec3af121a 0xc4c3004cff8102 0x154c3004d038b82)) (q (w 0x34261d7848c9a0f 0x1cfa687c40906c5 0x1244302473f88d2 0xec01c88ea9a33) (w 0x68c15889b09a37 0x132c4788a629a3b 0x347e667813891e3 0x1e2c1918467100d))) (q (q (w 0x87c1a34d218646 0x349616585e69a47 0x1e8a693c2cb1359 0x1e52694c46508ce) (w 0x34a443c8d2b88e6 0x348422f8d271a5b 0x1e3c23388349a5f 0x34be18f8d2f1a63)) (q (w 0x31161cd8c450a3d 0x34b2698c31f1a61 0x2b3c5a94d338596 0x34d63e18499080a) (w 0x216a69bc3af114d 0xa9269cc79308ce 0x119c3ce4d3b84ea 0x34fe23387a09a7b))))) (q (q (q (q (w 0x61c6a0c275054d 0x117c6998d2d0e92 0x34866988d2f1a42 0xd0a031c0630445) (w 0x6bc0878d1f04fa 0x333c22f8ad50fc6 0x179c65388429a5f 0xaa40ea80450746)) (q (w 0x4ea698c10f08be 0x117c0d68d3104e6 0x347a698c10f054e 0x43c1538d3104e6) (w 0x34c6667845f19ca 0x43c68f8273054d 0x34ce66781af08be 0x34cc13f85e512d5))) (q (q (w 0x333c0d7834308be 0xc7c16c8d2f1a62 0x24aa690cd210646 0x18c113492b8402) (w 0x178c223848480c7 0x1642242c5e7192e 0x34be20d8bcb177e 0x271a388c31f0e21)) (q (w 0x97c17949c78226 0x57438e4d3182b6 0xc2c69880111a67 0x35161b68a8a9a87) (w 0x351e22f85e71a59 0x426a4c98b0321 0x19fc4214d4b84be 0x10f44a685e50e8e)))) (q (q (q (w 0x210420784290912 0x21142ce80db1a0a 0xc4c13f827d0622 0xbe40508833075e) (w 0xbdc0ff8cfb05e6 0x25ac2604d4d938e 0x10f44a685e50dc2 0x36c20784290912)) (q (w 0xebc13f827d0b3a 0x35341908567100a 0x7fc67d82f30142 0x26326a6c9c705ee) (w 0x167c682840f1526 0x1364189827f0622 0x7fc67d8d4d0992 0x352c17982f703e2))) (q (q (w 0x350c00889c70142 0x312c6a481830326 0x123a4c6cd490306 0x33061d784cb1982) (w 0x26364c589d91319 0xbcc17a81fd1891 0x201c19088349893 0xd2c1b386aa9a87)) (q (w 0x7fc54a46ab89ba 0x124450c856c9a93 0x236c58d87171a9b 0x17c03f4d4f87f2) (w 0x3546076813e80bf 0x37412485a50505 0x25bc0b682e10bf2 0x37618086430cf6)))))) (q (q (q (q (q (w 0x254a321c5c506c5 0x35424a9c2fd033e 0x11f26a9cb8305a6 0x355e1ae8d5586c2) (w 0x34aa0dac1b51851 0x70c6314c2988ca 0x108e1a7842298c7 0x2fda5aac4e116a9)) (q (w 0xc7c5fa4bf7863e 0x197e0df865e97eb 0x1aaa655c19d1955 0x137c58546ab86da) (w 0x2fae26e8bea9617 0x120214bc4df052d 0xc7c58a44038806 0x137e18f8c7e8903))) (q (q (w 0x3472283c4dd0a0d 0xc7c04e4b158642 0x33613580cc813b 0x2d425b2c35d16c9) (w 0x11c42014b518346 0x31fe0ea8b728807 0x24065e685a71201 0x348468ec1930989)) (q (w 0x202418d8bfa9a57 0x1da43d5823b068a 0x2c025fdc1a10332 0xd0c11d8769062e) (w 0x2fec3c58ccf068e 0x1b8469584bd098a 0xb643f18ce51a42 0x143c3244b018646)))) (q (q (q (w 0x10c4071863306b6 0x5245fe816d0176 0x202c3e488031a42 0x1da40ce823d1022) (w 0x1f8c16c8ce50476 0x18742b78c850646 0x131437686e70c8a 0x2dbc252854b0a92)) (q (w 0x1eac40b8bed033a 0xd0c17c83170632 0x8ac6908119199e 0x8f4408823b0ed2) (w 0xb6467283230fc6 0x1242f188148177 0x9fc18c87ab102e 0x200c17c833b062e))) (q (q (w 0x8ac3c5880b0f92 0x204411d87691a42 0xb6467287e3047a 0x180440b40498646) (w 0x142c28685d5052e 0xab413d82d1102a 0x15bc27e80490686 0x1b9429e861d118e)) (q (w 0x6844898ac10dce 0x1da440880bb0f16 0x3484115823b047a 0x1f2440187e319ca) (w 0x3394527832305b2 0x106c5fe404985b2 0x2141b783ea8177 0x2034284857481c7))))) (q (q (q (q (w 0xd6e47c848c8677 0x142624c8149153a 0x202c3e48d211012 0x6ac3d58193129a) (w 0x1240d8876901c6 0x265419182d919ca 0x134c571450d9602 0x134419d8575919a)) (q (w 0x32ac5e6880f1026 0x6ac3d588c312c2 0x1b941c784fd06fa 0x54379803b1a56) (w 0x336c041860f0caa 0x26540d8876901c6 0x3ec3e488031602 0x348428683671516))) (q (q (w 0x1240d7878b0326 0x321419182d919ca 0x864475403b85b2 0x5a424f84a30093) (w 0x50e0a180df02d6 0xee191803b100d 0x5a6690814915ed 0x20120b5c4cb09d1)) (q (w 0x28aa01dc3230076 0x8f461d433b8016 0x6c461c438f8476 0x1f8c672838f149e) (w 0xee01d832305b2 0xc601884f303c1 0xee191803b1009 0x7421c7c3fb0fd5)))) (q (q (q (w 0xe3c3b344f3803e 0x18ce52781b10a1b 0x28ae16183190681 0x2b8e43583fb0f05) (w 0x2c063b183fb0f65 0x1d225b7c3011591 0xd741b0852108fa 0x290400847498aba)) (q (w 0x9fc13887490402 0x75c0ea82c30682 0x62401d8227044a 0x15fc2be86331456) (w 0x293c1f7803b035e 0x1d266908b6e8c67 0x290611180630415 0x15725b7c2c30681))) (q (q (w 0x6b44934bfb86ba 0x17405980b50746 0x1db404882250416 0x15fc520883307f6) (w 0x18cc56a83ef063e 0xfec3b64c3985b2 0x336e1b684ec9877 0x2dc05981a900fd)) (q (w 0x75c10085210746 0x1db40488227044a 0x15f4419855507f6 0x2b541f7803b063e) (w 0x2ce61c82d90c66 0x42695c11314d1 0x89c11281d50402 0xb1c6954d599946)))))))) (q (q (q (q (q (q (q (w 0x30e46ac8b9f0166 0xec16c863315aa 0x3c66f8c6c8167 0x30e601d86338226) (w 0x10b427786f309a1 0x26544b088c3002a 0x356e25e8aef0dc2 0x281467685db1385)) (q (w 0x124424b88450aa6 0x32ec41988371ab6 0x20c43e680b31a42 0x75c41d81c90a4a) (w 0x20d416c8ad50076 0xf441dd45db863e 0x30e42ed8a6899db 0x176e01d81130172))) (q (q (w 0x8923a1c3af0e85 0xb6456a8c398416 0x29026aec5db001e 0x132c2778d5f8392) (w 0x1ae451b85db107a 0xdb4059808107d6 0xb6456a8d5d1066 0x9a42d14d61863e)) (q (w 0x103c6b088411ac7 0xfac35c895f08ae 0x348441d84d506da 0x2042ed80b30076) (w 0x358618f8d5d1066 0xdec13484d90729 0x35840eb8cad0556 0xb6456a831f1aba)))) (q (q (q (w 0x176c01d8113001a 0x20da2edc31f106a 0x34840c88193164a 0x1aa441b4b25863e) (w 0x3dc22d86c9128e 0x2cc690836d164a 0x75c41d8d59107a 0x7540088067106a)) (q (w 0x328c01d8225044e 0xc7c16c8ad50bb6 0x10322edc31f1066 0xd1a206c5e51aaa) (w 0x89c2ed829f030e 0x9c41534cad8076 0x32b416183411aab 0x29a656c5db0076))) (q (q (w 0x103c49187f906fa 0x5a407183a70762 0x253466c848d153a 0x1b840a48499132a) (w 0x13143f787670f52 0x6440c981b10356 0x1fb43f887c71a42 0x176c0c38a4e814f)) (q (w 0x52424c835a9ab3 0x32b46ac80a686b7 0x1032059c5db0166 0x14f44e1857d167e) (w 0x6ac43587b30e92 0x9fc0c981af0362 0xb0c1a383410632 0x2cc3f5822703ae))))) (q (q (q (q (w 0xd1a059c5db0076 0x1d2601d840d8586 0x2ce05981830bb6 0x293c1a081851aa9) (w 0x176c059803b0586 0x21ac1b6889e8167 0x6160c282a88bb7 0x1482656c1d71385)) (q (w 0x2e4401d452197f6 0xf0c1d78af097f7 0x52424c848d1586 0x1eba561c3f91a42) (w 0x2fec27e8ac3063a 0x20fc41887cd0b06 0x20cc41a88390166 0x31b2561c31f106e))) (q (q (w 0x2fee0eb8063058e 0x22e422b84830979 0x25344a3895f0dc2 0x32ec56186d70daa) (w 0x20d4419883707f2 0x20ec059883f1a42 0xec16c8ad517f6 0xf0c5784ac3863e)) (q (w 0x25bc45c86a90bf6 0x12f437086e3132a 0x20dc1b683f9092e 0x20c43e685831a42) (w 0x20d4419831f1072 0x2fec41d8ac3108a 0xc7c16c883f15aa 0x2b0e17c803b0166)))) (q (q (q (w 0x89a578c1d71919 0x4ca0c2caf1030a 0xb2c1a381850632 0xec059827f1586) (w 0x89c2db8af0830b 0x168a561ca491946 0x9a41554bfb81ae 0x35766518d598226)) (q (w 0x358620784c90b41 0x2b5405982c71585 0xec0c28b6d05b2 0x257c2168836830b) (w 0x20d41b683eb0d72 0x348415581d71076 0xec65181130102 0x20cc048876d07fa))) (q (q (w 0x96c18f82d915aa 0x2cc41f81851082 0xec16c8ad51946 0x2e444224ac3863e) (w 0x13b425e84fd092e 0x1b244b088ef0dc2 0x20cc41b8bcd07f2 0x75c41d8cbb106a)) (q (w 0x210456182270392 0x348416c883f15aa 0x614059803b063e 0x1fac1fe80a6830b) (w 0xec0c38d549587 0xec165834716da 0x12640b44185830a 0x1fe43f687ef02d3)))))) (q (q (q (q (q (w 0x2a6c3be42cb8f52 0x359657882a896db 0x8940ea80670021 0x359e06a8ca3044e) (w 0x5446b4c1990f5d 0x20ec3c78011152e 0xab4667806707f2 0x8944198cb503aa)) (q (w 0x210c0c682ab054e 0x614059883f1ace 0xc7c01d82d915aa 0x35ae03380609acf) (w 0x359c08a81130022 0x359e16c8ad50076 0x20ec27f8cb91355 0x328c11381c903ae))) (q (q (w 0x348407b8113106a 0x210c16c8ad50076 0x614059831f107e 0x131436c84ec9973) (w 0x20ec1fc84ff06da 0x20d40c981c903ae 0xec6908191044e 0x614059883f1086)) (q (w 0x2b546b38cb91066 0xfaa36cc31f05b2 0x13fc1b684ed0bda 0xc7c0e481d71076) (w 0x17b616c8ad50076 0x20d42f68cdf1271 0x2040c288430076 0x2443b683fd0126)))) (q (q (q (w 0x2b5465c88330db2 0x2cc18f883f05b2 0x13dc1ca85228bdb 0x17b416182a88db3) (w 0x9c3064cb98076 0xec11380631972 0x24e603189389973 0xdb427f893d08b5)) (q (w 0x35b61fc8d449acf 0x35be44f84ff1165 0x24c11280670321 0x1d263a485ec9ae3) (w 0x6c41fc84050ee1 0x2cc5b687490bda 0x2db63a485ed0362 0x126443a836d1ab5))) (q (q (w 0x1f6c0e48d211956 0xec0eb889910a6 0x356c20e88749ab7 0x2194441814917fa) (w 0x1efc3be81931a42 0x6c40d58cb90166 0x35ce5b687490bda 0x258422b89c1136d)) (q (w 0x35d626286e11186 0x226c6bbc16910fd 0x219c0b4885c9af3 0x34846ba8d7906da) (w 0x22bc21688869aeb 0x25846ba889d10d2 0x75c6b984c50dc2 0x61465c81c90076))))) (q (q (q (q (w 0x2db43a481931a42 0x103c26485a29aeb 0x21a41b6845709de 0x21fa6bdcd21113a) (w 0x21843bc80e30a12 0x137427f850b0fae 0x9a41568d7b0bae 0x26540d88d751492)) (q (w 0x1b84461894d12c2 0x35cc26286e5118e 0x72401d81d70bda 0x64c69081851972) (w 0x22d2284cb6d0e92 0x1c4c26583e90756 0x318c30c88770106 0xab410b82971492))) (q (q (w 0xdc4274856f0ad2 0x13fc4e08a9706d2 0x21e43b985df11b2 0x21bc3ca887110b6) (w 0x231c28487d31092 0x1b944ca88c30c3a 0x2e426286e10dce 0x75c0e481851a42)) (q (w 0x6bc0c9803b1972 0x2db43a485ed0362 0xf340a143ab9ae6 0x12c2d486150d46) (w 0xdc4270801110ee 0x8e415f885b06d2 0x186431286630cee 0x175c10b81e9038e)))) (q (q (q (w 0x22f445f856f0ad2 0x230c30e88c71382 0x1b942708645132a 0x232437686e10dce) (w 0xc8c18f8d21098a 0x13fc01d81d50392 0x32e40eb88708473 0x8e443c42bf8076)) (q (w 0x64c65c8185057e 0xeac6b98b6d0e92 0x22bc0b488868473 0x185407d845882d3) (w 0x440e385850096 0x85c0f4879310ce 0x22fc1b6837309c2 0x15bc2b485d7117a))) (q (q (w 0x13fc4e088d909d2 0x187437088c312c2 0x35e437288c70dce 0x7540e48d21098a) (w 0x8e40b4803b03ae 0x32e40d78193030a 0x1d242f68d7316da 0x1d2c1a441698756)) (q (w 0xa5c43585ff0473 0x169426481e90a7a 0x15a42eb836b06da 0x22f445f84e90ade) (w 0xa5e27f89c111b2 0xc8e24c835b16a5 0xd6e3eb888b10fe 0xd6c28583670805))))))) (q (q (q (q (q (q (w 0x1e6c430877901c6 0x230c30e88c7052e 0x1b9c3728995129a 0x72469084c50dc2) (w 0x5a46b98b6d0326 0x17b43a481af0362 0xa5e01d8cb903ae 0x2584461825d1af5)) (q (w 0x348414b84c50dc2 0x32e40eb81c9030a 0x2db43a481930076 0x149c1f4429782d2) (w 0x1bcc0a184d10132 0xda410b861918c6 0xdc44e084e90ade 0x19144ca88c30c3a))) (q (q (w 0x1bb437086e7057a 0x1dcc2628bb7152e 0x2124437879510b6 0x724690804b0fa6) (w 0x13fc2c18b6d035e 0x17b40d8816910f2 0x61465c87490326 0x446b98297057e)) (q (w 0xec65c81d50756 0x27041b687b48133 0x1ecc26286e11186 0x35cc04c87c30f76) (w 0x61469081ab16da 0x32e40eb81c90bda 0x2663a481930076 0x231c29585df19e5)))) (q (q (q (w 0x50e37086e50e0a 0x60c0c381891585 0x6c43b380b30fee 0xec20680990bda) (w 0x20c30a40998bda 0x5a604280a28167 0x2e420c2cb410a25 0xb0c1a1421789fa)) (q (w 0x6c415ec319052f 0x10143b382bf8266 0x1584122435b8ac2 0x1f9c01d82bf0132) (w 0x15d21b5c561063e 0xc8c1658cd906fa 0x1f1c3d4819d0292 0x25343f784fd0fe2))) (q (q (w 0xfec3f6899501c6 0x1fdc12087670fd6 0x26418f87e706d6 0x67424c8aea8647) (w 0xfec3af87a90646 0x1d9c16187eb0fde 0xec1b587f70482 0xc8e18f87e70132)) (q (w 0x8ac01d835b0add 0xc8c18f87e70132 0x131415f8b428647 0xd6c19187211282) (w 0x1f9c01d8d210fee 0x29c3f542bf863e 0x2f540c381890306 0x3362053c31f0fce))))) (q (q (q (q (w 0x9742ce814909a6 0x67401d82cb0fde 0x1f9c15f82410ece 0x16943d48099063e) (w 0x9043b3830117da 0xc7c3f387a9057e 0x178a191cd210132 0xe3c053435b8a2e)) (q (w 0x9043b383231346 0x1f9c04c82bf0ac2 0x1f9c16187a9063e 0x1d7a053c03b063e) (w 0xec05382bf8586 0x187a053c31f0fce 0x29c191c34304e2 0xc7c3f3803b0586))) (q (q (w 0xdce12d82a286d7 0x61c153825d0595 0x1d7c3d4819d06d6 0xec12087670586) (w 0xb2e18f87e70132 0xb0c12281b10645 0xc7c3f380a70596 0x42053c03b0132)) (q (w 0xb2e636824583aa 0x3382191c4991651 0xdae01d82d9022a 0x1dc21bec31f1065) (w 0x10141fc837d0476 0xb2a1c7c0a70132 0x106c61043ab9a56 0x100e6a085e2879b)))) (q (q (q (w 0xa92206c25d09b1 0x2bc4152450984ba 0x1c6a289c25d0b6e 0xf542af4527982e) (w 0x13fc45745df8a6e 0x348446545ed9136 0x198e1c780990456 0x8ac69085270add)) (q (w 0xa8a293c38f0132 0x2732151c1d5022a 0xe3c04c822b1a42 0x1c4e161883a8cef) (w 0x210a098c13109f5 0xec18f82c3058e 0x21142d98d648e37 0x210422d8a3501ee))) (q (q (w 0x265420d895f0e2e 0xdb43548cdd0d72 0x8ac01d831f1a42 0xe3c2b080a70132) (w 0x8046364749875e 0x144c26b474b8436 0xdb42b0822b11f6 0x20d43a4883d0e96)) (q (w 0xec04c80a709c6 0x18746204749863e 0x20dc3a4837c8e97 0x10340984749863e) (w 0x29c01d81d7081b 0xa9463681150eb2 0x1d2441d81d7189a 0x210c053803b063e)))))) (q (q (q (q (q (w 0xea3a4c71b063e 0x22d6053871b0756 0x34942f1844708f9 0x250468e48bd821e) (w 0x15bc48387210686 0x348445e84fd0a3e 0x1c6c04c838f0456 0xec05385610e92)) (q (w 0xd0c1cf8b0e917b 0xec45e81871a4e 0x22ba45ec7490e36 0x29fc207841b0b3e) (w 0xc640a488b30936 0xd0c3e1827f04e2 0x3dc38d8d210ebe 0x1d2445e8879110e))) (q (q (w 0x21a40f686aa917f 0x18ec30e89df0ade 0x320437686e70786 0x244c5458ac10292) (w 0x6ac69a87c30822 0x1e8c43c88bf0326 0x215c4498781110e 0x3dc08788bd0fbe)) (q (w 0xe3c115803b1a42 0x29c04c87490476 0x21e21e1c8b50096 0x64c0d58d350836) (w 0x22bc443823b0f02 0x264053874904ba 0x1c6c01d83c3054e 0xa9c3a482710686)))) (q (q (q (w 0x1aae38d803b0786 0xa9c355827515e1 0xec38d83c30552 0x1eea1e1c561014e) (w 0x13fc2f688711aee 0x2464373861d0ade 0x171c1c780990456 0x9c41a181930786)) (q (w 0x1d7c62682a704ba 0x1aae053803b0586 0x123a38dc2c30755 0x32ec4e04749875e) (w 0x13fc2b787171186 0x3134154883b0392 0x264115803b063e 0xf0c355838f014e))) (q (q (w 0xaac0eb883a916b 0xab433b826f09fe 0xec18f86ab116a 0x1eba355c3c3014e) (w 0x2a2c0c9819902ea 0x17441d89b306ca 0x8a427e84ff00ce 0xa7c33b827704f2)) (q (w 0x3dc1c78d21055a 0x328c087878f0786 0x44c08a8011014e 0xc7c01d86ab106a) (w 0x97426c86d8916b 0x171c45a82a50ac2 0x45400887590786 0x29c01d86ab0226))))) (q (q (q (q (w 0xdb43288716916b 0x20ec27f88330ade 0x2641158d21116a 0x20d41e180f7071e) (w 0x2102328c31f0d56 0x103c2c284c90b42 0x2584461845909d2 0x13fc2d2856f0e2e)) (q (w 0x75c150883b0cc6 0x348441a86510392 0x29c04c822b063e 0x1aac07b83c3071e) (w 0x168443346518076 0xdb427484c90b0a 0x230c01d82a10392 0x258422d8459081e))) (q (q (w 0x348435580f70e2e 0x149e1e185270b4a 0x198e3bc89130f35 0x194411d810f0a4e) (w 0xec053809903ae 0x348435587211282 0x149c27f86628a4f 0xf0c69087211282)) (q (w 0x75c328823b021e 0xec35580a70132 0x198e0c383428a4f 0x104443f48b58632) (w 0x13fc3eb884f17d6 0x22f445a8d6e917b 0x1b8448948b58b8e 0x1e6c45a845912c2)))) (q (q (q (w 0x15bc2b684ff0ef2 0xe3c1158d210a4e 0x8ec08780f70786 0x29c04c81d70ca2) (w 0x149e355803b053e 0x15bc39089411225 0x1dcc3ca887109fe 0x8ac69081d70a4e)) (q (w 0x1aac08783c3071e 0x29c328823b0076 0x169c43d438f8132 0xdb4433452790ee) (w 0x9c433148b59136 0xa9432886ab0cc7 0xec1e18677055a 0x198c3284677871e))) (q (q (w 0xe3c18f8713054a 0x19dc27f803b0d56 0x142426c46638786 0x1b6400887590586) (w 0x454328838f0cc6 0xf0c2e386ab0226 0xe3e053803b0ac2 0x1d64161840d0549)) (q (w 0x31b21e1c1d70016 0xf0e0eb83c30586 0x9bc155836b0c19 0x26ca1b5c03b18da) (w 0x75c2bb8a7906f6 0x14ac29e8a1e881b 0xdec22d86c9141e 0xe3c41f8d2106ca))))))))) (q (q (q (q (q (q (q (q (w 0x14ba284c31f106a 0x20dc3828577875e 0x26cc27e85d70e72 0x1d6441e8d210a12) (w 0xab409884c903e2 0x20cc07b82c71086 0x8a413782ab081a 0x75c1b5800b0126)) (q (w 0xe3c18f83c3107e 0xa9401d8099014e 0x1d6409884d904ba 0x75c1e1836b0016) (w 0x24921e1c0a70076 0x1aa2206c57907c2 0x14ec41e840d07de 0x13bc2648551106e))) (q (q (w 0x13f4364894711de 0x3dc4d5806d08b6 0xa9415381c90436 0x3484524825d0022) (w 0x29c419836d0132 0xf0c41d838f107e 0x103618f803b106a 0x80400889ed06e5)) (q (w 0xec04c853b0436 0xf0c20684d7014e 0x7c464d852e86e7 0x283c27781c90452) (w 0x348422d86c911de 0x132c41a836d014e 0x142618f83c31076 0x3dc2bcc3fb1649)))) (q (q (q (w 0x21041b9883d0a12 0x26411f876d081a 0x20fc053883306da 0x20d41e1883b071e) (w 0x15e43b64373863e 0x29c1c7883f047e 0x1ac2206c31f0132 0xd7c1b086a907de)) (q (w 0x16842a8842b106e 0x14243648841128e 0x103407b811308b6 0xdb4690883d09aa) (w 0x20d41e1883b1066 0xdcc163827b04de 0xc7c1c7883f0076 0x27b414f8758881b))) (q (q (w 0x24642648d008a13 0x72410d83fb0a76 0x103428481910556 0xdcc13782c71086) (w 0xf0c41d883306da 0xe3c41f823f0eda 0xec41a8099014e 0x64c60e4373863e)) (q (w 0x34840c888331976 0xe3c41f823f0eda 0x103618f8099014e 0x1b244a383fb07cd) (w 0x3484419836d08b6 0xe3c41f823f0eda 0x3dc41a8099014e 0xf0c41d83a5081a))))) (q (q (q (q (w 0x21121b9c373063e 0x124424d883d116e 0x34841e6899d075e 0x103618f838f107e) (w 0x10344208d111491 0x20d441b87af06da 0x4412d80d702a2 0xc7c1e1883b0076)) (q (w 0x14261be83730282 0x34842cf840f17f9 0x1e3c0ca803b04ba 0x9741538ccf04f6) (w 0x20fc11f876d0076 0x1ebc04c80a7071e 0xdb42064579863e 0x1ebc2bc8841106a))) (q (q (w 0x20ec2848153106e 0xdcc0a0831f0786 0x16942d0450986fa 0x126c2fc868b0af3) (w 0x13242a888450602 0x23bc369896f09de 0x1b140e482a11082 0x20dc3d7840d0d92)) (q (w 0x54c1b6845b0452 0x3dc4f6883500ce 0xdcc0a0837d0a12 0xf0c41d803b1a42) (w 0x18ca18fc31f014e 0xec18f8ca3043e 0xdaa18fc099014e 0xec18f800b03aa)))) (q (q (q (w 0x356c3ac431f814e 0x2a7457788a10182 0x12641fd8cab033a 0x1d7c44187bf0292) (w 0x3484161887506da 0x226411d877d0076 0xc7c11e88650786 0x2661c78099014e)) (q (w 0x29c18f871b0075 0x10f409d403b8132 0x323a04cc0e901b6 0x11cc46940a783fe) (w 0x3a61d180468183 0xbca18fc3fb11a9 0x14cc2bd40cf819e 0xdce20d858a86d7))) (q (q (w 0x1b621beca6f054d 0x169c454438f83ae 0x86c1a043c3915a 0x83e1078b96881b) (w 0x1a0202bc1bf00ae 0x169c40a45098c92 0x83432f460d9026 0x28b44f78a348c67)) (q (w 0x198e04782288ca3 0xa9a33bc26705e1 0x1a061338b67005a 0xb4345c259054d) (w 0x1ac65a786a28d57 0xbc2210c4210c15 0x1c4e2fb824905f2 0x11cc38dc40511ad)))))) (q (q (q (q (q (w 0x16fc22285e4917b 0x22fe03289048b7f 0x2a0a328c3fd0ca1 0x148464b48c98836) (w 0x232e0eb82a48a43 0x19fa392c7250cfd 0x345c2fc48d58eae 0x1d1c47dc48b11b3)) (q (w 0x249648688db0d86 0x24de26089370cfd 0xbca4d1c24d0529 0x843c649ab8626) (w 0x9dc15349b38076 0xd401d87e49383 0x232626588c8939b 0x18044f7c5730bc5))) (q (q (w 0x2a0e18c85c10682 0x207a561c5b30bc5 0x20ac41288210e86 0x2e0c2f44743904e) (w 0x2c0e581851495d7 0xbc2541c2d11505 0x7840314b25861e 0x7240f882229653)) (q (w 0x2f2c4b684be9683 0x29b225fc10108ce 0x6643b04b4388e6 0x16c03e4b67833a) (w 0x318203ec17d02f2 0xa461c4b6d8076 0x33dc4024beb8016 0xec5314c17901e)))) (q (q (q (w 0x31060d88344983b 0x154235dc03b0d75 0x92c14d4c6184c2 0x32e61f0855e9957) (w 0x9fc65880cf0021 0x9ec15282a7005a 0x1ec2564cb184ea 0x316a66cc17902ea)) (q (w 0x13945b64c5b8836 0x182439c86750ba6 0x1cd2272c03b11b6 0x95612a85af0cd6) (w 0xd12335c2b31361 0x8440e4ce18476 0x99c2cf4cf38076 0x34464e382ca9a03))) (q (q (w 0x2446014d17990e 0x34861b683ea9a3b 0x1a725e9cbd30919 0xffc0244d25893a) (w 0x1fb2024c56f0ad6 0x11bc34e4d278476 0x2d3c39a4d3588d6 0x175c2e9846b0b62)) (q (w 0x238c2a08d349a83 0x15a6531861d0ad2 0x34d6250849d0d45 0x34924f2c46f13c9) (w 0x259c19944a18942 0x28bc27984e89a4b 0x194c0e944f389fe 0x8041124a2f8c26))))) (q (q (q (q (w 0x25d26b7c0651ab7 0x283c29549758116 0x28b425287b49ae7 0x29b26bac2f9061a) (w 0x277446d87470b9a 0x333c5d945cd91b6 0x2ece0cc8ac893bb 0x13da5f2cbe50c11)) (q (w 0x13f44e94d778436 0x35e611b8c7493a7 0x89c0c8892b0759 0x16742cf809109aa) (w 0x5042d2853d0ee6 0x17e42fd8193034a 0x8ac24b8333124a 0x2d8c436868d0e8e))) (q (q (w 0x20d417f803b11b6 0xf8c2734925903e 0x117c27e8a73097a 0x17942f184c9081e) (w 0x17e42d2859d0b3e 0x1b843a388ef092e 0x21b446d8a6310b6 0x21c449282ad12ce)) (q (w 0x207c41a82ff0076 0x4240a88190924b 0x168c220842a9af7 0x29cc3a388d89afb) (w 0xebc46cc49711b6 0x35ec6be84d310e6 0x35fe3b987b50122 0x68c0d2819f0f2a)))) (q (q (q (w 0xbfc01d8a8d0326 0x21d26c0c86d10b6 0xbfc01d844d16d6 0x67c6bf444d892e) (w 0x1e542268193034a 0x216c6c089670562 0x201c01d892510da 0x249640f883505fe)) (q (w 0x8926bfc3fb0a9d 0x137c24081f10456 0x153c1fd87729b03 0x216c4368091092e) (w 0x93441a803b1b02 0x360e40f880710ee 0x644114810d03c1 0x6943ca87730122))) (q (q (w 0x137c0a081f10346 0x201c12682ff0d76 0x20d46c18193103e 0x72414d4d8390ee) (w 0x36160c8822901ee 0x64c0d287730122 0x125c46a8879089a 0x21b433a814103e2)) (q (w 0x182435d84df10b6 0x249443b824d1b06 0x20d417f88070076 0x1b4c47d444d903e) (w 0x12942a748fb92de 0x238a6c1c405124b 0xe7c5d34d879a5a 0x3be2db80ee974f))))))) (q (q (q (q (q (q (w 0x1c6a6c4c1c90eb1 0x360c3da471b9a5a 0x362e40f803b036a 0x361c6c6c2d10ebd) (w 0x362c6c184050f6a 0x21d411d87730076 0x362e40f844d047a 0x293a6c7c49b10d9)) (q (w 0x35fc42d4d91835e 0x361e1fd8d869b27 0x1dcc3da84a51b25 0x207c01d81b10356) (w 0x11346c58a4f1b27 0x6d40ce87b49b17 0x113411d87731b16 0x36540d087949b2b))) (q (q (w 0x113411d87731b16 0x11346c58193149e 0xe1c21a8474889b 0x125c53283e90bf2) (w 0x216c4368081075e 0x196c34d81fb1b02 0xacc1578613038e 0x25bc34a86bd0666)) (q (w 0x137c486820d00a6 0x120435d875d0c12 0x92401d87d310de 0x20d4403811905fe) (w 0xac438f8b2c886b 0x201c01d84350f2a 0x207c226883505fe 0x19d40f88d84886b)))) (q (q (q (w 0x1aec30484df0282 0x1dcc04882ff0076 0x924403881f034a 0x10d40c98835089a) (w 0x11d611d870e886b 0x9c434dc26f0685 0x9c413789908e1f 0x1c3c6c984349b03)) (q (w 0x1c3a6c2c435089a 0x113421a8d850326 0x11364a28336886b 0x236a387c31d10f5) (w 0xe742bf49458076 0xffc3584d858746 0x4d401189e89b17 0x27a613b827d0272))) (q (q (w 0x2f8250bc5b3142d 0x12645a94d93863a 0x365e32986129b2b 0x130a6ccc0ed0505) (w 0x78c5174d9b892a 0xec46e89a30036 0x19ac27282fb049a 0x1f4c437887912ce)) (q (w 0x16343048675106a 0x93401d875d0e4e 0x179a272c80710ee 0x2d0416f4a2f9706) (w 0x21dc3878be09683 0x21ec40f8807049a 0x16cc219470f886a 0x8ac38f893e8867))))) (q (q (q (q (w 0x741f64d9d8076 0x2040e483af0536 0x7ec112822310b6 0x834309865b0c16) (w 0xccc16f82af03e2 0x188435e814d0296 0x243435d86950cea 0x21b46ce8609118a)) (q (w 0xec3e9886f1092 0x1c3c41a8807103e 0x5e40a086ba83f7 0x68c3ca420d81da) (w 0xc74126820d0e1f 0x8360c98d9310ee 0x7ea6cfc0f70321 0x21ec403881f041a))) (q (q (w 0x366a0fdc835086a 0x1864351820d87e2 0x11bc23585d303d6 0x19ac46f8941118e) (w 0x21e44b3890d12b2 0x1f4c43788490866 0x20d417d88070076 0x180c2d2886d103e)) (q (w 0x21ec42d81fb05f2 0x17042724433886a 0x21ec30185a50866 0x207c0fd82f9086a) (w 0x29413d81348867 0x5e40be86030316 0x1dcc0c9870f01da 0x243c5b644e5834a)))) (q (q (q (w 0x7242dd88770e1f 0x201c01d8603044e 0x139440f843510f6 0x69419687730122) (w 0x21ec0fd82f90866 0x28520fdc835086a 0xe9c21144338076 0x10bc1c3824b0847)) (q (w 0x10cc170848d0986 0x296c24c8bf71b2a 0x25344a0885b10da 0x24fc34686930cf2) (w 0xbf4403803b10de 0x20d440f81fb0f6a 0x1ed441a819f0456 0x2d045b6438783f6))) (q (q (w 0x93401d866d0cf2 0x28562d9860289cb 0x2794125842f0845 0xb846ca848d0982) (w 0x19e44a684e51282 0x259c199868d0d26 0x201c01d886f10f2 0x20d40cf849905fa)) (q (w 0x9dc1ad81e08497 0x16cc5028a4117d6 0x21dc12686ba8847 0x201c125842309cb) (w 0x1ed417e843510f6 0x7ec52d885b070e 0x108e41a881f10da 0x1392502c03b16d5)))))) (q (q (q (q (q (w 0x21d41258423142a 0x296c24c819f140a 0xbf41c3885b10da 0x201c40f81fb0f6a) (w 0x7ee41a843510f6 0xe1e34686790865 0x108e0d283fb0899 0x15b46a8853d17d1)) (q (w 0x117c69687170082 0x21d458d83f911b6 0x1dcc0d4823f063a 0x14b2226c22b0846) (w 0x283c46e848d05ba 0x243453189490d86 0x21cc0e483af12b2 0x2cfc29e85531482))) (q (q (w 0xa62272c81f0076 0x2bc0e481731b3e 0x1dcc0488041044e 0x153c4a481a7034a) (w 0x2c6c1fc89591a5a 0x1a9422684e510ea 0x21e440f84910076 0x8fc2118772889b)) (q (w 0x281443a824b0456 0x11343da8a5b033e 0x21ec403803b12ce 0x7ec2488835086a) (w 0x92e40f886d10b6 0x1dcc2e08b7d0845 0x108e115851d047e 0x1704300853d0e6d)))) (q (q (q (w 0xfe443a822b063a 0x1244352842310ea 0x21d411f87728847 0x67c4a98a0507f6) (w 0xec11584230f6a 0x17f42f044238922 0x113628e89c9167e 0x1dcc3ca80411aa5)) (q (w 0x153c0c981a50346 0x12ac226887507f2 0x1136248803b0d4a 0x365443b8249142d) (w 0x19e44a6843305c2 0x85437444e58076 0x130415784370792 0xcd40b6816f0986))) (q (q (w 0x1a3432086e10666 0x296c17e819f09ca 0x92c211844d0f6a 0x7ec248885b10da) (w 0x1f4c4378849106a 0x21ec403881f0076 0xf840be416f886a 0x9ec13c860700fa)) (q (w 0x7ee18c86dd0356 0xd0c0d788e10e35 0x67430185a504f6 0xc6443c81fb0f6a) (w 0x9ec30141fb8ee6 0x92e18c8341042b 0x8f443a823b03f5 0x21ec0b7824b100e))))) (q (q (q (q (w 0x64c61341fb886a 0x216c6a7854f1a5a 0x8ac248803b080a 0x8ec3b9823d10ea) (w 0x1694683424b8632 0x6bc6c387728793 0xc641a28c410326 0x7ec125803b10b6)) (q (w 0x207c21a887b02de 0x92e24c854e83f7 0x2f6c0fd43e18076 0x108e21a887b02de) (w 0x2e2221bca550add 0xb441a184370326 0x8ec3b984050b82 0x10de54188750456))) (q (q (w 0x1dcc226c4050a9d 0x10dc1a28c410326 0x2a0c43a803b0632 0x5bc0fd84230922) (w 0x5be40f843510f6 0x21d44d384851261 0x1a545bd41fb90e2 0xe0c28a44238c12)) (q (w 0x12f221ac4e909de 0xb441a1443788de 0x1906040819089cb 0x1fb2374c4d109dd) (w 0x134c04d416f82de 0x1c6e53c8a1e8137 0x89a46ec5530af9 0x2446bd892b048a)))) (q (q (q (w 0x17ec3b987b50a7a 0x1d1c0c981a5033e 0x2d8c46d85cd0456 0xbfc01d8b510f2a) (w 0x2ef2122c16f103e 0x92413484df1946 0xebc5b188d90456 0xbfc01d824510e6)) (q (w 0x125c42d816f103e 0x42122c87910da 0x17360c88639011a 0x91643d82450fd9) (w 0x21dc436849711a9 0x235640f803b05fe 0x91643c887b048a 0xa9a46cc4d30261))) (q (q (w 0x281608789a784ba 0xaec3ca82ad02de 0x21b2122c879048a 0x91446a4a17892e) (w 0x3172122c87b10f2 0x8fc2be48d589fa 0xfbc1fd853d0ee6 0x32fc26185fb10ea)) (q (w 0x1a4c4a0868f12de 0x2d062038d0e943f 0x2d4616580931ab5 0x2e3c156822b1492) (w 0xec42d8a1f0666 0x21b424b881f05fe 0x5ba5b1c87b02de 0x2df61228b7b858e)))))))) (q (q (q (q (q (w 0x8ac332845f1671 0x19960b7881f0076 0x269c1508c190b41 0x199449c897f0b6e) (w 0x2745b184d516fa 0x21ec0b7886d092e 0x2763f6881f048a 0x68c3ca82cd1409)) (q (w 0x2760b78245013a 0x144a2d0ca1f10b5 0xec2d08333055a 0x125c04e881f05fe) (w 0x21ec0b7824510da 0x54c16546658fda 0x1d1c5798c8c934f 0xb84008867903b6))) (q (q (w 0x1734124814102a6 0x285c52482a70552 0x1e543b982cd021e 0x67c0d181a50f6a) (w 0xec04e86650326 0x91440f887b05fe 0x2bcc211409d82de 0xe0c25087008847)) (q (w 0x132c47884e9086a 0x21ec17f8d9c8943 0x34ac5a845cd903e 0x5bc12285cd058e) (w 0x108c0f484a08ccb 0x1a343a38a370666 0x72424088db12b2 0x17345be893903f6)))) (q (q (q (w 0x21242b0866510e6 0x21ec17f803b10de 0x5bc12285c7103e 0x2763f6809d10ee) (w 0x207c17f85a1127d 0x7a643d886d092e 0x24e457885a514c1 0x125c5be81e90456)) (q (w 0x21ec17f803b10da 0x1fb40b78245103e 0x18c467409d813a 0x7a60eb8c4d054a) (w 0x64204ec09d1069 0x43c0488d7b134e 0x1dcc16687ed03f7 0x68c0d287b50f2a))) (q (q (w 0x91404e8193033e 0x1d1204ec83502de 0x2f14548424584f6 0x1a3443c87951a5a) (w 0x2662211c8db0e72 0x16ec2cf82a7087e 0x232c26a448184ba 0x1642250c25d0aa2)) (q (w 0xb1421145a18996 0x17360b7881f0076 0x19962be8b3f15fd 0x8040eb84d713f9) (w 0x22dc16584810eb2 0x8ac5cf44819a56 0x172c2e4833711c6 0x132c274858d09fa))))) (q (q (q (q (w 0x313412481c910e2 0x28dc08782a70552 0x2564211868d0e4e 0x128443b88db0eba) (w 0x207c01d848110e6 0x20d42e6887902de 0x21b2211c875013a 0x1c443da44818932)) (q (w 0x179424886a508be 0x2e442e088b70a3a 0x12860b7881f0456 0x231424882f90c0d) (w 0x15cc2f2845f14da 0xec1158b910b82 0x172640f816f10ea 0x256451b8d5f09d1))) (q (q (w 0x2a8c27e88770996 0x135440f803b1722 0x21cc0b781e910e2 0x128449583aa8b9b) (w 0x17321d5c16f0aa6 0x108c5bd83ab0b92 0xeae04e883510ea 0xec156822b1361)) (q (w 0x350419b4423903e 0x1cf2250c68d0e72 0x238c249871708de 0x2124438854f11b6) (w 0x24722e4c87910de 0x2443b9823711b6 0xfe42e481d7044e 0x207c01d885b10da)))) (q (q (q (w 0x108c292816f0bd6 0x75c52045cd90f2 0x365c279471182de 0xcdc2658233045a) (w 0x256434684a1146e 0x21bc43884ff11b6 0x5bc142803b0fa6 0x1c42250c81f10f2)) (q (w 0x173443984a10846 0x2742f58835055a 0x1722211c7ed0756 0xec42d886d07f2) (w 0x216a279c81f0a4a 0x236c48e85c987f2 0x13cc0f4822b0076 0x21e40b787ed103e))) (w 0x4f38bd6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(10,8296332496021207130562548075782162),(16,102816552321087),(21,864791193812328511),(24,128106460790951),(26,1425470),(29,516155),(33,693638465322098830),(36,500914421562680092332521828884723802636322),(43,3689686618252960423976),(44,124824321182498850242396171),(47,112163810410637),(48,792729753094414482),(49,96768768655499),(50,129207784038539),(52,129207784136843),(53,129758144512204),(55,2028404380540865417948601748922374),(57,703177750965524787600633831443),(62,66498447197151379519078544),(68,2809918),(76,527418073891008798754985894024),(77,1139547611231772903),(78,138551351525462),(80,105565330817087),(83,1058449279075877039),(89,1002755310541218761608228102150),(93,34759975017706602023329818),(96,4464634533975779704857),(102,1099011912359174291),(103,846779546229465235),(110,69289822828893943172513708602137223194),(113,12322816898391328563207),(116,128103306305670),(119,136905506881729),(148,12550873258),(152,127008760971398),(153,138554572808366),(161,32245729223885093587722448002847699104519587905561),(172,846779545692643467),(180,673463562802440916150167601159),(181,13208386729564038815782),(183,12483739734),(194,297137347494842340576483147810),(205,1139544862251368636),(218,12953297049),(227,1819509227992186914),(232,1324087979945549830),(233,1324114368224616454),(243,7302553858654636807934968194465862),(244,1040432681274704047),(250,13355924648406880313355),(251,1342104577746755594),(252,1342130966965354539),(253,55617339998821825989779601),(262,1585317101915709472),(263,30225396254375142505070602),(266,139102986404025),(267,139104932520041),(284,134156727894237),(290,16980476089),(293,409871550716837917),(297,3936251688831021646868733900778557884997058589),(298,36272091640008663909163026),(299,1751962931102638098),(328,129758144512075),(331,106115490046112),(337,828762948696924295),(350,139101174423712),(351,12953510045),(352,297135834677153674679864803352),(357,828762948495360138),(385,123617277192009961460531234),(399,36573843321925023157133329),(401,3357703778866424946714),(402,1751935443647545398),(413,102265051635847),(420,134156727894228),(429,1121530463808970936),(437,8892389116999019921579),(440,12322888955985366491143),(441,13651113095330339184727),(442,74962367014719950362837190),(446,6899911046514189877382),(448,106115422748829),(450,9335133471323024908448),(451,11843327642267988451354),(455,9150666051479267631279),(458,127008761258150),(460,1139543212648243404),(469,7084387490049943060512),(470,116009685147786),(474,262466865186225991416331452422),(475,454634856505781752285016908601761049657410),(480,1504253408134668358),(481,9298249016208954138736),(484,1139543212648005749),(485,34760417753075723381891134),(486,34759975017706604842237978),(487,126941195970631135958482956),(490,129207784546474),(494,53198639723788536736989320),(496,409871550515511325),(513,1121523862913605782),(518,7121289990348647784615),(524,12550791307),(528,963152110539021030930667094022),(529,9150449853955389964320),(530,846853145309220565352855535686),(534,103367400792108542938767439),(537,11585073225236054728730),(538,891425031574052344718489354278),(539,1585333595462565961),(541,127243722573444371188432916),(544,133605831123122),(550,508957339588755473),(570,869298093920854161),(575,16644776088),(576,6241828893),(578,76171514199768163258138800),(592,41210733284092407428231135605226405920),(595,2515266406971510306941989988876316),(600,16913244316),(601,1585329197147226129),(607,284754017687187878264692801561),(611,4464621031972453687313),(614,194620672491619),(615,194621209362531),(616,194621209395299),(623,562985691509047338),(626,136902151209120),(633,5132063719014613085754348123201568),(643,299613227610234533880162254882),(644,1427696060410953762),(646,11678122065),(648,277330306866276256178097160226),(649,9187573055370552598703),(650,13282196226605859799080),(656,76171477306280015973630128),(659,1135040155125456982),(664,396364600662540310),(679,50582904094752),(680,139104530219186),(691,6973711533054328791094),(692,67294621737980199399420334780942106656),(696,15906709713),(698,1094503917638443208),(699,13355924648408021327914),(700,1094498968359288949),(713,1121529914053157080),(720,13651108587333000773682),(726,1040455770549117063),(727,1675405039932162132),(728,1675407238955417684),(730,1094473127419191359),(732,874016801191291753827765051447),(734,414381199000584218),(735,1139547609755197624),(740,7584006225),(748,76473745654662473696542925),(749,1135033558256771143),(751,1135039063265132714),(758,9150675058121249792105),(772,3539006),(773,14351864145614343323654),(774,9150675031733708955702),(775,14499438098204019736582),(776,14647012050793696149510),(777,1747451633954258978),(778,14942159955973048975366),(779,15089733908562725388294),(780,1842027226129039394),(781,15532437764030356406310),(782,3481969),(783,1035929081647349934),(784,3547451),(785,309519165923766794971811274812),(786,1769969632091111458),(787,3186959),(789,279798327856874156190974746638),(790,76473561182700542774075563),(791,3547409),(792,96768768532615),(793,19949416066653954139832326),(794,3186967),(795,3350807),(796,693638465322098827),(797,3547417),(799,3350811),(800,87971266215951),(801,139104664256712),(802,3547421),(803,1787984030600593442),(804,1805998429110075426),(805,1801475039548620854),(806,1135012671428460607),(807,1819489438058102838),(808,309519165923766788373264859153),(809,3186983),(811,59485042142221567771490253207658119174),(812,3350823),(813,3186987),(815,19949416044135956002979846),(816,3350827),(817,788223404419457159),(818,1139543212715114672),(819,1801471740409700370),(821,4464404833902042415136),(822,3383607),(824,127008760971407),(826,3547447),(827,1094478076094898346),(828,3383611),(829,3416379),(830,2842939),(831,14020088512500852293692),(832,1094477526137757831),(833,14499591248083033849922),(834,128452353245149422426865676),(835,126034501605920164077453324),(836,3187043),(837,102816686727318),(840,4888645085047202400040100240490528),(842,3547457),(843,139104597278905),(844,2028448957264014187361744988487686),(845,106115490013344),(846,14942313105852063088706),(847,1540278906819895321),(848,106115422896285),(849,15052993570294320398402),(850,139103053611165),(851,3800425643785434152982),(852,100949254004974105169363023),(853,842274297670328455),(854,3023201),(855,1562793056464879630),(856,2292159898610742275262897157709858),(857,94905288935628472513347613),(858,3246987288378477903886),(861,32989308665882),(862,3514703),(863,3187027),(864,96716463925155532466552861),(865,3514715),(867,1630433372470599754),(869,3514711),(871,2842686),(872,136128068501605072126751667837006543773702),(873,3416411),(876,1117024664487215270),(878,139101174431901),(879,3948017612972844769342),(884,108211921663782136048042022),(885,12322934004626561294410),(887,128654538793115),(890,1378133375638200343),(892,1121528814205984976),(893,101167352135815),(898,3383659),(899,3416427),(900,32342381650910976496189482),(903,4243030392569445408806),(905,114854852711354002884624435),(906,8633918497494601515146),(908,133606435250386),(909,1085497268072161446),(910,846779546028163211),(911,2629694),(913,864791193677455376),(914,13688047119174080364604),(915,3416435),(916,3449203),(923,508966136889983024),(925,136905506832567),(927,4464634531228745654297),(929,599233709660911500678794788878),(932,12765628834200420999194),(933,1914160141344309296),(934,12654984399105542512714),(935,1630397080600928354),(937,1080959577744744497),(938,1058470169796796554),(939,3121214),(940,129204361674891),(941,11806479192865622130736),(942,3407934),(943,12953518237),(1114,1089997561311977543),(1115,139104396075228),(1116,1504264403250921542),(1117,12323542065895017365574),(1118,36574286196905179516968977),(1119,8670987630975357599883),(1120,14832836817),(1121,3383655),(1122,292768064666468384),(1123,3449209),(1124,284758551638698843234070356047),(1125,1040432681274720431),(1126,1094503917638443206),(1128,34760011924706101771370518),(1129,4464634533977927385120),(1130,136905573081177),(1131,4464634531778367258656),(1132,1094503917570801798),(1133,3383358),(1134,1139543212648169648),(1135,544999332492329016),(1136,1116981224045748279),(1137,48383880839200),(1138,36573843430029008950460454),(1139,34458075451054093767082002),(1140,1080990364070625361),(1141,247613398103517356856353030178),(1142,16980475997),(1143,3481959),(1144,4243233078742872473638),(1145,544992735422562360),(1146,4464634545523806371902),(1147,1855549574715605048),(1148,2028466291749516073564784185065478),(1149,1032515441575152628765896966170),(1150,3022910),(1151,3948013102772590354446),(1152,309521584070549424160954171448),(1153,1085497266327126161),(1154,1058448728514674830),(1155,8523265060698026549423),(1156,828762948495417479),(1157,131951865233501),(1158,3506238),(1159,2547774),(1160,18136064257745605194104854),(1161,1585329197147168785),(1162,102266795728959),(1163,102266258858047),(1164,193524852006992),(1165,111225640025567413313937456),(1166,1020099166546521173416250572832),(1167,1094477525801844870),(1168,2028466290842674116885172300431366),(1169,2028466291749516060052333485178886),(1170,562993938047434781),(1171,109962371203209),(1172,2973758),(1174,160950945671178490103353049114),(1175,1139543212648366288),(1176,1121528814205984944),(1177,1139547611231568050),(1178,851266649557827642),(1179,37783396492987540009615392),(1181,819735406127923254),(1182,1544801199621603384),(1184,3514721),(1185,2892097),(1186,3383355),(1187,3481935),(1188,3449143),(1189,50583441113150),(1190,3383643),(1191,2892123),(1192,3121499),(1193,27808245622956329145860125),(1194,86322065850502),(1195,10537361542),(1196,3440702),(1197,103366643826845),(1198,2629943),(1199,3449175),(1200,3383639),(1201,4612172457219889520669),(1202,2810191),(1203,1116998272918667321),(1204,1040432131183337622),(1205,136351656386614),(1206,2892119),(1207,3416445),(1208,16617114724944771795730637837180223498),(1209,2810177),(1210,842269899086766219),(1211,842261101517365390),(1212,106115556360250),(1213,14315123807345938333762),(1214,1139547611231617208),(1215,136905506881720),(1216,1139516821147631770),(1217,103366643826827),(1218,27808540770861508565794848),(1219,842269349062525062),(1220,9597706318),(1221,12550627462),(1222,6899870495975064780863),(1223,1062978718233223343),(1224,1085473625686343855),(1225,13577366650333239771215),(1226,3383631),(1227,2892111),(1229,1544785255830536266),(1230,34760011924706101771681818),(1231,9298280537558256320614),(1232,34155991790799201449361446),(1233,93695994050526330485137430),(1234,1139547611231748312),(1236,2941271),(1237,139100771729562),(1238,1121515067424571552),(1239,15089909585234157207586),(1240,292768064398032928),(1241,819743103312715800),(1242,1040432130981970062),(1243,1089997560506671187),(1244,1134992872366907451),(1245,8929061886975671803965),(1246,842269348726947979),(1247,1135002774078496829),(1248,103916131205270),(1249,1117025214578606256),(1250,1504317179809054790),(1251,102816686727315),(1252,132505715417264),(1253,138554573168849),(1254,1523886),(1255,6494024117452704669832),(1256,3383667),(1257,132502963200105),(1258,309520072064607570598071566368),(1259,37783396492987538130534425),(1260,12550873242),(1261,37783396497499936803749944),(1262,100617260572735),(1263,3122240455364105195389349438561857214248787978),(1264,247607956756593337525648572422),(1265,13872496542212319518776),(1266,1585333594590093344),(1267,1612380482732572742),(1268,6973621448971180490896),(1269,55616491349509745386061958),(1270,12282159242),(1271,9187577559523492561073),(1272,13651153631026661179442),(1273,8633913992245169733770),(1274,1116976274834137143),(1275,2398355985197953187869),(1276,1085473625417687185),(1277,1589837195895308344),(1278,1139543212648317098),(1279,1058448728581857422),(1280,139102985822269),(1281,1657386792259026961),(1283,13651108582383788974135),(1284,11843088949288446083094),(1285,139102986403957),(1286,139100838338653),(1287,3481963),(1288,16980476124),(1289,8633913992245169840270),(1290,1139547611231649980),(1292,139102986403949),(1293,139102985756733),(1294,279256166205636650),(1296,134156726722611),(1297,886441541578812005919631360070),(1298,1135040155125456974),(1299,96218408665137),(1300,1139544860908855483),(1301,139101174423728),(1302,14020088508102268911676),(1303,1121523864255791257),(1304,9150449786876590481433),(1305,864791744977363008),(1306,13577366650333239574576),(1307,3449191),(1308,7084252354570109820987),(1309,121510599164104),(1310,9150670557827942711496),(1311,16712007896),(1312,1053944579198673062),(1313,460550268420589904088094875662),(1314,8855301915235832389696),(1315,13872496542762007986201),(1317,75264635322574957228515506),(1318,1914089222441615402),(1319,12953452704),(1320,4612194984014522073136),(1321,1094477526070509718),(1322,136905573728361),(1323,1094477526070542490),(1324,16644776141),(1325,85767678812187),(1326,14564253830),(1327,134706483708114),(1328,563013731270246460),(1329,3473470),(1330,562999987106463776),(1331,1094498968359362743),(1332,101167351906451),(1333,4612231017210124419128),(1334,50583440965664),(1335,842273747645841542),(1336,414381199000682558),(1337,562999986703908926),(1338,693282995252667918627511648273),(1339,27808651527896491276943374),(1340,127007620407462),(1341,136905573990589),(1342,96718677547956825762299933),(1343,27808651554922487624187926),(1344,100063276326966),(1345,139104932995265),(1346,4169378540207890579470),(1347,62871485144761566481203340),(1348,1121528813870252208),(1349,3247018814125625311254),(1350,292768064666533920),(1351,132502963167313),(1352,62480206769714182103696266515259326489),(1353,32342381650910976496230442),(1354,16443203754),(1355,36574175471417936736157721),(1356,1558314196654440474),(1357,16106790929),(1358,3394610785512663023642),(1359,35063091961364546388115530),(1360,16309305554),(1361,136905506963639),(1362,562998336093945885),(1363,279255615845777434),(1364,9150404751430072582169),(1365,563013732344234046),(1366,2744382),(1367,279253966913945622),(1368,3246987288378746650656),(1369,783709903885099031),(1370,414379548592291865),(1371,1657386792527921231),(1372,1585333595462172697),(1373,950360688727310483),(1374,1121530462130856089),(1375,69293514628534381390676508779802746962),(1376,4169450597799847788561),(1377,1139547611231748280),(1378,105565331505215),(1379,106115489988765),(1380,4612172455569682333725),(1381,15975159621249294188566),(1382,109413756493959),(1383,190771442090016),(1384,307044495029306091031447011394),(1385,3394597274164025098262),(1386,105565599940671),(1387,1139547611298758872),(1388,235851418894416),(1389,136903694680169),(1390,111230362855973273595412528),(1391,134156727894201),(1392,1121530463943147736),(1393,138548129792081),(1394,127558852821192),(1395,9150666051479267770566),(1396,1121530463808970968),(1397,9187577554573475643545),(1398,188572418900048),(1399,3394597274163891191830),(1402,1121515067424317557),(1403,34760011924706101771370522),(1404,32342160285471891928522766),(1405,309521584070549424159477661725),(1406,16617195862012337906097615151594356742),(1407,1139540462124204220),(1408,85771571306524),(1409,2434166482744992868098160277864488),(1410,1139543212648317132),(1411,6957492958207785945055953966006304),(1412,284758853980834210783664201807),(1413,309519165997517732023195992098),(1414,13577366650333239771216),(1415,136904768463032),(1416,1121528813870399688),(1417,114857140314784724117061689),(1418,35737819283481),(1419,13208337187768711700559),(1420,1062978719844114637),(1421,508957341333971006),(1422,1058448728716075162),(1423,11678187609),(1424,1585329197415637009),(1425,4612208484366701297693),(1426,1139516821147631786),(1427,106115221553305),(1428,8486322025807343607942),(1429,1589832798117167152),(1430,11806208975238779568153),(1431,14905419598461042745378),(1432,114852565094406983399596124),(1433,132505110683753),(1434,134702792401050),(1435,1139516820409286813),(1436,136905506881719),(1437,1094504467595583692),(1438,1085495067505336465),(1439,132506990485680),(1440,132505379938449),(1441,544986136607719449),(1442,4612208486567603830816),(1443,103375480398456633684475911),(1444,121509726724252),(1445,1094504467595583690),(1446,931043344219167655751412547668),(1447,15089945614032249954338),(1449,12765561280206010277917),(1450,36272091640008665385730114),(1451,1751929944545746950),(1452,102816351076506),(1453,12550750362),(1454,12618036865563303231567),(1455,136905506832571),(1456,213862662848611),(1458,9335142504913780211913),(1459,83572547657757),(1460,6490997537323797525305167186427936),(1461,508957340729851936),(1462,11437499272096421175334),(1463,106115490046128),(1464,1139544862318362829),(1465,12282282134),(1466,15503646855),(1467,136905573728345),(1468,136905572950073),(1469,136901681422422),(1471,1585335794150318160),(1472,127558852821209),(1473,136903761952921),(1474,1121502421899804825),(1475,136905372664009),(1476,202866069995552),(1477,1121523865061171353),(1478,96718677547956825963823136),(1480,139104932921527),(1481,139104597278907),(1482,139104932823227),(1483,30225285510860305464573962),(1484,522480785270915134),(1485,136905372786904),(1486,842273746773524627),(1488,14564253847),(1489,136905573990583),(1490,102816619405466),(1491,128107668988056),(1492,264948790447355718859068014621),(1493,87970997714971),(1494,87970459901975),(1495,1094478076094898330),(1496,117570471157442691406618630),(1497,4612172455569682309145),(1498,1094477525197996179),(1499,4169450606598625550368),(1500,1585333595127021600),(1501,1855549574715605080),(1503,3039575),(1504,693273019548548698589418889223),(1505,36574175403855696391241760),(1507,1589832797848731696),(1508,4169432583401338306577),(1509,12618090910408166268950),(1510,12618090910408166268998),(1511,8965964399367460831366),(1512,37783396492986990186651673),(1513,227808473021303582470382632986),(1514,139101174431904),(1515,139104932790456),(1516,139104932823228),(1518,139104932954300),(1519,264950301641537240492568870991),(1520,139104530170044),(1521,139104530301116),(1522,279256166205571098),(1523,8892375600151817486536),(1525,8633913992795529732231),(1526,4612208484366701273105),(1527,1058448728715903115),(1528,8855306453475109773486),(1529,1035933479626129471),(1530,37781330205425513064038426),(1532,103916399575194),(1533,1094498966211616915),(1534,3357703783264471457818),(1535,133605831155925),(1536,792729752825897095),(1537,1085463728873414798),(1538,1058449279075868826),(1539,72846377854976078946623630),(1540,14564352146),(1541,8486322025257252274310),(1542,71032878224384719387189382),(1543,139104597278899),(1544,1085463728604979342),(1545,103366643761309),(1546,1058449279075868829),(1547,100953939833753197487767566),(1548,14564352151),(1549,136128068501602596246709990553058151620614),(1550,3473467),(1551,3394610785512663367712),(1552,27506309415048039130251290),(1553,133603280773290),(1554,129207784259722),(1555,106115489857689),(1556,10201538649),(1557,869294795520090166),(1558,1094478076094660755),(1559,106115221422237),(1560,299615645461891774238419107865),(1561,136905506963643),(1562,106115221553297),(1563,103366643761299),(1564,8633913992795529527434),(1565,864770298728800320),(1566,96218677100583),(1567,1121528264047395016),(1568,106115489988753),(1569,124528030299842039285153840),(1570,8597218681173656813710),(1571,6899906535768877908119),(1572,6936818041062713122950),(1573,102816082509963),(1574,1040432681274695830),(1575,72844311567401956903420048),(1576,83568924041249),(1577,6272586602631016144947),(1578,1040450824424702118),(1579,79172421206097),(1580,1139544860371943580),(1581,111829918476942290041921591),(1583,1878064824006098994),(1584,139104530219195),(1585,3652653506969536118790),(1586,32342566145363964701524006),(1587,127008760782983),(1588,1878064273109434418),(1589,100065759912075),(1590,101167352037514),(1591,84122774159498),(1592,10268893322),(1593,13651113095330943262770),(1594,13577312602188029493265),(1595,7084112722640696229920),(1596,136905574211810),(1597,1585335794216992797),(1598,1504264403250921486),(1599,100617059221639),(1600,3357667750069405982746),(1601,8929021365024385925136),(1602,102266795933759),(1603,102816149790859),(1604,9187577558973468688568),(1605,96768768688283),(1606,1121530463741853880),(1607,846779546095444138),(1608,133605830893746),(1609,96217066496138),(1610,138554371817681),(1611,1135039612953886896),(1612,9003105606937211265195),(1613,864749957629435968),(1614,1035933472713662528),(1615,1094503917571063974),(1616,117112015749264),(1617,11745247375),(1618,1094503917638443174),(1619,105561237168192),(1620,16309305529),(1621,93694038682141518159069203),(1622,74962293209700666021634215),(1623,3948013102772590428177),(1624,16443203767),(1625,3394556734617197617166),(1626,8523260545001891299391),(1627,127008760971335),(1628,138554573168781),(1629,105560029061184),(1630,14832787602),(1631,1585329197416046624),(1632,2332742054721546701969483549163546),(1633,1099011914573693074),(1634,12550873249),(1635,864791194482761756),(1636,138548934844507),(1637,824254950485901447),(1638,70727916529743920173105184),(1639,12416393279),(1640,95667981844513),(1641,37782916841612276182507549),(1642,13577348635934797389872),(1643,136349643128921),(1644,623985859804967667872587481233),(1645,13208337187767973437478),(1646,26599578134329822517215302),(1647,101717107851414),(1648,869298093920878737),(1649,4464621029224211488785),(1650,105565600006207),(1651,1139516821147680944),(1652,4746544415960542909805972800405518),(1653,837755298839748666),(1654,14027415690),(1655,1035927981665935530),(1656,25577393810342749760629556947743772732714110763015),(1657,100066296184895),(1658,12322906976431257542726),(1659,12322906976431257542670),(1660,56524034363536096271450254),(1661,1053947878135644223),(1662,3948013103325701980174),(1663,96768768688143),(1664,1099011913835569335),(1665,139104932954299),(1666,16912711773),(1667,1139544862318485692),(1668,12765628834750780792858),(1669,8486321992267675230262),(1670,106115422748825),(1672,842274297670393994),(1673,1058470170803527855),(1674,96218677297287),(1675,842274297670402223),(1676,139104060145757),(1677,2028448957263792727353669141536777),(1678,132502896590993),(1679,7969714099905612644415),(1680,12322888959833724805134),(1681,7121271971001799016591),(1682,6490985149463174427969807282831392),(1683,106114751537238),(1684,136349643120727),(1685,12349530259),(1686,16644243545),(1687,34760233285634986286137366),(1688,12617998483),(1689,103366643802251),(1690,15053106169082238533698),(1691,9298212923638247186507),(1692,10201276494),(1693,134702523932838),(1694,1053925882802675799),(1695,1089954680358510679),(1696,511805285337479961771746383863414536937506),(1697,105565330784319),(1698,31133086873890827477975062),(1699,127555698098265),(1700,134705946517679),(1701,102816350814342),(1702,111230510303786039700488240),(1703,76471494575352151798169648),(1704,7969822190145430036616),(1705,9187397371002807853192),(1706,103916198355094),(1707,14564303000),(1708,133602945056915),(1709,1058442681200525451),(1710,1094475326510383247),(1712,1099011911687364691),(1713,1094498968359329939),(1714,75264635363083714307678358),(1715,299615645461891783585207615510),(1716,864776894657339417),(1717,792729752087707787),(1718,34155954829757059619356694),(1719,1058470169058599051),(1720,792729752423284875),(1721,1914089222441812010),(1722,940892767501396916500603691094),(1723,8560329705971848175787),(1724,13577312602188029632529),(1725,720662262310920334),(1726,133605830836370),(1727,414374600588394513),(1728,132504104624303),(1729,4612194959272288952337),(1730,132504641470601),(1732,129204361453607),(1733,2292159898610926742703634253226018),(1734,16711688349),(1735,68725718564893),(1736,12953452697),(1737,139104530170013),(1738,1558295504352665629),(1740,9002857885867223261337),(1743,87971266150423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180423585a511e9 0xbe4200853d0092 0x13fc462891d19aa 0x15a2024c8db0e2e) (w 0x212411681c70b92 0xae427f87d310de 0xae4024881f0076 0x21bc42488710942)) (q (w 0x21e42f5803b0fa6 0x12ac2ad4049903e 0x1ed417c86030c02 0x8ac01d89f7118a) (w 0xa941c784d90b2a 0x75c2b0881f03d2 0x13cc439804902de 0xeac04e88350846))) (q (q (w 0x170464640498fda 0x12ba1c7cb7b0ac2 0x180c2ab85bf0d4a 0x1704138851b0c02) (w 0x2dec1c788cb1722 0x1704644438f82de 0x108e2b0816f1722 0xdea250c5610a25)) (q (w 0x13ce1ca84fb005e 0x75c62684a109b2 0x1241c78b7b0846 0x2740b787ed0756) (w 0x27612e85508093 0xe3e28c84090afd 0x14ba1d5c2c503f5 0x132c211c75d0e0e)))) (q (q (q (w 0x1dcc1d587ec8943 0x68c0d287b50f2a 0x5bc0248193033e 0x9dc1524049906a) (w 0x12142bd43ab84e2 0x144e5628034890b 0x1eaa28ccc771089 0x106c2c745698566)) (q (w 0x5660fe81588b2b 0x130c23283fb10d1 0x276415345cd8982 0xd2c1a7845c8e23) (w 0x72411380348e7b 0x20223a2c22b0102 0x8c419b48cf94ca 0xc2247ac2af0463))) (q (q (w 0x125c2fc43098a12 0x24ae06b8c088a13 0x198a49cc1ff16b5 0x166463c466383fe) (w 0x12943db45998b2e 0xfd4545493f9992 0x1e024ccc36708c6 0x17362e684c108ca)) (q (w 0x269e3e18b011771 0x12944598ae31771 0x20422e6c5cd134e 0x1124d3c80d0a2e) (w 0xfe43be43a38746 0x2c82502ca9b0ee2 0x2172129c4a504a6 0x131424b8a1787f6))))) (q (q (q (q (w 0xe7c23e4a1f8982 0xe7e2f285e3088a 0x1e2a524c49714c1 0x1e3a530c9f51552) (w 0x1dd24fac9f51462 0xb4c2f24a3187f6 0xb141534aa98b82 0xbc44c1820895e3)) (q (w 0x32fc3568ab695e7 0xfe45e38cbe96a3 0x1e0c24b877496c7 0x2cd61888b3496f7) (w 0x127e251849f0d45 0x1eca251c25915e1 0x17425bec85d0292 0x179a5c7c4e109ba))) (q (q (w 0x2b2c3664b9f8a2e 0x1b4c1df848c9597 0x2ee624a875d0a9e 0x4d25dec2591355) (w 0xc740bc4bc581da 0x132465b4bc781da 0x2b14087868a97b7 0x2fa601a89cd199e)) (q (w 0x53a314c60f0c51 0x314308c6110c7a 0x67c0d287628c7b 0x317626484ee97ef) (w 0x25fa21bc3f5086d 0x1554481497f85a6 0xacc23285d69207 0x32261b684ee98ef)))) (q (q (q (w 0x32de431853f10c9 0x21a22b4c5690f85 0x18e2664c8050566 0x67c3d94d0f82a6) (w 0x93420d85909abf 0x27de0cf89f69b0f 0x1f6c447885311d5 0x229c24b88808fb7)) (q (w 0x2e0c03c80ae9b2f 0x72462e4079825e 0x366e49a87ae825f 0xdd26cec5b70bc5) (w 0x12643d7437586ba 0x368e18c819a9b43 0x16726d2c02d026d 0x309a6d3c27104fe))) (q (q (w 0x6bc6864c278632 0x36ae01089cc9b53 0x35541a14dad835e 0x36be0d78d55821e) (w 0x2fa401a8dad199e 0x36c62dd819a97d3 0x20fa6d9c39f0c05 0x21a26dac79f0346)) (q (w 0x20b26dbc79308e6 0x11cc3b04db988e6 0x130c6db83fb0f02 0xb1c5eb4dbb8982) (w 0x1e540d087729b7b 0x1e140d087629b7f 0x11cc4594b6796ce 0x36e43c644738f4a)))))) (q (q (q (q (q (w 0x1ecc252886a9b73 0x130424b8ae29b83 0x125c2394dc3898a 0x119c43d4dc59b76) (w 0x37146e14dc78f4a 0x3716233879a9b87 0x1eca6e4ccb710d5 0x1efa6e5c7930332)) (q (w 0x21826e6c79f0332 0x21a43b8886519c6 0x5545d24dcf8f26 0x37461fc88e2974b) (w 0x2dec4448cd7143d 0x1dfa50fcdbb1b86 0x1a8a66bc86707f6 0x374e1ff840108da))) (q (q (w 0x20826eac4ff11e5 0xfe43c94dd799d6 0x42e0858a689bb3 0x1dec3be853f19a9) (w 0xf0c6394a698f06 0x28d21e1c8a91142 0x23a451a4c73880a 0x1e7c233887491d3)) (q (w 0x34f669e887299ab 0x376e3c68467103d 0x37763c284670f69 0x377e00881db18d9) (w 0x2bc05a839d008d 0xe766d68ac4815f 0xb8a170c03b05c1 0xec17242e38076)))) (q (q (q (w 0xb7e01d82de85cb 0x192a327c03b0c9d 0xec192464b8076 0x1ace01d86b2864b) (w 0x24fa6bdc1a71af5 0xb1c201493f8bd6 0x33e06880ce8807 0x61247ac32111e9)) (q (w 0x6fc5cb418589ba 0x83e0df820e972f 0x2f4a18fc1a1063d 0x68445e4bd38076) (w 0x2a9e01d8aa6917b 0x7ea335c3210cd5 0xec5f241fb835a 0x333601d8ccc97cb))) (q (q (w 0x166a06ec03b01b9 0xec4d14dad89a6 0x254e01d89529347 0xfa203cc12b00f1) (w 0xd7c650412b87f6 0x22ac1e188989943 0x37860a48bfc8787 0x1e326f1c4ff1791)) (q (w 0xb826f2c76b0342 0x1c9c55f4de78c42 0x126c3d64abf8da6 0xdb443f4de99042) (w 0x21226f5c45b1796 0x52443f473d8e7a 0x378c3b54ded8f76 0x378e01d8829104a))))) (q (q (q (q (w 0x199a6f7c465103d 0xc2c4e646678012 0x148629089c29be3 0xa5a6c2cd850089) (w 0x8f452742979be2 0x2d4a14bc2971be7 0x19e44a682e11442 0x19e61618c2e85c3)) (q (w 0x378a510cdef1059 0x221a617c22b0476 0x253c6844de38932 0x253e0a48499197e) (w 0x280e27f8a0314d1 0x280c44f88e9112d 0x280e0458d5a91d3 0x1e32534c1a10ed9))) (q (q (w 0x2c2a6f7c8190346 0x33d26fac7d910a2 0x77c5ce4df787f2 0x37ee24c88d09bf3) (w 0x1e3a6feca6f05e5 0x126465f4dff94d2 0x380e0d981749c03 0x38160ff826505ed)) (q (w 0x20ca6d0cda1106d 0x381e41e88370e92 0x1ac24cbc9971a41 0x29b45dc8401085e) (w 0x27dc0a483e11b2a 0xec48686c30932 0x10be17d861887c3 0x7060e081c30b21)))) (q (q (q (w 0x116a2d0c41b0b41 0x8c2358cbcb116a 0xaec52342318572 0x236c3468b68916b) (w 0x1c7638e8dfc96d3 0x2aea4f3c9e70551 0x9d460740d981b2 0xe4c1cb813a9577)) (q (w 0x303e64e88328277 0x2fea50bca170ee9 0x68c3b04bfb81aa 0x132c2bb4dfd834a) (w 0x210441b883d1066 0x382e21e83629c13 0x2fdc3d7819d0ed9 0x383e0fe82f69c1b))) (q (q (w 0x1a8a57dc2bb15f5 0x37d2708c12501c2 0x46784df58a7e 0x33c604982288003) (w 0x384e18285a713a9 0x278270ac3051459 0x346c0914e17839e 0x21d470a887a9a37)) (q (w 0x1eb270cc7b510e6 0x200270dc78d032e 0x14fc6694e1d93ea 0x20dc41e8833108a) (w 0x1dc2669c83f0f5e 0x20da70fc833034a 0x1dea710c775034a 0xec5c64e23834a))))))) (q (q (q (q (q (q (w 0x1b3e3678d08971b 0x38963cb81970f6d 0xebc0a4830117a5 0x342416d8a2c97a7) (w 0x283c36187470a5a 0xec60e890d11b6 0x20da60ec3af0a7e 0x68c3ce4c5198a2)) (q (w 0xd7c2564e27907a 0x25446844e2986ba 0xfe44414951945a 0x8fc1c74e2b90ba) (w 0x2cfe2a98b3e871f 0x1bb25a4c35d1691 0x67c3db4de79bce 0x37f46ff4e2d906e))) (q (q (w 0x357e6af88329bff 0x20fc717c19f0f7d 0x38c65368d5f1636 0x17d2170c14905c1) (w 0x5645e74e33996e 0x134042863c979f 0x25341f484891a12 0xfec26186e1132a)) (q (w 0x9841794e35875e 0x30060ec8c009c6f 0x4271cc91f0e29 0xfe4450415782ae) (w 0x5640ab8bce9c77 0xfac1d78e3a82af 0xbe46474bcf87da 0x263a71dc3330456)))) (q (q (q (w 0xcda1efc3df07a6 0xc3c0cd4e3b9c76 0x38fe16789909c7b 0x1abc2444e41861e) (w 0x19c33b46af875e 0x28944344e43975e 0x96409482a6944b 0x4401382289c8b)) (q (w 0xd2013c2650542 0x19f45a94e47847a 0x2d4e1d7880e8cfb 0x21ec724c2d119cd) (w 0x15b410c81849c97 0x1dc0bb41858ade 0x11b423886a28433 0xb1c69d85e488db))) (q (q (w 0x254e24c89529c9b 0x393e1638d3b06b5 0x5d41638281073d 0x186469a4e5182f6) (w 0x394e2188b0a9a6b 0xd1a4a5c4651295 0x5cc0584e55859e 0xec010882a82e7)) (q (w 0x2fbe0ae8bee9caf 0x5da6b5c00f1ad5 0x11a72cc07702a6 0xfe435a4e5b8742) (w 0x119455488ae8d6b 0xc0a72ec45f1a7e 0x78e19b833303c6 0x2cde3e08b371081))))) (q (q (q (q (w 0x2c24029821103ed 0xec41e8e071c12 0x1b4c3648a0f0836 0x20dc420842d0d8a) (w 0x7ec01041f79066 0x1ebc5f48ccf035a 0x2f7c23384990f1e 0xdb401d881919ba)) (q (w 0x7da0fdc833075e 0x6a4179802104ce 0x1ebc0a0865b062a 0x1264610897b108a) (w 0x20e425a8493092e 0xdb401d88191062 0xfd41f883af0a4a 0x345c01041f783f6))) (q (q (w 0x2fa466781ad047e 0x257c22b84670f1e 0x20fc0fb84890daa 0xdb401d881907f2) (w 0x30ec0fbc1fb075e 0x7c450a8e0883f7 0x1adc17a88430e0e 0x1aa418a815508ca)) (q (w 0xfec42287af19ba 0xec40c84970932 0x12441b68525075e 0x196c0fb876c8cb7) (w 0x7dc0fd8bde83ef 0x1f9c0ff8e4483ef 0x1f9c0ea890483f7 0x262a32dc98b031a)))) (q (q (q (w 0xfec2614a339466 0x1b84419819317bf 0x210420d848b129a 0x30ee41b8141106a) (w 0x6b43c784670175 0x64c4208c3b0eda 0x30ee41b88350282 0x20f4080865b1001)) (q (w 0xc8c47c83af1332 0x20e441b8467153a 0xec40c81930f9a 0x1e3a703c0130282) (w 0x20da703ce07035a 0x103c6804e099796 0xa9c0ea8a6e9c8b 0x1d5441e4e5f8552))) (q (q (w 0xec40c841b03ee 0x8fc52241f79066 0x1e3c0dd84671766 0x61c0104a458f5e) (w 0xec40c81131cc3 0x399617c8a2c9cc7 0x398601d8e611031 0x399e3b6823f107d)) (q (w 0xbda734c1eb041d 0x262c3f381fd04b2 0x4401d8819022a 0x39867308e63022a) (w 0x193a731c96d08b5 0x1254010869d050a 0x1b8424489190926 0x1adc4ca83670da6)))))) (q (q (q (q (q (w 0x329c1fd812b19ba 0xec40c88311072 0x4ae41b841b106e 0x10b2327c1811209) (w 0x163a48ccd2112ca 0x278c2d486690dea 0xec401d89210c2a 0xec0fd88188cd3)) (q (w 0x7fc0c18b5a83f7 0x39840fd8ac50042 0x20dc09583af107a 0x13ea095c03b1032) (w 0xd9460786f583ae 0xf340488baa92cb 0x13641d787e712ca 0x398465381fb107a))) (q (q (w 0x19a20fdc583106e 0x27444638bcd06ce 0x130437086e512c2 0x12640a280ff183e) (w 0x11943d78dfb0176 0x64c0d681a90f1e 0x106c41887cd1072 0x7ec01043cd906e)) (q (w 0x7ee01d8819079a 0x135c0fb800b1319 0x398401d88191076 0x26321e6c583106e) (w 0xfec66e466983b2 0xebc27d8365194e 0x19a4482883d09b2 0x4ac04087e7079a)))) (q (q (q (w 0xec40c81fb0eda 0x20dc20d85831cc2 0x33e4010412b9066 0x39841e68c3b0cd2) (w 0x328c0aa87af0b06 0x126401d881902b6 0xec40c81550f5e 0x7da4b2c7e7106e)) (q (w 0x20ec26b83cd0126 0x30da0fbc583106e 0x1abc3d78497126a 0x1d54110883d11fe) (w 0x20dc01d88190262 0x24c04a8ca30102 0x20cc048876d07f6 0x1abe0c48020879b))) (q (q (w 0x328c1e684d91c0a 0x106c2c1803b1032 0x1f9c4b281f7106e 0x2d8c0d4893e879b) (w 0x2e5441f8247108a 0x8ac27b84fd0a2e 0x64c482822709b2 0x7dc1e681910cd2)) (q (w 0x20643f389651066 0x210c2c18e610076 0x7544c6412b8256 0x317249aca53079b) (w 0x20f437087551186 0x1db41fd8caf0986 0x5543d784991c0e 0x20dc01d88190282))))) (q (q (q (q (w 0x13525d5c00b0326 0x38dc1308da7163a 0x20ec64e8bab1877 0x840e48669131a) (w 0xec40c8e61126a 0x276460485e49757 0x4ac4208b5f0b6e 0x1db262ec03b1032)) (q (w 0x1ebc24c8caf1c0e 0x3462e814102aa 0x398449a8021106e 0x1f9c5d58905107a) (w 0xec40c812b1082 0x1aa42678576993b 0x18544ca87050de2 0x32bc042804d0dc2))) (q (q (w 0xec71a8af90986 0x12646cd4e0787f6 0x21126cdc03b092e 0x6b40d48a451356) (w 0xbe46cd8e070eda 0x2ed4616822703e2 0x262c62e80b904d6 0x2eac482883d193a)) (q (w 0x1f3449a80210326 0x398401d88191062 0x4ac42087e7106e 0x64c6cd8e06948b) (w 0x88441e8a530042 0x2ed46168b1d03e2 0x1db405c815b04d6 0x1f3452280911946)))) (q (q (q (w 0x398401d88191062 0x4ac42087e7106e 0x262c0ea820884d7 0xa9c4ec812902ba) (w 0xec40c826714a6 0x20645d58904948b 0x6045da4c5d8076 0x2b140ff8c5d0056)) (q (w 0x276262ec03b1032 0x206413382a70cb6 0x3174010465b8076 0x398401d88190cb6) (w 0xac1108bb48cb7 0x2b1401d88191756 0x30b46cd8af89757 0x204048802b0eda))) (q (q (w 0x2b140c9803b1032 0x15dc2648aa08057 0x307c370840f0e0a 0x20dc1d788410982) (w 0x2ed46cd8e36976b 0x2eac015822903e2 0x119401d8819106e 0x196c41e802b9086)) (q (w 0x64c095884104d6 0xc8c3d74c9d958a 0xec40c814102aa 0x29140108c9d0326) (w 0x119432d883d075e 0xec40c826b1086 0x4ac42088371cc2 0x1c4440c412b9066)))))))) (q (q (q (q (q (q (q (w 0x96440c426b8076 0x9ae730826b0076 0x307a32dc5a7148d 0x2414653883d075e) (w 0x4ac248809503b2 0xec40c80210326 0x7dc41b841b1066 0x2062522c26b158a)) (q (w 0x2b14730803b131a 0x124457c4a4784d6 0x206401081930256 0x7ec3b688370076) (w 0x352a0fdc26b1066 0x7ec41e8b1d1896 0x20645228a470102 0x9ac56288410076))) (q (q (w 0xec49c881883f7 0x20fa522c26b158a 0x13dc1b285171172 0x2be641981d909f6) (w 0x251c57c8189148d 0x13641d784890dae 0x7ec4218a45107a 0x20dc420841b03ee)) (q (w 0x2064010812b0922 0x9ac56288330076 0x206413586ae83ef 0x64c01541fb8076) (w 0x9ac56288330042 0xec40c81f70b06 0x69c4be84b08057 0x117c233878f199e)))) (q (q (q (w 0x2eac11481f1176a 0x4ac248802b03f6 0x2b1441980210326 0x20640fb858304d6) (w 0x317441e402b8076 0x8441981f70056 0xae01d881904d6 0x24d40108c5d1065)) (q (w 0xac0ad8e611946 0x294a095c03b1032 0x20640958ac51466 0x4ae0158e610076) (w 0x294c6be8cb509a9 0xac0ad8e6104ce 0x4ae095803b1032 0x4ac0fbc1830041))) (q (q (w 0x4ae01d88190056 0x4ac42089650055 0x106c2de402b906a 0x7ee20d848e8257) (w 0x1792135c5c115ad 0x122258c5c1048a 0x9cc09c4935972a 0x28ce28b8b8092cb)) (q (w 0x34221e9c3d30775 0x2002522c70b0d86 0x3872523c78f0202 0x93414d4ad794c2) (w 0x2eae0ae8bbc95f3 0x2bfa5dac41b08b9 0xf440354aff8aa6 0x7fc71d43d18a6a))))) (q (q (q (q (w 0x2b941c884f4977b 0x23f647e856e9897 0x23ea62eccc91065 0x1b2c22e48fb8936) (w 0x317e62f875c993b 0x9c42cf4ca78836 0xc2c6474cb584fe 0xd2664c1ff047a)) (q (w 0xf405b4d4b977a 0x67c41a408f811e 0x64c6938a4e9b37 0x298a6cdcd9b1a4f) (w 0xc446244a4d949a 0x2440c8810d1c0f 0x1e5470ecbe902aa 0x20d46cd87b50346))) (q (q (w 0x349e0c98d270092 0x36fc41a81b50f69 0x349c3b981a5033a 0x366e24b84c09a4f) (w 0x35ec6dfcc6f0321 0x2fa404881591cc3 0x5bc18881b302aa 0x2c3e13b8b0e82b3)) (q (w 0x14f429f8d0310f5 0x39b61688d9c9cd7 0x38dc5af892b01dd 0x350c494492b8616) (w 0xbc40f8892b0a56 0x21cc73584c904c2 0x24a60b78c3309a6 0x283c115874f0445)))) (q (q (q (w 0x13c453188c5006a 0xc2c5878d43106a 0x21cc735892905f2 0x5bc61984c909a6) (w 0x1724528474f9a4e 0x349441a45c990e6 0x1ed460081569253 0x8dc53e80350ee6)) (q (w 0x5bc693883512ce 0x34b20abc22b0e9e 0x360c25987b5036a 0x24ae46d86e11a4e) (w 0x6dc6968aa50f69 0xd1449587730372 0x182434a8d2702ae 0x24a20abc22b0e9e))) (q (q (w 0x17240ab82f91aea 0x182446d86950e8e 0x21cc3a7816f1a4e 0x131c3348a2682af) (w 0x1e543b981870312 0x843f681af0362 0x21ec29f81571a86 0x21cc3a7887902de)) (q (w 0x6de1878db082af 0x5ba0dcc16f1a86 0x6de2b08157036e 0xccc17c85611b61) (w 0x259c69386090d2a 0x55c0dc81b7106a 0x10aa0abc74f0ac2 0x168c22081b781ae)))))) (q (q (q (q (q (w 0x6e61308da705e6 0x5bc0ab844189a6 0x17260dc816e82af 0xc2c6a188c51069) (w 0x349c13082f105f2 0x1354115816f03fe 0x7fc67781570b92 0x55c0b785c909aa)) (q (w 0x17266e984c282af 0x216c4368497197d 0x1014261474f9a4e 0x24ae1fc84c49253) (w 0x21da513cd2708be 0x34963f68a7d82ae 0x17926c1cd4311b5 0x5bc3f681ff152a))) (q (q (w 0x15aa6e9c967055a 0x16942fb832b15b6 0x374c439853f0bca 0x1c5c41a8967055a) (w 0x17de43d8d830e8e 0x1b842fb8a2710b5 0x124449a45f79b06 0x216a513c9670bee)) (q (w 0x1b846938a27197e 0x8cc1844a279b06 0xccc19b83098426 0x21bc0b088db0d1a) (w 0x17ac16c8d270fa6 0x100420a869c95b7 0x12645dc84c30916 0x504436875d0da6)))) (q (q (q (w 0x2524149824905e6 0x84c11981c712b2 0x1b84199833705f2 0x21243e9886f0d1a) (w 0x289c56d87b51a4e 0x201c6a188351a4a 0x10566a188db02de 0x21ec46d86e10e9d)) (q (w 0x5ba20acd43082a 0x3804436474f8d42 0x1ed4513cd2710b6 0x201c14982490e9e) (w 0x25044ac8949082a 0x246c43c474f921a 0x1dcc2e084050966 0x339c0cd822b0476))) (q (q (w 0xab42b08d27061e 0x8ec62b8a348967 0x21ec6ba83410456 0x1d3c15688730966) (w 0x236c30e89410e8e 0x5bc3f68a63121a 0x238406044b3882a 0x16942e0848110f2)) (q (w 0x6ac3da8d270336 0x24a2060c1af0f2a 0x21ec2528a350d5a 0x349c11589790182) (w 0x1ed4439856105b2 0x6c43b984050356 0x2cc416888788183 0x129449486e312de))))) (q (q (q (q (w 0x22f2356c3411a4e 0x392c43c8e3d0b4a 0xd0415686ad10f6 0x6ac3da88730ac2) (w 0x6c43b981af0f2a 0x5bc40380210182 0x1d444a089288183 0xc3c43d8d75094a)) (q (w 0x1ed43b980c10d5b 0x12cc01081ab0362 0x21cc20a8d2702de 0x1ab669386ac8967) (w 0x120669384810a9d 0x12ce3f684b314f9 0x1a6c3a7c1831809 0x8a245ec1ff05e2))) (q (q (w 0xc2c45e48e18cd2 0x10540b787ed0966 0x25e461b8ca2882b 0x1fb416c81ff120a) (w 0x12ce20a81c902de 0x3044868941144d 0x12cc0aa87b510ee 0x22f63f6815702de)) (q (w 0x10140d584810f69 0xbcc34d81b10ee6 0x3492240c16f117a 0x30625984810182) (w 0x1dca240c2750335 0x21cc01081b10d5a 0x30418687b50966 0x1d1c6ba430d82de)))) (q (q (q (w 0xc3c43d830d11b6 0x5bc25988730182 0x21ec2528e188183 0x564189830d8f6a) (w 0xac411b87950ee6 0x5bc17c8333066a 0x20d42b088071a4e 0x350c3a3868d0a4a)) (q (w 0x17040cd44b38182 0x1ab62b085250d37 0x1a7424f83ff0a9d 0x11ac23781c70c32) (w 0x19ac5e18233045a 0x1f4c437887912ce 0x350c4038d271092 0x2ad21ffc0c1106a))) (q (q (w 0x11c4262446b8b92 0x1ab41ff446f8802 0x2440c843ff8966 0x2c54184833288e3) (w 0x1ed40ac87950562 0x349c3e9886f07fe 0x350c0b782d9100e 0x17ac34680c1106a)) (q (w 0x10146a689288613 0x349c1848773046e 0x1c5c37080c1106a 0x8dc63943098966) (w 0x11ac2378d3487ff 0x2c540f18233045a 0x1dcc0ac87950562 0xc2443d830d07fe))))))) (q (q (q (q (q (q (w 0x349c42487d310de 0x350c20a8561100e 0x1a3429280c1106a 0x236c3a387170dc2) (w 0x24d20acc0c11a86 0x3042fb41e38182 0x20d46a18d271362 0x7fc111822b0182)) (q (w 0x21cc20a81c902de 0x2972116c7ed02b2 0x146c27c85e706ee 0x135c09485bf06c6) (w 0xf7c20a81c903fe 0x564439822d03c6 0xf4a119c16f0fda 0x7fc119853b117e))) (q (q (w 0x1fb40b7815910e6 0x8b40f184150392 0x201a0abc7ed02ae 0x7fc111822b0cd6) (w 0x55c43c84150392 0x30441a815910e6 0x3060b78d270fda 0x55e12f815b1355)) (q (w 0x18020accd270cd5 0x201a0f1c313152a 0x7fc4fe415982b2 0x216c5d4886c845b) (w 0x132c0d58c290f6a 0x21cc43b8d2710e2 0x13f4625857e8467 0xd140d88773063e)))) (q (q (q (w 0x216c1568e410f2a 0x8cc11e830f0682 0xc3c1a28c8f03e2 0x20d411e82339c82) (w 0x30443a822d02b2 0x8b4119415982de 0x8ac0b780c110ea 0x7ac288423382b2)) (q (w 0xc3669880108613 0x38ec17c81fd0b5a 0x349c46d868d0666 0x350c0ac822b02de) (w 0x171c1198967106a 0x14ac29e866486ef 0xccc71d82f903e2 0x236c531868d141e))) (q (q (w 0x259c1bb88710996 0x8ac1198d43106a 0x21dc69385c702b2 0x30443a822d10e6) (w 0x14f4681415982de 0x1e52119c1f10a56 0x8cc677437795d6 0x350c5318a0f02de)) (q (w 0x8ce06088751506 0xac42ac857306ed 0xcdc2e08d03055a 0x236c34682330456) (w 0x349c0b788710996 0x20d46a18873100e 0x8ce06088751506 0xb4c1c9844508f9))))) (q (q (q (q (w 0x24d42e085e315d2 0x2a0c119851709ea 0x21dc116815910f2 0x566060887502de) (w 0x21e428b8b8115d1 0x17745c38b10845b 0x2e045cf423390f2 0x21e428b822d0466)) (q (w 0xa4a116c0c110ea 0x1a3c336896f0e26 0x20d44b383370d1a 0x724115823d1a86) (w 0x201c69384f70afe 0x5bc0ff85370a7a 0x276a119c0c110ea 0x323c17c830b12ce))) (q (q (w 0x21d40b784fd0ae6 0xdde29e85c70182 0x14dc1bb8c4b0465 0x8ce2e3816f03fe) (w 0x8ac11e866b1069 0x30443a88071a4e 0x1860ad806086ef 0x350c4b388db11ed)) (q (w 0x19a411343ff8b8e 0x236c0c0817f082b 0xbcc15685d30e72 0x293c1858d811322) (w 0xddc64b84fd07fe 0x5bc11685270466 0x56443d80c110ea 0x171c0ff8520845b)))) (q (q (q (w 0x8f46774233847a 0x30443a816f0466 0x325c27e83fe8467 0x30443a816f03fe) (w 0x8ac33543ff99de 0x349c119883507fe 0x8ce1168159100e 0x14dc0948a9513dd)) (q (w 0x1c0c144843487ff 0x1ca415783030b1a 0x25644d888c511de 0x21bc43984cb14c6) (w 0xa264388d270fa6 0x8ac14481ff07fd 0x216a144c87910ea 0x93c0e386150766))) (q (q (w 0x163400f81cd0a8a 0x1ca427384e90a56 0x256427e88ef141e 0x325c26584a114c6) (w 0x33bc0f881ff10e6 0x21bc6a188350512 0x21dc40388490fa6 0x21ec060887502de)) (q (w 0x8cc116887102b2 0x93e1858340803f 0xc0e11e828985a2 0x5bc1198879003e) (w 0x5ba00fc0c110ea 0x8ce06088750606 0x1864351836910b5 0x14ac0e685450a86)))))) (q (q (q (q (q (w 0x23bc50784e709d2 0x325c2658a6309fa 0x33bc0f881ff10e6 0x21243e9886f02de) (w 0x21c40608875100e 0x21e41198d430b56 0x14aa0e6c87b0b4e 0x298c4628a0f0bde)) (q (w 0x7c40ff88730996 0x14aa181c8711a4e 0xabc2f7852900ae 0x298c4d888c5141e) (w 0xc0c1ff88730996 0x350c41a81cd0456 0x7c2d388790466 0x56443d822d10e2))) (q (q (w 0xb644038d2710de 0x21dc060887502de 0x15e1bb8878803f 0x259c3da8d8f13a9) (w 0xc2c1888d43106a 0x149c02b8c8f05f2 0xd6c43c8d2710f6 0x21d426b8129152a)) (q (w 0x7c26c81ff0182 0x154c0f1405782de 0x7c26c81ff00ae 0x1fb4060887502de) (w 0x27642a986ee803f 0x32f202bc2450252 0x566514859f019a 0x73618782610b76)))) (q (q (q (w 0x78e06682611985 0x180a116c3af1499 0x5bc00f85bb03c6 0x6da119c16f0626) (w 0xc2c0b741b7887e 0x33bc26a8c988607 0xab44b3822b06b6 0x149438f8333066a)) (q (w 0x30443a801f1a4e 0x20d40b7803505f2 0x123c43643698606 0xe9400f859f081e) (w 0x25340b78b1d0282 0x9c419a898f0d1a 0x349c677822b0ae6 0x20d417c80c110ea))) (q (q (w 0xda443981ff0606 0x369a181c16f006a 0x21cc00f830309a6 0xc2c6a1430386d2) (w 0xc0e13f816f0606 0x7c01081831c6d 0x31ea1b4c30302de 0x634113437793f6)) (q (w 0x7fc29081b909e2 0x7c01a8c8f1c6e 0x5bc06088750466 0x30ca1ffc3690606) (w 0x145c01a80a709aa 0x7c060887507fe 0xffe1b4830302de 0x30cc17881ff09a9))))) (q (q (q (q (w 0x145c3f6843584c2 0x21d4181816f003e 0x259c4d843038182 0xd411e883508d7) (w 0xda41ff822b0606 0xc0e06088751a4e 0x20d46a18d2708d5 0x2d7c0668c0886d3)) (q (w 0x8ac1b485930b6e 0x7c0608875047a 0xbe4462436982de 0x8ac693836907ff) (w 0x21d411e88351a86 0x350c1ff43698182 0x8f469388350456 0x21e21ffc0c110ea))) (q (q (w 0xda41ff84350cd6 0x201c693823d106a 0x5bc00f80c110ea 0x153a1b4c7ed0456) (w 0x321c48f43ff892e 0x8940148061163a 0xc0c64b81ff0446 0x30443a801f0466)) (q (w 0x7e0b787ed06d2 0x2014407841b0e91 0x1d5c2fd40299012 0xec01087fe80c3) (w 0x118423186a28183 0x8ce55686a882df 0xc0e34687391521 0xda61fb83f30d45)))) (q (q (q (w 0xfce262896d1795 0xec47143f788ce 0x18617f8060886b 0x115a235c5a71555) (w 0xc1c309446f9246 0x128612c89c0893f 0x262c25081d50e39 0x9dc15484b383aa)) (q (w 0x96415544e99a66 0x383a259c4b30a23 0x44c08a80111316 0x22c12345278966) (w 0x9a045c0630452 0x149c15082290126 0x7f44f640278966 0x9e01384b30a4f))) (q (q (w 0x2a9a259c74d1799 0x25745c6452b849a 0x4041fb45379346 0x20843c6882b0b1b) (w 0xd4429488508b57 0xbfc2fd45bf869a 0x5544ec86dc8b93 0x177618a8c128ba7)) (q (w 0x17be0d181a11905 0x4d409c83a11475 0x1a3e18a895a8bef 0x2a5a356cb2b0985) (w 0x5c40b946ef87f2 0x2374203806a82e3 0x31f443541738aa6 0x1c4e1fc8a508e07))))))))) (q (q (q (q (q (q (q (q (w 0x216a1e8c9cb07a1 0x219c43188610b42 0x119c3b0471f90ba 0x1d361b68bb48e93) (w 0x20d202fc3d700bd 0x7f467843d79c12 0x1f4e0d18dd88eaf 0x421dcc3b90a71)) (q (w 0xa9c4c18807819e 0xb0c18582590df6 0x232c5108c2e8df7 0x9d445ec03b0df6) (w 0x91451581931322 0x153a45fc601057a 0x264411d88f7940a 0xaf41228a2b0326))) (q (q (w 0xc6445f86050922 0x246e4688882917f 0x1ab249ac187054d 0x24d455d8491140a) (w 0x8ec4c8822b0326 0x14f415e82c31456 0x23da356c8bf0632 0x64c49a8abb0922)) (q (w 0x8ec35688290076 0xaf41618a2b1322 0x892356c6fb0632 0x251437048bf8312) (w 0x8ec45587811252 0xb0c51581931322 0x1bec356882d057a 0x124455d89348d5b)))) (q (q (q (w 0xc6416182bd0d5a 0x169417088ae8d5b 0x37845f686e10836 0x6bc43c8d2d1b86) (w 0xc0444384970f02 0x1bec41682bf0f86 0xb860c986ad1166 0x31c218858704a9)) (q (w 0xc0424b8de1168a 0x9560d882e0818f 0x34b4170c2c91aa9 0x31ec0638de6926b) (w 0x22cc1808285126a 0x1bec41687c30292 0xb2411d8c34818f 0x6640ce87a30f02))) (q (q (w 0xafc3e18255018e 0xb82063c6ad110e 0x9dc61a42558326 0x2d9c15fc23b19c2) (w 0x19e412ac19304aa 0x36ba164c9cd0326 0x97457842e18586 0x251601d8a6c926b)) (q (w 0x32d443b447388e6 0x1b8c207893701ba 0x1ed42608a9d0602 0x31c3af8c2914b6) (w 0x29b206ec2e10586 0xb8423980dd08ca 0x273435680c70592 0x341206ec03b0df6))))) (q (q (q (q (w 0x1ab416180dd0ebe 0x318a06ec6fb139a 0x162c05e80ff03da 0x196c2e88307153a) (w 0x169c49b841b1796 0x231c37089d112c2 0x11ce24b84c10dca 0x13240e48c891049)) (q (w 0x9746be82a51196 0x1e3402584731056 0xb2c40f881d0f5a 0x230c3af8d2b05c2) (w 0xb2416184c10dc2 0x3744178497018e 0xb2637d89cd0d5a 0x37416482e11b71))) (q (q (w 0x398c26040dd8df6 0x33541fc8d388593 0x1ca447483c288e7 0xf0e53189590c3a) (w 0x177c1e1803b1041 0x374115823b0436 0x2dbc26b86ad018e 0x9d4138825d1aca)) (q (w 0xa9c62682491b02 0x61c16186fb0552 0x34b455288888787 0x37445e82e10f6e) (w 0x9fc4838c8d018e 0xd1c1a1825504e2 0xf0c15e8679052e 0x1bec4e640c78586)))) (q (q (q (w 0x16dc1ad40c7818e 0x8ec1a340dd858e 0x111c4e4847c84ab 0x116a14bc35b173e) (w 0xb0e23382bd8202 0xb8601d82891039 0x21ac6e08b891469 0x8ac19e869b0787)) (q (w 0x111e43188650326 0x19e61908e490055 0x10c442e84bf0b5d 0x1924398801f0d3e) (w 0x1b8c4b0896f1c66 0x130c11a822f0dc2 0x19e44358dc10786 0x207442f8863088e))) (q (q (w 0x1dc40c987d10076 0x21940d787930356 0xa1467981b1140a 0x111e190802b0b8e) (w 0x111c170833d0e9d 0xa1467983210056 0x2412170c03b103a 0x6040bf833d8cd2)) (q (w 0x20740bfc30b180a 0x7c40a144478076 0x94c115822f191e 0x38f443583c30a7e) (w 0x207442f83210056 0x1ecc3e888470076 0x16944328ce3098a 0x21a43c982b711ae)))))) (q (q (q (q (q (w 0x36dc1428cf30326 0x3704732425390c6 0x218c71e825310d6 0x1b8c2d2896f088e) (w 0xadc26288d71b9e 0x281417088691b6e 0x64c01d881d10ca 0x1e4c0d887710356)) (q (w 0xac1428cf3035e 0x13f41bb42538642 0xc3c170c86b192e 0x2ae21e1c03b103a) (w 0x9ec4a086030922 0x111e27e85d70e82 0x328446b85a518b1 0xb84223857f07de))) (q (q (w 0x36dc15b83c31322 0x1ecc0d8819310d2 0x33cc0d787930356 0xc84015823d050a) (w 0xac11e828904a6 0x94c01d881d0642 0xb840ff88be85c3 0x33cc40e8253047a)) (q (w 0xc8401582850076 0x2ec3d442538fd6 0xec3f2814102aa 0x94e129880485c3) (w 0x20a21e1c3cd1209 0x75467c43cd8aa6 0xec40e815b0022 0x397a223c7eb04a6)))) (q (q (q (w 0x94c3f5844713b2 0xbda223c03b103a 0xec40e87eb0442 0x440ad82650556) (w 0xec40e8447012a 0x1fac27482530fd6 0x99601d881d04a6 0x262401d89bd1039)) (q (w 0x99408a81130022 0x7f462387eb04a6 0x454089801102ba 0x1fac129881d04ca) (w 0x9dc5d742538076 0xe52132c267054e 0x1194260444783b2 0x171e11f857e89d3))) (q (q (w 0x94a324c2590549 0xb1408540e381c6 0x19e60d48e588217 0x94a356ce43100d) (w 0x23fc12946fb995e 0x1d3e53b82528e63 0x37e218fc31f04a5 0x126c5e947d1801a)) (q (w 0x1fae65982528fcb 0x94a360c03b0d81 0x3514129462b8c56 0x207e6b38252900f) (w 0x94a42fc03b13ed 0x137418448bd9ada 0x18601d80608613 0x94a45fca4304a5))))) (q (q (q (q (w 0x46462848e99982 0x6001800091ff 0xf82001c1ff0901 0x65468d43e1833e) (w 0x60028000832b 0x2a22240c5170909 0x1162242c931192a 0xc3c0ac4907960e)) (q (w 0x24de2d28a2882b3 0x1efa4adc31917c1 0x24946ee495d9ba2 0x1e5a4b3c8e31b8e) (w 0x130c2338dc7092e 0x157c0354979898a 0x1e3415d882c8abf 0x263e15b88de9313))) (q (q (w 0x22b43818d371111 0x64305470390d6 0x270615d8a96937b 0x210c3c786ef107d) (w 0x22aa4e5c8331076 0x14a24eac8691ba2 0x36dc53249db875e 0x220a4f7c85d10d6)) (q (w 0x125c43549f79ba2 0x27f615b86ee93f7 0x28ae2db85bb1165 0x26e43d68305105d) (w 0x27ee4fd885c9373 0x15bc2b583f91b91 0x1541f183b49477 0x27c405f801d077e)))) (q (q (q (w 0x274422c84890916 0x125c20d8961129a 0x9244b4405588ca 0x160c26484d70b22) (w 0x42c4848010876b 0x9344584909858a 0x290e17182e505fe 0x293622288c117cd)) (q (w 0x124528c0c7003d 0x2034080879a8093 0x20ca52dcb5d08b2 0x1daa53bc83f07f2) (w 0x16dc63c4a7d8352 0xf40d681369523 0x2aec705859e952f 0x25b45ae4aab8b76))) (q (q (w 0x8040454adb9256 0x390c10486768117 0x19de0f885768413 0xd6a136c0d104d9) (w 0x106c39f4aeb8b4a 0xebc29c88a2960f 0x9e409b4b11874a 0x352c3c74b2b827a)) (q (w 0x1ecc17e88329663 0xc0e2348302968b 0x19ec2198a0118b5 0xac441b4a018e4e) (w 0x35e43bf4b6f8f2e 0x219a5c4c8411152 0x2ea642d885d194e 0x20dc44388b50f2d))))))) (q (q (q (q (q (q (w 0x31c3d748b590da 0x2ebe15b82bb0f56 0x1e0234bc27b0d2d 0x6440488bb5834a) (w 0x126450b4bd38326 0x285e53688e31602 0x640a381450c65 0x33d4684852d146a)) (q (w 0x26544a687050c3a 0x14fc65f86e10dce 0x12943b7877d140a 0x119c3b94633875e) (w 0x1d842528a6d17c3 0x18cc4ca8cf697cf 0x281465f894f0dc2 0x2f9a319c4a50efa))) (q (q (w 0x21a4a7c193035e 0xfa467a80190c52 0x51c0a286e1132a 0xfa61d78c810986) (w 0x8943bf8c2d1945 0x5040f8858505f2 0x14a429685f50bf6 0x1c144b784891a12)) (q (w 0xebc37086e3129a 0x18a45f084c08c53 0xfa41f7857d0a7a 0x1dac11e81af0ec2) (w 0x1dbc4a7803b0ece 0x64c31984a50eca 0x1d8412c89dc87d3 0x1dac3b984c108ce)))) (q (q (q (w 0x34043bf46298076 0x17e4207841b0b4a 0x1b8c4a6896f0912 0x2fdc31446338dc2) (w 0x1dac3b9863302c2 0x1db418287230076 0x38da314c3af0936 0x1dca319c1410616)) (q (w 0x3424319877f0836 0x126c48686df0d86 0xfa606383e90042 0xfbc2be853d12c5) (w 0x251c112808119ee 0xd43be86d7047a 0x5240f889511a12 0x1dac01d87e50602))) (q (q (w 0xfa624d83af07d2 0x18a424d81490d9d 0x72c30d463387d2 0x15dc5cb865f055e) (w 0x2d7c3bf85870b0a 0x17e40a381450a8a 0x25bc2078d090bf6 0x256436f86d30e0e)) (q (w 0x126c3bb876f0eba 0xfa43b683050c52 0x72e3b486330ed6 0x14a22c2c1031955) (w 0x2a221dfc3bf078e 0x25f230dc93107b6 0x2fea314ca1504ee 0x67c3c7463389a6))))) (q (q (q (q (w 0x132c412465f8f0a 0x342c40746cf904e 0x1dce23288e28ecb 0x8123bbccef17d1) (w 0x247c58e4205843a 0x154c58c8b048fcb 0x253e1858c22923f 0xb7a4a8c5a718b5)) (q (w 0x125c4a549638c42 0x2c1601e8da4942b 0x238a58cc4911295 0x4da5cbc3fb0342) (w 0xdcc437443d887a 0x138426d887d1122 0x138605f866686e7 0x5d2333c46508ad))) (q (q (w 0x1162054c0ad0152 0x110c21e40ad8d96 0x35c0698264887b 0x110e1338a671afa) (w 0x2ca2437c5330c01 0x8f4677820b0016 0xbe472189b894cf 0x2f860ec86d89653)) (q (w 0x11aa088c11118fd 0x236c37084bd0ac6 0x1f0c23287b488d7 0x236c2358bba8ac7) (w 0x1f0c2d3893f0ac6 0x158e0ff85de88d7 0x2fe249fc9431719 0x12224a1cc4903fa)))) (q (q (q (w 0x18f624b8a990c7a 0x1ea43c48afb0ff5 0x1d1c33f87fa9533 0x12243fb894d0a2e) (w 0x26fc1d7849b0c46 0x2bee2f587f50f52 0x32d4264840f0e11 0x7c41d78e370372)) (q (w 0x19a449c8229101e 0x126c0c18189030e 0x204c0108ac5198e 0xac190825319ca) (w 0x262457588289777 0xce470a85f9055a 0x1c3438286950e8e 0x1eb46f48e1b0aee))) (q (q (w 0x26d40f881fd104e 0x18c0498b290456 0xec08a810f0022 0x13646ac84c904a6) (w 0x25a2386c5eb03ae 0x13643868aeb84ba 0x7fc094470d8056 0x134c3ac882b18da)) (q (w 0x2eec01d81d70e1a 0x4541d586ac8e1b 0x1c22594cad514a6 0x295c0f8827f1c8a) (w 0x94c1d78e4302ba 0x440ad8e3897cf 0x1fd459481db17ce 0x2b543fc849b09a6)))))) (q (q (q (q (q (w 0x2eec264870d0f52 0x2b5422187f88e1b 0x4c40178aea9653 0x25a2575c6f503ae) (w 0x2b340178be784de 0x2fb60eb86f50262 0x1c365dd870d1652 0x13ec098802f0a21)) (q (w 0x2a625ddcbed15aa 0x2b943fb8b871a5a 0x1fd457d86231702 0x1ea424d87ed0836) (w 0x276254cc5eb137e 0x2fde5f7801102b6 0x2eec0ed829d1532 0x2fb40158ad5199e))) (q (q (w 0xdf25ddc2530e1a 0x9645f7437d93da 0xdf60ed837d17f7 0x2b3627d8acd0261) (w 0x43c4ee82730275 0x2bec54c8ae509ea 0x106c5dd8acd06fa 0x2b5401582530fda)) (q (w 0x2fda09dc70d17da 0xa7656a81db053a 0x1ce432d82c70ff5 0xaac124859113a2) (w 0xab46678789053a 0x106c26c84c90d16 0x160c09d8ad50fda 0x2fec4f6429d8e1a)))) (q (q (q (w 0x4ec26c8ad5053a 0x20b214ec70d0b06 0x274439c865b058e 0x1243c6841b076a) (w 0x27b466782ad0076 0xdf62c184d90eb2 0xdf44828b9d1925 0x75c3ac8c6d13da)) (q (w 0x160c09d84d9053a 0x61c470413b8e1a 0x339214ec1ff0312 0x12ca1bec13b0d5e) (w 0x188c00f89a712d6 0x13ec27b83651502 0x126c271837d0cd2 0x160c26c8cc7060a))) (q (q (w 0xa7440783af0e1a 0xc846728021158a 0xc16129813b0056 0x28fa1bec02f0261) (w 0xc12311c4f51742 0x4ec6728021030e 0x125c71a880e8277 0x64c0d48723053a)) (q (w 0x8456287c91006 0xc84129803b19ca 0xc1609d81610056 0x241232dc4d917d9) (w 0x1c3670287591926 0x294c08a894313d9 0x75c0aa870d0cb6 0x4404a89f28e1b))))) (q (q (q (q (w 0x20a4608876a91c3 0xf9c1f68369010a 0x53c308863f06de 0x1c2c35e86c31a12) (w 0x2a4c2bb8411083a 0x12c04989b503e2 0x356457584c911c2 0x94c413865b075e)) (q (w 0x206c41187cb03ae 0x2baa1b4c0490076 0x3fc22e48e189a6 0x122c1d8861106de) (w 0x1cac36586c30912 0x27b400883b50172 0x20ac5f68b750836 0x31b4667878d11c2))) (q (q (w 0x206c02483690eb2 0xec0eb870d0f96 0x18421b4c16104a6 0x2a7407d80ff0762) (w 0xed620d88d1183e 0xed43fc84d31651 0xec3f68b1f0346 0x1f1c3f4802b04a6)) (q (w 0x68c26046118f12 0x15dc3858b1f1282 0x295c59481f10992 0x1e2401582530b06) (w 0x1fd456a815517d2 0x68c58f8c1e8e17 0x1e2401587ed0836 0x1c2c3fc8253075e)))) (q (q (q (w 0x2fa40b086110fea 0x2c7c1da436986d2 0x1f1c3f482530076 0x4ea308c7ed0f12) (w 0x4ee24b830506d2 0x454182ccdf0595 0x5441b4c01103aa 0x724374470b82a6)) (q (w 0x230c30b8d590de6 0x1b841d880ff1056 0x130c5588aef076a 0x125c71a83fb1bb6) (w 0x6440c981a90ed6 0x2e46bd81130f1a 0x94c024836d06d2 0xec40d87cb02c2))) (q (q (w 0x265c26140b98e16 0x94c24b83fb034a 0x2443b5804906d3 0x4ec41280b90102) (w 0x2e601589150076 0x80429d88c3025d 0x209c37083a50eb2 0xfec71a84c11562)) (q (w 0x6a40d3876b1bb6 0x206c3e581610326 0xb22097c04906da 0x3dc0878def1bb6) (w 0xdb424b812f0322 0x1c2c05c80930092 0x94c01d8825122a 0x263205cc13b0056)))))))) (q (q (q (q (q (q (w 0x2c17b82290542 0xed2097c1fd0126 0x2e9405c42c988ce 0x33ec1888c0485ef) (w 0x6a439184971c6a 0x843e488030326 0xac19082530076 0xbdc05c815502c2)) (q (w 0xbde2338c1e8173 0xed615581d51315 0x7f40ae8bf90e39 0x1c42374c9ed022a) (w 0x29bc1da470b94de 0x1442385c6e90e16 0x1446374870b03aa 0x1382097c15d025d))) (q (q (w 0x4bc28844e1809e 0x18320fbc1f70a23 0x307c46485a511aa 0x2034540801f153e) (w 0xac19088130276 0x203c3b28253075e 0x30ec40984d70eaa 0xac190813b03ee)) (q (w 0x331c24d80210326 0x26320fbc0b90a22 0x61c0fb800b0126 0x35f20fbc5110042) (w 0x100c510451184ba 0x20ac46484b309fa 0xebc024836d0a22 0xec48a8253001e)))) (q (q (q (w 0x14461f78b328807 0x1d1c35484ed0bf6 0x1b5c4a6894711de 0x20aa306c25306da) (w 0x1224207841b1ac6 0x75400880490c1a 0xec41289f30392 0x149426a8253075e)) (q (w 0x17e413485788c1b 0x103c20d896f1056 0xdb41f6874f0d6e 0x20404a80110092) (w 0x20940c384030c1a 0x26e401d8de9122a 0xac05c85eb03ee 0x149426a8253075e))) (q (q (w 0x250465f42698276 0x20a451684038ea2 0xec6f4825304d2 0x2e42f581f71372) (w 0x94a134c1930056 0xb02201c1930806 0x46419c84ff0a06 0x1dac0dd823718ea)) (q (w 0x1f2c015832104a6 0xb060c9803b1046 0x14042818e530911 0x8ac29c8b63074a) (w 0x34ac1658a030402 0x1e344e0882d058e 0x253430e82c1035a 0x1bb437086e70d2a))))) (q (q (q (q (w 0x14f42a58cbf07f2 0x94c20185fb0bf2 0x1f2c48a813b104a 0x17ac4dc8de91036) (w 0x209c0c9802b0172 0xb0601d81f704d2 0x115c2778d611055 0x1b844b088c3179a)) (q (w 0x376c12d836d0982 0x7240ea80110092 0x347460881ad0402 0xec41282530122) (w 0x86c182425b8326 0x12427e8cda8807 0x14e666782530bc6 0x20b42d3825d1055))) (q (q (w 0x277415481c90a72 0x333c2d2803b104a 0x130c37088c3021e 0x96c3b581bb07f6) (w 0x245409d82530b4a 0x64c05c8de90056 0xb044148269104e 0x1daa12dc03b03ee)) (q (w 0x9a60c981ad17be 0x1e3402484671645 0x17e43a8894104d2 0x1eb4129819304b6) (w 0x7dc4dc803b1bd2 0x96e01580b90bd6 0x103c015873b1229 0x2584216882b16ba)))) (q (q (q (w 0x37a470d84c10dc2 0x4ec41280490172 0x7dc01d8ddb04a6 0x24844e242698056) (w 0x1414414822b0b02 0xddc377833909fa 0x3fc134882d1312 0x1cc5ae845b0862)) (q (w 0x1a54322899512c2 0x2b2437686e10a7a 0x1f2c6ed84c11646 0x26e46f487ad1046) (w 0x20942f5804906da 0xac70d82530276 0xec0fb878d0172 0x5b408d845c81ff))) (q (q (w 0x1b6c36a864512be 0x46e20d899d0916 0x5b648a825d13b9 0x117c68f827313b9) (w 0x20ac0878049133a 0xda43b542698076 0x5040c880810122 0x3fc087816d04d2)) (q (w 0x37a412d804906da 0x2e40fb8825122a 0x4ec01582530076 0x27b207fcbe90173) (w 0x295c13284d50406 0x2b5428987f91652 0x7de4b6842c82db 0x5b43f68b1f0982)))))) (q (q (q (q (q (w 0x126c09d87f304a6 0xac07f8789032e 0x3222101c0b90f52 0x23ec0e487ed0dee) (w 0x2ca42da8a530992 0x4ec3f982530ff2 0x50401589bf0f52 0x2b54101815d13da)) (q (w 0x96e05c85130bd6 0x1fb4129836d0235 0x65c101814104b6 0x26fc24d80ff0f12) (w 0x1fcc01585eb0f52 0x184207fc0b90276 0x5b43c484970346 0x3fc0b0815517d2))) (q (q (w 0xac09d80b915aa 0x1bc2a186848173 0x3fe15b8a7513be 0x1fd208dca510171) (w 0x1a1429e85431676 0x51c49183bd00ea 0x1fe43f988f91902 0x1a7c25f836d06ce)) (q (w 0x1ea408d80e30586 0x1f8c3f887c70f12 0x1b84373899512c2 0x34143b383fb0986) (w 0x36ac0c981ab0362 0x31c12985eb073a 0x297c6d640e38172 0x119c0808ad3081e)))) (q (q (q (w 0x64208dc4d30332 0x14ec1008221075a 0x122424583a50282 0x4ee2698719081e) (w 0x254086833b0321 0x80e691819082db 0x134c319806902bd 0x11640778a2084b7)) (q (w 0x96c10180f71832 0x1c6436a840f12be 0x6bc0b681310276 0x134c01d878d199e) (w 0x96e14e80208277 0x96c3ff811b0275 0x38c05c80c70076 0x2b4a08dc161092e))) (q (q (w 0x4ee0cc84670202 0x19fc11d8b851059 0x6740b1896f0ed6 0x2f2c6fd8a7f0d8a) (w 0x4ec3c681af01c6 0x125c06387ff0836 0x952134c0b90076 0x13243384255835e)) (q (w 0x274410181910b22 0x130405d86e10282 0xa3c12a876b033a 0x333c071826901ee) (w 0x106c09d878d035e 0xec24b80c70ffe 0x26b451042038172 0x333c0d7820308be))))) (q (q (q (q (w 0x20ac20d813b0f1a 0x2e4063803b0ffe 0x31c12d4203892e 0x80c0bf802084ab) (w 0x38c05c80c70236 0x4ec4a789b68237 0x840ff81af0f36 0xec08d880d104a)) (q (w 0x125c07180b9018e 0x46e05c80c7003e 0x840d5825b0f75 0x2efc4f8417f818e) (w 0x106c14682871796 0x1d0402a8ad88407 0x80c2ea89010e72 0x125c4168a210b4e))) (q (q (w 0x31c3ff87cb003e 0x20ac6c6803b0172 0x1d7a02ac0b90076 0x209402a84d31952) (w 0x2e401d817f0f5a 0x15608d80e30a4a 0x257c490810508b9 0x246435c846108c6)) (q (w 0x94c1b6874f1a42 0x2dfc490411b8836 0x265436986e10912 0x2dfa0bfc4970d6e) (w 0xe9c490816f03ee 0x94c1b6817f07ce 0x2bb4216417f8836 0x20c30b817f08c6)))) (w 0x94c1fd811b010a 0x11b892e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,76473413374560222181712043),(4,14794586003383372562438),(10,8296332496021207130562548075782162),(15,1491030),(16,102816552321087),(19,12550856879),(20,104580717292610279621181466),(21,12885426239),(24,128106460790951),(26,1425470),(29,516155),(33,693638465322098830),(36,1523798),(42,1058414638754652223),(43,1139543209426755758),(44,124824321182498850242396171),(47,13624377485),(48,563009333223759931),(49,96768768655499),(50,129207784038539),(52,129207784136843),(53,129758144512204),(55,2028404380540865417948601748922374),(57,703177750965524787600633831443),(60,616559730283776518244101374091),(62,66498447197151379519078544),(68,2809918),(69,8855495606857878519947),(71,62870636662092568835793031),(76,527418073891008798754985894024),(77,1139547611231772903),(78,139104530219191),(80,105565330817087),(83,1058449279075877039),(84,63173310847859545213141137),(86,1932092624492707862),(87,53198639705774138227523718),(89,1002755310541218761608228102150),(92,105561505620031),(93,34759975017706602023329818),(96,100066296062006),(99,1581239),(102,1099011912359174291),(103,103366643605651),(108,116010826260627),(110,1121529914053157047),(113,95665900970047),(116,128103306305670),(119,136905506881729),(127,787449534063832772785546664340563406352126424134919816704153983143923462705332230),(133,12282175635),(136,100617059246215),(141,1393953121912786490061716296808654794966319121),(148,12550873258),(149,4243165518152533000218),(151,842273747377414207),(152,127008760971398),(153,138554572808366),(157,3394592767813806694425),(161,32245729223885093587722448002847699104519587905561),(171,16980074643),(172,9335151513209727836338),(180,673463562802440916150167601159),(181,13208386729564038815782),(182,6862977013326143496327),(183,15052993573043837698114),(184,66800826086393288456257672),(185,9335137998015013716113),(194,61146921975063847792725458119232389154),(202,25577393810344079191474197003519500690074068238353),(205,1139544862251368636),(218,12953297049),(219,14832787611),(220,16309305531),(224,203417369329699),(227,1819509227992186914),(229,5050770645009507488063199738306576),(230,139104529948859),(232,1324087979945549830),(233,1324114368224616454),(241,1099011914573775035),(243,7302553858654636807934968194465862),(244,1040432681274704047),(250,13355924648406880313355),(252,1342130966965354539),(253,12765664862997775466522),(258,837766848946757770),(260,8966171565502290649262),(262,1585317101915709472),(263,3689623566207903137802),(266,139102986404025),(267,139104932520041),(268,66496823744058005491163275),(278,3984978655114472964138),(280,96718529974004235079254033),(281,32342566113845914806902846),(284,134156727894237),(290,16980476089),(293,409871550716837917),(295,106115422945456),(297,639039),(298,8671010152272834715711),(299,1751962931102638098),(306,1094477526070411414),(309,139104932823256),(310,1089973376620322967),(324,136902151200944),(328,129758144512075),(331,9187564043223495475352),(334,8671010148973494411327),(337,828762948696924295),(350,12617969311017995788313),(351,106114617442449),(353,1540278906014588953),(356,156545176751497919103548546780967010009113),(357,828762948495360138),(367,1414163272303001642),(368,430849983789983415449053290528),(369,1414163272302936090),(370,1414162721943142426),(379,27808651550416138680926233),(385,8356949506672030891834229574074393),(386,6752296552182018359434),(388,33853797224871843596697634),(390,103366643499142),(399,4464580474837332598801),(401,3357703778866424946714),(402,213859307085878),(414,71032915140390865480040511),(420,134156727894228),(429,1121530463808970936),(437,8892389116999019921579),(440,12322888955985366491143),(441,24832262245),(442,74962367014719950362878150),(443,37783396443445742937571357),(446,1040455772092547223),(448,106115422748829),(450,9335133471323024908448),(451,11843327642267988451354),(455,1085494517279613073),(458,127008761258150),(460,1139543212648243404),(462,100067236323391),(463,1121530462466408600),(465,128102769434758),(469,12685074598),(474,6899906540167461298326),(475,454634856505781752285016908601761049657410),(476,1062978718434410635),(479,1630361895557537869),(480,1504253408134668358),(481,71031291808897980530016319),(484,1139543212648005749),(485,34760417753075723381891134),(486,9335119983613819355194),(487,126941195970631135958482956),(488,1135039063265132753),(489,14832722058),(490,129207784546474),(491,12618437700773613142038),(494,53198639723788536736989320),(495,1058467422225785007),(496,279804675381591002585202180125),(500,477888381105830866381948821520),(505,34759975017706605244579862),(507,34759975013199154105229334),(511,562999986569592864),(513,55314887182995331025617034),(518,7121289990348647784615),(522,69822365957758153963716671),(524,12550791307),(528,963152110539021030930667094022),(529,481939041164967978),(530,846853145309220565352855535686),(534,103367400792108542938767439),(535,123616354697178089867509794),(537,11585073225236054728730),(538,48383880814624),(539,1585333595462557769),(541,127243722573444371188432916),(542,7859263322892843270280),(544,133606435250363),(545,133605830910135),(547,1040455772226838663),(550,508957339588755473),(565,74959156763271189135605788),(566,15052993573043099418649),(567,465522895143708307142464802077541291606022),(568,788217906056052881),(569,131951596609617),(570,869298093920854161),(575,16644776088),(576,9298280541963484070064),(578,9298280541963685781680),(591,117270416639030957860732957),(592,103916399681686),(593,102816619372694),(595,2515266406971510306941989988876316),(600,139104932954328),(601,34760011924706101771714630),(607,284754017687187878264692801561),(611,4464621031972453687313),(614,194620672491619),(615,194621209362531),(616,194621209395299),(623,562985691509047338),(624,1338782651207947678458896334315526),(626,136902151209120),(628,1585333595462623264),(633,127008760971415),(643,299613227610234533880162254882),(644,1711436585662898236),(646,11678122065),(648,132498466873425),(649,12886393006),(650,13282196226605859799080),(652,9298023752660876247072),(656,9298276038364058402992),(659,842273747377676439),(661,517946396431958042),(664,396364600662540310),(667,309519768837001462063827255318),(679,50582904094752),(680,139104530219186),(687,1135039063265132748),(689,9298240006267967332527),(691,6973711533054328791094),(692,9150404801458388541468),(696,15906709713),(698,1094503917638443208),(699,13355924648408021327914),(706,93694961032858202682998803),(710,34759975013199155648790553),(713,1121529914053157080),(714,13651113095329869389874),(716,136905506840755),(720,111829881547431942942285874),(725,599219199672938188867442761760),(726,1040455770549117063),(727,1675405039932162132),(728,1675407238955417684),(732,874016801191291753827765051447),(734,414381199000584218),(735,199027308986435),(739,1085495067505189009),(740,14020088505352482988091),(742,106394770402078996147396640),(745,139101174456477),(748,76473745654662473696542925),(749,1135033558256771143),(750,139100771664029),(751,1135039063265132714),(758,9150675058121249792105),(759,8929021365024385671193),(763,66800678634040638034854036),(772,3539006),(773,14351864145614343323654),(775,14499438098204019736582),(776,430849077095623209724456206364),(777,1747451633954258978),(778,14942159955973048975366),(779,15089733908562725388294),(780,1842027226129039394),(781,1121528813870227632),(782,3481969),(783,1035929081647349934),(784,3547451),(785,1121523866068074647),(786,1769969632091111458),(787,3186959),(788,1139547611231650008),(789,279796514099209852773021655054),(790,76473561182700542774075563),(791,3547409),(792,96768768532615),(793,1094503917570711699),(794,3186967),(795,3350807),(796,693638465322098827),(797,3547417),(798,57491646344225522674726174636533432326),(799,3350811),(800,87971266215951),(801,139104664256712),(802,3547421),(803,1787984030600593442),(804,102816686727334),(805,219906621038646),(806,1135012671428460607),(807,8670811983992216363163),(808,309519165923766788373264859153),(809,3186983),(811,59485042142221567771490253207658119174),(812,3350823),(813,1089999768187756719),(815,864776900562919448),(816,3350827),(817,8670811983992216232071),(818,1139543212715114672),(819,1540297598853333062),(820,69822365953250156289835071),(821,544971292731113504),(822,3383607),(824,127008760971407),(826,3547447),(827,13356212883732445225039),(828,990878239617589387),(829,3416379),(830,11621863147636018077725),(831,14020088512500852293692),(832,1094477526137757831),(833,14499591248083033849922),(834,128452353245149422426865676),(835,126034501605920164077453324),(836,3187043),(837,102816686727318),(839,139100771729565),(840,4888645085047202400040100240490528),(842,3547457),(843,16980345017),(844,2028448957264014187361744988487686),(845,1139547611030438076),(846,14942313105852063088706),(847,1540278906819895321),(848,106115422896285),(849,15052993570294320398402),(850,139103053611165),(851,3800425643785434152982),(853,842274297670328455),(854,8965964399369407094918),(855,102816552181823),(856,103372086837060417840930838),(857,11585118278274758623261),(858,4169360520860974448654),(861,32989308665882),(862,3514703),(863,3187027),(864,11806208973589243494429),(865,3514715),(867,1630433372470599754),(869,3514711),(871,8634112156672665083962),(872,136128068501605072126751667837006543773702),(873,3416411),(876,1117024664487215270),(878,139101174431901),(879,3948017612972844769342),(885,12322934004626561294410),(890,1040455772025577647),(892,1121528814205984976),(893,3948013093976497405969),(897,12323560080301177667598),(898,3383659),(899,3416427),(900,32342381650910976496189482),(903,4243030392569445408806),(905,4612194984014454964272),(906,8633918497494601515146),(908,133606435250386),(909,1085497268072161446),(911,13651680614313187983410),(913,864791193677455376),(914,13688047119174080364604),(915,3416435),(916,3449203),(920,3948013093976497332238),(923,508966136889983024),(925,136905506832567),(926,22951780374),(927,4464634531228745654297),(929,599233709660911500678794788878),(930,34088149114895),(932,684626314170916880),(933,1914160141344309296),(934,103367400792108542871592982),(937,1080959577744744497),(938,1058470169796796554),(939,102816082608267),(940,129204361674891),(941,11806479192865622130736),(942,3407934),(943,12953518237),(946,8634112154473641828406),(953,544983389036855328),(955,1035927981665894553),(1000,8486344547653704138899),(1001,684609271203635233),(1005,72539681625894416395108392),(1010,73450914353572713774268550),(1013,3394534210571746811918),(1027,31133086873890826404233238),(1039,299615645461891783584133873686),(1071,35738087718941),(1079,9335151508813963034795),(1114,13873068541700488462426),(1115,139104396075228),(1116,1504264403250921542),(1117,12323542065895017365574),(1118,34155954829757058545614870),(1119,56219515188052594310389774),(1120,14832836817),(1121,3383655),(1122,292768064666468384),(1123,3449209),(1125,1040432681274720431),(1126,1094503917638443206),(1127,6715177841166370914336),(1128,34760011924706101771370518),(1129,4464634533977927385120),(1131,4464634531778367258656),(1132,1094503917570801798),(1133,3383358),(1134,1139543212648169648),(1135,544999332492329016),(1136,1094503917570941103),(1137,48383880839200),(1138,36573843430029008950460454),(1139,34458075451054093767082002),(1140,2332742054721546701964535277076506),(1141,247613398103517356856353030178),(1142,16980475997),(1143,3481959),(1144,4243233078742872473638),(1145,544992735422562360),(1146,11806208971389213605905),(1147,1080943081580642336),(1148,2028466291749516073564784185065478),(1150,508963937866727472),(1151,105559156334617),(1153,1085496716571312273),(1154,1058448728514674830),(1155,344402311548263275997368441055444105166870),(1156,100617059246218),(1157,131951865233501),(1158,3506238),(1159,2547774),(1160,18136064257745605194104854),(1161,1585329197147168785),(1163,102266258858047),(1165,594245979606781504601360433174),(1166,1020099166546521173416250572832),(1167,1139543212648317149),(1168,2028466290842674116885172300431366),(1169,2028466291749516060052333485178886),(1170,562993938047434781),(1171,109962371203209),(1172,1585329197415661585),(1173,1585329197147611168),(1174,160950945671178490103353049114),(1175,1139543212648366288),(1176,1121528814205984944),(1177,1139547611231568050),(1178,133602944950422),(1179,1139531664957333621),(1180,129205167055002),(1181,819735406127923254),(1182,1544801199621603384),(1183,13023964301730452537376),(1184,3514721),(1185,6899870498174692057222),(1186,50583440941088),(1187,3481935),(1188,3449143),(1189,544986138285834302),(1190,3383643),(1191,133603616317610),(1192,916113412467674390415538610231),(1193,3357667745123415752733),(1194,86322065850502),(1195,10537361542),(1196,3440702),(1197,139104530170049),(1198,72541304957388949941387292),(1199,3449175),(1200,3383639),(1201,1950091627960090666),(1202,7969822200590991827094),(1203,9297861658259736739872),(1204,1040432131183337622),(1205,136351656386614),(1206,2892119),(1207,3416445),(1208,16617114724944771795730637837180223498),(1209,2810177),(1210,842269899086766219),(1211,842261101517365390),(1212,12987642818566344540192),(1213,14315123807345938333762),(1214,1139547611231617208),(1215,136905506881689),(1216,1139516821147631770),(1217,103366643826827),(1218,27808540770861508565794848),(1219,842269349062525062),(1220,9150422813657874776121),(1221,12550627462),(1222,6899870495975064780863),(1223,4464634531777159290905),(1224,1085473625686343855),(1225,13577366650333239771215),(1226,3383631),(1228,391856603189739542),(1229,1544785255830536266),(1231,9298280537558256320614),(1232,34155991790799201449361446),(1233,11437499272096421175318),(1234,1139547611231748312),(1236,2941271),(1237,139100771729562),(1239,15089909585234157207586),(1240,292768064398032928),(1241,819743103312715800),(1242,1040432130981970062),(1244,1135009371148263485),(1245,8929061886975671803965),(1246,117570655692437422308712458),(1249,1117025214578606256),(1251,102816686727315),(1252,132505715417264),(1253,614090803521092542702476001312),(1254,1523886),(1255,6494024117452704669832),(1257,132502963200105),(1258,9150665990447110275104),(1259,37783396492987538130534425),(1260,12550873242),(1261,13355929156955920883791),(1263,3122240455364105195389349438561857214248787978),(1264,247607956756593337525648572422),(1265,13872496542212319518776),(1266,1585333594590093344),(1267,108205650081569638345097286),(1268,6973621448971180490896),(1269,55616491349509745386061958),(1270,12282159242),(1271,9298275989425320607776),(1272,13651153631026661179442),(1273,8633913992245169733770),(1274,1116998270905163831),(1275,8854842527730861850656),(1276,1085473625417687185),(1277,16912195662),(1278,36574175471417386913234969),(1279,1058448728581857422),(1280,8458391268877788209022059355234330),(1281,1058442681200550027),(1282,16107307089),(1283,13651108582383788974135),(1284,11843088949288446083094),(1285,139102986403957),(1286,139100838338653),(1287,3481963),(1288,16980476124),(1289,8633913992245169840270),(1290,4612231004015917924414),(1291,702640712613085216),(1292,139102986403949),(1293,139102985756733),(1294,279256166205636650),(1295,12987642871347265273888),(1296,136351924822074),(1297,886441541578812005919631360070),(1298,1135043461780512846),(1299,193521630494749),(1300,1139544860908855483),(1301,134706482872440),(1303,1121523864255791257),(1304,79170877661263),(1305,1121528813870399705),(1306,13577366650333239574576),(1307,3449191),(1308,7084252354570109820987),(1309,111230473644551594700505136),(1310,9150670557827942711496),(1311,16712007896),(1312,1053944579198673062),(1313,777502515926371432365142917146),(1314,13392818133256905547802),(1315,7084369463005371957271),(1316,563013731203137596),(1317,75264635322574957228515506),(1318,1085495068377948360),(1319,12953452704),(1321,1094477526070509718),(1322,136905573728361),(1323,1094477526070542490),(1324,16644776141),(1325,846820506821127387566534443087),(1326,14564253830),(1328,1116992773347090489),(1329,3473470),(1330,562999987106463776),(1331,72846414743941933497237679),(1332,864770297587572761),(1333,4612231017210124419128),(1334,50583440965664),(1336,414381199000682558),(1337,562999986703908926),(1339,131954280898624),(1340,127007620407462),(1341,136905573990589),(1342,837758051913515024),(1344,100063276326966),(1345,139104932995265),(1346,4169378540207890579470),(1347,62871485144761566481203340),(1348,1121528813870252208),(1349,3247018814125625311254),(1350,292768064666533920),(1351,132502963167313),(1352,16712098018),(1354,16443203754),(1355,7969682573058819367047),(1357,16106790929),(1358,3394610785512663023642),(1360,16309305554),(1361,136905506963639),(1362,562998336093945885),(1363,32438948806682),(1364,139104932790425),(1365,9335146996967327498440),(1366,2744382),(1367,279253966913945622),(1368,3246987288378746650656),(1369,783709903885099031),(1370,414379548592291865),(1371,1657386792527921231),(1372,1585333595462172697),(1373,16980345011),(1374,1121530462130856089),(1375,1032479775976032704315389599826),(1376,4169450597799847788561),(1377,1139547611231748280),(1378,105565331505215),(1379,106115489988765),(1380,4612172455569682333725),(1381,12654745687981574897686),(1383,190771442090016),(1384,307044495029306091031447011394),(1385,3394597274164025098262),(1387,1116998272919207993),(1389,34155954829757059821068320),(1390,111230362855973273595412528),(1391,134156727894201),(1392,1121530463943147736),(1393,138548129792081),(1394,127558852821192),(1395,9150666051479267770566),(1396,1121530463808970968),(1399,3394597274163891191830),(1400,100617260572822),(1401,1053945679448522926),(1402,1121515067424317557),(1403,34760011924706101771370522),(1404,93695994050526330417889302),(1406,16617195862012337906097615151594356742),(1407,9335137998013873062076),(1408,85771571306524),(1409,2434166482744992868098160277864488),(1410,65288156192370657376477319),(1411,36574286205931623916429337),(1412,284758853980834210783664201807),(1413,309519165997517732023195992098),(1414,13577366650333239771216),(1415,16712007869),(1416,73148719715562470901407819),(1417,114857140314784724117061689),(1418,35737819283481),(1419,13208337187768711700559),(1420,995362043941486654),(1421,508957341333971006),(1422,1058448728716075162),(1423,11678187609),(1424,1585329197415637009),(1426,1139516821147631786),(1427,106115221553305),(1429,972865490711134344),(1430,11806208975238779568153),(1431,14905419598461042745378),(1432,6490952963022337772759322737246232),(1434,134702725046426),(1435,76473487107478473721511964),(1436,136905506881719),(1438,1085495067505336465),(1439,1139543212648112304),(1440,132505379938449),(1441,544986136607719449),(1442,864776895597092923),(1443,103375480398456633684475911),(1444,14832705692),(1445,1094504467595583690),(1446,931043344219167655751412547668),(1447,15089945614032249954338),(1448,4169450606598893985824),(1449,8633895931661332865078),(1450,36272091640008665385730114),(1451,1751929944545746950),(1452,102816351076506),(1453,12550750362),(1454,12618036865563303231567),(1455,136905506832571),(1456,213862662848611),(1457,4169432585602442068000),(1458,9335142504913780211913),(1459,85772108693537),(1460,626464155262989642046774902816),(1461,508957340729851936),(1462,11437499272096421175334),(1463,864774697379110967),(1464,1139544862318362829),(1465,12282282134),(1466,15503646855),(1467,136905573728345),(1468,136905572950073),(1469,138548129538064),(1470,85767141941275),(1472,127558852821209),(1473,136903761952921),(1474,1121502421899804825),(1475,136905372664009),(1476,911197017781428493072353525839),(1477,1121523865061171353),(1478,11806479192865622130720),(1479,206716307021912),(1480,139104932921527),(1481,139104597278907),(1482,139104932823227),(1483,396360202078855185),(1484,522480785270915134),(1485,136905372786904),(1486,842273746773524627),(1487,1121528813870317752),(1489,136905573990583),(1490,12550856861),(1491,128107668988056),(1492,1089934886733070386),(1493,139100771770507),(1494,87970459901975),(1495,702628066148712473),(1496,117570471157442691406618630),(1497,4612172455569682309145),(1498,1116971880478679073),(1499,4169450606598625550368),(1500,409869901449396250),(1502,792352656434416184639904743456),(1504,693273019548548698589418889223),(1505,36574175403855696391241760),(1506,6789122481387425939592),(1507,9335043381186522202265),(1508,4169432583401338306577),(1509,12618090910408166268950),(1510,12618090910408166268998),(1511,100954161428869262558674958),(1512,37783396492986990186651673),(1513,74959857870169621215584289),(1514,139101174431904),(1515,139104932790456),(1516,139104932823228),(1517,127004733890631),(1518,139104932954300),(1519,1585317651671154705),(1520,9150666051479267565703),(1521,139104530301116),(1522,32989308600346),(1523,1040433231030509718),(1524,1425561),(1525,8633913992795529732231),(1527,129205167079563),(1528,8855306453475109773486),(1529,1035933479626129471),(1530,37781330205425513064038426),(1534,3357703783264471457818),(1535,133605831155925),(1536,1040428282691068039),(1537,1085463728873414798),(1538,1058449279075868826),(1539,72846377854976078946623630),(1540,14564352146),(1541,8486322025257252274310),(1542,71032878224384719387189382),(1543,126456722677824),(1544,1085463728604979342),(1546,1058449279075868829),(1547,100953939833753197487767566),(1548,14564352151),(1549,136128068501602596246709990553058151620614),(1550,37783101309053563839307835),(1551,3394610785512663367712),(1552,27506309415048039130251290),(1554,129207784259722),(1555,139101174235289),(1556,10201538649),(1557,869294795520090166),(1560,299615645461891774238419107865),(1562,106115221553297),(1563,103366643761299),(1564,8633913992795529527434),(1566,96218677100583),(1567,1121528264047395016),(1568,106115489988753),(1569,124528030299842039285153840),(1570,8597218681173656813710),(1573,127558852821201),(1574,1040432681274695830),(1575,72844311567401956903420048),(1576,105563317551137),(1577,6272586602631016144947),(1578,1040450824424702118),(1580,1139544860371943580),(1581,111829918476942290041921591),(1582,1116998272918601785),(1583,522480784197009458),(1584,139104530219195),(1585,3652653506969536118790),(1586,32342566145363964701524006),(1587,127008760782983),(1588,1878064273109434418),(1589,100065759912075),(1590,101167352037514),(1591,84122774159498),(1592,10268893322),(1594,13577312602188029493265),(1595,13872496536164938293303),(1596,136905574211810),(1598,1504264403250921486),(1599,100617059221639),(1600,3357667750069405982746),(1601,8929021365024385925136),(1602,102266795933759),(1604,13208332681419566997542),(1605,96768768688283),(1607,846779546095444138),(1608,133605830893746),(1611,1135039612953886896),(1613,864749957629435968),(1614,1932092074401251350),(1615,1094503917571063974),(1616,14295900304),(1617,11745247375),(1618,1094503917638443174),(1619,4280162589091381624882),(1622,74962293209700666021634215),(1624,16443203767),(1626,16309174461),(1627,1080992561818869838),(1628,138554573168781),(1629,105560029061184),(1630,14832787602),(1631,1585329197416046624),(1634,12550873249),(1636,1085496715766096047),(1637,824254950485901447),(1638,70727916529743920173146144),(1639,12416393279),(1640,95667981844513),(1641,76171182126824894981734459),(1642,131951596798041),(1643,133050571571281),(1644,623985859804967667872587481233),(1646,26599578134329822517215302),(1648,869298093920878737),(1650,105565600006207),(1651,1139516821147680944),(1652,4746544415960542909805972800405518),(1653,837755298839748666),(1654,14027415690),(1655,1035927981665935530),(1658,12322906976431257542726),(1659,12322906976431257542670),(1661,1053947878135644223),(1662,3948013103325701980174),(1663,96768768688143),(1664,1099011913835569335),(1665,139104932954299),(1666,16912711773),(1667,1139544862318485692),(1668,12765628834750780792858),(1670,106115422748825),(1671,707149264204210315),(1672,842274297670393994),(1673,1058470170803527855),(1674,96218677297287),(1675,842274297670402223),(1676,139104060145757),(1678,132502896590993),(1680,12322888959833724805134),(1683,704545),(1684,136349643120727),(1685,12349530259),(1686,16644243545),(1687,34760233285634986286137366),(1688,12617998483),(1692,10201276494),(1693,134702523932838),(1694,128653061865561),(1695,1089954680358510679),(1696,511805285337479961771746383863414536937506),(1699,127555698098265),(1700,134705946517679),(1703,76471494575352151798169648),(1704,7969822190145430036616),(1705,9187397371002807853192),(1707,14564303000),(1708,133602945056915),(1709,1058442681200525451),(1710,1094475326510383247),(1711,105563585888289),(1716,864776894657339417),(1717,96768768565387),(1719,1058470169058599051),(1720,792729752423284875),(1721,1914089222441812010),(1723,8560329705971848175787),(1724,13577312602188029632529),(1725,86321931640974),(1726,133605830836370),(1727,414374600588394513),(1728,132504104624303),(1730,1085464276884332678),(1731,111829881506892948957519927),(1732,129204361453607),(1733,2292159898610926742703634253226018),(1734,16711688349),(1736,12953452697),(1737,139104530170013),(1738,1558295504352665629),(1739,138554169442397),(1740,9002857885867223261337),(1741,1585335794418778144),(1742,136905507012792),(1743,87971266150423),(1744,105563586011200),(1745,1139544862251368641),(1747,16309305533),(1748,12953542809),(1749,100067236380735),(1752,1139544312495554748),(1753,9335174031757284933784),(1754,1080969473886650401),(1756,1116994972370542650),(1757,12987624804171660361760),(1758,139104932790455),(1759,5903651742052110155914),(1762,1035911484024758359),(1763,138548666663001),(1765,85772108152865),(1766,1080949682677350433),(1768,508955141706596384),(1770,4464621029226359275576),(1771,102265051127866),(1773,102264782659642),(1774,85772108242972),(1775,1040432681274458250),(1776,3357703783266283421725),(1777,136347495669789),(1778,837753103238774817),(1780,837755300987248698),(1781,103371643597287042329468950),(1782,1035913683047768091),(1783,864793393237540897),(1784,12953559214),(1785,132504104591520),(1786,70726772642440921022529576),(1787,12322934006825852985414),(1789,34759975017706602023329814),(1790,83572547919905),(1791,105563317993505),(1793,56825306493165181198278796),(1795,6899870499824160923782),(1798,105563586428961),(1800,4549733153368333559497584336828786951971872776),(1801,2535600816705977672618147727015965),(1803,17115838850115866569862451978368598026),(1806,842261101785850001),(1807,105562780581921),(1808,105562780680225),(1809,1053921484755968033),(1810,702645110793838625),(1811,1053947876122378273),(1812,16913244361),(1813,16106864721),(1814,105563585986593),(1815,1080949679992610849),(1816,8855301932277121613886),(1818,17780290650635751623875466738102665233),(1819,133603280773274),(1823,1085473625686270105),(1827,132504104607806),(1830,136903694672038),(1831,1121528813870047398),(1832,616550965829870257711049015436),(1834,106114684551321),(1835,1089971176120139839),(1837,119307213283462),(1838,1139543754282836055),(1839,6899911046515867697290),(1840,5903665253401217843338),(1843,7084346957653296545808),(1844,31737992388450224141852682),(1846,136905507012801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec0bfc1b1149d 0x40457741f78ed6 0x80e01d878d1bb6 0x13444ca80150de5) (w 0x12f42dc8aef0dc2 0x17a212dc25306da 0x9fc0b6813f0746 0x28841a18d8d04fa)) (q (w 0x96a134c1af08be 0x9a457781030236 0x25c1fd8203199e 0x208c3e584970a4a) (w 0xdb401d87ff1036 0x31c1298055003e 0xec0fb80e30172 0x135a08dc0e30172))) (q (q (w 0x27fc11e85df129e 0x6043f241f783fe 0x24c04a875509ae 0x138c08d802103ee) (w 0x2e406385eb00aa 0xb4405c405581c6 0x7de58783408237 0x72c39089411641)) (q (w 0x7dc115823b146a 0x209c063825307f2 0x46c6c687ad00aa 0x37a401d80b901c6) (w 0x72e05c803b1b1a 0x20a40fbc23d192d 0x38c01d85eb0396 0x299a0e5c0b900aa)))) (q (q (q (w 0x2d42101c0c70a2e 0x19443b5425b8326 0xd0c115823b05f2 0x36346f4825b068e) (w 0x13f410188290a7e 0x2e4129811b0396 0xec02a882701c6 0x1eb46dc8ac88237)) (q (w 0x64c0d581af05f2 0x72e01d83470682 0x209c29f811b0172 0x2c82101c03b00aa) (w 0x25043af87ad1bd2 0x1dac1fe8a350e42 0x2e4101822b0476 0xec02a882701c6))) (q (q (w 0x13f418f420384a6 0x14f43c6857b056e 0x30d40e581af0ed6 0x80c414823d068e) (w 0x2e406387ff01c6 0x72e01d811b105a 0x37a43b5894117bd 0x64c0d581b10e82)) (q (w 0x325c27e8a4f0bae 0x80e15685eb047a 0x8d40a1804d041d 0x1bec6748ac9045e) (w 0x37a43b58ac11642 0x2b1c62081930f5a 0x14fc41187cb149e 0x207c13b8bd1104e))))) (q (q (q (q (w 0xab412982031052 0x1ffc3c681011b72 0x15401d882d003e 0x2e40638ccf01c6) (w 0x1daa0a1c1cb0236 0x50c115823b098e 0x1e3410188290a7e 0x20b40e58ccf1b72)) (q (w 0x94c01d88270236 0x46e02a80e30172 0xad401c850f1c21 0x1974330864708da) (w 0x38434c414389ba 0x48c092808301f2 0x401c850f0146 0x3e405940a389ba))) (q (q (w 0x94c6fa81950c56 0x152c0e385490002 0x51c04180588167 0x3e430a806f0762) (w 0x71c05980e10242 0x1b8426e80010146 0x1e740a181f90c5e 0x21443de877b035e)) (q (w 0x152402a880f0fb2 0x152c5b186ed0c76 0x187451a803b0ada 0x6ac68284c30dce) (w 0x1584502822b0326 0x46c01082530362 0x16605c85eb018e 0x39b445184bf003d)))) (q (q (q (w 0x2d8c27e82b7114a 0x28d40d7879d101e 0x341426186e70c3a 0x281411581930356) (w 0x8412981b10ac2 0x1542f580c70236 0x34f402c406f8172 0x1b9c30e8a3500de)) (q (w 0x64c02a822b0986 0x28140d58d05035e 0x46c01081b10ac2 0x16605c85eb018e) (w 0x15b42fd804f1cd1 0x18744b78cf70a5a 0x1b9c37189950e0a 0x6ac682803b0dc2))) (q (q (w 0x840d88561140a 0x2e42f580c70236 0x14fc12983af09ba 0x34f4037ccbf009f) (w 0x6bc0c9805504a6 0x46c01081ab1a0a 0x20e05c85eb018e 0x34140c9853f16a1)) (q (w 0x46c01082530356 0x2ce05c85eb018e 0x840d780551a7a 0x20c05c80c70236) (w 0x130c02780b28107 0x6bc0c980550f3a 0x158450281ab1a0a 0x31c08d80210362)))))) (q (q (q (q (q (w 0x2f02027c0b90bd6 0x94a07ec60b01fa 0x6ac682819300de 0x17ac063811b0042) (w 0x51c4de406f8172 0x2ac45428c1f018a 0x1082062c2531902 0x142c5e785af010a)) (q (w 0x158421886a30706 0x3f2092c73509ba 0x4945fe814502ce 0x186406283a70762) (w 0x17d418381eb0c26 0x28140c98ac91582 0x13c04182530ac2 0x21443ec880f09ba))) (q (q (w 0x1b844ca86ed0c76 0x1ef459086e312de 0x15403781b10ef6 0x46c01081ab1a0a) (w 0x31605c85eb018e 0x278201bc03702d1 0xe3458540fd89ba 0x3e4245811f082e)) (q (w 0x20c0c9814501be 0x21443ec880f009e 0x1b844a686ed0c76 0x6c43bd87bd1642) (w 0x6ac682805500de 0x17ac063811b0042 0x320208fc0c50172 0x49612983b1028e)))) (q (q (q (w 0x21443ec811f01f9 0x3142b280370a96 0x341459086ed0c5e 0x1ef4092804f0ef6) (w 0x281402a81ab00de 0x17ac12981b10ac2 0x31c08d80210326 0xad405140378172)) (q (w 0x3142a48565006e 0x2c84376862f0c76 0x1f6442887bd0ef6 0x64c02a806f101e) (w 0x158450281ab1a0a 0x46c01082530362 0x20c05c85eb018e 0x3e44f04037809e))) (q (q (w 0x93a000c00113be 0x8d431d8001055a 0x2d8c376854b0a92 0x1dec5908bb7024a) (w 0x1f64428888d0f7a 0x20c01b80b3101e 0x15845028059009e 0x6c40c9805504a6)) (q (w 0x46c01081ab1a0a 0x605c85eb018e 0xde156830b1321 0x277c027c101003d) (w 0x22343bd88a1006e 0x16606380210362 0x14b42bb854518c5 0x2e411e822503e2))))) (q (q (q (q (w 0x1be12983af01c6 0x127c5d985450c25 0x514305806f111e 0x33dc68480810032) (w 0x94c092805919ea 0x6ac682805501c6 0x1bb431d80010bd6 0x1b84382894d132a)) (q (w 0x46c01081931b36 0x1dea02cc0b9018e 0x6c402a825307d2 0x2e4063811b0042) (w 0x64039806e8107 0x305c24f8cf50102 0xc944058811101e 0x19144ca870500b2))) (q (q (w 0xc9c6cd86ed0dc2 0x17ac0d58d0500aa 0x20c1fd81250002 0x46c010819304a6) (w 0x7a02cc0b9018e 0x2782037c0c708ce 0x1a140a280190a9a 0x1d46408ab10fd6)) (q (w 0x49402c8359074e 0x1bc0c984c30dce 0x3414129808307f6 0x46c06380210356) (w 0x1f6202cc5eb0172 0x1ce0df81c30aee 0x28e1a58cf510a1 0x2654382807300b2)))) (q (q (q (w 0x20c1fd84c30dc2 0x34140c9805504a6 0x31c08d80210356 0x1ef202cc0b90bd6) (w 0x1e9c3d887631c6a 0x13c15a81228167 0x640a280090c96 0x94c67a8cf71a12)) (q (w 0xa244524009838a 0x228401b823d063e 0x49401c83270012 0x18ec01d81b10166) (w 0x1b844a689950dda 0x341412983fb0986 0x31c01081930356 0x1bc37089950146))) (q (q (w 0x20c02c83fb0986 0x38c129803b0166 0x34140d8819300aa 0x31c08d80210356) (w 0x6600080b90bd6 0x1e8c1568c2906ed 0x8f418582891322 0x38c00c879f0f0a)) (q (w 0x840d781ab0326 0x405c80c70236 0xde2f58c968033 0x3fc28a80390011) (w 0xe0c307804f0dfe 0x33d40378085028a 0x1e7c1d787310df6 0xc9c42988a11022))))))) (q (q (q (q (q (q (w 0x6426e8001035e 0x1bb431d86e7024a 0x1c14039894d132a 0x20c1fd84c30dc2) (w 0x341401d81b10166 0x840c985eb0356 0x15405c80c70236 0x8f401b400984a6)) (q (w 0x2e402a80e30012 0x38fa004c01909fa 0x17ac4b340198616 0x5045e940378012) (w 0x524443403981ee 0x76468a40558f86 0x22c4000888480b3 0xec41589ab0003))) (q (q (w 0xb9c00187f880df 0x1bc01d882b0ac2 0x1bc01d882b16b2 0x1d2c37340018002) (w 0xd044948b110456 0x1dfc44284991902 0x6ac0d88a050f82 0x31c72b81290326)) (q (w 0xbb40a0856104a6 0x401d882b05d2 0x446518cca8007 0xc840ae87f91026) (w 0x35417680031082 0xe000803b1056 0x204c00881150769 0xc840ae815b0ff2)))) (q (q (q (w 0x401d882b1082 0x7fc592406f8006 0x1bec00488a31162 0x1fe43e0877f110a) (w 0x31c72b81ab0362 0x40a0800300de 0x228a000c03b1056 0x60444289ff0df6)) (q (w 0x1f0401d882b0282 0x395c0d8877f0356 0x22a406387f9047a 0x2444240038002) (w 0xc4c0806f9162 0x1ba001c03b1056 0x1be01d882b1356 0x14b4041c4911489))) (q (q (w 0x9141d786030a7a 0x228c0f882eb04f6 0xa8c45883c30452 0x4400489ed03aa) (w 0x5740ad88851946 0x1fe4409806f0282 0x94c00188410642 0x20aa001c03b1056)) (q (w 0x1be001803b04b2 0xc844208d810005 0x4454806f1026 0x34fc5cb40018ff2) (w 0x17ec1e38b548007 0xb541a182f90a12 0x119423081af115e 0x153c4b784631a7e))))) (q (q (q (q (w 0x442a875d14ca 0x119422d406f892e 0x31dc409408586da 0x173c58140a3915e) (w 0x286a059c1ed0716 0x1c5c2b680b98922 0x1f741958d40818b 0x304462740d59122)) (q (w 0xb4c51740e3844e 0x4a454a85e281f3 0xfe449240fd83fe 0x47e23482bc81ff) (w 0x2f920a1c2d30505 0x17cc2b6414585fe 0x22a446d854f0e2e 0x335c563822b047a))) (q (q (w 0xbe418087c108ea 0x40a2884117ca 0x6ac52741458ff2 0x59e59f8afe828f) (w 0xa0c2fe81a700f9 0x22bc15d87a101da 0xab412488131722 0x1704076814280fb)) (q (w 0xacc15888af0f42 0x15cc2ac807c8287 0x8f44208143047e 0x174203ec2490ff2) (w 0x16942e088af08ca 0x13f4076828310ee 0x1474352860682d3 0x1e8415d88af0b82)))) (q (q (q (w 0x1a9a0b4c2ad02d2 0x239c05f88771cba 0x2e4445788670462 0x232c44d807d02d2) (w 0x26c415681431026 0x21043bf82fb1376 0x2244115823d047e 0x182434a87f905b2)) (q (w 0x44ac88c705f2 0x8b4442407d8492 0x154c45188670002 0xbe403e86650a7a) (w 0x5144588aa717ca 0x236c062854e80fb 0xfe443340c58002 0x22c4000892d018a))) (q (q (w 0x210403e88a9028a 0x439b40c58456 0x1f445484050456 0x284429e83271906) (w 0x51445887f9018a 0x5a62f6856e8287 0x40a184910899 0xc9c641807d1152)) (q (w 0xa9a062c7f9018a 0x289c3e04143859a 0xb544958ac71a7e 0x236c37088670682) (w 0x22a400080c505f2 0x2d3c2b640c580fa 0x32fc5dc816f0172 0x21dc44283f91256)))))) (q (q (q (q (q (w 0x1b8444888550fba 0x210400088db0e2e 0x219c03e88a9018a 0x3165f281451162) (w 0x1c5c06a83f902d1 0x2f944ac88db118e 0x22a443388af0bda 0x40a2807d018a)) (q (w 0x1f741f040c59082 0x20ac442889110aa 0xab44d8884081ab 0x51600085e71716) (w 0x301417a84d91aed 0x39741ff88b082d3 0xfec43b88850002 0x27b45f3418190ce))) (q (q (w 0x6560eb875918da 0x2c9a0dfc10f1899 0x8f46c841c5847a 0x40c088e28397) (w 0x39520c0c86707f6 0x68442087a1047a 0x1fe40c08193034a 0x1f040ce806e8303)) (q (w 0xd0c18c83171162 0x21dc44282cf035e 0x22bc22f814480df 0x69448e84fd1ba2) (w 0x1bc4208b89046e 0x236c38b83fb012e 0x443381811152 0x1bc00187a080df)))) (q (q (q (w 0xe43b88670002 0x68c2f78b371161 0x374424b84990326 0x219c3fc80011636) (w 0x21dc69f87a1110a 0x25e11f817e80df 0x5163fc80030efe 0x237429e822d1145)) (q (w 0x29941f788b10afa 0x2214433800111c6 0x7c411f88771a7e 0xc3bf87f91a3a) (w 0x22a40a288410346 0x1f2037c7a100de 0x31c441581910282 0x6b40488a0313fe))) (q (q (w 0x34740f8823f00de 0x1f6001877f0ff2 0x119444d8931115d 0x15f41f788e30466) (w 0x1f4451822d0a7a 0x21dc44288670002 0x1fe468e81f1047e 0x28a03ec0030efe)) (q (w 0x8cc44d81d71262 0x15f42bd83ef09fa 0x8b44ac853d118e 0x221443380011146) (w 0x244608823f10ee 0x1dfc3fc8d1d03e2 0x28e0a288410006 0x5cc4578a151161))))) (q (q (q (q (w 0x8c1f784d71aa6 0x240c008808f03b2 0x1f046bd80a31406 0x514420807d033e) (w 0x2214000823f1822 0x6b43fc809110ee 0x1f6001877f00de 0x31472e832f1a9d)) (q (w 0xbe417f81d91162 0x5040a88be50022 0x20ac06a81910f82 0x27fc42081f118e2) (w 0x395411282271406 0x1bc0d688770002 0x244433807d1152 0x28e001877f0ff2))) (q (q (w 0x226c26b82910dd5 0x14f4531894710ee 0xfe4051822b0ada 0x22a400088db0e2e) (w 0x22ba062c86700fa 0xee424880f91296 0x35ec07680110cf2 0x1dfc037809110ee)) (q (w 0x14f42b784fd0006 0x1c5c1fc822b0ada 0x1f4454800111b6 0x764051821b10ce) (w 0x92a062c0c50ff2 0x91452140d5833e 0x204c01e8141026a 0x440f8882b0322)))) (q (q (q (w 0x8a44828c711212 0x35ec07680c50116 0x15b429e80d50f82 0x28c1158c830476) (w 0x6b43fc8091110a 0xfe4001877f00de 0x1d7433d88db0e2e 0x4433807d1152)) (q (w 0x11842498b1a80df 0x15dc26786f10d3a 0x1504115822503e2 0x13d427e8ab70ade) (w 0x33d444d836506ce 0x1bc26c88a30466 0x298c38b8947141e 0x1f445483f911b6))) (q (q (w 0x21dc001877f0122 0x224442a8867110a 0x31f2000c7f90002 0x59c46e4003890e) (w 0x1f61888c1480df 0x198a045c2f900dd 0x11a45b440a383b2 0x156451e40c58576)) (q (w 0x172c54640f986ba 0x59e09488ca828b 0x1f9a0b9c0690021 0x4c20bfc0c7032a) (w 0x319c06387e703ae 0x4c20c0c17f09b2 0x75c0c089f30016 0x31c3f3817f09b2)))))))) (q (q (q (q (q (q (q (w 0xdf44b4418184b2 0x5fc26c86f50302 0x60606387e703ae 0x31c3f381d71aba) (w 0x132464d842283db 0xac00588330262 0x26d40bf81f1107a 0x31c3f381d703da)) (q (w 0x1f9c12e896913da 0x1eba0bfc0c70302 0x58c33f41818292 0x243cb416382ca) (w 0x10fc2cf41658f4a 0x2ab467a41ed8892 0xbfc5898b8c83f3 0x83e18a8a188407))) (q (q (w 0x24bc5a084a9116d 0x15c4603806a845f 0x8c41b58ae48463 0x8d649380b70463) (w 0x6441188e070415 0x101c600801102a2 0x30442048927139e 0x92e68e823f0122)) (q (w 0x5544ec8d171365 0x93e3ce820b0466 0x1e9429e84970b91 0x13b427e822f0af6) (w 0x236c531874711de 0x93c0ff8def0076 0x273c125879b06da 0x197c1f78409124e)))) (q (q (q (w 0x1e541938c510326 0x72411f8d1d0f26 0x8be6fe80911822 0x15fc05b802301d1) (w 0x64c11f8c11045e 0xa62117cdfd0122 0x26cc51f89f5121e 0x64407b81130f16)) (q (w 0x4472d80e902a2 0x2d40e4802300ee 0x64c32f8227016e 0x2de6fe8091064e) (w 0x5dc125c31d1c51 0x3ae0a880eb02ea 0x1e6c3d184ff1341 0x31ac4da829f0bce))) (q (q (w 0x54c0368191074a 0x396c07480eb0022 0x1e540528023124e 0x86c0e480910f26) (w 0x13f46ce80008047 0x15bc12682ad15ae 0x19d438b829b0532 0x1e2c4d9860911b6)) (q (w 0x2d6c07b81131bde 0x197c00881510322 0x1f4c0488193064e 0x37f4115822f0f3e) (w 0x310a074c21b0392 0x1e6c119879d11b6 0x3a40ea81d91366 0x2c403d80770776))))) (q (q (q (q (w 0x64c32f821b0046 0x1e4c3ca832718a2 0x1e7c3e98dfd0122 0x8e05b822b045e) (w 0x1e942a885bb10dd 0x2a9c17c82ff0492 0x1e2c295800117ca 0x5542018def0416)) (q (w 0xc9c32f81410316 0x8c11481f1016e 0x340058dfd0122 0x140447c845c81d7) (w 0x13e43cd836d0dd6 0x1af4365856f09fa 0x1e1c46d890d0e2e 0xbc4d9824f8f32))) (q (q (w 0x3ac0c880f713da 0x31440c9800b0026 0x2443c98795064e 0x8bc3cf87d31bfa) (w 0x3ae01180b70456 0x34a2067c311019d 0x212dc45f147e 0x2f2c3cd8365193e)) (q (w 0x13f412d86a708b6 0x243438b86cb0ade 0x45c067820b11b6 0x314432f80f718d6) (w 0x8ac3e98793064e 0x9a63ca81931366 0x5ec01d8b190f45 0xeac02e8def1ca2)))) (q (q (q (w 0x64413489ed174a 0x8c11480eb12ae 0x64c193865f016e 0x1f4c6fe80910f2a) (w 0x12b2011c22f0f3e 0x3cc14083d90336 0x1d641d580a902f6 0x351c35340a980ee)) (q (w 0x75c14f8c450f36 0x37bc01d80a90436 0x45c03b8943015e 0x1e54193865f0022) (w 0x64c011822f0f26 0x62c07b8dfd0122 0x96c5e580008153 0xe441cd86cb119a))) (q (q (w 0x1ec105840b121a 0x197c0f080af019e 0x8c117832718a2 0x44c0c989b301ee) (w 0x3c07482250f2a 0x2de6fe80910152 0x2dc1148269044d 0x8bc3cf80a90226)) (q (w 0x642054cdfd0122 0x64c05480b792ae 0x37f404883270cbe 0x41ed8b4a8153) (w 0xe44295840b06f2 0x2ac20180330f16 0x8a411389f303e2 0x2c676800d0122)))))) (q (q (q (q (q (w 0x185c0b7846e8067 0x13b402883a70a02 0x23bc2c28d210dd6 0x298c33a86bd0d96) (w 0x1e6c1b68609121a 0x7240ea81d90f16 0x5546f7803b0066 0x1e443c381910282)) (q (w 0x31440c9865f0f32 0x2443c98795064e 0x8bc3cf87d31bfa 0x8e05480130046) (w 0xbc4d9822b049d 0x3dc08a8631005a 0x1f4c05480130046 0x31440c9822f0f3e))) (q (q (w 0x8e3c98795064e 0x118c25d88f907cd 0x1af41b686a708ba 0x1222017c90d0d96) (w 0x30c2c840339242 0x18fc344814f099a 0xe9c1d8816f12f6 0x118425b86df0912)) (q (w 0x14620d819f08c6 0x2a6249849512f5 0x12f2011c0230f11 0x1e22055c49507e2) (w 0x16ec0ac40e999c2 0xd0464789d905da 0x16ec31640eb861e 0xc3c075823d129e)))) (q (q (q (w 0x1a41e98d1281d7 0x3ce514830f180a 0x53e187815d1809 0x53c00881d90c9d) (w 0x7fc61b80f309ae 0x3ac187819b180a 0xe12075c23d070a 0xc3c13a82f30306)) (q (w 0xd12075c0eb047a 0xc3c0758341198a 0x3ce010803481d7 0x3d20a7c0eb17d1) (w 0xa0a07ac44b0196 0x174c17980f505a2 0x2fc467340f5861e 0x2a0c18780f504de))) (q (q (w 0x12fa07ac0eb0b82 0x56640888831216 0x204207ac0f51729 0x24da0bdc79f0202) (w 0xfec545422f8922 0x16a421d424f86da 0x3ec22a892101c2 0x1f8a134c36f06ce)) (q (w 0x2342143c0eb018e 0x1f0c3db8b07045e 0x8bc6fd87ee845f 0x37ec3cb422f8ba6) (w 0x7c2e9822f0f0a 0x64c14380c701d6 0x73400080f51a5a 0x31c075801f1566))))) (q (q (q (q (w 0x11a444341cd850e 0x116c22e841b0f2e 0x5ec485891a845f 0x31c07580f2850f) (w 0x2075c14f039a 0x28ac00040f38b46 0x13242c480f2829f 0xc6434d428d881e)) (q (w 0xa7e2dd8da2851f 0x2151c40f0159 0x12fc44442a99266 0xaf64b1872c856b) (w 0xb064528cfd110d 0x24e4173c0951315 0xbd606386ae85d3 0x44c5ad82211739))) (q (q (w 0xbd44218321102a 0x25404982e70022 0x2041fd82c085cf 0x1e04174886905ce) (w 0x15cc03542e78122 0x16642158be106c2 0x7646be8aa1194a 0xba6269800d0b5a)) (q (w 0x2b9c03585730449 0xd7c1b0820100ca 0x9d413183490022 0xc646c803109a6) (w 0x98e26983750abd 0xbd60808023148d 0x3832180c0230f1d 0x25dc06680910622)))) (q (q (q (w 0x2d7c4bf81931812 0x3360c98d0d0b6e 0x1a845b3823b0511 0x55418882f2860f) (w 0xc040d181990f5e 0x33613080cd060e 0x1c545a3804b0c79 0x5544af86bd0d86)) (q (w 0x1ebc1d78959121a 0xac3e688451062 0x119c0cc8833106e 0x349c71383010346) (w 0x2bca025cbe905b2 0x984066804b0616 0x2c3c5d380ee8097 0x12c4e640cd996a))) (q (q (w 0xfd40a68922860f 0x12f40558b471a12 0x1b844af86bd0d86 0xebc46d8959121a) (w 0x20e442284970dbe 0xec41988370f9a 0xc046f781a308ce 0x3382187cd271c4e)) (q (w 0x64c6c68b67019a 0x336025830f060e 0x321408dc11b105d 0x43c49a430f8076) (w 0xb4c1ad431f819a 0x1df42d2859b09aa 0x307417f8a49081e 0x1dac3c18b7b0dbe))))))) (q (q (q (q (q (q (w 0x6947118e1f1c42 0xc7c18780cd064e 0x113c25e43258096 0x236c53981f90dc2) (w 0x1db41d7849707f6 0x387c710883d108a 0x117c68284bc864f 0x281437080ef1b1a)) (q (w 0xc9c5c2823d11b6 0x349c0c9830f064a 0xc7c06683070096 0xc9e11d8b84864b) (w 0x2b84207845f08b1 0x25644af85b70b36 0x20fa195c48509aa 0x20dc1958497183a))) (q (q (w 0x20f442288191066 0x1e42f3432b99ca 0x35f400884d509e2 0x5040c88109005a) (w 0xab4196824905c6 0x252431082990536 0x7240c989590c12 0x92414686de805b)) (q (w 0x208414d84970aee 0x283c4178827103a 0x2564531802d1292 0x8940e481f10656) (w 0xc9c6728d27044e 0xc7c0258193019a 0xb618383250122 0x209c40e87131051)))) (q (q (q (w 0x32d466c4079905e 0x342423b8c090282 0x125c4bf80ed1af6 0x1c4c41f88831c5e) (w 0x27ec030428d8326 0x2441468cb71066 0x3394115823f00f2 0xc1c0668325064e)) (q (w 0xa36025831f0326 0xb4c2db8a551475 0x117c4bf432f915a 0x218c6cb88a11636) (w 0xce4369828c8673 0x236c3ae8717065e 0xc9c672822b047e 0x64c18380cd064a))) (q (q (w 0x35f2146c31f0096 0x9246bd85770992 0x202440284df0f56 0x67c40788170ffe) (w 0x7c4693832b005a 0x298c5078091044a 0xc941938ce5051a 0x12c0c98307019a)) (q (w 0x35ac105402d863e 0x89401680f70322 0xc1c1928091051a 0x2062016c1930096) (w 0x169c5cc404b99a6 0x222c49040cd8836 0x367c557428d8fae 0xec295824d0282))))) (q (q (q (q (w 0xc7e2698a90860f 0x1eac40b84a51635 0x234a192c8051022 0x2193ca2513f6) (w 0x984000425d84ba 0xcae2db800084c3 0x2197c5bb0001 0x167c00043398b3a)) (q (w 0xd6626980008677 0x21b4c58309b1 0x109c000436b8b66 0xdde2c1842886eb) (w 0x21bcc5970001 0x160c26b426784ce 0xe0e529800086fb 0x21c2c73b0001))) (q (q (w 0x2334000438b8e32 0xd261a480008723 0x2d921cdcb390001 0x2ffc00043ad8b06) (w 0xee663c80008763 0x21e3cc910001 0x1a0400043d38aea 0xf86680800087b7)) (q (w 0x21f4cac30001 0x160c3a144039542 0x10266308000880f 0x2205c97d0001) (w 0x2a8c000409d813a 0x10866be8000882f 0x204dc09b0001 0x369c000442795be)))) (q (q (q (w 0x10c66d880008853 0x221dc5830d61 0x164c00044499c6e 0x11562cc8000889b) (w 0x222eca570001 0x3bc000446d934a 0x6e60dc800081df 0x2243c5830b55)) (q (w 0x78c000449b9cda 0x127e65a800083c7 0x206ec0dd0001 0x160c38f42398472) (w 0x9961328000895b 0x9b225dc6ad0001 0x256c000426d8b06 0x131e6c98000897f))) (q (q (w 0x2266ca910001 0x160c5d442098412 0x135e555800089a7 0x226cc8e10001) (w 0x160c32d45058c66 0xdce2c183728a17 0x2287c6290001 0x356400044438886)) (q (w 0x5a62c181688a2b 0x20f6c1ed0001 0xa7c000452d97c6 0x14e64bf8000853f) (w 0x22a1c9350001 0xc400042e985d2 0x98e13180008063 0x2220c4410001)))))) (q (q (q (q (q (w 0xc7c000402d805a 0xc7e2c183268003 0x29a2193c27b1a75 0x8f424045458346) (w 0x2432644819506 0xc8401545498142 0x84610885068643 0x141e4048009102d)) (q (w 0x152e4408009114d 0x275a2a6c2b31c25 0x15463c7884315ae 0x30322b0c67d0d65) (w 0x1d622b2c00b0126 0x4c22b8c36909e2 0x15e6100857586d2 0x24c00589b503ae))) (q (q (w 0x14f418e86648af7 0xa40a4822d0f56 0x86c48686c31012 0x2c1b48131100a) (w 0xa6100880f03e2 0x8b436f80b91189 0x1da44008805034a 0x7c4115823f047a)) (q (w 0x2e6407801f0836 0x25449d81570415 0x2e605c822700c6 0xb8c2c582f90791) (w 0x1b6c36a86210e52 0x1a943d581491b2a 0x247c264837d0e36 0x7fc2a988b70ffe)))) (q (q (q (w 0x5a43b243c983e2 0x180424885730e12 0xbcc11382751576 0xebc18981830312) (w 0xec12980c10ffe 0x7c41e4880f0172 0x319205cc01f0836 0x19a43b2880d06da)) (q (w 0x203c1d780b90392 0x7fc00f81870312 0xec12980c10ffe 0x14f447640b983e2) (w 0x2a04402822d0dbe 0x5a640780b903e2 0x181430185590c85 0x298c2658d728793))) (q (q (w 0x16062b984f68aff 0x1ff401a80090fdd 0xec08d88208b07 0x13a44b68bcc8237) (w 0x1f0a274c49908ca 0x1b2c21645859b2a 0x2e642c582530e56 0x162620d88250d9e)) (q (w 0x124c2c5c4011b15 0x68c55a8b1511c6 0x165e2488a6c8b27 0x29b22ccc1a30045) (w 0x1ec42c9459b9bae 0x1e143d387ab0f72 0x2ac22c9c4991216 0x374440e459d87f2))))) (q (q (q (q (w 0x934557459f9052 0x1e7c40882b10b47 0x37dc40245ab907e 0x4aa2d7c80f1022) (w 0x66455245b38292 0xf7c5a984888b6b 0x94c40484af0836 0x2b14248803b0ffe)) (q (w 0x1b844a6801f01d6 0x117c24884450982 0xec3ff80c10326 0x141c01d87ff172a) (w 0x203419e8cfa87bf 0x126460f836d075e 0x106c0c3818909d2 0x117c28380eb1012))) (q (q (w 0x64c129803b0ffe 0x111600f88150182 0xf7c222839d08fd 0x374440843df8f56) (w 0x1eac24c8808888b 0x67c07588008b6f 0x20242d98a6d0ffe 0xf7c3d5845f0b6e)) (q (w 0x90419245b7803e 0x6744008769170a 0x2a943c58193033e 0x205c3d5845f0b6a) (w 0x2022120c3df0b6e 0x2a9425281630256 0x236c3a387ab08be 0x7c1ef85b7102e)))) (q (q (q (w 0x2f2a0b1c241102a 0x282c46f42418112 0x117c18d8343055a 0x1a8c2178334864b) (w 0x26c219ac4010b16 0x172c35182fb135e 0x1eaa0a2c5a9028a 0x11d43f143df8332)) (q (w 0x20043b487ab0636 0x1e2c0d181a10332 0x10040c98c268803 0x2002217c19f1002) (w 0x1eac20081a5036a 0x1dc638458b885e 0x2c60b880b10322 0x3044a58aa91029))) (q (q (w 0x24405883ef1182 0x104248801f17d2 0x1eac2c587690d4a 0x2c60c98401085e) (w 0x100601e8957178d 0x2f1c0c586971789 0x100605881930802 0x1eac0cf8c271001)) (q (w 0x1e2a200c1930802 0x1b721efc40107be 0x200210ac31b042a 0x1e2c05882150346) (w 0x1da2058c3df0802 0x2fa2058c0b10b16 0x6743b482bf857e 0x1eac0c981990f16))))))))) (q (q (q (q (q (q (q (q (w 0xf7c0cf880087bf 0x4ac19d43df8f56 0x10be0da83de8803 0x132458780cd1029) (w 0x159411f85df09e2 0x203c50187590402 0x5d424f8a810dbe 0x4433c8077197a)) (q (w 0x20140c980c112ae 0x205c4048497003e 0x1da40488d7b0162 0x2fa42178801034a) (w 0x1002066c3df01da 0x9ec1378c090282 0x43409a81370086 0x30407680cd007a))) (q (q (w 0x202424b801f0326 0x2446bd80b1102e 0x10bc40081a50ed2 0xcea066c3df17d2) (w 0xd6411c41378492 0x68c0a388008803 0x51e066878b07be 0x20040d08c2b0ed1)) (q (w 0x51c066878b0346 0xf7e1ac8562819b 0x14fc46d87170ad5 0x210a217c817101e) (w 0x67c3d6453f976a 0x161444345639032 0x1dcc6f187c28ad7 0xbf41c3458b8a9e)))) (q (q (q (w 0x20f441381490d82 0x20da1c3c8810f7a 0x124426141818302 0x16de11e806e8b6b) (w 0x16e601d80eb1049 0x31522ddc4651ba9 0x361c3c643938726 0x19410245c98f2e)) (q (w 0xe94264819b0a76 0x169424485c90322 0x1b0c394814101ee 0x25640958aaf18be) (w 0xd143cb841b121a 0x1e3412680c71366 0x26cc032ce47055a 0xc6c36e83450162))) (q (q (w 0x64c18085d3018e 0x9041268820840b 0x244c3ba453b955e 0x172636589411796) (w 0xec6d58ce11bc9 0x1b722e5c0c70326 0x119c29d45cf855a 0x4042e585cf0ba3)) (q (w 0x31c18d80eb0162 0x2c62488d27040a 0xeb21ebc1a307ad 0x1b7c6da883d1682) (w 0x151462888331636 0x1664015836308ce 0x81405888ff0836 0x12ac25484911a4e))))) (q (q (q (q (w 0xc040d18d688163 0x33421d6c0b1040b 0x2c40c9831919c2 0x2c60588b67075a) (w 0xeb63d6819d0ed5 0x15163de819d0ef5 0x440ee8ca31ab5 0x20ec0cf87ba83bb)) (q (w 0x174e14081388b9f 0xeda09bc5a5026d 0xd7c1e943b78782 0x117c06688ce86bf) (w 0x10b420984a687a7 0x200c405880d14b6 0x20441cc83691466 0x58422f83f907ea))) (q (q (w 0x7c5c183c502c6 0x29b41e98805102e 0x257c22f80cd11c6 0x69c23f43d392b2) (w 0x34622f4c1630182 0xb2460280b90ab6 0x1e2c56281550bba 0x17a45c180f5003e)) (q (w 0x94c28387ff062a 0x33440187c90076 0x2e6404816302c2 0x12440b18abb0d1d) (w 0x9440a582e481eb 0x18d40e3810703e6 0xdfc40780a90d3a 0x9045e68399003a)))) (q (q (q (w 0xae419a801f1022 0x200c3e4880b0576 0x257c24a849311c6 0x1a343ae867b12b2) (w 0x3d43ff881511b6 0x29b41e98a65102e 0x2024066845f0172 0xe240a2401d9002)) (q (w 0x200400e88f311be 0x238c40187c91016 0x3d43ff8815092a 0x29b41e98a65102e) (w 0x2024066845f0172 0x740d58324803b 0x2054536849102c6 0x2e4532881707a6))) (q (q (w 0x76066845f1012 0x58c06081a708f9 0x2e600e836106ba 0x186a07ac4fd1619) (w 0x176440b4145847e 0x2994408849107de 0x20146e88a6d11c6 0x7405c8a591012)) (q (w 0x4200ec45f019a 0x8fc04780b500ee 0x934347881c8173 0x333c2e541638492) (w 0x8418786dd0636 0xa4a0e3c1930642 0x14ac19681f1187a 0x19ec4ac89490866)))))) (q (q (q (q (q (w 0x21120f9c24d0eba 0x38845bd8497034a 0x8a40f88a1c84a3 0x3362149c24d031e) (w 0x170c13f81390316 0xb262f280ed17ae 0xc9608789650285 0x158a19ac1ad0ba5)) (q (w 0x51c3948e2d18b6 0x7c1f789590a9e 0x82a0a3c5491a0a 0x17c02e8cb90a6a) (w 0x24410d8147016a 0x334c42f87be80bf 0x236c38b80791476 0x17c11285df0456))) (q (q (w 0x2440f08b9f09e2 0x17942d285e709fa 0x15c4008405f8a92 0x17c6088c3f0262) (w 0x9d45eb827f05e6 0xa0409f80410656 0xcd4084818b021a 0x2442f385e5064a)) (q (w 0x17e0d682bf17d2 0x38c203cc9770021 0x29ea09fc5491a0a 0x12f4272845f04fe) (w 0x236c2a786e10326 0x2d8c66a8286828f 0xa240c981af0456 0x51c129830f0042)))) (q (q (q (w 0x2e2c0a3c4fd1a0a 0x38345b3845f018e 0x1b84682854f097a 0x153a143ca0511b6) (w 0x28140d58d050326 0x51c2f143258362 0x46c18582f304ea 0x31c00f8a05064a)) (q (w 0xb440c181b10356 0x51c2408582828f 0xc646d9414785a2 0x6bc16881470b82) (w 0x6c40c98a16828f 0xc960d78d2d0356 0x1ffc3c6841b0275 0xec64287ad1bae))) (q (q (w 0x7c0758147064a 0xc960d781ab018e 0x20245408de10f55 0x31c1878a16866b) (w 0xd860d881ab0326 0x19a41b480e30db1 0x38e0c38189067a 0x6ac0c98361142e)) (q (w 0x51c19281af0362 0xd840a38d2c86c3 0x341447b4147835e 0xc940a3858286c3) (w 0xc966968a16828f 0x145c11e8b0f0689 0x51c192858306c2 0x169c39f432596ce))))) (q (q (q (q (w 0xf4e6f9858286c3 0x34146968b1b1b9a 0x8ec6f844339b96 0x10cc1688a4f0686) (w 0x29b2192c325028e 0xf4c219c54f08e6 0xc961928d05028e 0x1b7a1e9c0210235)) (q (w 0x6746bf447d8836 0x120642e87b70eea 0x3fa0e5c1cb17d1 0x1eb440e8829075a) (w 0x117c57a43ad905e 0x93458d846b18be 0x1eac3d987bf0f8a 0x11ae063841b0b66))) (q (q (w 0x1edc3ba819d01fd 0x11ac441885d1112 0x343415f81cb075a 0xf4c00f8d05064a) (w 0x229207fc0c7028e 0x203c3ce83611b1a 0x31c20d84970dbe 0x119c5cb87748397)) (q (w 0x72c18b879708ea 0x9020e5c0c7003e 0x1e4c40283258202 0x7c0e5885d1a72) (w 0x371c19241cb818e 0x72c40b88890f4a 0x6d41e980c7003e 0x72e0a380ff018e)))) (q (q (q (w 0x2012192cde50b3d 0x1e8a1b0c0cd088a 0x11163cb87a5142a 0x1b2c2e48bcb1105) (w 0x111408089a30ce6 0xab4502832506c2 0x1f411d823d1a5a 0x72c5278d8d0ebe)) (q (w 0x51c07f81b507a6 0x29aa07fc0c7003e 0x9044448887056e 0x3fc2c141cb8202) (w 0x1e2c248806481ff 0x31c00f81b50d2e 0xc6c56386dd01d6 0x106c6968a9c80cb))) (q (q (w 0xb4424c814916ce 0x1e143cb878d01d2 0x19418c8c270686 0x3ac0a380c7003e) (w 0x40429d406581fe 0x2c453640e986c2 0xb4434b8d2d0922 0x19408c83190686)) (q (w 0x36ea032c0ff028e 0x1a5c11d85cb0922 0x31c6d58a4f0632 0x1a7c4b086e10232) (w 0x321420d81470182 0x3ac03280c7003e 0x333c3c682d101fe 0x3ac032803b17aa))))))) (q (q (q (q (q (q (w 0x20a2032c14701fe 0x1b7c58d88271a0e 0x1a5c13d8a210922 0x207466782d304ee) (w 0x3fe02488210836 0x4ac39486d300a1 0x2c6c1ff89590eba 0x29aa028c49707f2)) (q (w 0x20bc169882d1442 0xab43c68ccf01fe 0x4ac535803881ff 0x4201cc24114da) (w 0x300450181479af6 0x1d6c29f822b0122 0x414490431b971a 0x268c24483258206))) (q (q (w 0x1a3420d866d129a 0x1f0c452831b1126 0x25ac3ef824d0ac2 0xe4232846308c2) (w 0xec36f8be900ca 0x119453540398836 0xec03280391086 0x12415682c505a6)) (q (w 0x52c08280328073 0x2abc23184610da6 0xec58d875d0256 0x1222019c24d0836) (w 0x4142d48bcd15fa 0x317c4af86d30296 0x25643ae812b155e 0x1194126841b0076)))) (q (q (q (w 0x1f8415682d31166 0x125c01c431b912a 0xf4e16288170073 0x76411481f1060d) (w 0x16c0a8818d0022 0x9dc13c817d02f2 0x34140d38491055a 0xf4c01c8be90636)) (q (w 0x11c471040398092 0x2a3407b81410326 0x20dc01d8aaf0d76 0x20dc444824d05fe) (w 0xab403280391012 0x254201cc2c517d2 0xb4c434405b8e4a 0x21ac4fd82ff00b6))) (q (q (w 0xe442e8833100a 0xe60248065058a 0x1e3c3d282ff1519 0xab403280390602) (w 0x312a01cc0ff0076 0x145c0378a8906d2 0x37445a7816e80b7 0x8ac106805b0f3e)) (q (w 0x2a344d886e105f2 0x1e443c3879911b6 0xab4180878f0f2e 0x20fa02dc03b0092) (w 0x1f3440088370066 0x1ca434683730662 0xce01d895911b6 0x3fc03282d300b5))))) (q (q (q (q (w 0x2db44b5405b8072 0xec4ac85311292 0xe5c0d38b2b01ee 0x2e040e483651692) (w 0xda427b84f515ca 0x9ec1228d070ae6 0xab416282770d2e 0x221c2328d4e82df)) (q (w 0x25ac1b0417d9106 0x5f409582db060e 0x12440d680910066 0xb1413b8697048e) (w 0x8ac5f4803b055a 0x1b62019c06502de 0xdda0b7c2230a66 0x148c572417d887e))) (q (q (w 0x5441128b490a66 0x77408480db031a 0x2fa40cd816f03b2 0x36c1058c8a82df) (w 0x66e5f4800f0212 0x7760c68d6b1871 0xa4240847d070d 0x18e40c88193034e)) (q (w 0x124032820b0442 0x892014cbe90076 0x77424880291946 0xe1c0b4402997d2) (w 0x1204706841b0dbe 0x82c4e7805d02ea 0x63c0c3812d044a 0x29040cd81dd0052)))) (q (q (q (w 0x12440be816f00de 0x9ec137824504f2 0xcc16282770d2e 0x124156806517d2) (w 0x165c5b440298076 0xc043c78d2d0f46 0xab4032805b0052 0xa601c80ff0076)) (q (w 0x31ba019c4651289 0x35ec701804300ee 0x2caa02dcbe90122 0x16c0c581711182) (w 0x2fa4048827704f2 0x387c6af86a50082 0x19424880330326 0xb4c02488690d2e))) (q (q (w 0x3fc01c80290f26 0x124434b8d048053 0x117c7068af68073 0x13ec24080251656) (w 0x262c0ec8be11822 0x6340ff83690072 0x5040c181550316 0xb4c4ec8129003e)) (q (w 0x333c5f48065058a 0x25a417689b48083 0x2ba4010843280b7 0x2a7422f8d2d058e) (w 0x5040c181550072 0x1e5420d827b13b2 0xa402083010f2e 0x2e7c696402980ca)))))) (q (q (q (q (q (w 0x1443cf8a6508be 0x1e5c27181650f4a 0xe63ca87990f22 0x1e12020c5c11b65) (w 0xbcc347814117fa 0x2b5c1908b3080a3 0x1a2c34a879d0f16 0x307c07b86ed075e)) (q (w 0x1be20d88d10982 0x14403784911575 0x1e5c20d80411a5a 0x1e3c3c980390f2a) (w 0xa416c80650602 0x1e3c3c980390626 0xb6401480650602 0xc8400e8bd68073))) (q (q (w 0x130437088db0a92 0x236c5ca85488083 0x171c45640518922 0x1be1f78ae3133e) (w 0x1b8449584c5172a 0x104248849700a2 0x2fa40df806509c6 0x28cc07e83688083)) (q (w 0x220a028cb9f0a2e 0x3f65f480510082 0x3f402080a11ba1 0x1065f481bf00ca) (w 0x17e0d682c900bd 0x220c3ba823711f9 0x211207ec0a1106e 0x8dc1248da10d1e)))) (q (q (q (w 0xffc47e854f18be 0x4a62e0854881ff 0x4b62e083ff133d 0x3fc2a785c116f5) (w 0x3f420d85a5025a 0x4a400f84fd140a 0x117c2f285e700be 0x6fc03284e30082)) (q (w 0x21aa020cbe900a2 0x2a6c12983ff0b82 0x179422f88e281ff 0x21741298a9b01fe) (w 0x94c532886a81ff 0x155c34d412990ba 0x2e0c09483131a06 0x3fc3b8805f08be))) (q (q (w 0x1065f480510082 0x94c18985970c05 0x1442d288de80a3 0x31744348465063e) (w 0x14600f806504a6 0x4d409c83a108f5 0x17144d581830316 0x316207fc2750502)) (q (w 0x180c34782830896 0x3c423d41298626 0x2292096c135027a 0x1ef441e880f0a9a) (w 0x120420d86df114e 0x9409681a71a0a 0x76422384fb1822 0xda400f8095021a))))) (q (q (q (q (w 0x2fa40df80650a92 0x10c6c28098825b 0x36c10d822106ee 0x424073825f16b6) (w 0x4b4098801102b6 0x6fc02080510832 0x16b204cc36917d2 0x97c00881d90b02)) (q (w 0xc4c07f86010252 0x2fa402084190132 0x764482409986d2 0x2d6c0c6815b0022) (w 0x2fa420c809903fe 0x76448283688133 0x2d6a06dc09517c2 0x2fa40ff801102b6))) (q (q (w 0x2814010877281ff 0x2fa4048818905ce 0x55c6824129803e 0x35ec021898d11ee) (w 0x440ad81090252 0x1064020809901b6 0x1e2020cbe9037e 0x2660c98be90832)) (q (w 0x328c7068311186d 0x76404c80910442 0x4fa04ccbe900ca 0xa04078845f18b2) (w 0x4d409e815505d6 0x4c411480250322 0x26433884fb09e6 0x2fa40df806506d2)))) (q (q (q (w 0x91a012c0410326 0x19448282230122 0x2665f4802503fe 0x9404c81d901fd) (w 0x3832012cbe90832 0x2660ff8d1d00fa 0xa0c12f8ca31b7d 0x55459a80ed0622)) (q (w 0x4206dc19317d2 0x24411f89770b5a 0x2641b480db1c1a 0x10640208193004a) (w 0xa4032803917d2 0x1060738010804b 0x179c5cf84fd01f9 0x1dcc471888708be))) (q (q (w 0x2663ba83fb1c42 0x7c414d8bad0a55 0x9346088d1d0392 0x36e4ac89490122) (w 0x1dcc22f805f110d 0xa4a073c85d1ba2 0xa6c4d181c9065a 0x7cc0a0804301ee)) (q (w 0x36c4418e2b01ce 0x6b404889591292 0x19441b804919ca 0x20240128821049a) (w 0x4640148be9037e 0x6fc672885d0132 0x124032802917d2 0xa1a04cc119004a)))))))) (q (q (q (q (q (w 0x33940248b9f1552 0x1940148be9037e 0x2882073c119004a 0x117c23280e70b0a) (w 0x33943ae8a170da6 0x1940148be9037e 0x9402480990836 0x39e0d381930232)) (q (w 0xb8c12682fd1001 0x365436d862105ca 0x2e7c48540f18292 0x117c23182af030a) (w 0x23142a7858b0e2e 0x236c50b866b1362 0x1eac58080fd89c6 0x12467287af0f4e))) (q (q (w 0x2e7c12340ff8456 0x4b60ec80108253 0x12407f84990b65 0xa45f481bf19ca) (w 0x383404c8119004a 0xe4c02240ff80ca 0x328c0728139026a 0x2fa404a818f043e)) (q (w 0x4fe487829a8263 0x7644ab819101ee 0x3fc09882290392 0x2fa40df8ce5049a) (w 0x46401280650052 0x25ac1f940ff81ce 0x3dc0948157819a 0x8a40ec89570322)))) (q (q (q (w 0x9402480650262 0xfec00e80e70132 0x2fa40df8769100a 0x1eaa0b7c1190052) (w 0x1da41fd816f12a6 0x19407f88051002 0x4640148be9037e 0x3f207fc22b0132)) (q (w 0x1ffc3e5822b19ca 0x1dac0d2881d07f6 0x4a451040fd9032 0x69402488d108be) (w 0x20ba094c8190ed6 0x4a42488497178e 0x440a9819101ee 0x4c41148d7b03b2))) (q (q (w 0x6fc02480ff01fa 0x94032802917d2 0x3fe07380990232 0x91a094c5790021) (w 0x125c4178a110aa6 0x4c6005820b0922 0x5040988acf0915 0x35ec094810d0322)) (q (w 0x1dac07e83fb034a 0x6fc0328819103a 0x12404c841b0052 0x86c0738119004a) (w 0x3f65f480ff043a 0x1642098c0ed0271 0x1b343968bcd17b6 0x7412682e50c42))))) (w 0xb7c41b08be 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136904970133618),(1,100949475320866992872972302),(4,8389353535),(10,8296332496021207130562548075782162),(12,1085473625619161241),(14,119309226369078),(15,1491030),(16,102816552321087),(17,83567246057496),(18,127006143307800),(19,12550856879),(20,127006009090072),(21,12885426239),(22,1135044010999431201),(23,17115838912022541232059544359347077126),(24,5030619483952530601935874364063858),(25,544986138285662240),(26,1425470),(27,5756068766866324717600),(28,1040434328461271064),(29,516155),(32,84122639876230),(33,693638465322098830),(36,1523798),(37,76171182126824896995754048),(39,100059249319959),(40,74961924054142256239198240),(42,1116978477548396571),(43,1139543209426755758),(44,127005338452103),(45,69822365989283351690920078),(47,1121515066820337809),(48,563009333223759931),(49,96768768655499),(50,15503728755),(52,129207784136843),(53,129758144512204),(55,76171513902468457390981201),(57,1630431714076123171),(60,6899802943629921697926),(62,129205167055005),(65,13393331551860762992666),(66,12618117938602933084182),(68,2809918),(69,1139543212647907389),(71,62870636662092568835793031),(75,132504104591505),(76,127003861606490),(77,1139547610694869106),(78,139103389016178),(80,105565330817087),(81,8671010148973494280327),(83,1058449279075877039),(84,14315123812294747291714),(85,1585317102519705677),(86,1932092624492707862),(87,53198639705774138227523718),(88,1139532211961094177),(89,277330306792439746886575341625),(91,720662262109552774),(92,4888575750432803563758522981294222),(93,34759975017706602023329818),(96,100066296062006),(98,626464155262985138447147335705),(99,1581239),(102,12214255649),(103,102814874525843),(106,409871550918410269),(108,116010826260627),(109,596739995343772621286876340279),(110,1121528813870047346),(113,5030609566527503263400946090008639),(115,1040420034877456499),(116,4868238873581383003176783554478105),(117,16980123835),(119,136903694753906),(120,475423985453539500791936925725),(121,124258908258418),(122,13577853045690468229200),(124,9335169526511208890573),(126,8523192983310161567802),(127,8523192992656614621299),(133,12282175635),(136,100617059246215),(141,16912957503),(143,12618117929805699014681),(146,3357667744022092029963),(148,69821923213377438726799475),(149,4243165518152533000218),(150,1040427732398391434),(151,842273747377414207),(152,7969822190145430036630),(153,138554572808366),(155,115456573587507),(157,3394592767813806694425),(159,279253416822489110),(161,1121496924475826326),(162,9187564043224904753297),(163,707149263667282054),(167,134698496884850),(171,614073269853502094330827292694),(172,4868228962203051000725886990549017),(177,9334759629665683824691),(178,138548666163224),(179,8523238035801391882410),(180,5132046387551684021073743702614070),(181,13208386729564038815782),(182,6862977013326143496327),(183,38385860111833787207132864945158701082),(184,66800826086393288456257672),(185,1058470167649075334),(189,8855256894083166822423),(191,15503646784),(192,864776894657552411),(202,129208119910575),(218,12953297049),(219,14832787611),(220,15168135282),(223,1040432681274695833),(224,203417369329699),(226,1085473625417834649),(227,819741448072519713),(229,623996737443795267111312875545),(230,1139516821147492504),(232,1324087979945549830),(233,1324114368224616454),(241,1098999817731268722),(243,7302553858654636807934968194465862),(244,1040432681274704047),(246,121510330515570),(249,3549773290369215042094627522093082),(250,13355924648406880313355),(251,9298244509318241591471),(252,3948013103325702045758),(253,12765664862997775466522),(257,7708108006276379231926934898696224),(258,105563586494497),(260,8633923006042635354226),(262,1585317101915709472),(263,1139531664554434669),(264,2454441464708519506704899988873250),(266,139102986444957),(267,139104932520041),(268,66496823744058005491163275),(278,3984978655114472964138),(279,103372307846721725492936726),(280,40047760311268920864869765440511238286),(281,32342566113845914806902846),(282,22016489064312358959419517355579918961594124607630),(284,134155587002482),(288,4243161012903638188054),(290,16980476089),(293,121509525299357),(295,31133086873890274567962641),(296,1135012668878069793),(297,639039),(298,8671010152272834715711),(299,1751962931102638098),(301,127553550098519),(302,12282388594),(304,12550824050),(305,76171477301775316633043058),(306,842273745968218226),(307,102816619585650),(308,2580813044273250942387868984574817165252565617584174735383),(309,139104932823256),(310,837769598262763635),(324,136902151200944),(326,4665206776114060220146751226658822),(327,1139547611030438081),(328,129758144512075),(329,433329189742831761631763456055),(331,9187564043223495475352),(334,8671010148973494411327),(335,1139542662825123954),(337,1932160244524965910),(340,1139547609016713330),(346,5111474264009975627830185374777369),(350,1670868451063119914),(351,106113610752145),(352,74962034432809445953617934),(353,1540278906014588953),(357,828762948495360138),(367,1414163272303001642),(368,430849983789983415449053290528),(372,1058472917770231922),(378,58035154640940006470066199),(379,27808651550416138680926233),(384,105563317084184),(385,8356949506672030891834229574074393),(386,6752296552182018359434),(388,33853797224871843596697634),(390,103366643499142),(391,138550948839487),(399,623996737665277793736596062240),(400,12885418039),(401,3357703778866424946714),(402,16617195862012337906097615702759587863),(403,16443170982),(405,16712114290),(407,16980549746),(410,55011880694578964448329760),(412,134155586650226),(413,134154512908402),(414,71032915140390865480040511),(420,134155586928754),(428,129208120270962),(429,1121530463808970936),(431,1058473471284781170),(432,1080963972033134646),(436,15705333875),(437,139104933027954),(440,12322888955985366491143),(441,24831221861),(442,117112149532786),(444,134704335839346),(446,15436898419),(448,106115422748829),(449,842273746773524594),(450,136903292018802),(453,129208120131698),(455,1085494517279613073),(456,1058473471284658290),(458,127008761258150),(460,1139543212648243404),(461,136903694671986),(462,100067236323391),(463,1121530462466408600),(465,128102769434758),(469,12685074598),(470,76171181910632320853327930),(472,124259378307186),(474,6899906540167461298326),(475,454634856505789181738788928763192777687106),(476,136905574072434),(479,1630361895557537869),(480,1504253408134668358),(481,71031291808897980530016319),(483,124257230536818),(484,1139543211641471164),(485,34760417753075723381891134),(486,9335119983613819355194),(487,126941195970631135958482956),(488,1135039063265132753),(490,129207784546474),(491,103370241644737436779225110),(493,842274297670066290),(494,53198639723788536736989320),(495,76171182131349937167130738),(496,1098993770350174322),(500,1139547610493157490),(507,34759975013199154105229334),(512,1099007517198622834),(513,15168323698),(515,579425458482892567591250247694),(516,139103389048946),(517,1139547609419415666),(518,7121289990348647784615),(522,69822365957758153963716671),(523,136904365760626),(524,12550791307),(528,124256760512626),(529,481939041164967978),(530,846853145309220565352855535686),(531,134155586707570),(532,15168151666),(534,103367400792108542938767439),(535,623992508675402921122814410800),(536,1139542662825082994),(537,1080947479627153440),(538,48383880814624),(539,1585333595462557769),(541,103371643597288691664085014),(542,7859263322892843270280),(544,129208119943282),(545,124257364795506),(548,103366643630194),(550,1121528813870317682),(554,136903359094898),(558,842273747041992818),(566,1139547610493419634),(567,465522895143708307142464802077541291606022),(569,131951596609617),(575,16644776088),(576,702640712881750078),(578,9298280541963685781680),(579,460559638038449812276249026592),(589,136904768495730),(591,14094409842),(592,103916399681686),(593,102816619372694),(595,2515266406971510306941989988876316),(598,13651644583309428244530),(600,139104932954328),(601,34760011924706101771714630),(605,6936818045460558168178),(607,139102986444914),(611,139102986150002),(614,16711958642),(615,194621209362531),(616,194621209395299),(617,522480783928574002),(619,9335043412525758087282),(620,1058472918307430514),(623,562985691509047338),(624,1338782651207947678458896334315526),(626,136902151209120),(628,36574249204354885276139549),(633,127008760971415),(642,1058472916428152946),(643,138550679429174),(644,1711436585662898236),(645,1053969318680060019),(646,11678122065),(647,1139547609688113266),(648,132498466873425),(649,12886393006),(650,100616455217266),(652,9298023752660876247072),(656,9298276038364058402992),(659,842273747377676439),(661,517946396431958042),(662,139104060145778),(667,309519768837001462063827255318),(668,136903694426226),(671,1116998270368808993),(673,100615582826610),(674,1053928084376207393),(676,138551351492671),(677,138554169442367),(679,50582904094752),(680,5030513005692433016841696249905212),(687,1135039063265132748),(689,864793393505976353),(690,1058472368484507787),(691,6973711533054328791094),(692,9150404801458388541468),(693,12766263877484558303291),(698,1053969317538873459),(699,13355924648408021327914),(701,1040432130981716083),(703,4243237584543737692202),(705,2064558),(708,4746653355891892928799458470846522),(709,9150287669935932424224),(710,34759975013199155648790553),(713,4868228962204415974221148137726014),(714,13651113095329869389874),(715,121501940957216),(716,10201079841),(717,6862891405344495845408),(718,4169360520861243195424),(719,8855274873293948534816),(720,111829881547431942942285874),(721,4243030392569445408790),(725,4868253728863219608412470685163542),(727,100954161428919291143045174),(728,1675407238955417684),(730,193528878202912),(731,9335137998012799221935),(732,1139537162514776127),(733,4464621029226292166712),(734,414381199000584218),(735,199027308986435),(742,106394770402078996147396640),(743,1035933477881298977),(744,460548454441488105643622735894),(749,1135033558256771143),(751,1135039063265132714),(763,66800678634040638034854036),(772,3539006),(773,14351864145614343323654),(775,14499438098204019736582),(776,430849077095623209724456206364),(781,1121528813870227632),(782,3481969),(783,1035929081647349934),(784,3547451),(785,1121523866068074647),(786,1769969632091111458),(787,3186959),(795,3350807),(796,693638465322098827),(797,3547417),(800,87971266215951),(804,102816686727334),(809,3186983),(811,59485042142221567771490253207658119174),(812,3350823),(819,1540297598853333062),(820,69822365953250156289835071),(821,544971292731113504),(826,3547447),(827,13356212883732445225039),(828,990878239617589387),(829,3416379),(833,14499591248083033849922),(835,126034501605920164077453324),(836,3187043),(837,102816686727318),(840,4888645085047202400040100240490528),(842,3547457),(843,16980345017),(845,1139547611030438076),(846,14942313105852063088706),(847,1540278906819895321),(849,15052993570294320398402),(850,139103053611165),(851,3800425643785434152982),(853,842274297670328455),(858,4169360520860974448654),(862,3514703),(863,3187027),(864,11806208973589243494429),(865,3514715),(867,1630433372470599754),(869,3514711),(871,8634112156672665083962),(872,136128068501605072126751667837006543773702),(873,3416411),(876,1117024664487215270),(878,139101174431901),(879,3948017612972844769342),(885,12322934004626561294410),(892,1121528814205984976),(897,12323560080301177667598),(899,3416427),(903,4243030392569445408806),(913,864791193677455376),(915,3416435),(916,3449203),(926,22951780374),(930,34088149114895),(932,684626314170916880),(934,103367400792108542871592982),(937,1080959577744744497),(938,1058470169796796554),(939,102816082608267),(942,3407934),(953,544983389036855328),(955,1035927981665894553),(1000,8486344547653704138899),(1005,72539681625894416395108392),(1027,31133086873890826404233238),(1114,13873068541700488462426),(1115,139104396075228),(1116,1504264403250921542),(1117,12323542065895017365574),(1118,34155954829757058545614870),(1119,56219515188052594310389774),(1121,3383655),(1125,1040432681274720431),(1128,34760011924706101771370518),(1131,4464634531778367258656),(1133,3383358),(1135,544999332492329016),(1137,48383880839200),(1138,36573843430029008950460454),(1140,2332742054721546701964535277076506),(1141,247613398103517356856353030178),(1143,3481959),(1144,4243233078742872473638),(1145,544992735422562360),(1146,11806208971389213605905),(1148,2028466291749516073564784185065478),(1155,344402311548263275997368441055444105166870),(1157,131951865233501),(1158,3506238),(1160,18136064257745605194104854),(1163,102266258858047),(1167,1139543212648317149),(1168,2028466290842674116885172300431366),(1169,2028466291749516060052333485178886),(1171,109962371203209),(1173,1585329197147611168),(1176,1121528814205984944),(1180,129205167055002),(1182,1544801199621603384),(1183,13023964301730452537376),(1184,3514721),(1187,3481935),(1188,3449143),(1189,544986138285834302),(1194,86322065850502),(1195,10537361542),(1196,3440702),(1198,72541304957388949941387292),(1199,3449175),(1200,3383639),(1204,1040432131183337622),(1205,136351656386614),(1206,2892119),(1208,16617114724944771795730637837180223498),(1209,2810177),(1210,842269899086766219),(1211,842261101517365390),(1212,12987642818566344540192),(1213,14315123807345938333762),(1217,103366643826827),(1218,27808540770861508565794848),(1219,842269349062525062),(1220,9150422813657874776121),(1221,12550627462),(1223,4464634531777159290905),(1224,1085473625686343855),(1225,13577366650333239771215),(1226,3383631),(1228,391856603189739542),(1229,1544785255830536266),(1233,11437499272096421175318),(1236,2941271),(1237,139100771729562),(1240,292768064398032928),(1242,1040432130981970062),(1244,1135009371148263485),(1249,1117025214578606256),(1251,102816686727315),(1252,132505715417264),(1253,614090803521092542702476001312),(1254,1523886),(1257,132502963200105),(1258,9150665990447110275104),(1260,12550873242),(1261,13355929156955920883791),(1265,13872496542212319518776),(1266,1585333594590093344),(1267,108205650081569638345097286),(1268,6973621448971180490896),(1269,55616491349509745386061958),(1270,12282159242),(1271,9298275989425320607776),(1272,13651153631026661179442),(1273,8633913992245169733770),(1275,8854842527730861850656),(1276,1085473625417687185),(1277,16912195662),(1278,36574175471417386913234969),(1280,8458391268877788209022059355234330),(1282,16107307089),(1283,13651108582383788974135),(1284,11843088949288446083094),(1285,139102986403957),(1286,139100838338653),(1287,3481963),(1288,16980476124),(1289,8633913992245169840270),(1290,4612231004015917924414),(1291,702640712613085216),(1295,12987642871347265273888),(1296,136351924822074),(1297,886441541578812005919631360070),(1304,79170877661263),(1307,3449191),(1308,7084252354570109820987),(1311,16712007896),(1312,1053944579198673062),(1315,7084369463005371957271),(1317,75264635322574957228515506),(1318,1085495068377948360),(1325,846820506821127387566534443087),(1326,14564253830),(1328,1116992773347090489),(1329,3473470),(1330,562999987106463776),(1333,4612231017210124419128),(1334,50583440965664),(1336,414381199000682558),(1337,562999986703908926),(1339,131954280898624),(1340,127007620407462),(1342,837758051913515024),(1344,100063276326966),(1345,139104932995265),(1347,62871485144761566481203340),(1348,1121528813870252208),(1349,3247018814125625311254),(1350,292768064666533920),(1351,132502963167313),(1355,7969682573058819367047),(1358,3394610785512663023642),(1363,32438948806682),(1364,139104932790425),(1366,2744382),(1367,279253966913945622),(1368,3246987288378746650656),(1370,414379548592291865),(1372,1585333595462172697),(1373,16980345011),(1374,1121530462130856089),(1375,1032479775976032704315389599826),(1378,105565331505215),(1381,12654745687981574897686),(1384,307044495029306091031447011394),(1385,3394597274164025098262),(1387,1116998272919207993),(1389,34155954829757059821068320),(1390,111230362855973273595412528),(1399,3394597274163891191830),(1400,100617260572822),(1404,93695994050526330417889302),(1408,85771571306524),(1410,65288156192370657376477319),(1412,284758853980834210783664201807),(1415,16712007869),(1418,35737819283481),(1419,13208337187768711700559),(1421,508957341333971006),(1422,1058448728716075162),(1423,11678187609),(1430,11806208975238779568153),(1431,14905419598461042745378),(1438,1085495067505336465),(1440,132505379938449),(1441,544986136607719449),(1442,864776895597092923),(1443,103375480398456633684475911),(1446,931043344219167655751412547668),(1451,1751929944545746950),(1453,12550750362),(1454,12618036865563303231567),(1456,213862662848611),(1460,626464155262989642046774902816),(1461,508957340729851936),(1462,11437499272096421175334),(1463,864774697379110967),(1464,1139544862318362829),(1465,12282282134),(1466,15503646855),(1467,136905573728345),(1468,136905572950073),(1469,138548129538064),(1470,85767141941275),(1473,136903761952921),(1474,1121502421899804825),(1475,136905372664009),(1479,206716307021912),(1480,139104932921527),(1481,139104597278907),(1483,396360202078855185),(1485,136905372786904),(1487,1121528813870317752),(1489,136905573990583),(1490,12550856861),(1491,128107668988056),(1493,139100771770507),(1495,702628066148712473),(1496,117570471157442691406618630),(1499,4169450606598625550368),(1502,792352656434416184639904743456),(1505,36574175403855696391241760),(1506,6789122481387425939592),(1508,4169432583401338306577),(1509,12618090910408166268950),(1510,12618090910408166268998),(1511,100954161428869262558674958),(1513,74959857870169621215584289),(1514,139101174431904),(1516,139104932823228),(1518,139104932954300),(1520,9150666051479267565703),(1522,32989308600346),(1524,1425561),(1525,8633913992795529732231),(1527,129205167079563),(1529,1035933479626129471),(1530,37781330205425513064038426),(1536,1040428282691068039),(1537,1085463728873414798),(1540,14564352146),(1541,8486322025257252274310),(1543,126456722677824),(1544,1085463728604979342),(1548,14564352151),(1549,136128068501602596246709990553058151620614),(1551,3394610785512663367712),(1552,27506309415048039130251290),(1554,129207784259722),(1555,139101174235289),(1560,299615645461891774238419107865),(1574,1040432681274695830),(1576,105563317551137),(1577,6272586602631016144947),(1581,111829918476942290041921591),(1582,1116998272918601785),(1583,522480784197009458),(1588,1878064273109434418),(1589,100065759912075),(1590,101167352037514),(1592,10268893322),(1594,13577312602188029493265),(1599,100617059221639),(1602,102266795933759),(1604,13208332681419566997542),(1611,1135039612953886896),(1614,1932092074401251350),(1616,14295900304),(1617,11745247375),(1619,4280162589091381624882),(1622,74962293209700666021634215),(1624,16443203767),(1629,105560029061184),(1630,14832787602),(1636,1085496715766096047),(1638,70727916529743920173146144),(1639,12416393279),(1642,131951596798041),(1644,623985859804967667872587481233),(1646,26599578134329822517215302),(1650,105565600006207),(1653,837755298839748666),(1655,1035927981665935530),(1659,12322906976431257542670),(1661,1053947878135644223),(1663,96768768688143),(1666,16912711773),(1667,1139544862318485692),(1668,12765628834750780792858),(1671,707149264204210315),(1672,842274297670393994),(1673,1058470170803527855),(1678,132502896590993),(1683,704545),(1685,12349530259),(1686,16644243545),(1687,34760233285634986286137366),(1688,12617998483),(1692,10201276494),(1694,128653061865561),(1699,127555698098265),(1700,134705946517679),(1704,7969822190145430036616),(1707,14564303000),(1711,105563585888289),(1719,1058470169058599051),(1720,792729752423284875),(1724,13577312602188029632529),(1725,86321931640974),(1728,132504104624303),(1731,111829881506892948957519927),(1732,129204361453607),(1734,16711688349),(1739,138554169442397),(1740,9002857885867223261337),(1741,1585335794418778144),(1744,105563586011200),(1748,12953542809),(1749,100067236380735),(1753,9335174031757284933784),(1756,1116994972370542650),(1758,139104932790455),(1762,1035911484024758359),(1763,138548666663001),(1768,508955141706596384),(1771,102265051127866),(1773,102264782659642),(1774,85772108242972),(1775,1040432681274458250),(1776,3357703783266283421725),(1778,837753103238774817),(1781,103371643597287042329468950),(1782,1035913683047768091),(1783,864793393237540897),(1785,132504104591520),(1791,105563317993505),(1793,56825306493165181198278796),(1798,105563586428961),(1803,17115838850115866569862451978368598026),(1806,842261101785850001),(1807,105562780581921),(1808,105562780680225),(1809,1053921484755968033),(1810,702645110793838625),(1811,1053947876122378273),(1813,16106864721),(1814,105563585986593),(1816,8855301932277121613886),(1823,1085473625686270105),(1830,136903694672038),(1831,1121528813870047398),(1839,6899911046515867697290),(1840,5903665253401217843338),(1843,7084346957653296545808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e4065813102bd 0x6440a0806702de 0x940248029037e 0x86c0f880990232) (w 0x4a2098cbe9043a 0x3f40988109021a 0x39c5f480ff0436 0x5dc125804481fb)) (q (w 0x1740768d5102ea 0x39c08c80290022 0x116086818b0212 0x745e5824d1595) (w 0x93409f40ff88be 0x106c67280f10f56 0x16946cc40f183e2 0x1c9c16f859505f2))) (q (q (w 0x93414d866f0cf6 0xfbc05c413183e2 0x4c44b5815706c2 0x3fc078804500be) (w 0x264024806519ca 0x94136818701ee 0x72408c8029037e 0x4240c7810d0252)) (q (w 0x2aa4417404597d2 0xebc22f8a2114e6 0x4410088270482 0x4240868045103a) (w 0x2fa40df8ce501ee 0x26420d80650052 0x11608c80250092 0x3f40d6803d0279)))) (q (q (q (w 0x2fa404a81d9044e 0x102078c1190052 0x39c07e81391ae2 0x3c408c802917d2) (w 0x32c0084129808a 0x244021813900ce 0x2fa40788129035a 0x32e02281190052)) (q (w 0x14ac2b18dd71539 0x504033801102a2 0x13e2078c1f10836 0x24411081350746) (w 0x2fa40d38d7b01ca 0x33942b1859a81cb 0x4c604880428253 0x4c46728e0d142d))) (q (q (w 0x32c22f801d01e2 0xa40df80490132 0x1140328119004a 0x394008413d97d2) (w 0x39c07e813d1ae2 0x19452e80f10262 0x11404c80250092 0x6fc065801d08be)) (q (w 0x32e08c802917d2 0x6b401e8bc502d9 0x2540ec822701fa 0xa45f480450196) (w 0x2552022c119004a 0x28043d540cb9af6 0x124467584991a0a 0x32c072c75d0256))))) (q (q (q (q (w 0x10e67280430282 0x314c5be8b451221 0x392065c81d100a 0x15a42d140e599ca) (w 0x17c0a481810f56 0x375c5b540e781fe 0x39407388290ac6 0x32e065804919ca)) (q (w 0x29c2072c45f0481 0x1b40bb83a50922 0x3946a880a50022 0x8940d680490836) (w 0x62c06580ed17d2 0x8fc02180f70212 0x8a411281c901fa 0x19401481bf19ca))) (q (q (w 0x46401280490132 0x965f4804500b2 0x33946f0895d0f65 0x11ec30d83628087) (w 0x63c02089ea80db 0x9404980910312 0x2fa4014804500b2 0x126421940258232)) (q (w 0x106c67280431bba 0x376c2cf4029803e 0x2dbc08085d08083 0x10401488090f2e) (w 0x2cb2014cce5003e 0x93408082fd1412 0x20dc3cb8b6f0f6e 0x2c042c640439012)))) (q (q (q (w 0x106c6f087850f56 0x10e00f8dff0086 0x7c696851704b5 0x1dac1fd8486808b) (w 0x114021881d0ffe 0x7c6ff8ce50052 0x846ff8a168087 0x10c01c84670376)) (q (w 0x10e0128065003e 0x26c427e82ad1a8d 0x236c38b82371af2 0x2c7c0eb8e4c8133) (w 0x7a42c140a59a5a 0xaaa065cdbd058e 0x7a4031826f13da 0x9a417b406383ae))) (q (q (w 0x1264274841b0dca 0x1f1c3f884c507ee 0x1e243d487fb0fde 0x94c012806307f6) (w 0x394031876681cb 0x10c0528dff0196 0xd2072c065004a 0x39402180e780c6)) (q (w 0x39403187ec81cb 0x18c28640438086 0xaec50688d681cb 0x1fbc3fd8611062a) (w 0x18c48b87890b06 0x39c0bf8161004a 0x1940128dff01ca 0x10c01280a50196)))))) (q (q (q (q (q (w 0x6240c384148087 0x238a052cce50042 0x37fc51f8517140a 0x19402180a5004a) (w 0x335404c878e8197 0x11469c874908ce 0x238a022c01f1bfe 0x241a04cc76107f6)) (q (w 0x1e0c46880e58922 0x1db420d8a650202 0x2e5c3ba87810ed2 0x26656b801f0132) (w 0x40401980e5063d 0x144434881d0836 0x21744198793100a 0x1140658ad70132))) (q (q (w 0x29400f80251bfe 0x10c28980650086 0x2a24502403380ca 0xc84471404387de) (w 0x1946ff801d008b 0xcc23f804308be 0x32840364043804a 0x2f22028c9c91512)) (q (w 0x160c3b387f7042e 0x5fc02880630ea6 0x117c0328dff0086 0xce012803308fe) (w 0x117c6968b9b048d 0x10e019802500ca 0x37fc42d8dd110e9 0x1460328043004a)))) (q (q (q (w 0xcda031cdff1ba1 0x1b634a8c4d055a 0xfdc37680f702f6 0x220c3cf883f098a) (w 0x3dc03688048133 0x13141fb80450dda 0x18c42e88330f26 0x37fc50280510132)) (q (w 0xcc1158065004a 0x15d2022c043006a 0xaec18f8d0716ea 0x393c1d5832710d2) (w 0x1e4c032883303ae 0x25cc19b4051804a 0x14440282b10d3e 0x217441987930836))) (q (q (w 0x8ac03280251bfe 0xcc01a80450086 0xac453287a480a3 0xd6c00e8b6f0b82) (w 0x26c41568ad7173e 0x291c1fd83f680c7 0x18c41b878f0eda 0x15ec63640639bfe)) (q (w 0xab44d8406d83ae 0x144031817f00da 0x8ac03280251bfe 0xcc01a80450086) (w 0x25a44c189ec8087 0x1240eb82590756 0x10e01a8043003e 0x90c022c1950a15))))) (q (q (q (q (w 0x91a028c0650066 0xa74334822902d2 0x2840608189030e 0x1442898ce50a92) (w 0x19401980430642 0xc4c34d80e28067 0x29419e81a9047e 0xc8467285490182)) (q (w 0xcc048802500ca 0x14605180108087 0xda434d8be10021 0x10641898d3100a2) (w 0x1e32028c033047e 0x3a40e4894916da 0xd841b486d912b2 0xa2031c01f1a5a))) (q (q (w 0xa2036c1930352 0xfc0b84029840a 0x14cc50886a514f2 0x440ec805917c2) (w 0x54c0488ad700c6 0xcc11f802902a2 0x16201fc065004a 0x1a9204cc0110a66)) (q (w 0x264612821b072a 0x1a6c2e08bd90c02 0xc740a98151007e 0x14403681910052) (w 0x244021802500ca 0x13ea01fc033047e 0x157c10d807b150e 0x14611f85df07a2)))) (q (q (q (w 0x2fd2020cdef0081 0x14ac4008817019a 0x194008805903e2 0x5540a981510082) (w 0x1940d481910282 0x8ac0218091004a 0x16601f8033047e 0x814036cd050865)) (q (w 0x19411f803f00b2 0xfe0218033004a 0x25d403683130619 0x2da02cc2050052) (w 0x1302036c0910352 0x1c3c09440999282 0x28fa050cd2d15ae 0x8c42ae8697149a))) (q (q (w 0x2a2449882970a2e 0x28e1c78225028a 0x34b405083350251 0x81404882270392) (w 0x10c01f8c0100da 0x28603280250066 0x341419985511089 0x97c69889ab05f2)) (q (w 0x1a540088ad7040a 0x25d41ee81830c12 0xe3c02380a30142 0xfc600806d00b2) (w 0x24401280650086 0xd74493403f8066 0x89c05783dd00fe 0xda427940439802))))))) (q (q (q (q (q (q (w 0x2d6c10d81ff008f 0x194021823f0052 0x62c0c380330122 0xa6012803f18d6) (w 0x27da021c07d008d 0x934697885d18a2 0x7600f845f003a 0x25046288e2b0989)) (q (w 0x268c12686731a5e 0x7c6968ad706c2 0x2222023cce50082 0x20dc6288b6f0a6e) (w 0x1b6393875c80b3 0xd8202cc0591b0e 0x12c402c878b08ce 0x1324299801d008e))) (q (q (w 0x1666728041003e 0xc7403ec6a517b1 0x1b64028839500ff 0x8a4021820b00b2) (w 0x31ac0c380f700ca 0x2440148025007e 0x28fa021c033047e 0x146c264801d803a)) (q (w 0x180c34d86a5184a 0x72050c31d0b82 0x10ba00ec4c909e2 0x25642d5894915f2) (w 0x74028862309fa 0x8ac63580f70142 0x7610d81c9047e 0x11c03184c91849)))) (q (q (q (w 0x3394020801d15ae 0x8fc021821b16b6 0x3dc019809100ca 0xfc635818b030e) (w 0xa0a00ec029004a 0x14d418e81790bfa 0x62c07b80590abe 0x1ec1dd80d10192)) (q (w 0xa4067820b015e 0x8940c38c01022e 0x31ac0198091003a 0x19401282d7007e) (w 0x8941c782348083 0x146c03e4043844e 0x1042af8623063a 0x33c105804300b2))) (q (q (w 0x89408b80af00f6 0x31ac014801d1802 0x24401f80f7030e 0x76019802500ca) (w 0x144a014c5970189 0xa200ec065003a 0x72014c8690346 0xfe01a8033808a)) (q (w 0x1062c18bab13d9 0xb8402089d90d15 0x245c3c481a30fde 0xcc01f8b1f0fda) (w 0x76012801d02fe 0x1312019c2b30665 0x1dac1298de507f6 0x28e4422403f8076))))) (q (q (q (q (w 0x11945e140419372 0x24f422c40438566 0x11e64e890c808b 0x2062028c1b30431) (w 0x95a020c0411372 0xa6c06180a905ba 0x1b0c33a848f0912 0x16648686090846)) (q (w 0x782031c56b1059 0x1ee0638a83090a 0x92422c840f0551 0x4044868aaf0d96) (w 0xf8c082845a80fb 0xfd42de848d11f2 0x243436186cb0972 0x40423480448143))) (q (q (w 0x26443c884fd055a 0x8f41858019192e 0xd3c07588490fd2 0x7dc3f440198a4a) (w 0x6442b8a830a2e 0xfb442340198a4a 0x1af40f882250102 0xd341a5890d0846)) (q (w 0x273411e803b06a2 0xfb200cc0191036 0x108c35e81f119fe 0xd441a6834b121a) (w 0x28e00c8321008b 0x14f433586f910ad 0xf9c2df83ef013e 0x1d7435e870707da)))) (q (q (q (w 0x14941a6834b121a 0x1dbc00c83211062 0x144c051822b047e 0x6600c8285108e) (w 0x22a04fc2ff0065 0xacc19b80330456 0xd3c1a88a068067 0x6422088508117)) (q (w 0x125c26388588147 0x1b4c3d884890922 0x115c61086c50292 0xd2c266885708ca) (w 0x2124425834f069a 0x21441ac80a31036 0x11a00cc01d0032 0x28e424834f0696))) (q (q (w 0x117c232853910ad 0xd2c1a7808908ae 0x212405181010f22 0xdf42b287548147) (w 0x206c036808a814b 0x28c00c8285014a 0x33243f4406d8fd2 0x1b401d83211036)) (q (w 0x1ec4252813a80db 0x6ac42488590f22 0x22e1a780eb035e 0xec02240a39be6) (w 0x214411e80a31036 0x1444294404580da 0x251c50784e707ce 0xd2c4ac8a63146e)))))) (q (q (q (q (q (w 0x1141908351069a 0x1b44288019109e 0x199a00cc7e9108e 0x22e2022c34f0696) (w 0xd341a58a63128e 0xc84045802080db 0x10241ef408b850a 0x22c40d40a386b2)) (q (w 0x211a045c90d0076 0x214c1a6834b1172 0x6604586bd0032 0x1e4442b80f70285) (w 0x257c23384650e7a 0x22e41fc86b919ba 0x200c1a7834d0696 0x200a045c8490032))) (q (q (w 0x1ec2052c01901ba 0x125c24c8859098e 0x25a205bc84b0922 0x99c3f481670a4e) (w 0x112061c0191006 0x32601d895912be 0x30c40d88571092 0x128410440a5814a)) (q (w 0x30e12e8969040e 0x175c39782b916ad 0x23bc39c84eb169a 0x119402286c912c2) (w 0xd5c00283510696 0x6440180c71062 0xd3c1a6899a808b 0x119c55e87908197)))) (q (q (q (w 0x33e00c880308be 0x33c05b80cb08dd 0x13f4022885706d6 0x1f3c42683550696) (w 0x212c1a98007000a 0x162f580a5109e 0x1354003c3b10691 0x116236836b0732)) (q (w 0x135422180c91035 0x2de42480191006 0x97418e81ed095d 0x154c19785ff0c02) (w 0x140228857016e 0x644018849014a 0x33c0cf8de0800b 0xc4c07c87b11036))) (q (q (w 0x2dc430083d90d4a 0x212c0638831069e 0x644018849014a 0xcbc002855906ba) (w 0xd3c1a68a72800b 0x1442c884b0012 0x140458852800b 0x211c00c880304ce)) (q (w 0x206c01d806c808b 0x144298847008a 0xd2c0448456800b 0x1b64248045869e) (w 0x924044cc690eb9 0x215c3c8810f0286 0xd44036846508ce 0x212400c8803069e))))) (q (q (q (q (w 0x4bc72f406d800a 0x1e44667810f0117 0x1fa401d881b08ce 0x206a052c0191006) (w 0x200c036803b174a 0x14bc428406d8032 0x283c68e81f103fe 0xfec36488530ede)) (q (w 0x29466e84570b3a 0x94c40d87e91092 0xd441a6834b0076 0x67c02280a5869e) (w 0x6440180c71062 0xd3c1a88088808b 0x43c0a18249000a 0x119423388570f22))) (q (q (w 0x20c40cf80a5008a 0x212400c8803018e 0x50a002c06d0f62 0x1154018401984ea) (w 0x1161ac84030842 0x19e033805d1c05 0x2abc12085a516f1 0xc44224406d98be)) (q (w 0x2965a0857c8113 0x175a013c0271051 0x170c1b140b78612 0x32e6968a6c8193) (w 0x32a067cd2d1569 0x349a068c4910b32 0x20540658d2d0396 0x1e8c0688843018e)))) (q (q (q (w 0xa2c4f840cb8922 0x1e9420d824114d6 0x2112068c1cb0f2e 0xf5c067811d14d6) (w 0x34406680c70602 0x349c36587270196 0x29b4486875d0162 0x20a2058c4911a5a)) (q (w 0x1e34416882513fa 0x32e01d82530ffe 0x1474604837506c5 0x9dc587849f0bca) (w 0x124c56840cf8656 0x1b02068c005092a 0x126471540dd832e 0x20a2071ca6d11c6))) (q (q (w 0x20fc40888ab013e 0xf2c44c409f915a 0x3964328883003a 0x9e01d80270fed) (w 0x22b450280371105 0x64c0d881af0356 0xec414802101d6 0x39e66781c4806f)) (q (w 0x7c0808bcb1909 0x39c6dc87ff0f1a 0xcea074c03b1506 0x1a7c6c0832f081e) (w 0x39c3c680e9003e 0xfa074c03b0ffe 0x39c6dc80e912da 0x31c01d80971506)))))))) (q (q (q (q (q (q (q (w 0x60c22440978236 0xa240538521003a 0x25c01080eb0616 0x160c04bc0c7047a) (w 0x36ac1ce81cc814f 0x29c0638097139a 0x8ec63a876a812f 0xec41482530456)) (q (w 0x64c06540a7812e 0x180c0c985b48197 0x39e18c85c109ca 0x47c3c681af184d) (w 0x25844a080e7105a 0xff43ff87170e42 0x16e41b6823b0ed6 0x20a400e8253003e))) (q (q (w 0x3ac4e680970076 0x2f7441640e7818e 0x29c2b684ff0a7a 0x8ec3b583fd01ce) (w 0xec41482530456 0x742dc8319012e 0x32a053c0eb139a 0xd041a28ccf05a2)) (q (w 0x25c18c801d014e 0x2f52053c0c701d6 0xc3a065cccf035e 0x13d2073c0a7018e) (w 0x9541b4854b01ea 0x2bbc43f872106ca 0x56404c82b5100e 0x3414080846707ee)))) (q (q (q (w 0x28142c1850702ca 0x64c0d881af0356 0x7c05380e70042 0x112204cc097018e) (w 0x29e0ec830b199a 0x22243c185411835 0x2edc3f088950e06 0x64c05340e79326)) (q (w 0x26405181ab0362 0x29e0638021012e 0x3414080846715dd 0xd94074c50702ca) (w 0x3ac0d581af09f2 0x25c00f81b1140a 0x29e05380c70042 0x265430e80e7006d))) (q (q (w 0x1b9c1b3836f15a6 0x3a423381010dc2 0x594682854b12f2 0x28c05384fd0a0e) (w 0x6ac0d781930132 0x25c1298a0501d6 0x31c00f80210362 0x176c004887e806f)) (q (w 0x7c075825306da 0x6bc0748037018e 0x25c50280eb0356 0x31c00f80210362) (w 0x25c07581328043 0x376c01f40218042 0xde010803b0362 0xfe0638021061d))))) (q (q (q (q (w 0x1504413835900d5 0xef403a86870a7a 0x16e41b788f91246 0x2a2c56981251332) (w 0x375c02786e3049e 0x7c01b8ddb190a 0x6ac3b58a050f5a 0x20a412981930362)) (q (w 0x208c3e587ff012e 0xfc065878d0132 0xde01d8021018e 0x13e1ac832f084d) (w 0x22f457781c71bad 0x1ffc00f810106da 0x25c41483f90f1a 0x32c01d8ddb04a6))) (q (q (w 0x8601080c7007e 0x842dc804f053d 0xdc5ea8099012e 0x37bc45e4021807e) (w 0x1b3a01bc0210076 0x23bc27384ed1b12 0x20945ae836d0d92 0x30241c2801d0836)) (q (w 0x13f422f82cb1042 0x2e446de82c71a56 0x124015891704a6 0x84190803b0ffe) (w 0x304411f8cac807f 0xebc41488270aa6 0x1eb42b183230d6a 0xec19087ff04a6)))) (q (q (q (w 0x8401589170122 0x5440ea8304809f 0x13c035c95702a6 0xac48b81410316) (w 0x46c01f8a211042 0xec01083210ffe 0x8fc02e80ae809f 0x27b401b88291a3a)) (q (w 0x64407b8115021e 0x22fc3b58091009e 0x2884416802b122e 0x1241b6811b007e) (w 0x84190803b0ffe 0x3442ea403784a6 0x266437087391572 0x1e344c48def12c2))) (q (q (w 0xac07b810f08b6 0x20b441080091046 0xdb408d803f1442 0xec3ff8049104a) (w 0x13e12980210642 0xa9c19d81b70d2d 0x64403ac32f04ba 0x209401b8081009e)) (q (w 0x8419087ff0236 0x32f419d40378076 0xcbc12e83ab0c06 0x245c01b81d70a2a) (w 0xc8401d87ff0056 0x84201bc11b0042 0x2c2427385770b52 0x1f2c41386cf0b12)))))) (q (q (q (q (q (w 0x1b2450788ef06da 0x2094129841b16ba 0x22da027c0050076 0xca456d4097923e) (w 0xac1fc84ff0ade 0x2d74364861d0042 0x25c027409984a6 0x1b8405580991052)) (q (w 0xdf44128b5d12c2 0x288401b801d0836 0x208408d803f105a 0xde01d82530092) (w 0x13041fd8a7d1bad 0x10b44b086e1098a 0x209401b819304a6 0xfe01d88210076))) (q (q (w 0x46a027c03b1441 0xfc22f804f1b7a 0x8419087ff0092 0x974153403f8076) (w 0xec3ff803f009f 0xdc0c380210642 0x8419087ff058e 0xf3426a40998076)) (q (w 0x239404e824509fe 0x8419087ff055a 0xec416803f104a 0x288408d836d009e) (w 0x94c0e481870092 0x1ffc01f8825006e 0xec04c80210642 0xfc0c38b72807f)))) (q (q (q (w 0xc8401d87ff006e 0x30c4da403f8042 0x1ffc26c8189030e 0xfc01b83210076) (w 0x74010802b122e 0x2eac2c14037807e 0x3646ef82671196 0x12ea01fc01d006e)) (q (w 0x99c1ed82a704fe 0xdc01f801d07c2 0xfc00581de807f 0x13c3558010809f) (w 0x13e01b8649006e 0xdc02781130fa1 0xdc045804f807e 0x13bc4d4874c8117))) (q (q (w 0xdc688804e8133 0x227c2658098813b 0x94c004887b0bb6 0x116c5bb822e8133) (w 0xdb427786fd0d96 0x26443f886d0996 0x1174177854b04fe 0x2c7404e81fd1756)) (q (w 0x3dc01f803704a6 0xa8402781c9021e 0x574165403f8116 0xdc02789c7007e) (w 0xfc3ab809c807f 0x262a01fc04f006e 0xda027c037022a 0x13841f6408b9316))))) (q (q (q (q (w 0xebc26585770b42 0xdb401083210076 0x34f201dc00504a6 0xea04cc03f199e) (w 0x1b544a38a0f0e52 0x23a40fd81bd0dae 0x106c129836d075e 0x2760cb80ba8077)) (q (w 0xec3ce87bd0132 0x4c0aa81410056 0x138c1be87550116 0x333c01b802102ba) (w 0x12643de403b807e 0x1b4c247848b075e 0x106c01d874d0d8a 0xdf43aa81550282))) (q (q (w 0x94c01b815d09c6 0xefc2a383ce8077 0x189403883b30782 0x74432a860f0d06) (w 0x7bc07080df071a 0x48c09084ef09ce 0x18ec4a388ef141e 0x37ac36686c912be)) (q (w 0xdb427180210642 0x1c600284cb04a6 0xfc66784670f2d 0xecc46186568133) (w 0x94c2628ab10dc2 0x1f5400980210642 0x28e00288810996 0xfec7158c110ee9)))) (q (q (q (w 0x75404a80a304a6 0x220404c807101f6 0x21f43db87971c4a 0x22c009803b0faa) (w 0xab4015837d0eaa 0x5540ae803f199e 0xdb42718021006e 0x99c1da401384a6)) (q (w 0x4e01b804f0026 0x1fec01384691861 0xe0c0e482c700ae 0x1e24129836d0056) (w 0x842c1803f199e 0x2743c44027806e 0x84015803f199e 0xfc6678b1e8077))) (q (q (w 0x1fbc3d480270076 0x5740a0801313da 0x1fca009c03702aa 0xc8a013c013003a) (w 0x21fc3dd83af032e 0xf0c02d88970f36 0xac1298115012a 0x5540a0803f199e)) (q (w 0x3712015c021006e 0x45404a802b00b6 0x333c01b80270116 0x1fca013c013007e) (w 0x27b41c183b503b6 0x4c01382670022 0x4e01b815b02ba 0x7c430180830aed))))))) (q (q (q (q (q (q (w 0x94c114831304f6 0x21cc43884cb006e 0xf0c02d838310f6 0x21b404a81d50012) (w 0x4c3f6801113da 0xdc0a0815d02b6 0x276401b4009807e 0x1122004c009007e)) (q (w 0xdc28381830626 0x8419080090182 0x24190896a8027 0x5a420440278042) (w 0x20441fd87231a3a 0x13541b6859d1562 0x9c00f80cd17e6 0x60c49c8cfb075e))) (q (q (w 0xdc2838ac50182 0x84190880904a6 0x7400940278012 0x159c3024027804e) (w 0xdb4259853d0922 0x33ec5f983af1612 0x60c0098939003a 0x2b1400f80c104a6)) (q (w 0xc8400485071012 0x1e2a009c0370042 0x4c22f84671552 0x2400f8507004e) (w 0x2a2004c0210642 0x123c67b806d1762 0x203444587d7113a 0x1b4c4a3836f08a6)))) (q (q (q (w 0x1d7453181f90466 0x119436f83af096a 0x24002841b08c6 0x83417d88ea8027) (w 0x18844a088f505be 0x694396872b0d2a 0x17c2d287790b1e 0x2094169824d0bca)) (q (w 0x1594612875503e2 0x222c3eb8897113a 0xdf420d883b0f36 0x86002801f003a) (w 0x9e24484b507cd 0xdcc01381c11241 0x4143698727128e 0x11c3ae8a630206))) (q (q (w 0x119422f802106da 0x106c230846708c6 0x2400f801d0026 0xdc405f81068043) (w 0x1da431b8ca707f6 0x179402f86a30b4a 0x251c37082d3041a 0xdb40238a6311b6)) (q (w 0x3344b5878b101a 0x106c00e80211016 0x1184233846308be 0x860028009003e) (w 0x6f400d86d103a1 0x139c27781e70a06 0x1964378870109a2 0xebc1b686a30d3a))))) (q (q (q (q (w 0x139a015c005074e 0x9c01584dd09b6 0x11c3698a37128e 0x11943ae895914c6) (w 0x241b6846108c6 0x28fa015c021003e 0xdb426484e709fa 0x9d40794037803e)) (q (w 0x100a01bc0370772 0x28dc01b403b89aa 0xea01bc00912b2 0x79470b403b89c6) (w 0xa5414d82fb029a 0x9240f882df154e 0x6e40798c251442 0x25644a4875d0cf6))) (q (q (w 0x26c201fc009000a 0xfb410680b30e8a 0x73c490802f1172 0xfc26484e709de) (w 0x224c3ef803b0aca 0x1b8401b88151086 0x298c46d8a37128e 0x103c20e845112b2)) (q (w 0x117c271836d0056 0x7c230846308ca 0xae00280090042 0x4e44a081a70b99) (w 0x34c3a88bd30262 0xbfc210850901ae 0xcbc0a783790502 0xd7a017c5a504f6)))) (q (q (q (w 0xbc19c83490062 0x6e451082e90716 0x11943d1845f06b2 0x74a017c01f08ce) (w 0x133c043805911ea 0x1a243138653009a 0x2a41b784530582 0x9c24784b7096a)) (q (w 0xebc44984630dbe 0x251c3ae86d3114a 0x1194304869514c6 0x19da01bc009000a) (w 0x1e043788d1d099e 0x22ec1f883fb0d3a 0x251c01b844f03f2 0xebc3ae8a630e0e))) (q (q (w 0x210c449802f114a 0x118c2328815113a 0xac010801f08c2 0xa62017c009000a) (w 0x17c49182ad002e 0x12345028cd5009a 0xfb41f884b5089a 0x118c22f88b907ce)) (q (w 0x1d74369844f08a2 0x2400f89591292 0xfe422688a0802f 0x143c28d86a4806f) (w 0xb43de803b88da 0x120c01b854f01aa 0x16ba01fc009075e 0x22e4226888f002e)))))) (q (q (q (q (q (w 0x1d743838073007e 0x2400f844f08be 0xfe0048a63128e 0x25e2027c0091559) (w 0x12dc25a850f0a72 0x1b8422f86df0922 0x365a02bc00911b6 0xb202cc4910a1e)) (q (w 0x1ef402c84c30076 0x1b8402b803701aa 0x7c22f803f11b6 0x5c02b40378012) (w 0x1f34400804f075e 0x7c01b8839107a 0x1e6a00bc021005e 0x117c00b80378a72))) (q (q (w 0xbc015801f08ce 0x401b40178042 0x84015802f002e 0x144c00f845f08ce) (w 0x8620c8754802f 0x34e2015c53910d1 0x7c232886905a6 0x218c55f875c805f)) (q (w 0xbfc15e40378012 0x20740f8824d18b6 0xdc2b28755184a 0x106c402886b13f6) (w 0x2aa400e837d003e 0xac01785e50b4a 0x20cc5f4846510d2 0x7c22f80171a72)))) (q (q (q (w 0x132c1db854e802f 0x38843ba84e707f6 0x21f42f3805f09fa 0x256451b801f06da) (w 0x7443f8a63128e 0xb4c004800510ba 0x118444387970a72 0x5c232846308ce)) (q (w 0x1f5a00bc45f003e 0xae0de81c31912 0xbe696845f0735 0xd201bcdc510e1) (w 0x2448640358012 0xfe00486088077 0x14c203820f0459 0x1eec305804d029a))) (q (q (w 0x29cc24c80a9113e 0x1b7c248888b0fae 0x2d1c36181fb0836 0x2f341b383af0d7a) (w 0x225c48686cb10fe 0x136002800910e2 0x2f40268453004d 0x1b0c0fd86bd0836)) (q (w 0x21fc43883af121a 0x33da013c009112e 0x12d408781a70c82 0x9c6f58013006e) (w 0x7ec0a084990f76 0x1b7c35e86cb0d86 0xebc438841b121a 0x2444b886110fe))))) (q (q (q (q (w 0x15940d38e608027 0x50424c8be90f76 0x1a7c0fd84890f36 0x243400986cb0d86) (w 0x21fc438841b101a 0x118414640278012 0x115c082810308c6 0x9c36583e5008e)) (q (w 0x106c040880d121a 0x9e004887f10e2 0x1846f681b51075 0x14d4010853d104a) (w 0x29cc3cd83a517d2 0x21c420d812b0d3e 0x25c44f887f092e 0x2434365880d06fa))) (q (q (w 0x144b840478012 0x13e0048336809b 0xcca029c0090531 0x2453640578012) (w 0x16e004898480b3 0x29aa02fc00914e5 0x2453240618012 0x1c60048aae80db)) (q (w 0x237a041c00911b5 0x2458d40878012 0x25600489588117 0x298a04cc0090eb9) (w 0x2436f409d8012 0x29e00486908147 0x1a72054c005094d 0x144bd40af800a)))) (q (q (q (w 0x2ee00286a28167 0xf2a002c0050029 0x2447140158012 0x2fe00488f0817b) (w 0x23ca060c0090a9d 0x246e840c38012 0x3460048bc28197 0x1462069c00916d1)) (q (w 0x2471840d58012 0x37e004812a81af 0x26c2070c0091295 0x2435340e78012) (w 0x3c6004842281d3 0x2ef2079c0090459 0x2450b40f58012 0x3ee00489d481f3))) (q (q (w 0x263a07ec0091519 0x244f740ff8012 0x41e00484d28207 0x2e5a089c0091429) (w 0x2406241158012 0x45e0048772818b 0x162a08dc0090605 0x24021411d8012)) (q (w 0x47e00485ba8087 0x1202090c0090759 0x2412041238012 0x4a600481f2824b) (w 0x15fa095c0090b3d 0x24149412f8012 0x4e600485928267 0xa206dc00901b5))))))))) (q (q (q (q (q (q (q (q (w 0x241b040298012 0x4f600481ca8277 0x28203ec00900f9 0x2401940a18012) (w 0x2c600480b08067 0x38a09fc0091685 0x2404f40e38012 0x2600480e4813f)) (q (w 0x396043813700e1 0x290209bca83051d 0x1bc01a414397d6 0x51611d803480df) (w 0xe1416380d91811 0x23bc04e40d98736 0x161c056414982d6 0x40407f80710076))) (q (q (w 0xecc0fa4071856e 0x64c6f98034815b 0x125c045879f0602 0xf1a07fc7a50f2e) (w 0x2443b8414f86b2 0x4c4012850482a3 0x1a941e441538212 0x12440694157863a)) (q (w 0x278c1f880a881a7 0x4fc05e89e500c2 0x4644438d2d0576 0x21f404187390dc2) (w 0x2f3c71583ea80c3 0x4660a2833e8153 0x4fe13d826f0675 0x1e0a0a2c0f700a5)))) (q (q (q (w 0x1de20acc845034a 0x15120aec83b034a 0x64c1a3823b036a 0x5860988be882bf) (w 0x380c0b2ccbd093d 0x225c00e80ed00a2 0x4403b801701d2 0x58407b8109021e)) (q (w 0x10aa028c95710c6 0x542018109887a 0x22040ec84d5112e 0x2fa463f801713e6) (w 0x434046803d10c6 0x3874028800b001a 0x360c981088017 0x388c0cf800b0f79))) (q (q (w 0x349c0c9883d1c4e 0x462028c3170017 0x2c0288193059e 0x22846cb808a80a3) (w 0x218c69e86dd13f2 0x2292046c0510016 0x225c03280e505a2 0x234063880f055a)) (q (w 0x40469e886301d2 0xec365869f081e 0x2c063880f1a4e 0x2fa2028c0510f3a) (w 0x6843ce800b02be 0x1e7416780510ef6 0x2c028877b0342 0x1dec15f879c80a3))))) (q (q (q (q (w 0x1443de819d0332 0xafa028c1930016 0xfec4314065835e 0x1943bd8051017a) (w 0x22942328872811b 0x23401a81c505aa 0x2e141158adc8213 0x14408b88a505aa)) (q (w 0x1014046845f035e 0x1943bd81091142 0x19643980830e2e 0x23605e8a8f0185) (w 0x1792084c0af165d 0x7c02482c71962 0x371c2e08d2c8233 0x13b400d874c82bf))) (q (q (w 0x1e4c01b892106da 0x1e1c3cc814b003a 0x1e5406f846308c2 0x6c4ec8dda8037) (w 0x1b2c3618a370912 0x37c01d80950282 0x57c2f084fd0bca 0x1e5c20d845f1a5a)) (q (w 0x371c13584910f2a 0x2e8a00dc45f1a5a 0x37e22f8d2d02be 0x30400b8a8308e5) (w 0x117c6e3826b0922 0xc0206fc0df1a5a 0x117c00d80df01de 0xb1c30f401b9a5a)))) (q (q (q (w 0x28c69e8d1304b2 0x376c01c879306fa 0x31c180878f0406 0x17c1d28d2d08be) (w 0x1a343cb84970836 0x1e5400d80830e8e 0xdc192874c8073 0x1e1c3cc801d0f26)) (q (w 0x1e2c3ca846308c2 0x17c01d86cb0072 0x1e5c3ca841b0036 0x5a017c02f0037) (w 0x6c22f802f01de 0x464696401b9a5a 0x6e00d846708be 0x13c02b8213016d))) (q (q (w 0x303c44e82bb01a2 0xbe5e6801506ce 0x20dc15d80dd00c1 0x1b2c01788871042) (w 0x20c39c868d0076 0x25451b801d0056 0x2a0452d40378092 0x37ac0808037018e)) (q (w 0xec365801b003a 0xa408140378092 0x6c06388330053 0x201201cc0370092) (w 0xdc01c886900e2 0x303a01bc0490036 0x314400e8bcd0346 0x2f2c44340398036)))))) (q (q (q (q (q (w 0x31c066810100e2 0x6c02480370072 0x21ea01bc03b0d96 0x1b402c82bb01a6) (w 0x13e43c886d106a 0x15e5e58deb10b9 0xac017405f8036 0x1ce4346803b0d96)) (q (w 0xa404a8a370106 0xec3658bcd181e 0x6c063804f003a 0x2c406288888053) (w 0x22d444388370b4e 0x6c063804f0052 0x2032014c0830e72 0xbe4028809002a))) (q (q (w 0x74017810100bd 0x1b2c00d8029003e 0x4f406640298076 0x349c01c80c701d6) (w 0xec36580370052 0x34c02c40298036 0x13e1f7811a806f 0x1f0a02fc93f1b35)) (q (w 0x22cc2488499098e 0x186443806d00b2 0x16424884c71b41 0x1c603080c70576) (w 0x32c08a8e670119 0x5fc41980351396 0x1840638071006e 0x1f6a038c01b0052)))) (q (q (q (w 0x10e41fa81eb011a 0x21c1158213078a 0x34402c80bd0186 0x40c15d80e701fa) (w 0x6c030807101aa 0x992030c0c70052 0x99c5f789ed00ea 0x45c041804e80e3)) (q (w 0x21c2f880fc809f 0x64203ac2bb00b2 0x6c07480f700d6 0x20cc1028d270326) (w 0xd4048817f1076 0x1840d180c71bfe 0x13c06888ac80c3 0x12fa01bc075006e))) (q (q (w 0x1b402c88b30922 0xa400d88871086 0x205c36e8bae809f 0x2b5c404806d0932) (w 0x38aa035c2ad056e 0x1b406a8a1f167a 0x2bc39985b10bd6 0x21c27e83890872)) (q (w 0x1ce45c7806b0186 0x20c1e283ef1282 0x6c02c80bd0076 0x13e02780610052) (w 0xb0c029837f0211 0x1f7c40a84930202 0xdc10988871126 0x19d453080e701fa))))) (q (q (q (q (w 0xfc02783c50d96 0x6c02c80bd0076 0x25a01bc061003e 0xc642db404f86b2) (w 0xec15180e480a7 0x103c1c5406b856e 0x3a4365889d0d3e 0xa400d88690076)) (q (w 0x18400f80cd0202 0xa400d806b006e 0x18400f80cd0202 0x2d840564075806e) (w 0xd9c20889230166 0xb0c34f80ab168e 0x1c1c41683af01d2 0x21a435e86cb1282))) (q (q (w 0x210c01d80990702 0x221c44987df0f86 0x4040c980290036 0x664030801f019a) (w 0xdc03a80510346 0x404014801b00d6 0x18400f8037019a 0x20cc074883a8053)) (q (w 0x1e3434a80f4806f 0x743cd4051806a 0x1e4c3ca801b002a 0x28dc51140618f2e) (w 0xdb421a809507de 0x25c26483590f36 0x1c43c680cb0f3e 0x1e3c01187950036)))) (q (q (q (w 0x1ae01480610f26 0x6c035806d0f49 0xa43cb878f0046 0xfbc4a084c480d7) (w 0x154c01980a70d26 0x1e8c00d80cb0f3e 0x1e2c3c9878f0046 0xce0358ad70052)) (q (w 0x366c02f80510dd9 0x1ac56b80330f4a 0x6c3c780230f2e 0x14c01a40338052) (w 0x8543c240518f3e 0x142029c4910932 0x6c3cb80530116 0xa43c980290066))) (q (q (w 0x1e5c07f806c8067 0xa401987a50036 0x182019c0290f26 0x131c3c240518052) (w 0x1e5c02c84910932 0x1e3c01180510036 0x1b43cb40238052 0xa401187a50036)) (q (w 0x1e92011c0290602 0x146036805900a6 0xa4011801b0f2e 0x2d1c026846e80bf) (w 0x2841f883f5029a 0x1af43658411083a 0xec05180e10f1a 0x3fc1d7805301d6))))))) (q (q (q (q (q (q (w 0x1e2c02f87930f2e 0xcc3ce8023018e 0x1e643c387950f46 0x364011c01b0052) (w 0x105c12e8a4a8053 0x1ed2019c2c70656 0x21b45d280590932 0xb2c01a404d8092)) (q (w 0x1645bd8d050cf2 0x9cc1cf8db3022a 0x3dc153827504e2 0x34ac01d86cb1bd6) (w 0x6c0268023058e 0x124455d82a6806b 0x1b402c80f710d6 0x13401a885d024a))) (q (q (w 0x6c00e8023058e 0xbc0808056806b 0xec3658035003e 0x7a01ac01d0036) (w 0x307a019c0230066 0x4fc34b840f0922 0x146c6ab84d6809b 0x1341f4840b073e)) (q (w 0x136011832b0036 0x12641d784c70f79 0x6c02c804d0922 0x1f2026c0230002) (w 0xd402640538562 0x2f4036806e809b 0x134011801b0196 0x14c4fd404d89c6)))) (q (q (q (w 0x1640268833100a 0xd401480330036 0x8ac54440338046 0x2f458a888307de) (w 0x217441b88090196 0x8c00d80290066 0x1afc0594033806a 0xf0424e83f5084a)) (q (w 0x16405e895f128e 0x1361b68095013a 0x33a029c0350051 0x17e5ec832b16e2) (w 0x17c53b81391c55 0x16405e8491098e 0x3a202fc0230036 0x227c40b886b0202))) (q (q (w 0x13443f406b803e 0x1ac036885d10fa 0x14c00f801b00be 0xe7a019c0350066) (w 0xb4263807d055a 0x8c00d832b0002 0x7401480cd040a 0x25201ac0331a4e)) (q (w 0xcc693803912be 0xda01cc02301b2 0xe406682f50346 0xd40198d270036) (w 0xd668280588067 0x8c00e809b026d 0xe66c68d04806f 0xdc011801b00b2))))) (q (q (q (q (w 0x257c02b40378066 0x13601780950202 0x16424884bf0071 0x31c00f8037009a) (w 0xde011801b0066 0x7c00d801d0099 0x126a01cc033018e 0x127c1a1404d8a2e)) (q (w 0x126c5d3805385a2 0x64c019802301de 0x184019c039006e 0x1e94014805e806f) (w 0xc0400d879700da 0x142014c0370066 0xcc3cb80290036 0x125c25f87a48073))) (q (q (w 0x1e5c01b80290922 0x22c3cf40518066 0xdc014801b009a 0x14401980230f26) (w 0x296c2078052809b 0x1e4c026803b0d96 0x8c00d80390326 0xcc3ca8029018e)) (q (w 0x155c508401b806e 0x17945c380c88047 0xa600d82d31706 0x2084510806d105d) (w 0x173404186e08067 0x1a431c8191034e 0x12400d8be90126 0x25c087810b0022)))) (q (q (q (w 0x2fa4088801d06fa 0x5444440378036 0xe606a804709be 0xe44348c5d063d) (w 0xbc04b8033049a 0x30940f88049002e 0xdc00d8be90aca 0xf52019c01d06fa)) (q (w 0x34ac01480110402 0x6c5f482cd0222 0x93401c403786fa 0x12402380151042) (w 0x15541488c1e8073 0x217401489fb0836 0xbc1be80970072 0x159461281f10092))) (q (q (w 0x741be8037002e 0xa6019801b17d2 0x2fa2019c10f0945 0xa401bc01b0042) (w 0x91a014c01d06fa 0x43c6b780690c72 0x6c08580110036 0x2fa400e837d0222)) (q (w 0x282c4fd40398036 0x24ac02c81070922 0xb7c17c80830dc2 0x24612824d03e2) (w 0x5c2b2812b005e 0x2fa404c867b0072 0x74014837d0036 0x741be80370092)))))) (q (q (q (q (q (w 0x2bc412485a08053 0x6c0248465114a 0x27ec55d8af0806f 0x6c02c80150922) (w 0xdc00c8abc8073 0x1c9c024803908be 0x6600d810f0132 0xb141b684cb13cd)) (q (w 0x12400c885d1102 0x6c0878095146e 0x6600e80290026 0x6600c80330035) (w 0x27ea019c0151461 0xcc01bc4ad02c6 0x16404c872701f2 0x1741054033817a))) (q (q (w 0x347411f80b50073 0xfbc01981ad0122 0x4c00b802f017a 0xa400e801b17d2) (w 0x1e2026c019003e 0x6b4048823f011e 0xbc05e803307de 0xa400b84190026)) (q (w 0x6400d8be9003e 0x1eca019c01d009a 0x38c02c80cb006e 0x1c9c00b802f0012) (w 0xa400e80330132 0x64200cc019003e 0x4440858ca302e6 0x640c9801d06fa)))) (q (q (q (w 0x7e00d8be9021e 0x3882014c23f1481 0xaac01482490b42 0x349c5f480bf0392) (w 0x74009801b021e 0x51a014c0190016 0x357c70f81511a1e 0xa465d836d034a)) (q (w 0x4c08780191a4e 0x6c5f48111003a 0x72450981908053 0xdb405480bf0102) (w 0x343c0488146805f 0xa40178d5f1c3e 0x349c0c98be90222 0x6c08780190016))) (q (q (w 0x128c00f801d0026 0x1af4393801b021e 0x388200fc03b0132 0x2082014ce1f002a) (w 0xa406d881d002a 0x3346938193008e 0xdf401080170032 0x7c00d8be9003a)) (q (w 0x22c001852a805f 0x2184412887f004e 0x582001c03b0d7a 0x3dc013c1290282) (w 0x5421d8833103a 0x1b2c00c80cd1a4e 0x7c00b801d0076 0x5600d8be90122))))) (q (q (q (q (w 0x20dc63880271041 0xc0148091002a 0x30940f8802f0012 0x2fa400b85650042) (w 0x349c00e837d0036 0xe00c801f019a 0x72409789d30291 0x347411f8c1103e2)) (q (w 0x140405d40218122 0x107c20983a9000a 0x37ac37583f909ce 0x1af4015836d16ba) (w 0x25451b803b0d96 0x3dc09840058996 0x217400a812502aa 0x8400480051abe))) (q (q (w 0x5c00983730052 0x6c5f480990e4e 0x2c00f8d27003a 0x1482001c0190006) (w 0xc640a18a4100f6 0x6c5f4823d1c7e 0x281468280c0800b 0x6bc15f81c5184e)) (q (w 0x2fa400181b5059e 0x4cc4f540098036 0xd0c17c827d0242 0x3341678c27038a) (w 0x940b681e1057e 0xc0048193018e 0xc0da801b17d2 0x36a400d40098036)))) (q (q (q (w 0xa92001c0030012 0x6c0eb82c504ba 0xcac1ad40098006 0x4e001801b05a6) (w 0xc7419784010861 0x100200ac003098e 0xc14f84bf065e 0x177c20686d88033)) (q (w 0xb3c00183590852 0x10a200cc0190036 0x143bb89c30a66 0x2fa4001823d1c7e) (w 0x6a002c0c70036 0x22dc01c401d836a 0x244601823f016a 0x3e41f78491035a))) (q (q (w 0x6c5f4811d00b2 0xc027401f8092 0x2400b801e8043 0x5c01a801b17d2) (w 0x9600d8be90012 0x14f426484290a59 0x2c1d780f301e2 0x512010c0030042)) (q (w 0x60402a81610566 0xfc5f286750282 0x38b401080410036 0x300c60881f10392) (w 0x33470685630122 0x2fa400480251abe 0x35ec05c40218036 0x27ec1fd8b7b0122)))))))) (q (q (q (q (w 0x2f424883ef098e 0x6c0d3800300b2 0x24013c017004b 0xa600d802117d2) (w 0x1140a7815313d5 0xd9407b83910062 0xba4207845708b2 0x24001801b0716)) (q (w 0x276c710402f8092 0xe3c29e84c91c3e 0x55c18e852d0472 0x2fa4001832f098e) (w 0x5343b540318036 0x2d1c019c3fb1246 0x2ac0898b8f086e 0x1cc1d780a31a12))) (q (q (w 0x38840ac853f04a2 0x8e201bc00b1c3e 0x19e403384f104fe 0x8fc608820b192e) (w 0xc401b80911806 0x1b0c383802f0016 0x1b8439c86bd0d96 0xc041803b0132)) (q (w 0x2fa400480170092 0x8400d80ed034e 0x10c3df40218052 0x4ec07180fb0f5e) (w 0xcbc11c86028053 0xdea017c0030852 0xbc131855f06ba 0xc6001835905d2)))) (q (q (q (w 0x284401783af0d8d 0x34146af800b1c5a 0x5c06b80290922 0x2e02480990e0e) (w 0x35407d8043013d 0xe601f86950276 0x584687812d1425 0xfe00d80911af6)) (q (w 0x103c03b849f02e9 0x4340c584590022 0x2446bd803f01ee 0x3b40d380490006) (w 0xdc01c403f8036 0x1af404187390dc2 0x1c1c01d86c30d96 0x2c00a803f0132))) (q (q (w 0x5c018803b0d96 0x12400d8be90012 0x43c2a1400b8042 0xd200ac0030036) (w 0x7e00a8017003e 0x5b404881e11821 0x6c5f481931c1a 0x2c00f8021802a)) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,136904970133618),(1,115),(2,1117025214175649978),(3,134155586969714),(4,15503646895),(5,136354945564858),(6,7785215132321589559329),(9,16712081639),(10,183),(11,12886392921),(12,9150666053678626513071),(13,152),(14,1581213),(15,1117025211625455772),(16,8892366577007898886177),(17,139103993299149),(18,1085463728000532512),(19,8892195434723762479136),(20,614090802119094959304910495776),(21,1612415116274950179),(22,1135044010999431201),(23,2072802),(25,16991562323754109130586623603326019645634014044166),(26,138548934803488),(28,5111781310922340059822704395214880),(29,428),(32,1135012671697158205),(36,1523798),(37,76171182126824896995754048),(44,6174736416),(45,3394597262067920928800),(49,12766263893979648950354),(50,128655813714026),(51,56825823015510043947835531),(63,139104932659357),(65,413),(66,12618117938602933084182),(68,102814874550386),(74,420),(80,16617195864489124752838068570528423962),(81,481935743771099215),(82,1085497266796888209),(85,1585317102519705677),(92,4888575750432803563758522981294222),(102,12214255649),(107,1080969474154922072),(108,16711606386),(112,66526628208720),(137,563016479982411856),(143,544997684231725112),(145,85771571396698),(157,131953609867318),(159,14094377074),(172,1135012668878323745),(174,1035933477075992609),(178,121508719640690),(182,6862977013326143496327),(220,15168135282),(226,1085473625417834649),(241,1098999817731268722),(296,1135012668878069793),(304,12550824050),(351,106113610752145),(405,16712114290),(407,16980549746),(413,134154512908402),(472,124259378307186),(500,1139547610493157490),(536,1139542662825082994),(539,1585333595462557769),(591,14094409842),(611,139102986150002),(656,9298276038364058402992),(668,136903694426226),(671,1116998270368808993),(690,1058472368484507787),(692,9150404801458388541468),(743,1035933477881298977),(763,66800678634040638034854036),(796,693638465322098827),(828,990878239617589387),(845,1139547611030438076),(865,3514715),(869,3514711),(1157,131951865233501),(1211,842261101517365390),(1219,842269349062525062),(1249,1117025214578606256),(1268,6973621448971180490896),(1269,55616491349509745386061958),(1273,8633913992245169733770),(1282,16107307089),(1289,8633913992245169840270),(1307,3449191),(1312,1053944579198673062),(1355,7969682573058819367047),(1410,65288156192370657376477319),(1419,13208337187768711700559),(1422,1058448728716075162),(1440,132505379938449),(1454,12618036865563303231567),(1473,136903761952921),(1479,206716307021912),(1481,139104597278907),(1524,1425561),(1527,129205167079563),(1536,1040428282691068039),(1537,1085463728873414798),(1540,14564352146),(1541,8486322025257252274310),(1548,14564352151),(1555,139101174235289),(1644,623985859804967667872587481233),(1655,1035927981665935530),(1666,16912711773),(1667,1139544862318485692),(1678,132502896590993),(1700,134705946517679),(1725,86321931640974),(1744,105563586011200),(1748,12953542809),(1798,105563586428961),(1807,105562780581921),(1808,105562780680225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2076594 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xc6197831d1a0d 0x282013c015004d 0x2d7401581050066 0x2140558113086e) (w 0x38840ac82511c3e 0xec36586e102ba 0x1ce45c78095146e 0xec45a0402b8106)) (q (w 0x2e4299810d152e 0x8fc6bd89c30022 0x69c00180911806 0xac29f40338036) (w 0x2fa401380cd0057 0x5c00580490036 0xc40198027802a 0x1594001801f01da))) (q (q (w 0x5400d8be90016 0x8fc013801e8063 0xc426a802f0a42 0x7e005801b17d2) (w 0x67c2b4811f0f85 0xa46d0890b0b9e 0x7c005804901ae 0x17da013c015002e)) (q (w 0x302c215810d027e 0x33bc12380911af6 0x12ac25484310a66 0x131c18e802f0c02) (w 0x69c00a8003065e 0x4d2014c01b01da 0x43401e800d027e 0x19a006c0030036)))) (q (q (q (w 0x302c008867902ca 0xac0488d7b001a 0x3b40d380490072 0xc01380290276) (w 0x7c005801b17d2 0x21a2005c015002e 0x48c070840f0146 0x64502849f00ca)) (q (w 0x309c0e283431a0a 0x12415f8003059e 0x2fa400581af003a 0x1b0c031400d8036) (w 0x127c01d80e1081e 0x309c1a18a051a0a 0xafc00182cf000a 0x2c0d7801d0092))) (q (q (w 0x12a002c00d0036 0xb4682804100b6 0x49c24f869b19b2 0x284c00786390856) (w 0x91c0d6809113e6 0x1c2788a410456 0x4c00b84770bc6 0x14e419582d30002)) (q (w 0x6c5f480030012 0x341406b4001800a 0x8402c400b802e 0x8c28f8491001b) (w 0x2e0c1f484d500fe 0xb4c017801708f2 0x400d80d90a72 0x32007c003000a))))) (q (q (q (q (w 0x36400b800f1a0a 0xcac16985e30a3e 0x1400d853908f2 0x387a006c0010006) (w 0x292007c15d162e 0x28dc0074013847e 0x5c0248095004a 0x4c00684fd0992)) (q (w 0x2e0c00384d50aaa 0xcac16985e30a3e 0x14e423b800108f2 0x2fa4001800501b2) (w 0x30644f540018036 0xd0c29c849f04fa 0xafc16a801d02da 0xc0028001035e))) (q (q (w 0x2e4a000c01b17d2 0xc189832f03c6 0x30044bb8986800b 0x38340488d1d047e) (w 0x400d8be90326 0x40028034800f 0x6c5f48009002e 0x140054007800e)) (q (w 0x400d8be90012 0xc0444005800e 0x16000800502aa 0x27a413e8c091609) (w 0x8a4178833b0022 0x56c0c6818b0306 0x2fbc58e81ff1a92 0x6c0dc826109aa)))) (w 0x2fa400080050006 0x6c0008da90036 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h64 h79 h84 h90 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4035,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1065,(R u48 Z2028 48),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z300,(R Z4128 u109 109),Z300,Z300⟩,(R u90 (R u82 Z1334 82) 90),(R (R Z2274 u107 107) u112 112),Z3602⟩,⟨Z522,Z1510,Z2653,Z3799⟩,⟨(R u79 Z752 79),(R u34 Z1801 34),(R Z2911 u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4055 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,Z2083,Z3339⟩,⟨⟨Z377,Z4158,Z377,Z377⟩,Z1381,(R u48 Z2343 48),Z3639⟩,⟨Z588,(R u63 Z1560 63),(R (R Z2697 u84 84) u114 114),Z3831⟩,⟨(R u48 Z795 48),(R u98 Z1840 98),(R Z2962 u123 123),Z3937⟩⟩,⟨⟨⟨Z185,Z4076,Z185,Z185⟩,Z1228,(R u98 Z2151 98),Z3451⟩,⟨(R u1 Z421 1),(R Z1418 u26 26),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3710⟩,⟨Z618,(R (R Z1654 u95 95) u128 128),Z2756,Z3863⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R u90 Z3004 90),Z3958⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4108 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u90 Z1268 90),(R u48 Z2224 48),Z3525⟩,⟨Z472,(R Z1470 u61 61),(R u34 (R u18 Z2561 18) 34),Z3758⟩,⟨Z671,(R u98 Z1739 98),Z2859,Z3895⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4040 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1072 u81 81) u86 86),Z2056,(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u79 Z328 79),(R Z4132 u109 109),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1343,(R (R Z2297 u47 47) u61 61),Z3611⟩,⟨(R u79 Z539 79),(R Z1525 u26 26),Z2657,Z3806⟩,⟨(R u111 (R u79 Z759 79) 111),(R u34 Z1811 34),Z2932,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3384⟩,⟨⟨Z395,Z4162,Z395,Z395⟩,(R (R Z1392 u95 95) u123 123),Z2374,Z3654⟩,⟨Z597,Z1614,(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R u79 Z805 79),Z1855,Z2968,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R Z4081 u107 107),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1235,(R u98 Z2160 98),Z3489⟩,⟨(R u65 Z434 65),Z1426,Z2488,Z3721⟩,⟨Z628,(R Z1658 u128 128),Z2767,Z3874⟩,⟨Z917,(R u34 Z1918 34),Z3085,Z3983⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4112 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1277,Z2233,Z3560⟩,⟨Z489,Z1479,(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z692,Z1752,(R (R Z2880 u55 55) u64 64),Z3901⟩,⟨(R u18 Z981 18),(R (R Z1982 u47 47) u55 55),(R Z3123 u128 128),(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1083 18),Z2065,Z3321⟩,⟨⟨(R u79 Z334 79),Z4147,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1358,Z2329,Z3616⟩,⟨Z546,(R u90 Z1532 90),Z2670,Z3813⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1826 98),(R (R Z2938 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1199,(R u34 Z2125 34),Z3412⟩,⟨⟨Z401,Z4166,Z401,Z401⟩,Z1400,(R (R Z2378 u109 109) u112 112),Z3674⟩,⟨Z608,(R Z1628 u64 64),Z2732,Z3847⟩,⟨(R u79 Z811 79),Z1867,(R Z2990 u26 26),Z3947⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4093,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1254,Z2174,Z3496⟩,⟨(R u65 Z446 65),(R u90 Z1433 90),Z2513,Z3733⟩,⟨(R u79 Z645 79),(R u34 (R u1 Z1669 1) 34),Z2779,Z3878⟩,⟨(R Z938 u23 23),(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64),(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z255,(R Z4118 u107 107),Z255,Z255⟩,(R u90 (R u82 Z1319 82) 90),(R u48 Z2241 48),Z3575⟩,⟨(R u90 Z501 90),(R (R Z1495 u95 95) u125 125),Z2624,Z3773⟩,⟨Z701,Z1765,Z2897,(R Z3906 u103 103)⟩,⟨Z1023,(R u48 Z2013 48),Z3196,(R Z4026 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4050,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),Z2074,Z3328⟩,⟨⟨Z356,Z4154,Z356,Z356⟩,(R Z1366 u59 59),(R u48 Z2333 48),Z3632⟩,⟨Z565,(R u90 Z1539 90),Z2679,Z3827⟩,⟨(R u48 Z790 48),(R u98 Z1836 98),Z2958,Z3932⟩⟩,⟨⟨⟨Z158,Z4071,Z158,Z158⟩,(R Z1203 u23 23),(R u34 Z2134 34),Z3432⟩,⟨Z406,Z1412,(R u48 Z2450 48),Z3683⟩,⟨Z614,(R Z1632 u64 64),(R (R Z2750 u119 119) u125 125),Z3858⟩,⟨Z820,Z1888,Z2997,Z3953⟩⟩,⟨⟨⟨Z218,Z4101,Z218,Z218⟩,(R u90 Z1262 90),(R (R Z2193 u47 47) u59 59),Z3506⟩,⟨(R u65 Z452 65),Z1447,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3739⟩,⟨Z652,(R u34 Z1724 34),Z2793,Z3883⟩,⟨Z962,(R u98 Z1942 98),Z3111,Z4007⟩⟩,⟨⟨⟨Z277,(R Z4122 u107 107),Z277,Z277⟩,(R u90 (R u82 Z1328 82) 90),Z2269,Z3589⟩,⟨Z515,Z1500,(R (R Z2645 u119 119) u123 123),Z3787⟩,⟨Z720,(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z2906 u119 119) u128 128),Z3912⟩,⟨(R Z1045 u23 23),(R u48 Z2019 48),(R (R Z3200 u61 61) u64 64),(R Z4031 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4036,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1069,(R u48 Z2029 48),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z304,(R Z4129 u109 109),Z304,Z304⟩,(R u90 Z1337 90),Z2281,Z3606⟩,⟨Z528,Z1515,Z2654,Z3800⟩,⟨(R u111 (R u79 Z754 79) 111),(R u34 Z1802 34),Z2912,Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),Z2088,Z3341⟩,⟨⟨Z378,Z4159,Z378,Z378⟩,(R Z1388 u95 95),(R u48 Z2344 48),Z3641⟩,⟨Z590,(R u63 Z1566 63),(R (R Z2699 u84 84) u114 114),Z3832⟩,⟨(R u48 Z796 48),(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4077,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1229 u84 84) u86 86),(R u98 Z2152 98),Z3452⟩,⟨(R u1 Z423 1),(R u90 Z1421 90),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3716⟩,⟨Z624,(R (R Z1655 u95 95) u128 128),Z2761,Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),(R u90 Z3007 90),Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4109 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u90 Z1271 90),(R u48 Z2228 48),Z3546⟩,⟨(R (R Z483 u2 2) u26 26),(R Z1471 u61 61),Z2594,Z3759⟩,⟨Z674,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2871,Z3896⟩,⟨(R u18 Z971 18),Z1959,(R (R Z3119 u123 123) u128 128),(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1074 u81 81) u86 86),(R (R Z2058 u103 103) u112 112),Z3317⟩,⟨⟨Z329,Z4141,Z329,Z329⟩,Z1344,(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨Z541,(R u90 Z1527 90),Z2664,Z3808⟩,⟨(R u111 (R u79 Z763 79) 111),(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3392⟩,⟨⟨Z398,Z4163,Z398,Z398⟩,(R (R Z1393 u95 95) u123 123),Z2375,Z3661⟩,⟨Z598,Z1617,(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨(R u79 Z806 79),Z1856,Z2971,Z3944⟩⟩,⟨⟨⟨Z194,(R Z4083 u109 109),Z194,Z194⟩,Z1247,(R u98 Z2161 98),Z3491⟩,⟨(R u65 Z437 65),Z1427,Z2499,Z3722⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2768,Z3875⟩,⟨Z925,(R u34 Z1922 34),Z3086,Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4113 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1280,(R u48 Z2235 48),Z3561⟩,⟨(R u90 Z491 90),Z1481,(R Z2618 u59 59),Z3763⟩,⟨Z693,Z1754,(R (R Z2881 u55 55) u64 64),Z3902⟩,⟨(R u18 Z983 18),(R (R Z1983 u47 47) u55 55),Z3177,(R (R Z4022 u23 23) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4047,Z88,Z88⟩,(R u18 Z1087 18),Z2067,Z3323⟩,⟨⟨(R u79 Z340 79),Z4149,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1363 u59 59),(R u48 Z2330 48),Z3618⟩,⟨(R u79 Z550 79),(R u90 Z1533 90),Z2671,Z3817⟩,⟨Z777,(R u98 Z1827 98),Z2946,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z139,(R Z4067 u103 103),Z139,Z139⟩,Z1200,(R u34 Z2128 34),Z3417⟩,⟨⟨Z402,Z4167,Z402,Z402⟩,Z1401,(R (R Z2379 u109 109) u112 112),Z3675⟩,⟨Z610,(R Z1629 u64 64),Z2733,Z3848⟩,⟨Z814,Z1868,Z2992,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4095,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1256 u26 26),Z2179,Z3498⟩,⟨(R u65 Z447 65),(R u90 Z1436 90),Z2525,Z3735⟩,⟨(R u79 Z646 79),(R u34 Z1714 34),Z2781,Z3880⟩,⟨(R Z940 u23 23),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z261,(R Z4119 u107 107),Z261,Z261⟩,(R u90 (R u82 Z1322 82) 90),(R u48 Z2242 48),Z3578⟩,⟨(R u90 Z504 90),(R (R Z1496 u95 95) u125 125),Z2630,Z3774⟩,⟨Z706,Z1766,Z2898,(R Z3907 u107 107)⟩,⟨Z1032,Z2014,Z3197,(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1156,Z2076,Z3333⟩,⟨⟨Z358,Z4155,Z358,Z358⟩,(R Z1367 u59 59),Z2339,Z3633⟩,⟨Z569,Z1542,Z2681,Z3828⟩,⟨Z791,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z3934⟩⟩,⟨⟨⟨Z159,Z4073,Z159,Z159⟩,Z1216,Z2140,Z3439⟩,⟨(R u1 Z415 1),Z1413,(R u48 Z2453 48),Z3684⟩,⟨Z615,Z1643,(R (R Z2752 u119 119) u125 125),Z3859⟩,⟨(R Z829 u112 112),(R (R (R Z1900 u97 97) u103 103) u109 109),(R u90 Z2998 90),Z3955⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4103 u103 103) u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u90 Z1264 90),(R (R Z2195 u47 47) u59 59),Z3517⟩,⟨Z455,Z1455,(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨(R u79 Z656 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2802 u86 86) u114 114),Z3884⟩,⟨Z963,(R u98 Z1943 98),Z3112,Z4009⟩⟩,⟨⟨⟨Z288,(R Z4123 u107 107),Z288,Z288⟩,(R u90 (R u82 Z1329 82) 90),(R (R Z2270 u107 107) u112 112),Z3591⟩,⟨Z516,Z1502,(R (R Z2646 u119 119) u123 123),Z3789⟩,⟨Z721,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z2907 u119 119) u128 128),Z3913⟩,⟨(R Z1046 u23 23),(R u48 Z2020 48),(R (R Z3201 u61 61) u64 64),(R Z4032 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4038 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1070 u81 81) u86 86),(R u48 Z2031 48),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z307,(R Z4130 u109 109),Z307,Z307⟩,Z1341,Z2283,Z3608⟩,⟨Z532,Z1516,Z2655,Z3801⟩,⟨(R u79 Z755 79),(R u34 Z1803 34),Z2920,Z3918⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1179 u95 95) u119 119),Z2089,Z3361⟩,⟨⟨Z391,Z4160,Z391,Z391⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2345 48),Z3651⟩,⟨Z591,(R (R Z1574 u15 15) u23 23),Z2700,Z3833⟩,⟨(R u48 Z797 48),Z1852,Z2965,Z3939⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4078,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R Z1231 u84 84) u86 86),(R u98 Z2154 98),Z3458⟩,⟨(R u1 Z424 1),(R u90 Z1423 90),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3718⟩,⟨Z625,(R (R Z1656 u95 95) u128 128),Z2762,Z3868⟩,⟨(R u18 Z885 18),(R u34 Z1916 34),(R u90 Z3010 90),Z3960⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4110 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1273,(R u48 Z2229 48),Z3553⟩,⟨Z486,(R Z1473 u61 61),Z2598,Z3760⟩,⟨Z675,Z1746,Z2872,Z3898⟩,⟨(R u18 Z972 18),Z1971,(R (R Z3120 u123 123) u128 128),(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),(R (R Z2059 u103 103) u112 112),Z3318⟩,⟨⟨(R u79 Z331 79),Z4143,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1347,(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨(R u79 Z543 79),Z1529,Z2665,Z3809⟩,⟨(R u111 (R u79 Z765 79) 111),(R u34 Z1815 34),(R (R Z2934 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1197,Z2117,Z3397⟩,⟨⟨Z399,Z4164,Z399,Z399⟩,Z1394,(R (R Z2376 u109 109) u112 112),Z3670⟩,⟨Z599,Z1618,(R (R Z2724 u55 55) u61 61),Z3841⟩,⟨(R u79 Z808 79),Z1862,Z2977,Z3945⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4087,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1248,(R u98 Z2163 98),Z3493⟩,⟨(R u65 Z440 65),Z1430,Z2511,Z3724⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),Z2773,Z3876⟩,⟨Z926,(R u34 Z1924 34),Z3087,Z3987⟩⟩,⟨⟨⟨Z244,(R (R Z4114 u107 107) u109 109),Z244,Z244⟩,(R Z1287 u81 81),(R u48 Z2236 48),Z3572⟩,⟨(R u90 Z497 90),Z1490,(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨Z694,Z1763,(R (R Z2883 u55 55) u64 64),Z3903⟩,⟨(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),Z3194,(R (R Z4023 u23 23) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),Z2070,Z3325⟩,⟨⟨(R u79 Z343 79),Z4151,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1364 u59 59),(R u48 Z2331 48),Z3619⟩,⟨(R u79 Z555 79),Z1536,Z2673,Z3823⟩,⟨Z788,(R u98 Z1828 98),Z2947,(R Z3929 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4068 u107 107),Z141,Z141⟩,Z1201,(R u34 Z2131 34),Z3422⟩,⟨Z403,Z1402,(R u48 Z2446 48),Z3680⟩,⟨Z612,(R Z1630 u64 64),(R (R Z2747 u119 119) u125 125),Z3849⟩,⟨Z815,Z1875,Z2994,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4097,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1259 u26 26),Z2185,Z3500⟩,⟨(R u65 Z449 65),Z1439,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3737⟩,⟨(R u79 Z647 79),(R u34 Z1715 34),Z2782,Z3881⟩,⟨Z960,(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z262,(R Z4120 u107 107),Z262,Z262⟩,(R u90 (R u82 Z1323 82) 90),Z2247,Z3579⟩,⟨(R Z507 u66 66),(R (R Z1497 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨Z718,Z1770,Z2901,(R Z3908 u109 109)⟩,⟨Z1043,(R u48 Z2016 48),(R (R Z3198 u61 61) u64 64),(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4053 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1158,Z2077,Z3335⟩,⟨⟨Z361,Z4156,Z361,Z361⟩,Z1369,(R u48 Z2341 48),Z3635⟩,⟨Z571,(R u90 Z1545 90),Z2690,Z3829⟩,⟨(R u48 Z792 48),(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),Z3935⟩⟩,⟨⟨⟨Z172,Z4074,Z172,Z172⟩,Z1217,(R u98 Z2145 98),Z3445⟩,⟨(R u1 Z417 1),Z1414,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3686⟩,⟨Z616,Z1646,Z2753,Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R u90 Z3001 90),Z3956⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4104 u103 103) u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 Z1265 90),(R (R Z2196 u47 47) u59 59),Z3521⟩,⟨Z459,Z1464,(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨(R u79 Z658 79),(R u98 Z1735 98),(R (R Z2804 u86 86) u114 114),Z3885⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1944 98),Z3113,Z4011⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R Z4125 u109 109),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u90 (R u82 Z1331 82) 90),(R (R Z2271 u107 107) u112 112),Z3595⟩,⟨Z520,Z1503,Z2647,Z3791⟩,⟨Z723,Z1799,(R (R Z2909 u119 119) u128 128),Z3914⟩,⟨Z1063,Z2021,Z3220,(R Z4033 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4039 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1071 u81 81) u86 86),Z2053,(R Z3229 u128 128)⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R Z4131 u109 109),(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,Z1342,Z2285,Z3610⟩,⟨(R Z533 u15 15),Z1520,Z2656,Z3803⟩,⟨(R u111 (R u79 Z757 79) 111),(R u34 Z1810 34),Z2922,Z3920⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1180 u95 95) u119 119),Z2100,Z3382⟩,⟨⟨Z393,Z4161,Z393,Z393⟩,(R (R Z1390 u95 95) u123 123),Z2354,Z3652⟩,⟨Z595,Z1606,Z2706,Z3835⟩,⟨(R u79 Z804 79),Z1854,Z2966,Z3941⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4079 u103 103),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R (R Z1234 u84 84) u86 86),(R u98 Z2157 98),Z3488⟩,⟨(R u1 Z426 1),(R u90 Z1424 90),(R (R u48 Z2461 48) u64 64),Z3719⟩,⟨Z627,(R (R Z1657 u95 95) u128 128),Z2763,Z3873⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u34 Z1917 34),Z3071,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4111 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1274,(R u48 Z2230 48),Z3559⟩,⟨(R u90 Z488 90),Z1478,(R (R Z2615 u55 55) u59 59),Z3761⟩,⟨Z677,Z1751,Z2878,(R Z3900 u23 23)⟩,⟨(R u18 Z974 18),(R (R Z1979 u47 47) u55 55),(R (R Z3122 u123 123) u128 128),(R Z4019 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),Z2064,Z3319⟩,⟨⟨Z332,Z4145,Z332,Z332⟩,Z1353,(R (R Z2302 u47 47) u61 61),Z3615⟩,⟨(R u79 Z544 79),Z1530,Z2666,Z3810⟩,⟨(R u111 (R u79 Z768 79) 111),Z1824,(R (R Z2935 u59 59) u61 61),Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1198,(R u34 Z2119 34),Z3399⟩,⟨⟨Z400,Z4165,Z400,Z400⟩,Z1399,(R (R Z2377 u109 109) u112 112),Z3672⟩,⟨Z600,Z1620,(R (R Z2726 u55 55) u61 61),Z3842⟩,⟨(R u79 Z809 79),Z1866,(R Z2989 u26 26),Z3946⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4091,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1251,Z2172,Z3495⟩,⟨(R u65 Z443 65),(R u90 Z1432 90),Z2512,Z3730⟩,⟨(R Z639 u15 15),(R u34 (R u1 Z1668 1) 34),Z2778,Z3877⟩,⟨Z937,Z1929,Z3091,Z3989⟩⟩,⟨⟨⟨Z249,(R Z4116 u107 107),Z249,Z249⟩,(R u90 (R u82 Z1316 82) 90),(R u48 Z2240 48),Z3574⟩,⟨Z498,(R Z1494 u95 95),(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨Z695,Z1764,(R (R Z2884 u55 55) u64 64),Z3904⟩,⟨(R u18 Z986 18),Z2011,Z3195,(R (R Z4024 u23 23) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z2071,Z3327⟩,⟨⟨Z353,Z4153,Z353,Z353⟩,(R Z1365 u59 59),(R u48 Z2332 48),Z3620⟩,⟨(R Z562 u107 107),(R u90 Z1538 90),Z2678,Z3826⟩,⟨Z789,(R u98 Z1829 98),Z2948,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z146,(R Z4069 u109 109),Z146,Z146⟩,Z1202,(R u34 Z2132 34),Z3430⟩,⟨Z404,Z1404,(R u48 Z2448 48),Z3682⟩,⟨Z613,(R Z1631 u64 64),(R (R Z2748 u119 119) u125 125),Z3854⟩,⟨Z817,Z1877,(R u90 Z2995 90),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4099,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1260 u26 26),(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨(R u65 Z450 65),(R Z1445 u84 84),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3738⟩,⟨Z650,(R u34 Z1716 34),Z2787,Z3882⟩,⟨Z961,(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨Z275,(R Z4121 u107 107),Z275,Z275⟩,(R u90 (R u82 Z1325 82) 90),Z2265,Z3582⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3786⟩,⟨Z719,Z1782,Z2904,Z3910⟩,⟨(R Z1044 u23 23),Z2017,(R (R Z3199 u61 61) u64 64),(R Z4030 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4054 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1161,Z2080,Z3337⟩,⟨⟨Z362,Z4157,Z362,Z362⟩,Z1375,(R u48 Z2342 48),Z3637⟩,⟨Z587,(R u63 Z1557 63),(R (R Z2696 u84 84) u114 114),Z3830⟩,⟨(R u48 Z793 48),(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z3936⟩⟩,⟨⟨⟨Z174,Z4075,Z174,Z174⟩,Z1218,(R u98 Z2148 98),Z3449⟩,⟨(R u1 Z420 1),(R Z1415 u26 26),(R u48 (R Z2457 u47 47) 48),Z3697⟩,⟨Z617,(R Z1653 u95 95),Z2755,Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z3003,Z3957⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4106 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u90 Z1267 90),Z2223,Z3524⟩,⟨Z460,(R Z1469 u61 61),(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨(R Z669 u109 109),(R u98 Z1736 98),(R (R Z2805 u86 86) u114 114),Z3886⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z1948 98),Z3117,Z4013⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z4127 u109 109),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u90 (R u82 Z1332 82) 90),(R (R Z2272 u107 107) u112 112),Z3596⟩,⟨Z521,Z1504,Z2652,Z3794⟩,⟨(R u79 Z751 79),(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z3915⟩,⟨Z1064,(R u48 Z2025 48),(R (R Z3224 u125 125) u128 128),Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
