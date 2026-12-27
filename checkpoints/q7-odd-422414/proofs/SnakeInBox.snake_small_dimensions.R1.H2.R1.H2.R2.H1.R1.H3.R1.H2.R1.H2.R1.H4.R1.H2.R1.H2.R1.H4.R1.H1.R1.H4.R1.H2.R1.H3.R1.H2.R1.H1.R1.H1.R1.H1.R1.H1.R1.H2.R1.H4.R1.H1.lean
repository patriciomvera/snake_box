import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2546580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 548888) (lf 90119) (lf 90119)) (lf 25841409253391) (lf 102157552558725185994768402) (lf 1666395090623021106)) (node (node (lf 113811198697611) (lf 136351119769646) (lf 113811198697611) (lf 113811198697611)) (lf 100617327796375) (lf 1008925627905638600) (lf 139104664527069)) (node (node (lf 3959644171) (lf 15369764960) (lf 3959644171) (lf 3959644171)) (lf 98530627489893313900199942) (lf 6376054863) (lf 3277107)) (node (lf 56628003266567) (lf 14027432077) (lf 136905372803273) (lf 3441003))) (node (node (node (lf 4765048839) (lf 12215091228) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 6241853525) (lf 112434676543674628493180980)) (node (node (lf 114910844690577) (lf 113262180548666) (lf 114910844690577) (lf 114910844690577)) (lf 33539064422427) (lf 120410684874907) (lf 3187075)) (node (node (lf 121506840682651) (lf 128658296356966) (lf 121506840682651) (lf 121506840682651)) (lf 5973286983) (lf 123709823844560) (lf 3293509)) (node (lf 7046832169) (lf 114363102478534) (lf 129758144315562) (lf 3424627))) (node (node (node (lf 2885902347) (lf 1491107) (lf 2885902347) (lf 2885902347)) (lf 8855234388183685070992) (lf 12617996333166656897094) (lf 2040023)) (node (node (lf 14161207443) (lf 16643981379) (lf 14161207443) (lf 14161207443)) (lf 68723570860077) (lf 53332555767837) (lf 3490065)) (node (lf 2214797329) (lf 58829979639883) (lf 1908965) (lf 3293523)) (node (lf 58827831894059) (lf 62127843418129) (lf 139104127639757) (lf 3473789))) (node (node (node (lf 918828892453707914) (lf 16643981347) (lf 918828892453707914) (lf 918828892453707914)) (lf 1482805) (lf 66526426882121) (lf 13872528070709319761976)) (node (node (lf 117657878806662) (lf 126458199326806) (lf 117657878806662) (lf 117657878806662)) (lf 11953940565911115726914) (lf 139103322218709) (lf 3227941)) (node (lf 1368227) (lf 981897982156300426) (lf 15503777959) (lf 3375457)) (node (lf 3288703019) (lf 132506252353737) (lf 13577380161131920359472) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 15033171992) (lf 1335431) (lf 1335431)) (lf 1360112928808026126) (lf 133605361361107) (lf 134706483716275)) (node (node (lf 927837190414786698) (lf 13825917006) (lf 927837190414786698) (lf 927837190414786698)) (lf 66524279119897) (lf 1117015867454554312) (lf 16980476124)) (node (node (lf 102814874558611) (lf 133055940280416) (lf 102814874558611) (lf 102814874558611)) (lf 127007486189767) (lf 53332555800657) (lf 3359035)) (node (lf 96218610196615) (lf 44535523139655) (lf 9150634525732254580904) (lf 3244397))) (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 132503030849709) (lf 16443416787) (lf 139104664576181)) (node (node (lf 1812127763) (lf 15369453626) (lf 1812127763) (lf 1812127763)) (lf 1414163272302936090) (lf 120960977551514) (lf 3293443)) (node (node (lf 990878240020267148) (lf 138553901154406) (lf 990878240020267148) (lf 990878240020267148)) (lf 7047159881) (lf 1859683) (lf 3342663)) (node (lf 15637749927) (lf 114363102445710) (lf 68727060930667) (lf 3309941))) (node (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (lf 63225878437907) (lf 119311441748167) (lf 1990839)) (node (node (lf 15944596496403) (lf 13825253454) (lf 15944596496403) (lf 15944596496403)) (lf 11658617006051033448476) (lf 68725718556701) (lf 3211543)) (node (lf 53328528777241) (lf 99739700883462732043010058) (lf 57731273482311) (lf 3424599)) (node (lf 102816082665643) (lf 62128917192721) (lf 139104396091565) (lf 3441023))) (node (node (node (lf 5301739535) (lf 102266258800686) (lf 5301739535) (lf 5301739535)) (lf 4094107701) (lf 66526426865689) (lf 16712016057)) (node (node (lf 31337759301641) (lf 136353804124246) (lf 31337759301641) (lf 31337759301641)) (lf 1745101) (lf 139103322218653) (lf 3211559)) (node (lf 434221) (lf 5436448843) (lf 62129454243913) (lf 3514795)) (node (lf 7315267629) (lf 8855446076609906966728) (lf 132506789224625) (lf 126453501706256)))) (node (node (node (node (lf 89070240874630) (lf 15704342552) (lf 89070240874630) (lf 89070240874630)) (lf 792729753094504590) (lf 133605361344659) (lf 133605898215603)) (node (node (lf 82208726765350394861289480) (lf 1491045) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12416639145) (lf 51133398212635) (lf 8658067577)) (node (node (lf 120409073885339) (lf 15705350250) (lf 120409073885339) (lf 120409073885339)) (lf 118211393151111) (lf 106389051217826615441096736) (lf 3244349)) (node (lf 8486322024707362447522) (lf 12322848423588720623686) (lf 1630362445917470794) (lf 3408241))) (node (node (node (lf 22541666230281) (lf 128653330300956) (lf 22541666230281) (lf 22541666230281)) (lf 11879702673) (lf 16443482325) (lf 136905641074869)) (node (node (lf 5570256915) (lf 133053390143546) (lf 5570256915) (lf 5570256915)) (lf 12550815914) (lf 53332555817045) (lf 3482023)) (node (node (lf 1288081172622163990) (lf 138554169589866) (lf 1288081172622163990) (lf 1288081172622163990)) (lf 14564335817) (lf 1053968771944571042) (lf 3342667)) (node (lf 12416524425) (lf 44535523155985) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 13624270987) (lf 14631067738) (lf 13624270987) (lf 13624270987)) (lf 102816485367955) (lf 972895731106496662) (lf 1117025763931635894)) (node (node (lf 1677910035) (lf 131955220676686) (lf 1677910035) (lf 1677910035)) (lf 1507488) (lf 123709890977997) (lf 3359007)) (node (lf 123705863938193) (lf 129206509478091) (lf 1612345848116297766) (lf 3359067)) (node (lf 129205167055019) (lf 123709085573321) (lf 9298240007367613317292) (lf 3309953))) (node (node (node (lf 3154239495) (lf 119858445107246) (lf 3154239495) (lf 3154239495)) (lf 16443154611) (lf 66526426767385) (lf 2072701)) (node (node (lf 1269787) (lf 15369715802) (lf 1269787) (lf 1269787)) (lf 1630279) (lf 9298154428528259072156) (lf 3408175)) (node (lf 1482921) (lf 7315529805) (lf 66528037642313) (lf 3359079)) (node (lf 11879686285) (lf 1728595) (lf 132506722107568) (lf 136349106503696)))) (node (node (node (node (lf 2617368583) (lf 16912449560) (lf 2617368583) (lf 2617368583)) (lf 96218677297294) (lf 1744981) (lf 66528306159701)) (node (node (lf 97316511015053) (lf 16107618416) (lf 97316511015053) (lf 97316511015053)) (lf 1116994424628740264) (lf 12765570287405265141786) (lf 8658034785)) (node (node (lf 981870491076804746) (lf 16242221170) (lf 981870491076804746) (lf 981870491076804746)) (lf 1035941177416278150) (lf 123709890961617) (lf 3178821)) (node (lf 3288670247) (lf 114912858300615) (lf 130307900334251) (lf 3506545))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (lf 16174686381) (lf 48934106587207) (lf 9150688575524852891828)) (node (node (lf 12013707411) (lf 14630469699) (lf 12013707411) (lf 12013707411)) (lf 102816283967642) (lf 51133398294557) (lf 3391755)) (node (node (lf 1318945) (lf 136355683172466) (lf 1318945) (lf 1318945)) (lf 8560262142083443769480) (lf 860261) (lf 3490127)) (node (lf 32438747504683) (lf 53331750412305) (lf 110016824881924623227781164) (lf 3219847))) (node (node (node (lf 15944059559947) (lf 15704809578) (lf 15944059559947) (lf 15944059559947)) (lf 133603213598867) (lf 48934106603545) (lf 13872528070710125199448)) (node (node (lf 5838659603) (lf 119861129461846) (lf 5838659603) (lf 5838659603)) (lf 614467) (lf 121510733455517) (lf 3490079)) (node (lf 319523) (lf 129207314800843) (lf 15638257831) (lf 3490139)) (node (lf 8633913991695816810658) (lf 123709085573265) (lf 13577380161132188991568) (lf 95667175669776))) (node (node (node (lf 113809185431691) (lf 126455514972206) (lf 113809185431691) (lf 113809185431691)) (lf 101717107957927) (lf 136904298930391) (lf 14020102025498824900668)) (node (node (lf 6107144219) (lf 133055537627226) (lf 6107144219) (lf 6107144219)) (lf 56630687948871) (lf 794719) (lf 3522863)) (node (lf 1876149) (lf 15906480331) (lf 108807751488355205353373736) (lf 3309929)) (node (lf 1433647) (lf 63228026216531) (lf 63228563054643) (lf 1335320))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825064984) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417126) (lf 102158438020455122562727954) (lf 16443662563)) (node (node (lf 113811198697607) (lf 138550143057966) (lf 113811198697607) (lf 113811198697607)) (lf 12282388631) (lf 1117015867454570708) (lf 139104597410012)) (node (node (lf 6107127819) (lf 126458870415456) (lf 6107127819) (lf 6107127819)) (lf 98531217785703672605851654) (lf 778327) (lf 3309875)) (node (lf 10846892702916925472774) (lf 15906611405) (lf 136905372803241) (lf 3457387))) (node (node (node (lf 10134610055) (lf 102265050841116) (lf 10134610055) (lf 10134610055)) (lf 62125695672337) (lf 7852499029) (lf 112434676557187076642734132)) (node (node (lf 6493974569610265067656) (lf 117660227125306) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439015923739) (lf 120960977617098) (lf 3195139)) (node (node (lf 121506840682637) (lf 131956831289446) (lf 121506840682637) (lf 121506840682637)) (lf 7047028807) (lf 123709823844512) (lf 3342661)) (node (lf 7046897705) (lf 936862535504150670) (lf 1062978719843958954) (lf 3473779))) (node (node (node (lf 5033385995) (lf 12482723875) (lf 5033385995) (lf 5033385995)) (lf 1466419) (lf 12617996333166656897046) (lf 2039991)) (node (node (lf 12013756563) (lf 117661569302606) (lf 12013756563) (lf 12013756563)) (lf 68723570860061) (lf 68725987057741) (lf 3522833)) (node (lf 6509830169) (lf 50033081278475) (lf 1941733) (lf 3342675)) (node (lf 58827831861259) (lf 62128917192777) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 66526426882073) (lf 16712114393)) (node (node (lf 117659959222418) (lf 128657222615126) (lf 117659959222418) (lf 117659959222418)) (lf 1679561) (lf 123709890928797) (lf 3309861)) (node (lf 1400995) (lf 1053955576194228362) (lf 1044962122311188646) (lf 3408225)) (node (lf 4094009387) (lf 123709085524113) (lf 132507057856721) (lf 119856431841296)))) (node (node (node (node (lf 1204363) (lf 827416) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 120410819158163) (lf 134706483585203)) (node (node (lf 927837190414786694) (lf 14362787926) (lf 927837190414786694) (lf 927837190414786694)) (lf 66524279021593) (lf 1794139) (lf 139104597410012)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (lf 113812943986823) (lf 70925010313297) (lf 3391803)) (node (lf 127005338443943) (lf 44535523139599) (lf 9150666052578913616040) (lf 3309933))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 11879702697) (lf 14295916693) (lf 134706483601589)) (node (node (lf 3422740499) (lf 126456320278586) (lf 3422740499) (lf 3422740499)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3326211)) (node (node (lf 1812127759) (lf 131957099724906) (lf 1812127759) (lf 1812127759)) (lf 14027399367) (lf 63229100089443) (lf 3162443)) (node (lf 12416589993) (lf 113813011087502) (lf 62129722712141) (lf 3252619))) (node (node (node (lf 13624254603) (lf 14362001443) (lf 13624254603) (lf 13624254603)) (lf 11289668610479358230546) (lf 14564384979) (lf 1892567)) (node (node (lf 117108525670547) (lf 15369617486) (lf 117108525670547) (lf 117108525670547)) (lf 11658900734476825231388) (lf 68725718491165) (lf 3424537)) (node (lf 53328528777233) (lf 99740291179273090748661770) (lf 57731273482279) (lf 3473751)) (node (lf 129204361732267) (lf 123709085573325) (lf 139104127393965) (lf 3473791))) (node (node (node (lf 43433863553039) (lf 11677491246) (lf 43433863553039) (lf 43433863553039)) (lf 7852204085) (lf 66526963769417) (lf 16711884985)) (node (node (lf 48929945346057) (lf 138552827412566) (lf 48929945346057) (lf 48929945346057)) (lf 1876173) (lf 139103053717661) (lf 3309863)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 62129454243881) (lf 3539297)) (node (lf 7315365933) (lf 8265082710607389065360) (lf 132506990739664) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 16107044888) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 981902380739747986) (lf 1099011914909499570)) (node (node (lf 82209907429036952849072140) (lf 1876150) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16711622839) (lf 12765570287955625001034) (lf 8658067569)) (node (node (lf 120409073868947) (lf 16107044965) (lf 120409073868947) (lf 120409073868947)) (lf 127007486173319) (lf 106390194929471084095537184) (lf 3309885)) (node (lf 8486285992611741450374) (lf 12322848423588720623630) (lf 1630362445917470762) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 131951865233436) (lf 40133852274697) (lf 40133852274697)) (lf 16174686383) (lf 14832803989) (lf 139104664330421)) (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (lf 12550815898) (lf 53332555817037) (lf 3514795)) (node (node (lf 1288081172622163982) (lf 133057014022256) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 15638077641) (lf 1089997568963535010) (lf 3408207)) (node (lf 15637881001) (lf 53331750412361) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 11476885643) (lf 15033172003) (lf 11476885643) (lf 11476885643)) (lf 133603213615283) (lf 1777753) (lf 2039929)) (node (node (lf 1677910023) (lf 133054732320846) (lf 1677910023) (lf 1677910023)) (lf 1441952) (lf 139103322218715) (lf 3408159)) (node (lf 15100813469) (lf 113813212455051) (lf 1612345848116068390) (lf 3391835)) (node (lf 129204361715851) (lf 132505178595529) (lf 1974385) (lf 9663873040))) (node (node (node (lf 5301723143) (lf 123156980039726) (lf 5301723143) (lf 5301723143)) (lf 12416622741) (lf 123709622509781) (lf 70926889361469)) (node (node (lf 1946378259) (lf 126458467762266) (lf 1946378259) (lf 1946378259)) (lf 47834058006599) (lf 6510338139) (lf 3440943)) (node (lf 1876137) (lf 7315628109) (lf 66528037642281) (lf 3424615)) (node (lf 15906250925) (lf 50033618231379) (lf 1990771) (lf 138548129792016)))) (node (node (node (node (lf 4764852231) (lf 10469269532) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 5973385299) (lf 66528306159669)) (node (node (lf 97317584773263) (lf 16241836146) (lf 97317584773263) (lf 97317584773263)) (lf 1531963) (lf 121510733439179) (lf 8657969249)) (node (node (lf 1286173) (lf 16643981413) (lf 1286173) (lf 1286173)) (lf 1035945575462789254) (lf 123709890961569) (lf 3195205)) (node (lf 3825541159) (lf 114912858300559) (lf 130307900137643) (lf 3539313))) (node (node (node (lf 1812062219) (lf 11677319203) (lf 1812062219) (lf 1812062219)) (lf 11879653521) (lf 48934106587159) (lf 9298262528114529304756)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (lf 33539064504349) (lf 51133398229021) (lf 3211535)) (node (node (lf 2214830105) (lf 138554706460786) (lf 2214830105) (lf 2214830105)) (lf 1663051) (lf 893029) (lf 3539279)) (node (lf 25841543503883) (lf 62127843434513) (lf 139104396091627) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 16107044899) (lf 24740957921293) (lf 24740957921293)) (lf 6863008549520194945170) (lf 53332287348809) (lf 13872528070710125199416)) (node (node (lf 5838659591) (lf 123159664394326) (lf 5838659591) (lf 5838659591)) (lf 680003) (lf 139103053766861) (lf 3522847)) (node (lf 352291) (lf 120410416439435) (lf 128108608413863) (lf 3539291)) (node (lf 8633859947400709554314) (lf 132505178595473) (lf 13577380161132188991536) (lf 12214992912))) (node (node (node (lf 96216999387271) (lf 128654538260526) (lf 96216999387271) (lf 96216999387271)) (lf 101717107957911) (lf 136903762043081) (lf 14020102025498824769596)) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (lf 47834057990151) (lf 6376087639) (lf 3178801)) (node (lf 1026919682631073954) (lf 13758980237) (lf 136905372803303) (lf 3342697)) (node (lf 26941189349415) (lf 50033618214931) (lf 1666395641519816786) (lf 11677319192))))) (node (node (node (node (node (lf 1138823) (lf 14362001432) (lf 1138823) (lf 1138823)) (lf 1360113478899417102) (lf 120410953392339) (lf 16443662547)) (node (node (lf 783705509597364358) (lf 12483739706) (lf 783705509597364358) (lf 783705509597364358)) (lf 828762948696850582) (lf 1117012018962530504) (lf 16980541676)) (node (node (lf 6107389979) (lf 128657893703776) (lf 6107389979) (lf 6107389979)) (lf 98531217821732469624815622) (lf 778319) (lf 3211577)) (node (lf 10847144904496058220550) (lf 15906480269) (lf 132506789159081) (lf 3506539))) (node (node (node (lf 11208351879) (lf 113260167282716) (lf 11208351879) (lf 11208351879)) (lf 11216124826914660876304) (lf 14564368595) (lf 139104933028083)) (node (node (lf 7674638247921714299016) (lf 119859250413626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1414163272303001642) (lf 990912328639266970) (lf 3227907)) (node (node (lf 720662262378037388) (lf 133056342933606) (lf 720662262378037388) (lf 720662262378037388)) (lf 5973352521) (lf 123709823778976) (lf 3162439)) (node (lf 11879653543) (lf 936862535504150670) (lf 129207784521898) (lf 3178869))) (node (node (node (lf 5033517067) (lf 12483584058) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 12617996333166656798742) (lf 1990887)) (node (node (lf 14161240211) (lf 119860592590926) (lf 14161240211) (lf 14161240211)) (lf 68723570810909) (lf 53332555702301) (lf 3391763)) (node (lf 6509830161) (lf 58829174300683) (lf 2007269) (lf 3359063)) (node (lf 90067113590792198824411146) (lf 53331750363153) (lf 130307900154029) (lf 3383707))) (node (node (node (lf 1140973579) (lf 16912769148) (lf 1140973579) (lf 1140973579)) (lf 4094074931) (lf 66526963769429) (lf 16712114361)) (node (node (lf 117659959222406) (lf 131955757547606) (lf 117659959222406) (lf 117659959222406)) (lf 1745097) (lf 139103322218701) (lf 3326245)) (node (lf 1466531) (lf 1053962173263995018) (lf 1908841) (lf 3440993)) (node (lf 7315234859) (lf 132505178546321) (lf 132507057856689) (lf 123154966773776)))) (node (node (node (node (lf 1335435) (lf 1875992) (lf 1335435) (lf 1335435)) (lf 97318524510351) (lf 133605361377491) (lf 16309313715)) (node (node (lf 927837190347636870) (lf 14631223386) (lf 927837190347636870) (lf 927837190347636870)) (lf 1405154423310975000) (lf 51133398278219) (lf 1056863)) (node (node (lf 102814874558603) (lf 138553498501216) (lf 102814874558603) (lf 102814874558603)) (lf 118210990497927) (lf 53332555735073) (lf 3473723)) (node (lf 100617059360903) (lf 44535523106831) (lf 1925227) (lf 3285391))) (node (node (node (lf 13356032135) (lf 15369207836) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 14832836821) (lf 139104933028053)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 102816351084699) (lf 120410617757850) (lf 3350935)) (node (node (lf 1288047087359016974) (lf 133056611369066) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 14564270279) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 11879653513) (lf 1712209) (lf 62129722712109) (lf 3375481))) (node (node (node (lf 10403045515) (lf 14362632278) (lf 10403045515) (lf 10403045515)) (lf 11289920812058490978322) (lf 14564384967) (lf 1892535)) (node (node (lf 116558702747794) (lf 126457662455886) (lf 116558702747794) (lf 116558702747794)) (lf 12416589985) (lf 105181121517887267174711324) (lf 3244315)) (node (lf 53328528744465) (lf 99740291233316286277107722) (lf 57731273252903) (lf 3490135)) (node (lf 129205167038635) (lf 132505178595533) (lf 8855504637150434525356) (lf 3506559))) (node (node (node (lf 3154239499) (lf 113261375242286) (lf 3154239499) (lf 3154239499)) (lf 7852236853) (lf 53332287234073) (lf 136905641238745)) (node (node (lf 48932092846103) (lf 123159932829786) (lf 48932092846103) (lf 48932092846103)) (lf 1876181) (lf 139103053652125) (lf 3309867)) (node (lf 1482915) (lf 7315497035) (lf 66527500755017) (lf 3162467)) (node (lf 11879686315) (lf 8855378520966094717072) (lf 132506990739632) (lf 131951059927056)))) (node (node (node (node (lf 4764803079) (lf 16241279000) (lf 4764803079) (lf 4764803079)) (lf 96768768688270) (lf 1089988771796639890) (lf 2007157)) (node (node (lf 82209907429036952849072136) (lf 15436529766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16711622837) (lf 12765570287955625000986) (lf 8658067553)) (node (node (lf 120409073868939) (lf 16108003440) (lf 120409073868939) (lf 120409073868939)) (lf 1035945575865450695) (lf 106390194929471084095471648) (lf 3350935)) (node (lf 8486322021408760414342) (lf 12322848423588720590862) (lf 1630362445917274154) (lf 3457393))) (node (node (node (lf 92368641532038) (lf 133051376877596) (lf 92368641532038) (lf 92368641532038)) (lf 132503030849681) (lf 9003002018649834406036) (lf 9298276040563618513108)) (node (node (lf 82814444134824463330082835) (lf 138550948364346) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550750362) (lf 68725987057755) (lf 3547567)) (node (node (lf 1288081172622131214) (lf 136355548954736) (lf 1288081172622131214) (lf 1288081172622131214)) (lf 15638143177) (lf 1089999767986790562) (lf 3440975)) (node (lf 15637749897) (lf 44535523123217) (lf 110016382146554406048989228) (lf 3473785))) (node (node (node (lf 13624369291) (lf 15033720928) (lf 13624369291) (lf 13624369291)) (lf 102816619585683) (lf 53332287348821) (lf 66528306077785)) (node (node (lf 5838675991) (lf 136353267253326) (lf 5838675991) (lf 5838675991)) (lf 12349472928) (lf 123709890977949) (lf 3440927)) (node (lf 15100813457) (lf 129207314784459) (lf 1612345298024710182) (lf 3440987)) (node (lf 129205167022219) (lf 114912858284177) (lf 62129722695761) (lf 85771570872336))) (node (node (node (lf 5301985295) (lf 11677769774) (lf 5301985295) (lf 5301985295)) (lf 16443187381) (lf 136903762043093) (lf 68727329366109)) (node (node (lf 1946378251) (lf 128657491050586) (lf 1946378251) (lf 1946378251)) (lf 56630151028807) (lf 6510338135) (lf 3457327)) (node (lf 1482925) (lf 14027432139) (lf 108807456308923179341512744) (lf 3457383)) (node (lf 15906218125) (lf 63227757764691) (lf 64329148555347) (lf 10469212184)))) (node (node (node (node (lf 2617434119) (lf 10940022812) (lf 2617434119) (lf 2617434119)) (lf 26941189365777) (lf 6241820755) (lf 68727329415221)) (node (node (lf 114909770817679) (lf 16644489336) (lf 114909770817679) (lf 114909770817679)) (lf 33539064487979) (lf 121510733439131) (lf 14167680481138641338464)) (node (node (lf 51129237020685) (lf 16644874360) (lf 51129237020685) (lf 51129237020685)) (lf 1646665) (lf 123709890896033) (lf 3227973)) (node (lf 7046766631) (lf 114912858267791) (lf 129758144512202) (lf 3359091))) (node (node (node (lf 2885804043) (lf 11678277678) (lf 2885804043) (lf 2885804043)) (lf 16174686377) (lf 48934106488855) (lf 2040051)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 68723570860085) (lf 68725718605853) (lf 3244303)) (node (node (lf 2214830097) (lf 138555109113976) (lf 2214830097) (lf 2214830097)) (lf 50033081294923) (lf 958565) (lf 3162451)) (node (lf 58827831877675) (lf 62128917192781) (lf 132507057873101) (lf 3391869))) (node (node (node (lf 918820095555379338) (lf 16107462768) (lf 918820095555379338) (lf 918820095555379338)) (lf 8929061901273753084066) (lf 66526963769431) (lf 13872528070710125068344)) (node (node (lf 10256777027746147745798) (lf 14362124374) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 811075) (lf 121510733389981) (lf 3178789)) (node (lf 417827) (lf 129206509461643) (lf 15504007367) (lf 3244381)) (node (lf 8633913990596238000266) (lf 132506252353741) (lf 13577312604388730732592) (lf 102264245534736))) (node (node (node (lf 113809185431687) (lf 131953073193006) (lf 113809185431687) (lf 113809185431687)) (lf 12416639155) (lf 136904298930389) (lf 14020102025498287898684)) (node (node (lf 3959644179) (lf 138553095848026) (lf 3959644179) (lf 3959644179)) (lf 56630151012359) (lf 6376087631) (lf 3244337)) (node (lf 1368103) (lf 14832771277) (lf 132506789404873) (lf 3359083)) (node (lf 26941189349391) (lf 63227757748243) (lf 1666395641519816754) (lf 1490968))))) (node (node (node (node (node (lf 1204359) (lf 14630469656) (lf 1204359) (lf 1204359)) (lf 1360113478899384334) (lf 118211795902611) (lf 16443662515)) (node (node (lf 927820697673220230) (lf 1491011) (lf 927820697673220230) (lf 927820697673220230)) (lf 1515577) (lf 1117015867454570696) (lf 16980541660)) (node (node (lf 85232590957988797898440714) (lf 131956428636256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 118211393167559) (lf 1843297) (lf 3326265)) (node (lf 100617059377319) (lf 1695823) (lf 9150666052579048063144) (lf 3539307))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 11879702701) (lf 14832804051) (lf 139104664576213)) (node (node (lf 7674638256168252850312) (lf 123157785346106) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1414163272303001626) (lf 120960977617050) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 136354877866086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7047094345) (lf 123709555343520) (lf 3211591)) (node (lf 12416524455) (lf 114363102478478) (lf 1941613) (lf 3277173))) (node (node (node (lf 80396297311661228071944203) (lf 13825064995) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 63225475784723) (lf 12617996332616565440534) (lf 1990871)) (node (node (lf 14161436819) (lf 123159127523406) (lf 14161436819) (lf 14161436819)) (lf 68723570745373) (lf 68725987057693) (lf 3424531)) (node (lf 18143888220177) (lf 58829979607051) (lf 1892455) (lf 3408215)) (node (lf 90068884532266470469812234) (lf 62127843385361) (lf 139104396091597) (lf 3408255))) (node (node (node (lf 3154255887) (lf 12215238702) (lf 3154255887) (lf 3154255887)) (lf 7852171315) (lf 53332287332377) (lf 16712016089)) (node (node (lf 31337759301653) (lf 133055269191766) (lf 31337759301653) (lf 31337759301653)) (lf 1876169) (lf 123709890863261) (lf 3162407)) (node (lf 1859747) (lf 1679437) (lf 66528037642343) (lf 3490145)) (node (lf 4094042157) (lf 132506252353681) (lf 132507057660081) (lf 15369109520)))) (node (node (node (node (lf 1335443) (lf 15435874328) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 120410953375891) (lf 16309182643)) (node (node (lf 1187857) (lf 15033876576) (lf 1187857) (lf 1187857)) (lf 12416639157) (lf 51133398278171) (lf 25636634718)) (node (node (lf 120407060603019) (lf 15436914790) (lf 120407060603019) (lf 120407060603019)) (lf 127008023109831) (lf 106390194929471084095537232) (lf 3522875)) (node (lf 127005875364007) (lf 43435743043599) (lf 59930564976683) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 126454307012636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849705) (lf 16443449557) (lf 139104933028021)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 102816283967642) (lf 1810525) (lf 3416479)) (node (node (lf 10551960966120767406094) (lf 136355146301546) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 15638012103) (lf 133606435250403) (lf 3244363)) (node (lf 15637815465) (lf 53331750412365) (lf 68726792478765) (lf 3408249))) (node (node (node (lf 11476787339) (lf 14630469667) (lf 11476787339) (lf 11476787339)) (lf 102816619602099) (lf 14430134471) (lf 1761463)) (node (node (lf 1237015) (lf 128656685744206) (lf 1237015) (lf 1237015)) (lf 1507504) (lf 123709890978005) (lf 3375389)) (node (lf 10805813393) (lf 120410416455883) (lf 1612345848116297798) (lf 3539287)) (node (lf 102816082649227) (lf 114912858316945) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 5301723147) (lf 117659421818926) (lf 5301723147) (lf 5301723147)) (lf 12416622771) (lf 66526963769369) (lf 1121530463204868280)) (node (node (lf 84628054252200188107210760) (lf 14630559834) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 125358554317000) (lf 8265136760400524181660) (lf 3359023)) (node (lf 1417385) (lf 6241787981) (lf 66527500754985) (lf 3309923)) (node (lf 15906218155) (lf 8855446076609772716176) (lf 132506990543024) (lf 133050571571216)))) (node (node (node (node (lf 1543626759) (lf 16643981336) (lf 1543626759) (lf 1543626759)) (lf 96768768655502) (lf 1089990970819895442) (lf 68727597867123)) (node (node (lf 88520417992845) (lf 15704965226) (lf 88520417992845) (lf 88520417992845)) (lf 16711622825) (lf 12765570287955624935450) (lf 8658034801)) (node (node (lf 837755303000948874) (lf 16241279077) (lf 837755303000948874) (lf 837755303000948874)) (lf 963883583378350214) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 1384489) (lf 12322848423038629232654) (lf 1630361895557480490) (lf 3482023))) (node (node (node (lf 109962438246537) (lf 136349911810076) (lf 109962438246537) (lf 109962438246537)) (lf 11879686289) (lf 1761367) (lf 9298276040563618513076)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 102816283967642) (lf 53332555816989) (lf 3383707)) (node (node (lf 1288081172219478030) (lf 138554572243056) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 14564270217) (lf 827491) (lf 3457359)) (node (lf 1400875) (lf 62128917192783) (lf 110016824868412175078228012) (lf 3187075))) (node (node (node (lf 13624500363) (lf 15436374118) (lf 13624500363) (lf 13624500363)) (lf 133603213631667) (lf 66526426882133) (lf 66528306077753)) (node (node (lf 47830433718279) (lf 138552290541646) (lf 47830433718279) (lf 47830433718279)) (lf 581699) (lf 139103053766869) (lf 3473695)) (node (lf 123156108116112) (lf 120410282221707) (lf 15638257863) (lf 3473755)) (node (lf 6862972516324592599178) (lf 132506252353743) (lf 62129454063665) (lf 10939924496))) (node (node (node (lf 81605370723237347941498886) (lf 15369355310) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1098979476296319124) (lf 123709622509769) (lf 14020102025498824900700)) (node (node (lf 3959660571) (lf 131956025983066) (lf 3959660571) (lf 3959660571)) (lf 56630687899719) (lf 6510338127) (lf 3506479)) (node (lf 1876141) (lf 14832738507) (lf 108807751456828358694338600) (lf 3211625)) (node (lf 1062946280693907596) (lf 63228026200147) (lf 64329148424243) (lf 286744)))) (node (node (node (node (lf 4764917767) (lf 95667980976156) (lf 4764917767) (lf 4764917767)) (lf 62125695688749) (lf 7852433491) (lf 68727597867061)) (node (node (lf 97317584773257) (lf 16912924796) (lf 97317584773257) (lf 97317584773257)) (lf 33539064487963) (lf 121510733373595) (lf 3162371)) (node (node (lf 85835946946058649289785356) (lf 16913309820) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 5436416071) (lf 123709622460577) (lf 3260741)) (node (lf 3825606697) (lf 113813078204559) (lf 129758144512170) (lf 3391859))) (node (node (node (lf 5033287691) (lf 1490979) (lf 5033287691) (lf 5033287691)) (lf 16174686353) (lf 47834326425623) (lf 2040039)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 33539064438813) (lf 68725987057749) (lf 3457297)) (node (lf 6509830173) (lf 58829979623499) (lf 1876195) (lf 3277139)) (node (lf 32438747488267) (lf 53331750395921) (lf 132507057873069) (lf 3416479))) (node (node (node (lf 918828891648401546) (lf 16241680498) (lf 918828891648401546) (lf 918828891648401546)) (lf 8929043885775664726162) (lf 53332287348761) (lf 13872496542763149099064)) (node (node (lf 100065692762246) (lf 15369683030) (lf 100065692762246) (lf 100065692762246)) (lf 630857) (lf 139103053766813) (lf 3195173)) (node (lf 811043) (lf 129207314768011) (lf 15504007335) (lf 3318163)) (node (lf 1417261) (lf 123709085556881) (lf 13577380161132188794928) (lf 113259361976336))) (node (node (node (lf 113811198713999) (lf 133052584837166) (lf 113811198713999) (lf 113811198713999)) (lf 12416639143) (lf 136904298930377) (lf 14020088509751603462204)) (node (node (lf 6107127827) (lf 15033213024) (lf 6107127827) (lf 6107127827)) (lf 56630687883271) (lf 778331) (lf 3162419)) (node (lf 56628003282983) (lf 15906513101) (lf 132506789404841) (lf 3391851)) (node (lf 26941189316623) (lf 63228026183699) (lf 1666395641519685682) (lf 12482723864))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fe1db84f70721 0x250616b82dd0a9d 0x250e0ac815f0aa1 0xe9a4a2c33105dd) (w 0x153a4a3c3ab0656 0x19c102494985e2 0x1dc63e287709297 0x242a4a6c7c50da1)) (q (w 0x203a4a7c9030ace 0x11bc409495188de 0x4c24a9c935120e 0x13c0424955820a) (w 0x25661e783a692af 0x254649389511205 0x1ec24adc0f10565 0x1ecc3c9495d8f66))) (q (q (w 0x1f14377495f8f62 0x25863d987648ddf 0x13e428b49638f62 0x259e2b3865892cb) (w 0x1a3a4b4c94d0ec1 0x1f0a4b5c6b70f86 0x25b63b087c38f8a 0x25c628b896f8d1e)) (q (w 0x259c2a787710f59 0x1f1438449738ace 0x248c1e487e892eb 0x25e6358877492ef) (w 0x1f0c3d6497b8aaa 0x259c4bec68f0f87 0x2606237880492ff 0x25124c1c3590945)))) (q (q (q (w 0x261e1d4898586ea 0xbba4c4c7c50f1d 0x1b6a1e7c3cf07aa 0x1eac3c446db8d6a) (w 0x16de17085b70e3a 0x862360c7690d81 0x118c404498b83a2 0x263e12b82b0931b)) (q (w 0x1acc4c8c7cd0d1d 0x1e5c36b49938db2 0xbc41d549958dea 0x266617883a8932f) (w 0x266e1e4814d0a2d 0xeaa4cec1050265 0x7041024987930e 0x59412c8010933f))) (q (q (w 0x1bfe3db86fe9343 0x1a4430f82bd0cf1 0xc641e682ee8c3f 0x1442d049a38656) (w 0x265409949a5842a 0x96e137825a934f 0x17aa4d4c1ef0d09 0x10944c249ab8b76)) (q (w 0x12a425385230a4a 0x26be2dd859c935b 0x1d8e3de87bf0ec5 0x424d8c3d70a4d) (w 0x1da43b349b3909a 0x26de3cb8736936b 0x149a4dcc23d05a9 0x1da439c49bb87c2))))) (q (q (q (q (w 0x1d424dec6f70e73 0x1efc38547518f8a 0x424e0c6d3137f 0x2194008485190a2) (w 0x215642a80109387 0x1c8a422c8450021 0x271637282e10d5a 0x13844e3c3d105dd)) (q (w 0x2726291852709ca 0x271a4e5c30f0741 0x1f2434749c789a2 0x139427082ee939b) (w 0x27460f982d2939f 0xd3c25449d38d12 0x1ac437a49d589b6 0x275e1e582ee8deb))) (q (q (w 0x230a4ecc50311d5 0x22324edc5050a06 0x1a0a4eec88b09f6 0x1d224efc5430a8a) (w 0x278e36a89e18f66 0x1f143a249e5888a 0x1b464c486d08e8b 0xbbc31c837f0d05)) (q (w 0x2106420801093cf 0x1cd237cc6b50df1 0x89c169473593c2 0x27ae26d82ee93d3) (w 0x223c445845d1139 0x27be3df87bc93db 0x5ea359c6b30db1 0x247c4328883044e)))) (q (q (q (w 0x27ce4f2812e93e3 0x27c64f8822b1105 0x213646f884d02f5 0x1a124fac71905c1) (w 0x5ea4fbc5430a8a 0x1b92432c91f10ca 0x12a2356c16b0d5a 0x14c15846e586b6)) (q (w 0x74410949f98566 0x27f611982ce93f7 0x1d4a4ffc3e1139d 0x280e3a38a018f7e) (w 0xc1c1d44a05892a 0x24d41198880940f 0x2262504c6930d22 0x27fe449889f13fe))) (q (q (w 0xe54505c9b70dad 0x1a54348890a941b 0x1a5c34d890a941f 0x223c34c889c9423) (w 0x28564bc874a9427 0x4d250bc23905a5 0x21ba506c86d141a 0x1440424a198a06)) (q (w 0x237a50dc3a90742 0xddc1774a1d8a06 0x4d250fc5250742 0x288e4378a2193ca) (w 0x21b2512c3cb143d 0x13fc46c4a278a0a 0xd6c2514a298a06 0x17bc0f782129457)))))) (q (q (q (q (q (w 0x154a516c3d70452 0x140c47445538ace 0x20f641e8010945f 0x2412424c8490021) (w 0x3e44764a318a56 0x265409a4a339056 0x268c2f84a35840e 0x64e0b081929347)) (q (w 0x17bc2f683330b11 0x61c1158216946f 0x22ac07b882e9473 0x1f363b487cc9477) (w 0x264c09a46d98db2 0x241c34c8934947b 0x93c1584a119422 0xcc419a85f0947f))) (q (q (w 0x1e5635887949483 0x11744404a438bc2 0x12f44764a4590de 0x1742523c82b121a) (w 0xfba524c54306fe 0x1df2525c2e505d2 0x293e3d68a4d8f8a 0xaa2528c3130751)) (q (w 0xa62529c2c30382 0x114252ac16f02ea 0x1ecc3d04a5787e2 0xeac1ba83648f43) (w 0x26243be4a598752 0x164c52dc5db1313 0x236c327888e94bb 0x1f143ce4a5f8a06)))) (q (q (q (w 0x1f162d385ec8f3b 0x17c42f6837f0b9d 0xea2530c1730366 0x26242c94a638622) (w 0x12b41bb836294cb 0x69c0c84a67894e 0x164452687ba94d3 0x29b63ce878e94d7)) (q (w 0xeaa537c2430561 0x13e452f4a718622 0x29ce3d6866094bf 0xea24c4c9890b29) (w 0x150c2e74a75875a 0x29e613782b294ef 0x1a7a3d7c9ef0f5d 0xc36e8a7b8f6e))) (q (q (w 0x186432e4a7d82d6 0x1e7e3df879e94ff 0x8223cec79d0f59 0x192c4744a818382) (w 0x19044704a83924e 0x239a541ca830c7e 0x23a2542c63d0c82 0x2a1654289390c8e)) (q (w 0x2a1e445864911cd 0x2a2632786471135 0x1a7c0014a8b950e 0xcac18d469f8d42) (w 0x76c0f682ce8d43 0x1adc3be8592951b 0x1e464f787908efb 0x17fa547c02b0751))))) (q (q (q (q (w 0x1a841d34a918c2e 0x7b40ee46a18756 0x2a563df86f09527 0x2a4e10c8a93042d) (w 0x2a4c0b081630431 0x6460b081909527 0x220254bc23d059d 0xbba54cc8b30382)) (q (w 0xe842e88a9b87a6 0x12a422784050706 0x1ad43874a9d895a 0x1c3e30b867a8d6b) (w 0x2a7e0b3853f0a65 0x19da4bac9750f75 0x1542d24aa1898e 0x169c33c4aa380a6))) (q (q (w 0x2a9e1ac83aa954b 0x16942ce81ef1539 0x192c3238a9f06b2 0x17bc19983ea953b) (w 0x1442d243eb8bda 0x159c5394aa9809e 0xf2411085e094e7 0x2ab62b386609557)) (q (w 0x1a0a557c5bb0b3d 0x18543434ab18c2a 0x2ad61e485e09567 0x222a55bc5bb0d05) (w 0x2aee3218ab98c82 0x2af631f863d0a65 0x2afe324864d0a65 0xeac1d3830707dd)))) (q (q (q (w 0x27ae26b89ea87df 0x103c2564ac18946 0x10bc31c4ac38226 0x2b1e1388686958b) (w 0x2ac2564c1b70561 0x129a558c5fb0b4e 0x27ac5154acb8226 0xd6c1d5844f060e)) (q (w 0x128c18389ea9457 0x1e5c3c14acd8756 0x2b460d28214959f 0x1dfa569c0530431) (w 0xb342f84ad58f7e 0x2b66214841495af 0xea256dc291059d 0x179c2e64add87a6))) (q (q (w 0x2b86295859695bf 0x2a0e541852b1509 0xa92542c5a70d11 0x15f42f542a58d6a) (w 0x1dfe54a877e95c7 0x17aa54ac597040a 0x10c43444ae58b4e 0x1cf63db873c95cf)) (q (w 0x1edc3954ae98e32 0xb841a487190e57 0x2bb630b88d695d7 0x14824e3c4cf138d) (w 0xd642564aef87ae 0x2bce316868695e3 0x19f257ac21b0bbd 0x10342564af78b52))))))) (q (q (q (q (q (q (w 0x2bee2d485de95f3 0xeaa3b9c7b30ee5 0x13441774afd861e 0x2c0626884a295ff) (w 0xe82581c42d05dd 0x6bc2c44b05860e 0xbba583c5eb0bde 0x11dc1774b09885e)) (q (w 0x11fc1774b0b88e6 0x2c3e19682ee961b 0xddc24d8b0b08a1 0x80c2a585929623) (w 0x1e3c37887830bb6 0x1c3435b86af0d62 0x16a415487090e16 0x1abe0e0868d0586))) (q (q (w 0x1972358c4cf15fd 0x2ac42c846b788c6 0x1c360e982188e13 0x275a3c1cacf0b29) (w 0x1bd410249d787a2 0x27464e88a489563 0x42524c3d70741 0x86c16a47f98ff2)) (q (w 0x5d412082d29627 0x29ec38c4b1582e2 0xb4238cc2e10006 0x6ac14c425b84b6) (w 0x2c5e16982d114f7 0x148a58cc3e105dd 0x121458dc52706fa 0x5aa58ec2e305d2)))) (q (q (q (w 0xcc429149c5938a 0x10bc3414b1f8a4a 0x21bc27d88709643 0x14c629f85309647) (w 0x1e62592c3c90a2d 0xd641d047998ed2 0x2ca62698686964f 0x219c595c0670fb5)) (q (w 0x140c06a8130965b 0x2cc63df86d2965f 0x2cce0aa83df0a49 0x1f0e34787c30cb9) (w 0x25bc2894b358c2e 0x2ce650087c6966f 0x3ba59dc68f0926 0x14ca077c0310516))) (q (q (w 0x1c62299c6470c96 0xaa259ec33d0686 0x3dc5978b3f9382 0x128c02a83629683) (w 0x182c31c4b43894e 0x5441f64b4584e2 0xba417285210a46 0x173e1c185ce968f)) (q (w 0x16425a4c23d0bd9 0x2cc43a94b4b8b52 0x41424b89551663 0xfec1f98718969b) (w 0x1f2e3e5868e87e7 0x17c23bac7750f2e 0x11f45864b4f8aca 0x2c661ee8b18961b))))) (q (q (q (q (w 0xd045a8c0f9092d 0x17ac0f985ce96a7 0x9c41584b558be2 0x2d664b4851696af) (w 0x1fd25adc0f70261 0x125a5aec7d3027a 0x2b4410c4b5f896a 0x15402683a695a3)) (q (w 0x2d8e06a880896c3 0x1b6634786d90265 0xd2c35587150e61 0x17042ce4b658006) (w 0x1d9a5b4c35116cf 0xf0c2ec47678f32 0x50c3fd45698ad2 0x2dae15988688f33))) (q (q (w 0x1a4443e85bb1105 0x25842894b6d8d2e 0x278c09a49618e92 0x2d640984b6f8886) (w 0x2dc61db85d896b3 0x145a4f2c9e50261 0x264c0984b738766 0x2dde2578b3696eb)) (q (w 0x1a3a5bcc1a50325 0x2df63df8b7b8f8e 0x1f343a64b7f8f7a 0x264c4aa47cd8d1e) (w 0x2e0e2638b369703 0x1fea5c2c4b5166d 0x1e6459b4b8781aa 0x2e2e23787fa9713)))) (q (q (q (w 0x1ef63de87bf0f8d 0xb825c6cb7f0ced 0x6c416a47238e46 0x1d245c38444971f) (w 0x1d2634787c90f66 0x153a3e4c4630ff5 0x2e4643e85670eea 0x1fea5c9c3ad0a41)) (q (w 0x1da43a64b9588be 0x1a3c3de867c8e9b 0xaac35a87ce8f7b 0x257c2ec4b978d1e) (w 0x9c1d04b9992ce 0x25bc2874b9b874e 0x2e7e16182a6973b 0x1d525d0c3d71735))) (q (q (w 0x14923aac7b10f66 0x192443347b18272 0xe845cd831a9747 0x2e9e23c8520974b) (w 0x14823a4c2f90e91 0x19825d4c38306fe 0x159c2a74bab92fa 0x2ebe4f08442975b)) (q (w 0x1c741704bb18eca 0x2e761db8b9c8e3b 0x1e462ec87910ced 0xaa4385cb7d0e15) (w 0x2ece01283a896fb 0x2e925dac1050555 0x2ede17789d706a2 0x125a580c3551601)))))) (q (q (q (q (q (w 0x1c841704bb9820a 0x2eee27f868e8e43 0x16da4bec97d0cb1 0x4fc28941e983d2) (w 0x15540ce8578977b 0x25bc28a4bbf8a9e 0x1e5c36b81329783 0x1a41ca87378e6e)) (q (w 0x2ba657482e09787 0x12b23acc7690eb1 0x25fc43e4769822a 0x2e465c88878978b) (w 0xd825e2cbc510f1 0x2f1e2cf859d00ae 0xb42385c70b054d 0x25b428a4bc9850e))) (q (q (w 0x12524b6c4b51776 0x3ec59cc68f1672 0x149421685269777 0x2f3626789829797) (w 0xe425e7c1b3059d 0x25d433d4bd185f2 0x2f4e2bd85ea92eb 0x1efc3a980f90929)) (q (w 0x28f23a9c68f0f8e 0x12bc3a947c780d2 0x1a40994bd5903e 0x1f625ecc0f917af) (w 0x59c2984bdb80d2 0x18d62a286348a63 0x18ea31cc5450c71 0x59c29a463b8a8a)))) (q (q (q (w 0x97e0b2825e8a6b 0x7620ebc16303ad 0x58c0ee41d982c6 0x76e0b181da83bb) (w 0x18da0cac1610329 0x59412e46378a8a 0x17362a185cc84bb 0x162a2c3c5410b0d)) (q (w 0x150c2e8458b8a82 0x16262a085888ba3 0x2b12534c16114d1 0x59c55e4ac58a8a) (w 0x2afe0b38abe957b 0x14ca5a2c5451689 0x1a5c4b3453382ce 0x15d629c857492cf))) (q (q (w 0xc12310c53d0c41 0xb641a6430585ae 0xd2e16c834a869b 0x71a1a4c2d90691) (w 0x14e42bb41c782b6 0x15e629c85788aef 0x932311c53d0c45 0x574125424d82ba)) (q (w 0x60e0ac81828497 0x16d22dcc53b0b71 0xb6c20145b58a76 0x100616d84008807) (w 0x6120e2c15b0389 0xb5c181418582b2 0xc0616b83008607 0x2b7a296c15f0a59))))) (q (q (q (q (w 0x13fc4aa4adf8a86 0x2d7e2798b5e92ab 0x25ca4cdc69b1335 0x58c54649738d2e) (w 0x96e0b2825a951b 0x2d1a592c69b1649 0xb645b24b4789c6 0x2cf616c8b3c96cb)) (q (w 0xfca5c2c4f31709 0x13e45ac43f385b6 0x2f0e2828bc296b3 0x25b2512c2e31449) (w 0x277c4f344f989f2 0x279e5138a0c92db 0x2552506ca191445 0x1aa40014a238282))) (q (q (w 0x1aae35580028d53 0xa351c6a30005 0x1a9c00146a58d4a 0x11e35c80468007) (w 0x2d2353c6c50169 0x1b740b540b58d8e 0x1b1636f816a8d73 0x5aa363c6e102d5)) (q (w 0x1c6c170416b8dc6 0xb8638f82e08dbb 0x1a72347c7cf0d1d 0x1efc023469d8fa2) (w 0x1a9e3df86a6808f 0x2d2365c7b30d95 0x1e5c35f40b58f66 0x1b0e38b86c28d7f)))) (q (q (q (w 0x1c9236fc7b70ed9 0x1edc37346e18f6e 0x1b9e3dc872c8dc7 0x1b12351c7b90d45) (w 0x1ee436e46c58f72 0x1a963d586a48dbb 0x1c72363c7ab0d8d 0x1e3400147178f56)) (q (w 0xb863c682e08007 0x1aa238dc75f0e81 0x1d7c39046a98ebe 0x1c1e38a87068e3b) (w 0x42355c7150d55 0x5b4008416182c2 0x59e0b3801082db 0x420b1c1630021))) (q (q (w 0x215c008416582ca 0x1c7e42f80108e2b 0x42390c85d0021 0x218c0084725903a) (w 0x1d0642c80108e5b 0x5ea008c7d70021 0x340bd40098012 0x3e007817a801b)) (q (w 0x5ee29b82dd0a59 0x2d12296c53f0a69 0xdfc56f45358852 0x1db627f8b4c8ebf) (w 0x2e123c6c13b1681 0xbac51247978d2a 0x13e634a84f88f57 0xe823d9ca150a9d)))))))) (q (q (q (q (q (q (q (w 0x4ac1cb47b785e2 0x27844db8499088e 0x2dec4e687cb1402 0x1efe1a08bd08f73) (w 0x280439947cf90da 0xeb41eb87ce8fa3 0x5bc2c485f08f9f 0x2c1c3ebca7703e6)) (q (w 0x215e07d8b9e903b 0x2166006800902c9 0x17ba42ec3411675 0xc944e2485f8706) (w 0x15b42b789c490c7 0x1c6e38d8702942b 0xaca512c05303b5 0x2cc40994a27818a))) (q (q (w 0x26443598b2e95bf 0x110a5a2c7fb1683 0x2e163e68b4d81aa 0xe5a5cfc34f1749) (w 0x171c58347358e6a 0x3e439b839697a3 0x54c3ec881f00d2 0x2d4a5eec13902aa)) (q (w 0xd925efc9910eb2 0x2f861d483a100a2 0x17ac2f881f314ed 0x2d2c56787ca97c7) (w 0x1aaa5f2c87b10fa 0x4d45f3c0db01b2 0xf9c5ed839297d3 0x12f45a94bdb875a)))) (q (q (q (w 0x1f6406a87c697d7 0x2fbe174848497db 0x139c1ef81510a49 0x2fce355874297e3) (w 0x3400780091079 0xeec39b839297eb 0x18c099473780d2 0x2fe607c8b2e97ef)) (q (w 0x4e40a987fb103e 0x21f42d487bc97f7 0x50439b47bd90f6 0x1b542318bae97fb) (w 0x2ffe14382ce975f 0xd225f7cbef0a41 0xfc42534c01808a 0x301622180f11807))) (q (q (w 0x1784603c21b05a5 0x21c2604c7570f2a 0x13fc2ce833b16a2 0x138c40f89d11812) (w 0x16a443d851d153e 0x133c43883ad0f22 0x220c43e84af1746 0x159c43b82ef09c2)) (q (w 0x220c43f861710fa 0x21e443b82ef09c2 0x4f45e149d19746 0x302e1ff8b3c9813) (w 0x303627e8495092e 0x2f1c607c5a71719 0x2a7c43f88810c2e 0x21c41eb886d09fa))))) (q (q (q (q (w 0x1f463e884929823 0xd0427e83f90f9e 0x21ea3e7c3d710da 0x207c2578c1117be) (w 0x13844418ba309c6 0x27441eb886d09fa 0xbbc26788711102 0x1d544b349d190ee)) (q (w 0x1d561fc8463092a 0x21bc608c64f10cd 0x1fec07c87551827 0x13fc4418617103e) (w 0x21c427184af10fa 0x13845d1887f099e 0x1d5643c887705de 0x35424a8a030885))) (q (q (w 0x2c1a60ac3f908c6 0x21fc30b84af181e 0xbbc27088831746 0x22044e8875510ee) (w 0xbbc267887109fe 0xfe45ea475590ee 0x21c43aa864b10de 0x21dc17784e3099e)) (q (w 0x2c8a4e8cba310fe 0xfe43a94bd58c96 0x274260bc86f0ea7 0xbbc267875517aa) (w 0x190460b475590ee 0x138c40f84af13a3 0x21dc17784cf10e2 0x2f563aa8ba310fe)))) (q (q (q (w 0x133c5ea86411645 0x1d563aa887705de 0x21dc14a829717e9 0x2cbc59884949647) (w 0x2f5609c87fb01f2 0x144002831b0751 0x17dc24a4c1786ca 0x19ea60cc67b10ae)) (q (w 0x3e460a4c1b8bee 0x169c57a4c1d8ff6 0x307e4f1812e95eb 0x1742610c4290d0d) (w 0x16742d28c2383de 0x2fec06a8bae984b 0x304c5d7c7fb07f2 0x21fc44087550a46))) (q (q (w 0x169c2ec4c279746 0x15cc0f389c49853 0x177c33c861f0ae2 0x30ae3c787bb0bb2) (w 0x2e12616c02502c1 0x21bc1fc87fb08a6 0x21fc43b82ef08e6 0x219a613cc271746)) (q (w 0x1c743bc4c2f8c9a 0x3540a08b6e9863 0x1e7c2fd4c3388c6 0x30de2dd8bc6986b) (w 0x7ac2da871d0f15 0x1b6603486d88b6b 0x21e23c5c0690269 0x2b3c3a54c398c96)))))) (q (q (q (q (q (w 0xbe429584410b22 0x12a23a5c3f90682 0x293c5a54c3b86b2 0x293e30b852b12ce) (w 0x27ce17c806913e5 0x266622280631331 0x4e425380f11689 0xfc45c287fa968b)) (q (w 0x304443787c9168a 0x20f23e4c7550a46 0x12862508b611736 0x309c43887c91101) (w 0x2d1661788788f93 0x1fec23180d513e6 0x1a46194c3d8272 0x1ce45ed4c3f8ff6))) (q (q (w 0xfc461f4c419322 0x2f6c5058bd69887 0x2f125edc3e70fb2 0x220a622c617185e) (w 0x2cba623cc451652 0x4e45a04c498282 0x311e2298c469897 0x14940aa8c3d0fb1)) (q (w 0x129c43680f11882 0x149261ec4a30676 0x311c61e83d71896 0x21bc25387fb01e2) (w 0x1f242398425085e 0x21dc1778c2710e2 0x2e8c43f88810eaa 0x1d546088a188eab)))) (q (q (q (w 0x16cc2d889c48eab 0xb5410d85e08f93 0x1eb433082870cae 0x195e3d686590f1e) (w 0x2f52613c3f910dd 0x30f60a9881f097a 0xc0a620c0d51479 0x3092625c6ab0e52)) (q (w 0x190c4334c4d86b2 0x30623aac755189f 0x125260cc4bd01f6 0x1f62628c0f9097a) (w 0x1a3c0aa86db17b2 0x2c6c0a9881f0272 0x2f66438886d0eaa 0x314e07882430565))) (q (q (w 0x16f42f5856512f9 0x12bc42e497d8c2e 0xf744be852510f6 0x21fc3aa83f9188a) (w 0x114c60988811746 0xdfc3444c1390da 0x220c272852518ab 0x2f6443887551826)) (q (w 0x315e1bb859c9827 0x165c2c881e50b71 0x2fd643b8bf48b73 0x2fd262cc4af0d11) (w 0x2a43554c5b8c52 0xd042ca84990082 0x15d60d1857498bb 0x31863e18c5f8cb2))))) (q (q (q (q (w 0x27344ae852b0bea 0x1c5c3bb87890b72 0xd0442e83f70dba 0x16422dccb7b15aa) (w 0x21ec1a087898a56 0x17ba631c5a70b76 0x319e2dd8c65847e 0xbba634c6ab0e51)) (q (w 0x1222275c4eb09da 0x31943ec448985d2 0x143c276c3ad0772 0x2c82632c991136a) (w 0x318c61c4b21885a 0xecc1d785b898d7 0x67c32d45b98a1e 0x5ea636c5730bc2))) (q (q (w 0x9a42fe865b0ace 0x1dbc636816b04ca 0x19ec2d985b10e3a 0x1e5423584650cee) (w 0x2e743d0895d13de 0x185c4e68b7b0f96 0x16a433b4c6f876e 0x12d430b8c6f18e3)) (q (w 0x2e72637cb7b13de 0x145a639c8811716 0x177a63ac1391716 0x1e5434485a7180e) (w 0x26444da8c750f96 0x220c63984af076e 0x21ac41d888118de 0x192c5834c6f90ea)))) (q (q (q (w 0x31d65c5888098e7 0x319644185bb18c9 0x196433b856515c9 0x27344ae8c650c2e) (w 0x143c1d68b7b13de 0x5aa572c991136a 0x19ec13481a30b5e 0x2cd438e86590cee)) (q (w 0x21742dc83f70c2e 0xecc1d78ae510f6 0x25744f78c750a1e 0x26444e68b7b136a) (w 0x220441d886b10ea 0xb4a287cc6f10fa 0x5343ec85af847e 0x31ac44145b98272))) (q (q (w 0x16e4276851695cb 0x26444da8ae50ff6 0x16ec62e887a89db 0x1a2441d886b0b4e) (w 0x110417d82f30e46 0x13b443783f90886 0x2dec3a6875915aa 0x12bc43588751322)) (q (w 0x12d444184b10966 0x31d4637887d0a1e 0xcbc19585ea89db 0x17bc19985ec8a1f) (w 0x317611f85f095cb 0x2e222dcc5b90ff5 0x5c1cb4c6598ea 0x1672635c2fb088a))))))) (q (q (q (q (q (q (w 0x9ac3104c6f8a5e 0x191c43f426b8cc2 0x196263bc4ed0c43 0x123449f426b84d6) (w 0x191443c4c798882 0x31e417c8c7b90fe 0x27344c889e10e72 0x31f62768c7a98f3)) (q (w 0x169c2dd859510f5 0xecc1f9803d0d12 0x12346358391072e 0x278456a87390882) (w 0xbe44e68b7b1322 0x21bc63c887d18fa 0x12bc41d887518ee 0x319425a88830966))) (q (q (w 0x145a276cc7509da 0xdac1c84c658b72 0x5c3554c6b86de 0x31de1ca8391007e) (w 0x1d26522874910dd 0x17c42b28ab30cb1 0x25743ec84af047e 0x2cd263cc3ad139a)) (q (w 0x1ddc63d861718be 0x31e444184bf0dba 0x21d41d983af0772 0x174c522888110d6) (w 0x1d264e6895d0e92 0x317e4c889b518c9 0x2b42018c770e85 0x317a632c441088a)))) (q (q (q (w 0xd8a3a4ca450e92 0x25746304c5f86f2 0x318636e8777139a 0x15d632c85750cb9) (w 0x15d263cc14f05a5 0x19e23bbc6dd0eee 0x5ac2d985df03ce 0x1dbc0bd85fd04c6)) (q (w 0x31b432c85710e3a 0x25743d08617166a 0x1e545bd89ef139a 0x79c164476f8f96) (w 0x2cd433c8c2b04d2 0x4e416842c98c2e 0x1332636c2871857 0x3192266c7170eba))) (q (q (w 0x259c5c884410bea 0x21ac5a2854705f2 0x21bc27688811076 0x25744f083b7148a) (w 0x21f44c88739139a 0x2e1c22147498e92 0x27843a4841d0ebb 0x1d264378a45139a)) (q (w 0x17f42fd80b30801 0x16f41aa859c968b 0x31963258748970f 0x31ee0a7823f05a9) (w 0x131c40f83b90fb2 0xfc1a64c7d850e 0x14ac1a6c3950722 0x1cf463e8b450a92))))) (q (q (q (q (w 0x15b438b89f50e5e 0x21d459a86170cb2 0x27344ae87a110d6 0x12fc26189910e72) (w 0x1aac06887fa8e5f 0x1c8c099813100de 0x21ac43a83b30a1a 0x4c25f84c31076)) (q (w 0x14343cc85168a1b 0x3c402a810b107a 0x12bc20684a3094e 0x21f2206c4c7103e) (w 0xecc1db8c610e5e 0x12fc261886b10ea 0x1cbc43c450d8c2e 0x21fc21b888118ca))) (q (q (w 0x1b6c4c889b5081a 0x13b443887490d1e 0x1c4416485de8e5f 0x15c43b787170b52) (w 0x1434397887d12ce 0x103443f86170cb2 0x21d426384c3097e 0x21c4440883b10d6)) (q (w 0x25ac3a4843709da 0x27344ae868f0db6 0x26444da8b7b13de 0x4ca164c7cb0f2a) (w 0x3c42dc85170716 0x14ac2c8833b0952 0x16ec43d864b10f2 0x1d2425786890b4e)))) (q (q (q (w 0x2dec56a868f0db6 0xb244418991136a 0x1f0a1c5c4ed10e2 0x26444da851718da) (w 0xedc44184af1566 0xb24440838b10fa 0x7a2164c7490c42 0x159c2ec85e106e6)) (q (w 0xe2e2dd868883d3 0x21d42c681e910fa 0x220c257888110d6 0xdcc1b58590881b) (w 0x22045c582c889db 0x21f42dc8b368593 0x2d12164c2c9173a 0x185c638450d95d2))) (q (q (w 0x22045c582c88b73 0x188613886388593 0xaca388c33b0725 0x144a305c6870c16) (w 0x131c5de47179762 0x2f1a397c111103e 0x14be2978c6f06ee 0x26aa244c2e30911)) (q (w 0xad23a4c331066a 0x31420a410d821a 0xd54580876f8952 0x25f25cec2e909a2) (w 0xe1c1ee8bd908a6 0xb2443987551102 0x2ec658c852492fb 0x2f8a5dec4150945)))))) (q (q (q (q (q (w 0x2e744be4bd9866a 0xb24439875510fe 0x1d541ee8bee92fb 0x21c41fc885c97df) (w 0x21ec5f784af09a2 0xb24439875512fa 0x1f0a42ec87f10de 0x149c1688453050e)) (q (w 0x1f6406a878a92fb 0x25f409c81550ff6 0x220443f861710de 0x2174164887307c2) (w 0xf8634786db1106 0xf823c5c2f90881 0x311c29043e19746 0x1fec2318c4490bb))) (q (q (w 0x21fc437897d9106 0x2fb21f0c88107c2 0x2e8c1f04bed82aa 0x2fbe2d885d887c3) (w 0x311e5d884730a45 0x304e60984771375 0x3186171857d17c5 0x12a21f0cc1107c1)) (q (w 0x31543aa4c658676 0x2f1a636cb1f0a4a 0x2f7c3ca887b1852 0x2a7c1d685670f96) (w 0x192c293887d10f2 0x1d4c43784771826 0x13a4269881f10e2 0x31b425789cf09ca)))) (q (q (q (w 0x21cc1f0838710ee 0xf86440887f0592 0x12a23a9c5c70d11 0x2c0628bdf86c6) (w 0x21ca609cb43082a 0x1fec09c82c917da 0xb26608886f07c2 0x26ac5e3857d153d)) (q (w 0x2e8c16443e18b76 0x2fb662d86848593 0xbba608c63f10f1 0x308a26cc4dd09b2) (w 0x13762ce85a50706 0x12fc2618c310aed 0x145428b81a10652 0x1e544da85d90bbe))) (q (q (w 0x1c22194c7cb1322 0x129c25483f10676 0xff406c84468aef 0x308e2de859c8e13) (w 0x11d623d847505dd 0x16942e2805303ad 0x313c164447b8b3a 0x1716320886e8593)) (q (w 0x2516216837d1289 0x128a614c5bd0bd5 0x170c344476f8ede 0x21d43cc83289863) (w 0xca62a3865310d6 0x3ae04a80eb0269 0x2d9a62dc10b094d 0x18bc3434b6786aa))))) (q (q (q (q (w 0xad4061825e98db 0x1e842fd4c6f8562 0x19046094c7d939a 0x32063178bf498ff) (w 0x320e17282e90ea9 0x26aa642ca9f0b39 0xfe42e24c879632 0x16442d38c589913)) (q (w 0x323617c85c49917 0x1e2a1fbc3f71815 0x2c64614478b87f2 0x30a63e6878a9817) (w 0x21bc3fd83f91709 0x169c3424b8588f2 0x32461be82ee991f 0x1eda649c5c90d09))) (q (q (w 0xb0c60c47b78676 0x1374174876e9833 0x1145754c95989a 0xe841968ba495d7) (w 0x32662128982992f 0xc0a64dc34f0edd 0x1aac5b2872905be 0x125400f80430152)) (q (w 0xb7e22184410926 0xfc425680f10265 0xe9c17880630882 0x7bc0eb47298742) (w 0x21e4295854e993b 0x327e1d089cb05e2 0x328603e80791079 0x328e4fa872b0695)))) (q (q (q (w 0x17ec30082670c45 0x329e31682ee994b 0x260a654c5c30d09 0x2e22655c4310852) (w 0x2bcc1774cad972a 0x32be1748c9a95e7 0x21264ac3591929 0x3c45fb4cb198ba)) (q (w 0x16040278cb09967 0x2e942d283a71736 0x32d63b385de9963 0x21ba65bc4d90951) (w 0x32b64398641195a 0x110c220801f0605 0x32ee2e086889973 0xfe416f4cbd85de))) (q (q (w 0x169402783a685bf 0x10b464c4cbf86ba 0x330618483a09933 0x12a2611c3511845) (w 0x1282661c3591966 0x260c25484a1818a 0x2fdc4cb4cc586b2 0x12a41f880f10882)) (q (w 0x144a4cbc3591306 0x2e2c5c4496392c6 0x176c0f085929713 0x1c740cd816b0b5a) (w 0x186430d86610aa2 0x2f142b383c3077a 0x20ec435887510fa 0x25ac3d6878f0a56))))))))) (q (q (q (q (q (q (q (q (w 0x2dec56a89cd0ee6 0x1b743934b8b90f2 0x332617284ee998f 0x32b44408b8910e5) (w 0x32b60a782d09713 0x2c0a665c01b0605 0xd741d34b0386ee 0xc2c666cca1107a)) (q (w 0x333e65083d50752 0x334620881130959 0xbbc4acc35112b1 0x333e43b8ccf1942) (w 0x334e2a880210601 0xe8266ac3790bd5 0xf3454d4cd786a2 0xf4c2c08be29537))) (q (q (w 0xf4c5824cd985de 0x2be057869e99b7 0x16ec3a48b2105dd 0x1f5e1bc87d69643) (w 0x2c1a66eccd517c5 0x15fc5a447d78fae 0x1d143a882de99bf 0x92a16fc5130ec2)) (q (w 0x1c743d447518e02 0x3c40828b6a99c3 0x164c2b48aea96d7 0x1f2c5f28ad50f2a) (w 0x21ac43a852b16f6 0x21ec43e85a90592 0x11146658a3c95d7 0x4ca665c9cd13c2)))) (q (q (q (w 0x70c0808595007e 0x1b845f38cca99c7 0x14241e1872313ea 0x145a5f3c4c3097e) (w 0x15945f14ccb88ba 0xbc41a7854f19cb 0x29d2673c3a9074e 0x2bac61c4ce985e2)) (q (w 0x2a7c23d8c4c9873 0xd6425481110c96 0x130c25f84af1872 0x12d443884c7103e) (w 0x21b44398b891106 0xeaa23dc87f0592 0x292c41e8ca10626 0x1dbc54f80c5021e))) (q (q (w 0x260c1ac8c950952 0x1cbc6014313998a 0x1b8418188690882 0x2f9c4fa800119c6) (w 0x21ac43a85170786 0x130c25f84af1076 0x21cc5c484b510e2 0x25ac3b085a90592)) (q (w 0x2b544c8874d0d66 0xca4522400196f6 0x16a443c80010a12 0x21bc189887b15d6) (w 0xb24436887d08f6 0x21c426184bf095e 0x2e24263881f096a 0x6441887f10e6))))) (q (q (q (q (w 0x1d8436d8745132d 0xeb443985170ed6 0x21b45c484af198a 0x16fc0eb43038592) (w 0x18fc54f859d0b4a 0x10144378303148a 0x12a41778111021e 0x260c1ac83cd07a6)) (q (w 0x207c2578877198a 0x2e2425a8871098e 0xc4e164886d10e6 0x129c1a7840519b1) (w 0x18c09980f10952 0xc9c574432999ce 0x220430b8659168a 0x1dcc28b83ad0652))) (q (q (w 0x1d843d686b30f3e 0x25ac4c88b7b139a 0x21dc32588790a56 0x12fc257886b10ea) (w 0x2e2425a88710986 0x21bc43d888310e6 0x1432194c2c910da 0x1904440861708d6)) (q (w 0x21e42958b7b0f3e 0x21d443783290c96 0x12d426184bf10d6 0x21ec44188731712) (w 0x196419387768653 0x11ee3b087ad0a2e 0x153c34f832713e9 0x4cc06d843f007a)))) (q (q (q (w 0xfc425380f116ea 0x19d42fe85fb0166 0x1ca419d85970b22 0x1e7c3b98517075a) (w 0x1d84359874d15aa 0x25ac4c88b7b139a 0x21d461788790a56 0x12fc257883b10d6)) (q (w 0x2e2425a88710986 0x21ec164886d10e6 0x444183130652 0xec057450d90fe) (w 0xbfc3008a3d16ea 0x1dcc5df8439087a 0x14ac5bd89cd0f3e 0x1c743bc863f10f2))) (q (q (w 0x1174522845b13ea 0x21ec19484370a1a 0x21d400085d30626 0x130c25f883b10d6) (w 0x220c43f88731712 0x9545b540019746 0x4cc4ce886910ce 0xc4e325886e815f)) (q (w 0xca66668ca114c5 0x10d2057c063015d 0x22045e28615089a 0xbbc20380cb0c82) (w 0xe9c1d48351060e 0x12bc43b8329015e 0x21b45c484b7103e 0xeb44c886b30592)))))) (q (q (q (q (q (w 0x1d8459287d90a2e 0x32e439887d12d6 0x2e2c652848d1915 0x2b5443c86710a56) (w 0x1c743d48b7b0f3e 0x21ac43a887d0786 0x2e2443984b30962 0xca4065887a8653)) (q (w 0x44b587610a2e 0x3162065c86f10e6 0x171c62c43298b76 0x2fdc1d3440797c2) (w 0x169c2c8833b0922 0xbc42a785650bd6 0x1dcc28b83ad080e 0x27343b086b315aa))) (q (q (w 0x14ac4b5899116f6 0x21e4065832910f6 0x21cc438887f0626 0xb244368b890002) (w 0xc4e32088808197 0x21bc065864118e9 0x2bc65040cb90e6 0x27d43708cb8815f)) (q (w 0x1d843a2875c880f 0x2a408186aa886b 0x2bc1d2833b0932 0x1f6400f82f10e46) (w 0x110c22083ad0786 0x1d343ac8517164a 0x25ac4c887610d66 0x21ac43a832910fa)))) (q (q (q (w 0x4164886d1076 0x21cc5c484b10966 0x21c443f80cb07f2 0x145c1e18406815f) (w 0x25ac4c887610e9a 0xb24435887510fa 0x1d14559847a8653 0x1d4c5f082f10882)) (q (w 0x174c257886b10ea 0x151c194863f1102 0x2bc5c484b30962 0x32c43f887107f2) (w 0xb2443688730002 0xeb421a85168653 0x32c1fc88730652 0x1aaa194c87110fe))) (q (q (w 0x2ac3918c8b068e 0x1104300801f05ee 0x1d3456a879f0886 0x21e4295899116f6) (w 0x21d4057887b0652 0x12cc000883b10d6 0xfe44398b890962 0x2e54438887f0196)) (q (w 0x21f2057c8730196 0x153c2b285d50bd6 0xeb41d485a705e2 0x1dcc28b8cb30b22) (w 0x27343b086b315aa 0x14ac4b5899116f6 0x129c4c1833b10f6 0x2e2425788730946))))) (q (q (q (q (w 0x21e405782c910da 0x1282065c87f185e 0x1e7c28b8577075a 0x25ac5bd876115aa) (w 0x32ca194c87b0a56 0x113c3b583ab0db6 0xeb4254886f0a2e 0x21cc66283590606)) (q (w 0xb244368b89095e 0x32c19480cb015e 0x45c484af10e6 0x21e4164886d015e) (w 0x330a065c87f185e 0xc741f7840d0da2 0x2b641778ccf0c82 0x3142dd86871956))) (q (q (w 0xd645b384a90b3a 0x19c425788771306 0x405782c910da 0x14246178a9f10f2) (w 0x2e24065842110e6 0x1954669854e8003 0x27d4370873d168a 0x21bc320888108d6)) (q (w 0x13b45ca886b10ea 0x273456a879f0ee6 0x443d852b16f6 0x2bc164848b10e6) (w 0x108443f8c2f10f2 0x1732000cb890196 0x128425140af85d2 0x2065c34f13aa)))) (q (q (q (w 0x1d9c2f040019746 0xea2181c3c9164a 0x1e6400043298616 0xfe4221400190e6) (w 0xc3c6138498874b 0x101e1d383a90676 0x21ba206c3f90881 0x185c5e244219882)) (q (w 0x11ee5d1887e886b 0xcd44408c5d188a 0x2fc42298755161a 0x21b464189d70a4e) (w 0x54444188770592 0x2684159448d8002 0x3541fc8b6e8923 0x3541788a0c8943))) (q (q (w 0x11e41a7886f0742 0x13b62298877161a 0x275c284c1530a49 0xb2443680011906) (w 0x25ac539450d90ee 0x2c2c21087fa8aef 0x149c19683a900c6 0x275c28684e70eaa)) (q (w 0xb2443680011906 0x1f643fd814110ee 0x280c2234421891a 0x105c228448d8926) (w 0xc1c50d80070046 0x40a984208a1b 0x19d63e6840c8843 0xc3c4408b070869))))))) (q (q (q (q (q (q (w 0x464189d708f2 0x114c43b82c910da 0xc3c33a886e861f 0xb8c3d5838305e2) (w 0x149c292845309e2 0x21b40008c8313ae 0x220c43888770592 0x192c5e244358842)) (q (w 0xde463946759102 0x303c18746e18742 0x220430b86750dc2 0x275c23c84771616) (w 0xb2443680011906 0x220c43884bd10ee 0xc3e2298421103e 0x21bc33ac3f917a9))) (q (q (w 0x21c425e830f0dc3 0x10d4210881f1106 0x21ec2dc8312861f 0x21f45bd89ef0b3a) (w 0x207c4418871097a 0x272c2f98a9f1752 0x148421084f106ee 0x21dc64189d7061e)) (q (w 0xc4e164886d0002 0x275c4e585f31909 0x21b443b80011906 0x1dd464f47298592) (w 0x17ac2b2872910f6 0x13c41bb8ba90626 0x275c18785210842 0xb2443688771906)))) (q (q (q (w 0x19d421a430f8002 0x207c4418871097a 0xc3e210830f10de 0x112425289931965) (w 0x14941d083a70272 0x275c58584d1069e 0xb2443680011906 0x25f4440431390ee)) (q (w 0x42688b0d086b 0xc3c189886f10ee 0xe9c03184ec8e53 0x275c586834f0ff6) (w 0xb2443680011906 0x2172276c13910ee 0x149427688810c6a 0x464189d70e52))) (q (q (w 0x17cc43b82c910da 0x2c9c5f144ed861e 0x275c3aa8335065a 0x326a31ac8771906) (w 0x13b431a872989a2 0x21b40008c830626 0xc4e18785f30592 0x2c4403180cf1479)) (q (w 0x275c18383a90742 0x21dc164886d1906 0x426887550272 0xe9c65982b489db) (w 0x164c434833b036e 0x16a429582c317ca 0x2b5464a887b0f7a 0x2a7c3478b7b0db6))))) (q (q (q (q (w 0x17cc210881f10f2 0x13b443e84af0272 0x320c4eb85270a42 0x4164886d10ee) (w 0x1086441830f0626 0x21bc210863f0869 0xc4c290852709da 0x21b443b8c8313ae)) (q (w 0x1086000830f0592 0x336454f83591961 0x10d62f988770c7e 0x17c42d2809b12ad) (w 0xe9c184832f153e 0x275c1ac8b9b0742 0x18d62f988771906 0x153c2fd84390cb1))) (q (q (w 0x27343b987a112ba 0x2d5443c85650a56 0x185c31a887b18c2 0x13b443784351102) (w 0x148426887550842 0x275c18783130a4e 0xb2443680011906 0xc3e23d888310ee)) (q (w 0xc4e09c80d50269 0x1dba210c63d10fd 0x10d6586847909a2 0x10e62298b850001) (w 0x128223dc9cf1979 0x1fec22985250272 0xea4031847710de 0x464189d7065a)))) (q (q (q (w 0x13b643b82c910da 0xcec27684af1675 0xcb443783a107f2 0x320c4eb847b08ee) (w 0xc3c43b82c910da 0x2e42276c87f0002 0x101c17888790a56 0x464189d70752)) (q (w 0x18c43b82c910da 0x54c40f80f90266 0x275c4e785250272 0x21dc164886d1906) (w 0x1a3c36d8001061e 0x10e444089910eb2 0x10e61968be0880f 0x13b443d840705c6))) (q (q (w 0x21b40008c8313ae 0x21fc43888770592 0x1d544e78752880f 0x13b6000830f10ee) (w 0xb8c196874917c1 0x275c20384ed0c6b 0xb2443680011906 0x21c2203c30f10ee)) (q (w 0x207c43f84af13a2 0x275c203852109d2 0xb2443688771906 0x2d42276c30f0002) (w 0xe8419d89910eb2 0x273c2578871060e 0x101c29084e9103e 0x21b443b8c8313ae)))))) (q (q (q (q (q (w 0x1cbe18780010592 0x22043978c1d10dd 0x21fc257887109da 0x101c29084e9103e) (w 0x21b443b8c8313ae 0x2e8c18780010592 0xb8c5908438880f 0x21bc09c8c4089db)) (q (w 0xea403187fb1616 0x14840658755065a 0xc3c20384d30a4a 0x21b443b8c8313ae) (w 0x1a12000c0010592 0xb264d585bb0cda 0x2fd2187c66d0d0d 0x17c42e4823d18da))) (q (q (w 0x1a12187c30f0bd6 0xcd433682ef0706 0x21e2203c42d10ee 0x11d4437863f0e96) (w 0x101c2f585a70b8e 0x114c164887b061e 0x21f434c888110ee 0xb2634a88830d36)) (q (w 0x1a2434385c7194d 0x19ba397c8770b02 0x8f45918bf50c5e 0x1cf62f585f10b92) (w 0x1d7634282391901 0x2c8c16747758bde 0x1dd42e485e50eef 0x108239ec73d0b06)))) (q (q (q (w 0x1a64440873d0592 0x1a54441869b10fa 0x1a1421882ee8593 0xccc2f1872f06fa) (w 0x2d243ae472f90ee 0x17243bb475d8bda 0xb24397875d0bce 0x21f434c888110da)) (q (w 0x21cc34a88830d36 0x2fec16842c990e2 0x21bc3c5874f0db6 0x21fc43c845308f2) (w 0x2204591857b1746 0x4349887d0d22 0x4349887d0472 0x207c32086e08eeb))) (q (q (w 0x149c2908153095e 0x22045d1887f0eea 0x21ea370c0010d22 0x11e42de886f0e96) (w 0x21f443b8453161a 0x169c34888810d26 0x280464484948e97 0x1f6407c8bd70da6)) (q (w 0x54c0aa84af103e 0x1d2c29385210272 0x2e8c43f86e10bde 0x21f4436857b10f2) (w 0x434888810d26 0x21fc3a58c108dc3 0x1d2e34888811746 0x2ea40a9863109e1))))) (q (q (q (q (w 0x1d2c29385210cde 0x8e411e8b2317ea 0x21c437085eb0be2 0x1a4c43e82c910da) (w 0x444186911102 0xbd45008c0c8dc3 0x2f5c5e186d305fa 0x54c40f84bd01f2)) (q (w 0xbd641d88750272 0x2f1c43d87cf0b89 0x2a7c17a8523095e 0x21c42f1857b10f2) (w 0x11f420c83ad10da 0x1a4444088771632 0x2e8c43f83e70fb2 0x21f416486e107ba))) (q (q (w 0xbf600088830d26 0x21ec59185bf178d 0x12bc21887cf0cde 0x21e443782f50a46) (w 0xbf431f8641157a 0x11f45d187d910fe 0x2c641ee83e70832 0x21f444086e1075a)) (q (w 0x21dc44186930d22 0x4164886d10e2 0x1f6407c8bfc85eb 0x54c0aa87fb103e) (w 0x149423f89ce85fb 0x170434145e38a4e 0x19b6586866d0a36 0x2f0c31f8c8d10f1)))) (q (q (q (w 0x207c3ec80f90776 0x178c09c815302aa 0xb24436887110ee 0x434b888105ea) (w 0xdfc33186828dc3 0x1d2e43b8b0d128a 0x2ea443d8abd0b39 0xbf41f6833b0682)) (q (w 0x21dc4e7852302aa 0x1a5c440874b10da 0x2f0a17ec00110fa 0x3e443c886f05f2) (w 0x54c40f863f0c82 0x1f443df47758272 0x2c8c33747778682 0x2f1c2e187998d02))) (q (q (w 0x21bc1fc877710f6 0x190455e887f10f2 0x148c257863d0c7e 0xccc1f187d90eea) (w 0xeb43a582fd05c6 0x21f434b88810dc2 0xb24436887110ee 0x1eca17ec2f50002)) (q (w 0x21ec17c878b0a56 0x15942bd866d10f2 0x171c437887f0bd6 0x114c58684791746) (w 0x354246466d90ee 0x21fc43783f90ff6 0x21e431e8641191a 0x26ac43d83410c7e)))))))) (q (q (q (q (q (q (q (w 0x148425789cf0b02 0x21c443b85e30cda 0x242336c2c910da 0x1ab4182805b002a) (w 0x1b74391828b0e4e 0x185425c83b50cbe 0x1a2c24b839304c2 0x1afc4db8bdd17ea)) (q (w 0x8e42a38a0112ba 0x1b5c1a0821b035e 0x17bc58386d30daa 0xd9c2e38bd710f6) (w 0x2c2c03480f908f6 0x1fec40f87d908e6 0x2ebc0a9815510de 0x273c43f85250272))) (q (q (w 0x21dc2b283351746 0x220441d886b10ea 0x18a4343430588a6 0x197e2928baf10fe) (w 0x146c168828f10cd 0x2c2c5fa886f0cbe 0x17c42e385c9047a 0x220443b83050bd6)) (q (w 0x197e3148684860b 0x17bc2c281ed17d9 0x2db464385a107c2 0x125c5a9833b10f6) (w 0x3e45eb86d31402 0x273c272881f0fb2 0x54c0aa84af09c2 0xc1429385210272)))) (q (q (q (w 0x21c443b866d1102 0xbd400082c910da 0x10bc343430585fa 0x21dc58c84e10cdb) (w 0x1efc39c87848d17 0x2adc4378c6310f6 0x18fc43c86410d06 0x13841d6886d0c5a)) (q (w 0x2e8c43f88771632 0x21ec5b686888dc3 0x207c07c8bdb0682 0x4e4370888102a6) (w 0x2c64270868b0a46 0x21dc17a82fd060a 0x4164886d10e2 0xbd656f8bea8593))) (q (q (w 0x17aa17ecc350e8d 0x101c182c2ef0706 0xc3c216887709da 0x1a5444186991102) (w 0x2bca187c69b10fa 0xc3c1e683d3128a 0x220c34c888110ee 0xc3e34d887d0d2a)) (q (w 0x1d7433785c91645 0xf4c177862d0e5e 0x220c187873d079a 0x1a6c34a888110fa) (w 0xb2400088770d32 0x21bc1fc8c3c861f 0x22045d1887f08f2 0x325a203c0010d22))))) (q (q (q (q (w 0x14941bb838317a6 0x21dc5868479080e 0xf5c348888110e2 0xb24000869310fa) (w 0x207a203c30f10e6 0x13b62e281530cea 0x12bc348888110e2 0xf5c203852715de)) (q (w 0x220c164869310fa 0x108418788730002 0x444186911102 0x1b544f08b4c880f) (w 0x21fc29283f917f6 0x273c1e5886f0ff6 0x11fc58684791746 0x21cc164887110ee))) (q (q (w 0x10862298407061e 0x2ebc43787531615 0x21c443b8ba310fe 0x21f41eb8525080e) (w 0x108444082c90d2e 0x273c18788730002 0x1a5c43e83d70c6a 0x443b84211102)) (q (w 0x101c18788730592 0x21c4276887e8843 0x12bc16484211392 0xc3c4398877080e) (w 0x21cc21085210c7a 0x14341d444ed861e 0x21fc5d7886f060e 0x14844e784e110e2)))) (q (q (q (w 0x21dc21089c902aa 0x22041878873080e 0x1112286c2c909da 0x28044f084970f6e) (w 0x2fec06a86d30daa 0x1434323886f08c6 0x13b444087fb01f2 0x148425784e9103e)) (q (w 0x21dc21089c910e2 0xc3c43982c9080e 0x18b428e868689db 0x21f44eb86971102) (w 0x272400084ed07ae 0xb2420388770842 0x2202164c30f10e6 0x101e34c830f989e))) (q (q (w 0x16ec17784251685 0x101c00044218b8e 0x283417c8c10880f 0x1f6409c806901aa) (w 0x2ccc43787fb1762 0x2c3423c847d09a2 0x1a4c348887d1102 0x1052276c45310ee)) (q (w 0xde4344450d818e 0x11e423e8ba30ede 0x220c2698877161a 0x4164886d09da) (w 0x1a222e2c40710e6 0x108626988770842 0x1d245a18c4310dd 0x1f6421082e308ee)))))) (q (q (q (q (q (w 0x220434b887d02aa 0x220c26985250b8a 0x21b4203887309da 0x1dba2e2c2c90002) (w 0x2c3423c847d06ea 0x108434b887c8ceb 0xcc45d186751102 0x13b444184d30b8a)) (q (w 0x21dc436840710e6 0x2c32203c2c90002 0x19b417744218796 0xbbc2178b2889db) (w 0x21dc26983d70196 0x2d5c08b84a68b8b 0x2ca4546862915b2 0xb341ad800717ea))) (q (q (w 0x292450d81f3047a 0xcd41968a410bd6 0x54c0aa8b0b0b8a 0xf5c2928cc50196) (w 0x21cc441887d09a6 0x220434c86910d2e 0x443b8407189e 0x1cf444140cb8592)) (q (w 0x1a6c34a888110fa 0x1a4418744078d32 0x148426980011106 0xb24000840710e6) (w 0xbe44f3430f8196 0x21bc608886d01aa 0x1fec2e2c0690c82 0x133c3ec85230272)))) (q (q (q (w 0x21cc43e8b1907ce 0x21dc44186950d26 0x21b406582c90002 0x31fa336c30f075a) (w 0x18b434485c70b76 0x1e6233ac6870c4a 0x1cbc33a875d0b92 0x4439869b10fa)) (q (w 0xb24336830f0196 0x1fec2e287d88ceb 0xc3c1d6886d02aa 0x19b426985230272) (w 0x171633a80cb0592 0x1b5c25189b70e21 0xeb461f831307e2 0x134c29180690ff6))) (q (q (w 0x32c16486911106 0x21f41f387d910da 0x1a64439830f0d2e 0xc4e00085c51102) (w 0x21bc202838b1685 0x134c58c83dd0626 0x1a5c439888310fa 0x171444086990d22)) (q (w 0xb240008877061e 0xf4c4f58af2861f 0x101c43e8883079a 0xc4e43b869b0d2a) (w 0xd6454f86411961 0x21f431e8cd90c7e 0x133c26888830d26 0x21cc43b852109a6))))) (q (q (q (q (w 0x2bcc44143cd8626 0xf5c267887d0d26 0xf341e589d707a2 0xc4e43b831310e6) (w 0x21f41e6c4d315dd 0x1a4434b88731106 0xc3c18988810d32 0x600082c90196)) (q (w 0x2c92065c1f30d09 0x17a164c3c9196a 0x3ec24a430f86f6 0xdee30485a28627) (w 0xad2203c45f0ff9 0x118c3fe45a3839e 0x74415c45c5913a 0x19b60a487fc8c13))) (q (q (w 0x1f2233ac5a914b9 0x2cda345c5710ae6 0x40435546e188de 0x138c177471181fa) (w 0x34420472f89ce 0x1a2239ec893001e 0x44415a474789c2 0x1d2e11982128e93)) (q (w 0x1ff239ec0090e79 0x1ec10b475d8286 0x1dde06a87fc8eeb 0xad23c2c2350429) (w 0x2041d5479983a2 0x2b440ca82188f67 0x10341fc8a048f7b 0x1efe01f8b64881b)))) (q (q (q (w 0x2bfa3e6c02d0431 0x31425147cf885a 0x35451047d18952 0x11f46058b0c903f) (w 0x20f611a82169077 0x129a42ec13905a5 0x1212434c42d084a 0x1cd43c5486b963e)) (q (w 0x280c220473585f2 0x94c15848738932 0x21de217848490eb 0x16942cf837906c1) (w 0x120c17284869107 0x9ae670826a8907 0x137c088860b094d 0x182e449873c890f))) (q (q (w 0xb4a39ec3d90a49 0x964159497d846e 0xfe4442889b04b3 0x4dc2218bb901e2) (w 0x2644359874d0eb2 0x1f419d884101aa 0xea41d0806300f2 0x222c4ee832d0d22)) (q (w 0x2c3458582ef113a 0x13a45f8888d113e 0x114c5e5889309aa 0x1cf425783d90a4e) (w 0x264e09c875d111e 0xe9c1d48377161d 0x274609d8820932f 0x22724c9c7fd1326))))))) (q (q (q (q (q (q (w 0x11bc22f89dd9576 0x2e94320858893cf 0x1a222abc557065e 0x6a40ca4a0583e6) (w 0x1f403c8840941b 0x29160c582129443 0x292e15a80c30561 0x4ca52ec797113d)) (q (w 0x18e2539c0f909fe 0x862302c6050852 0x1f41d44ab782fa 0x27ac2534adf8622) (w 0x2bae5ec87d695d3 0xe82536ca6d0bb1 0x9c412f4aff87a6 0x5bc1148a36961f))) (q (q (w 0x259c3ce85fa9623 0x15440fd85928f3b 0x1e544bc8acf0bb6 0x2fc0b241fb8d1a) (w 0x12a42138c909647 0x2d261958b3b895a 0x2d360b181610431 0x2d4612081ab05a1)) (q (w 0x2d962d28c9d0b39 0xe9a3bfc77f0b29 0x16925a4c3ab1692 0x5fc53e4b6786b2) (w 0x14ac2fd4b6b8302 0x2dbe2d385a096db 0x2e1616b8cc70601 0xb3a3cfc79f0bfd)))) (q (q (q (w 0x109c2544b898472 0x10523b4c769082a 0xc2c56e4b8b884e 0x2e4619783a895bb) (w 0x2ba21e9c3d317c6 0x135e17284d71842 0x275a574c3ad169d 0x1a225a7c52709c6)) (q (w 0x10842f14b958b96 0x2ebe197831a9747 0x6125e2c5a90cf1 0xc6a374c6a30dd2) (w 0x16c53e4bd3865a 0x14ac2fe4bd580b2 0x167c1bc85a497b7 0x1d403387de97bb))) (q (q (w 0x2f9e17c839497cb 0x28f25f6c3bb0bc1 0x3dc4124bf780ea 0x3dc4194bfb9142) (w 0x131c2894c0d915e 0x30462df859e981f 0x2dc260ec3b70725 0xa943474b718d36)) (q (w 0x71435486ec854b 0x34004871e838b 0x89c0044c219232 0x89c42c4c278456) (w 0x244224c2f8456 0x84a422c8a9001a 0x34004816302c2 0x84c0268c2c82c3))))) (q (q (q (q (w 0x3c4224c2d842a 0x30d65258c2c908b 0xad20b0c00f02c1 0x109c20b4c35986a) (w 0x10c431c4417893a 0x30f63448c398d0a 0x17b42f8837f14ed 0x19764b1865c987f)) (q (w 0xac24b1c0c70959 0x31160e68c4384fa 0x313e0d581a70425 0x30c62e18c391861) (w 0x18e2209c4270825 0x17245884ae795ce 0x316613782b09873 0x234231bcae70c6d))) (q (q (w 0x20e2573c3b90792 0x28da631c4b5096e 0x1fd2639c1770b7e 0x201a63ac83708de) (w 0x17c263fc8fb08de 0x16ec2f64c819632 0x32160d381949907 0x322614a82970011)) (q (w 0x322e53c825f0565 0x318c41484c711f9 0x2bb657688d298c7 0x1fba646c6171259) (w 0x1a12648c7f30c2e 0xbe44444c9b8c4a 0x25864b083a4993b 0x18264fc52b1129)))) (q (q (q (w 0x28e05180a70702 0xcf61a1833d07e5 0x7441a1c3830b99 0x31641c0c6870d0a) (w 0x7444414ca184ea 0x32c662c82d0994f 0x158a659c1d10b49 0x13c265ac6450a5a)) (q (w 0x291a65cc2e305ca 0xa5c16a4a4798c6 0x1a141a18686997b 0x148a661c2750687) (w 0x30fa662c4af08a6 0xb42663c21303a2 0x12742094ca19942 0x1dd2209c6130c8e))) (q (q (w 0xf8c177449d8312 0xa410b43df87be 0x27ac27747758046 0x10c4275837d139e) (w 0x9a41b7886289d7 0x19dc2ec81e7033e 0x79e34985db0cf2 0x772431c3b70a29)) (q (w 0x313c666c217009e 0x313e0d581a702de 0x3182667c5670bb5 0x1a22630c2e51632) (w 0x45a275c68509d6 0xa5c1674cd380aa 0x338e58c852099c3 0x55a673c5bb0d09)))))) (q (q (q (q (w 0xd0424b4ceb87b6 0x33ae1eb8cea99db 0x4442534cef8bde 0x33ce0e0859299e3) (w 0x24f267ac359074d 0x283e507890d0d32 0x25ee295897b0f95 0x1ffa246c3f90919)) (q (w 0x21ba67bc8b308c6 0x190c327888108c6 0x201267cc8670ff6 0x263267dc7fd0c9e) (w 0x117c485498d88ba 0x236a67ec98d102e 0xa4416a49819302 0xfb2680c22b19ff))) (q (q (w 0x23a2681c2e505d2 0x230a682ccfd1302 0xb3a683c80308be 0x13c1094d09844e) (w 0x74e0e989a49a17 0x2f924d2cd0b042d 0x85a685c3d707ce 0xf4a686c1af0352)) (q (w 0xd944a343d385c6 0x160c61f4d0f85c6 0x2d5426f8be08b07 0x81a688c33505c6) (w 0xee43f54d138a9a 0x1d143b08c5d0a22 0x18f4490892d0f16 0x144619a84530c7e)))) (q (q (q (w 0x2c8a62ec2510565 0x345615982b5039e 0x345e11e82390c15 0x346644c83b71111) (w 0x26b268dc0f71041 0x5043fe49ad89aa 0x149423989d69a3b 0x348658585269a3f)) (q (w 0x222a691c0751111 0x1b43554d258eee 0x18cc1774d278e46 0x34ae23b87ce9a53) (w 0x2afa55ec53f1579 0x14fc2994abf8a7e 0x1d7e0f9875e8a67 0xc3a20bc0c5082d))) (q (q (w 0x150c2e7430f8096 0x26064c689808b9f 0x2bea4c6c4ff1771 0x3c42c4afb8d26) (w 0x1c3e348870e90b3 0xe9257bc69315ed 0x5dc61c43a589f6 0x2d4e27e8b529773)) (q (w 0x2f5a61cc4ff18a1 0x13f45f54bd78a0a 0x267627f899c97d7 0x1c223c5c4fd0f15) (w 0x4ec5fc47098a06 0x18d6198863497f3 0x218a628ca5f0001 0x8638d36)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(35,126033247002113479417102347),(81,435806883542358030672054009992),(87,1080994218402029740),(90,127242468005662085500534803),(101,139104596926637),(117,47525417897482564647499575407050629134),(119,693282995252667918627511648273),(134,102815746990219),(176,8412526042313250930856),(177,94018043199622),(178,98416089710726),(179,124804368777350),(181,14905419600110310195234),(182,99515601338502),(189,194620672491619),(193,1324083581899038726),(194,1324114368224616454),(200,1035927981531660455),(201,1035923583082487942),(202,1035927981128999046),(226,1338782648789837784812605715595270),(227,10994736881380184383498),(233,1062978716488294539),(235,837765199746654346),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(243,34714767393885933500583382057903757640672481845282),(244,33615965075103633936962293803352315611877976113218),(253,8620303888645783627377463232553007),(293,1378133375302656018),(294,1378164161628233746),(300,133603213394067),(301,837769598262837394),(302,1089973376620331187),(303,1089971177462849682),(309,4192714342501109059612010883309064809450373186),(338,4722789854223926706218),(356,2596428236360868531539409442701329),(367,95791477029214716358744270779437351454098361927614496),(368,14794739153262386675778),(378,2535566148037980298539400262008846),(382,1544798451580813394),(384,12027664488512367419398),(385,2596428235151942711924780267995153),(386,72846340947973834312122568),(391,111611974123661),(393,104575551798932480008347677),(404,936862535436583047),(414,2028466291749516073564784185065478),(417,1139544862251368620),(420,12175256455500821782538),(421,12175328513094859710474),(422,6775141880085588885621298107613254),(445,74055672631994578025996458),(448,76473561182699992212930731),(453,139104396075228),(466,12618090910408166268950),(486,9335137992516986142927),(487,1026937277300465809),(489,9298244509316563935374),(495,1026944424327389329),(496,5132048865549338324706838818947273),(501,72846488503903778604712080),(503,594278926635913260167079264398),(505,2028466291749516060052333485178886),(507,2332724719933924086383570313297926),(512,12470404365078758055954),(513,12470512453668838203410),(515,100062068416599),(518,284754622187009192525403045914),(521,73753441132047226266411154),(523,133055739748507),(528,9187505493132019638479),(538,616567287988934789903635087562),(540,70730204205267426326708425),(570,1121521666105204940),(573,9335110972568891982024),(577,136354476007638),(579,1139544311085883549),(580,136354476007629),(582,284754622187009191974774816790),(584,1094477524124123270),(590,792729753027223687),(592,284754622150102193025654661134),(614,2515266406971510306941989988876316),(619,1139536064748888218),(620,1026942225773822109),(622,9298240006267967611082),(629,1139540463399346376),(630,9335079442972916941000),(636,563003285842821152),(644,123709823778973),(646,1089988771796639923),(647,132506990485703),(648,186345937217937035847732014312846454964725224160485408),(662,16242262243),(663,73450951463264434129682638),(664,15705358563),(665,1859799),(666,136355885244595),(681,13208413754460270542886),(683,8597119600884155211944),(692,111225898279994892151955529),(698,7627077366491404415415201427030088),(699,38690090848697360352739384),(700,13282196226605859799080),(705,76171514199766510232502441),(707,1117024664621465768),(708,1117020816129196200),(709,1117024664621220008),(721,102816082509963),(727,16174547089),(730,2271899778577775247328590166507581),(731,2515288693821595292415957181939756),(732,940873120095347694268727517276),(738,136351656386647),(742,1080994218401956012),(743,1135037413930541228),(744,1135039063399170220),(753,9335174022963675136160),(770,136355885244596),(772,1058448728716075162),(773,100067639132328),(783,14020088512500382261301),(784,1117027414004367539),(785,13724936103172250435636),(794,9335137988668561154249),(795,1117027414004564148),(796,1117027414004367540),(797,1135041812513849524),(811,1020110954126849412237810663504),(814,2596448045819348736855267885908000),(815,139104530301109),(822,100062067957789),(826,316950433158366410535554383914),(837,20771641885508748347590385332159676450),(839,28992077918),(846,14905550244087023403104),(847,14351864145614343323654),(848,8486466158039661658246),(849,14499438098204019736582),(850,14647012050793696149510),(851,126033542186047456325828627),(852,14942159955973048975366),(853,15089733908562725388294),(854,15089887040847405711394),(855,20771479611374824904953459660200058906),(856,1026944424931451080),(857,3514655),(858,3547451),(859,113643749955257344492765209),(860,14315123789751604543522),(863,3481873),(864,3514641),(865,3547409),(866,14499591230488700059682),(867,14647165183078376472610),(869,3449113),(872,3023135),(876,4722789864667475034129),(877,3547423),(878,14499591248083033849922),(879,3187043),(880,38690090776634818377809945),(881,3186983),(882,990912328437547147),(883,3219787),(884,252559716766156402435941285894),(887,3383599),(890,3481903),(892,3547439),(895,3186995),(899,3350841),(900,1540294300318351379),(901,4722789854223926706202),(902,1058442130840731787),(903,14020088512500852293692),(904,15089733922307694616582),(906,1035908187906162790),(907,2596388618048186536256528225402902),(908,2028448957264014187361744988487686),(909,2777395),(910,14942313105852063088706),(911,1089951383434608754),(912,1080944184179867760),(913,15052993570294320398402),(914,702641815480746012),(916,73148314107924214735036621),(917,3187019),(918,1116972981198831736),(919,1026944424931295389),(922,2332732148481149351820365128089614),(923,34155622747824186221346833),(924,3514703),(926,1013430876330262673),(928,1053922586415644778),(930,3383639),(931,139104060448981),(932,120409073991837),(933,132502896591014),(934,3514711),(936,1801471740275482642),(937,139104395952333),(938,8301953677456122576942),(940,3514715),(942,12214607905),(943,130307833077937),(945,3121505),(947,3023201),(948,599229175598864247485581377675),(950,3394610777814538125334),(951,8929215044004330766538),(952,3383655),(953,3449191),(954,96768768532615),(955,12214525975),(958,1860046026913366058),(959,1364650067902414890),(961,1914089222441615402),(962,1085463728873414798),(964,13355960682703672369226),(965,103367400792108542938767439),(966,3210003717241516040217),(968,316950433269073898775002185808),(970,3481969),(971,563003285842886688),(972,129205167055002),(974,299616552599090951114170499154),(975,1878064824006098994),(976,3449203),(981,8301989710103513186464),(983,3121529),(984,123709823778849),(985,932356186829086859),(987,114363101438023),(988,316941063171517573827779969094),(990,8486322025257252274310),(991,262466865186225991416331493382),(993,4722911482202540408888),(994,132506721845357),(995,4722789864667475001361),(996,20771479616325677961960456857401491490),(997,28455207006),(998,896312544523829383),(999,8412728729038447386824),(1000,120960977551507),(1003,5111781311226121239412233716981960),(1020,80273610948632),(1038,5111781311226121239412233716990152),(1039,28413003779752411122573326),(1053,75264524660127665212891353),(1054,1085463728604979342),(1056,100065357152390),(1058,8412553066109837049914),(1060,927821796849270862),(1062,963869287847886934),(1064,981864992377716826),(1066,1008886590141939808),(1067,11585118278274758623261),(1068,1026919683100868776),(1070,1441825),(1071,1085489020191482032),(1073,106389641527148872808914976),(1074,1135006073687965820),(1076,120411087610010),(1077,74961702841851407526166688),(1081,232760233695066539720165605402),(1082,133603213615274),(1083,1117027412326662344),(1089,8670987648019868237962),(1183,12322934001327489499206),(1184,196819561537603),(1185,196819561537571),(1186,125359158403281),(1187,113813011112078),(1188,1612398074985767010),(1189,1360113478899417105),(1190,3383583),(1191,9150621011627119288416),(1192,1117019166458298457),(1193,1117024664016519257),(1194,1288079525166710806),(1195,783720353071489158),(1196,1058459725644046478),(1197,12550815771),(1198,3449209),(1199,3088753),(1200,21269980649851854681295169527417667606),(1201,986399381082292371),(1202,12987084341976047943712),(1203,13872496542763753201752),(1204,2892063),(1205,27717009502),(1206,626472622208433566263493066932),(1207,23690477662),(1208,4722803383716452892704),(1209,36574286196931022469922886),(1210,11622025295916583059516),(1211,8855473062466563088465),(1212,3481959),(1213,38689869460746878073749542),(1214,11611144337),(1215,38690090862213657397018712),(1216,123159664599129),(1217,1058466873409683663),(1218,1026940026280878283),(1219,8412692695292820635790),(1220,1661887643308867626),(1221,1058448728514674830),(1222,1558296054712582203),(1223,133603213631658),(1224,28723642462),(1225,113811668475937),(1226,2482463),(1227,68916926156312123912347790),(1228,846813858651195502013163159567),(1229,106389641527148872540037137),(1230,1288079525166710798),(1231,11142315338119512449038),(1232,1094477525801844870),(1233,596757225119620152176533700742),(1234,96768768655499),(1235,1364642366287462414),(1236,139104596893867),(1237,1139543212648366288),(1238,8412728727934975844506),(1239,1139543212648317130),(1240,1085491219751624864),(1241,963850593868234838),(1242,3514721),(1243,3481935),(1244,132503500562592),(1245,1085491219751575712),(1246,2744623),(1247,3416379),(1248,2580767),(1249,1134987379708313724),(1250,2028448957264014187371642338213922),(1251,8412728729038447321295),(1252,9335079445721628926112),(1253,1040449725382910154),(1254,28186771550),(1255,1139536065151606984),(1256,100066027380761),(1257,139102986281120),(1258,1139531116141191322),(1259,1026944424327389391),(1260,138552827412575),(1261,14362984543),(1262,12214796374),(1263,16980418780),(1264,3449175),(1265,2810143),(1266,28413003779752411122581526),(1267,100062068416537),(1268,11745468576),(1269,1139536064883155144),(1270,1117015867252981849),(1271,3416445),(1272,1135006074023149614),(1273,2089320948503085825950879716655121),(1274,14315123807345938333762),(1275,2072805),(1276,12550815883),(1277,1058448728581857446),(1278,16174743727),(1279,8302030243598127038576),(1280,3416411),(1281,2842967),(1282,139102986313901),(1283,968388282987126926),(1284,1116990023025008686),(1285,2744607),(1286,1049465169229701254),(1287,138555109933185),(1288,136355549806721),(1289,136354475720833),(1290,20106703344301110340738612848971055138),(1291,16174653600),(1292,117659421892654),(1293,7674777888649368436870),(1294,15369683039),(1295,564568667813843078033297686688),(1296,932345188222902415),(1297,10551947470165225160721),(1298,1053937981860438171),(1299,116011027546259),(1300,14631485535),(1301,76472970792329436642525323),(1302,8892344067255361183910),(1303,136353804124255),(1304,8634085096041432768608),(1305,1008926173768187931),(1306,28411527860064937077555214),(1307,74962293209726508034556072),(1308,100617059377294),(1309,1035930179346415643),(1310,576512431497592846),(1311,102816619602090),(1312,132505715417264),(1313,15680308985534809243696),(1314,1040428282691272873),(1315,1135030266030686301),(1316,1085491219147604166),(1317,12550750355),(1318,3383659),(1319,309521584070648513799190675530),(1320,1040445877024571527),(1321,94905289007684416478355482),(1322,136351858475181),(1323,972895730300797011),(1324,8634058125027579117706),(1325,13392912720395093475376),(1326,9297978721614217019424),(1327,1835103),(1328,76171219020309195453202601),(1329,968388282986643591),(1330,1661887643309064234),(1331,8634062630277010899082),(1332,1035929631336022183),(1333,1715930838837510218),(1334,13688060625574446301264),(1335,12550750259),(1336,968387732895285383),(1337,1288079523354746894),(1338,113812742193233),(1339,1135037413930401964),(1340,102816753819802),(1341,1116994424628740273),(1342,2028404384168011861222355525255174),(1343,113643749955256794804297784),(1344,11142315338119445266446),(1345,65977879126102),(1346,16980344941),(1347,14362230870),(1348,1761394),(1349,933974),(1350,1053943479552794762),(1351,936862532081139847),(1352,13651153631026661179442),(1353,8633913992245169733770),(1354,32342381569822541354450958),(1355,16174743721),(1356,9150422825756194070571),(1357,1085492868750647503),(1358,76170997632377407489564826),(1359,16242229475),(1360,114852675792886373586575389),(1361,129207784136843),(1362,14020592919508079771708),(1363,1058466322848465038),(1364,129207784038539),(1365,111225898279992692725637137),(1366,113643749955255696299327544),(1367,1139543212648317098),(1368,1914056233065988110),(1369,16980344949),(1370,111225898279992692725645329),(1371,96218677100583),(1372,16711598166),(1373,2039894),(1374,2040035),(1375,1859767),(1376,9335079442422691348680),(1377,986406529451647123),(1378,1117027414004408500),(1379,139102986346675),(1380,12550815787),(1381,990912328639144083),(1382,626466576730762746629197480078),(1383,3481963),(1384,96218677321870),(1385,788221204657979531),(1386,3416427),(1387,1085495067505270945),(1388,1103514963975757970),(1389,12282364073),(1390,1085481323139809415),(1391,968388282986668167),(1392,13355960682153647882282),(1393,1085497268072218825),(1394,132506990485680),(1395,1080977166776803345),(1396,132502963167313),(1397,41875712501564385193265023557654118603),(1398,9298248997517256466510),(1399,1085491220020134095),(1400,1058466323049865370),(1401,9335174022963339559112),(1402,13577871088677286715472),(1403,14020088508102268911676),(1404,1094495120404332698),(1405,13577366650333239574576),(1406,1040449725315760270),(1407,1085481323207401670),(1408,1058469622188753101),(1409,1026942225639629000),(1410,968388282987135177),(1411,74962293209726508034818248),(1412,1103507267595632840),(1413,1026944424662982860),(1414,1121521666642092236),(1415,1103514961828012178),(1416,74962293209726508034547885),(1417,12349341745),(1418,1080963428049485968),(1419,136351657132192),(1420,1085492869623087313),(1421,123709555318944),(1422,1117016417008984224),(1423,123709823721632),(1424,9335137998015148269772),(1425,98416425255046),(1426,106389641527148872540094481),(1427,1058466322915647686),(1428,139104597319899),(1429,100065222189071),(1430,100067236249615),(1431,1288077324331466777),(1432,2842911),(1433,123709823754385),(1434,38690238458685344117882936),(1435,4722803383716721393696),(1436,4722789871818260496410),(1437,8412701700842472407194),(1438,2028466290842674116885172300431366),(1439,1292566082363932698),(1440,4722789869065521545241),(1441,8634067138824709456076),(1442,916177787583101432530488442964),(1443,8855450584058294812829),(1444,8412701699742960402574),(1445,13356005721448725102666),(1446,788210208669253766),(1447,68917073748281311054004381),(1448,8855234388183685005456),(1449,12765628834750780792861),(1450,76171219020335037466517712),(1451,134702725243050),(1452,38689205292379183065022486),(1453,10551960980964577091606),(1454,85771570913304),(1455,12765709902292852490266),(1456,114363102093451),(1457,123151745474583),(1458,8670987639222433071242),(1459,1058470171944542378),(1460,1139539913509298381),(1461,17115838850114959986196219847254360074),(1462,13651113095330943262802),(1463,129206173646957),(1464,13577312604388730871887),(1465,871548476862227118711013711904),(1466,576512431497625622),(1467,8154037394664548139040),(1468,1035925232752582790),(1469,27918336094),(1470,4722789854223926640666),(1471,25569525854),(1472,4722789871266356789270),(1473,38690238350587407785787421),(1474,247614002861602096447494873094),(1475,1085496717980950733),(1476,16174743725),(1477,1089992620221554834),(1478,4722929496601989464156),(1479,96768365953161),(1480,1049453076279795854),(1481,123709823844433),(1482,139102986543277),(1483,4722789853673566847002),(1484,2596448045819939095722619451408464),(1485,114363102478471),(1486,8929282601297611768013),(1487,69521315265630145689002184),(1488,1085491219147604103),(1489,76473745596118427319787680),(1490,8486466158589753508040),(1491,1121520017039089872),(1492,130307229155533),(1493,4722911475605470642232),(1494,13208413754460270772294),(1495,1049465171377447046),(1496,8892357587952868163744),(1497,936862535235461255),(1498,1414180314733232170),(1499,581901340111485295569820836040),(1500,9335169526511208620205),(1501,38689094629935189986861085),(1502,73148129640483477639479442),(1503,7302553858654636807934968194465862),(1504,4722803383716721328160),(1505,2951834874649145196561),(1506,114852675792886373922201660),(1507,8707921672962785788108),(1508,1310777),(1509,123709354016928),(1510,8670983144970466771151),(1511,15637807273),(1512,626472622171585122908373622984),(1513,1035947225669755014),(1514,16616688715103144019930474951534026758),(1515,1288072926284955665),(1516,76171219020326789786992841),(1517,13651113095330943262770),(1518,129207784546474),(1519,70730278001249820706291850),(1520,8634058125577939419334),(1521,9298244509318241714380),(1522,113259361722383),(1523,100949106390486919353589774),(1524,8296213658008971232580548394336266),(1525,12765709907790410670109),(1526,111225898279992691517685777),(1527,111225898334040836526440525),(1528,123708816728209),(1529,12507189738243388162054),(1530,810743601982406702),(1531,4722789864668481716246),(1532,1288079527045734425),(1533,927843788289327131),(1534,34155622747824185818685457),(1535,1441849),(1536,12175256455500821782571),(1537,120960977158227),(1538,846817485871376203669716557846),(1539,1310769),(1540,2951834874648943869969),(1541,72846451646456524242059469),(1542,1080966175620202523),(1543,871548477895258300936769241117),(1544,1085496717980573866),(1545,599233709292125307270466224332),(1546,299616249592778214171092402201),(1547,4746653365566915466453483746058440),(1548,63145348290971402350547985950191345693),(1549,940873120095320660024565923891),(1550,100949475338883040650280974),(1551,12654889790523656290318),(1552,8929034874177625145458),(1553,1085496717980852429),(1554,9298240006267967471818),(1555,1026919682966675591),(1556,316947410474823938545774420047),(1557,1507361),(1558,792729753094414482),(1559,8412526043962652614802),(1560,9335169527061300019373),(1561,36573474423086639166398478),(1562,102816149790890),(1563,76473450479738995181469900),(1564,1558314196654506013),(1565,1058466873409659034),(1566,1139547061408858292),(1567,9298244509318241452204),(1568,4722789869065521537038),(1569,102816753836202),(1570,1058448729185902765),(1571,8892357587952868188320),(1572,1288077323928805393),(1573,2068998919981883390543564107759622),(1574,76171182131347190535807180),(1575,1053944579802652841),(1576,15033810990),(1577,12549775387),(1578,139102986576077),(1579,1062978719844114637),(1580,102816753819818),(1581,990912328638898323),(1582,102816485163155),(1583,1067481768373346442),(1584,76171219020334487710736585),(1585,1135026963334570077),(1586,120960977158219),(1587,1139543212648169617),(1588,12064467880474358923270),(1589,12322848430735546228806),(1590,139104932823221),(1591,1089973926376145066),(1592,114852675792886373922201692),(1593,74962293205222904917500072),(1594,1116978476005138460),(1595,67963555842068352477073370509482319890),(1596,11812446353),(1597,132503500464273),(1598,4722888963654916227154),(1599,1117012560865607769),(1600,8892375604000980631728),(1601,1139543212648366256),(1602,1035929631335964806),(1603,76473450479742294387597524),(1604,1121521663957368967),(1605,8929066406522781909138),(1606,8929278042715825545322),(1607,16980541549),(1608,9298248963432396005392),(1609,139104597450925),(1610,623994928667413969166757707983),(1611,8486479672687237652682),(1612,1058466323519676623),(1613,139104933011692),(1614,927841585709375559),(1615,1035927977571737699),(1616,76473413370053323750998176),(1617,2150183031385254387290908018622474),(1618,921139219441970303187357958226),(1619,71032730812578761746538634),(1620,139104597401773),(1621,1103511116020621519),(1622,12349317265),(1623,8929215044004330725581),(1624,102816485294240),(1625,1058470170803527855),(1626,1053969871657287846),(1627,8412701696994047139994),(1628,1135028616763613340),(1629,139103993299149),(1630,136901010202784),(1631,1058470171206344843),(1632,1040445877025063113),(1633,9335133493862879109292),(1634,123705796304985),(1635,623994626140594960057253593254),(1636,8265136760399987286172),(1637,871548477747684348347026112544),(1638,70729023428980979902275750),(1639,111225898316026438285582384),(1640,1094495119531794579),(1641,914332989407846546),(1642,1085495067505434827),(1643,1058460275534569670),(1644,623997044324487280414646984908),(1645,1085485721589465289),(1646,9298244509318241714379),(1647,132506990731433),(1648,16711549097),(1649,8892357587952868196564),(1650,9298244509316631068777),(1651,139104597450987),(1652,113808983597127),(1653,1085482423054246044),(1654,104576031423286146071388186),(1655,8892393606851329269916),(1656,990912328639144093),(1657,13355929156955920621615),(1658,1058466322915647630),(1659,1116994968142667834),(1660,11677671470),(1661,704536),(1662,136354474958935),(1663,100617126486176),(1664,100617059377312),(1665,1080981022584717456),(1666,136354475982937),(1667,963883576465236046),(1668,12349464749),(1669,1085491219280551951),(1670,128104850071694),(1671,8634058125027780444298),(1672,40047740021435304234597295489031913629),(1673,91277773661069779199713294),(1674,842269347921715334),(1675,132503366434993),(1676,1080977172481187921),(1677,100066027593755),(1678,12214083601),(1679,68917073743778261719703712),(1680,8412728725739174199456),(1681,113261911859215),(1682,14362787863),(1683,16617053857906804222925970537476907014),(1684,9335156008563756302517),(1685,8412728729038447386839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546580,get4 s2546580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eaa618c1751861 0x13ec60a47ab85d2 0xb6616c8ca2982b 0x265a614c4fd1851) (w 0x56c0e24997885a 0x135e17684d6838b 0x31ca650c1751941 0x5bc2c14c7382de)) (q (w 0x25fe34b897e8b07 0x1e4259ac6911669 0xb8c5cf47918d26 0x1cde2828736973f) (w 0x1f22619c5031865 0x13ec43947c98a76 0xb2634d82c890e7 0x1282345c5390d15))) (q (q (w 0x5645b544a189fe 0x285629c8a1496d7 0x2fa240fc503103d 0x14044f94be98a06) (w 0x10d623e843493e7 0x1ee2651c5031681 0x1a5c32b47b98a0a 0xb7e27982de8caf)) (q (w 0x22604480050115 0x22e071800701c9 0x3072071c69b0ad1 0x13dc43140e589ee) (w 0x16e634b85b88ad3 0x2c42431c945132d 0x14145fe4b1182ee 0xf8617183e097fb)))) (q (q (q (w 0x1cd2206c4fb0819 0x13ec24647358a02 0x7a634b81e8891b 0xe5260ec1ef0b99) (w 0x13d417c83b900d6 0x1a9435e80769a5b 0x157c3068a9e9a5f 0x34c652a82ce8abf)) (q (w 0xd92310c6070c41 0x2112699c055093e 0x1c08b48459152 0x12bc25348a9800a) (w 0x34de29585509a6b 0x156e016855b1419 0x1fca69cc28f059d 0x209269dc8d70772))) (q (q (w 0x77269ec7d50772 0x166c02b8d3f83de 0x84c4d28d3e9a83 0x350e69c81609a7f) (w 0x3516148828f02c1 0x1cd26a3c2e314ed 0x150c5e347358682 0x2fd26a4c53f05d6)) (q (w 0x17b25fac291051e 0x24a26a5c5410a86 0x16226a6c8d705f2 0x1c141464d479a8e) (w 0x159c49e46c58d8a 0xfb429047059252 0xfb617282e9084e 0x167c2ce805703ad))))) (q (q (q (q (w 0x1dc63b88bac83af 0x353e3f283bb118d 0x1c3a547c083151d 0x325447d4d518586) (w 0x167c5ee85d09aa7 0x24942b389389aab 0x2d360078b4c9aaf 0x89c1158c27001a)) (q (w 0x3400787149ab3 0x356e1158227184e 0x24006800f0e59 0xa3c1498d5d923a) (w 0x1a826afc1ab044e 0xb221aec00506ba 0xe9446d4d618b52 0x23aa6b1c90911da))) (q (q (w 0x165a6b2c8e70c2e 0xb9418c4d678682 0x16ec24f859c8633 0x35ae0e88c349ad3) (w 0x55a6b6c0bd0231 0xe140304d6f8242 0x35c613c82b080c3 0x35ce4858c1511d9)) (q (w 0xaca6bac0bd0565 0x5d451f8d77944a 0x35ee14589c49af3 0x1c05e81930509) (w 0x35fe26986889afb 0x17ea6c0c23d15b5 0x18dc6494d8387f2 0x7bc15846378b92)))) (q (q (q (w 0xf5c2f78c9384fa 0x1b46368812e9b0b 0x30526c3c15505a1 0x362607c8c15897a) (w 0x247a6c5c2c702d5 0x363648e89190c2e 0x1cb44e186171841 0x3634004800d001e)) (q (w 0x35c66b882109387 0x35126c7c27f0425 0x3c0b34d459abe 0x357e29f8009001a) (w 0x24ca6c8c24f10b1 0xb3a6c9c9370c2e 0x365e51f8d958416 0x226c6ccc6171139))) (q (q (w 0x367611582ce9b37 0x15408c4d9f852e 0xe926d0ca4b056a 0x17144454da381aa) (w 0x369e28f8c969b4b 0xaca6d4c5670cb5 0x1aaa4b1c11312c6 0x1aaa6d5c0f501e6)) (q (w 0x4442544dad81a6 0xabe12782ae9b5f 0x36c611b823b1b21 0x30c2661c1751985) (w 0xe926d9c1cd131e 0x30743424db588c6 0x162c14c82e304ea 0x2bc31c458b8366)))))) (q (q (q (q (q (w 0x3682057c343187a 0xc2c1d14db7893e 0x36ee12a82b09b73 0x36f605781f31879) (w 0x12b26a3cd47187d 0xfc469a4dbf8676 0x1a445bf870e9a6b 0x144c3b1870e96ff)) (q (w 0x37061eb85f08ec7 0x1fe2616c1131859 0x24406800d001e 0x243a047f9901a) (w 0x1d06488800f001a 0x2036007800902c5 0x3c00680091091 0xafc5b548499196))) (q (q (w 0x370e07b88289197 0x267a6e2c133133a 0x2a0a3bfc1c10efe 0x1acc09a85930eee) (w 0x81437886f715aa 0x14444714dc794be 0x190448288f5119e 0x12843ff451194be)) (q (w 0xad445888a51146 0x14446e381b70382 0x484688800117ca 0xbbc196815709be) (w 0x1a1c52f84af085a 0x19043218453161a 0x1d7c2f2866f0c7a 0x150c2d385bb0b8e)))) (q (q (q (w 0x194c16881390d0a 0xb3c11f821b13fa 0x18bc321860a8a23 0xb3c11c8a970a22) (w 0x229439a88a28a23 0x1cd645688b11156 0x2a5e463834111d9 0x182a688c1051b85)) (q (w 0xa5c14982950b92 0x144433286850a22 0x22140e088968a23 0x205434c86e09b87) (w 0x2152370ca5f1212 0x2156006800f0012 0x1f9441581471011 0x372634c89709b8f))) (q (q (w 0x1401281dd0429 0x373607c88229b97 0x228a6e7cdcb0329 0x1f926e8c7ff01aa) (w 0x26726e9c1410286 0x424cac205132a 0x240442a4011801a 0x3c004871490ab)) (q (w 0x308238ac90f001a 0x26f41c94c21801e 0xcec2ca49bd840a 0x19c4ca4dd58b4e) (w 0x375e1ed85f0932b 0xe5a6ecc6930f95 0x17426edc2f900ea 0x2cc461c4385870a))))) (q (q (q (q (w 0x37763a68d628ba3 0xe4c17c83411241 0x267c44b4ddf872a 0x378e2d48cf29bc3) (w 0x85a6f2c23105a5 0x19c0994de78312 0x26526f5c1051bd3 0x12fc38e4ded8382)) (q (w 0x2fbe1de8bee9bdf 0x37c626184bf0e45 0x37ba5b9c46b16e5 0x640c24def8986) (w 0x1f0a00cc203040a 0x44461d41859a0a 0x1ae437180189877 0x1b8e03e8a508033))) (q (q (w 0x1eb22dbc3730b6d 0x2b3c2c9477d8efa 0x37ce25a851494a3 0x2cda6fac3590fa1) (w 0xd645cd4df79a0a 0x1e41ad83a69bf3 0x37f6080869e9bf7 0x209a6ffc3591741)) (q (w 0x29446ec4e0181ee 0x15943e24dd98b52 0x276c1ac8a288f8b 0x38161ec85269c07) (w 0x149c29184e307bd 0x38261c4854e9c0f 0x163e33e858f092d 0x2e7a33ec23305a5)))) (q (q (q (w 0xeb45214e0b8796 0x1ca617487289487 0x2012706c15305a1 0x37ca707c7e10282) (w 0x31e26f9c6930792 0x9bc4fe4c798462 0x7c60f881249c23 0x2f5c5a9cb3116a5)) (q (w 0x28360128a0c9c27 0x14825c9c4531725 0x134c5144e1593ae 0x16046404e1794be) (w 0x2ec423e85229c33 0x61652f818488fb 0x1a1a70dc6250d0d 0x320c6274e1d84ea))) (q (q (w 0x1a5c6d44c4f8366 0x36a62b28dd69907 0x17bc520838305dd 0x36a611f8da89c3f) (w 0x37f2710c23f1bad 0xa541684dfd81fa 0xa960e082a49c47 0x149a712cb0d1375)) (q (w 0x138c27389d7161a 0x149c2738b0c9c4f 0x27ac3434e298a4a 0x1c403686a89c57) (w 0x1ab630d86ac9c5b 0x1cf2717c5bb0bdd 0x10b470f473d82aa 0x184c06284129c3f))))))) (q (q (q (q (q (q (w 0x104e4e78522818b 0x169455480531691 0x660e080189c63 0x1682719c6431115) (w 0x313a71ac1ed03e6 0x9d43424c4f845e 0x38e629586009c6f 0xf962be83e50be1)) (q (w 0x165a71dc62f0685 0x38f62958b7b15aa 0x33ca71fc0751339 0x16141774e4195aa) (w 0x391658685229c87 0x2132723c3e3139d 0x222c147829112fa 0x185c41c4e4985a2))) (q (q (w 0x12d447d4e4b906a 0x73c0864e4d927a 0x11741dc88d4821b 0x41a727c5130a2a) (w 0x292083c6a50d9a 0x20c10b46cd875a 0x7fc10b80009ca3 0x7fe10d806302fa)) (q (w 0x37c2729c2f10745 0x39562898517078a 0x1fc272bc0830431 0x393e727851308ba) (w 0x34f641b8d3d1995 0x131c49e8d3b1995 0x2262665ce4f1a7a 0x1fb269ec8950af6)))) (q (q (q (w 0x1f7e57387df076e 0x1b4a573c3f91871 0x393e53983f90f3e 0x231272cc693120d) (w 0x144c28b84b50772 0x30460e68c109cb7 0x2c401d801b020d 0x2cbc09a8443088a)) (q (w 0x1dac3b086db0e8a 0x1d409a410781aa 0x203272ec0d50ed7 0x36ac391480d801a) (w 0x1d6421d84949cbf 0x3c00681189cc3 0xda40388d269cc7 0x125c53983ff0836))) (q (q (w 0x280419286db092a 0x2dec5e0868f166e 0x1fc2693c0f9096e 0x16ec4974e6580ce) (w 0x16ec3f54e67926a 0x39845ba4e698fda 0x110a730cb371322 0x2cdc5ba874d091e)) (q (w 0x76c525448f9322 0xac2735c25f0016 0x24646104d779aee 0x15c2cd8c5e9843) (w 0x1fcc25a87e298bf 0x20cc07c88f69cdb 0x39c65a98a729cdf 0x398e4068e630571))))) (q (q (q (q (w 0x1a3c739c6db14e5 0x39860828e609ceb 0x16d273bc6b314e5 0x16d633b867b06e2) (w 0x2f045008369092d 0x462259c4b316f6 0x239a33bc005000e 0x212c46c88271a4e)) (q (w 0x398a73cc8b711ba 0x3c0084e6390b2 0x9c442c40118012 0x39f608288849cf7) (w 0x24ba73fc5cd0d11 0x1b2406e4a999532 0x1b2634585e081bb 0x3a0624b83f70929))) (q (q (w 0x2342741c2530565 0x1c92742c8cf0b52 0x1c960068009001e 0x34004800f0e41) (w 0x244c45f89c49d0f 0x18a41f049c590b6 0x12ae25784aa9d13 0x2ed2745c3f50e31)) (q (w 0x16a43c84bb58382 0x40c1a384988f23 0x3a3e0f6880c9d1b 0x27dc057823d10b1) (w 0x39ce739875a9d23 0x3a4e1a080f90e6d 0x3a564568deb0fd5 0x3a5e09f81450fa9)))) (q (q (q (w 0x294a74cc1750685 0x22cc49e883701ee 0x1a6c34a89369d37 0x22844cf88ce9d3b) (w 0x22bc0e0892a9d3f 0x5c40ba82409d43 0x3a9607b8bd69d47 0x2fb2753cd1b1109)) (q (w 0x38044514ea9929e 0x3a5674a88f49c03 0x27e615989f90231 0x123e22f80d5091d) (w 0x1f84755c0671479 0x8ec1478d5c9d5b 0x3abe16982d1046e 0x3c006800910a1))) (q (q (w 0x3ac61e4897090a3 0x1fd2759c0f716e9 0x55a75ac143027e 0x3ade16882cf047e) (w 0x2352743c9151d0d 0x25c275cc80308de 0x20341584ebb876e 0x15cc0ac86e89d7b)) (q (w 0x1ba611085e1040e 0x1f4a428c8f110a1 0x3ae41dc87f108de 0x3aa478c5130a2a) (w 0x3af2075c6db0d86 0x42361c9f71b22 0x11bc49e40118fce 0x131c41b4ebf9032)))))) (q (q (q (q (q (w 0x209426388d69d83 0x3b1603381349d87 0x145c28984b51a75 0x24dc26388329a77) (w 0x23c425a8ebe9d8f 0x206422f88ea9d93 0x3b06760893c9d97 0x3b1269dcec91a75)) (q (w 0x19c3e94ec581aa 0x1f82764c133165e 0x2cd447c4de99bd2 0x8ec0a78cbc9d9b) (w 0x3b460a782d49d9f 0x20e446b807514e5 0x23ac5fc88389da7 0xedc4a94ed59032))) (q (q (w 0x141c28985151d72 0x291c6fb496f92de 0x5140a187d29bef 0x26e614889b89d73) (w 0x3082742ce8511ad 0x359433d4ed7966a 0x33b276cc8eb11d2 0x301276dc1331662)) (q (w 0x3544e68b7513c2 0x28f44f08998980b 0xd645b24999939a 0x3b7e06a89989dbb) (w 0x28542f582c11549 0x235a552c6590aca 0x3b8606a814317ee 0x26664b883ad1331)))) (q (q (q (w 0x50c5bb81431809 0x3b8e0a785ae96ef 0x2dda772c1431331 0x2fdc4624b7788be) (w 0x2574211826a9dcf 0x159c4bf83c306de 0x9ae6e48b37139a 0x75a31bc1750c6d)) (q (w 0x18dc54f8ee98b76 0x278c4aa4eeb8c9a 0x228446288d3074a 0x117c0a18b7717ee) (w 0xd72776c64901aa 0xd645b28aa99552 0x35422f8ee49ddf 0x1e5c7734ee59dda))) (q (q (w 0x35422f81431dc2 0x117c0a18b771332 0x3c46514ee181aa 0x95e0a182570566) (w 0x90404d80a119e9 0x20341478d3905a2 0x190c55f8c310b4a 0x3ada651c9f706b2)) (q (w 0x35e41c582d10242 0xac4159880d051e 0x27dc28886371b22 0x9040a781189dcf) (w 0x34e40ea82d11afa 0x214415882b3051e 0x27dc3218c311b22 0x172c60e4eed8c9a))))) (q (q (q (q (w 0xad415986891b22 0x2dd459b80f1095e 0x2ddc773848f1dda 0x3b9477089f704ae) (w 0x117c0a1850703f2 0x184426e4b7781aa 0x2c9a308c4a9095a 0x135c2864eed875a)) (q (w 0x44426f8cf10566 0x23dc0838b2489af 0x135c3f1884f1172 0x8f40ab811b091e) (w 0x95c16782d10476 0xa44772829b1dc2 0x141c21b845f16ee 0x53c72441078286))) (q (q (w 0x23f463f8e5a84af 0x14364788d3b1cda 0x25f20f8c2cd03e1 0x3b5c6ae48b9829e) (w 0x3a6c49748f190ca 0x34ee1db8ec696ef 0x129228bcec30a2e 0x35944bf4e49821e)) (q (w 0x341472dc8e511c2 0x2cd44994e9b91d2 0x145c2894ec7926e 0x392c26387048a2f) (w 0x27344ae87c30cc2 0x392c4b3882e8cc3 0x22d40e089309c97 0x3b043308ec69daf)))) (q (q (q (w 0x12fc55246618a26 0xdbc3d687bb0512 0x25ac3e18b37075a 0x238474d861712e2) (w 0x22dc45188e91a0a 0x193454588eb1096 0x50c283864f0c86 0x23a2552c649020e)) (q (w 0x11bc74dc64f0c86 0x3b0445c87f09dc3 0x23544b88b370772 0x35e61278d789dcb) (w 0x3bc67438ebb1091 0x259a779cec71269 0x1fc44bb87ed1922 0x270c4bf890e9deb))) (q (q (w 0x93c7438d5d1b22 0xacc11e8d909def 0x2e244138111059e 0xa1c47284c711b2) (w 0x1f0c4bf8b370f2e 0x23ac46f88e11aca 0x50c327864d1d36 0x3b845528649020e)) (q (w 0x26543f848df820e 0x18dc327884c932b 0x36047734aa58a22 0x2b5454285929dcf) (w 0x2dec0e0852b095e 0x3ba445188e3166e 0x2afc31b88e11dce 0x193c324864d1516)))))))) (q (q (q (q (q (q (q (w 0x41c0a1850703f2 0x41c77088df0a22 0x32e06583429df3 0x2384472857711d1) (w 0x239475d88c29df7 0x41c0a18ee10c9e 0x13045c24efd9df2 0x15442a788270302)) (q (w 0x33cc3f085d504ae 0x2b543b983c9077a 0x25c459b852b0786 0x228c4718b7b139a) (w 0x237447388e111ca 0x95c1ac8e788bab 0xf2465f87e116ca 0x23942ea8971075a))) (q (q (w 0x7e454f81430c9e 0x193477e8ee1070e 0x175677c81070c92 0x32b411d8ca31cf1) (w 0xb3c10d83030fc2 0x213273cc8e503f2 0x30c473c828f0522 0x3bec6de8bfe9cf3)) (q (w 0x23942b38e791af2 0x193c3218e9b11c2 0x3bf477081f90c9a 0x237c77c85d50c92) (w 0x30fa083c143020e 0x17560b7823d0afe 0x37a246fc1f30481 0x3e44524e799c02)))) (q (q (q (w 0x1b242ef4ee19046 0x7600e86e88d93 0x3952374c5671555 0x193c67d8d0517d2) (w 0x1d8435981330202 0x514033896b1322 0x20043ff88190fa6 0x41c283880b0fee)) (q (w 0x395601681929557 0x1fd2555c6431555 0x32b46828b37098e 0x193c28388191856) (w 0x2aae08386431556 0x1fac3f685a9199d 0x364c5ed4c2b8fe6 0x323277cc9331256))) (q (q (w 0x185c5e24c8d8b52 0x248c49489251242 0x17d62fa893a978b 0x141c77dc64f0309) (w 0x192440a8617050e 0xa4c08388171032 0x3f400e4aab9556 0x28f409982070202)) (q (w 0x51403382210792 0x1f4a00ec9910d66 0xb3c656821b1296 0xa4431b87f89dfb) (w 0x1a3c37c8efd051e 0x192477588110382 0x144408381f90ffe 0x1e3c3744efd9556))))) (q (q (q (q (w 0x205c326896b101e 0x32b43e98eff8c86 0x3c060838efd1026 0x1e3c37c86e90039) (w 0x22e43e9896b0d1e 0xa4c14888170ff2 0x3bf44098f01051e 0x7608388010ffe)) (q (w 0x1fe477ec6490c6d 0x144475b828f0522 0x41c00e8aab0a0e 0x193c1ae8b649557) (w 0x232a75bc64d06b2 0x2df42a880ab048a 0x20440e0852b172e 0x203c54f85671d6e))) (q (q (w 0x1d403688030c9a 0x1acc3b9813300c6 0x2dd44c889cd100e 0x205432188171a4e) (w 0x1fdc40581f90c92 0x1fd407b8eb51002 0x2aac40987ff003a 0x190c40b401d820e)) (q (w 0x1d8428b48cb820e 0xabc3fc451792d6 0x3c40db8b89047a 0x1ba409982051026) (w 0x1a3c3c786b30df2 0x1f4c033896b1322 0xb44167814f0436 0xabe083880f003a)))) (q (q (q (w 0x131c59b8cfd19f5 0x194c28382af0fea 0x232c083864d1032 0x205430b8efa855f) (w 0x232c32985070c92 0x41c15782871032 0xa4445c87f8855f 0x3ad43e982d1051e)) (q (w 0x41c1578139028a 0x1ba60b185a4855f 0x1c9245cc9a70409 0x25dc57d4725905a) (w 0x1a2409082b4905b 0x3b9c12088df03da 0xb440ab82cf0c92 0x8f477f88129197))) (q (q (w 0x141c0fc87d31196 0x7415782cf020e 0xe2c6b481189197 0x20346be80531af2) (w 0x2e246c882b10566 0x328c401497793ee 0x22e46be80750232 0x6dc0ea80f10c9a)) (q (w 0x192415882b31af2 0x8dc11d8db10ff2 0x4e44658cad047e 0x7e416782d10436) (w 0xabc00e89f7020e 0x19246498c3c9007 0xa4c14887f91197 0x41c1578803051e)))))) (q (q (q (q (q (w 0x2a7c4bb401d803a 0x41e167864d047a 0xabe409845f11c9 0x200e3f98eb1126d) (w 0x269e3fa845f104d 0x2352555c61712fd 0x34ca649c7f100d6 0x7d40304ca386ee)) (q (w 0x7d60fa838480c3 0x356a173c2e718c1 0x14045f34385921e 0x318627f8e8c97cf) (w 0x302a67dc5110c6d 0x2fc6ba4c0b85d6 0x34ce2808dda817f 0x2dca5f7c69317dd))) (q (q (w 0x1a5455044f789ee 0x2dce34b8cce9543 0x28da667c4f31be5 0x10941f64a379a96) (w 0x356e0618d7c87db 0x16da6b4c2e51c31 0x140472e45b78a76 0x35d609e8e928a03)) (q (w 0xc0a4d1cd4b1345 0x13ec6ef43038d36 0x2fde2828bf689f7 0xad24b0c4f312c1) (w 0x141436c4d7d9b6e 0x13d627a8cca8db3 0x1b22075c14101d5 0x13cc69346c98d22)))) (q (q (q (w 0x13de34c84f689e7 0x37aa665c4fd19d9 0xa3c6cb4ced89fe 0x365e6a58e1e9a4f) (w 0x13ca27ec4fd1d01 0xee41c944f3827e 0xac42a188589b63 0x3af26dbca3f0b3e)) (q (w 0x31166a5827d188a 0x23444668aed12cd 0x24d477c892295db 0x377e1e48ef49bb7) (w 0x105421382e917bd 0x364c35b442794ce 0x2f7e409893511ca 0x7cc0ed8e910561))) (q (q (w 0x23da6c9cd79187a 0x7bc4064deb96e6 0x386642c8ebc9be7 0x27ac34387531a51) (w 0x3a8c69c4d2982f2 0x2394110899e9c3f 0x7b40ed4e5d91c6 0x33fe11d8cfe9d03)) (q (w 0x2412746c28f05a1 0x360442a4e938b52 0x3af631b8d791d63 0x1c403683fd1895) (w 0x15c409a8443088a 0x25fc32c80d50a02 0x242c45d8cfd1012 0x1b6c4b587ad10a6))))) (q (q (q (q (w 0x4e44e689e10d1e 0x3b9e00e890b0c2e 0x2d8e09c8b631479 0x19c4638e210fc9) (w 0x19642b28b6300ea 0x24344b587ad0c2e 0xb141254ef5803a 0x241c6828ef49df7)) (q (w 0x236c48689091dce 0x2062773c01d1216 0x324430b80671882 0x204c76287ec9deb) (w 0x31060338c409d8b 0x203a77fc7d50fea 0x2052780c7e91882 0x23a2781c7ef1882))) (q (q (w 0x31063f888171882 0x196476285671e01 0x1a3c77a87ad0db6 0x396c7818c4112d6) (w 0x33da72dcc410c9a 0x3c407b82430572 0x81476485ff036e 0x1bd436d87a10876)) (q (w 0x1f2c34789cd147a 0x1f4c30b80670442 0x1fd440a88191026 0x397c6f44f0588c6) (w 0x3ac36d80d30782 0x19c110868f1d5a 0x1f84472846908e2 0x212c46e88b7104e)))) (q (q (q (w 0x310472d8f05100a 0x38b406d8a3c81d7 0x92c38087030006 0x17f416d815d04c6) (w 0x5764e687a118fa 0x81c376821d038d 0x4ac35487d30412 0x152c22280db01aa)) (q (w 0x57c16e852b0a92 0x3dc3268f0102ba 0x3bfc76480f301ea 0x1b6c4f087c30cb2) (w 0x273477a87ad0dea 0x5764b587cb0d1e 0x24a44178c15101d 0x3c0a0e3ca3b11e6))) (q (q (w 0xacc67b415d82ba 0x3b2412180f101ee 0x10ec35987a10bfe 0x185c51e8991139a) (w 0x206423187d300ce 0x57423187f5102a 0x87407a8a7c82bb 0x1acc5ea80911bd2)) (q (w 0x34c06880e90d82 0x28f44c882890516 0x22dc46e884b166a 0x3b62048c7e100ce) (w 0x100426585ff1df6 0x1aa43a187230e06 0x29cc07a80f71b56 0x1e8423484711bd2))))))) (q (q (q (q (q (q (w 0x34c06886b30f76 0x26444b589cd0122 0x239c3f08067147a 0x237445b8d65104e) (w 0x57440288eb1096 0x3b9c0a981551882 0x44415940918272 0x246324809081d3)) (q (w 0x5763f884630fa5 0x311221dc4631031 0x41c148828f059a 0xad460e8c3c820f) (w 0x229c4ea8ebd1af2 0x2cbc07b8d6301e2 0x3414404882b01aa 0x19c46387e5029e))) (q (q (w 0x1acc3a68b6300ea 0x740fc88db1322 0x3a4456d45498272 0xad41598df303de) (w 0x310a2ffcc3d13ee 0xb3c5a18ceb183a 0x2b646c98ba90a42 0x44c5948115158a)) (q (w 0x17fc61e815309a6 0x3b246f446c19af2 0x17fc07889910d66 0x55409c81f91af2) (w 0x1f722ffc0910a92 0x3bfc07b8dd11d56 0x26443598e791d92 0x54c0aa85ff0ddb)))) (q (q (q (w 0x152604881390a92 0x28cc22282f1154d 0x2dd43a68063118e 0x3544c88a3d17ee) (w 0x1f940a78d051012 0x7446d8b6300ce 0x39922ffc5490272 0xb3c10d820516e6)) (q (w 0xad40db8df30522 0x1e3c7628ec901e2 0x25ac78086b30df2 0x387c4fb89910d1e) (w 0x340a380c5a703f2 0x2b1431c85211956 0x30f24eac4d31652 0x1c060fc8e1f0e02))) (q (q (w 0x1f8446c80671ce9 0x387c4ea8701104e 0x4e40fc864d020e 0x5540a980910a92) (w 0x54c0aa86ed0bfe 0x190c32481390bfe 0x41e06a8b5a8123 0x15262938bcb0909)) (q (w 0x17fe5bf8cc51669 0x23da376ccf71145 0x118c3e147019832 0x1fe44e18d5d109a) (w 0x2b6e2678b18954f 0x202406a8ddd1321 0x1c125b1c8db1a0a 0x3102382cbab166a))))) (q (q (q (q (w 0x30563f888170282 0x310a620ced511f9 0xa440fc824103da 0x311604882d105a6) (w 0x357442680d51b69 0x8dc4288c210ff2 0xb4c4e689e1188a 0x244168828f0522)) (q (w 0x239c5fc8834988b 0x5043ea4cc5902a 0x19c09e8a729ac7 0x1fcc47e88391b27) (w 0x23e46c988349b57 0xeb43644d938fde 0x149c40087f70d93 0x33dc2318457057a))) (q (q (w 0x33de59a85ff08a6 0x23f4511c0d51445 0x33dc3f98819116a 0x23640a08cec9bd3) (w 0x33b640287e11146 0x1fbc4588a2311f1 0x30546768de9102a 0x86c5ef8aa7046e)) (q (w 0xb4c1438291051e 0x2d8c622809105a2 0x25ac3d6878f003a 0x2a9a511c9910d66) (w 0x6125b1c2870522 0x185c00e890b1792 0x744858909121a 0x4ec41c4c458122)))) (q (q (q (w 0x118c09d882699db 0x3ac5ae8ced166a 0x9040f682b50222 0xb4416982870522) (w 0x3054511809103f2 0x37a609d883299db 0x23c43fc84631099 0xa1c147823711e3)) (q (w 0x396e67f82d105a6 0x33b60488ced1d5e 0x30cc26a83f119e1 0x1fbc0a0806701d6) (w 0x396c49c88e7102a 0x288c0488ced1272 0x26143b740eb988a 0x19344814c458a4a))) (q (q (w 0x241c682861712fe 0x33b600e890b121a 0x149c23482bd0d91 0x201442588b71146) (w 0x17fc59a8cf708a6 0x50477a86b68bff 0x17fc47587f31032 0xb4c143821b17be)) (q (w 0x25ac3d6878f05a2 0x2440758ced182a 0x1b260488e5b0bff 0x3aba60ac13b16b5) (w 0x17fe04885ff0d92 0xeb432b864d1aad 0x305441a84d50a4a 0x22c4499846301aa)))))) (q (q (q (q (q (w 0x242440a88e71272 0x288c048801d0bfe 0x3ac4c886b312d6 0xa3c4788d5c81d7) (w 0x285c16885ff850e 0x3ae04880eb1372 0x195e5ae813b1ac5 0x23ca075c64301d5)) (q (w 0x1b2622283a505f2 0x23c64c886b31b89 0xac2511c09105a1 0x36f42e18df31b22) (w 0x625aec9f7187a 0x186c37a85730ace 0x6143e58bab120a 0x215468281df1862))) (q (q (w 0x23fc4848907114e 0x1c9200cc90b10a6 0x18545fc868709d2 0x118c4c887c30d66) (w 0x357442687f910a2 0x148c56286868ae7 0x15cc61880ca99db 0x33b4270863909a6)) (q (w 0xb4c10d8b5d0032 0x7451182870522 0x6604880eb1d1a 0xfe43618bbb1089) (w 0x134c27488510e4a 0x7442a8ced095e 0x3a344dc8a171842 0x6450b89b9109a)))) (q (q (q (w 0x190c04880eb1d1a 0x149c21c85488033 0x3ae2d48b728123 0x24221cc3bb17cd) (w 0x253c5d54091963a 0x118c40845739302 0x7b43614a2391c6 0x2c76746898f05a6)) (q (w 0x625aec4d30a49 0x257c4b340198c92 0x16a467c895f96e6 0x220443d88790c2e) (w 0x8ac4f8887f10fa 0x307a43dc1710436 0x21ec1674bbb81f2 0x21ee14880190c9a))) (q (q (w 0x21c41788eed10d9 0x36d42228bed0bc2 0x1eb43da87450f2a 0x118c2b380d512ce) (w 0x185c32687fb10f2 0x21f4440886f0fb2 0x8ac4f8823b10fe 0x21ec0b880190436)) (q (w 0x21b60c389fa8ff7 0x1fee14887fb059d 0x21be2d4861712bd 0x242448389051206) (w 0x266c47b4871921a 0x1e5c3b08e6d100e 0x21c44b58b371006 0x1fc243ccd050436))))) (q (q (q (q (w 0x24f449a892f1ac2 0x8c468288791216 0x3b1a43cc1390436 0xa1c09c86e10e0a) (w 0x2582370ca471a0a 0x23a440b88fb01aa 0x291c37089391216 0x1e72370cd050272)) (q (w 0x23b430b83f90a56 0x242448389051206 0x3b323cec90d11b6 0x1e763ce88030f2e) (w 0x242c49e879711f5 0x3414370814f0f3a 0x4e443c82cf050e 0x204a370c01918a2))) (q (q (w 0x12bc6ef88e5180a 0x25ac59b89710f5a 0x86c09c8d0510e2 0x314416786e10462) (w 0x33f416446e18032 0x24d449787f10b52 0x1b8448588e9127a 0x4e4167821b0462)) (q (w 0x377a164c01918a2 0x25ac4b88ec70f5a 0x1b8668282870272 0x53c4b587610cc1) (w 0x341414381390dc2 0x243459a89088cc3 0x341414386610dc3 0x3b040a78dde8cc3)))) (q (q (q (w 0x25ac59b89710f5a 0x3414330890b126a 0xb2632681390592 0x23da330c1d11b6d) (w 0x25c43d684b51bbe 0x4e44b58b371006 0x2aac481479d9a0a 0x1e744868909120e)) (q (w 0x26044b848039a0a 0x231a438c1390fbe 0x21c448387e51d52 0x200c64a896b0f1e) (w 0x200e167821b153e 0x1fc41e48cfd12e1 0x200c48588e9126a 0x200e09c82cf0462))) (q (q (w 0x2a7c3ce8c9510e1 0x37dc64a85168f3b 0x4e4370879d029e 0x200c6828287153e) (w 0x145e00c8c510592 0x357477287971aa5 0x341428b890b127a 0x4e454f8803051e)) (q (w 0xb2400c8c510ff6 0x2f414242c98c9a 0x82c0e785178232 0x17d2370c2b10566) (w 0x16542cb89670b52 0x1d14526895d0886 0x159c2f0878f0f26 0x16a44c48afa8beb))))))))) (q (q (q (q (q (q (q (q (w 0xeb419d85f51252 0xac0678a8f0756 0x16541c78aec8beb 0x29344ae812f088a) (w 0x1e3c3c986db0e8a 0x1fca3c9cb730f36 0x1e4c2d488d713e6 0xeec36885de8f27)) (q (w 0x1fa446685a900d2 0x33c2fa87931252 0x16a4295877c8beb 0x23ac47388e112ce) (w 0x1d422fac5f51aca 0x1941fe80038006 0x1e8409784431df2 0x1e1c3c086db13c2))) (q (q (w 0x23441d5833b0b2e 0x1fb4295826113e6 0x216c45f88e51d0e 0x33c2fa89231266) (w 0x2a3a2fac02b0026 0x259c46787b51486 0x248430b89f30ace 0x24ac49888e30fd6)) (q (w 0x17d606785f5125a 0x14ac2d48a6516e5 0x203c40a88190da3 0x239c36888e08ea3) (w 0x1b463a8846311d6 0x1d4647284631025 0x44c14285f501c1 0x6dc105820d01e2)))) (q (q (q (w 0x3bdc37082b10566 0xe122fac21b0536 0x6dc51f89f101d6 0x288c3a8821b0da2) (w 0x6411382cd0bea 0x3ae4b5878f0272 0xe165d587051aad 0x17d64708463101d)) (q (w 0x310430b8cc511f1 0x205430b88188da3 0x159c32d8d6508c6 0x1c165ef83850bea) (w 0x1eb407582cf050e 0x5540a987fb12d6 0x3ae00c82c90002 0x1a41d683a911a9))) (q (q (w 0x1b6c3c7812f15f6 0x3843c38a4d0056 0xa1407881130b26 0x349c15981b7041a) (w 0x35746c886e10562 0x24741678d090436 0x23a440b80d50b52 0x7240318d708dc3)) (q (w 0x1b8416685ff147a 0x205c3f8852b01aa 0x24f449a892f124e 0x4075893911d2) (w 0x54c3fd81390032 0x21ba075c2c902aa 0x22c445788ab08c6 0x22b43ff88a3116a))))) (q (q (q (q (w 0x1b8607b8b2e8bff 0x25fc2d48d651032 0xb0c5e2477d96e6 0x323449847939252) (w 0x1e4c5b9897f0efa 0x10ec475477d9c96 0x288c2fa8b730b52 0x3034597443b8efa)) (q (w 0x10ec3bec8e51026 0x1e3c3d687bb0d66 0x10ee2ff896b1322 0xa1c4b587ad0e09) (w 0x10ee21d821b059e 0x17fe41b80d51d65 0x1c1647488171166 0x54c09c80eb0876))) (q (q (w 0x89c6b540eb8592 0x228221dc0010cc2 0x111445282f9192a 0x259c3d68745074a) (w 0x22ac6e884630c2e 0x228c45a88b1115e 0x1d1654f88b30ffe 0x2fb43688c9515d9)) (q (w 0x32443c787ad0d66 0x159c4bf896b1322 0x32540e346d1953e 0x1fa436c88cd11c2) (w 0x2a7c36889251476 0x27bc64a8700838f 0x1b4c46889bf1402 0x20cc06a8c4913e6)))) (q (q (q (w 0x23943f68813181a 0x71c4918933126e 0x354440c41c7953e 0x3b62368c7f5102a) (w 0x118c47588270586 0xeb429084af0da2 0x25ac3c787bb0bc2 0x17d43a884530ace)) (q (w 0x363a0e3c745038e 0x34e41678b630396 0x6400081c70436 0x23a42ff8816838f) (w 0x3ac21d8745038e 0x1fec09c8019153e 0x1934164815502a6 0x71e0f3865a81d7))) (q (q (w 0x1fe477880d51331 0x10f45d642c990aa 0x1fd440a8b5b0a56 0x41c419443b88c6) (w 0x30345a045ff9026 0x28da368c8e51026 0x72462147019a8e 0x36044fe8d3902c2)) (q (w 0x2c423a2c2331a96 0x9fc10981ef0c9a 0x36044fe8d3902c2 0x6400082331a96) (w 0x1a440f40eb81d6 0x1fcc40c88d71a9a 0x20643c9c46311d6 0xa3c553479b91d6)))))) (q (q (q (q (q (w 0x1e76113822b050e 0x23f5ce971b8d 0x1e7416847fb8032 0x6607580190002) (w 0xb4a1c2c3851de5 0x200cc0eb0032 0x192400c40eb8cfa 0x203c083882e8033)) (q (w 0x22ba3cec8e11156 0x20da2ffc8e50bfe 0x23a440b88b3020e 0xf1e1e3871c820f) (w 0x2e12401cde91025 0x20aa407c5510042 0x8843f4486f8276 0x159c38a48719246))) (q (q (w 0x21e674389c30cb6 0xf1a43dc3c91cd9 0x1fb21e3c16b0782 0x3dc15348bf97ae) (w 0x4ec41a49618586 0x19c5394981902a 0x262645288230fba 0x23ea00cc64f0031)) (q (w 0x193c3fd499b9bd6 0xe2c09089768ff7 0x3a341598d79051e 0x2a7c31b86c31b22) (w 0x2dd2361cd8113ee 0xa1406780f10272 0x36f415982cd1a4e 0x1fec11582271b22)))) (q (q (q (w 0x310a4bbc01913ee 0x34e41488c3d1be6 0x644fb8977059e 0x1984115886c92ef) (w 0x3a346de46619862 0x2a7c330897705a6 0x350a330c0190ff6 0x21b66c082331772)) (q (w 0x1fec43686490cc1 0x1a22330c01913ee 0x323c5b94977939e 0x333410949c38436) (w 0x27ce115818713e3 0x1f4a164c2c91099 0xeb43ef87e11dbe 0x26444da8971164a))) (q (q (w 0x18642d683c69487 0x25fc5b9828b0bc2 0x20242b987e5129e 0x23fc45d8853120a) (w 0x290c48489031216 0xf1e68287cb0f2a 0x25c406a89990fbd 0x16b647289071026)) (q (w 0x984167821b078e 0x34244f98d050592 0xf1e33087fb0272 0xf1c30cc231059d) (w 0x185406543c78ff6 0xb3c4e6895d12ce 0x4e40a9879d0bfe 0x2e1245dc9910d66))))) (q (q (q (q (w 0x2fb42348bad01a6 0x1f84402852b16b6 0xc9421d88e7104e 0xdc445d86ed1446) (w 0x86c5b985e10a76 0x41c3ce8567059e 0xf1c0a981550bfe 0x264435981390032)) (q (w 0x1f2c3ca89cd0ee6 0x15dc3ce43c78cc2 0x1fa245dc5ff020e 0x26d42b98577164a) (w 0x27122b9cd051322 0x29fc30d8971077e 0x241c3f6856d0ade 0x2eac2b989231266))) (q (q (w 0x34144e6895d030a 0x242c59287f0830b 0x22ec0a78185126a 0x4e468282c903be) (w 0x6164c889b50d66 0x3440328c690601 0x11c45d686d901a6 0x14ac7008b5b1b8a)) (q (w 0x209c3f088051652 0x196c21d861511ce 0x1bb451189411286 0x41c3ce88bb0ace) (w 0x6140a981550bfe 0xf1c143828f0522 0x2734359895d0ee6 0x4e433080191322)))) (q (q (q (w 0x1fec30c815681a7 0x25fc30a89c2830b 0x4e452189031216 0x16b43e587951a0a) (w 0x32b41678d050272 0x1c520c2c019030a 0xa447438d5d0aee 0x34140c28287051e)) (q (w 0x61600c80d31862 0x27d40ff83c10bc1 0x10f406c869f0aa6 0x36d2164c01700ca) (w 0x270c16743c79776 0x1e744b382870c2a 0x25743ca88bb020e 0x26444e687cb0d66))) (q (q (w 0x4e436881530272 0x61400c866102a6 0x2dd41648132820f 0x3dc35987730f2a) (w 0x1f4c4c889cd0f96 0x202c3fb88010fea 0x115c2fa84630ace 0x34e442642c988c2)) (q (w 0x18c30a8a391386 0x1e5407681330cb6 0x1f2c5ba86b312ba 0x20147008991139a) (w 0x1c142fa82c90ace 0x24d2076c6ed0272 0x55408380ed0ea2 0x34c618818502a6))))))) (q (q (q (q (q (q (w 0x19243fd86610032 0x3b65e4857681a7 0x1c5407684630ff1 0x3404743884d1aba) (w 0x1fec0698e8d13d2 0x352c43640d38c9e 0x6406987fb0466 0x36f41488b1c8033)) (q (w 0x34e74682d305a2 0x33b2076c4d30945 0x1d7c344410789d2 0x616274852505a6) (w 0x2c9200cc64d0031 0x2f468a4145828a 0x72440642c981c2 0x159c55a8c2a8877))) (q (q (w 0x24a4416892088af 0xeb4729446188ae 0xd6426e87d08adf 0xfc425787168ae7) (w 0x129a2d6c4ad0952 0xd6435045f589be 0x186617c88d28bff 0x2492330c3f91c71)) (q (w 0x18661d284450c32 0x3ba2368cbd105dd 0xde458346378c6e 0x2f841d082e305d6) (w 0x1c1654d83a08db3 0xa140d48b790be1 0x1c5605e80c31ab6 0x15602a804d0d41)))) (q (q (q (w 0x129238bc39b06c1 0x14ac6b34751869e 0xff61fe8e8a8fd3 0x37ea3fdc33b15c1) (w 0x140c471480187b6 0x378c2d48a5a9017 0xd645a4482d8d1a 0x385c5428b729177)) (q (w 0x1abc37788eb0f1e 0x202c03382211cba 0x21a2357c0f711ca 0x385c0a98aef1152) (w 0x2b743eb86d10a92 0x287452f8ba107ae 0x218c70246ef93b6 0x612454c1550e7a))) (q (q (w 0x209c475818582a6 0x884357882d905a 0x14ac2b388a90fc2 0x2a2c47088a311ca) (w 0x28bc50e86ef0a06 0x202c50c864d0c86 0x276c52f8abf1d6e 0x159c110882c8ddf)) (q (w 0x202c52f88e50d5e 0x360469c8aa48d5f 0x209c7008a5311d6 0x165c3c386b50c92) (w 0x2a2c32688e10a56 0x20b650c88a30382 0x20b4454c4d50a11 0xf5c19d8a950436))))) (q (q (q (q (w 0x14ac0e086af1742 0x2a2c47088a30fc2 0x28bc52f880b0a06 0x18c50c864d0c86) (w 0x3b7437789db00fa 0x1f655f89db000a 0x3254377ccab1651 0xd6467a8ba113ae)) (q (w 0x1f40c680831526 0x1452f8abf0c92 0x34a03ec9db143a 0x1f4069ca5f0d82) (w 0x92a360c6430c92 0x10740598b450e36 0x17ec5ed85b904c6 0x1ed43d187c10cb6))) (q (q (w 0x27646b285a903f6 0x239429585670d82 0x1a342818a8b11c2 0xa6c3218a2f0916) (w 0x1934324880b00fa 0x190c36142639432 0x2e2411c8d848d83 0x33742c28d790012)) (q (w 0x2e841eb86c1103a 0x1f43218a1d04c6 0x276c3268e0b0c92 0x385c344426394be) (w 0x14ac2b386748d83 0x140c54588e111ca 0x1a3460e86c113b2 0x382c4058643145e)))) (q (q (q (w 0x395c0db8a5f0c9a 0x20c0c682170436 0x2233ac9db04c6 0x2b74117881d1a52) (w 0x85c0e4867507ae 0x98c0c680831cae 0x190c52f864d1c16 0x1f603e89db143a)) (q (w 0x32ac55f8b291899 0x2e845cd83cb13ae 0x28744ed807d06b2 0x6ac21d407d94be) (w 0x1f2131c2170432 0x1f63278a290c9e 0x238221dc5031365 0x140c47246758a06))) (q (q (w 0x14ac53585b88d87 0x190c517850311ce 0x12bc26989d90b52 0x30425684a70676) (w 0x28a43248a5f017a 0x1f421d86c30cea 0x14ac35740c19016 0x140c47388a30fc2)) (q (w 0x297c4ed80d30e7a 0x190c517880b1452 0xb3a069ce171432 0xa1c121828516f2) (w 0x1ed43d1865b17b6 0x239c6b2852b03f6 0x34c4ec85a90a06 0x202c324868d1432)))))) (q (q (q (q (q (w 0x3043218a2f0ace 0x30633a86c300fa 0x89c069c27f1a7d 0x7ee34485cd1a12) (w 0x95415c8c1d0d81 0x297c4ed87290226 0x1ca470b81fb1452 0x28a452f864913b6)) (q (w 0x306060807d0876 0x25743c787bb038d 0x2d2c2348781149a 0x16a42b3868d149e) (w 0xbc43b841c78a56 0x271c2dc83a10f76 0x14ac52f87d1095e 0xcec0e3880483f7))) (q (q (w 0x23744738d6503f6 0x2764281884b116e 0x202c3218a2f0182 0x28a432489db143a) (w 0x1f421d86c30cea 0x325470b87d08183 0x1f421d80c106b2 0x276c5148649153e)) (q (w 0x2c08a87688183 0x12a4267841483f7 0x15415cca5f095a 0x1924514800b06b6) (w 0x3064ed807d0182 0xd62c380350671 0x25ca060c64f0181 0x36342958a4f0f6e)))) (q (q (q (w 0x2e6233ac9191222 0x244448f8d8d0b52 0x2db2357c5670d1a 0x1b0634685a914da) (w 0x1b0e0ba8ac51651 0x1c6e17483790edd 0xd6c5b086490571 0x297c1eb807d0876)) (q (w 0x1c5215cca290182 0x1b442c488690366 0x286c04d8dd71482 0x2c345e9886d0752) (w 0x1f42698aef0a4a 0x297c1eb8b9f143a 0x10ee15c8a290182 0x2c346d38e0315d5))) (q (q (w 0x297c1eb8b9f143a 0x380c5ec46d19452 0x26c42928c970f9e 0x297c1eb8b9f143a) (w 0x55404247159452 0x2bbc26782ef07a6 0xf5c5cf87150da2 0x1ca650e8a2914be)) (q (w 0x2145d7809b1901 0x1f439485ff164e 0xae40058a1d07ae 0x1c543688aef099e) (w 0x297c51480c10876 0x27f40698cee8573 0x2bbc26a87450466 0x28a421d87150da2))))) (q (q (q (q (w 0x34e15c8a5f0182 0x16945d7820d1901 0x34c70185ff164e 0x2bbc26782b9157e) (w 0x1f421d87150da2 0x28a40608a5f07ae 0x1124251407d943a 0x3372060ca5f1492)) (q (w 0x2072069c7d70a82 0x1f215ccbe30a82 0xcd466e407d8c9e 0x10ee64b835901a6) (w 0x17fe2a085430bd5 0x12a203ec07d13b5 0x4b21abc357022a 0x22845fd8a531382))) (q (q (w 0x193c03e46d1904a 0x2d84254407d8c9a 0x103c565471586b6 0x1d1662a8b0a8e53) (w 0x141603e85051111 0x112e585844b1601 0x24523b4c34f1615 0x1da2357c90f0d5e)) (q (w 0x30652f80c10bfe 0x245448f86751239 0x297c2298769121e 0x11241d046758c96) (w 0x2e9c33a87718946 0x30628280c114be 0x3044ef87690ee1 0x260a060c50514be)))) (q (q (q (w 0x14140608b270892 0x222a060ca5f0a42 0x304224c07d0a06 0x313432586ae8183) (w 0x11e4585853f123a 0x2252281ca5f08a6 0x22443fe8d9b038e 0x227c44d8887107e)) (q (w 0x71e03e8899112e 0x1d52357ca5f07ae 0x2bec033821b042e 0x293436d878f025a) (w 0x2a0c3f88b4b0f0e 0xa449a893d125e 0x33c05e80df0d5e 0xcec1cd839908a2))) (q (q (w 0x1a3425384a301e2 0x10dc1e883d900fa 0x4e41d683cb0a06 0x297c06083d70c96) (w 0x159c36040298a0a 0x24746c68911121e 0x275c48a891f1232 0x192c01483f1080a)) (q (w 0x297c06083d7075a 0x14fc4eb40298a0a 0xf5c4c18c4d080a 0x190401440df8796) (w 0xf5c1e585030a46 0x141406080df075a 0x34c42e6402994be 0x2bcc03e86890ebe)))))))) (q (q (q (q (q (q (q (w 0xf2c1eb83d1179a 0xa44ef89d7080a 0x11242828a5f0182 0x1f427f888c8053) (w 0x2c2a014c0290183 0x16f458540df86a2 0x11dc06f89cb160e 0x191c01440df95de)) (q (w 0x17fc69540298892 0x11344498a1e825b 0x1f452f851b08ee 0x5544fe80848797) (w 0xd6c228802309ff 0xc1c66d83a90936 0x297c29382870052 0x133c26885ff05de))) (q (q (w 0x71a281ca5f0052 0xc1c1d0833b0ca6 0x313432584cf05de 0x14cc52f84d109a6) (w 0x1f41e585031126 0x141452f8029099e 0x11dc48e82ee838f 0x367401a43cb88f2)) (q (w 0x8c0aa808509fe 0xea424d835b08a2 0x247417783070742 0xf2c29386410c96) (w 0xa426784d1038e 0x71e143850514be 0x313422686750741 0x11e4096864b153e)))) (q (q (q (w 0x141452f84d109a6 0xb34380412d8052 0x134c03e84ff14aa 0x1904293802914be) (w 0x2c9c66e85850c96 0x11441d4802309a6 0xd6c09683070936 0x13442ff82ef19b6)) (q (w 0x141452f8029099e 0x21e43d785b880fb 0x247c48c891d1222 0x5e40b98177122a) (w 0x8ac0d882ce8797 0x13fc5e7833889ff 0x55404280350456 0xf2c1778a5f0a4e))) (q (q (w 0x134434684af09a6 0x8c0148a5f099e 0x11441d0835b0752 0xbbc18383a10936) (w 0x14cc62683cb099e 0x1a3425784d3038e 0x1414320864b00fa 0xa452f84d1025a)) (q (w 0x159c3c840358c8e 0x24746c6890f1222 0x31344e38915123e 0xf5c29986410c96) (w 0x134426984af0a0a 0xd41d6802914be 0x212014c4490c8e 0x8e44064035841a))))) (q (q (q (q (w 0x32fc01a85a480fb 0x4b624d83a2806b 0x3020e3cda10b49 0x10245a140298052) (w 0xacc31b40c185d2 0x208452988848797 0x17fc66c4449912e 0x13fe0e787bc8937)) (q (w 0xd8a281c63d18dd 0x1ac4060450586ea 0x14fe6018a908183 0x25aa1bfc37f0b39) (w 0x1a4449b45bd8052 0x34fc2f746758d2e 0x1a4434989348d1b 0xa408284948d5f))) (q (q (w 0x2642360c9551662 0x374c40447558052 0xa459b47719d72 0x1e4611e8cbc8f0f) (w 0x2c1a3d1c37d10bd 0x2cda1bec37d0706 0xf8c29347af98fe 0x1ede0a98e288f6b)) (q (w 0x2f023e0c6751279 0x3a4c48347cf8052 0x23141db88f68faf 0xa43d788ec9017) (w 0x20762dd8ae48f5f 0xaaa416c2e31991 0x1a5c468484b8382 0x1a5c495485f91aa)))) (q (q (q (w 0x1a5c47b4879925e 0x1a6446a48e191f6 0x1a646ae490f918e 0x1a5c3f8492590aa) (w 0x2a6434c89049287 0xa414d80010382 0x1ed60aa87b4929f 0x259e49386971245)) (q (w 0x25ae34b83bb0fe1 0x1eba4b9c477139d 0x23ec47686990286 0x8ec65e47af900e) (w 0x266607c8e129323 0x20e44988b531da5 0x39cc61c49b391ae 0x1abe35787c09387))) (q (q (w 0x22d441185d11311 0x30e441245d1914a 0xd0461c88308f83 0x22d601484930f82) (w 0xa44958e6f05e9 0x94c0e4885885eb 0x124608684909313 0x262615a89890565)) (q (w 0x379a4e2c0291db5 0x1a5446b49d9845e 0x58c15849db918e 0x43424889a10212) (w 0x12463eb890c821b 0x29ea3ebc1cf02c5 0x27ce16982d1162a 0x286674e8e591219)))))) (q (q (q (q (q (w 0x25ba4e6c0291399 0x32c698496f8052 0xa459c4a1d8686 0x1f611e807c943f) (w 0x27dc2dd84eb160d 0x1976014865c9447 0x4d2098c0290261 0xa422041358052)) (q (w 0x144e01485128883 0x4ba099c0290265 0xa409b412f8052 0x125e0148496826f) (w 0x124a24ac0290929 0xa428a44938052 0x111601484448a2b 0x110a223c029088d))) (q (q (w 0xa424c44438052 0xe4e01483928933 0xe421cac0290729 0xa41cb43918052) (w 0x28a60148a3c872f 0x2c92517c0291469 0xa459a4a358052 0x290e0148b5a947b)) (q (w 0x1a3a3e1c0290f85 0xa45bd468f8052 0x1f2e01487ca949b 0x31da1a6c0290699) (w 0xa45cb4a4f8052 0x297e0148b7494b7 0x31aa532c0291831 0xa40004a6b8052)))) (q (q (q (w 0x25c601489708003 0x25ea189c0290625 0xa463e497b8052 0x25fe014897e94db) (w 0x2e324dec0291379 0xa46e24a7b8052 0x2a0e0148b7e94ff 0x1c2a181c0290605)) (q (w 0xa46e4470b8052 0x2a560148dd8950b 0xa922c7c0290b1d 0xa471e42a58052) (w 0x2a9e0148e60954b 0x12ca0ffc02903fd 0xa45be44b38052 0x1f1e01487c69557))) (q (q (w 0x9aa247c029091d 0xa474a426b8052 0x22e601488b8956b 0xe1200ec0290039) (w 0xa42bb43858052 0x2bae0148ef28aef 0x1b22478c02911e1 0xa46d846c98052)) (q (w 0x1e76014879c95db 0x303a579c0291829 0xa42864b018052 0x3ae01480ea8a1b) (w 0x2e0a583c0291755 0xa400c4b118052 0x1d8e01487628033 0xf1a30cc0290c31))))) (q (q (q (q (w 0xa475d43c78052 0x279601489e4962b 0x1daa58ec0291701 0xa42d6476b8052) (w 0xa601481448b5b 0xa040b280230431 0x39dc3aa414584aa 0x2e941bc8c16964b)) (q (w 0x125a59ac3d70bde 0x199c66a4b379662 0x226a59cc3d7161a 0xcec59b4b418c86) (w 0x3544f24b3797f2 0x2d6e3a6844496a7 0x207a56bc51f15ad 0x2d8646b8d4d00ea))) (q (q (w 0x2d8e2df8e350bdd 0x2d025b6c2170001 0xb0c4554b418c7a 0x1b444674b75905e) (w 0x22b473888228da3 0x11f25bdc8a51142 0x18c468b4b7d8d62 0x2b245ba463199c6)) (q (w 0x27bc37a867f040a 0x24a409a86d30dae 0x78c0228b6a9593 0x19fc38482051a66) (w 0x26dc44f88871122 0x1b5c4f789e10dea 0x4d451786d30daa 0x2b24444888b05f2)))) (q (q (q (w 0x2e8401a404597ca 0x169c022835919ea 0x17ac5aa826104e2 0x12bc267851d0c76) (w 0x17cc33786150c62 0x18fc55e85111682 0x86c0aa81530272 0x34944fe8001059e)) (q (w 0xd6321864105a2 0x16042f486b10a41 0x4d201ac2cf006a 0x1161c9873b0db6) (w 0x2df22c0c6d111ad 0x1c6c586463188fe 0x18c428f851b0bd6 0x2d042f980350cce))) (q (q (w 0xa5c30540358c82 0x24822f5c643052a 0x20bc51d88ab14a6 0x26dc2238be71a9a) (w 0x1b5436b89bf13c2 0x16041f881350da6 0x342c2f585bf1686 0x54c09c863f0a22)) (q (w 0xeb46e085ed1a4a 0xb342f8851d07ba 0x1904321888b0cd2 0x85401281948b03) (w 0x592318c74b0bd7 0xad452582b1022a 0x2245348581005e 0x37cc18a86310002))))))) (q (q (q (q (q (w 0x35a42f68dc1006e 0x190c0aa82cd0116 0xa5414b863f0c82 0x1ac201bc0350cd2) (w 0x19ac01b847d1376 0xd63218893006a 0x17b201bc087042d 0x2260f782cf0cd2)) (q (w 0x8540448c8913f9 0x18fc6a58195004a 0x27f22c0c5110b06 0x84c0448161052a) (w 0x352c28885830b02 0xa5c14a81608113 0x160e6a589fd0b03 0x18c61098a0d0429))) (q (q (w 0x160c2df81cb0bda 0x1f02044c63f0112 0x230c46b88c507f2 0xd0427d88e28b07) (w 0x23cc5f388d889f7 0x209c5f588e28c77 0x19ae4d988b507f2 0x228c42b89c114e5)) (q (w 0x19fe47588d9104e 0x174645283f90ba1 0x1b4601a86431119 0x1c2609889551b99) (w 0x353417c8c39105d 0x160e1fc84370b06 0x2924257833b0925 0x114c178858315de)))) (q (q (q (w 0x28044f083a5088e 0x18fc38486d30daa 0x2d0401a851107f2 0x34922c1c13902a6) (w 0x10dc36885830c86 0x22322c1c6411c66 0x4d43698a010cd6 0x27841d2888c8cd7)) (q (w 0x1b4644581350daa 0x19aa384c0670fc1 0x19bc2f48521095e 0x2f9444486d108a6) (w 0x19dc02686a10b4a 0xad46d082710232 0x4e41588c6f1496 0xd4288815502a6))) (q (q (w 0x2d042f986431a4a 0x17a62c182cf0c82 0x81437b86b30269 0x1b4603387e28cd7) (w 0x2ce457784af091a 0x17fc1d382f10676 0x18c5f28d0b0752 0x86c2f481b70cd6)) (q (w 0xd40aa8139059e 0x19045a086431a4a 0x190c445863f157a 0x17b22f4c0010c82) (w 0x19a46378d4b1be6 0x17a414b8295059a 0x2d042f985830c86 0x160c11980888b07))))) (q (q (q (w 0x1a4c43240898c86 0xa5c14a85839d0e 0x9431f81948bd3 0x270a012c2150426) (w 0x23dc41988e507f2 0xa5463746698d26 0x17a4167474b859e 0x1f060ba8c6e8bd3)) (q (w 0x1602417c6931131 0x17a442bc2cf13ee 0x17a6044874b0392 0x1d2e3a581c910ad) (w 0x17a242bc0690269 0x7440e345e98c7a 0xd0c3178e62916b 0x2af445a889f13ee))) (q (w 0x18bc4068c6e916b 0x22d444f89f71652 0x8ac113808902a6 0x22441785e90c7a) (w 0xbd3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,163425616528745694349412614150),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(12,16644497536),(14,100613904670767),(18,9187298300608306823336),(20,1585329197751664657),(26,136905372737755),(27,62266173752288552179286150),(34,2951834876848168419342),(35,126033247002113479417102347),(42,8486466158036507517062),(48,130302598029450),(62,1085492866602901675),(68,136905372737697),(69,14362787991),(72,614088989948012807706455433376),(81,435806883542358030672054009992),(87,76473708765688922161709228),(90,127242468005662085500534803),(95,12550594707),(96,601709589665870997346227699912),(98,9003105606939358675099),(101,1139544862251368625),(105,623996742093032377856596467912),(110,14462634676551925514246),(111,5030634339837354449519372133859535),(113,13577312604388663763017),(114,12322934001327489499150),(116,120409074057373),(117,16174546990),(118,1139534415481422026),(119,693282995252667918627511648273),(131,76473708765680672200458397),(134,1094477525533565062),(150,66801232157986431163744398),(151,1288047087359016974),(152,157232310468630),(153,157232310468622),(154,157232310435854),(155,157231907782670),(162,56524034381555443589898378),(174,1116971878398484496),(176,8412526042313250930856),(177,94018043199622),(178,98416089710726),(179,124804368777350),(181,14905419600110310195234),(182,99515601338502),(189,194620672491619),(193,1324083581899038726),(194,139103926231197),(200,1035927981531660455),(201,1035923583082487942),(202,1035927981128999046),(226,163425616307353245215308726278),(227,8670987648018593169564),(233,1062978716488294539),(235,8707921672960638042284),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(243,34714767393885933500583382057903757640672481845282),(244,4103505916690493054526937070523963172245274690),(248,6826092539524871831700),(250,138554573168781),(253,8929210537655118815371),(255,3288653839),(293,1378133375302656018),(294,1378164161628233746),(299,117658281451606),(300,133603213394067),(301,837769598262837394),(302,1089973376620331187),(303,1089971177462849682),(305,68915671633582329186009230),(309,174245177351909006016041879820547385737248),(338,4722848401019082522671),(343,1080981565830078553),(348,623996742093032377856596476104),(356,963873136339771526),(364,262473514573395310948597170186),(367,11693295535792812055505823179131254668426733699104),(368,14794739153262386675778),(371,9298244509318174744777),(378,326709956584929202385507594057951587049486),(382,1544798451580813394),(384,12027664488512367419398),(385,34155991763778151360233489),(386,72846340947973834312122568),(391,111611974123661),(393,12765561280206010277917),(396,1035945026109628550),(404,936862535436583047),(414,2028466291749516073564784185065478),(417,1139544862251368620),(420,12175256455500821782538),(421,12175328513094859710474),(422,827043686533867342118183862342),(427,990912328303599755),(430,8671005660219421343883),(445,74055672631994578025996458),(446,74962293182703810289180872),(447,1058470171273437386),(448,76473561182699992212930731),(450,5111781311528574055189794104475704),(453,139104396075228),(456,1504246261309063238),(457,1504246261309063182),(458,1504246261309030414),(459,1504245711217672206),(466,12618090910408166268950),(483,2454456315757160032593616063086606),(485,5132063721132262641673766807388314),(486,9335137992516986142927),(487,1026937277300465809),(489,9298244509316563935374),(495,1026944424327389329),(496,626470808782878213465190285513),(498,1085494517279621265),(501,72846488503903778604712080),(502,8855450582408893153424),(503,594278926635913260167079264398),(505,2028466291749516060052333485178886),(507,2332724719933924086383570313297926),(510,19109680895795185690677187267669344262),(512,12470404365078758055954),(513,12470512453668838203410),(515,100062068416599),(518,34760011924706101771681818),(521,9335079445721628868768),(523,133055739748507),(528,9187505493132019638479),(531,599233709255209296722970951818),(538,75264561522086766345658570),(540,100949475365900790123339790),(541,5111781311225973615914001228234959),(544,1540279456911474758),(545,1540279456911474710),(546,1540279456911376406),(547,1540278906820018198),(548,777497073694674804765800914970),(549,8670996659068286476503),(555,500937519657846347408922769385158903341104),(560,500937519657846373401418218439640974368816),(570,1121521666105204940),(573,9335110972568891982024),(574,9187564041576979857568),(577,136354476007638),(579,1139544311085883549),(580,136354476007629),(582,34760011924705551143452694),(583,4722803382067117948953),(584,9298240005718076661856),(585,1558296054712647754),(586,1558296054712647706),(587,1558296054712582170),(588,1558295504352788506),(589,623997044324487271618285527244),(590,792729753027223687),(592,34759975017706602023297038),(597,986403780672307293),(601,4722803382066446860314),(614,2515266406971510306941989988876316),(619,9335142492817742848157),(620,1026942225773822109),(622,9298240006267967611082),(629,1139540463399346376),(630,9335079442972916941000),(633,2596433185703174020308357112676381),(634,58491143595836943550005854831098126368),(635,12987052816778052313120),(636,563003285842821152),(637,6774904233079173723743311811403790),(638,57491443542417847953778846112267059206),(639,69520134529876093897367686),(640,10551929466763308433433),(641,1121499123767738538),(642,1053957225595887754),(644,123709823778973),(646,7140032177226632345231824473825312),(647,132506990485703),(648,16980582641),(649,12987084341976316444704),(650,12987084341976316379168),(651,539797474468438135779357843594),(662,16242262243),(663,73450951463264434129682638),(664,15705358563),(665,1859799),(666,136355885244595),(671,916142128071627735384957280306),(676,9150598488137800417440),(681,13208413754460270542886),(683,8597119600884155211944),(685,128106460790951),(687,15235178663),(692,12987016787981905813536),(695,932356183070220359),(697,76171182131347190535807123),(698,7627077366491404415415201427030088),(699,4722911480553876947000),(700,13282196226605859799080),(704,9187505471139035340972),(705,9298239976027773534337),(707,1117024664621465768),(708,1117020816129196200),(709,626472622134709651906699378859),(711,63145347830456800377835441619514777626),(721,102816082509963),(726,4442347877523953975019148354519062),(727,16174547089),(730,4237315833064222388369022851401518292576829506),(731,307042076882487431396084695084),(732,114852565094406983399596124),(734,3383424),(738,136351656386647),(742,1080994218401956012),(743,1135037413930541228),(744,41875103893079294094929030718045937696),(746,1135039612953878697),(753,9335174022963675136160),(756,75263934148117033045467265),(757,69519950035413760916914343),(762,1139531116342124698),(767,16175112400),(770,136355885244596),(772,1058448728716075162),(773,100067639132328),(776,623995230898868868974619549850),(780,846824135369716858559388114966),(783,14020088512500382261301),(784,136355885252787),(785,13724936103172250435636),(792,8597218666330316988586),(794,9335137988668561154249),(795,626472622208528154501192302766),(796,1117027414004367540),(797,827013467521006100751174983694),(811,10470162465),(814,316949224343182217754622492704),(815,139104530301109),(816,111829881547431942942285874),(820,4868318111416816642113933679001614),(821,1771099123350495215630),(822,100062067957789),(826,138554572284025),(827,119857237680263),(830,16174669984),(831,5111707026661743613421468367716366),(837,2535600816102142132265419658395682),(838,72846414644858892733243558),(839,3539072),(846,14905550244087023403104),(847,14351864145614343323654),(848,8486466158039661658246),(849,14499438098204019736582),(850,14647012050793696149510),(851,126033542186047456325828627),(852,14942159955973048975366),(853,15089733908562725388294),(854,1012671526458540489583735668770),(855,138555110064257),(856,1026944424931451080),(857,3514655),(858,3547451),(859,113643749955257344492765209),(860,14315123789751604543522),(863,3481873),(864,3394610782212584636438),(865,76473708765680674818171053),(866,30225248653401504820248600),(867,14647165183078376472610),(868,846820508149126327687409426454),(869,3449113),(870,6493907013966452818001),(872,981863889644150799),(876,614091105900292572028834799814),(877,3547423),(878,14499591248083033849922),(879,3187043),(880,10551929455767185498137),(881,1040445877024596103),(882,990912328437547147),(883,3219787),(884,8670987639219748421766),(886,1117010367815032890),(887,9335110970919221895375),(890,3481903),(892,3547439),(895,3186995),(896,623996742093032377854448730280),(898,8892357580805170086086),(899,3350841),(900,963849490866233359),(901,576493741612089370),(902,1058442130840731787),(903,14020088512500852293692),(904,15089733922307694616582),(906,990912328505090187),(907,8043721780623295242378),(908,2028448957264014187361744988487686),(909,8929291605748087439565),(910,14942313105852063088706),(911,1089951383434608754),(912,1080944184179867760),(913,15052993570294320398402),(914,810742502202245148),(916,990912328974688403),(917,3187019),(918,1116972981198831736),(919,1026944424931295389),(922,40213893525859272070707472436092682254),(923,4169319985712998858769),(924,3514703),(926,123709823770769),(928,1053941280395296874),(930,76472970819353783857504465),(931,139104060448981),(932,120409073991837),(933,76473745659147929032982703),(934,3514711),(936,8117553796213210980506),(937,139104395952333),(938,3506304),(940,3514715),(942,12214607905),(943,130307833077937),(945,2596457950851484390713205973286944),(947,3023201),(948,68917073739274662092333259),(949,1288072927291637782),(950,3394610777814538125334),(951,8929215044004330766538),(952,15033565217),(953,3449191),(954,96768768532615),(955,12214525975),(958,86447051503473951884836896),(959,32644945066125572801159182),(961,1914089222441615402),(962,1085463728873414798),(963,576514084792107040),(964,13355960682703672369226),(965,103367400792108542938767439),(966,3210003717241516040217),(968,136905372278944),(969,41875347351334291687741147434386194457),(970,3481969),(971,563003285842886688),(972,129205167055002),(973,623991300930593783970790318112),(974,86446682568592477693722656),(975,1878064824006098994),(976,3449203),(977,132505983885488),(981,1013423729370775712),(983,1117015867520680026),(984,123709823778849),(985,932356186829086859),(986,123709555286161),(987,1121521666642018461),(988,38688983926947801589170246),(990,8486322025257252274310),(991,262466865186225991416331493382),(992,1089973926376087722),(993,576527280542253112),(994,132502963200105),(995,576504185160384529),(996,2535581007851665260734022372622370),(997,3473536),(998,896312544523829383),(999,576514084792041504),(1000,120960977551507),(1003,842269349062525062),(1007,1080977169931051089),(1012,109412029908202684592807978),(1013,123155772473377),(1020,98967590600728),(1021,13356357003319171670058),(1024,1085487920612253835),(1025,131951865233441),(1029,8855419053355559501905),(1030,1026919682631098536),(1031,487301631484064890391735115939970007236679),(1038,1139543212648112304),(1039,3247018808625516978190),(1046,1008927827197239452),(1053,75264524660127665212891353),(1054,1085463728604979342),(1056,100065357152390),(1058,837768498281513018),(1060,927840490828922958),(1061,11585037195888675905562),(1062,963869287847886934),(1064,981883686357368922),(1066,1008905284121591904),(1067,1288072926284922897),(1068,1026919683100868776),(1070,1441825),(1071,1117024662808698958),(1073,1026942225639661710),(1074,1135006073687965820),(1076,120411087610010),(1077,74961702841851407526166688),(1078,76473708761179824573571247),(1079,1008892084880678937),(1080,8855473062466562695215),(1081,27506309415048039130251290),(1082,133603213615274),(1083,1117027412326662344),(1084,1117024664687747178),(1085,76170370064718250629636177),(1089,8670987648019868237962),(1108,123709756670109),(1116,1771099123350495248398),(1117,8670996655768945770638),(1119,86447051188181290870636570),(1125,76473708517960702664016045),(1135,8855504605810728960144),(1136,1117024663614005338),(1144,8043483048051938164750),(1159,1117015866715676750),(1170,9150593965844059193473),(1183,12322934001327489499206),(1184,196819561537603),(1185,1116971881083052048),(1186,125359158403281),(1187,113813011112078),(1188,1612398074985767010),(1189,1360113478899417105),(1190,3383583),(1191,74962034901235487602073643),(1192,1117019166458298457),(1193,1117024664016519257),(1195,783720353071489158),(1196,1058459725644046478),(1197,12550815771),(1198,3449209),(1199,36574286196933771584536624),(1200,1414199006430904349),(1201,120410080764051),(1202,12987084341976047943712),(1203,1117024664419311718),(1204,2892063),(1205,9150233649832362909775),(1206,626472622208433566263493066932),(1207,74962256181074287909371936),(1208,576514084523606048),(1209,9335079445721964552407),(1210,11622025295916583059516),(1211,1139540463399477448),(1212,3481959),(1213,4722884455657577693222),(1214,11611144337),(1215,544999334170386520),(1216,133051376877601),(1217,1058466873409683663),(1218,1026940026280878283),(1219,8412692695292820635790),(1220,8966144543353965183130),(1221,1058448728514674830),(1222,1558296054712582203),(1223,133603213631658),(1224,136900540366993),(1225,113811668475937),(1226,5030394144708060616257149094674464),(1227,8412710712440176369806),(1228,32342160285471891928621073),(1229,911198831170274988814479605808),(1230,1288079525166710798),(1231,11142315338119512449038),(1232,1094477525801844870),(1233,72846340956976084891861126),(1234,96768768655499),(1235,963856088674541596),(1236,139104596893867),(1237,1139543212648366288),(1238,8412728727934975844506),(1239,1139543212648317130),(1240,1085491219751624864),(1242,3514721),(1243,3481935),(1244,132503433453728),(1245,1085491219751575712),(1246,24181431311148993462222862),(1247,3416379),(1250,32342160285471891928596494),(1251,8412728729038447321295),(1252,9335079445721628926112),(1253,1040449725382910154),(1254,3440768),(1255,1139536065151606984),(1256,100066027380761),(1257,139102986281120),(1258,5132063721132225748185072383983760),(1259,1026944424327389391),(1260,1085463728806281351),(1261,1135030265225158734),(1262,12214796374),(1263,16980418780),(1264,3449175),(1265,2810143),(1266,3247018808625516986390),(1267,100062068416537),(1268,11745468576),(1269,1139536064883155144),(1270,1117015867252981849),(1271,3416445),(1272,8633913992795529773222),(1273,9150666024537742901392),(1274,14315123807345938333762),(1275,2072805),(1276,981887535050621074),(1277,1058448728581857446),(1278,16174743727),(1279,8302030243598127038576),(1280,3416411),(1281,2842967),(1282,139102986313901),(1283,968388282987126926),(1284,1116990023025008686),(1285,2744607),(1287,138555109933185),(1288,136355549806721),(1289,136354475720833),(1290,2454431560583041301546289728946210),(1291,16174653600),(1292,138554573062273),(1293,7674777888649368436870),(1294,9335169528161147633846),(1295,576511335945879578),(1296,932345188222902415),(1297,9335169526511544615112),(1298,1053937981860438171),(1299,116011027546259),(1300,70370891841550),(1301,76472970792329436642525323),(1302,8892344067255361183910),(1304,8634085096041432768608),(1305,1008926173768187931),(1306,12987016787981636993041),(1307,9150670557827942449320),(1308,100617059377294),(1310,563016481593032760),(1311,102816619602090),(1312,132505715417264),(1313,1288061931168702486),(1314,1040428282691272873),(1315,1135030266030686301),(1316,1085491219147604166),(1317,12550750355),(1318,3408000),(1319,8296332496021207130562548075782162),(1320,1914089222441812010),(1322,136351858475181),(1323,972895730300797011),(1324,8634058125027579117706),(1325,576493191252230170),(1326,9297978721614217019424),(1327,70370891874326),(1328,76171219020309195453202601),(1329,968388282986643591),(1330,7708172398800220013494626989596701),(1331,8634062630277010899082),(1333,1504253408134668358),(1334,576524531696156754),(1335,12550750259),(1336,968387732895285383),(1337,1288079523354746894),(1338,113812742193233),(1339,1135037413930401964),(1340,102816753819802),(1341,576529479565672540),(1342,2028404384168011861222355525255174),(1343,10552519480646496944142),(1344,11142315338119445266446),(1345,563016481593065532),(1346,544988887132012576),(1347,14362230870),(1348,1761394),(1349,933974),(1350,1053943479552794762),(1351,936862533691826311),(1352,13651153631026661179442),(1353,8633913992245169733770),(1354,563012083009732650),(1355,8265123242997524987979),(1356,9150639005139001606187),(1357,1085492868750647503),(1358,76170997632377407489564826),(1359,16242229475),(1360,14020088509751603503133),(1361,129207784136843),(1362,4722884455657577725994),(1363,38689205310399632579715104),(1364,8671005666816961405067),(1365,576493741612023834),(1366,113643749955255696299327544),(1367,1139543212648317098),(1368,1914056233065988110),(1369,16980344949),(1370,708172432675303137889025908768),(1371,96218677100583),(1372,16711598166),(1373,2039894),(1374,2040035),(1375,1859767),(1376,9335079442422691348680),(1377,986406529451647123),(1378,1117027414004408500),(1379,139102986346675),(1381,990912328639144083),(1382,626466576730762746629197480078),(1383,3481963),(1384,96218677321870),(1385,788221204657979531),(1386,3416427),(1387,8892375602351176097953),(1388,1103514963975757970),(1389,8892357587952935330001),(1390,1085481323139809415),(1391,968388282986668167),(1392,13355960682153647882282),(1393,1085497268072218825),(1394,132506990485680),(1395,12765709912188457246749),(1396,132502963167313),(1397,76171477310785256679997496),(1398,12322861933837510909966),(1399,1085491220020134095),(1400,1058466323049865370),(1401,1288061930967343126),(1402,13577871088677286715472),(1403,14020088508102268911676),(1404,1094495120404332698),(1405,13577366650333239574576),(1406,1040449725315760270),(1407,1085481323207401670),(1408,106390195055573522660458525),(1409,1026942225639629000),(1410,968388282987135177),(1411,576527279736946744),(1412,1103507267595632840),(1413,1026944424662982860),(1414,1121521666642092236),(1415,1103514961828012178),(1416,4722929486155286315037),(1417,12349341745),(1418,4722875442959758254112),(1419,136351657132192),(1420,1085492869623087313),(1421,123709555318944),(1422,576510784042172438),(1423,123709823721632),(1424,9335137998015148269772),(1425,98416425255046),(1426,576510782230208526),(1427,1058466322915647686),(1428,139104597319899),(1429,100065222189071),(1430,100067236249615),(1431,1288077324331466777),(1432,2842911),(1433,123709823754385),(1434,4888640139939974774716667598012592),(1435,61356379956227389966729241),(1437,8412701700842472407194),(1438,2028466290842674116885172300431366),(1439,1292566082363932698),(1440,2039922),(1441,8634067138824709456076),(1442,916177787583101432530488442964),(1443,8855450584058294812829),(1444,8412701699742960402574),(1445,13356005721448725102666),(1446,564555066033151200969620537478),(1447,68917073748281311054004381),(1448,8855234388183685005456),(1449,3247018808625516986393),(1450,76171219020335037466517712),(1451,134702725243050),(1452,38689205292379183065022486),(1453,1932092624492609558),(1454,1139534415481405600),(1455,12765709902292852490266),(1456,5111736734802547120809442506178585),(1457,1085496716772851885),(1458,8670987639222433071242),(1459,1058470171944542378),(1460,1139539913509298381),(1461,2089335797133173826439968242941962),(1462,96768164479022),(1463,129206173646957),(1464,13577312604388730871887),(1465,13577348635934797389872),(1467,777502516148493539412450148399),(1468,1035925232752582790),(1469,4746623651378161906564458566909966),(1474,247614002861602096447494873094),(1475,1085496717980950733),(1476,16174743725),(1477,1089992620221554834),(1479,96768365953161),(1480,1049453076279795854),(1481,123709822804049),(1482,139102986543277),(1485,114363102478471),(1486,8929282601297611768013),(1487,8486488679886492393677),(1489,76473745596118427319787680),(1490,8486466158589753508040),(1492,130307229155533),(1494,13208413754460270772294),(1495,1049465171377447046),(1496,8892357587952868163744),(1497,936862535235461255),(1498,11585037213481465954351),(1499,581901340111485295569820836040),(1502,73148129640483477639479442),(1503,7302553858654636807934968194465862),(1505,2951834874649145196561),(1507,8707921672962785788108),(1508,1310777),(1509,123709354016928),(1513,1035947225669755014),(1514,16616688715103144019930474951534026758),(1515,1288072926284955665),(1518,129207784546474),(1520,8634058125577939419334),(1521,9298244509318241714380),(1522,113259361722383),(1523,12322888959833724805134),(1524,1012721393541574235948188811274),(1525,12765709907790410670109),(1526,111225898279992691517685777),(1527,13577366650333038387277),(1528,123708816728209),(1529,12507189738243388162054),(1530,833266548055834670),(1531,576504186167099414),(1532,1288079527045734425),(1534,4169319985712596197393),(1535,1441849),(1536,12175256455500821782571),(1539,1310769),(1540,2951834874648943869969),(1541,8892389116998885998797),(1542,1080966175620202523),(1544,1085496717980688557),(1545,599233709292125307270466224332),(1549,940873120095320660024565923891),(1550,1080994218401956011),(1552,1089970077414260850),(1553,1085496717980852429),(1554,9298240006267967471818),(1555,1026919682966675591),(1556,38689869442725882091987023),(1558,8080516174183870578843),(1559,8412526043962652614802),(1560,1139547061408850093),(1561,4464503924086947323918),(1562,102816149790890),(1563,76473450479738995181469900),(1565,8670960626971927077021),(1566,1139547061408858292),(1567,9298244509318241452204),(1569,102816753836202),(1570,4908907692751813283123541860581536),(1571,8892357587952868188320),(1572,1288077323928805393),(1573,2068998919981883390543564107759622),(1574,76171182131347190535807180),(1575,9335137971074227364009),(1577,12549775387),(1579,1062978719844114637),(1580,102816753819818),(1581,990912328638898323),(1582,102816485163155),(1583,130305953980587),(1584,1558304301049856011),(1585,1135026963334570077),(1586,120960977158219),(1587,1139543212648169617),(1590,139104932823221),(1591,1089973926376145066),(1592,114852675792886373922201692),(1593,9150670557278186635437),(1594,1116978476005138460),(1596,11745337489),(1597,132503500464273),(1599,1117012560865607769),(1600,8892375604000980631728),(1601,13872496542763753201720),(1602,1035929631335964806),(1603,76473450479742294387597524),(1605,8929066406522781909138),(1607,16980541549),(1609,9150512881256066572303),(1610,623994928667413969166757707983),(1611,8486479672687237652682),(1612,1058466323519676623),(1613,139104933011692),(1614,927841585709375559),(1615,1035927977571737699),(1616,9335133468024087371936),(1617,128657693171867),(1618,921139219441970303187357958226),(1619,71032730812578761746538634),(1620,139104597401773),(1622,12349317265),(1623,8929215044004330725581),(1624,102816485294240),(1625,1058470170803527855),(1626,1053969871657287846),(1627,8412701696994047139994),(1628,1135028616763613340),(1629,139103993299149),(1632,1040445877025063113),(1633,1139542662825058485),(1635,623994626140594960057253593254),(1637,12765628834750780792858),(1639,106390084321065885076029457),(1640,1094495119531794579),(1641,914332989407846546),(1643,1058460275534569670),(1644,623997044324487280414646984908),(1645,1085485721589465289),(1646,9298244509318241714379),(1647,132506990731433),(1648,16711549097),(1649,8892357587952868196564),(1650,9298244509316631068777),(1651,139104597450987),(1652,113808983597127),(1653,1085482423054246044),(1655,8892393606851329269916),(1656,990912328639144093),(1657,13355929156955920621615),(1658,1058466322915647630),(1661,139104463233197),(1662,136354474958935),(1663,100616656650385),(1665,1080981022584717456),(1666,136354475982937),(1667,963883576465236046),(1668,12349464749),(1669,1085491219280551951),(1670,128104850071694),(1671,8634058125027780444298),(1672,119857236893723),(1673,91277773661069779199713294),(1675,132503366434993),(1676,1080977172481187921),(1677,100066027593755),(1678,12214083601),(1679,68917073743778261719703712),(1680,8412728725739174199456),(1681,113261911859215),(1682,14362787863),(1683,842273747780362407),(1684,1139543211574362293),(1686,100949106403997718168330257),(1687,1582191371073917348503010435743750),(1688,136351657099437),(1690,120406858768467),(1691,13208386729564038815782),(1692,12282405040),(1693,76171181775491893016797263),(1694,1121524412534620262),(1695,8744810635517526139046),(1696,130305752514731),(1698,8412548564159678480504),(1700,129207985979598),(1701,16175112368),(1703,8265069165717538734161),(1706,9298240006267967209642),(1708,1026919682966675598),(1709,69520023853914703256576147),(1710,1116991675178483832),(1711,124806650757288),(1715,13355924648408021327914),(1717,129205167063215),(1718,981870491076845706),(1719,1008927823371657360),(1721,5030592244733914468032463946072089),(1722,4169446095851568209937),(1723,1053945129088696492),(1724,1053945129424298158),(1725,164713282643592123120496281013406914592793),(1726,995407130629849244),(1727,139104060448987),(1728,16174735529),(1729,13651113095330339184727),(1730,596755108650700936755635683501),(1731,15101001873),(1732,37783396492986990186438681),(1733,1000293334364073782189368819741),(1736,8412557571359201657000),(1737,86447125308448151752818735),(1738,101166815207591),(1739,1085489020795486384),(1740,1116992771535577203),(1742,12349464745),(1743,16711540905),(1744,981896331747737756),(1745,12618090910408166268953),(1746,136353804632153),(1748,132505043869801),(1749,86447494243329625943932975),(1750,123615100178949695544115210),(1751,990912328102273181),(1753,9335169523209788121261),(1754,103367622207080622914215958),(1756,7674777890850203615367),(1757,102816619511955),(1758,76473708765688922161709233),(1759,120410617364555),(1760,1085495068646301872),(1761,1053944579600277547),(1765,70729023428980979902242951),(1767,4746653355894328173782950527434919),(1768,117660226895895),(1770,1630433370859986986),(1771,1085495067438088337),(1773,7505115550093248009750285254524978),(1774,1062225701984066208323351543830),(1776,91282533276818569756532750),(1778,11745362065),(1779,792729753027199111),(1780,1080949679992348697),(1782,32342123247851515010088977),(1783,122408351372412926619615298),(1784,123315045737123898500644930),(1785,1067478468093370536),(1786,1058466873409659027),(1788,1058466322915647623),(1790,14351864159359312551942),(1791,8892389113150192607367),(1792,963872585308356635),(1794,1013428677307007121),(1795,8412728726285708402833),(1796,108202698242201285848326219),(1797,8486515704233438339277),(1798,15101001885),(1799,117657408552993),(1800,132503299317935),(1802,8412728728488490205391),(1804,1026923531458674856),(1805,139104933011676),(1806,139102986379445),(1807,1080964528030990480),(1808,132506722099345),(1809,16711590048),(1810,75264524628598617919791264),(1811,75264044999739703767072925),(1812,9187505493131415257245),(1813,1139544861445939400),(1814,14942159963120948363279),(1815,1139543212648169648),(1816,71032804635591001771688075),(1817,16711860310),(1819,139104060121269),(1821,9335174029561348661420),(1823,10551947481162623344672),(1824,15385071005063971299375),(1825,8892380107599735521449),(1826,9187505493132220924064),(1827,9335079445721964486801),(1828,8117553796212875042955),(1830,9298276025712023183453),(1831,287236849089221406438027665422),(1832,932341891634348167),(1834,1035937327380496551),(1835,932341341542989959),(1841,68916815340722098231640220),(1843,9335169524304802873450),(1844,9335119933581074186256),(1845,599233708074473546525510582444),(1846,9298140877039728304144),(1847,1080983767806246939),(1848,32342160285471891928621070),(1853,1103507265045233832),(1854,102266795941915),(1855,9335133493865228107948),(1856,1053939631262097546),(1857,133603213615258),(1858,9298240005716868702286),(1859,1080962878159519856),(1860,5132056293189574036988488213668021),(1862,12282405024),(1863,1026919682966642856),(1868,1139544862251368629),(1869,12281905238),(1871,747786513489713412628992614414),(1872,8855491099955487432747),(1873,1080963428250927248),(1874,10551893426970166534161),(1875,102266796474395),(1880,8892339550461929816160),(1882,10469777441),(1887,1135043453861503065),(1888,9298275991627162722397),(1889,9298086840441269624910),(1893,1135024762163830873),(1895,136900540342417),(1896,101166882201745),(1899,9298212957725321977899),(1902,71032730817082911062605962),(1904,981886983817609243),(1905,16174522513),(1908,76473450479738993033724076),(1909,626472622208528154498507923630),(1911,581901340037671297676882690222),(1918,1139547061341315245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119e233846d0e45 0x11b61a081c11379 0x149a417c0790751 0x282c1ca48b59b2e) (w 0x2ee05d81289187 0x1aaa4aac0f70265 0x19c33549b381a2 0x25343b08964937b)) (q (w 0x1c624e0c76b076e 0x80a4e1c41d0162 0x50c40a419b8336 0x26604c81248407) (w 0x24e434b80191135 0x2fc409c8e07161a 0x283648c82031212 0xf9c05383370a91))) (q (q (w 0x2c2c5068933047e 0x2fc409c8e07161a 0x29e48c82031212 0x8fc1f38d970a49) (w 0x1acc0788136866f 0x308413987550132 0x239c06a82d30476 0x29540538063102a)) (q (w 0xcdc49986970032 0x381c58689391616 0x80c4848bf10272 0x1b6c34740999232) (w 0xb42101c137014f 0x1fba04cc1390132 0x260440a80990282 0x9ce4f78a4c8133)))) (q (q (q (w 0x296a19bc1d115a1 0xdd438b49818382 0xcc41968b268e2f 0x27be34d848e8663) (w 0x2ea24a5c2211295 0xfe450f4a0d890a 0x16ec40e8976945f 0x28ee1fc849892ef)) (q (w 0x19aa529c3bb1811 0x8bc0004a69836e 0xbc4031881e9593 0xd8259cca49074e) (w 0x1b6c099436186ee 0x2df61c9873b16eb 0x2d3600680091699 0x230e03488c310ad))) (q (q (w 0xe9c052804b00c1 0x1f946f689048097 0x24e43c48926814b 0x31646374789925e) (w 0x17ae2f5821296ff 0x129a5c0c33b1475 0x205dc10b0176 0x278c2214b838432)) (q (w 0xfe407d8872971b 0x2e5e1978be090e7 0x7ee0ed805703f5 0x7960f581e50551) (w 0x1d4a0f5c4d31825 0xbf42204b9989ca 0x13a40a8852285fb 0x110c19e83929743))))) (q (q (q (q (w 0xbec17989e1136e 0x4d446186d50dae 0x3544614ba780d2 0x2eae2578cca9187) (w 0x2d0a209c9bb0825 0xf825dcc5c70b76 0x2eee26989cf0a3a 0x282e1c98a0b17ad)) (q (w 0x230a0ecc1fb03b1 0x3c409941fb85f2 0x15044d589109187 0x14841d683928a83) (w 0x271436b84af136e 0x4ca488c3410266 0x378444249ab80ce 0x2f1633b8c8a9783))) (q (q (w 0x2f36458848d1149 0x2f1a5e7c5bb09d5 0x153a5e8c59d06ea 0x3542214bd985ee) (w 0x1d342234bdb88c6 0x9ce139867897bf 0x2fee274815313a5 0x293227dc4fb0725)) (q (w 0x54c746479f8f3e 0x1fd406a88569807 0x301609c81550faa 0x126409b838f088d) (w 0xe3e1ed85ee826f 0x30260e882331869 0x95c413813b1009 0x1e0e3c187ca84af)))) (q (q (q (w 0x144a12bc2571c1d 0x15fc2f84805896a 0x7241138c34981f 0xc5e0138316982b) (w 0x1f2a60bc295059d 0x1a4c1394c19959e 0x7cc6b542738b52 0x15444bc87ca983f)) (q (w 0x30861e485148aa3 0x30ae5bf81ef1879 0x7b40f98c9b16fd 0x1a1c31689d69873) (w 0x18c5ba4c418a42 0x2bc6cf880c96eb 0x31460e4834304e2 0x158a62ac1751c75))) (q (q (w 0xe7610b85f1073a 0x3202634cb570d09 0x31ae4e784e10afa 0x85c2b1832b062d) (w 0xc5e2bf818b181e 0xcae0e48581059d 0x1a1261dc4d91875 0x173c38d4c778c66)) (q (w 0x16ec51245cf94ee 0x289671b8c5914f2 0x31f62888a551711 0x4ca3c1c3410f05) (w 0x8cc0004c89814e 0x1abc0c28a109917 0x614274838a991b 0x27fc7448d16830b)))))) (q (q (q (q (q (w 0x1a244bb89cf09a6 0x226444985bb0d0a 0x4e46f64c91913e 0x35dc3ed82d1110a) (w 0x8e411f8e3710ce 0x17bc10d8d170466 0x188426989ff111a 0x227c34286890e8e)) (q (w 0x227434b88990d22 0x39c2655c8971426 0x1f6c3fe806b028e 0x2084119823f10ce) (w 0x134c44684af030a 0x5544cc87da997b 0x208465e82d30272 0x134c44684af030a))) (q (q (w 0x207c1198b2c9333 0x222c6d281391346 0xc24185832f0f6a 0xcb418387fd0122) (w 0x22245f089cf05e2 0x138426989ff1332 0x171c44b8a131126 0x1a5c44c8691113e)) (q (w 0x1dfc4424091913a 0x2cb44338d770676 0xcb410d82330e0a 0x10bc17786211482) (w 0x284c449873d15de 0x171c2e485a7112e 0x24434386971132 0x1c1644e8691113e)))) (q (q (q (w 0x51c0e080f71171 0x1f6c3fe806b110a 0x8fc56388671aee 0x208410d8d170466) (w 0x26662e48897030a 0x2b5c44680f91221 0x181403481b31686 0x55413a87db0c16)) (q (w 0x266416982cf0272 0x24434387051112 0x61441085c90b8e 0x1a5c44c8691113e) (w 0x32ac44b8a13113a 0x2a7c33b83ca8123 0x2b8c31483cb9436 0x319c68b82330a1e))) (q (q (w 0x25dc4e784d30c42 0x1a14344874707ae 0x224c04885bb1922 0x2264348889f030a) (w 0x246509889d0d2e 0x1b620c2c2e3172d 0x2082310c64b089a 0x5540a987db1d4a)) (q (w 0xddc1d047058272 0x25de03181329223 0x2b420d803f0e31 0x1d642598313131a) (w 0x1d543598133002e 0x1e1c19280f714be 0xda41a447198f9e 0x5c0de8a7c9333))))) (q (q (q (q (w 0x297c09982a9007a 0x29344df87550d66 0x115422d87229347 0x282e0348a0a93ff) (w 0x227434b8aad1129 0xb440d58e8e94fb 0x144444f4aad85a6 0x2b8e5858aee95af)) (q (w 0x2e5e34a84c70f9d 0x14744e7851b0671 0x2d6e5ad87548673 0x279c3fe4c6785f2) (w 0x32ae63388889923 0x27d265ec61714f5 0x2c0a1dfc3bf078a 0x379443e4cbf865a))) (q (q (w 0x331603480750fda 0xea42928cbf0a4d 0x245466288d1074e 0x39bc5a94cbf80c6) (w 0x24d4357846309a6 0xb0c2698936998b 0x6dc3b6878d11ee 0x190c2f487bd115e)) (q (w 0xc1c47280d5198a 0x20cc09c83090616 0x12bc178881302a6 0x34943b688ae8f1b) (w 0x23dc32186410bd2 0x1e344e786b10d5e 0xcec09c8915095e 0xd3c43482ee8bd3)))) (q (q (q (w 0x1db648a80f11cde 0x1db45a9844d11c9 0x17a42908453065a 0x23441d383a905e2) (w 0x204c033806910fa 0x4e40aa81530fda 0x17a603183ad197e 0x24542748e290d5d)) (q (w 0x11fc357476d8a4a 0x1e3648a84d30d62 0x245423c89730d5d 0x1eac178881e90d3) (w 0x245458688131006 0x2cdc1d047ab88a6 0x1abc4e7832d1026 0x23dc73788e50f56))) (q (q (w 0x12bc3c688691066 0x245429285270eda 0x23dc73784968edb 0x280429284af09a6) (w 0x207c09a83890da6 0x17a43b688d11bd2 0x118c06a86af075a 0x6ac74347ab926a)) (q (w 0x1a1c16882d304ea 0x1abc3d584e917f6 0x24542f147ab9026 0xbe4297892290fb) (w 0x19a417a881f1266 0x23dc40988030706 0x149c3c68453161a 0x20cc43e89370a4a))))))) (q (q (q (q (q (q (w 0x17a43b688d1122a 0xbd63d58437075a 0xbd41d689151c51 0x21a429342f58f56) (w 0xbd4472452f8a4a 0xbd648383ad0a5e 0x1732297c6491131 0x2344361837906b2)) (q (w 0xbe425185210d12 0x23dc1f8881f09a6 0x23941e38c3308c6 0xeb449989350c9e) (w 0x17a441986af1132 0x19a632788e48bd3 0x204c44c85e901aa 0x54c0aa87ed0a5e))) (q (q (w 0x193444c452f8272 0x241c17a852f1246 0x129c29a82b285eb 0x129a297c4d30d0e) (w 0x32a22f4c4a319a6 0xb3a1bdc5c306f6 0xb1c35c46c39d46 0xd04505476d858a)) (q (w 0x1fb449588d10fbe 0x9e46848d908f1b 0x9e60c389150562 0x7241058d391019) (w 0x61e0c3891504f2 0xa1213ccd951b75 0x9f416747ab9886 0x24541278255185e)))) (q (q (q (w 0x1eae0c387ab04fb 0x2bac401ccc3015d 0x7440e4881308c6 0x193c49a88e50f56) (w 0x9f414282870c86 0x3a1a0c3c1870c92 0xac213ec28f0522 0x61c13d827d0392)) (q (w 0x864026814484f7 0x61c15882b50502 0x8c32782c8828b 0x261c70a427d830e) (w 0x7ec31984d311a2 0x32343f6834313f2 0x2844357869905ea 0x356400c82310272))) (q (q (w 0x1c84015881305a2 0xacc4728923017a 0x2454327864d0506 0x9ec0e781c9126a) (w 0x51413e81d1030e 0x1c8205ec27d042e 0x73c05e818d04f2 0x2f6321814504f6)) (q (w 0x208a0a2cc190b2d 0x135a0c3c829131a 0x181c159418d890e 0x9ee14c82ce84f3) (w 0x28da13ec6430031 0x1d52140c16f0b92 0x328475142838d26 0x166415842c985a6))))) (q (q (q (q (w 0x180c30685310d0a 0x2d0449c44878c8a 0xd6471844d78d22 0x14841d680448c07) (w 0x30cc49c40458132 0x354022847f0c1b 0x103c17788e7102a 0x246425383f10816)) (q (w 0x134c3e8833b00d2 0x1cdc1c589328817 0xcec1aa840b01e2 0x234c26980990fa2) (w 0x1dbc2998aa286ab 0x14c2d085bb07da 0x1c7c1af84a90946 0xd563f784d306aa))) (q (q (w 0x112205c5110c19 0x102c1f6876f0676 0x20543f780d500d2 0x134c469852302aa) (w 0x1161f88a8911ce 0x3114003815506a9 0x114212841503d6 0x2d0c54484d31232)) (q (w 0x7ae5a383e8808b 0xb4a1aac0671171 0x138428e83df16a2 0xfb655e859e87d3) (w 0x102e168826f1559 0xe5a306c0510e2d 0x25146cb471780ea 0x1c8611488588e3f)))) (q (q (q (w 0x231a3d5ca311205 0x117c3e9486997ee 0x1e1c69a844290fb 0x393a469c9cd13c2) (w 0x544722491980ce 0x2722491c72f17e2 0x13941b24a319746 0x13945ca436589a6)) (q (w 0xabe157890695d7 0x1f7e3ef8d4f120d 0x722cfc1d10b3d 0x21546ae8bf50d32) (w 0x1972483c291051e 0x35409a465d8d32 0x2676053899c966f 0x24145a3c34116f9))) (q (q (w 0x1e842308dda96a3 0x11863e589cd0f2a 0x22cc47d8a991329 0x2656000801d0d32) (w 0x265445380a511d9 0x144409c821b047e 0x2960008e8d1a72 0x2a644a78699114d)) (q (w 0x243c28889da972b 0x276e25a8aa6921f 0x2a9e44489d71c51 0x2e8e0d38a791019) (w 0x2fd60aa823105a9 0x32d25fdc63f1139 0x15fc52285630b32 0x8522b1ccdf0316)))))) (q (q (q (q (q (w 0xbc4246432b8656 0x16660168a58891b 0x1a2202ac00500a9 0x2a3c1d5875f1946) (w 0x9c40b682b30056 0x86410b8e99039e 0x85c6ac80bf1316 0x2b1c0908d7c817f)) (q (w 0x13aa0b6c2b1056a 0x8664a383a70ebe 0x328c34483791839 0x356413882b30432) (w 0x30540e88343042e 0xeac1ba83a88433 0x291631280ca86eb 0x1fd44138067166d))) (q (q (w 0x1a5c6ae48278faa 0x3a344be8a8f9d0e 0x2cde508815519fe 0xb4260cc27d0c86) (w 0x2a644a54c2f8522 0x2e044cd4c8d8002 0x2aa42d38edd16ca 0x464681d70442)) (q (w 0x28043ca86f51b3a 0x259c62486d30dae 0x193455f8e9b1272 0x20dc07b864f0c92) (w 0x1fc440b8c2f02a6 0xa440b786971166 0xa446ce499b9422 0x21e47508ae096cb)))) (q (q (q (w 0x134c25189830676 0x1b4c1f888e115aa 0x19c09a8c330942 0x50406a8b650002) (w 0x19344b386491266 0x204c32788e508c6 0x1fb449a86af1422 0x9f4321885f1336)) (q (w 0x3a34083499b9832 0x354360410782a6 0x12bc26988e107f2 0x2b863578a11102e) (w 0x84c36b86f51919 0x7bc167827f0dc2 0x30c45708689140a 0x51c49c8e9b1166))) (q (q (w 0x41c34b8837102e 0x2b8650886af0c92 0xcb44708b270f11 0x325c24283a50676) (w 0x169c4eb852108a6 0x284434386890c66 0x1e2649c891d0d5e 0x2384360c3f90d81)) (q (w 0x27843c484af09a6 0x1b8436986d515aa 0x51c5708d5d01aa 0x3a6c49c8837102e) (w 0x193c34b88b30fe2 0x1abc32481070c9a 0x382c73f47899422 0x23841f884d31306))))) (q (q (q (q (w 0x1b544f08db517b6 0x239449a877d01aa 0x2b863578a111026 0x84c56a8cf30001) (w 0xb3c3be827f0da6 0x1a2450285a703de 0x10323bec8af0c9e 0x23845f080fb05e2)) (q (w 0x138427284d313ae 0x21e4295877d095e 0x51c2318ae11862 0x239449988331026) (w 0x245445789350fda 0x193408389670f12 0x2844357864f0c92 0x266c60c827d10be))) (q (q (w 0x1a44432440d8c86 0x255441344e19aba 0x64c72a8bb28efb 0x201c43988148327) (w 0x19fc40f87ff0fea 0x1f4c6888b528f13 0x1e2403387090fba 0x19c0ae87088f13)) (q (w 0x61c16188fc82bb 0x26fc50082a7092e 0x5740c3ca7f0da6 0x1bb45778d11095e) (w 0xa14121878908a6 0x2f2c09c8153059a 0x38842f88359176e 0xac185858901a6)))) (q (q (q (w 0xcec1d482f10bfe 0xae50783d7074e 0xf4c0a9835909e1 0x26c457782e305ca) (w 0xe9c0158bd30636 0xae50783d70752 0x2f4c18d8cb915dd 0x34440c3415d804e)) (q (w 0xc6e2e888b0830f 0xa14121867f030e 0x32e42c485f1059a 0x24ea278c139095e) (w 0x19cc40c88fd1b46 0x1b544df89e1054e 0x344453f81870da6 0x220c3c67f0636))) (q (q (w 0xa1414782cd18e6 0x2bbc22981870486 0x286c19d802309e2 0x40ae83a10db2) (w 0x18c1eb81930bfe 0x283c0a981550272 0x57626b893a8047 0x61e09a877d1ba1)) (q (w 0x24a44988ed70ff5 0x2ddc19786910742 0x283c1eb85ff16aa 0x1b4c4df8ad51dde) (w 0x10ec57786b1030e 0x4e40aa81530046 0x18c1eb85ff0002 0x1382011ca0f02ba)))))))) (q (q (q (q (q (q (q (w 0x365c11c831b9d1a 0xac01189b10a4a 0x9f450783d70326 0x1924321864d157e) (w 0x8e20680010c9e 0x8a015ca0f04f9 0x207a011c40d1b02 0x1fc440b88e900ce)) (q (w 0x2944ca88548327 0x1a643f840a58a22 0x3c445c80670fca 0x17c05d8ad9094e) (w 0x1a1c34485e70e2a 0x86c05284df195e 0x18dc4838b95059e 0x53c3278abf19f6))) (q (q (w 0x6432480010272 0xb42052cd810a22 0x14440528a17120e 0x285c7468924814b) (w 0x2aba05dc5111372 0x14440db8a99157e 0xd5607b83548877 0x135e28886491dd5)) (q (w 0x86c11f83550fe1 0x1a6405d8139059e 0x20dc21d85110032 0x29400086991166) (w 0x10ee28889070032 0x1f92278cd810819 0x34e410d823f06aa 0x229c41584f110aa)))) (q (q (q (w 0x4e405280010876 0x6426b8b950176 0x33ec20680230a22 0x29620680230c92) (w 0xea4197864d0b11 0xe7c39e8a1a8877 0x155c52444f186ca 0x24006843b09e2)) (q (w 0x14446e085ef0b92 0xa4414783d70bfe 0x188431a84848877 0xb344e48b5d1796) (w 0xf5c2ff85110876 0x149431a89ce8877 0xf5c2ff89c916ba 0x193c43b8686890b))) (q (q (w 0x17fc4e78aef0a22 0x2b642f444f187ae 0xcb450d8687000e 0xf5c28d863508ee) (w 0x118c59c455782aa 0xf5c47d88d9100e 0x1f846f688e28ba3 0x18de36d8a7e8c6b)) (q (w 0x18dc082875b0929 0x1282339c63507f2 0x19cc3ff88a30dda 0x37b449646738002) (w 0x19cc45887ef0cff 0x403180510ba2 0x1d6c4c688f480a3 0x2ad22e8c6370efe))))) (q (q (q (q (w 0x1d6c36d86b51096 0x17443688105092e 0x37445e688a28ba3 0x1441d3833b0ba2) (w 0x384142824302ca 0x343a028c3d70002 0x86c028800b010a 0xc1c2f885a716f2)) (q (w 0xcbc28783090616 0xf342578be105e2 0x13c4171855715de 0x10ec242813902aa) (w 0x135c05283d7020e 0x103401186490a22 0x21243248cfa8047 0x3a7c10d8d391b02))) (q (q (w 0x255436b86f5081a 0x22840a988250272 0x8c000815517ca 0x2122028c40d09ae) (w 0x1444dc8a171d1a 0x2352028c023081a 0x190c052c0190d22 0x146011805111ae)) (q (w 0x144463890f0039 0x7620680010046 0xa02011c40d13fa 0x2940b088d70c9a) (w 0x8c14782930522 0x103400e82331a96 0x58413f8a2c8047 0x8cc6a5828f0522)))) (q (q (q (w 0x14477e8a0e80a3 0xa4c148801902c2 0x1461198d4b051e 0x103400e802313fa) (w 0x8e508827c803b 0x2fc14240e18c86 0x35741588d27041a 0x2474167822b1b22)) (q (w 0x1abc05e8697182a 0x247460a8d450032 0x190c00c885f0d2e 0x23a205ec01d017a) (w 0x1fc441b89391232 0xa444658a8e817f 0x643578b371c3e 0x24cc48c88e4820f))) (q (q (w 0x2fc34b87ed1066 0x14745cd8164817f 0x95405f86150d0e 0x2aa409c80010486) (w 0x71c2cd88e10c9e 0xb440a98a9f13aa 0xb3c3248c3d1b7a 0x387c42f81070c9a)) (q (w 0x6435780bd166e 0xaca05fc01d01c2 0x237c0d280bf0a2e 0x2a7c32789d51552) (w 0x54c3248dbd187a 0x193408382d1059e 0x217c3578b371c3e 0x2f4070801d0032)))))) (q (q (q (q (q (w 0x127c27740bd8c86 0x16ec2ce81210862 0x2a341c58c2319ce 0x2034029828f13fa) (w 0x2a7c6c882b10566 0x193467d8d8113ee 0x2f400e890f0056 0x2f9205fc6430032)) (q (w 0x4640318d0b19ea 0x14c6ad81b71172 0xacc158821b01e2 0x3860008d81059e) (w 0x364442483d70bfd 0x4e46c080e1049e 0x2e2405f815302aa 0x41e05e864d003a))) (q (q (w 0x193c2c285cf1669 0x29408ccdc119de 0x193405f81530c86 0x235a0d2c0bd047a) (w 0x138411e81a50232 0x2fc0a986430032 0x35da08cc0bd0c9a 0x4646c089f71b22)) (q (w 0x745c481071af2 0x41e05e89fd017a 0x29442488cb11ad 0x190c05e801d00a2) (w 0x10ea028c291051e 0x33ec61e88490b76 0xa3c05f8643017a 0x14608380510522)))) (q (q (q (w 0xa3c27082cd1b09 0x235a08cc0190522 0x41c0288119014a 0x190c05e801d017e) (w 0x2ec2428848803b 0x26e450b831b1d1a 0x190c05e8019003a 0x136c657401d8c92)) (q (w 0x2d0c2148c1280a3 0x390c64040a58ea6 0x134c5858ce2817b 0x30743e085cc817f) (w 0xc441a783aa820f 0x18b471541198106 0x117428941a585ca 0x10bc3a28c44838f))) (q (q (w 0x37ca12ac52316ba 0x20bc50d427d8a86 0xc2e1f88b428527 0x1b821e6c2e91815) (w 0x1a54580440d8276 0x10ee26d8752885f 0x2012277c69b1841 0xccc0c244f18d2a)) (q (w 0x69617681a4830b 0x167a176c3830e35 0x190c2814333983e 0x140e6a5871e8707) (w 0x13aa28bc5ff16a9 0xf5c06f44eb93ee 0xdf6171837c81bf 0x28920fdc14103f5))))) (q (q (q (q (w 0x1904310455782ea 0xa4e00282928b0b 0x2c42247c143091d 0x1a443b145cf8d2a) (w 0xf1e06a83c68ba3 0x270a310c69b1381 0x8bc18b463785b6 0xff616d83fc862f)) (q (w 0x2a9a0f5c2e503d5 0x195c41346d19126 0x95e12b86348dc3 0xe1222bc69908ad) (w 0x74462843858cea 0x118634c84608c6b 0xdf22bbc6970aed 0x1a4465e42eb85d6))) (q (q (w 0xf1e09d83c686fb 0x27ba33ac69b1629 0xba40f546ed8286 0x146628c874483d7) (w 0x13ca384c1751855 0x194c1c244f38d32 0x11863298460870b 0x379a13cc2790c25)) (q (w 0x121c06247158106 0x1972062c2b30d0e 0x54c291471b88ba 0x29605286868e3f) (w 0xc2c17e474589be 0x22ac29584d305f2 0x22c445688a71146 0x134c022430b870e)))) (q (q (q (w 0xe1c05240459212 0xe1c0224763803a 0x35c1fe4045803a 0x11145f38371068a) (w 0x1ce44048cf30b2e 0x1bcc37b8ad513c2 0x1f9403582050de2 0x86c11f8001172a)) (q (w 0x34e418e82fd13fa 0x21544f582f9051e 0x214c46d89030f56 0x1143b184d311fe) (w 0xc2c67d89f71b02 0x7400c864d0876 0x1b6c2068810808b 0x2d0c1f884410e9e))) (q (q (w 0x248441884d305f2 0xc2c022890511c6 0xe1c3a2843b0c9a 0x134c0524045803a) (w 0x2fa052c01d070e 0x2d0c05280bf880a 0x741c384d313be 0x172475840a58876)) (q (w 0x2784682878a81af 0x16443c0864f11b6 0x241454b86890b4e 0x1d4c4848c370f56) (w 0xe1c4768649153e 0x1934481802b003a 0x18a43278c1285fb 0x2ee42e380d70852))))))) (q (q (q (q (q (q (w 0xe1c34486870b76 0x645088699003a 0x1a6417e40d78056 0x35e06b80191422) (w 0x4e439d86db1c7d 0x142c08289c485fb 0x1d41a081390726 0x193443642fd85fa)) (q (w 0x3904399430b8056 0x14ac1f58d2d0b4e 0x192449c843b1d36 0x23ec3268927070e) (w 0x220426b892f05fa 0x242c459891d0616 0x7400c802b0176 0x34b474d42fd8fe2))) (q (q (w 0x86c10286f70e72 0xe1c64987f105fa 0x2204493890b003a 0x135c00c88b3129e) (w 0x1934015891d0616 0x1b1c37e822485fb 0x82413282bf02fe 0x26fc37a82a90556)) (q (w 0x255445c86d30dae 0x53c41b80f700ea 0x135c4a782fd011e 0x246c430801d1166) (w 0x4e432689270ba6 0x220401580190176 0x20b2155c91d0616 0x288c2ce8121093e)))) (q (q (q (w 0xacc54f838b0b76 0x35746c886491af2 0xc2c1558d811dfa 0x64015864d0176) (w 0x11205dc023123a 0x1a1430a864f1a0a 0x359c67988ed0b4e 0x2424378852b15aa)) (q (w 0x2e544828649040a 0x1934481829b09ae 0x8fc3f2806b0436 0x400e802b1a72) (w 0x2ec34c89010616 0x30da022c0230032 0xbac54f859d093e 0x35e415986490b76))) (q (q (w 0xe1c02288a7049e 0x193401580d7003a 0x6434c89010616 0x3ac2022c0230176) (w 0x6434c802b1dfa 0x8e02280bb0046 0x1d44aa80f7167d 0x8e4270402b8272)) (q (w 0x1abc16882d3051e 0x193c3c988ea808b 0x11409c81551032 0xb9c00e83871b02) (w 0x1344267891f05de 0x6426986af0d22 0x7bc51b40bb8046 0x1a443cd40d79886))))) (q (q (q (q (w 0x4e40aa864f049f 0x2e2411c80d68557 0xb9c6bc8d8109c2 0x1344267891d05de) (w 0x6426986af0176 0xac02240d78046 0x22cc6c08a990586 0x2ec49e883701ae)) (q (w 0x1abc26a801d0002 0xae011801909a6 0x7bc109827f13f9 0x2f41738ae50e02) (w 0x352c26884cf0d62 0x134c357802b0466 0x93a015c0230032 0x140c07587b50272))) (q (q (w 0x741c381f90466 0x93a022c64f0c9a 0x2d8205dc13902aa 0x206411f87f3028e) (w 0x2ec29384530a06 0x1ac458c80450002 0x1a4448f883911d6 0x1354267801d070e)) (q (w 0x134c357864f0c9a 0x64a022c0230032 0x282411f87f1028e 0x149c2298503102e) (w 0x135441b893d0c9e 0xbe448e84cf1632 0x193402289271d36 0x8c00c84d30d5e)))) (q (q (q (w 0xa3c07040bb803a 0x36040e88d911aba 0x2d8c2d289611166 0xe5c5df833b0bf2) (w 0x1dcc4db8779088e 0x1b5c38e89bf13c2 0xec422c86d30daa 0x3540fd881f026a)) (q (w 0x55440b87f100d2 0xbe418e80bb0272 0x249c74d86b11632 0x230448d893d106e) (w 0x193454f8045123a 0x174c015864902ba 0x133c26984d50d5e 0xae0118019003a))) (q (q (w 0xbe40fd8b93103d 0x19344938e9b00d2 0x205c09c802b003a 0x11601181550fe2) (w 0x23a400e81fb124d 0xf9c3f883ad188e 0x1abc02288170a4a 0x8c48e802b0032)) (q (w 0x7ec40c40458c9a 0x311c29288eb075a 0xf9c3f940bb923e 0x24a415585250176) (w 0x1abc02286910c9a 0x8c00c801d070e 0x192456c40458056 0xe1c2e38bb9017e)))))) (q (q (q (q (q (w 0x1a2434389df003a 0x8c29781130056 0x14d45a140bb808a 0x9f46d98aeb0562) (w 0x6400e8387151e 0xac34486870046 0x2ef206bc0bb008a 0x28fc3148c5f0c9e)) (q (w 0x1a1c00e83870c66 0x27546de40e18d12 0x35c14882cf0c92 0x14bc08980bb01c2) (w 0x2ee0158023008a 0x39a206bc96b05e9 0x163450580e19286 0x3c434483791686))) (q (q (w 0x6406b8139094e 0x55400e83870a0e 0x8c01587d10676 0x1a5c40b4193808a) (w 0x282c7008c0d03f6 0xde41b1858d01c2 0x103c326868912ce 0x54c09c83870326)) (q (w 0x640aa80d70176 0xcec005801d0a0e 0x114011802b0fa2 0x20dc07b88b281c3) (w 0x1fb20c9cc0d0d2e 0x19a20fdc7f10d2e 0xfc4409893517b6 0x259c17c8e9b0d2e)))) (q (q (q (w 0x2f5c36a89e10c9a 0x17a40c981fb1786 0x141c00e80d701c2 0x54c09c802b0032) (w 0x2ee01181550176 0x294022802b0715 0x192401180450176 0x10945908b42814b)) (q (w 0x2d744ef8bb107ba 0x340c324896c8177 0x3a3458f80bb166e 0x741c38b5d0a46) (w 0xac01180450032 0xf1c475402b814a 0x11649e88191072 0x29647d869111f9))) (q (q (w 0x38625d84b90e39 0x64e3f986910fe1 0x1b4c0ae8a0115cd 0x20dc4748a730c92) (w 0x2940a981390d22 0x64c034864f0056 0x7401181550032 0x114324815c849f)) (q (w 0x64c034864f049e 0xac00e8019014a 0x116011815502a6 0x118c06a864d0c31) (w 0xe1c32488e7102a 0x29cc36a89e1003a 0x5763248834814b 0x574052864911f1))))) (q (q (q (q (w 0x8c0a981390056 0x118c06a8ba6814b 0x7ec409891310b6 0x2afc2ce415d8d2e) (w 0xe4c19d815d0b76 0x8c0aa8139003a 0x19245dd415d808a 0x35c2a085bb0d12)) (q (w 0x141c00e8387075a 0x1142c6802302aa 0x1b6c5398c048327 0x4e400e815d0e76) (w 0x5760c9802302a6 0x39bc17a8b471255 0x29632780a48327 0xac470815d0cd1))) (q (q (w 0x2afc61b415d8d2e 0xe1c0ae824f9732 0x1140158023003a 0x1c941e387f882bb) (w 0x18ea13fc84d10a2 0x267c47a42ab89f6 0x1b5c37a8b7b0ce6 0x2362175c001030e)) (q (w 0x33c39a86c904ae 0x2b1c290828508a6 0x5f41d682eb095e 0x1bd44db82070556) (w 0x61c36a86d713c2 0x27f410d80011af2 0x193c13f828f1a72 0xe1c67d864d1b02)))) (q (q (q (w 0x54c09c802b003a 0x17cc022802302aa 0x2382052c15d014a 0x1a5c0ae80a50326) (w 0x4e40158507003a 0x3572052c02302a6 0x1a9a0aec28f0522 0x2cf40b580d1048e)) (q (w 0x13f425c811d01c2 0xcc018805b07ee 0x86c04a8093002a 0x24e4618815d059e) (w 0x1cdc52988790c92 0x7449a80d71aea 0x218446080450a0e 0x5543f888171236))) (q (q (w 0x1afc3698a0101f2 0x54c41b8a730dae 0xac05288fb0046 0xe1c12740158272) (w 0xac0118045003a 0x282c1da80e08063 0xce07c8341138a 0x1a740198031125d)) (q (w 0x1fc447d80150ba6 0x294460891b106e 0x4e40158507003a 0x19c4011815502a6) (w 0xa0200ac019008a 0x34e40b08217031e 0x640fd82331472 0x1d403487d90fce))))))))) (q (q (q (q (q (q (q (q (w 0x554022801500c6 0x7ea00ac023003a 0x46f2801501d6 0x5400e807500d2) (w 0x542d740318032 0x11600a8a168067 0x11400a89b90635 0x27dc70c405b8032)) (q (w 0x14945008baa8127 0x11b44cf83ad0de2 0x3ba407d8741180e 0x357c3928093108a) (w 0x8c02d8e8d10a2 0x7e44dc80310056 0x7400a804501d6 0x1fe40a08dec8063))) (q (q (w 0x4407582d30436 0xc460188510066 0x544dc802b0046 0x138400c4011808a) (w 0x3ac0fc8ee90067 0x8c0188c031abe 0x16e00a89b9008a 0x211402d80110e81)) (q (w 0x26e401180311806 0xca008c045002a 0xc460180110126 0x5401189b9008a) (w 0x4454780188023 0x30f435780188063 0x2ab4169898f03e6 0x54746801102ee)))) (q (q (q (w 0xcc61780308067 0x20ca018c0151d1a 0x2a3a019c8370d2e 0xb4c16881ab13a6) (w 0x1abc746802309d2 0x5600a80110032 0x11645786971165 0x1a5c52982f91d35)) (q (w 0x5401980fb03f6 0x2cdc022864d12ce 0xac4708031003a 0x19a202dc0190022) (w 0x7ec09e8bc305f2 0x259c00a803301f6 0x2cdc06b80450c9a 0xc400e80230a0e))) (q (q (w 0x64008802b11c2 0x269a008c64300b6 0x564b88ecb172e 0x240c48487ab0aa1) (w 0x3b2c25a88068033 0x10dc4b2851508be 0x3ad44378808803b 0xae56388588047)) (q (w 0xc624a8b310265 0x17aa02dc78d11ed 0x2c04340958396 0x3e441040a5800e) (w 0x2414248878281af 0x38650c88ed118e 0x4763448af5059d 0x231a0aec4b70e31))))) (q (q (q (q (w 0x399a0c3c8ed16a2 0x1a645be88fb0682 0x4cc3598755121e 0x12d446b418f8ba6) (w 0x8bc3904193918a 0x93e17c8440848f 0x17842ed83b71d09 0x12a45c584ac84af)) (q (w 0xa061348d8a84ff 0x11a423882891af5 0xa3e0a68970850b 0xc12148c4db1975) (w 0x222a155c42d128a 0x93c44a42eb8022 0xbf6039813485eb 0xc162208c9d1129))) (q (q (w 0x226444a8b731139 0x25941d98df08617 0xf8c491431b8a26 0xf9c0f543419c52) (w 0x2c7c58441eb87be 0x7aa1a2c4e91742 0x2fc46908b0b07b2 0xd8e0788a2e83d7)) (q (w 0xe521bcc64b1115 0x225a1dacbe51a26 0x226441087db1aea 0xf76008888c878f) (w 0x1d6c11b86db1b25 0x23e441a80fb092e 0xcec2d0867e87bf 0x21fc11b83df0fde)))) (q (q (q (w 0x7b410d8099044e 0x13a426988f9095e 0x2660f98c9b140a 0x26445881750705) (w 0x2660f98c9b03da 0x22643ed806b0871 0xc4c3ab89b7112a 0x1a121efc88d07f2)) (q (w 0x111a1f5c1f30cca 0xf741fc83131406 0xf7c4448be105e2 0x20a46f688308627) (w 0x147469283130faa 0x18fc1f682d10272 0x8dc113800107d6 0x7b410d80110a22))) (q (q (w 0x26427284e9095e 0xc4e50284d303e6 0x1f021eec7c11045 0xf7e0f98c9b03da) (w 0x51c07c80670061 0x89c3ee80010ffe 0xfe41ef84af046e 0x13a40f98c9b07ba)) (q (w 0xc632181ed140a 0x190c01887c11149 0x326c0f680990626 0x38cc50284d303e6) (w 0x285c0fd40318c82 0x3444770406792fa 0x22245eb87da8133 0x2aaa0f9c7550d66)))))) (q (q (q (q (q (w 0x8f460743138382 0xf7e73e888c87bb 0xad21f5cd0d0001 0x314c3cf43ed8cee) (w 0x2082214c3f9145e 0xf34585442d8022 0x1166407854e879b 0xda61b483710b21)) (q (w 0x25c21b8cc9f112d 0xcc4177446d88ba 0x14cc2d243319932 0x12e64ba82a8892b) (w 0xe5a25dc77b0af1 0x268430443978e72 0x16ec62b8c3689af 0xa3e1dc828e89b7))) (q (q (w 0x1262272c5651291 0x26c227dc3f9020a 0x13f62c38589066a 0x23bc48b8d8311b9) (w 0x148a283c53d0a6e 0x3772285ce270842 0x205a297c75512e2 0x23a449c88fb1b46)) (q (w 0xc3c0fa859c8a67 0xc3e6fe8b2e83eb 0x13fe002808109fd 0x27e2199c3331aa9) (w 0x192c6924535944e 0x7ae0a881ea8a83 0x15460ad815f0b25 0x1e1c54283c31be1)))) (q (q (q (w 0x311c56d8d208af3 0x84e10980008b0f 0x26f2199c1d10665 0x117421745c7836e) (w 0x186609e89aa8b93 0x2c3231dc6911621 0x2ab2334c5231666 0x8844de46739c46)) (q (w 0x1a764ad8a5e8cff 0x11f42688e250d61 0x1a9e3018edc88fb 0x39235fc8b50a49) (w 0x1262363c4af18ca 0x1d6407f8a5f015a 0x86c53446c98eaa 0x2d7a378ce2f155e))) (q (q (w 0x5b465046f38676 0x440e88cb318de 0x62c117839c8def 0xedc5cb418b8afe) (w 0x15fe0e88b56873b 0x2f3a37ec9970a4d 0x13ac2f74719903a 0x1c6471744eb95ca)) (q (w 0x72400887c08e33 0xfec06c81368e43 0xeac02b8a58826f 0xfee4d9846680af) (w 0x156e10b855b0751 0xd6418880830755 0x156e2ad85f08e4b 0x2592184c30915fd))))) (q (q (q (q (w 0x27843b0844519d2 0x1cba399c6d5129a 0x179431847359376 0x1cde008889a8bcb) (w 0x1c3a39dc14110ad 0x129c34f84af0eda 0x3d4079801b07e2 0x4c409a8bdb01e2)) (q (w 0x1eec36d874d0516 0x1d545ad8a3d0276 0x223441085bd0d1e 0x114c41f88871122) (w 0x191439b413b8022 0x1d161618a828e83 0x1ff2139c61704e5 0x1ea4652474f8022))) (q (q (w 0x3e607c88068ea7 0x2bc0c5864b062d 0x62e29687090532 0x55c088818f030d) (w 0x32041d6809d1536 0xa640d985ed0be2 0x4406282750c4e 0x30542c082d30272)) (q (w 0x3c403182cf13ee 0x2766b58c35055a 0x1fc449a83c912c9 0x284468286b71216) (w 0x25343b086d512ba 0x17341718a0c830f 0xbc46d28444831f 0x61c0c786890672)))) (q (q (q (w 0x185461a858b050e 0x9d414c81b10c4e 0x222c6b5809d0686 0xb3c4fb8c150b02) (w 0x4e409786d513c2 0x349403180f105a6 0x2844101412f8022 0x18c169812f02aa)) (q (w 0x30542c0809d01e2 0x4469282cf13ee 0x205c34b8202825f 0x3c404e812f1026) (w 0xb3c4fb8c150b02 0x18c32380111a4a 0x4be3038342813b 0x158c40f82f91129))) (q (q (w 0x27dc2c085c5025e 0x4e4323888b0ffa 0x222400882cf05a6 0x26244d08e51004e) (w 0x18c107809d0566 0x305461a81cf1ad6 0x312013c01113ee 0x69c15680930c52)) (q (w 0x85a04ec9f71746 0x305461a809d004e 0x1a44444027859e 0x18a41c0409d8fb6) (w 0x8ac113809310ea 0x1c32013c0270466 0xac43cc804d0abe 0x134c0ab412f83a2))))))) (q (q (q (q (q (q (w 0x1bdc097816507da 0x74409082b11496 0x9c34383430f32 0x8ac0498ca10462) (w 0x28440f9412f8466 0x328409c82310022 0x9c415980f10c5e 0x8ac049812f0466)) (q (w 0x23541e388fa82cb 0x12820c3c88b08c6 0x7ec470885f00d2 0x35fc0c3873714be) (w 0x54c0c7874f1a4a 0x44445802702ca 0x8cc65081390462 0x3c431786330afe))) (q (q (w 0x24c09782710566 0x27dc10c41658456 0x8341058165030f 0x8ac049812f16ae) (w 0x27dc635412f8466 0x278c29941658d0e 0x35cc6828699165e 0x55c1f28d2914be)) (q (w 0x4e439b888b1a4a 0x1a1c257812102ca 0x62c53c827501e2 0x744401874f05a6) (w 0xb3c008874b16fe 0x1d2c3288027025e 0x4be0138011025e 0x9c09781c90f81)))) (q (q (q (w 0x1a6c44740278022 0x19944d4412f9132 0x5d40f78c3d02cb 0x443e081ed059e) (w 0x23dc33f87e28317 0x7b43128d30831f 0x2272101c0111352 0x297c10cc8990d2e)) (q (w 0x287218bcd250c4a 0x3c400883170c7a 0xc5e0c58203056a 0xb441698c39162d) (w 0x34c21c0c1750022 0x443448e1b11be 0x4e418b43e582de 0x35f41bd43178702))) (q (q (w 0x5541f28121062e 0x80c15a82b10702 0x4463e818b004e 0x8dc6b783e4862f) (w 0xc5c01382cf1712 0x62c10182b50702 0x5d431e82988407 0x440c5820302de)) (q (w 0x63c09784288317 0x12bc39b815709be 0x80e09c80110002 0x134c19c848d031d) (w 0x222c2ce833b0406 0x2af425787370a22 0x185401380011a4a 0x6dc0d681af0d02))))) (q (q (q (q (w 0x62c0498ce10476 0x446378aad0272 0x6b631789f70c7a 0x35dc0ed800b04bd) (w 0x443178c6f035a 0x6b631e818b004e 0x258c09787df0a5d 0x214229851b10c6)) (q (w 0x1c11d866f0272 0x6bc556859b03aa 0x31bc12f8ce10356 0x9c31e89f70126) (w 0xd0c34280111a4a 0x80e288818b035a 0x20b418a802f1081 0x754156827f074e))) (q (q (w 0x1692017c08b0b36 0x18fc0c8802f02da 0x53c050809b013e 0xb3c16888df02aa) (w 0x80c0b8826f04a2 0x9c0088abd0c7a 0x62c0d683430d0a 0x2dc066402f8a22)) (q (w 0xa5413b408b8866 0x19bc28d81568137 0x33840d581af0476 0x484045809b0126) (w 0xbc15982b10ce6 0xbe0c589f7035a 0x1fb2045c9bd0fc9 0x63c4de87d30dda)))) (q (q (q (w 0x31045f288b88137 0x1a1c04d808b0cc6 0x27dc5568139036e 0x46368c6f01e2) (w 0x34943b785110022 0x222c1598d770b36 0x1a1c3168689004e 0x86c31e801118de)) (q (w 0x31b40498ce10476 0x19aa045c18b005e 0x2c3470a8d2517ca 0x17c09481570002) (w 0x2c05c81db0b82 0x8ec0458b0f055a 0x33840db81390436 0x18b40498c6f155a))) (q (q (w 0xbc343868918da 0x9c4fb80110c7a 0x2dfc361402f8316 0x27ca02fc01118de) (w 0x1854647408b8022 0x25743ca86590bb6 0x1a5c11086d50dae 0x226444a81350ace)) (q (w 0x1714596889d0fb6 0x22c09c80011a4a 0x4401780271116 0xd9430386868117) (w 0xa4c24386f11aee 0x22246758a490ca2 0x225440f82f105f2 0x222c2e28b2d0ffa)))))) (q (q (q (q (q (w 0x4e4045802f0316 0x3494013800102a6 0x155c58b409b8022 0x44045809b05a2) (w 0x1942045c02f004e 0x2c5c13a826f018a 0x22c0aa809b85a2 0x26a045c02f0022)) (q (w 0x223a04dc02f0022 0x1d4335409f8f0e 0x27e257809e816f 0x31631482530189) (w 0x1944303809f0d0d 0x284404d81391a0a 0x1a74008802f0116 0x284404d81391a4a))) (q (q (w 0x27e008802f0116 0x223a066c0111a49 0x24a0c8c0110116 0x388416781b30aae) (w 0x6340ab41ad847e 0x123c446818b035a 0x26c04f8a130ffa 0x644013888b0116)) (q (w 0x34146558011005e 0x22c50980cd1116 0x22e0088895005e 0xe2c1ee802b1aed) (w 0x259444c84af075a 0x25343b08a350a26 0x1f6c0a68b2d026a 0x22c0c5802713ee)))) (q (q (q (w 0x1a643fe888b0b8a 0xae0178011113a 0x35dc05782710685 0x288439981308137) (w 0xd642d6896301e2 0x1bb444686450136 0x22c3fe888b0b8a 0x2264017889d0d32)) (q (w 0x62c444802b035a 0x1ff40a18011004e 0x1214164402b8022 0x4409c8993162e) (w 0x8842e3805e813f 0x443ed88671132 0x2c9c0ec816c80bf 0x1284178888d1492))) (q (q (w 0xf740498b2d103e 0x9c02f848507ae 0x1ff444585c50316 0x22c04f86450e6e) (w 0x44444802b111e 0xd8c446405f805e 0x2c5c25784d314f2 0x17c0aa873d05a2)) (q (w 0x223c32280910e6e 0x22c017888b0056 0xb22015c0111112 0x17e1688b170aae) (w 0xae0088d250055 0x223a04fc69912c9 0xcf4446809f01da 0x224441f833b0712))))) (q (q (q (q (w 0x3b61f882fb05e6 0x16402381bb02d5 0xff4130871d01ea 0xf7439b809307ea) (w 0x54c21688990c8a 0x223c1d683b10776 0x3bc0768aed0726 0xbec36589b70ec2)) (q (w 0x1b5436b894d05e6 0x215c40f8c330da6 0x22c0c581391a4a 0x17144488887107e) (w 0x1ff4017889d1116 0x9c008886700d6 0x443ed805f0056 0x2da023c02f004e))) (q (q (w 0x134c692888f1d6a 0x12bc517888d031a 0x3c434381b70d2e 0x9d462c88990e6e) (w 0x16bc10d80c514f2 0x222c16882d3162e 0x219c015802f113a 0x16602380270022)) (q (w 0xeb42ab83dd0125 0x1d8411f8965059e 0x1dac310894d1132 0x5544478a131a4a) (w 0xac02380590272 0x4444585c510ce 0x22c017818b004e 0x201c23188fa8057)))) (q (q (q (w 0xbe222844707f2 0x11e0618607161d 0x225c44281c106a9 0x16600088210fb6) (w 0x104a02fc011112d 0x1ae26984850176 0x370a045c6410055 0xe0404940b78022)) (q (w 0xb4c5bf82530356 0x4405b82b105a2 0x8f453040b7836e 0x2ee3578a1709c2) (w 0x3160088a170c15 0x227a076c0111131 0x314077c0ed0d26 0x4465880bb052e))) (q (q (w 0x2de16881b7016e 0x370a05dc01101dd 0x31ba05bc011016e 0x28440158c550c8e) (w 0x1b0a062c0111432 0x6dc0fc8383052a 0x6dc05b80c502aa 0x3be0088218818b)) (q (w 0x287415880470569 0x6dc00880c50d5e 0x242023c0111b86 0x2b5a062c0110112) (w 0x5364478a130d2a 0x2dc0238011018a 0x2de19d83aa808f 0x444478695113d)))))))) (q (q (q (q (q (q (w 0x536008814c818b 0x14440abc0110121 0x62e2a28e7a82d7 0x636008826f1a2d) (w 0x64644f86911139 0xb440d6c0110112 0x5360a6816b031a 0x361c751418d8176)) (q (w 0x44522825d052a 0xcc1aa81fa835f 0x6ee09c815302aa 0xcc0ecc13d06a9) (w 0x2e454781f100ce 0x96c13781ab0186 0x6bc02281bb05a2 0x86c02381f90022))) (q (q (w 0x3ba019c18d029a 0x534019802b0c82 0x2c7404033831a 0x32c62a8c6f161e) (w 0x972022ca450022 0x2844522804518aa 0x5340fc80110066 0x1c247354033831a)) (q (w 0x22c137801104ba 0x116137801104ba 0x1142f98b410121 0xcc0fc8011059e) (w 0x19e0088190808b 0x31403380890175 0xce022803305a6 0x11606281ad05a5)))) (q (q (q (w 0x345a048c3d7074d 0x31402281ad1c46 0x7e46bb40458022 0x1cdc323888a8197) (w 0x5ac0228066829b 0x5ae0088a12808b 0xaa0c6ccfb1aed 0x17cc61e41918c8e)) (q (w 0x6be008827a835b 0x162060c0c10e6d 0x1f6c11088b912b6 0x11c0fc80111132) (w 0x2212019c0450066 0x1a6c42a40478022 0x88444c40599d0e 0x9020ddc2050fb6))) (q (q (w 0xc616881ab0062 0x5542f18e470cd1 0x46c09e80328357 0x7e40088b2d0fb6) (w 0x54c01882d28067 0x6ac0fc80331042 0x444498045025e 0xc602280bb02ae)) (q (w 0x5e40b981770b05 0x2c341f485228067 0x28c45e885c30b82 0x18f454f81f90bc6) (w 0x4f605d80310c7e 0x5dc2a1809303ad 0x2a7c09e817902e6 0x7e405d863f0c7a))))) (q (q (q (q (w 0x134c341413d8062 0xce2a285430066 0x148c68189850869 0x134c5ae81ab1462) (w 0x2ec019c0330c7a 0x34441413d827a 0x2f1c14a85bf04fa 0x1e444d88b1b05a2)) (q (w 0x17cc31f8a9f006a 0x199c41d400d9682 0xf5c6a4400d801a 0x4f401a800d0bfe) (w 0x2dbc2ee400d8062 0x294c1c483b50676 0x2a7c353888917fa 0x3dc449803103f2))) (q (q (w 0x1f6c11081d9036e 0xd60088895110a 0x92406483ff0169 0xa9a05ac0f701a2) (w 0x2232064c2bb048a 0x151c5b58035016a 0x6fc0dc8891110e 0x884103888503b2)) (q (w 0x440fc8b2d0fb6 0x18fc44a40358e6e 0x18f439b80c9006a 0x26fc3ca86f5136e) (w 0x3dc36986d50dae 0x2cb4045888512aa 0x4444c80bb1042 0x54c0aa813903f2)))) (q (q (q (w 0x363a7800d0112 0x19a01ac26f059d 0x1c640774067801a 0x22600681790062) (w 0xf842be850f0795 0x273c0c58b19190e 0x197c3a384d309d2 0x16ec1c58ce7047e)) (q (w 0x5e40ba800d03f2 0x22603380890062 0x22405ac00d01dd 0x8fc1f386be8113) (w 0x55e325802a827b 0x7e46af80931dd1 0x8e438c41798062 0xc405a817902ee))) (q (q (w 0x8e40d741778112 0x5dc357808909c2 0x8f438c400d801a 0x3403380b502e6) (w 0xa5402c400d8062 0x19e11f838e8063 0x22600685110189 0x4ba018c2970061)) (q (w 0x5ac00680890022 0x373c69f400d801a 0x22600680010022 0x6543ba802d08a1) (w 0x3400082330022 0x21c0528bc4816b 0x148408383d71686 0x2b144fd860505d2)))))) (q (q (q (w 0x64413189a50c72 0xb4c0a981550022 0x6bc0d389f70d12 0xb3c0b5868704ea) (w 0x3ba062c00d0002 0x416781af189e 0xb3c70e80c5001a 0x19dc0c28036818b)) (q (w 0x31642c480b500a6 0x9c325853514f2 0x9bc00680010366 0x1a342ac8088804f) (w 0x17bc0d98161004e 0x5546a587190be2 0xb3c0088a5502a6 0x4169851d0a36))) (q (q (w 0x5ac06284d3001a 0x8cc077402781de 0x9e0068001004e 0x182a01bc4e90e3d) (w 0x89c6cf801118aa 0x3400080270a22 0x182c0b280248113 0x4404482cf052a)) (q (w 0x9c00680011b3e 0x178c019860c804b 0x356440682cd0b4a 0xa542c080311abe) (w 0x401385111b3e 0xc601289f7001a 0x340008d9f0c15 0x19c011004e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,163425616528745694349412614150),(4,1026919682631073927),(6,1056815),(7,1026919682631073939),(8,183),(10,76170222544817102818770976),(12,599233709661082659456545456166),(14,871585958026900365388810944544),(17,15033663521),(18,16980459649),(19,16980574337),(20,1585329197751664657),(21,16980295867),(23,103372308143959300899389462),(24,139100637462657),(25,139100301918337),(26,12148170928),(27,139103322177693),(34,1974401),(35,1523770),(37,586846450401634976841080094856),(40,9335142492817743012045),(42,1035945575932190859),(43,8634058125027579355278),(44,8855446060664706367617),(45,4868357726708844335851576957861914),(47,1917034),(48,130302598029450),(51,132506990534801),(53,9335137994166656262304),(62,1085492866602901675),(69,16980582587),(72,1085491219147604110),(73,1139513522142937256),(74,71032878224385271357874344),(76,119859250954267),(77,626472622208523650349191774380),(78,113261912653839),(79,12987052816778656350240),(81,435806883542358030672054009992),(82,113259563843727),(83,2351232),(87,76473708765688922161709228),(91,113812742193227),(93,16913399937),(94,72846193360505497414140073),(95,626470506071762928445400178892),(96,579424855459297241115255177330),(100,11585073224685896048666),(101,1053945129088679983),(102,1753111),(105,623996742093032377856596467912),(107,100066027855899),(110,14462634676551925514246),(111,614091105937177056826095231183),(112,623994323983093688972834766890),(113,13577312604388663763017),(114,12322934001327489499150),(116,120409074057373),(117,16174546990),(118,1966192),(124,119848713805848),(131,73148867591322213893497014),(134,1094477525533565062),(140,8080642292017880490119),(142,111230510447940262788210768),(150,66801232157986431163744398),(151,131956429209729),(152,157232310468630),(153,157232310468622),(154,157232310435854),(155,856757880895007686586643202067),(157,36058473758514446166652239095911358486),(158,132506251952273),(162,576519582752784426),(166,12214747222),(171,16980435131),(174,2596396046595079620666413895909405),(177,94018043199622),(179,124804368777350),(182,9334966834837874622625),(189,194620672491619),(193,1324083581899038726),(195,626470203065373612714256285838),(198,76473487400253136330703022),(199,594277110627219172277757411350),(201,9298140911124588765262),(202,1035927981128999046),(205,11142090152090762821673),(210,139104932815061),(214,1139547061005746291),(221,91282754637794183448182798),(226,163425616307353245215308726278),(227,106390195037559124419862560),(233,1062978716488294539),(237,1053937981860438154),(238,1053944578930204810),(242,1414190210337841178),(243,34714767393885933500583382057903757640672481845282),(244,4103505916690493054526937070523963172245274690),(245,1026944424528289937),(249,7600878292673944092698),(250,76171182131347187381174413),(255,3288653839),(265,96768433111086),(291,8892357563211104788655),(293,1378133375302656018),(294,1378164161628233746),(295,12618036865563303231567),(298,626471715514104891236194934944),(299,61149599567608198992587028488545640496),(300,133603213394067),(303,1089971177462849682),(309,174245177351909006016041879820547385737248),(313,4612231017211802509372),(316,8966135548799899549850),(317,1116992775227048104),(318,130304208887976),(319,8929210537655118545042),(320,1000293334364073784938147889181),(321,28723617905),(322,2454419176951112886146214660423705),(327,4722803380417313579025),(328,139103993290957),(338,4722848401019082522671),(341,8892375604000712237256),(343,1080987070233444441),(348,623996742093032377856596476104),(364,262473514573395310948597170186),(367,11693295535792812055505823179131254668426733699104),(368,14794739153262386675778),(371,9298244509318174744777),(373,1753174),(374,1090001416650145997),(378,103371643899028217363316815),(382,1288072926284922887),(384,12027664488512367419398),(385,34155991763778151360233489),(386,103371644007166285533864018),(388,1085494517682487497),(389,111230326070596810631381040),(391,7890565463819542844999709120208902),(393,4722848401019082498074),(396,1035945026109628550),(397,67797767510161627584789409332214644768),(404,936862535436583047),(405,9187505472238546968718),(408,8670996655769617293516),(409,9298240006267967332527),(411,1058448728514699406),(416,9187505493128194007185),(417,1139544862251368620),(418,626471714997582534824546246801),(420,12175256455500821782538),(421,12175328513094859710474),(422,827043686533867342118183862342),(427,990912328303599755),(430,8671005660219421343883),(432,995415378242396298),(436,1630361895557537869),(440,1053968768856645731),(442,113813212414094),(444,15503638614),(446,563016481593196636),(447,1058470171273437386),(450,76171255940843675956478008),(453,139104396075228),(455,1085497266461343889),(456,1504246261309063238),(457,1504246261309063182),(458,1504246261309030414),(459,1932087675817869326),(462,4612194978516896579613),(466,12618090910408166268950),(479,117269494288329120636485649),(483,72544183072845150305345615),(486,72846451646456524242100439),(487,1026937277300465809),(489,9298244509316563935374),(495,119859251167259),(501,128104447197230),(503,594278926635913260167079264398),(505,2028466291749516060052333485178886),(507,2332724719933924086383570313297926),(509,16617317561419301641822431885672923142),(510,2332724718724998253256490438705158),(512,12470404365078758055954),(513,12470512453668838203410),(515,100062068416599),(517,125356339454112),(518,1288077326143430681),(523,133055739748507),(528,9187505493132019638479),(531,599233709255209296722970951818),(534,1277980),(535,12987070831177165439005),(538,75264561522086766345658570),(540,100949475365900790123339790),(541,139104395944141),(544,1540279456911474758),(545,1540279456911474710),(546,1540279456911376406),(548,777497073694674804765800914970),(549,8670996659068286476503),(555,61149599567608196705159238151102537776),(556,59485062437019639940397353020015870024),(560,41875590804630883204293364171640553520),(563,123314123386405014953541657),(566,4722911471756710117408),(570,1121521666105204940),(573,9335110972568891982024),(574,9187564041576979849376),(577,136354476007638),(580,136354476007629),(583,576514084724989977),(584,9298240005718076661856),(585,1558296054712647754),(586,129207046324394),(587,1558296054712582170),(588,1558295504352788506),(589,623997044324487271618285527244),(590,792729753027223687),(597,986403780672307293),(601,4722803382066446860314),(604,316950433268979296791528030234),(605,15053083657681976754216),(614,2515266406971510306941989988876316),(619,73450914353572713774268550),(620,1026942225773822109),(621,76473450479738995382894798),(622,9298240006267967611082),(626,1612416773058781282),(629,139104396083376),(630,9335079442972916941000),(631,12987016787981905428497),(632,12987070831177367224352),(633,2454456318477612327340726353674269),(634,58491143595836943550005854831098126368),(635,12987052816778052313120),(636,563003285842821152),(637,12765664862997775466555),(638,74961998034796980729086112),(639,8486434621845811880075),(640,10551929466763308433433),(641,132505983983792),(642,1053957225595887754),(643,1666464917665529957),(644,123709823778973),(645,75264044999733106697306269),(646,7140032177226632345231824473825312),(647,132506990485703),(648,16980582641),(650,12987084341976316379168),(651,9298244509318241820880),(652,9335079445721696100561),(663,4908897787115657044928363512463382),(664,15705358563),(671,916142128071627735384957280306),(672,15503638551),(676,9150598488137800417440),(680,199018853261347),(681,13208413754460270542886),(685,72845455409661261185933454),(692,12987016787981905813536),(695,932356183070220359),(697,76171182131347190535807123),(698,7627077366491404415415201427030088),(699,544997684231733304),(700,67793224242981560928711410533093883936),(703,1103511113872875695),(704,9187505471139035340972),(706,72846414689911934054695119),(707,72846193360509346443264160),(708,1117020816129196200),(711,63145347830456800377835441619514777626),(716,70730204160208885702017159),(719,1062978719843836079),(721,102816082509963),(726,4442347877523953975019148354519062),(727,16174547089),(730,4237315833064222388369022851401518292576829506),(731,307042076882487431396084695084),(732,114852565094406983399596124),(734,3383424),(740,106390084357094681826557981),(743,563003285641101341),(744,309521584070576447957808676896),(746,1135039612953878697),(754,72846525437937515333279914),(756,8117553796211801292946),(757,8486322025807343861928),(762,1139531116342124698),(769,8670996659618042208395),(772,1058448728716075162),(773,100067639132328),(776,623995230898868868974619549850),(780,1288055333897584657),(783,14020088512500382261301),(785,13724936103172250435636),(792,8597218666330316988586),(794,626470808745953183076002947243),(795,2028471242300489109506482273075206),(797,4612231007314519523357),(811,10470162465),(814,36574286124867380446691360),(816,111829881547431942942285874),(822,100062067957789),(826,508960090113040416),(830,16174669984),(837,2535600816102142132265419658395682),(838,72846414644858892733243558),(839,3539072),(847,14351864145614343323654),(848,8486466158039661658246),(849,14499438098204019736582),(850,14647012050793696149510),(851,71032804635591001771557038),(852,14942159955973048975366),(853,15089733908562725388294),(854,1012671526458540489583735668770),(856,1026944424931451080),(857,3514655),(858,3547451),(860,14315123789751604543522),(863,1085491219214500000),(864,34760011924705550136508438),(866,30225248653401504820248600),(867,827010140613364059372920627214),(868,576510785048805395),(870,6493907013966452818001),(872,75263934260707022723063886),(876,614091105900292572028834799814),(877,3547423),(878,14499591248083033849922),(879,3187043),(880,10552501466253691838492),(881,1040445877024596103),(882,990912328437547147),(883,3219787),(884,8670987639219748421766),(887,9335110970919221895375),(889,12766061198457352970266),(890,3481903),(892,3547439),(894,68917073748276913007493262),(895,3186995),(896,623996742093032377854448730280),(898,10552551020144385187899),(899,3350841),(901,576493741612089370),(903,14020088512500852293692),(904,15089733922307694616582),(906,932341891634372743),(907,1504245711217672239),(908,1139543212648333488),(909,36574286124867380379582496),(910,14942313105852063088706),(911,123709823844509),(912,133053457752237),(913,15052993570294320398402),(914,8670956121173276352647),(916,990912328974688403),(917,3187019),(918,1116972981198831736),(919,1026944424931295389),(922,72846193360510446021640349),(923,1982578),(924,3514703),(925,1288072925815160849),(926,123709823770769),(928,1892466),(930,4612231017210392829981),(932,120409073991837),(934,3514711),(935,24),(936,8117553796213210980506),(937,1000367381956234640780901908562),(938,3506304),(940,3514715),(942,12214607905),(943,130307833077937),(947,3023201),(948,68917073739274662092333259),(950,117270416639030957860732957),(951,8929215044004330766538),(952,15033565217),(953,3449191),(954,96768768532615),(955,12214525975),(962,1085463728873414798),(963,576514084792107040),(965,103367400792108542938767439),(970,3481969),(971,563003285842886688),(972,129205167055002),(974,86446682568592477693722656),(975,576524531696025650),(976,3449203),(977,132505983885488),(983,1117015867520680026),(984,123709823778849),(985,932356186829086859),(986,123709555286161),(987,1121521666642018461),(988,38688983926947801589170246),(990,8486322025257252274310),(991,262466865186225991416331493382),(992,1089973926376087722),(993,576527280542253112),(994,132502963200105),(995,576504185160384529),(996,2535581007851665260734022372622370),(997,3473536),(998,896312544523829383),(999,576514084792041504),(1000,120960977551507),(1003,842269349062525062),(1007,1080987069696835665),(1012,109412029908202684592807978),(1013,123155772473377),(1020,98967590600728),(1024,1085487920612253835),(1025,76473708765688922161750188),(1029,8855419053355559501905),(1030,1026919682631098536),(1054,1085463728604979342),(1056,100065357152390),(1067,1288072926284922897),(1070,1441825),(1073,1026942225639661710),(1076,67707446533491134134747158),(1077,74961702841851407526166688),(1080,8855473062466562695215),(1082,133603213615274),(1085,76170370064718250629636177),(1086,648571678628700176),(1108,123709756670109),(1117,8670996655768945770638),(1119,86447051188181290870636570),(1121,157240564908046),(1129,542264285573855104046893105174),(1144,8043483048051938164750),(1160,995409880751382726),(1169,9187505493130878361745),(1183,12322934001327489499206),(1184,196819561537603),(1187,113813011112078),(1189,1360149213027319825),(1192,1117019166458298457),(1193,1117024664016519257),(1194,1288061931168702478),(1195,783720353071489158),(1196,1058459725644046478),(1198,3449209),(1199,36574286196933771584536624),(1201,120410080764051),(1202,12987084341976047943712),(1204,2892063),(1207,74962256181074287909371936),(1208,576514084523606048),(1209,9335079445721964552407),(1211,157239759601690),(1212,3481959),(1213,4722884455657577693222),(1215,544999334170386520),(1216,4722848400468722704410),(1217,1058466873409683663),(1219,8412692695292820635790),(1220,8966144543353965183130),(1221,1058448728514674830),(1222,1558296054712582203),(1224,136900540366993),(1228,12175256457150223441930),(1230,576510784042172430),(1232,1094477525801844870),(1233,1427393350175690777636576004053539818221813778),(1235,963856088674541596),(1237,1288055334098911249),(1238,8412728727934975844506),(1239,1139543212648317130),(1240,1085491219751624864),(1242,3514721),(1243,3481935),(1251,8412728729038447321295),(1252,9335079445721628926112),(1253,1040449725382910154),(1254,3440768),(1255,1139536065151606984),(1256,100066027380761),(1259,1026944424327389391),(1260,1085463728806281351),(1261,38690238350585758451458080),(1262,12214796374),(1264,3449175),(1266,3247018808625516986390),(1267,100062068416537),(1268,11745468576),(1269,1139536064883155144),(1270,1117015867252981849),(1272,8633913992795529773222),(1274,14315123807345938333762),(1275,2072805),(1278,16174743727),(1279,123314123386405015691821122),(1283,968388282987126926),(1290,2454431560583041301546289728946210),(1295,576511335945879578),(1296,932345188222902415),(1300,70370891841550),(1301,76472970792329436642525323),(1303,4722884447410435317786),(1305,1008926173768187931),(1309,12765664862997775466522),(1310,563016481593032760),(1312,132505715417264),(1313,1288061931168702486),(1315,1135030266030686301),(1317,12550750355),(1318,3408000),(1319,8296332496021207130562548075782162),(1320,1914089222441812010),(1323,972895730300797011),(1324,8634058125027579117706),(1325,576493191252230170),(1326,9297978721614217019424),(1327,70370891874326),(1328,76171219020309195453202601),(1329,968388282986643591),(1330,7708172398800220013494626989596701),(1331,8634062630277010899082),(1333,1504253408134668358),(1334,576524531696156754),(1335,12550750259),(1336,968387732895285383),(1338,113812742193233),(1339,1135037413930401964),(1340,102816753819802),(1341,576529479565672540),(1342,113648177664763679797346360),(1344,11142315338119445266446),(1345,563016481593065532),(1347,14362230870),(1348,1761394),(1349,933974),(1352,13651153631026661179442),(1353,8633913992245169733770),(1354,563012083009732650),(1357,1085492868750647503),(1358,76170997632377407489564826),(1359,16242229475),(1360,14020088509751603503133),(1361,129207784136843),(1362,4722884455657577725994),(1365,576493741612023834),(1366,125356406562976),(1367,1139543212648317098),(1368,1914056233065988110),(1369,16980344949),(1371,96218677100583),(1372,16711598166),(1373,2039894),(1376,9335079442422691348680),(1377,986406529451647123),(1378,1117027414004408500),(1379,139102986346675),(1380,132503030800430),(1381,990912328639144083),(1382,626466576730762746629197480078),(1383,3481963),(1384,96218677321870),(1385,788221204657979531),(1386,3416427),(1388,1103514963975757970),(1390,1085481323139809415),(1391,968388282986668167),(1393,72846193360509896199102668),(1395,12765709912188457246749),(1396,132502963167313),(1397,139103322087597),(1399,1085491220020134095),(1400,1058466323049865370),(1401,1288061930967343126),(1403,14020088508102268911676),(1404,1094495120404332698),(1405,13577366650333239574576),(1406,1040449725315760270),(1407,1085481323207401670),(1409,1026942225639629000),(1410,968388282987135177),(1411,576527279736946744),(1413,1026944424662982860),(1414,1121521666642092236),(1415,1103514961828012178),(1417,12349341745),(1419,136351657132192),(1422,576510784042172438),(1423,123709823721632),(1424,9335137998015148269772),(1425,98416425255046),(1426,576510782230208526),(1427,1058466322915647686),(1428,139104597319899),(1429,100065222189071),(1430,100067236249615),(1431,1288077324331466777),(1433,123709823754385),(1437,8412701700842472407194),(1438,2028466290842674116885172300431366),(1440,2039922),(1441,8634067138824709456076),(1442,916177787583101432530488442964),(1444,8412701699742960402574),(1445,13356005721448725102666),(1446,8412526041763293757582),(1447,68917073748281311054004381),(1451,134702725243050),(1452,38689205292379183065022486),(1453,576509136654090262),(1455,12765709902292852490266),(1459,1058470171944542378),(1460,1139539913509298381),(1461,2089335797133173826439968242941962),(1462,96768164479022),(1464,13577312604388730871887),(1466,238053864243226),(1471,1089973926577488042),(1473,93469629595694),(1474,247614002861602096447494873094),(1475,1085496717980950733),(1476,16174743725),(1478,1292581477406097430),(1479,96768365953161),(1480,1049453076279795854),(1483,563003285104230429),(1484,139104395993293),(1486,8929282601297611768013),(1487,8486488679886492393677),(1490,8486466158589753508040),(1492,130307229155533),(1494,13208413754460270772294),(1495,1049465171377447046),(1496,8892357587952868163744),(1498,11585037213481465954351),(1500,76473450488742895968469198),(1504,91282533294900588231122958),(1508,1310777),(1509,123709354016928),(1514,16616688715103144019930474951534026758),(1515,1288072926284955665),(1516,13208337187768711700553),(1517,1540297598853333017),(1518,129207784546474),(1519,1932092074401251350),(1520,8634058125577939419334),(1521,9298244509318241714380),(1522,113259361722383),(1524,1012721393541574235948188811274),(1525,12765709907790410670109),(1526,111225898279992691517685777),(1527,13577366650333038387277),(1528,123708816728209),(1529,12507189738243388162054),(1530,123707407589521),(1531,576504186167099414),(1532,1288079527045734425),(1533,15503638648),(1535,1441849),(1536,12175256455500821782571),(1540,132506923262127),(1544,1085496717980688557),(1546,12550791341),(1547,16711590064),(1549,940873120095320660024565923891),(1554,9298240006267967471818),(1555,1026919682966675591),(1556,38689869442725882091987023),(1558,8080516174183870578843),(1562,102816149790890),(1565,71032804604059206840443037),(1567,9298244509318241452204),(1571,8892357587952868188320),(1572,1288077323928805393),(1573,2068998919981883390543564107759622),(1574,76171182131347190535807180),(1581,990912328638898323),(1582,102816485163155),(1583,130305953980587),(1584,1558304301049856011),(1585,1135026963334570077),(1587,4722830402015615115286),(1588,1139540460647653546),(1591,1089973926376145066),(1592,114852675792886373922201692),(1594,1116978476005138460),(1595,139104060350645),(1596,11745337489),(1597,132503500464273),(1599,1117012560865607769),(1601,13872496542763753201720),(1602,1035929631335964806),(1604,70370891874318),(1605,16174686254),(1608,12214607961),(1610,623994928667413969166757707983),(1611,8486479672687237652682),(1616,9335133468024087371936),(1617,128657693171867),(1618,921139219441970303187357958226),(1619,71032730812578761746538634),(1622,12349317265),(1625,1058470170803527855),(1627,8412701696994047139994),(1632,1040445877025063113),(1635,623994626140594960057253593254),(1637,12765628834750780792858),(1639,106390084321065885076029457),(1640,1094495119531794579),(1643,1058460275534569670),(1644,623997044324487280414646984908),(1645,1085485721589465289),(1646,9298244509318241714379),(1648,16711549097),(1650,9298244509316631068777),(1656,990912328639144093),(1657,13355929156955920621615),(1658,1058466322915647630),(1661,139104463233197),(1662,136354474958935),(1666,136354475982937),(1667,963883576465236046),(1671,8634058125027780444298),(1675,132503366434993),(1676,1080977172481187921),(1677,100066027593755),(1678,12214083601),(1679,68917073743778261719703712),(1680,8412728725739174199456),(1681,113261911859215),(1682,14362787863),(1684,1139543211574362293),(1687,1582191371073917348503010435743750),(1691,13208386729564038815782),(1693,76171181775491893016797263),(1694,1121524412534620262),(1696,130305752514731),(1706,9298240006267967209642),(1708,1026919682966675598),(1711,124806650757288),(1718,981870491076845706),(1723,1053945129088696492),(1732,37783396492986990186438681),(1740,1116992771535577203),(1743,16711540905),(1744,981896331747737756),(1746,136353804632153),(1748,132505043869801),(1749,86447494243329625943932975),(1750,123615100178949695544115210),(1751,990912328102273181),(1756,7674777890850203615367),(1759,120410617364555),(1760,1085495068646301872),(1761,1053944579600277547),(1765,70729023428980979902242951),(1770,1630433370859986986),(1771,1085495067438088337),(1773,7505115550093248009750285254524978),(1779,792729753027199111),(1783,122408351372412926619615298),(1784,123315045737123898500644930),(1786,1058466873409659027),(1788,1058466322915647623),(1790,14351864159359312551942),(1791,8892389113150192607367),(1794,1013428677307007121),(1795,8412728726285708402833),(1796,108202698242201285848326219),(1797,8486515704233438339277),(1798,15101001885),(1800,132503299317935),(1802,8412728728488490205391),(1806,139102986379445),(1808,132506722099345),(1809,16711590048),(1814,14942159963120948363279),(1828,8117553796212875042955),(1830,9298276025712023183453),(1832,932341891634348167),(1835,932341341542989959),(1841,68916815340722098231640220),(1846,9298140877039728304144),(1856,1053939631262097546),(1857,133603213615258),(1858,9298240005716868702286),(1868,1139544862251368629),(1873,1080963428250927248),(1875,102266796474395),(1887,1135043453861503065),(1888,9298275991627162722397),(1889,9298086840441269624910),(1895,136900540342417),(1896,101166882201745),(1905,16174522513),(1908,76473450479738993033724076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x349444686c11109 0x4e4320888b0056 0x9c31e873705a2 0x18bc34384af0022) (w 0xce01880270066 0x14443178b29025d 0x2260198011004e 0x54c26984150bd1)) (q (w 0x164049800f0c82 0x18f401981a50112 0x14446cf803105a2 0x27dc0068001004e) (w 0x25c1bb805c804f 0x74c2d086890246 0x72c2e1821503ee 0x9401389e9044e))) (q (q (w 0x10e2006c00d0002 0x16145d4402580d2 0xc614389fc804f 0x36022800d0175) (w 0x4444e4033814e 0x166006868e808b 0x1c2c50f87bb1835 0x322202ec00d0b7a)) (q (w 0x27a2034c00d00ea 0x343aa40758272 0x24e00687c68113 0xd34535836d14f5) (w 0xfc03986ab0e62 0x1d5439c8391072a 0x3fc09b4097801a 0xd6c26c8e48814f)))) (q (q (q (w 0x2ee0088d22816b 0x1cda062c6490e6d 0x18a439b40ef8c56 0x4be30987368247) (w 0x97a09bc9a10e6d 0x344b241618be6 0x5ae006865882cb 0x1cda0b9c00d0cb5)) (q (w 0x104439b41778812 0x616307873682f3 0x17620c5c00d0bbd 0x3433c4191801a) (w 0x6ae0068514834f 0x19420d7c00d0cf5 0x342f041b98be6 0x72e0068a28837f))) (q (q (w 0x2b620e9caf90e6d 0x17cc54f41d78be6 0x7c62f98ac483b3 0x2d620fbc00d0f0d) (w 0x343dc41fb801a 0x86600685bc8407 0x15d211bc00d0f85 0x344e64239801a)) (q (w 0x9260068a4c8483 0x296a129c00d0f95 0x3452f425b801a 0x97e0068a6484bb) (w 0x1cda131c5f30edd 0x17cc5ce426f99a2 0xa4e0068c2884ef 0x325214cc5f30869))))) (q (q (q (q (w 0x3416f42bb8be6 0xb3600689708593 0x25ea16fc5f3082d 0x96439b42f3801a) (w 0xbee0068a6c84b3 0x1f3a18ac00d17d9 0x17cc0574317801a 0xce6006858e815f)) (q (w 0x2a92152c00d0549 0x342da433d801a 0xd560068bf6869b 0x2aaa1b1c00d0965) (w 0x3427a4365801a 0xe06006848e86f7 0x9aa1c1c5f318dd 0x17cc1c2426b801a))) (q (q (w 0xe2600688f0870b 0x33ea1c8c6110e6d 0x3428643958be6 0xed62f98dda8763) (w 0x2c721ddc00d160d 0x342d643cb801a 0xbb62f982ec87bb 0x1cda086c10d0e6d)) (q (w 0x3450f43e19312 0xf9e0068a2e87cb 0x2dfa1f4c5f3084d 0x17cc58743ed8be6) (w 0x102600689a287ff 0x2c92208c00d18cd 0x340a24413801a 0x576006815c828b)))) (q (q (q (w 0x71a20ac5f30c69 0x3446941c7801a 0x41e2f98106882f 0x276a213c00d16b5) (w 0x3400e4429801a 0x10ce0068868803b 0x14200ac00d0029 0x17cc12a40518be6)) (q (w 0x342f9801884ab 0x10d6006879e8033 0x1f0213cc2790e6d 0x17cc23044398be6) (w 0x9fe2f9827e888f 0x25ba0f9c00d03e5 0x344c04461801a 0x12160068c7088c7))) (q (q (w 0xc6a243c00d1339 0x3412b431b801a 0x476006811c84af 0x1cda246ce830e6d) (w 0x34189448f90ea 0x128600684b88627 0x1cda259c5f30a0d 0x3414744b989ae)) (q (w 0x135e0068578851f 0x136600685f30a5d 0x1c82270c00d0d91 0x3423644f58be6) (w 0x36006813a88db 0x26a09dc5f31005 0x17cc0c6409b8be6 0x141e4af8898831b)))))) (q (q (q (q (q (w 0x2432286c16f14c1 0x1f5c15a45139d7e 0xce4154425984b2 0x3ee07d84bd0586) (w 0xaa6129852b14a1 0x34da19cc8cd119e 0x18c53a45158ace 0x14b625781f68a3b)) (q (w 0x14be44c86751111 0x14ce22882df1511 0x14d6447866d03ed 0x22743a2889f12e6) (w 0x208422984af1126 0x11e429a4543910a 0x114c25785430a6b 0x12bc29a45439042))) (q (q (w 0x14b229ac82108a6 0x224c4b9888f08a6 0x224c4b9888f0cda 0x15160a485ce8a5b) (w 0x1514447851b05a1 0x1eb40b581a30d8a 0x8641438269058e 0x227c6cc8a3d1506)) (q (w 0x224429a889d0a5a 0x208422984af107e 0xaa4325889484d3 0x2d5c2bf81b7112e) (w 0x1a1c34481f10b4e 0x132438e82808a37 0x121413985710996 0x2e2461f42818346)))) (q (q (q (w 0x225c14088990466 0x227c443883f1122 0x17f2140c565050e 0x27f4199852914de) (w 0x1e840b5828103a2 0x90414387ad0f76 0x227c6cc8a3d0432 0x9a441084530a36)) (q (w 0x7da140c641113a 0x2ccc3ed448588a6 0xd5c4204147828e 0x2cb4209888d0e52) (w 0x2e6404d43579666 0xa04dc47b15d6 0x18642fe80f501e6 0x5ac2b283cd06e2))) (q (q (w 0x1eb435987a11132 0x224120897f0512 0x227c6cc8a3d0432 0xd5c3ed80130136) (w 0x11cc3a781471666 0x221c41f8b0b08ee 0xa6c41084531126 0x2274140800104d2)) (q (w 0x4e32588950c82 0x52c44c85af0fb5 0x366431d897f0272 0x26e44e882108a6) (w 0x3ce2e085cb1aed 0x35dc10d8b210a0d 0x9d40798175059e 0x18540f882710b4e))))) (q (q (q (q (w 0x26c44f86870d12 0x223c44e84531126 0x190432588950026 0x51a009c2690502) (w 0x2c2c00988210a86 0x1a2a04dc74f1126 0x69c0b584c90512 0xb0c6cc8745147a)) (q (w 0x20842298887107e 0x8643dd87ad113a 0x146444f40f3910a 0x2ec4292889901e6) (w 0x4c23c874f08e6 0x512079c89304d2 0x1ef444b8371036e 0xe9c188833b06a2))) (q (q (w 0x18c596864b06ea 0x147c382888912aa 0x26c1348b3301e6 0x224c58580890d66) (w 0x26e00988851042 0x186c4cc8a151c11 0x2d142c881c3037a 0x20fc44a83710552)) (q (w 0x2b3c12087a10ee6 0x1cac170873f04a6 0x1634443889113ea 0x52e33a889881e7) (w 0xb3421b864b01e5 0x14ba079c31d08a6 0x3cc44b8b21164e 0xb341d68893065a)))) (q (q (q (w 0x1224276888d08a6 0x131426086890b4e 0x7dc44f84af096e 0x114c449889d0a8a) (w 0x223c0a48013110a 0x3292009c8210136 0x128c148837107e2 0xb841a787a71396)) (q (w 0x226433a83c31112 0x13041d68511111a 0x1e8444f84af096e 0x9042a281f7059a) (w 0x52422988871122 0x194c410809b111e 0x224c009847506ce 0x349412e40138ffa))) (q (q (w 0x225469284108137 0x128c212826281e7 0x7c60098d248293 0x1acc0158af31109) (w 0x4c41087fd0112 0x3c412e426383e2 0x110c1f884a704d3 0x2c3426887fd028e)) (q (w 0x1d341d2888d1126 0x4c44584530112 0x15143fe41479042 0x20842298147111e) (w 0x4c6928263113e 0x227400687fc828f 0x1d340f883a5028e 0x114c131889f0112))))))) (q (q (q (q (q (q (w 0x3832006c0131116 0x342298a3d050e 0x3c43a888888027 0x248c3ed8c490e76) (w 0xe94221888d07e2 0x1ff404486b30e9a 0x11fc4458d2509ce 0x4c44e8479161a)) (q (w 0x4e00684531126 0x335c1d1835314b1 0x18c04e80510842 0x114c21381cb05e2) (w 0x11fc4498923161a 0x222c0068013113e 0x34943ed814108f2 0x224c23c847f1246))) (q (q (w 0x2ca2028c7fd001a 0x3c412e813904aa 0xe941f8888d094e 0x3494044874d17b6) (w 0x13a422988931116 0x227c028889d0ffa 0x1422028c00d0026 0x224c02884e90a32)) (q (w 0x4e0068013113e 0xe94028c9e10481 0x4c242888e828f 0x4c447875d095e) (w 0xa1c559823683e3 0x28f211bc45305a2 0x114c11b889f1792 0x27420f8c1f1113a)))) (q (q (q (w 0x1ff40a1888f09d2 0x98e4e887fc84ab 0x223c5f883450d0d 0x224c3fe82630286) (w 0x1f6a12ac2550272 0x225212ac2551a3a 0x349420882758e82 0xf64444801308a6)) (q (w 0x224c140c1eb1116 0x2c5a144c7b104c6 0x224c144872f08fe 0x1f6a144c2630272) (w 0x1ff414482918282 0x1cbc1f182908513 0x4e444985230a4e 0xa2614487fd04c6))) (q (q (w 0x1ff41448143111d 0x28f40f58da48513 0x227c44981410fb6 0x227414387fd04aa) (w 0x4e413182d1052a 0x11bc51e42918512 0xa5444e8291111e 0x227c09c82d1050e)) (q (w 0x95614487fd04aa 0x9d2148c75d111d 0x224c0f58da50aee 0x2274143829104aa) (w 0x226409c82d1052a 0x5043ed885d047e 0x50613182890ffa 0x140412acc790001))))) (q (q (q (q (w 0x22435987fd0282 0x9d669281ca84c7 0xa04144c1511c0d 0x18c13a42819126) (w 0x98c44489870523 0x98e44581411126 0xb860a08d250795 0x2f2c2a4832d04c5)) (q (w 0x7ac1a082890502 0x29620a8c89302a2 0x11143a082f109fe 0x72c3a68063165a) (w 0x122c0a08089028e 0x2cb4078879884c7 0x98c0a081cb04ba 0x54469282e1110a))) (q (q (w 0x26b2131cda51116 0x224c0a98d2504d2 0x98e131888d0282 0x9a60a98d1f0e3d) (w 0x1cbc27383d11a41 0x2a22134c15304d2 0x9a413142818026 0x2a2469242639126)) (q (w 0x1b440128ab88513 0x54429187db09c6 0xc52012c8990026 0x148a18ac8991626) (w 0x224c18a8889169e 0x320c14385670f1e 0xc5644c82190f5a 0x366418a81510fb5)))) (q (q (q (w 0x1ce40098025113a 0x54c44a88990506 0x960098037113e 0x940a987350a45) (w 0x215a012c0131126 0x5040a887db0a82 0x2243598889004a 0x9431f8262806f)) (q (w 0x142c3db4025806e 0x945a0403782a6 0x94544428384c6 0xc546928092862b) (w 0x22240a081510fb6 0x25e412940938506 0x5bc0e485ea82a3 0x1e54257811c8507))) (q (q (w 0x223208ec253062e 0x15da18ac885090e 0x2e3409a432d88ba 0x3664672816a826b) (w 0x114c4498475113a 0xd06120895d0ce2 0xb3211cc7790471 0x223c2298141075a)) (q (w 0x316c42043458026 0xf243ed83450dc6 0xbbc21280b5059a 0x7dc257800d1126) (w 0x5042298013111e 0x16440e18348816b 0x2d444a83710552 0xbbc2128cf1110a)))))) (q (q (q (q (q (w 0x225c2d4848b001a 0x2b5425788930662 0xf0c4fa872b0492 0xb340fb836f097e) (w 0x223c1c384530282 0x2d644388910026 0xdc41548c010b21 0x1cac2d48897112a)) (q (w 0x18fc24d89f51132 0x221c44882e5063a 0xc7644b88890ce2 0xbdc17f830f13e9) (w 0x15ec69e83710a9e 0x33c44428be30aca 0xbbc05a84251132 0x22444448331063a))) (q (q (w 0xd140068887107e 0x1dcc166836f095e 0x1acc1248ad50482 0x1ff423a888b0112) (w 0x7dc25f86711126 0x4c4478797111a 0x222a05ac14108a6 0x11d431f845301e6)) (q (w 0x133205ac0b51126 0x225417a878b07ea 0xecc31f88871122 0x223c006811b08a6) (w 0x11d4445836f0026 0xe0444640f39126 0x1ff423a888b0662 0x2d407988891126)))) (q (q (q (w 0x7dc166824113c2 0x5042298013111e 0x4c1c0888e81e7 0x224c3fe84751116) (w 0xfd421182fa85eb 0x1c741fc875285ef 0x3cc1b882f7099a 0x46c44388910786)) (q (w 0xb340fb836f001a 0x4c44784530282 0x222c32982410f42 0x18fc05a889308ea) (w 0x13341938bd881e7 0x2c8417a837105ee 0x18fc44a80f31132 0x11d444580b5113e))) (q (q (w 0x46c44988871122 0xb340fb836f001a 0x4c44784530282 0x8e205ac2410ee6) (w 0x221c4488def1b32 0x192c24140f3913a 0x161211cc0b50026 0xee444c88891642)) (q (w 0x53c24187db0792 0xb340068893046e 0x22740fb84af068a 0x223c3cb889f016a) (w 0x504229888d0026 0x108c20e82fa846f 0xcc41b88341099a 0xf1444c88890472))))) (q (q (q (q (w 0x53c3ed83c90772 0x224c443889103e2 0x8dc245800d0236 0xb341b780b5068a) (w 0x114c009888f03ee 0x2d400984830282 0xb8c0098480801b 0x122205ac00d05d2)) (q (w 0x2d4320800d0026 0x42c0878840801b 0x22240a5888e816b 0x2974447410b8282) (w 0x7c668388c68297 0x242a11bc87d0fc9 0x2f7c04442399c9a 0xbd6008889285c7))) (q (q (w 0x217bc5a90551 0x4b429042ff8b3e 0x4b617a840513ae 0xc3e57d8767199d) (w 0xc3a18ec317111d 0xbd40f5430f8792 0xbbe17a82ee83d7 0x273a1a0c2f51391)) (q (w 0xbd454e434585ea 0xd4617a89ea869f 0x28aa1a9c2f51599 0xbd44eb435785ea) (w 0xdd617a8b0a86cf 0x22007c2f5001d 0xbd466c400985ea 0xe8e17a8c468703)))) (q (q (q (w 0xa621d2c2f51761 0xbd4431429985ea 0xf1617a8b3a8773 0x2b021e8c2f51691) (w 0xbd461343d985ea 0x107617a89c687c7 0x2c0a210c2f51535 0xbd46ac442385ea)) (q (w 0x111617a880c884b 0x112a229c2f5196d 0xbd43b4444b85ea 0x37e17a80de88e7) (w 0x1ac21f0c2f507c1 0xbd403e447585ea 0x11ee17a8b4c80fb 0x160223fc2f51cc5))) (q (q (w 0xbd461d448185ea 0x121617a8d208907 0x2ab2244c2f51359 0xbd41e7449b85ea) (w 0x105617a8414879f 0x2f2251c2f50c05 0xbd419540bd85ea 0x2fe17a80be8657)) (q (w 0xf32155c2f50555 0xbd412343cd85ea 0x130617a88ba848f 0x3852262c2f50df9) (w 0xbd435344c985ea 0x102e17a840a8997 0xcc223ec2f508f9 0xbd42c3433185ea)))))))) (q (q (q (q (q (q (q (w 0x30617a80c0899b 0x1c62035c2f500d5 0xbd413444e385ea 0xde17a803684d3) (w 0x223a17ac2f515c5 0x192c4a844e78022 0x13b6286870089d3 0x100a280c54104b9)) (q (w 0xb8c20d80b117e6 0xec03982f90822 0x221a058c1cb04ba 0x193c4434403818a) (w 0x142632688868a0f 0x2502285c47515dd 0x1d343b984410caa 0x230404482fb0482))) (q (q (w 0x22f428388b70c86 0xb6c16e82d70a12 0x60a16bc403110e 0x3446d64183833a) (w 0xbc452b419d85ae 0x37e216dc54f0c02 0xb76626835906fe 0xd641d5844f06a5)) (q (w 0x12a43e8811686a7 0x262c19b8194822f 0xbbc20283d8866f 0x100e563816086ff) (w 0x252220c46f03ed 0x18dc221409582de 0x7dc43d8936889f 0x8643b081650f2e)))) (q (q (q (w 0xabc1e482368a0f 0x8643b08507003a 0x8de5998374803b 0xec07f801b1895) (w 0x72c12e82e308b6 0xabe16b83f9028e 0x15b42a7832102d5 0xe2e26d838a85c7)) (q (w 0x1a2226dc1d5155d 0x117404f450798be 0x8be11785f0813f 0xe36213838d0599) (w 0x1aa2284c2d70d49 0xb5c355450d85ae 0x146e16b8be88a33 0x27d20f4c2d703d1))) (q (q (w 0xb5c391451f85ae 0x14b616b86dc8a53 0x1a8a297c2d70d3d 0xb5c527453585ae) (w 0x155e16b87c88a87 0x1c42164c2d70591 0xb5c0e2455985ae 0x157e16b8b6a838b)) (q (w 0x79a2b1c2d717a9 0xb5c6f841e785ae 0x15d616b8e2c8ae3 0x16da2bbc2d71bf9) (w 0xb5c1a6457985ae 0x13ce16b84f2869b 0x119a135c2d704d5 0xb5c204446785ae))))) (q (q (q (q (w 0x15ee16b89fe8813 0x5721dfc2d7077d 0xb5c697415d85ae 0xa1616b82848afb) (w 0xa18dc2d70635 0xb5c26b400385ae 0xfee16b83fa89af 0x2c204bc2d7012d)) (q (w 0x4468b40b185ae 0x15fe008870485af 0x5722c0cdcb13e1 0x174c22b415d827e) (w 0x10dc02a827e88af 0x156062835b0016 0x193402a864f05d5 0x160e1ad83d080ab))) (q (q (w 0x1ef20cac16f0329 0xd6c57e800500a6 0xd6c1e880550102 0x2b4c1e845878102) (w 0x161c35087b30ac2 0x2061ad80050102 0x226444784ef0fb5 0x160c03c87708ac3)) (q (w 0xdc215886a8b0f 0x135425281270e3e 0x4e42c1804906b6 0x160c03c86570b0e) (w 0x49e26a86568093 0x1294292840506cd 0x4e40248587024e 0x1262c1807906b6)))) (q (q (q (w 0x12403180cd0395 0x11d420e8b050b06 0xc72093c35b0dca 0x12a425783a1075a) (w 0x154024812706b6 0x160c03c8560863b 0x2244da81270092 0x86c3d1407980aa)) (q (w 0xad402c86f91782 0xc7418382ef00f2 0x12bc32581d90946 0x20400080550952) (w 0x74c2c1804f00c6 0xd6c256840506b6 0x349467e8134809f 0x49c02480631682))) (q (q (w 0x9fc2c180551116 0x12b41f8804f0016 0x12541ae404986b6 0x124026805306b6) (w 0x1acc4d587da809f 0x200404887eb0112 0x43c078805506b6 0x2040008049009a)) (q (w 0x1acc596813280a7 0x2a2404d40798112 0x12409ac0f1024f 0x16ac1a441d380aa) (w 0x146467981450e62 0x225c44c8dc3110a 0x2b5406c883f06e2 0xd5c44f427f8492)))))) (q (q (q (q (q (w 0x13408780f10892 0x12408a80590d6a 0x204000804f00aa 0x4cc00b827f1116) (w 0x74c044825d0d66 0x3c401c848b070e 0x13c02980810002 0x50402a8049022a)) (q (w 0x13e3a0803980aa 0xf641a881d70d0d 0xe457e89470016 0x124027804d06b6) (w 0x227c1618364809f 0x46e18821110a 0x3c4040804f00a7 0x1540248115021e))) (q (q (w 0x13c2ae84a2809f 0x12402680390756 0x37d4374403986b6 0x1f4401c81670072) (w 0x13633a89368093 0x149a027c1511a6d 0x18da02ac523083a 0x72a040c31f06de)) (q (w 0x2bfc5d24151871a 0x1ee03d883c83a7 0x1220ebc52f0d71 0x2cf213fcdf906b2) (w 0x29c101845b08aa 0x1acc17c829307f2 0x29e04487590e9a 0x6560ee81951525)))) (q (q (q (w 0x8c45fa8c85042d 0x5f417941dd8022 0xbe41cb80888407 0xe4c1b583168527) (w 0xc760448739075e 0xdf21a8c53501b9 0x272c27e4357896a 0x11e41558423047a)) (q (w 0x26c41d186bf08ee 0x8dc291423d87ae 0xaae0088140846f 0x21adc4c706f9) (w 0x1fc00042118422 0x8d611a800080ff 0xd761668ae90775 0x512081c10305b1))) (q (q (w 0x66a020c0410086 0x10f42a1419b833e 0x3054000438d81b2 0x7260e48000872f) (w 0x22521ddc7990001 0x35c12e43d98822 0x113a06bc093111a 0xc7c00d803b06de)) (q (w 0x9740e581f70e9a 0x13644768089084e 0x51e0a3884f11de 0xb3446488470101) (w 0xec00d815103ee 0x1d34221825d0396 0x25200dc4270112 0xa4a01dc011044e))))) (q (q (q (q (w 0xff403781330086 0x26dc53583b3049e 0xb3406d86db13c2 0x164120825303ee) (w 0x2021c2f90822 0x1efc09940819966 0x1d6435983631476 0x42462e40958112)) (q (w 0x89e11482828213 0x13a114c3c30599 0x6dc0be82a90f8a 0x22345738820849f) (w 0x56410442838126 0x27b4085415982b6 0x1174214826a82b7 0xc7e22e826a8527))) (q (q (w 0x2254448826b1139 0x15a40e388d484d7 0x22244f683d886df 0xe342bd43b385d6) (w 0x20840ae888c871b 0x223c448883f110a 0x9342ba870282bb 0xff64888be087b3)) (q (w 0x101613280ab07b1 0x6aa211c0251041 0x15ec0d5c3af0986 0x97403987610ab2) (w 0x5460e581510432 0x13221d7c3090a15 0x3302214c4d30dde 0x24d2215c475083a)))) (q (q (q (w 0x2dc21b7c1c706de 0xc6a224c5390a76 0x6ac27b852908ca 0x3cc193816a889f) (w 0x974078841681e7 0x5240878504864f 0x135429285230912 0x52604e8954821f)) (q (w 0x11621bfccdb06fd 0x12c42fc85f705c6 0xf44c6849904b6 0x1d6410c87ad007e) (w 0x116612087730112 0x138435d86e70695 0x1efa1a5c57d00ee 0xf9c27d80d906d6))) (q (q (w 0x11940f4436b802e 0xedc33a856909ee 0x11ac1a641e98892 0x12d427c879708ca) (w 0x4ca1a6c2190f76 0x2fc5a143b780ca 0x64205fc43b09a6 0x13a1b4c3690b56)) (q (w 0xa7c29f443b956e 0x185c1be81a7095e 0x24c447429f81e2 0xf3c50382ee8893) (w 0x11de1a284c8879f 0x27c25783ad04fd 0x34c048409f838e 0x1cb2048c3d707a6))))))) (q (q (q (q (q (q (w 0x2bc426081790106 0x3c41ee40d38072 0x67417e43d38262 0x157a17ec1010ab2) (w 0x12a223cc10101fa 0x7b4271449589ba 0x10a0f6caaf1dd2 0xcec38b44998af6)) (q (w 0x5440d5838c8947 0x20fc44f810b1a32 0x1d844448891110a 0x54604487390432) (w 0x148c44f87b50689 0x1ed423a438d813a 0x54c24444a58a46 0x12960aa84a48913))) (q (q (w 0x24c41080f700d1 0x202a264c889110a 0x2720b2c16509e2 0x574243806904aa) (w 0x22141ef8889111a 0x117419342558022 0x13660088540864f 0x404e8c791041)) (q (w 0x13641aa81cb1486 0x221444480890d66 0x147416644f18022 0x25a41e944f78396) (w 0x109c17884f687a7 0x24c44787fd08be 0x1acc26c8a431042 0x221432582eb0112)))) (q (q (q (w 0x1122213c4f10022 0xf7c07b8821064e 0x227444282eb04ba 0x27c22e83d28893) (w 0x50421343d386b2 0x8c43b844278022 0x227a16ac13905aa 0x225c44c8dc3152a)) (q (w 0x137c34444d986e2 0x110420689dc89e3 0x208408b87fd095e 0x165c2d3833b09e2) (w 0x22541b8888f0552 0x2b5404486b30382 0x4421384d90492 0x208208bc05f0072))) (q (q (w 0xaa44aa85a709e2 0x70400888951a46 0x136404486b3022e 0x45e008842700be) (w 0x914165850d0e25 0x794038806d0156 0x46c1e58bb50626 0x22341ef83150552)) (q (w 0x70444a883f02ba 0x4415580590d6a 0x19c41558117084e 0x17c213801109b2) (w 0x21045108db8822f 0x12b4229817907aa 0x3c404d411b8072 0x14a0f2c0110236))))) (q (q (q (q (w 0x165419d81e51a36 0xbac0a8889f0b52 0x92456a81171512 0x22644a587db111e) (w 0x1be4000805f0382 0x2272029c01100b2 0x19c40f2c31f1682 0x2244447889900a6)) (q (w 0x4454482eb112a 0x14e2138001022e 0x137c2788dd50951 0x440a080528597) (w 0x118c202831280a7 0x223441f83150796 0x45c02f801107be 0x440a080530002))) (q (q (w 0x2bdc1f884aa80a7 0xa8c150833b0c02 0x22541b882f71696 0x146c26b411781e2) (w 0x227422489ed0256 0x45c54482eb1682 0x2244273805f0202 0x8643dd8899107e)) (q (w 0x9043d080890d66 0x227c213824915aa 0x1f343de41178022 0xfec3fe42a18756) (w 0x222408581ab063f 0x6dc0e1833b0542 0x17c1b882f71696 0x224444a805309ce)))) (q (q (q (w 0x1d840088899107e 0x109c1248ad50432 0xa320d5c01700c6 0x187c26b819f0e0e) (w 0x22744f6830b065a 0x2a241758b2f1682 0x45c12e81330356 0x139c02f889f0b52)) (q (w 0x1e3c44c8891112a 0x22435982190f76 0xa208bc4270022 0x10d45448b4113da) (w 0xfc415186150fb6 0x17d4165868718f2 0x3c407b882109be 0x92456a82190ec2))) (q (q (w 0x15ec0fb419f8022 0xfc3448519095e 0xaa419e85a706da 0x9b45d686228357) (w 0x18042fe83f5087e 0xc0c2be428d854e 0xda40cc84990af6 0x91435c856b009e)) (q (w 0x14bc28c87a5051a 0x3640d581c3037a 0x1e843b982190f1e 0x2b5402c86b50482) (w 0x4cc00b86710492 0x66612e80890d66 0xd4425783fb03ed 0xdb4055803f0d12)))))) (q (q (q (q (q (w 0xaa412d85970b4e 0x2b54008883f1122 0x1acc09980170492 0x75a0d5c25d0112) (w 0xb6c056826d0ad6 0x1dcc15386010bfa 0x16435a82410f42 0x15ac21d41d7819e)) (q (w 0x2ac122829d0812 0x6dc0e181bd03ae 0x340cc82eb0356 0x109c44a81f906e2) (w 0x18c008883f1122 0x2243598133002e 0x794175419984ba 0x19c40cf81991512))) (q (q (w 0x14c273805f022e 0x22644488427112a 0x19418f41178022 0x5c63c87db0052) (w 0xc541e583630ec2 0x14c273821902ba 0x223444c883f1122 0x14e008811707be)) (q (w 0x18042fe841f0801 0x15a42778076822f 0x142428c86bd0ae2 0x5761b6834880ef) (w 0xa5c14a80750ff1 0xaac029407585aa 0x24fc190807680a7 0x222408580e500e6)))) (q (q (q (w 0x227c24a833b06b2 0x224441f889907be 0x86404487610e72 0x7e4213801103b2) (w 0x3f408080f100a6 0xbac04f815a80e7 0x1d841ef889d1512 0x440398b410432)) (q (w 0x2741c9407380a6 0xcec1ac83c91112 0x137c63c84a90fb6 0x3c400888991042) (w 0x1cc044873901ee 0x414008888d00a6 0x372039c011111e 0x1194142846b0a5a))) (q (q (w 0x159c0b58c8317de 0xbac320889d1b32 0x1de008883f1122 0x1dc21b82bb02a1) (w 0x96c1b280ab0582 0xec6aa889f036e 0x8643d6878f03b2 0x4cc44c8895002e)) (q (w 0x109c12e80890d66 0xee008805300e6 0xd4c44e81e91111 0x19c42c682eb1576) (w 0x225444c803b0eee 0x1e3c359813300c6 0x864044825d0ec2 0x1cc02984270022))))) (q (q (q (q (w 0x223c0398011024e 0x88c2bc403b8022 0x6fc0c884b108d6 0xf2466784ef0052) (w 0x159c1c384590696 0xbac320889d04aa 0x5c10c878f0ec2 0xd8c41f8891112a)) (q (w 0x1acc099888f111a 0x7e4213825d0112 0x25203bc0110b1a 0x223403b80d9014e) (w 0x224441f888f1132 0x1acc0998017112a 0x109c008808904ba 0xec03980530b1a))) (q (q (w 0x22741498a8a80e7 0x22544488899111a 0x2d0401d84270022 0xee008888f00e6) (w 0x222469186c70ad1 0x407883df0996 0x1de235822880e7 0x14a416c84e10a31)) (q (w 0x1064320889d00ee 0xd8c1b582eb079e 0x1b44ac84cb111a 0x22243ed806300e2) (w 0x1a44d5825d0266 0x1acc39c875900e6 0x76410c80890ec2 0x224421380010b1a)))) (q (q (q (w 0x1ce0088899107e 0x12a403bc4af0ac1 0xd5204ac3590236 0x1d8404a88890512) (w 0x3dc1ef88210432 0x44144409581e2 0xec4478073014f 0x25412e801100a6)) (q (w 0x14c008888f00e6 0x440a0803b0002 0xa3c17e84668077 0x2244444809d063a) (w 0x22435987db107e 0xaa40ae814480a7 0x1cc43a181170546 0x9043d080d5033a))) (q (q (w 0x1ce07e8101020a 0x6dc01680b70289 0x18c10a8217032a 0xe1c01c80730396) (w 0x8cc1ef87fd00a6 0x441b8883f112a 0x10f45c2402d884e 0xb3420c836d0646)) (q (w 0xaa40a282f31a6e 0x6dc0be83ad0842 0x27410a82170ab6 0x4cc5eb8063002e) (w 0x1acc3b9802d04ba 0xdc43ed80890482 0x109c00888951122 0xb601d823300be))))))))) (q (q (q (q (q (q (q (q (w 0x2a245a08d250891 0xb601680738022 0x18c41e824f0f09 0x1acc63c882112aa) (w 0x109c00888950112 0xec01680730466 0x36a4596402d80be 0x445408d371a46)) (q (w 0xfec1a840958002 0x227c1aa831b0932 0x208439882cb0692 0x40407e83df0ab2) (w 0x224407880f7020a 0xdb410c8761107e 0x2b540e088950552 0x2de21380110492))) (q (q (w 0x1a403c80671111 0x1be404a8181016e 0x1640a285a70ee6 0x7041b882a90482) (w 0x4421388950002 0xefc2bd82cc80cf 0x99c0d784bf0986 0x11e42bb82bd054a)) (q (w 0x2a0428d821d01b6 0x1f6c5968bc10396 0x20fc44888950002 0x1acc10c87bb0202) (w 0x1e602c86f90112 0x5a4160824d0549 0x5fc37d8703044a 0x2f0454085770a1a)))) (q (q (q (w 0x20fc44a812b01b6 0x2a2417580fd0202 0xb2c44f80590df2 0x2084213824915aa) (w 0xf7c0e080f101ee 0x2d0422440958022 0x227c03c808f012a 0xbac1248ad50596)) (q (w 0x3dc1ef88211512 0x109c2e9801101e2 0x1e603380010382 0x2ac13283d90265) (w 0x118c189825d0d66 0x19c03c808f8112 0x17c0168001107e 0xd3a016c03b0022))) (q (q (w 0x19e5c3835906fe 0x18c203cc3d301a5 0x17bc2f881d31a82 0xd741438c7a812b) (w 0x19c320889d00a6 0x1ff44f380f10466 0x14e00880f71042 0x10c1ee83591111)) (q (w 0x76402982eb1a4a 0x20fc4488427112a 0xf7c3fe89e701e2 0x1e41d940438022) (w 0x2a245a08a8b1a4a 0x4407883df0086 0x10e01d802d084e 0x1464271844f113d))))) (q (q (q (q (w 0x8540db825b0156 0x4cc031801700de 0x86404487610d66 0x1282029c83f1122) (w 0x227c2578d990586 0x26bc02481b71042 0xd643928b67016a 0x19e320801100ce)) (q (w 0x19c444805304b9 0x8cc0088641113a 0x19e21b8aba80a7 0x366464880310cb9) (w 0x19c44e889f096a 0x8cc27140318022 0xec029888d0062 0x440ec8043005a))) (q (q (w 0x33412e4031884e 0x2222018c0430062 0x104417883ad012a 0x27b406689e503f6) (w 0xc45a08a891516 0x4411988950086 0x105a018c03b084e 0xbac1aa84c103e2)) (q (w 0x1672021c1cb00c6 0x15642d3801f0946 0x1262029c44f053e 0x227403382eb0a36) (w 0x348c1aa831d00a6 0x4041ef84cb1112 0x1eec3b0883f1122 0x7640f6889f0432)))) (q (q (q (w 0x1e8404487390d66 0x14e00088950482 0xf6c44686f3074d 0x22243ed80630996) (w 0x14c03489ab0266 0x22444f86b30eb2 0x14e00081d903da 0xf7c54482890085)) (q (w 0xc4029800101e2 0xb400884270076 0xc40298a888087 0xb400884270076) (w 0x139c00880430136 0xb602380110282 0x38c19f83f307c9 0x1e3c2d48b5f096a))) (q (q (w 0xc604487590432 0x6fa01dc0f5076d 0x2ea4626404383fe 0x14e1ac859d0852) (w 0x14c14c844b0371 0x764016801106b2 0xf040214053884e 0x11a4180851f0aa6)) (q (w 0x47a021c56708e2 0x39c2b186b9057e 0x1c9c0218a7d0516 0x1f6c032852f0a6a) (w 0x1ff444e815501a2 0xbac44f83410c82 0x5c1b580c904be 0x1eec3ac87730d6a)))))) (q (q (q (q (q (w 0xe24367878f0f5a 0x864044824100b2 0x9444683df1042 0x224441f80131132) (w 0x11c2c6802d112a 0x14c2138011070e 0x1961ef825c8087 0x10e00880530086)) (q (w 0xe2459681551c09 0x14e0088013004a 0x522021c04300e5 0x4c0128821094a) (w 0x19e023802d0022 0xe2412f857f0719 0x9444688211112 0x1d6435a80670026))) (q (q (w 0x22402c87bb0d66 0x11c01680110432 0x19e00882890086 0x4412e80f70845) (w 0x206c058406f805a 0xbac244879d104a 0x1acc07880f71512 0x122c213808904ba)) (q (w 0x192037c06f005a 0x10c033806f0022 0x8cc6e04043808e 0xcc43da832f010a) (w 0x2c9c13f84d108ea 0xf5c01c8dff19ea 0x2224019857e80cb 0x1bc0088d25099a)))) (q (q (q (w 0x109c0ec8b87008e 0xce016804300ca 0x22ac45080b11515 0x19424584271086) (w 0xcc053802d0086 0x19401980a700de 0x156a019c043005a 0x14c243823300c6)) (q (w 0xcc44683d70022 0xb402180470022 0x1964fe800080a7 0x223417080531511) (w 0x14e0198011008e 0x227c16184bd00b9 0x9444683df1042 0xe2c008802d008e))) (q (q (w 0x14c019842703b2 0x22341e580a70086 0x5040198011110a 0x27a42c040258022) (w 0x44049802c8067 0x190428a889c8087 0x18c5448a9302fa 0x208452189551a4a)) (q (w 0xe444a88971132 0x9043b980890d66 0x11c0088025084e 0x15fc01940538086) (w 0x18c04e823103ba 0x14c444882112aa 0x22435980470086 0xb40088025084e))))) (q (q (q (q (w 0x23a019c0110282 0x225c410801301ee 0xb402a8047107e 0x4e0218011004a) (w 0x22646e1894b0fb5 0x16437c801302aa 0x40088025005a 0x4e00881410066)) (q (w 0x400884c90059 0x4e15580130066 0x14942a483350a2d 0x8f402a847d00d6) (w 0x83c318403387ae 0x8cc3468dc10ab6 0xf5c01284270022 0x2cb44aa4053805a))) (q (q (w 0xf5c45480471042 0x224359803302aa 0x44012801300a6 0xcc0aa8657005a) (w 0x4c01283d71152 0x43c0604033805a 0x13541d18b1f074a 0xcc016801302a6)) (q (w 0x3a9c0994053804a 0x16bc33e800117ca 0xcc04486b30026 0x222202ac0530022) (w 0x1acc02a88850afe 0xb400880330112 0x4e42d786568067 0x4e00980530066)))) (q (q (q (w 0x296402b80050f79 0xa0469240338022 0x208407d889f0682 0x1eec0238897111a) (w 0x86412e87590d6a 0x44012808900b2 0x10c0098099005a 0xbcc0c1854e808f)) (q (w 0x2a2417886eb06e2 0x2cb406880330a1a 0x26ac01d8063002e 0xc5441087db0ffa) (w 0x33444a883f112e 0x90412e86b30ee6 0x4401284270112 0x11c01681550132))) (q (q (w 0xce15580130086 0x332c25782371a49 0x35c00880890eb2 0x4444b888d1112) (w 0x2640198025005a 0x222201dc0130086 0xec023c88d078e 0xcc00980250022)) (q (w 0x554023403b8086 0x9401680110076 0x50400980430066 0x4f4016403b8022) (w 0xe7c64b40438076 0x26c429283fd098a 0x121a023c3d7047a 0x14e442888d013a))))))) (q (q (q (q (q (q (w 0xec02380110086 0x109c012802d0026 0x14a012c0110282 0x9409c81550066) (w 0x4e01680110026 0x132012c177094d 0x64c11c845d02ca 0x13e4446402d86de)) (q (w 0xb345cb8ebe8067 0xfc46df81448077 0x10e12087a10c02 0x2023c4e91a09) (w 0x744000404d8462 0x156041800080a7 0x255a02ec1890001 0x7e40ed406783f2))) (q (q (w 0x1be0e7800080d7 0x2039c22b0001 0x7e40464079841e 0x21610680008107) (w 0x2046c22d0001 0x2b44000408f8416 0x2663de8000812b 0x2053c5a30001)) (q (w 0x328400040b187c6 0x2de61a8000816b 0x2060ccc70001 0x109400040c9994e) (w 0x3463c28000819b 0x2069c7750001 0x30b400040d79bce 0x38e708800081bb)))) (q (q (q (w 0x3a8a072ce570001 0x43400040e783f2 0x3de1f0800081eb 0x207dc47b0001) (w 0x120400040fd8c12 0x41660480008203 0x3a02085c4150001 0x2764000410d83f2)) (q (w 0x45e1958000821f 0x208dc1870001 0x1c5400041198232 0x49e1238000823f) (w 0x209ec49d0001 0x13fc00041498972 0x576199800082a3 0x20b2ce510001))) (q (q (w 0x7e40c6416989ea 0x60e2f2800082ff 0x20c3c55b0001 0x89c00041898fae) (w 0x64e12c8000831b 0x20cac3370001 0x1ec0004199845e 0x676150800080f7)) (q (w 0xde2000c0750001 0x14dc2fe407588be 0x1374024419f8a7a 0xeba024c35905ba) (w 0x192c13b83590662 0x6be1d683a68357 0x6f62108b9f0701 0x12d416480750ff9))))) (q (q (q (q (w 0x6fe66e83a680eb 0x4a019c033113d 0x230c15a41c18536 0x65403182ab0026) (w 0xac20cac01300a6 0x1c15a849f0806 0x14c2d2815d032a 0x16436d801303b2)) (q (w 0x30c24f8402832b 0x70e00982b50562 0x73e0098a890055 0x52407e835f0721) (w 0x1cc10980dd00ba 0x14c1cb848f1abe 0x6540e7801302ba 0x1540b3405d8022))) (q (q (w 0xd640ce826f0102 0x314009805302a2 0x4c1ac808103b2 0x3160e185a48103) (w 0x1f7c08e88bf11a1 0x214026808f0236 0x4ec15982cf01e2 0xaac27381c90216)) (q (w 0xffc1a1408f8026 0x10e41588a4b01fb 0x1a2208dc013011e 0x4641d58107093e) (w 0x44c0b1831100aa 0x46a08cc01300de 0x17408ec0590db6 0x12bc19d8dae8277)))) (q (q (q (w 0x24a42d4837d0b2a 0xed4021852b124e 0x2b3c08880e90486 0x4c12087a104a6) (w 0x2b0c02a81628087 0x2eb419d82f10756 0x94c4bc852b028a 0x3a6009806f036e)) (q (w 0x3a449485a906b5 0x249c17b893c81d3 0x222c2e4889e828b 0x8643b0814501d2) (w 0x10c2168899036e 0xaac0db805f09ce 0x52617b889e81d3 0x59e494839d1199))) (q (q (w 0x24d20cac8990292 0x4fc0ca4145828a 0x17c2738043085a 0xaa2021c0e9036e) (w 0x115a074c9030922 0x2e0c109807f0436 0x10b203fc51502fa 0x16a430b8aa10e92)) (q (w 0x4c022807f1252 0x8643dd878f1132 0x4a0cec25312f2 0x1040e241c38e92) (w 0x18c09981cb0152 0x8410d81e10422 0x14545d6825702fa 0x8643c7852b0ace)))))) (q (q (q (q (q (w 0x94c4bc80590db6 0x22640ca81670382 0x24d476085688043 0x10b409f802111aa) (w 0x17c273819d0386 0x4ec02182190ec2 0x52444a404380ba 0xac02e805f0277)) (q (w 0x17600980430c82 0x3b2000c1430001 0x101c217405d80ba 0x6dc0e1889f1042) (w 0x1904445802b00ba 0x139c00082190ec2 0x4a021c0130086 0xad4009405d8116))) (q (q (w 0x3a607489048117 0x4a09fc2510025 0x7540094143839a 0x14e02980128293) (w 0x4a09bc1370025 0x44c0094115822a 0x44608880128227 0x4a0b3c2ad0025)) (q (w 0xadc00941958562 0x70e1598012833b 0x4a0e6c1c10495 0x1bc00941c98392) (w 0x74653c801280df 0x4a0e9cacb0025 0x29c00941d59496 0x7160e081c4814f)))) (q (q (q (w 0x4a05ac0b50025 0x30400940b7816e 0x32606480128183 0x4a0ebccf10025) (w 0x258c00941db9b42 0x37606e801283bb 0x4a07ac0f50025 0x11fc00940f781ee)) (q (w 0x7961f6801283c3 0x4a0f4c3830025 0x31a400941ed8776 0x7ee241801283f3) (w 0x4a082c1050025 0xbfc00940cb8196 0x42e085801283ff 0x4a105c3970025))) (q (q (w 0x1ca40094107820e 0x45e08b8012841b 0x4a107cc110025 0x5b4009421184f2) (w 0x84e246801282db 0x4a10ac48f0025 0x704001415182a2 0x5760ae80128007)) (q (w 0x4a015c02b0025 0x5fc009416982d2 0x6260c4801282ff 0x4a0c6c18d0025) (w 0x55c00941938326 0x426084801282af 0x4a0e0cac30025 0x25407d401389b6))))) (q (q (q (q (w 0x2b41b88600812b 0x10c0e740ab8156 0x3dc058811e815b 0x3d608880f50426) (w 0x62409b81790421 0x227c2e48820842f 0x3d4544888b113a 0x10c10c876109ce)) (q (w 0x2b60218b41015a 0x56a046c08d0279 0x2d0402180ad1512 0x139a021c1410086) (w 0x2dd402c40ad8002 0x10e008804281eb 0xc1208fcac9023d 0x17ea09ec88b13da))) (q (q (w 0x56e1b8889f1b32 0x387210ecc8b0e01 0x1940698a410a66 0x58c694830d1916) (w 0x10c0dc806f0226 0x43e4bb810e81a7 0x10c0c680d3088a 0x44c0b180590db6)) (q (w 0x43a069c0f100de 0x34c10e80590db6 0x44c0b18043031a 0x70c02980f100de) (w 0x2b745cf82ee81a7 0x4f2087c0550842 0x58c087805180a2 0x8441f8817902ee)))) (q (q (q (w 0x34c544806f0086 0x4ba0bcc0530a62 0x43c004817701de 0x2ee2004ca89023e) (w 0x111456484eb0d02 0x23438040ef8246 0x4bc077837b046a 0x2a24445813d07e2)) (q (w 0x1d3410c87610222 0x44c0b180090112 0x14c4069806f02f2 0x223c0298043031a) (w 0xe7c1cc81868013 0x49c0dc850308a2 0x4fc0ee81d314ce 0x10c0c48b23018e))) (q (q (w 0x14c004816700de 0x34e0718160811b 0x24021808d000e 0x2a241f88050811b) (w 0x4dc07b811f14ce 0x1bc0048167011a 0x372004c04300a6 0x10c04580519916)) (q (w 0x41402140098012 0x2409c80ea811b 0x5400c40098086 0xf141cd8116802b) (w 0xba453b8c8b0bde 0x63428881bd05ca 0x10c004808d0c82 0x15940be80148033)))))))) (q (q (q (q (q (q (w 0x17bc2f68165075a 0x69453b8c8b1682 0x6340b1810f05d2 0x24021808d0c82) (w 0x6408981110072 0x2b4021801900a2 0x31c0e140158012 0x190405383e914ce)) (q (w 0x23400a80091682 0xbe4101807a8033 0x225444b88891082 0x3c408a811303e6) (w 0x2d04320888b0032 0x23400a80090086 0x260088009015a 0x59200ac13f015d))) (q (q (w 0x47200cc0550b32 0xbdc289404383da 0x3b4443d4047808e 0xe1416681f7050e) (w 0x7da028c145008e 0x3a40288c63008e 0x90c1da81b700be 0x57412087a10386)) (q (w 0x134223405183b2 0x70c12180510436 0x3a4004805f028a 0x1460ec815d036e) (w 0x1ee73685b90fe5 0x254a021c04300a1 0x5141438385008e 0xc3c4944047836e)))) (q (q (q (w 0x14622b807b11e6 0xb3c10d804d1132 0x1e3c02f8145008e 0x6dc07482190f76) (w 0xd5a023c1d902ba 0x1ee47989290b52 0xec2021c2ab0085 0x1fc03d408d829e)) (q (w 0x10e021808a80f7 0x640c9407f839e 0x24109844500e6 0x10c02981c902a2) (w 0x346401940198116 0xb6016814c8067 0x1fc10c87610086 0x10e15580190012))) (q (q (w 0x22c0db805301c1 0x2403f80190086 0x11c029811c8033 0x117413540438012) (w 0x2252023ca89150e 0x22341a385370062 0x15442ca8593150e 0x11c00b85a91512)) (q (w 0x1b6c0db813304ba 0x241298acf00b2 0x17c021801901e2 0x50444c889d00a6) (w 0x7a40b680b48063 0x10e0ec815d0b4a 0x17c08d807b1131 0x1e3c02280590db6))))) (q (q (q (q (w 0x10c12989790432 0x252022c0090062 0x1b6c10a820b12ee 0x64078804500b2) (w 0xca018c2ab0062 0x2402c86db011e 0x2222022c0530062 0x11e44a888d0fd2)) (q (w 0x16a03dcaa30191 0xb4c10d804d00a2 0x1d84010842d011a 0x8610c87bb0f1e) (w 0x24d446a8e4d0ad1 0x3c402f811b0042 0x8643b080590db6 0xc40ec807b008a))) (q (q (w 0x65200cc0090032 0xb2010c1d501fa 0x2410c8761039e 0x223c0a080190062) (w 0x1d6451d888c8033 0xa2016c88b0112 0x15f428c83630af6 0x36406d883f1132)) (q (w 0x4c4099803f111a 0x16436d888b005a 0x1e8425982190ec2 0x29c06440298482) (w 0x17400c402d80f6 0xcfc37f851e8063 0x116c22a8267039a 0x52c3308b4b0bf6)))) (q (q (q (w 0x226444b8371113e 0xa444a83f901fe 0x2234320888b0966 0x1e841298acf070e) (w 0x240ec815d0482 0x645a080310032 0xfe74283388053 0x2401880290065)) (q (w 0x70a000c0190002 0x427340098486 0xb200cc1050003 0xaa444a402983b2) (w 0x13ac05b85a7036e 0x6464581cf00be 0x13b4032402d8002 0xb4000818d1916))) (q (q (w 0x40403240198032 0x63400c802d9916 0xea2000c0110002 0x14ac00cc1bf09ca) (w 0x3184095851a8063 0x72a019c3e70af6 0xea42288063019e 0x11cc20e8475060e)) (q (w 0x420781c1041a 0x11604581890372 0xea4096841d094d 0x6e41e884730622) (w 0x116000804500aa 0x14626985070951 0x16e07d80b101ad 0xfc4000805102b5)))))) (q (q (q (q (q (w 0x14c53382410f42 0x11602280a70116 0x1461b3832905dd 0x142012c4cf0049) (w 0x2a2410b8e0b00aa 0xe4040808b0a62 0x85a012c001004a 0x6140ce403980de)) (q (w 0x14c401c808a80a3 0x16a01cc04503da 0xe40e4805b8426 0x1145448291008a) (w 0xe40028a6700a2 0x16022802503da 0xf5c03281b30331 0x70c09f810b088a))) (q (q (w 0xd12012c0010392 0x2e6417a8be1060e 0xc4402b403987ae 0x6e4012818900aa) (w 0x70a012c00503da 0xc6405e4015802a 0x2c8c222812708a2 0xdd40e1813f018e)) (q (w 0x62400a8b990372 0x1bc0e4800103da 0x11607e81c2802b 0x1c02280d30385) (w 0x7240f68025002a 0x96209888c802b 0x1161678c8516d9 0x23cc47e82f711e9)))) (q (q (q (w 0x222c1fc815a80a3 0x19612087a100bf 0x10b402280630825 0x1114000826900e6) (w 0x14403281c3027e 0x7240db818901da 0x19600281ed002a 0xc444458d25005d)) (q (w 0x19402a805705e2 0x140f680890e9a 0x2ebc0138a76805f 0x1e404280c10bde) (w 0xf5c04886d900aa 0x400281ed005e 0xf1a013c0150392 0x114066804d0212))) (q (q (w 0x3b40288027007e 0x7b40db80150312 0x24c1e3402f800a 0x104c0f58820808b) (w 0x9c0178063014a 0x540c480ed00a2 0x1400081ed036e 0x14412087a100be)) (q (w 0x7b40db801501da 0x21c1f5402f800a 0x322c10e8155187e 0x6a45b6405781d6) (w 0xba02fcc3f0e02 0x5403781c900ae 0xbe00081ed004e 0x23da02bc1d1059d))))) (q (q (q (q (w 0xd40b0405180a2 0x19600381c3006b 0xfc032804d0089 0xfe0f681b700a2) (w 0x17c03180251041 0xfc0758c8b02a6 0x72400a8027005e 0x16000800503da)) (q (w 0x22a00ac59901c9 0x960c98005800a 0x9402d8a890521 0x2222002c1c9000a) (w 0x225c410889f17d6 0x22a012c88d0126 0xbb40834005800a 0x14c26986890232))) (q (q (w 0x225c09d8898804f 0x140008027005f 0x11da013c053036e 0x14c52c8d0f089a) (w 0x18cc0dc897700de 0x3c40008343015e 0x22435980050392 0xba013c02700a6)) (q (w 0x9e01381b700a6 0xae201fc05514c5 0xc1c57780850f46 0xe436c85850122) (w 0x6e401f81890226 0x14c000802707ae 0x345d44027800a 0xbc2698689020e)))) (q (q (q (w 0x18c645805e8073 0x11604486b30266 0x401c81b9017e 0x140e481b701e2) (w 0x225a026c053004e 0x94c567804d008e 0x9e0db8053004e 0x1482023c1d90189)) (q (w 0x60c2f381b9079a 0x37424f804702ba 0x76400085a503fe 0x134c2018194808f) (w 0x1401381130002 0x227c1398898809b 0x7140f1889d112e 0x2ac00b8039007a))) (q (w 0x3c4000813304ba 0x9043d080890d66 0x140268027008e 0x5c0c68044802f) (w 0x140788047009a 0x17804e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15436873774),(1,1918691085939694977030),(2,9150620988540126085152),(4,1261619),(6,14564114547),(7,98967590600851),(8,183),(9,1139543212648317067),(10,579421832480444702469806678062),(11,74961887304769296895688736),(12,7261726632733512488302100442046562),(13,7600495455916540559382),(14,41875550200192758350246065410419646496),(16,76473413581723055791882355),(17,15033663521),(18,104581381609644595720339638),(19,74961887138130063369027616),(20,8671005662418377269294),(21,2072790),(22,136905372303406),(23,76171182126845787447910442),(24,59488064575352934304170806822050816103),(25,2121187849671884063057122324511802132181349171503533654039),(26,819753550284472435),(27,136904298848413),(29,9298275959188884815901),(31,968388282986586158),(32,58830448975883),(33,72544220182520375234420782),(36,9298240006267967594703),(37,586846450401634976841080094856),(39,517972787999858726),(41,15771983918),(43,12148146330),(44,432),(46,2072825),(48,130302598029450),(51,770194710715220015),(52,43433863675930),(53,1053936882281431087),(58,2575983816764925589766626769404852354280603680),(59,106394327572170572739772448),(62,132503232192683),(65,927820147581829167),(68,428),(69,1392794),(72,623996742093032377857737351310),(73,15100985501),(75,2535588434585428005269529453412370),(76,8486322022506594091054),(77,117659958247450),(78,113261912653839),(79,871580820129416288927610495008),(81,435806883542358030672054009992),(85,111834272426507672301527059),(87,76473708756678420748140659),(93,13824811023),(101,128654807236655),(104,1085460978416599086),(111,74962293205220159091564751),(113,132503299317806),(115,1080963428250681391),(118,1966192),(121,34348054017427171135392283601465469089373557030993),(122,9596829722),(124,119848713805848),(129,2150183033501095941553142800908315),(134,1053939631060500527),(137,14698111123),(153,157232310468622),(154,100065960935456),(159,12148170899),(160,1490977),(161,15772000427),(163,554663031952743786334015193110),(164,15771984011),(165,9298167919527810760736),(168,1035941725963640878),(171,2072807),(172,166029410197518),(173,916151800548456154392152662098),(176,819754100241612915),(177,94018043199622),(179,12013887643),(180,11610775598),(181,1693419988130267224),(185,1693419988130267192),(189,194620672491619),(191,9335137997462036176943),(193,72846525437937515333238830),(197,1657386792527724592),(199,594277110627219172277757411350),(200,1657386792527921232),(205,1360118426701742121),(207,203417369485362),(211,1711436585663037500),(213,72846451641951274944553075),(214,1139547061005746291),(215,113813010628689),(220,1117019165787865203),(221,91282754637794183448182798),(225,1458330),(227,12987052816778924843040),(228,11611234350),(229,2147663886),(231,2072690),(232,12416622746),(235,120960977617053),(236,15436898419),(237,119860391919772),(238,14698496147),(240,981883686357368988),(242,101717040775283),(243,4237642504136466491770432380115204790121078818),(244,100067639115891),(246,15771844654),(248,1008923978100318286),(250,76171182131347187381174413),(251,53332488683552),(252,139104060088490),(253,1058466322848481437),(255,129758144512046),(263,132506923581613),(268,413),(288,420),(292,416),(297,424),(302,2147696662),(305,1117016416539033757),(314,117659958247438),(317,1116992775227048104),(318,130304208887976),(321,104580385413383375624757335),(322,299611715936415142285970522137),(324,12214747159),(341,33),(343,2332729673507765141262236760932374),(358,53332220182560),(363,16174710961),(367,121510196109427),(369,113652235457531251960594505),(371,9298244509318174744777),(375,14228750536),(377,517972787932479526),(381,63779392733266),(388,1085494517682487497),(395,53332488618016),(403,8080218893171848118294),(422,2535600817008947181953231597821984),(423,9298217479472999424154),(426,43433863675926),(432,995415378242396298),(440,1053968768856645731),(455,1085497266461343889),(458,139104395567219),(476,121510599188622),(486,8892389116998886039767),(487,7933054828629254611086),(489,581898014790249665552722427926),(499,517964540790104090),(503,594278926635913260167079264398),(507,2332724719933924086383570313297926),(513,9335043393282626437235),(517,12013887648),(521,50029926785038),(528,132505379938511),(533,8523409193480704614602),(534,1277980),(537,8265069139324829958166),(544,544988887400054809),(545,1540279456911474710),(546,98967590625448),(560,9150666037726714495008),(566,544988887064903712),(570,123709890977992),(578,1013428127618662560),(585,1558296054712647754),(587,1558296054712582170),(589,12080996512),(594,123709756735633),(605,15053083657681976754216),(608,1058466322848104590),(625,139104396075184),(633,299616249814161661051059585053),(636,563003285842821152),(640,127005807083546),(647,132506990485703),(652,1841990940500246534),(660,1837523629186318408),(672,15503638551),(674,563003285641076761),(683,309519165997517732022256468002),(687,255045873156951779398740230154),(688,106394327572149129712468000),(695,932356183070220359),(696,15053106169082507141192),(697,76171182131347190535807123),(708,1117020816129196200),(732,114852565094406983399596124),(743,563003285641101341),(744,309521584070576447957808676896),(746,1135039612953878697),(773,100067639132328),(795,2028471242300489109506482273075206),(811,10470162465),(848,8486466158039661658246),(854,1012671526458540489583735668770),(857,3514655),(866,30225248653401504820248600),(870,6493907013966452818001),(877,3547423),(879,3187043),(880,10552501466253691838492),(890,3481903),(903,14020088512500852293692),(907,1504245711217672239),(909,36574286124867380379582496),(924,3514703),(926,123709823770769),(928,1892466),(934,3514711),(935,24),(940,3514715),(943,130307833077937),(950,117270416639030957860732957),(952,15033565217),(953,3449191),(971,563003285842886688),(976,3449203),(983,1117015867520680026),(1013,123155772473377),(1080,8855473062466562695215),(1189,1360149213027319825),(1196,1058459725644046478),(1198,3449209),(1212,3481959),(1215,544999334170386520),(1217,1058466873409683663),(1224,136900540366993),(1235,963856088674541596),(1237,1288055334098911249),(1239,1139543212648317130),(1242,3514721),(1264,3449175),(1267,100062068416537),(1270,1117015867252981849),(1305,1008926173768187931),(1315,1135030266030686301),(1336,968387732895285383),(1345,563016481593065532),(1348,1761394),(1352,13651153631026661179442),(1361,129207784136843),(1367,1139543212648317098),(1368,1914056233065988110),(1386,3416427),(1391,968388282986668167),(1399,1085491220020134095),(1429,100065222189071),(1431,1288077324331466777),(1440,2039922),(1445,13356005721448725102666),(1455,12765709902292852490266),(1459,1058470171944542378),(1460,1139539913509298381),(1479,96768365953161),(1480,1049453076279795854),(1517,1540297598853333017),(1518,129207784546474),(1522,113259361722383),(1532,1288079527045734425),(1533,15503638648),(1535,1441849),(1547,16711590064),(1554,9298240006267967471818),(1594,1116978476005138460),(1595,139104060350645),(1599,1117012560865607769),(1601,13872496542763753201720),(1617,128657693171867),(1622,12349317265),(1648,16711549097),(1681,113261911859215),(1682,14362787863),(1693,76171181775491893016797263),(1718,981870491076845706),(1732,37783396492986990186438681),(1740,1116992771535577203),(1746,136353804632153),(1749,86447494243329625943932975),(1771,1085495067438088337),(1808,132506722099345),(1809,16711590048),(1868,1139544862251368629),(1889,9298086840441269624910),(1895,136900540342417),(1905,16174522513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4841cf8d6d08a1 0xf3406f809905be 0x60c0dc8485007e 0x2f740ff804307ae) (w 0x5440ec80010b4a 0x54400a80988073 0x14078803901ea 0x8200ac017004e)) (q (w 0x54014802702d2 0x940004021802e 0x5401480890eb2 0x272000c021002e) (w 0x3c4099806301a2 0x5400080890d66 0x1409a8005004e 0xb401740018556))) (q (q (w 0x40db81c900ba 0x45a0808b03da 0x4320809a800b 0x22a000c00501e2) (w 0xaac0004005836e 0x129c44640018022 0x2a4425783f107f2 0x226444b889f0b72)) (q (w 0x9043dd87a1113a 0x55c0e182430432 0x14c000864b1116 0x5604580010e82) (w 0x175422280e30385 0x72400a800102ae 0x131c2e8401580a6 0x227c41089ed111e)))) (q (q (q (w 0x540454017913a 0x3c42808000802b 0x432682ab002a 0x31fa000c0010c7e) (w 0xc5c1668c75096e 0x14a43568172802b 0xef41e1821f0bae 0xbbc44c889d0832)) (q (w 0x18c1838159040a 0x541d683a70742 0x8ec44782cf050e 0x65c01582ab029e) (w 0x94c37a82190f5a 0x412087a1033e 0x8403383ee8043 0x8601581b70002))) (q (q (w 0x88443885670fe1 0xe9c1d6818b0322 0x84076815500ce 0x77410c878f000e) (w 0x6c436640218002 0x223c03082cf002a 0x56155814f0476 0x94c37a8be50375)) (q (w 0x940aa8014804b 0x17040ee80210106 0x9f40f7806b0b36 0x6dc00081ad0b4e) (w 0x584320800b000e 0x70c015840b0486 0x1c3c25e888c802b 0x5840e14021913a))))) (q (q (q (q (w 0xa60a7849a804f 0x11043d787f709e5 0x10b444e8a470046 0x90c0cf888f0052) (w 0x8e12087a10386 0x70c01181550815 0x1da011c1d90ae6 0x26d409281290272)) (q (w 0x291c2b0402d8112 0x2244da802d0fd6 0x11c42ab81e6805b 0x25fc641856708d2) (w 0x57c3b686df02f6 0x8430b82c50bfa 0x1d3c2168dab113a 0xb4076840b02a6))) (q (q (w 0x70c12180b9033e 0x1eec3d0802303ea 0x904359878f0f5a 0x3c0cb80890432) (w 0x7642c681430ae6 0x1ac0b7827a8043 0x9c0058021021a 0x3b0a010c0150002)) (q (w 0x223c230803b1a76 0x92011c141085a 0x28a014c1b70052 0x20c0118155171e) (w 0x3c11d80070016 0xa40db80250286 0x400a8021004e 0x3e00a81b7005e)))) (q (q (q (w 0x28cc4d3845f01f1 0x4e40aa814704ba 0x222c76789911a4a 0x63c00e888e8043) (w 0x401b8d250ee2 0x12f4249401d9116 0x3494370818f07f2 0xcec00e8dab0cae)) (q (w 0x9c00380670d42 0x22435987590042 0x76402486411116 0x3c00a81b70002) (w 0x6a003c143088a 0x3494219835503e2 0x55409c86411116 0x111400380251322))) (q (q (w 0x3c0db80010286 0x22c0db8015005e 0x6b40f780ae800f 0x138c005806a801f) (w 0x70c1ca807d02c2 0x2e00380010116 0x78400ac1b50095 0x3b8c6eb83db071e)) (q (w 0x98c410401b8982 0x22341a68413111e 0x2274448858d069e 0x25a00ec89f1b32) (w 0x15942a685f1075a 0x2ffc0b940218b1a 0xbec1fb87168047 0x15b42a5854d0042)))))) (q (q (q (q (q (w 0x224441f81810046 0x8643d680890e72 0x7410488890152 0x22742e981cb0266) (w 0x224359889f1b32 0x2caa00ec2530dea 0x740318d230036 0x225416b808b036e)) (q (w 0x764107800b0002 0x17f200dc0070372 0xdcc31b40098012 0xc1328a83034e) (w 0x7c179401d8166 0x4cc020801d0302 0x1eec04486b30396 0xb8c12087a10bfa))) (q (q (w 0x8643d6825312f2 0x9942b88a82803b 0x2440018519111e 0x18c038806d1a46) (w 0x17f417180b3003a 0xdc444e8d99112e 0x224444a815b113e 0x1eb44bc87a1107e)) (q (w 0x6c10c82530482 0xe00580070002 0x6e30582d719c1 0x1874004401d841e) (w 0x1e8444881df0abe 0x146425d40098482 0x81c00f83230342 0x6a00fc2f3009e)))) (q (q (q (w 0x2ac020801f0012 0x194c2e981cb0266 0x224359889f107e 0x9043d082530dea) (w 0x2644b8371112a 0x348c59583db0061 0x7444b800900c6 0xc44a825312f2)) (q (w 0x1c0ec80010016 0x2b7c05d40038556 0x39c16882050142 0x6dc01582cf0436) (w 0x16cc14286c4800f 0x66c20d81e70b62 0x159c5488c8312fe 0x224441f889d1b32))) (q (q (w 0x20844f385448013 0x5540a787fd111e 0x1c44f80091c46 0x4fc4a581630fb6) (w 0x70c0db81490486 0x1e3c130808b03a2 0x1bd410c87bb0f5a 0x226412087a104a6)) (q (w 0x1e0008003112a 0x5d406582711d31 0x24002802e8013 0x160018001000e) (w 0x812003cab104a5 0x6dc167823f1656 0x94c37a808b03a2 0x6e10d80568017))))) (q (q (q (q (w 0x2a00ec23f182d 0xc00080050036 0xf6c5c885888007 0x1f6c0318e21003a) (w 0x222435989ab0266 0x3c400080690112 0xe3a002c1710006 0x388477183db002a)) (q (w 0x182c16b88890fb6 0x1a44d5813300c6 0x764107800301e2 0x404486b3000a) (w 0x12bc39e888e800b 0x309419d849716be 0x1f6c0248959111a 0x4cc031889f1112))) (q (q (w 0x1a435987591356 0xc07881d90112 0x1a002c001000a 0x108428783a900c6) (w 0xd84218821b05de 0x1a14271849f06ee 0x4c4d781b70d12 0x7640008aaf0b76)) (q (w 0x169465681da800f 0x29c40b1400b83ca 0x2a8c089835916ce 0x5663b81ac8027) (w 0x169c2cd81af0321 0x22740058567002a 0xac3208013079e 0xc0038899112a)))) (q (q (q (w 0x1f6c03181d916d2 0x1acc3c789ab0266 0x1a404482191112 0xc002800101e2) (w 0x1d7c1d380ba800b 0x100c01a81f91946 0x5fc061816702c2 0x1904007400780c6)) (q (w 0xac003800903d2 0x402c86db0266 0x1e002800301e2 0x62c19d856f0aa9) (w 0x16a45a5820103fa 0x8643c78899005e 0x92456a82410ee6 0x18c44b889506e2))) (q (q (w 0xf6c00c4009913e 0x222403180070012 0x26ac03481330fb6 0x1b6c3b98371112a) (w 0x1407880590482 0x55c001c0010006 0x1e1aa8000800b 0xc444864b1a4a)) (q (w 0x2e0d1816a8013 0x2244da809f17f5 0x11540818492801f 0xfe419283bd07ce) (w 0x223427c84b50f2e 0x1d641c38891001e 0x24325888b0112 0x1634002889f0006))))))) (q (q (q (q (w 0xfc45ed889c801f 0x10ac4c1863f0ffa 0x3c447828306b2 0x222c04487590e9a) (w 0x227c00180090c96 0x1504193400f800a 0x192c445863f113a 0xef40194013911e)) (q (w 0x52c25a83f9055e 0x223c009888d09f2 0xe1c448883f0a8e 0x226404487590d66) (w 0x225c44f864b1116 0x129459582748027 0x1d6400780130506 0x227c00088990112))) (q (q (w 0x24325888b000a 0x1b12007c00d0006 0xb144ae871b0016 0x3543b284c7058e) (w 0xf4c04f8821002e 0x22746cc89ed03f6 0x20fc1ac863f0612 0x192c445889f1122)) (q (w 0x1d4446400b911e 0x20fc2a3888f0016 0x192c4458387113e 0x36243fe400b8b1a) (w 0x6ac44e8821111a 0x227c005863f0126 0x71a005c64b1116 0x223c4f6846d01e6)))) (q (q (q (w 0x4e6cc889d1116 0xb9c57784750505 0x1d843d687590026 0x2c31f82190112) (w 0x192c445800f0ba6 0x14006889f0012 0xaac00880030a8e 0x1a002cb410007)) (q (w 0x73a003c0030512 0x4400340098006 0x222a003c0111112 0x75c54483f117b6) (w 0x1e5c2578821111a 0x278423781f70b9e 0xee4252400b8482 0x22340318b2b094e))) (q (q (w 0x2fe40e583f101e2 0x34946d28443165e 0x24c4108a891116 0x2784359800b111e) (w 0x227444f82410112 0x1c00480050ffa 0x50400880030002 0x22)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h27 h31 h55 h59 h61 h76 h79 h94 h95 h96 h97 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3926 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1141,Z2086,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z342,Z4032,Z342,Z342⟩,Z1381,(R Z2271 u76 76),Z3220⟩,⟨⟨(R u15 Z632 15),Z4134,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1768,(R u63 Z2399 63),Z3559⟩,⟨Z936,(R u98 Z1944 98),Z2690,Z3805⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3944 u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,(R u34 Z2128 34),Z2990⟩,⟨⟨Z399,Z4053,Z399,Z399⟩,Z1455,Z2320,Z3318⟩,⟨⟨Z701,Z4153,Z701,Z701⟩,(R u34 Z1801 34),(R (R Z2482 u111 111) u128 128),Z3639⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R (R Z2750 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3984 u27 27),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1231,(R Z2191 u59 59),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1509,Z2342,Z3397⟩,⟨(R u15 Z782 15),Z1866,(R u98 (R u82 Z2583 82) 98),Z3704⟩,⟨Z1038,Z2027,Z2787,Z3877⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4013,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1288,Z2231,(R Z3096 u59 59)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4118,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u34 (R Z1729 u2 2) 34),Z2367,Z3491⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1900 u97 97),(R u123 Z2640 123),Z3758⟩,⟨(R u18 Z1077 18),Z2054,(R Z2884 u55 55),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3931 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1155 u31 31) u55 55),Z2096,Z2947⟩,⟨⟨(R Z350 u79 79),(R Z4038 u27 27),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1410,(R Z2275 u76 76),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z650,Z4138,Z650,Z650⟩,Z1778,Z2446,Z3589⟩,⟨Z949,Z1959,Z2697,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1212,(R u98 Z2151 98),Z2998⟩,⟨⟨(R u1 Z417 1),Z4058,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3325⟩,⟨⟨(R Z722 u94 94),Z4157,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u34 Z1813 34),Z2488,Z3651⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z2755,Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3994,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1254,Z2198,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z460,Z4106,Z460,Z460⟩,(R Z1521 u32 32),Z2348,Z3424⟩,⟨Z790,Z1874,Z2597,Z3719⟩,⟨Z1051,Z2031,Z2794,Z3883⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4018,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u18 Z1299 18),Z2239,(R u123 Z3106 123)⟩,⟨⟨Z573,Z4122,Z573,Z573⟩,(R u98 Z1739 98),Z2371,Z3500⟩,⟨(R u18 Z894 18),(R u34 Z1906 34),Z2653,Z3763⟩,⟨(R u18 Z1089 18),Z2058,Z2904,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3935 u76 76),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1176 u95 95),Z2109,Z2958⟩,⟨⟨Z374,(R Z4042 u27 27),Z374,Z374⟩,(R u96 Z1425 96),Z2285,(R u63 Z3265 63)⟩,⟨⟨Z654,Z4144,Z654,Z654⟩,Z1790,Z2457,Z3601⟩,⟨Z965,(R Z1979 u55 55),(R (R Z2721 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨Z158,Z3956,Z158,Z158⟩,(R u96 Z1216 96),(R u98 Z2160 98),Z3007⟩,⟨⟨(R u1 Z424 1),Z4062,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2330,Z3335⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z4161,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,(R u98 Z1836 98),(R Z2537 u97 97),Z3670⟩,⟨(R u82 Z1010 82),Z2015,Z2767,Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3998,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1267,(R Z2218 u111 111),(R u123 Z3068 123)⟩,⟨⟨(R u15 Z513 15),Z4110,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2357,Z3460⟩,⟨Z818,Z1881,(R (R Z2616 u55 55) u59 59),Z3733⟩,⟨Z1064,Z2042,Z2805,Z3891⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4024,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u82 Z1323 82),Z2243,Z3177⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1746,Z2380,Z3538⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z2664,Z3784⟩,⟨(R u82 Z1114 82),Z2064,(R (R Z2910 u119 119) u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3939 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z2968⟩,⟨⟨Z382,(R Z4046 u27 27),Z382,Z382⟩,(R Z1444 u76 76),(R Z2302 u61 61),(R u63 Z3270 63)⟩,⟨⟨(R Z666 u79 79),Z4148,(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1795 u97 97),Z2472,Z3632⟩,⟨(R u18 Z971 18),Z1985,Z2733,Z3831⟩⟩,⟨⟨⟨Z194,Z3960,Z194,Z194⟩,(R u96 Z1223 96),Z2172,Z3015⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1499 u95 95) u125 125),Z2336,Z3363⟩,⟨⟨Z777,Z4165,Z777,Z777⟩,Z1850,(R u34 (R u18 Z2557 18) 34),Z3686⟩,⟨Z1025,Z2020,Z2779,Z3868⟩⟩,⟨⟨⟨Z249,Z4008,Z249,Z249⟩,Z1280,Z2227,(R Z3092 u59 59)⟩,⟨⟨(R u15 Z525 15),Z4114,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u34 (R u1 Z1666 1) 34),Z2362,Z3465⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,(R u123 Z2629 123),Z3739⟩,⟨Z1071,Z2046,(R Z2880 u55 55),Z3900⟩⟩,⟨⟨⟨Z330,Z4028,Z330,Z330⟩,Z1369,Z2255,(R Z3199 u61 61)⟩,⟨⟨(R u15 Z622 15),Z4130,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1763,(R u63 (R u15 Z2392 15) 63),Z3543⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z2673,Z3799⟩,⟨Z1129,Z2076,Z2932,(R Z3921 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3928 u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1151 u31 31) u55 55),Z2089,(R u123 Z2940 123)⟩,⟨⟨Z345,Z4033,Z345,Z345⟩,(R u123 Z1383 123),(R Z2272 u76 76),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z633 15),Z4135,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1769,(R u63 (R u15 Z2401 15) 63),Z3560⟩,⟨(R Z938 u27 27),(R u98 Z1948 98),Z2691,Z3806⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3945,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1198,(R u34 Z2134 34),Z2991⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,Z1464,(R (R Z2323 u111 111) u125 125),Z3319⟩,⟨⟨Z712,Z4154,Z712,Z712⟩,(R u34 Z1802 34),(R (R Z2484 u111 111) u128 128),Z3641⟩,⟨(R u18 Z985 18),(R Z2006 u111 111),(R Z2751 u125 125),Z3839⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3985,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1235,(R Z2193 u59 59),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4103,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1510,Z2343,Z3399⟩,⟨(R u15 Z784 15),Z1867,(R u98 (R u82 Z2586 82) 98),Z3706⟩,⟨Z1043,Z2028,Z2788,Z3880⟩⟩,⟨⟨⟨Z300,Z4014,Z300,Z300⟩,(R u18 Z1290 18),Z2233,(R u123 Z3100 123)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4119,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u98 Z1735 98),Z2368,Z3495⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u97 97),(R Z2643 u119 119),Z3759⟩,⟨(R u18 Z1081 18),Z2055,Z2897,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3932 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,Z2097,Z2948⟩,⟨⟨(R Z351 u79 79),(R Z4039 u27 27),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1414,Z2276,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z651,Z4139,Z651,Z651⟩,Z1779,Z2449,Z3591⟩,⟨Z950,Z1962,Z2699,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1213 96),(R u98 Z2152 98),Z3001⟩,⟨⟨(R u1 Z420 1),Z4059,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1473 u31 31) u61 61),(R Z2327 u125 125),Z3327⟩,⟨⟨(R u15 Z735 15),Z4158,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u98 Z1826 98),Z2499,Z3661⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z2756,Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3995,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1256 u27 27),(R u123 Z2199 123),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z492,Z4107,Z492,Z492⟩,(R Z1526 u32 32),Z2349,Z3434⟩,⟨Z792,Z1875,Z2598,Z3721⟩,⟨Z1053,Z2039,Z2799,Z3884⟩⟩,⟨⟨⟨Z310,Z4020,Z310,Z310⟩,(R u18 Z1303 18),Z2240,(R u123 Z3107 123)⟩,⟨⟨Z574,Z4123,Z574,Z574⟩,(R u98 Z1740 98),Z2374,Z3505⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),Z2654,Z3764⟩,⟨(R u18 Z1094 18),Z2059,(R (R Z2906 u119 119) u128 128),Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3936 u76 76),Z88,Z88⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),(R Z2963 u125 125)⟩,⟨⟨Z377,(R Z4043 u27 27),Z377,Z377⟩,(R u96 Z1427 96),(R Z2297 u61 61),(R u63 Z3266 63)⟩,⟨⟨Z663,Z4145,Z663,Z663⟩,Z1791,Z2458,Z3603⟩,⟨Z966,(R Z1982 u55 55),(R (R Z2722 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨Z159,Z3957,Z159,Z159⟩,(R u96 Z1217 96),(R u98 Z2161 98),Z3010⟩,⟨⟨(R u1 Z426 1),Z4063,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2331,Z3337⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z4162,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,(R u98 Z1837 98),(R Z2538 u97 97),Z3682⟩,⟨(R u82 Z1011 82),Z2016,Z2768,Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3999,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1268,Z2223,Z3071⟩,⟨⟨(R u15 Z517 15),Z4111,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2358,Z3462⟩,⟨(R u96 Z819 96),Z1882,(R (R Z2619 u55 55) u59 59),Z3735⟩,⟨Z1065,Z2043,Z2859,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4025,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u82 Z1328 82),Z2250,Z3193⟩,⟨⟨(R u15 Z619 15),Z4127,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1751,(R u63 Z2385 63),Z3539⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z2665,Z3787⟩,⟨(R u82 Z1115 82),Z2065,Z2912,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3941,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R u34 Z2119 34),Z2969⟩,⟨⟨Z387,(R Z4047 u27 27),Z387,Z387⟩,Z1447,Z2307,(R u63 Z3272 63)⟩,⟨⟨Z671,Z4149,Z671,Z671⟩,(R Z1796 u97 97),Z2474,Z3633⟩,⟨(R u18 Z972 18),Z1988,Z2736,Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3981,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1225 96),Z2174,Z3016⟩,⟨⟨(R u65 Z441 65),Z4085,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1506,Z2338,Z3384⟩,⟨⟨(R u15 Z778 15),Z4166,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1852,(R u34 (R u18 Z2560 18) 34),Z3688⟩,⟨Z1026,Z2021,Z2781,Z3873⟩⟩,⟨⟨⟨Z261,Z4009,Z261,Z261⟩,Z1282,Z2228,(R Z3093 u59 59)⟩,⟨⟨(R u15 Z530 15),Z4115,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u34 (R u1 Z1668 1) 34),Z2363,Z3467⟩,⟨(R u18 (R u1 Z836 1) 18),Z1893,Z2630,Z3741⟩,⟨Z1072,Z2047,(R Z2881 u55 55),(R Z3901 u27 27)⟩⟩,⟨⟨⟨Z332,Z4029,Z332,Z332⟩,Z1370,Z2257,(R Z3200 u61 61)⟩,⟨⟨Z628,Z4131,Z628,Z628⟩,Z1764,(R u63 Z2394 63),Z3545⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),Z2678,Z3800⟩,⟨Z1130,Z2077,(R (R Z2933 u59 59) u61 61),(R Z3922 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3929 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1153 u31 31) u55 55),Z2091,(R u123 Z2941 123)⟩,⟨⟨(R Z347 u79 79),(R Z4034 u27 27),(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1388 u95 95),(R Z2273 u76 76),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R u15 Z634 15),Z4136,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1770,(R u63 (R u15 Z2402 15) 63),Z3582⟩,⟨(R Z941 u27 27),(R u98 Z1950 98),Z2692,Z3808⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1208 u32 32),(R u98 Z2145 98),Z2992⟩,⟨⟨Z402,Z4055,Z402,Z402⟩,(R (R Z1469 u31 31) u61 61),(R Z2324 u111 111),Z3321⟩,⟨⟨(R Z718 u94 94),Z4155,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u34 Z1810 34),(R (R Z2485 u111 111) u128 128),Z3642⟩,⟨(R u82 Z997 82),(R Z2007 u119 119),(R (R Z2752 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3986,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,(R Z2195 u59 59),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1519,Z2344,Z3403⟩,⟨(R u15 Z786 15),Z1868,(R u98 (R u82 Z2587 82) 98),Z3716⟩,⟨Z1044,Z2029,Z2789,Z3881⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4016,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u18 Z1293 18),Z2235,(R u123 Z3101 123)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4120,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R u98 Z1736 98),Z2369,Z3496⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1903 u97 97),Z2647,Z3760⟩,⟨(R u18 Z1083 18),Z2056,Z2898,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3933 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1158,Z2102,(R u123 Z2953 123)⟩,⟨⟨(R Z352 u79 79),(R Z4040 u27 27),(R Z352 u79 79),(R Z352 u79 79)⟩,(R (R Z1415 u27 27) u32 32),Z2281,(R u63 Z3235 63)⟩,⟨⟨Z652,Z4140,Z652,Z652⟩,Z1781,Z2450,Z3594⟩,⟨Z960,Z1965,Z2700,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,(R u98 Z2154 98),Z3003⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1490,(R (R Z2328 u111 111) u125 125),Z3328⟩,⟨⟨(R (R u15 Z745 15) u31 31),Z4159,(R (R u15 Z745 15) u31 31),(R (R u15 Z745 15) u31 31)⟩,(R u98 Z1827 98),Z2511,Z3663⟩,⟨(R u82 Z1008 82),Z2011,Z2757,Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3996,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1259 u27 27),(R u123 Z2204 123),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4108,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,(R u96 Z1649 96),Z2354,Z3445⟩,⟨Z795,Z1877,Z2604,Z3722⟩,⟨Z1058,Z2040,Z2802,Z3885⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4022,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1306 18),Z2241,Z3111⟩,⟨⟨Z575,Z4124,Z575,Z575⟩,(R u98 Z1742 98),Z2375,Z3524⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z2655,Z3765⟩,⟨(R u82 Z1103 82),Z2060,(R (R Z2907 u119 119) u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3937 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2114 u97 97),Z2965⟩,⟨⟨Z378,(R Z4044 u27 27),Z378,Z378⟩,(R u96 Z1433 96),(R Z2299 u61 61),(R u63 Z3267 63)⟩,⟨⟨Z664,Z4146,Z664,Z664⟩,(R Z1793 u97 97),Z2459,Z3613⟩,⟨Z967,(R Z1983 u55 55),(R (R Z2724 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3958,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1218,Z2166,Z3012⟩,⟨⟨Z429,Z4064,Z429,Z429⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2332,Z3339⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z4163,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,(R u98 Z1839 98),(R Z2539 u97 97),Z3683⟩,⟨(R u82 Z1012 82),Z2018,Z2776,Z3862⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4000,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1273,Z2224,Z3085⟩,⟨⟨(R u15 Z519 15),Z4112,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2359,Z3463⟩,⟨(R u96 Z823 96),Z1886,(R (R Z2620 u55 55) u59 59),Z3737⟩,⟨Z1069,Z2044,Z2871,Z3896⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4026,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u82 Z1329 82),Z2252,Z3194⟩,⟨⟨(R u15 Z620 15),Z4128,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1752,(R u63 Z2388 63),Z3540⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z2670,Z3789⟩,⟨(R u82 Z1121 82),Z2067,Z2920,(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3942,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1185,(R u34 Z2122 34),Z2972⟩,⟨⟨Z388,(R Z4048 u27 27),Z388,Z388⟩,Z1452,Z2309,(R Z3290 u32 32)⟩,⟨⟨Z689,Z4150,Z689,Z689⟩,Z1799,Z2476,Z3635⟩,⟨(R u18 Z974 18),Z1991,(R (R Z2747 u119 119) u125 125),Z3833⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3982,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1226 96),Z2179,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1507,Z2339,Z3385⟩,⟨⟨(R u15 Z779 15),Z4167,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1854,(R u34 (R u18 Z2561 18) 34),Z3697⟩,⟨Z1032,Z2025,Z2782,Z3874⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4010,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1283,Z2229,(R Z3094 u59 59)⟩,⟨⟨(R Z536 u27 27),Z4116,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u34 (R u1 Z1669 1) 34),Z2364,Z3488⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,(R u123 Z2634 123),Z3745⟩,⟨Z1074,Z2051,(R Z2882 u55 55),Z3902⟩⟩,⟨⟨⟨Z333,Z4030,Z333,Z333⟩,(R u123 Z1371 123),Z2261,(R Z3201 u61 61)⟩,⟨⟨(R u15 Z630 15),Z4132,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1765,(R u63 Z2396 63),Z3547⟩,⟨Z917,(R u98 Z1942 98),Z2679,Z3801⟩,⟨Z1132,Z2080,(R (R Z2934 u59 59) u61 61),(R (R Z3923 u27 27) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3930 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1154 u31 31) u55 55),Z2094,(R u123 Z2942 123)⟩,⟨⟨(R Z348 u79 79),(R Z4036 u27 27),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1394,(R Z2274 u76 76),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z643,Z4137,Z643,Z643⟩,Z1777,Z2435,Z3587⟩,⟨Z948,Z1958,Z2695,Z3809⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1210 96),(R u98 Z2148 98),Z2997⟩,⟨⟨Z404,Z4056,Z404,Z404⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3323⟩,⟨⟨Z719,Z4156,Z719,Z719⟩,(R u34 Z1811 34),(R (R Z2486 u111 111) u128 128),Z3644⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),Z2753,Z3847⟩⟩,⟨⟨⟨Z218,Z3993,Z218,Z218⟩,Z1245,(R Z2196 u59 59),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z452 65),Z4105,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1520,Z2345,Z3405⟩,⟨Z788,Z1872,Z2594,Z3718⟩,⟨Z1048,Z2030,Z2793,Z3882⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4017 u27 27),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u18 Z1297 18),Z2236,(R u123 Z3105 123)⟩,⟨⟨Z568,Z4121,Z568,Z568⟩,(R u98 Z1737 98),Z2370,Z3498⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,Z2652,Z3762⟩,⟨(R u18 Z1087 18),Z2057,Z2901,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3934 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,Z2103,(R u123 Z2954 123)⟩,⟨⟨Z353,(R Z4041 u27 27),Z353,Z353⟩,(R u96 Z1421 96),Z2283,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z653,Z4142,Z653,Z653⟩,Z1789,Z2456,Z3596⟩,⟨Z961,Z1971,Z2710,Z3826⟩⟩,⟨⟨⟨Z139,Z3955,Z139,Z139⟩,Z1215,(R u98 Z2157 98),Z3004⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1494 u94 94) u95 95),Z2329,Z3331⟩,⟨⟨(R u15 Z746 15),Z4160,(R u15 Z746 15),(R u15 Z746 15)⟩,(R u98 Z1828 98),Z2525,Z3665⟩,⟨(R u82 Z1009 82),Z2013,Z2762,Z3859⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3997,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1262,(R u123 Z2210 123),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2356,Z3451⟩,⟨(R u96 Z817 96),Z1880,(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨Z1063,Z2041,Z2804,Z3886⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4023,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1316 82),Z2242,(R Z3123 u128 128)⟩,⟨⟨Z590,Z4125,Z590,Z590⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2377,Z3536⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z2656,Z3773⟩,⟨(R u82 Z1109 82),Z2063,(R (R Z2909 u119 119) u128 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3938 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2115 u97 97),Z2966⟩,⟨⟨Z381,(R Z4045 u27 27),Z381,Z381⟩,(R u96 Z1438 96),(R Z2300 u61 61),(R u63 Z3269 63)⟩,⟨⟨(R Z665 u79 79),Z4147,(R Z665 u79 79),(R Z665 u79 79)⟩,(R Z1794 u97 97),Z2460,Z3620⟩,⟨Z970,(R Z1984 u55 55),(R (R Z2726 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3959,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u96 Z1222 96),Z2170,Z3013⟩,⟨⟨(R u65 Z437 65),Z4081,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1498 u94 94) u125 125),Z2333,Z3341⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4164,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,(R u98 Z1840 98),(R u34 (R u18 Z2551 18) 34),Z3684⟩,⟨Z1023,Z2019,Z2778,Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1274,Z2226,Z3086⟩,⟨⟨Z521,Z4113,Z521,Z521⟩,(R u34 (R u1 Z1663 1) 34),Z2361,Z3464⟩,⟨(R (R Z825 u76 76) u79 79),Z1887,(R u123 Z2628 123),Z3738⟩,⟨Z1070,Z2045,Z2878,Z3899⟩⟩,⟨⟨⟨Z323,Z4027,Z323,Z323⟩,(R Z1337 u94 94),Z2254,(R Z3198 u61 61)⟩,⟨⟨(R u15 Z621 15),Z4129,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1754,(R u63 Z2390 63),Z3542⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z2671,Z3794⟩,⟨(R Z1126 u94 94),Z2070,Z2922,(R Z3920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3943,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1186,(R u34 Z2125 34),Z2978⟩,⟨⟨Z396,(R Z4049 u27 27),Z396,Z396⟩,Z1453,Z2311,Z3317⟩,⟨⟨Z692,Z4152,Z692,Z692⟩,(R u34 Z1800 34),Z2479,Z3637⟩,⟨(R u18 Z981 18),Z1997,(R (R Z2748 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3983 u27 27),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1228 96),Z2185,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1508,Z2341,Z3395⟩,⟨(R u15 Z781 15),Z1860,(R u98 (R u82 Z2577 82) 98),Z3703⟩,⟨Z1037,Z2026,Z2783,Z3875⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4012,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1285,Z2230,(R Z3095 u59 59)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4117,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u34 Z1719 34),Z2365,Z3489⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,(R u123 Z2635 123),Z3756⟩,⟨Z1076,Z2052,(R Z2883 u55 55),Z3906⟩⟩,⟨⟨⟨Z336,Z4031,Z336,Z336⟩,(R u123 Z1376 123),Z2266,(R Z3202 u61 61)⟩,⟨⟨(R u15 Z631 15),Z4133,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1766,(R u63 (R u15 Z2398 15) 63),Z3553⟩,⟨Z924,(R u98 Z1943 98),Z2680,Z3803⟩,⟨Z1135,Z2083,(R (R Z2935 u59 59) u61 61),(R Z3924 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
