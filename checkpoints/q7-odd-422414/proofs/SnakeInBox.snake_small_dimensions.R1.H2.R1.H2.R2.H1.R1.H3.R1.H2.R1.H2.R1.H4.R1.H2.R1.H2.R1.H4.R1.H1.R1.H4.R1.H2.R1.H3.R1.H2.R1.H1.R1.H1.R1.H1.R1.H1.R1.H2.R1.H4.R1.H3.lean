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
private def s2546101 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16912769148) (lf 90119) (lf 90119)) (lf 96768768688294) (lf 14832836821) (lf 139104664527069)) (node (node (lf 927820697673220230) (lf 119861129461846) (lf 927820697673220230) (lf 927820697673220230)) (lf 31339772813337) (lf 53332555767837) (lf 3473719)) (node (lf 837755303000948874) (lf 118211393167559) (lf 1908841) (lf 3359083)) (node (lf 8486322021408760414342) (lf 44535523139599) (lf 64329148555347) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (lf 132503030849705) (lf 14430134423) (lf 3227907)) (node (node (lf 14161191059) (lf 133055537627226) (lf 14161191059) (lf 14161191059)) (lf 172627285393434) (lf 6376087631) (lf 3260741)) (node (lf 1288081172622131214) (lf 14027399367) (lf 9150634525732254580904) (lf 3424627)) (node (lf 15637749897) (lf 53331750412365) (lf 68727597867123) (lf 15704342552))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 32439284424723) (lf 136903762043081) (lf 3375385)) (node (node (lf 3691175955) (lf 16108003440) (lf 3691175955) (lf 3691175955)) (lf 2072757) (lf 106993846205060452603936802) (lf 3277139)) (node (lf 417827) (lf 99739700883462732043010058) (lf 62129722712109) (lf 3219847)) (node (lf 102816082649227) (lf 132505178546321) (lf 2039991) (lf 126454307012636))) (node (node (node (lf 5301739535) (lf 15435874371) (lf 5301739535) (lf 5301739535)) (lf 1482805) (lf 121510733439131) (lf 3309863)) (node (node (lf 6107144219) (lf 133057014022256) (lf 6107144219) (lf 6107144219)) (lf 1745097) (lf 1892455) (lf 3440993)) (node (lf 1026919682631073954) (lf 7315497035) (lf 9298240007367613317292) (lf 9663963152)) (node (lf 1450157) (lf 120410819158163) (lf 70926621024313) (lf 14630469667)))) (node (node (node (node (lf 1335431) (lf 113261375242286) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 1761367) (lf 139104597410012)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 66524279136281) (lf 68725718556701) (lf 3309881)) (node (lf 10478164982626875817996) (lf 118211393151111) (lf 66527500755017) (lf 3539307)) (node (lf 7046766631) (lf 100948774286038799349235726) (lf 1666395641519816786) (lf 1335320))) (node (node (node (lf 11208417415) (lf 119858981978166) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 66526426882133) (lf 3350935)) (node (node (lf 14161436819) (lf 1876064) (lf 14161436819) (lf 14161436819)) (lf 12550824091) (lf 778319) (lf 3211591)) (node (lf 2214830097) (lf 14564335817) (lf 1630362445917470762) (lf 3277173)) (node (lf 58827026571307) (lf 62127843434513) (lf 68727597867061) (lf 16912449560))) (node (node (node (lf 11476787339) (lf 15369453626) (lf 11476787339) (lf 11476787339)) (lf 92484965266054652776169490) (lf 136354006204616) (lf 3522845)) (node (node (lf 5838659591) (lf 16644874360) (lf 5838659591) (lf 5838659591)) (lf 1135009372759752860) (lf 1053968771944571042) (lf 3424599)) (node (lf 1466531) (lf 129206509478091) (lf 68727060930605) (lf 3441021)) (node (lf 6862972516324592599178) (lf 50033618231379) (lf 1892567) (lf 136349911810076))) (node (node (node (lf 3154239495) (lf 16643981379) (lf 3154239495) (lf 3154239495)) (lf 1482931) (lf 990912328639266970) (lf 3359023)) (node (node (lf 6107127827) (lf 138554706460786) (lf 6107127827) (lf 6107127827)) (lf 1876181) (lf 1612345848116297798) (lf 3162467)) (node (lf 56628540153895) (lf 7315496973) (lf 13577380161132188991568) (lf 102264245534736)) (node (lf 1941677) (lf 1089988771796639890) (lf 13872528070710125068344) (lf 1876003)))) (node (node (node (node (lf 89070240874630) (lf 11677769774) (lf 89070240874630) (lf 89070240874630)) (lf 62125695688745) (lf 52232641470535) (lf 8658067569)) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 12416639145) (lf 139103053766861) (lf 3473723)) (node (lf 2214813719) (lf 5436416071) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 11879653543) (lf 114912858300615) (lf 16443662563) (lf 548888))) (node (node (node (lf 109960827576454) (lf 126456051843126) (lf 109960827576454) (lf 109960827576454)) (lf 16174686377) (lf 66526426882121) (lf 3514795)) (node (node (lf 1237015) (lf 16241279072) (lf 1237015) (lf 1237015)) (lf 1532077) (lf 53332287299617) (lf 3244363)) (node (lf 6509830161) (lf 15638012041) (lf 130307900137643) (lf 3375481)) (node (lf 58827026554891) (lf 53331750363153) (lf 139104664576213) (lf 100066027552796))) (node (node (node (lf 13624500363) (lf 133053390143546) (lf 13624500363) (lf 13624500363)) (lf 133603213615283) (lf 51133398212635) (lf 3473695)) (node (node (lf 117659959222406) (lf 131956831289446) (lf 117659959222406) (lf 117659959222406)) (lf 12349472928) (lf 827491) (lf 3359067)) (node (lf 1384611) (lf 129206509461643) (lf 132507057873101) (lf 3383707)) (node (lf 1417261) (lf 63228026216531) (lf 2039929) (lf 12214255651))) (node (node (node (lf 96216999387275) (lf 13825253454) (lf 96216999387275) (lf 96216999387275)) (lf 31339772698647) (lf 120410617757850) (lf 3506479)) (node (lf 85232590957988797898440714) (lf 43435608825863) (lf 128108608643239) (lf 3424615)) (node (lf 56628540137479) (lf 13758980237) (lf 132507057856721) (lf 119856431841296)) (node (lf 26941189316623) (lf 7852433491) (lf 1121530463204868280) (lf 15704809578)))) (node (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (lf 11879702701) (lf 12617996333166656798742) (lf 8657969249)) (node (node (lf 3422773267) (lf 15369715802) (lf 3422773267) (lf 3422773267)) (lf 1116994424628740264) (lf 6510338135) (lf 3547567)) (node (lf 1288047087359016974) (lf 7047094345) (lf 132506789404841) (lf 3482023)) (node (lf 12416589993) (lf 114363102478478) (lf 16309182643) (lf 786456))) (node (node (node (lf 1812062219) (lf 136351656640566) (lf 1812062219) (lf 1812062219)) (lf 32439284441139) (lf 66526963769417) (lf 3211535)) (node (node (lf 3691192343) (lf 15436914790) (lf 3691192343) (lf 3691192343)) (lf 16980074677) (lf 106390194929471084095471648) (lf 3457359)) (node (lf 10805813393) (lf 58829979623499) (lf 129207784521898) (lf 3473785)) (node (lf 90068884532266470469812234) (lf 132505178595529) (lf 9298276040562678857908) (lf 119857237147676))) (node (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 3195173)) (node (node (lf 1269787) (lf 131957099724906) (lf 1269787) (lf 1269787)) (lf 811075) (lf 1876195) (lf 3342685)) (node (lf 1876137) (lf 1053962173263995018) (lf 139104396091597) (lf 3506559)) (node (lf 7315234829) (lf 102157552558725185994768402) (lf 66528306077785) (lf 13825064995))) (node (node (node (lf 113811198713999) (lf 131955220676686) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501730326) (lf 68725987057755) (lf 3309875)) (node (lf 120407060603019) (lf 56630151012359) (lf 15504007367) (lf 3178857)) (node (lf 127005338443943) (lf 15906611405) (lf 132506990739632) (lf 126453501706256)) (node (lf 1360113478899384334) (lf 6241820693) (lf 1711438235534524524) (lf 16241680498))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 100067235512366) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768688270) (lf 16443449557) (lf 16980549869)) (node (node (lf 1187857) (lf 14362083414) (lf 1187857) (lf 1187857)) (lf 66524279136309) (lf 68725987057741) (lf 3506487)) (node (lf 981870491076804746) (lf 127007486189767) (lf 66528037642343) (lf 3391851)) (node (lf 1384489) (lf 44535523106831) (lf 64329148555315) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (lf 11879702673) (lf 972895731106496662) (lf 3260675)) (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 172627285327898) (lf 778331) (lf 3293509)) (node (lf 1288081172219478030) (lf 14564270279) (lf 1925227) (lf 3473779)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 66528306159669) (lf 16107044888))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 63225878470707) (lf 119311374647496) (lf 3424537)) (node (node (lf 5838659603) (lf 16241279077) (lf 5838659603) (lf 5838659603)) (lf 1417373) (lf 106994141352965631956762658) (lf 3342675)) (node (lf 811043) (lf 99740291179273090748661770) (lf 68726792478797) (lf 3375485)) (node (lf 129205167055019) (lf 941365585509941392) (lf 1990887) (lf 128653330300956))) (node (node (node (lf 43433863553039) (lf 15704342595) (lf 43433863553039) (lf 43433863553039)) (lf 3825639475) (lf 121510733373595) (lf 3162411)) (node (node (lf 32437539397643) (lf 136355548954736) (lf 32437539397643) (lf 32437539397643)) (lf 1876169) (lf 57731273482311) (lf 3490145)) (node (lf 1368103) (lf 6241787981) (lf 1974385) (lf 10939924496)) (node (lf 11879686285) (lf 133605361377491) (lf 70926620893241) (lf 14631067738)))) (node (node (node (node (lf 1204363) (lf 117659421818926) (lf 1204363) (lf 1204363)) (lf 26941189365777) (lf 48934106587207) (lf 1056863)) (node (node (lf 7674566190327676371080) (lf 128657222615126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 66524279119897) (lf 105181121517887267174711324) (lf 3326265)) (node (lf 10805813403) (lf 127007486173319) (lf 66527500754985) (lf 3178861)) (node (lf 3825606697) (lf 12322848423588720623630) (lf 1666395641519816754) (lf 11677319192))) (node (node (node (lf 13356032135) (lf 12214599734) (lf 13356032135) (lf 13356032135)) (lf 16174686381) (lf 53332287348809) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 15435874400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550758555) (lf 53332555800657) (lf 3342663)) (node (lf 6509830173) (lf 15638077641) (lf 1630362445917274154) (lf 3309941)) (node (lf 58827831877675) (lf 62128917192781) (lf 112434676543674628493180980) (lf 10469269532))) (node (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (lf 92487031301390908245950482) (lf 1794139) (lf 3359007)) (node (node (lf 5838921751) (lf 16912449637) (lf 5838921751) (lf 5838921751)) (lf 1515697) (lf 1089997568963535010) (lf 3473751)) (node (lf 1859747) (lf 129207314784459) (lf 110016824868412175078228012) (lf 3506557)) (node (lf 8633913991695816810658) (lf 63227757764691) (lf 1892535) (lf 138548935098396))) (node (node (node (lf 5301723143) (lf 117661569302606) (lf 5301723143) (lf 5301723143)) (lf 1515701) (lf 120960977617050) (lf 3408175)) (node (node (lf 3959644171) (lf 138555109113976) (lf 3959644171) (lf 3959644171)) (lf 125358554317000) (lf 1612345848116297766) (lf 3309923)) (node (lf 30239724199943) (lf 14027432139) (lf 13577380161132188991536) (lf 9664225296)) (node (lf 15906218125) (lf 1744981) (lf 13872528070709319761976) (lf 15435874339)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 62125695688721) (lf 47834326425623) (lf 8658067553)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 16711622839) (lf 121510733389981) (lf 3506491)) (node (lf 2214813711) (lf 5973286983) (lf 108807751456828358694338600) (lf 3375473)) (node (lf 12416524455) (lf 114912858300559) (lf 16443662547) (lf 13825064984))) (node (node (node (lf 109962438189190) (lf 128655075131446) (lf 109962438189190) (lf 109962438189190)) (lf 132503030800529) (lf 66526426882073) (lf 3547567)) (node (node (lf 1677910035) (lf 16643981408) (lf 1677910035) (lf 1677910035)) (lf 1532061) (lf 106390194929471084095537232) (lf 3342667)) (node (lf 53328528777241) (lf 1663051) (lf 129758144512202) (lf 3408249)) (node (lf 58827831861259) (lf 62128917192721) (lf 139104933028053) (lf 102265050841116))) (node (node (node (lf 9887797121270329483274) (lf 136351925076026) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102816619585683) (lf 52232909905995) (lf 3490079)) (node (node (lf 48932092846103) (lf 133056342933606) (lf 48932092846103) (lf 48932092846103)) (lf 581699) (lf 860261) (lf 3391835)) (node (lf 1417379) (lf 129207314768011) (lf 132507057873069) (lf 3408255)) (node (lf 3288703019) (lf 50033618214931) (lf 70926621122665) (lf 12215148598))) (node (node (node (lf 113809185431691) (lf 15369617486) (lf 113809185431691) (lf 113809185431691)) (lf 30239992635415) (lf 1810525) (lf 3522863)) (node (lf 102814874558611) (lf 56630687899719) (lf 15638257863) (lf 3457383)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 132507057856689) (lf 9664462864)) (node (lf 25841409253391) (lf 6241853525) (lf 2072701) (lf 16107044899)))) (node (node (node (node (lf 4764852231) (lf 133052584837166) (lf 4764852231) (lf 4764852231)) (lf 132503030849709) (lf 12617996332616565440534) (lf 3162371)) (node (node (lf 5570256915) (lf 126458467762266) (lf 5570256915) (lf 5570256915)) (lf 1531963) (lf 6510338127) (lf 3178821)) (node (lf 10551960966120767406094) (lf 5436416009) (lf 136905372803273) (lf 3506545)) (node (lf 15637815465) (lf 114363102445710) (lf 133605898215603) (lf 827416))) (node (node (node (lf 2885804043) (lf 138550679928886) (lf 2885804043) (lf 2885804043)) (lf 63225610018867) (lf 53332287234073) (lf 3244303)) (node (node (lf 5838675991) (lf 15704342629) (lf 5838675991) (lf 5838675991)) (lf 16980074669) (lf 106390194929471083827036192) (lf 3490127)) (node (lf 10805805200) (lf 58829979639883) (lf 1941613) (lf 3506553)) (node (lf 102816082665643) (lf 114912858284177) (lf 2040051) (lf 10469769244))) (node (node (node (lf 25839664226315) (lf 14630469699) (lf 25839664226315) (lf 25839664226315)) (lf 8929061901273753084066) (lf 12765570287955624935450) (lf 3309861)) (node (node (lf 1946378259) (lf 133056611369066) (lf 1946378259) (lf 1946378259)) (lf 630857) (lf 1908965) (lf 3318163)) (node (lf 1482925) (lf 1679437) (lf 139104396091565) (lf 3539327)) (node (lf 11879686315) (lf 102158438020455122562727954) (lf 66528306077753) (lf 13825761358))) (node (node (node (lf 113811198697611) (lf 133054732320846) (lf 113811198697611) (lf 113811198697611)) (lf 1396146124410372118) (lf 53332555816989) (lf 3359031)) (node (lf 120409073885339) (lf 56630687883271) (lf 15504007335) (lf 3211625)) (node (lf 127005875364007) (lf 15906480269) (lf 132506990543024) (lf 128652524994576)) (node (lf 1360112928808026126) (lf 14564368595) (lf 1711438235534524508) (lf 16643981347))))) (node (node (node (node (node (lf 1138823) (lf 102266258800686) (lf 1138823) (lf 1138823)) (lf 96768768655502) (lf 16443482325) (lf 16980549853)) (node (node (lf 44532435656719) (lf 14362124374) (lf 44532435656719) (lf 44532435656719)) (lf 31339772715033) (lf 53332555702301) (lf 3522871)) (node (lf 1286173) (lf 113812943986823) (lf 62129454243913) (lf 3441003)) (node (lf 3288670247) (lf 43435743043599) (lf 64329148424243) (lf 10469212184))) (node (node (node (lf 11208351879) (lf 113261912113206) (lf 11208351879) (lf 11208351879)) (lf 16174686383) (lf 1777753) (lf 3293443)) (node (node (lf 12013756563) (lf 138553095848026) (lf 12013756563) (lf 12013756563)) (lf 1414162721943142426) (lf 6376054863) (lf 3342661)) (node (lf 1318945) (lf 15638012103) (lf 59930565173291) (lf 3539315)) (node (lf 1400875) (lf 62128917192783) (lf 68727329415221) (lf 16241279000))) (node (node (node (lf 13624254603) (lf 12483035194) (lf 13624254603) (lf 13624254603)) (lf 63225610002451) (lf 136354006221012) (lf 3490073)) (node (node (lf 47832446984211) (lf 16242221170) (lf 47832446984211) (lf 47832446984211)) (lf 2072749) (lf 106994141370980030466244642) (lf 3359063)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 68726792478765) (lf 3391869)) (node (lf 129204361715851) (lf 1080978823225868432) (lf 1990871) (lf 131951865233436))) (node (node (node (lf 3154239499) (lf 16107044931) (lf 3154239499) (lf 3154239499)) (lf 7852171315) (lf 120410684874907) (lf 3309867)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 1745101) (lf 57731273482279) (lf 3514795)) (node (lf 30239724216359) (lf 7315529805) (lf 62129722695761) (lf 95667175669776)) (node (lf 15906250925) (lf 120410953375891) (lf 13872528070710125199448) (lf 786467)))) (node (node (node (node (lf 1335435) (lf 119858445107246) (lf 1335435) (lf 1335435)) (lf 62125695688749) (lf 48934106587159) (lf 25636634718)) (node (node (lf 7674638247921714299016) (lf 131955757547606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11511025036863824265240) (lf 139103053766869) (lf 3391803)) (node (lf 10805813397) (lf 1035945575462789254) (lf 66528037642313) (lf 3244397)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 1666395641519685682) (lf 12214255640))) (node (node (node (lf 7305658333200028598407) (lf 12214640694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 66526963769431) (lf 3449251)) (node (node (lf 10182981059645553156114) (lf 15704342624) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816283967642) (lf 70925010313297) (lf 3162443)) (node (lf 2214797329) (lf 14027399305) (lf 1630361895557480490) (lf 3342709)) (node (lf 32438747488267) (lf 53331750395921) (lf 112434676557187076642734132) (lf 10940022812))) (node (node (node (lf 11476885643) (lf 128655343566906) (lf 11476885643) (lf 11476885643)) (lf 92487031319405306755432466) (lf 51133398278219) (lf 3408159)) (node (node (lf 84023517546404981246148614) (lf 16913309820) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1515681) (lf 1089999767986790562) (lf 3490135)) (node (lf 434221) (lf 129207314800843) (lf 110016824881924623227781164) (lf 3539325)) (node (lf 8633859947400709554314) (lf 63228026200147) (lf 1761463) (lf 11677319203))) (node (node (node (lf 5301985295) (lf 119860592590926) (lf 5301985295) (lf 5301985295)) (lf 2007221) (lf 120960977551514) (lf 3440943)) (node (lf 6107127819) (lf 1630279) (lf 1612345848116068390) (lf 3342691)) (node (lf 56628540203047) (lf 14832738507) (lf 13577380161132188794928) (lf 113259361976336)) (node (lf 1433647) (lf 5973385299) (lf 16712114409) (lf 15436374118)))) (node (node (node (node (lf 2617319431) (lf 126455514972206) (lf 2617319431) (lf 2617319431)) (lf 62125695672337) (lf 12617996333166656897094) (lf 8658034801)) (node (node (lf 3422740499) (lf 14630518874) (lf 3422740499) (lf 3422740499)) (lf 16711622837) (lf 139103053766813) (lf 3522875)) (node (lf 2214780943) (lf 7047028807) (lf 108807751488355205353373736) (lf 3441009)) (node (lf 11342766217) (lf 114363102478534) (lf 16309313747) (lf 14362001432))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 16174686353) (lf 66526963769429) (lf 3383707)) (node (node (lf 30238247673875) (lf 16912449632) (lf 30238247673875) (lf 30238247673875)) (lf 2072763) (lf 106389051217826615441096736) (lf 3408207)) (node (lf 53328528777233) (lf 50033081294923) (lf 129758144512170) (lf 3424633)) (node (lf 90067113590792198824411146) (lf 132505178595533) (lf 139104933028021) (lf 113260167282716))) (node (node (node (lf 918828891648401546) (lf 138550948364346) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213631667) (lf 50033349713947) (lf 3522847)) (node (node (lf 84628054252200188107210772) (lf 136354877866086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 614467) (lf 893029) (lf 3490139)) (node (lf 1417385) (lf 981897982156300426) (lf 139104127639757) (lf 3441023)) (node (lf 7315234859) (lf 63227757748243) (lf 70926621122649) (lf 12482723875))) (node (node (node (lf 96216999387271) (lf 126457662455886) (lf 96216999387271) (lf 96216999387271)) (lf 1396146674501828646) (lf 53332555817045) (lf 3178801)) (node (lf 120407060603027) (lf 56630687948871) (lf 15638257831) (lf 3506535)) (node (lf 100617059377319) (lf 15906513101) (lf 132507057660081) (lf 9664503824)) (node (lf 1360113478899417126) (lf 7852466261) (lf 68727329366109) (lf 16107462768)))) (node (node (node (node (lf 4764917767) (lf 136351119769646) (lf 4764917767) (lf 4764917767)) (lf 11879702697) (lf 14564384979) (lf 3187075)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 32439015923739) (lf 794719) (lf 3195205)) (node (lf 1288081172622163990) (lf 7047159881) (lf 136905372803241) (lf 3359091)) (node (lf 12416524425) (lf 113813011087502) (lf 1099011914909499570) (lf 1875992))) (node (node (node (lf 5033287691) (lf 12482797626) (lf 5033287691) (lf 5033287691)) (lf 63225878454323) (lf 66526963769369) (lf 3178773)) (node (node (lf 30238247673863) (lf 15705350250) (lf 30238247673863) (lf 30238247673863)) (lf 16980074653) (lf 1859683) (lf 3539279)) (node (lf 319523) (lf 50033081278475) (lf 68727060930667) (lf 3539321)) (node (lf 129204361732267) (lf 132505178595473) (lf 2040039) (lf 10469810204))) (node (node (node (lf 1140973575) (lf 786499) (lf 1140973575) (lf 1140973575)) (lf 8929043885775664726162) (lf 12765570287405265141786) (lf 3326245)) (node (node (lf 1946378251) (lf 136355146301546) (lf 1946378251) (lf 1946378251)) (lf 11953940565911115726914) (lf 1941733) (lf 3375457)) (node (lf 1876141) (lf 5436448843) (lf 8855504637150434525356) (lf 9663873040)) (node (lf 1417387) (lf 120410953392339) (lf 66528305946681) (lf 14362001443))) (node (node (node (lf 113811198697607) (lf 136353267253326) (lf 113811198697607) (lf 113811198697607)) (lf 828762948696850582) (lf 68725718605853) (lf 3408183)) (node (lf 120409073868947) (lf 98530627489893313900199942) (lf 15503777959) (lf 3309929)) (node (lf 127005338427527) (lf 1695823) (lf 132506722107568) (lf 131951059927056)) (node (lf 97318524510351) (lf 14832804051) (lf 1711438235534458972) (lf 16644333688))))) (node (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 96218677297294) (lf 9003002018649834406036) (lf 16980484317)) (node (node (lf 114909770817679) (lf 15369683030) (lf 114909770817679) (lf 114909770817679)) (lf 66524279136297) (lf 68725987057693) (lf 3178809)) (node (lf 51129237069845) (lf 127008023109831) (lf 62129454243881) (lf 3457387)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 63228563054643) (lf 286744))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 132503030849681) (lf 53332287348821) (lf 3326211)) (node (node (lf 14161240211) (lf 827488) (lf 14161240211) (lf 14161240211)) (lf 12550824107) (lf 778327) (lf 3162439)) (node (lf 2214830105) (lf 13490512009) (lf 1630362445917470794) (lf 3178869)) (node (lf 32438747504683) (lf 53331750412305) (lf 68727597867093) (lf 16643981336))) (node (node (node (lf 10403045515) (lf 12483076154) (lf 10403045515) (lf 10403045515)) (lf 63225878437907) (lf 136354006221000) (lf 3244315)) (node (node (lf 3691175943) (lf 16643981413) (lf 3691175943) (lf 3691175943)) (lf 2072733) (lf 133606435250403) (lf 3408215)) (node (lf 1400995) (lf 120410416455883) (lf 68727060930637) (lf 3416479)) (node (lf 129205167022219) (lf 1728595) (lf 1990839) (lf 133051376877596))) (node (node (node (lf 5301723147) (lf 16241279043) (lf 5301723147) (lf 5301723147)) (lf 7852204085) (lf 120960977617098) (lf 3326251)) (node (node (lf 3959644179) (lf 136355683172466) (lf 3959644179) (lf 3959644179)) (lf 1876173) (lf 57731273252903) (lf 3539297)) (node (lf 56628003282983) (lf 7315628109) (lf 62129722695729) (lf 100065222246416)) (node (lf 1417357) (lf 133605361344659) (lf 13872528070710125199416) (lf 1335392)))) (node (node (node (node (lf 1335443) (lf 11677728814) (lf 1335443) (lf 1335443)) (lf 26941189333009) (lf 48934106488855) (lf 8658067577)) (node (node (lf 7674638256168252850312) (lf 133055269191766) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11511308765289616048152) (lf 121510733455517) (lf 3440955)) (node (lf 8117288054694580748428) (lf 1646665) (lf 66528037642281) (lf 3342701)) (node (lf 7046897705) (lf 12322848423038629232654) (lf 1666395090623021106) (lf 12482723864))) (node (node (node (lf 92918464454791) (lf 15369420854) (lf 92918464454791) (lf 92918464454791)) (lf 11879653521) (lf 53332287348761) (lf 3482023)) (node (node (lf 99516339626131) (lf 16107044960) (lf 99516339626131) (lf 99516339626131)) (lf 1532085) (lf 53332555735073) (lf 3195211)) (node (lf 6509830169) (lf 15638143177) (lf 130307900334283) (lf 3252619)) (node (lf 58827831894059) (lf 62128917192777) (lf 139104933028083) (lf 95667980976156))) (node (node (node (lf 13624369291) (lf 131953878499386) (lf 13624369291) (lf 13624369291)) (lf 102816485367955) (lf 51133398278171) (lf 3440927)) (node (node (lf 117659959222418) (lf 128658296356966) (lf 117659959222418) (lf 117659959222418)) (lf 1450145) (lf 1876069) (lf 3539287)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 139104396091627) (lf 3359103)) (node (lf 8633913990596238000266) (lf 63227623530515) (lf 1117025763931635894) (lf 11678277678))) (node (node (node (lf 81605370723237347941498886) (lf 13825212494) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1499191) (lf 990912328639266970) (lf 3457327)) (node (lf 6107389979) (lf 47834058006599) (lf 1612345298024710182) (lf 3408231)) (node (lf 56628003266567) (lf 15906480331) (lf 13577380161131920359472) (lf 117657408552976)) (node (lf 26941189349391) (lf 6241820755) (lf 16712016057) (lf 15704342563)))) (node (node (node (node (lf 1543626759) (lf 128654538260526) (lf 1543626759) (lf 1543626759)) (lf 11216124826914660876304) (lf 12617996333166656897046) (lf 8658034785)) (node (node (lf 5570224147) (lf 14630559834) (lf 5570224147) (lf 5570224147)) (lf 16711622825) (lf 6510338139) (lf 3350935)) (node (lf 1812127759) (lf 5973352521) (lf 136905372803303) (lf 3457393)) (node (lf 15637749927) (lf 936862535504150670) (lf 16309313715) (lf 14630469656))) (node (node (node (lf 2885787659) (lf 133053121708086) (lf 2885787659) (lf 2885787659)) (lf 1466419) (lf 53332287332377) (lf 3244301)) (node (node (lf 1677910023) (lf 15435874405) (lf 1677910023) (lf 1677910023)) (lf 12550840477) (lf 106390194929471084095537184) (lf 3440975)) (node (lf 53328528744465) (lf 58829174317131) (lf 129758144315562) (lf 3449251)) (node (lf 90068884478223274941366282) (lf 114912858316945) (lf 9150688575524852891828) (lf 117658213859356))) (node (node (node (lf 918828892453707914) (lf 13825065027) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213598867) (lf 12765570287955625001034) (lf 3178789)) (node (node (lf 84628054252200188107210760) (lf 138553901154406) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 680003) (lf 958565) (lf 3244381)) (node (lf 1482921) (lf 1053955576194228362) (lf 130307900154029) (lf 3473791)) (node (lf 7315267629) (lf 63228026183699) (lf 70926621122617) (lf 12483584058))) (node (node (node (lf 113809185431687) (lf 128656685744206) (lf 113809185431687) (lf 113809185431687)) (lf 1396146674501828630) (lf 53332555817037) (lf 3162419)) (node (lf 102814874558603) (lf 47834057990151) (lf 128108608413863) (lf 3539303)) (node (lf 96218610196615) (lf 14027432077) (lf 132506990739664) (lf 15369109520)) (node (lf 1360113478899417102) (lf 7852499029) (lf 14020102025498824900700) (lf 16241279011)))) (node (node (node (node (lf 4765048839) (lf 138550143057966) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 14430134471) (lf 3195139)) (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (lf 172627285393450) (lf 6376087639) (lf 3227973)) (node (lf 1288081172622163982) (lf 7047028745) (lf 132506789159081) (lf 3391859)) (node (lf 15637881001) (lf 1712209) (lf 2007157) (lf 15435874328))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 63225475784723) (lf 136903762043093) (lf 3211543)) (node (node (lf 47832447000599) (lf 16107044965) (lf 47832447000599) (lf 47832447000599)) (lf 1482909) (lf 63229100089443) (lf 3162451)) (node (lf 352291) (lf 58829979607051) (lf 62129722712141) (lf 3187075)) (node (lf 129205167038635) (lf 132505178579089) (lf 2040023) (lf 15369207836))) (node (node (node (lf 3154255887) (lf 1876035) (lf 3154255887) (lf 3154255887)) (lf 8929061900174174208146) (lf 121510733439179) (lf 3211559)) (node (node (lf 3959660571) (lf 138554169589866) (lf 3959660571) (lf 3959660571)) (lf 1679561) (lf 2007269) (lf 3408225)) (node (lf 1876149) (lf 6241755211) (lf 9298226494919463764140) (lf 85771570872336)) (node (lf 15906218155) (lf 133605361361107) (lf 70926621024345) (lf 14362632278))) (node (node (node (lf 783705509597364358) (lf 138552290541646) (lf 783705509597364358) (lf 783705509597364358)) (lf 1515577) (lf 68725987057749) (lf 3424567)) (node (lf 120409073868939) (lf 98531217785703672605851654) (lf 1044962122311188646) (lf 3342697)) (node (lf 8486322024707362447522) (lf 44535523139655) (lf 1990771) (lf 133050571571216)) (node (lf 792729753094504590) (lf 16443416787) (lf 1711436585663037532) (lf 16912449571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23b63b98213101d 0x23be1d2849b070d 0x23c616982d909d1 0x23ce09e814309d5) (w 0xe6247ac32905d5 0x13a247bc39d0642 0x17c0fb48f985da 0x23f63a8864a91f7)) (q (w 0x22ca47fc7370cd9 0x1e7a480c8ab0a06 0x10f43d14903887a 0x472482c8e3115e) (w 0xedc1cc490781de 0x22aa485c0791213 0x1cd2481c8d51206 0x1cdc38a490d8e6e))) (q (q (w 0x3bc42247158e6a 0x24463a88668921f 0x1cd4489c7370dc1 0x245624e84ba8e6b) (w 0x212a48bc5030bc9 0x1b7248cc89b01de 0x1d3c306491b91fa 0x1d44398491d8c6a)) (q (w 0x1d3e3a8874e923f 0x248e30689218dba 0xecc3bc49258976 0x18bc379492791a2) (w 0x1cc2495c4ef1253 0x24b6306874f8e9e 0x247c33d492f922e 0x24c621e8794923f)))) (q (q (q (w 0x23d2499c34d08cd 0xeec175493586d6 0xcb401643b7876e 0x18cc32a402d8726) (w 0x1a7c397870c865b 0x7d22a5c2dd0a96 0x2444389465582da 0x24de21987989223)) (q (w 0x24e644f847b0f89 0x18c449dc7590c19 0x1c64328493d8ca6 0xbb41ce493f8cde) (w 0x250e176839a9283 0x22524a2c0ef023d 0x7da4a3c49d0946 0x95c0084949835e))) (q (q (w 0x1cfc33b494b8292 0xc9427b85208cef 0x183c2d485f8929b 0x254649f811e929f) (w 0x254e09780b90241 0x21524aac54f0aed 0x1d0a4abc2c70566 0x1b9437149598c6a)) (q (w 0x1ae638c86b892b7 0x1aea4aec23105a1 0x18b433f46bb8dca 0x25864ac864a92bf) (w 0x127408d891b0971 0x3d407c80108237 0x1b463a886d092c7 0x1a324b2c6310d25))))) (q (q (q (q (w 0x25a632689678e8e 0x424b2c9650da9 0x1b443a147e38fc6 0x25b6400801092d7) (w 0x424b7c7e70021 0x18a435247d78fae 0xe524b8c65d05ba 0x1d543064973860e)) (q (w 0x12441a3846c92eb 0x25e60bd820092ef 0x19ea4bdc62f0cdd 0x247c13c497d8ea2) (w 0x247e459882b0bd2 0x9e44bfc6310d05 0x137c30449818ca6 0x1cdc364498389ba))) (q (q (w 0x10644c3c64f130b 0x1b163a886c49313 0x257c327498b8e62 0x194c4bf827a931b) (w 0x1f4e3e9801092ff 0x183433787190ead 0x19ca4c7c1f90cdf 0x124417546738c66)) (q (w 0x209c21688389323 0x1b1436e49939056 0x265e3a38744932b 0x582318c6310ca5) (w 0x1f7c40582af043a 0x194e0f08841110e 0x200440f821902c1 0x87440f4999919a)))) (q (q (q (w 0x1f7c0b049999332 0x1a6c16e47df910e 0x233440081609337 0x53c314865c9003) (w 0x19760e182008c53 0x19f24cec1c30a6d 0x9ec150899f92ce 0x268e25f879e9343)) (q (w 0x1b1c4d2c7470da5 0x26a64c68118934f 0x13b24d5c3010735 0x1ae432849ad8de2) (w 0x26b631689ac935f 0x26c6309860f1165 0x26ce30a86191165 0x26d641586171071))) (q (q (w 0x19fa4dbc9290d95 0x129c40548ff91fe 0x26ee4c481209373 0x128c44049bd9016) (w 0xd3c23349bf894e 0x270e28184ec9383 0x423e7c7cf0021 0x127444147db8fb6)) (q (w 0x127445549c5894e 0x272625f88ac938f 0x22a24e5c49d1162 0x12743f349cd893a) (w 0x1eec0708894939f 0x22ac30b88d493a3 0x27560e0820293a7 0x275e0fc893f0241)))))) (q (q (q (q (q (w 0x15ec2bc832b0a41 0x5d410e820493b3 0x212c06f87c093b7 0x1d66372875893bb) (w 0x238a4efc93d0241 0x26ce4d988af0c2e 0x2786194832f0af9 0x20724f1c62f0e2d)) (q (w 0x22524f2c80b085a 0x279e3dd88b508fa 0x27a60ee81e90a6d 0x27ae26e83750ac1) (w 0xf1617082e50789 0x1cc43a8c7510e01 0x27be185839a93db 0xa624f8c1af0545))) (q (q (w 0x15aa4f9c15502b6 0x1cdc39049119222 0xa842c5868f13eb 0x77c2af49f78486) (w 0x15f42bc820106ea 0x58c0b688af101e 0x179c13a85011202 0x18d431587310cfa)) (q (w 0x182c2c5871d0e3e 0x22b445584bf1152 0x27e645988b50b42 0xe6c1ce836b06b1) (w 0x22bc112880e93f7 0x15e445749fd82da 0x157a4ffc53b0a7a 0x119c2be857906e6)))) (q (q (q (w 0xf1c4808895115e 0x16242f3833308a6 0x1c0438e87330a4e 0x1d0c3a286350c56) (w 0xa640cf89ff0bf2 0x182c4f982cb04d6 0x22b445584bf1152 0x172445988b50b42)) (q (w 0x17342e288b104fe 0x179a229c4a71106 0x14f4480852913da 0x15e2399c8b30c16) (w 0xdb41ab49ed8a76 0x226a4f9c46b08e2 0x1d0a4ffc82902da 0x1d1c33e47518ea2))) (q (q (w 0x162c13a8a018e3e 0x256438e4a038486 0x114a4acc58b0bf6 0x10042114453893a) (w 0x281e39885ea940b 0x157a504c39f0735 0x8144074a0b89ba 0x9d2506c16302da)) (q (w 0x7ea507c1fb11fe 0x6bc5074a1191fe 0x10442774a0f8486 0x18bc38f86f30b1e) (w 0x9d433e86810c56 0x18be0ee81cc8823 0x16fc4e24681855a 0x124317445388a6))))) (q (q (q (q (w 0x1cfc30d462f855a 0x53c00186571427 0x285e0d481b1142b 0x1cc40d185010bcd) (w 0x19a445786350462 0x60c50b81fb0e66 0x9415882af02c2 0x3f44b780130042)) (q (w 0x16843178047128e 0x129c44185bf1166 0x283c122823b108a 0x22a445a88b1097e) (w 0x182c42e88a70fce 0x7b4270805908a6 0x8624e82370282 0x84229c49d1159))) (q (q (w 0x19a621e85e88043 0x8450cc5c51389 0x16fc20888828043 0x22b427089f9097e) (w 0x104450c88b08823 0x18b433681f90412 0x16401082750cfe 0x10461c9857c8043)) (q (w 0x17ea010c49d0041 0x19ec31a89f98e86 0x1e6423980b904f2 0x168430580fd08d6) (w 0x171445885bf1166 0x1d1c38f467b87ca 0x19ec50188449433 0x21bc03e807b12de)))) (q (q (q (w 0x22cc45884a90b42 0x272c24e88b5101e 0x27144a385bf0b8a 0x280413b40218042) (w 0x15ec457467b8b16 0x7f40ee87330abe 0x90c42282ad034a 0xe4c05c867b046e)) (q (w 0x13842388799068e 0x22cc2d088ad139a 0xf9445888b50b7e 0x21bc03d807d12de) (w 0x272c24e880f0952 0x5b44e289470b8a 0x27dc42241fd8042 0x25bc0fe80d901fa))) (q (q (w 0x1684437807d00f6 0x203c45988b10952 0x17144e5849d116a 0x5b44e289470b7e) (w 0x17244e340218042 0x7ea010c021138a 0x17344e241fd835e 0x86010849d1056)) (q (w 0x1bba33dc2890f31 0x22ca399c71f0e8e 0x17342df882b0cf6 0x2242010c021138a) (w 0x22224fbc8d50b92 0x27de4fb85bd0b7e 0x28062dd85bf111d 0x280447385c51121))))))) (q (q (q (q (q (q (w 0x209c2e3888e9403 0x17342e288369407 0x12740104a039406 0x187430d80028043) (w 0x1876190830c8c37 0x2802377c9670ddd 0x9e413d82890486 0xa7c4cf827a9437)) (q (w 0x18741cc4a1d8486 0x76c0e7461d873a 0x28863a3866a943f 0x81c4074a238d1a) (w 0x81c50f8204944b 0x5140a38206943f 0x5140bf4a1f943e 0x5540ab82c882ff))) (q (q (w 0x214c0d7881c944f 0x17ec3a8852c9453 0x1d4630582ad034a 0xccc3a8823712b1) (w 0x182c235847108e6 0x149c29e88ae8ea3 0x18b417587050772 0xe6c3908333068e)) (q (w 0x107c1ee8589073a 0x16fc45985a1078e 0x17a24acc5c51162 0x203a33dc4250cf6) (w 0xa408c820700be 0x58c5124a2b8162 0xa2408c891f00be 0x108c21287990172)))) (q (q (q (w 0x1734415860b1456 0x21bc18485bf1166 0x5b413c41198952 0x81c144880f123f) (w 0x108c05880290f32 0x18b4398867f0cf6 0x464325864f0c6a 0x22bc1de87730252)) (q (w 0x14b429381a50a7a 0x16842e6882b0c16 0x171445885bf1166 0xc241ce83330736) (w 0x283208cc4a910de 0x179c13c890113fa 0x108c05887990512 0x18ac398867d0cf6))) (q (q (w 0x46438087030c6a 0x3fc3dd896f0612 0x1d4406c80fd01f6 0x173441585c90c16) (w 0x22c42df88b30b42 0x12a443789590b8a 0x90c06c82a08233 0x20ac2e288b1108a)) (q (w 0x11cc2fd464b8b9a 0x1a3c325860b08d6 0x1c8431a862d0e86 0x2114121858b0e3a) (w 0x12a443789590232 0x20ac45988b10b42 0x173401088b5115a 0x272c4e689470b7e))))) (q (q (q (q (w 0x27142e489c70b8a 0xee41754021893a 0xde41ca85610233 0x11c4236841f07ba) (w 0x8c05180108c5b 0x192e12182a48c6b 0x1a5233dc16d03f5 0x1d3432586338c66)) (q (w 0x1a562d085fa8cff 0x1c0643585bf10f9 0x13ba334c2890cd1 0x1364265471d82da) (w 0x121c2fb474d8296 0x13402785388ea3 0x27f629d85f892b3 0x22c2506c34d0739))) (q (q (w 0x16fc2e288b30b42 0x211433f85f6944b 0x25bc23380fd08e6 0x3643058309083e) (w 0x173441588b5144a 0x14e40d289591162 0x21bc1a685330a76 0x17143a689470952)) (q (w 0x844e285c9093a 0xf7450284668cff 0xdd44f583b905d6 0x19fc1ce83950c6a) (w 0xd3429c853303be 0x12a43a6886f12b2 0x844e285c90b8a 0x251c24e88a90fce)))) (q (q (q (w 0x14cc0ef862c8c6b 0x17143a6834d0a72 0xcac1e1462d8b92 0x21ba33fc5790af6) (w 0x18d431687e78952 0x127401088a9128e 0x12402585388043 0x8601089c48c6b)) (q (w 0x15ba4f5c503140d 0x14d2502c3b30426 0x12743f34a078a9e 0x28ae4a3834d0fcf) (w 0x80a516c59f0c11 0xa243c94a2f8386 0x28ce1d9856e9463 0x267c13a4a358a06))) (q (q (w 0x28de2a78608933f 0x1e6251cc2890f29 0x17044594a3b893a 0x16fc4134a3d9056) (w 0x12744154a3f8b82 0x290e121858e9483 0x29162de85bb0995 0x291e2e385cb0995)) (q (w 0x2642524c14b0995 0x292e2338991891a 0x203c476891103ed 0xf9423849118c16) (w 0x12341754a4d81fa 0x107c180855508ce 0x1714524839d0a66 0x27144e687e70b92)))))) (q (q (q (q (q (w 0x293e4a38a2b0042 0x14cc4a3860708d9 0x17242e289cd1492 0x29460108a2b138a) (w 0x127445789011221 0x1f9c02c807700fa 0x293c29c81a50b7e 0x2924299854f0a76)) (q (w 0x27142e485c5139a 0x42488c0211456 0xca42114a53939e 0x12341758301072a) (w 0x294c1f280a308ce 0x1242aa8a511222 0x171452485390a66 0x27144e687e70b92))) (q (q (w 0x845158947149e 0x28ae15a80209223 0x11aa524c1dd039e 0x9da4b1c49512c6) (w 0x26a614480b91352 0x1eec093824301be 0x20ac45988b1108a 0x283e0b68a0e949f)) (q (w 0x28ec527c49d149d 0x17142df85cd1456 0x27141f2896300b2 0x844a389cf14a6) (w 0x123424888f492c7 0x283a528c467072a 0x9a412e4a0f8512 0x118c24a8a4f0d02)))) (q (q (q (w 0x273c4a389110042 0x27142e285bf0b9a 0x211412189a888c7 0x127441588b31162) (w 0x26a409687729353 0x11ac06c8a2b093a 0x10745288a3b08c6 0x17344e689470042)) (q (w 0x1c02c85c50b7e 0x1f403b89c50612 0x203a20ec7e712c6 0x22cc4588845141e) (w 0x118e24e88ad1056 0x163c33d8a210e3d 0x21144078243035e 0x1274456882b1162))) (q (q (w 0xa0c50b49a99396 0x9ec13a820f0182 0x19ac33e867b03f2 0x5b42c7871f0c56) (w 0xae415d8160841f 0x28b215dca170306 0x14a4507c5890a76 0x19ac31587030e3e)) (q (w 0x18bc23082bb0cf6 0x83c11b823b048a 0x22cc458880f0ee6 0x217445388ad1056) (w 0x251c010849d0fca 0x272c2df89cf139a 0xf1c4d480770026 0x8c184841d0846))))) (q (q (q (q (w 0x1643f3896300fa 0x17342e285c9138e 0x972107c911138a 0xf1c4d4862f0572) (w 0x11c03d804b08e2 0x8402c820f0016 0x1f9c4e789471222 0x17244e385c50b9a)) (q (w 0xee42ae420f938a 0xaee2db82eb0c12 0x1dca20ec49d101d 0x11aa230c49d00be) (w 0x294c246862b81fa 0xd1c180830905d6 0x271401083990736 0x83c3f389cd128e))) (q (q (w 0xc044c889c08c5f 0x1c7e1a7839d083e 0xe7423383011321 0x28ec230846292c7) (w 0xbac180839b0776 0x24442e285bf091a 0x17244e3841d0b9a 0x83c4b183471456)) (q (w 0x251c01089c5139a 0x1c6438344618fce 0x14b4383c69108c7 0x21140d7864b1353) (w 0x11ac06c849d1162 0x844b1833308c2 0x272c3f389cd128e 0x83c2e285c9138e)))) (q (q (q (w 0x114c4e285cd1482 0x1076515841d1222 0x5fc0aa81570575 0xd1c22f82eb005a) (w 0xf741ce839b14a6 0x1074210841f07ca 0x17242df85cd1222 0x1f9c107871f0b8a)) (q (w 0x844e28947139a 0x5fe1368608805b 0xbac1dc82bb0aba 0x80c0f286088577) (w 0xaec0ad81dd0b6e 0xf7422f815b8736 0xd1c2e285bf083e 0xbac180815a8577))) (q (q (w 0x80a0adc5c50b7e 0x81a20ec1dd03c2 0x294c0148a1f0556 0x182420184230146) (w 0x1f9c107871f1222 0xb401089c5139a 0x73a051c94708d6 0x15742ba82030556)) (q (w 0x1c7c4e783910146 0xd1c0ad82bb08d6 0x27144e687e7128e 0x83c016841d1222) (w 0x64410140a38042 0x287c0e7818102b7 0x28c1cd862f0612 0x17242e689cf083a)))))))) (q (q (q (q (q (q (q (w 0x83c01682bb0e3e 0x27144a389cd0fce 0x602051c0211222 0x80c10381910052) (w 0xe6c49a84231492 0x28c24682eb0602 0x273c48883470576 0x83c38f85c90b9a)) (q (w 0x27144a389cd0fce 0x258a014c02d0042 0x83c014839d083e 0x27144a389cd0fce) (w 0x13410340218042 0xb612182a08053 0x1c0a051c7070545 0xee41cd420f8e8e))) (q (q (w 0xe462ba855c8577 0x1c12210c21f0409 0x162429387210e6e 0x114e319829e8847) (w 0x1c0a230c16309fd 0x1cfc35f462f9442 0x1ab235fc69b0c97 0xd0434d86ad8e7e)) (q (w 0x168443f470385ba 0x1c7e10482048e0b 0x1a02390c34d08e1 0x68a340c2ad028e) (w 0x17f23f3c327064a 0xf8c23849118a7a 0x251e29e856c926b 0xe72378c7370de1)))) (q (q (q (w 0xc041ca49c1860e 0x271e1b6846a938b 0x15dc2bd819b0a41 0x168421985e89397) (w 0x273e5078526939b 0x42507c4630a55 0x82416847898f12 0x28ae13582d09443)) (q (w 0xb740018a130d35 0x8e41208a148d37 0x181413685b89427 0x5460a880108b73) (w 0x53a12ac2550559 0x100c304460592e2 0x28b631982a092e3 0x13223f3c7e70619))) (q (q (w 0xecc25d44c989b2 0x1c6e372871a9477 0x1d9a520c34d0729 0x293e4018a4980be) (w 0x294608e891b096d 0x4724e3c9c708e1 0x1932529c4a70176 0x1d3c2f44a558e8e)) (q (w 0x295e2d0874f8c1a 0x1d4a52cc923096d 0x183422b8a5b934a 0x125c309847914bb) (w 0x17142e484ca94bf 0xcd419e869a8997 0xcf64b482a2866b 0xd5a530c0df14a6))))) (q (q (q (q (w 0x298e2358467009e 0x299613b898d0241 0x15e22afc3790abd 0x14f42934a678462) (w 0x29ae28b857c94d3 0x29b620c89950975 0x241c369ca550da5 0x1a6a52ac0ef08b6)) (q (w 0x18321e4c3d30792 0x1c6638c87578eae 0x14042be46f38de6 0x29c648d84ba94df) (w 0x2622539c0df0239 0x29d652980bb085e 0x29de3ae81290f09 0x81a53cc47908b5))) (q (q (w 0x11c1cc415b82b6 0x2ec3cc4a7b809e 0x189c34b86b294fb 0x14ca53fc0030686) (w 0x1c6c3714a818aaa 0x14141d785688e37 0x2a16097878a9507 0x12da543c0bf0f15)) (q (w 0x482489c6c91226 0x472544c417130e 0xe942b44a7194e2 0x32c4c4811c9517) (w 0x2a361d184ba9313 0x2962547c93d0239 0x1d4c3064a9188e6 0x1d1454ac7471527)))) (q (q (q (w 0x18343ac86cc952f 0x241a54cc4190eb3 0x121c52c4a9b927a 0x207c15e87ae953b) (w 0x296254fc47908f6 0x2ec3c54aa188f2 0x2a965428a589547 0x1d4a553c43d0f15)) (q (w 0x17da3a2c7450e8e 0x1a9416e45f7952e 0x1b2455184188d4b 0x1b2630687550e6e) (w 0x206428186f309d1 0x1d1e217878a8de7 0x2a62366c6e50d99 0x1d142fe47538196))) (q (q (w 0xc40d147458c1a 0xa94319875a8eab 0x1a643424a978c1a 0x183413b875b0d0b) (w 0x2aa605f82891533 0x9e1cc80270729 0x202a555c9230965 0x9fc1684aad8e8e)) (q (w 0x1c5e38c8716955f 0x1b8c372874b0bf9 0x1c66342827a8dc7 0x2ac61ca80270619) (w 0x472364c2f50d91 0x24b42f54ab38196 0x2ad628184e8925b 0x2ade3708985082d)))))) (q (q (q (q (q (w 0x2aaa34fc69f05b9 0x2a543464aab874a 0x105a54ac2a30d1b 0xccc29b4a87950e) (w 0x3bc1524ab9834a 0x2aee54284b8854b 0xb7255ec0ef08b5 0x128c30646a38d46)) (q (w 0x2b060eb854a957f 0x1452561c12b096d 0x62627484ef0312 0xb72562c9230971) (w 0x1b9436a46bf8d7e 0x2b1e07f84708dab 0x2052564c0cb04ed 0x1441aa46f38de6))) (q (q (w 0xa82565c5350a66 0x32c401468d8d1a 0x2afc49084b8959b 0x296c22c492188f2) (w 0x2afe0728a5b8c1a 0x23ba567c5010af1 0x18408f4ad185ea 0x2b56151880495a7)) (q (w 0x97a264c14b0991 0x137c2db425f8292 0x13360a584cc8b6f 0x72212ec14904b9) (w 0x51c0e541c9828e 0x73e0a381ce8397 0x6020e6c1470399 0x136c4a64181828a)))) (q (q (q (w 0x96e0a4825a929b 0x157212cc14904b1 0x13742b0455d89ba 0x148626d85208ac3) (w 0x291a522c14b1489 0x10142dc4a478296 0x132e0a584ca8b73 0x245a0dbc13f036d)) (q (w 0x134c28849178c2a 0x16ae26b85aa8a23 0xd0a1a2c2d50689 0xb541a0434385aa) (w 0x6e609f81b88683 0x1452289c4d30a25 0x135c2d6451589a6 0x9360a0824c8b5b))) (q (q (w 0x922125c1410495 0x13542a642498282 0xf6e16b83da8a9b 0x6d21ecc2d707b1) (w 0x4f40b941b5827e 0xbfe16982fe82e7 0x130a17ec2d305f9 0x50c26044c38286)) (q (w 0x13160a184c48983 0x19a24a9c49d12a5 0x13741c846698c2e 0x241e25189068723) (w 0x28ea53cc49714f1 0xb5453f4a3b8c32 0x285e09f8a1694ff 0xcd2536c49914d9))))) (q (q (q (q (w 0x125c550433585aa 0x29d624e8a749543 0x29c21e4c2d70791 0x12744904a71893a) (w 0x24864dc89bc893b 0xa312c6250005 0x187c00146278c4e 0x188631080028c3f)) (q (w 0x53a001c6230005 0x19640a746238cae 0x53e32d814e8caf 0xb7232cc69d05b9) (w 0x1d6c30642dd8d42 0x190e39b86428c1b 0x1922322c6e50c89 0x1cfc37446498d32))) (q (q (w 0x1a6639f86a68cb7 0x1aba331c73f0cc5 0x1d0430f469d8e82 0x195e3a086568c3f) (w 0x188232cc7410cb1 0x1cbc34f46218e5e 0xe38880028d3f 0x189216ec71105b9)) (q (w 0x1b6c35146258db6 0x199e34b86668d43 0x189a345c6970d15 0x51400846278d2e) (w 0x52e0a58010828b 0x420a3c1470021 0x54c00841498292 0x1a5e3f6801082a7)))) (q (q (q (w 0x42351c7f90021 0x1eb400846a78fea 0x1b6e3fe80108d5f 0x42372c7f10021) (w 0x240b040118ec6 0x3600681608013 0x130a007c00f02c1 0xb64260416185b2)) (q (w 0x130e16c84c48983 0x13020b0c4d102c1 0x134426144c189a2 0x131626c84cc8987) (w 0x16e2266c1971299 0xdd41c845b989be 0x1ba62538ab28723 0x2982388c4a314a9))) (q (q (w 0x184c550472f824e 0x1cfe0978a748e6f 0x12723a0c4a70ea5 0x26dc274449d8c26) (w 0x1d6e17683948ea7 0x117420d8117071d 0x1d5c4d289850d72 0x15f23b1ca9312ea)) (q (w 0x282c0f281550a42 0x5223f6c9cb0f5b 0x29723f8c00d0012 0xde42bd47f58676) (w 0x142428586048ff3 0x2c05386808ffb 0x26de48e89f8929b 0x19e238bc7170ad9))))))) (q (q (q (q (q (q (w 0x18c452949b98c4a 0x262c20b49bd9276 0xd1c558498b8bd2 0x29562ac89ca93f3) (w 0x282a4d3c9a708b9 0x29762bb857d03ca 0x206453484630ead 0x7a42ae4a61902e)) (q (w 0x32406186268abb 0x732550c12114eb 0x189c3614ab38092 0x3c00487ce95af) (w 0xa243a74ad9801a 0x2b7602c811e95b7 0x1c5a56fc0e114a5 0x10c1a047178a7a))) (q (q (w 0x2b8e1a3839895c3 0x364572c3c708d5 0xf5c19a4ae7882e 0x262e05f898a95d3) (w 0x204c14a829715b1 0x2bb60ef856095d7 0x105a577c5330a72 0x940a24af1817e)) (q (w 0x262e144898a95e7 0x1bf257ac5cb1005 0x4b45444af78d42 0x1622544c4330176) (w 0x153c5654af99432 0x2bf62e4881495f7 0x105429384630d95 0xf4419d82f5097e)))) (q (q (q (w 0x106402c894295ff 0x29ec01387ce9287 0x151c302446588ca 0x2fc20d4a7b8a92) (w 0x2c064ba878b130a 0x2c0e31386ab05fd 0x11aa2aec55d0c11 0x3642364b0581b2)) (q (w 0x16cc3044b078666 0xf1c19984669613 0x261435d841b070e 0x2bba585c9751276) (w 0x3643744aef869a 0x256415581c8961b 0x15e2587c46d0a72 0x11f422c4b118aa6))) (q (q (w 0x9b42db4b1381c2 0x1e2c56d8802962b 0x2c5658a860895b7 0x15321b6c36d0a65) (w 0x2c5e296852703aa 0x1d0256cc81315b1 0x200c40a880b05ea 0x206c2e385c30b8a)) (q (w 0xb1c3d74b199012 0x203c58ec47b1637 0x2c86035869a963f 0x1794591c18f0a21) (w 0x1604593c74f164b 0x2c5c4ba890d097e 0x196434f86fb0e1a 0x83c19d87f5079a))))) (q (q (q (q (w 0x8d42bd4b179526 0x2c5c3b288170a9e 0xe7c1d183a1074e 0x204449d895b0966) (w 0x2aac40c881f100e 0x203c58c8b1f103a 0x2a9c40f880d1012 0x112258bc81d101e)) (q (w 0x18a4387444985ca 0x25c620089708e1f 0x2c66119822d15b1 0x179a58fc9711629) (w 0x2ca6287856f0316 0x11e4595c5a1136d 0x112c1be8b16965b 0x207258bc81d165a))) (q (q (w 0x4cc58d4b2d954e 0x2cc61708b14965f 0x2cce2bd832b0af1 0x1e2a59ac2350af9) (w 0x2cde40f8b2f965e 0xe3a59ccb2d1549 0x2cee17b8419002e 0x2cf62f582670b55)) (q (w 0x2c5c59fc5c51035 0x2cf659e85e49683 0x2d0e40d85c31029 0x2d0a5a2c5c31035) (w 0x2a7c56a4b17962e 0xe3c1d183c90076 0x11342278b3b070e 0x18cc4c286bb082a)))) (q (q (q (w 0xbd430689751276 0x20445a0880b162e 0x2cb459c84770f9a 0x113659784ba8793) (w 0x2a7e1b1835f070d 0x15dc2bc8b190785 0x140458a82e105ca 0x18242cf826d0bca)) (q (w 0x5c3134ad5903a 0x2c5e1c68387007a 0x1b264f286c91015 0x146458cc2c115b1) (w 0x156c3b282350afa 0xf6a596c39f102a 0x2ce620a8419012e 0x2d0c2d08b2514ad))) (q (q (w 0x207c23f86590df6 0xe8c1d083a7165a 0x279440e88071022 0x25d448686c90ac6) (w 0x10641ea8b16964b 0x1b6434f82ef082a 0x1132596c48b0dae 0x1b0a226c93b12b6)) (q (w 0x106404b83db162e 0x16842fc4b41882a 0x113440f8b43168f 0x1b244f2881d164a) (w 0x113629d8a93132e 0x1bec4ba890d164d 0x4541c64b258cb2 0xe8c17784bb0832)))))) (q (q (q (q (q (w 0x207c24185a1164a 0x20445a1857f15aa 0x11cc40e837d100e 0x1b242b189e51016) (w 0x1aec4ba890d130a 0x2c9e226893b12b6 0x11fc40f85c315a9 0x25d4486844d164e)) (q (w 0x20544f2847306fa 0x1afc59c444d8d92 0x179459185e88d93 0x2c9e32c86fb1647) (w 0x98c0a785490bf1 0x1a8437584c10b16 0x295c59485e50a1a 0x25d448689f50b42))) (q (q (w 0x1d5c4f18a93132e 0x15a42fa85e49653 0x148c5948b449673 0x20543e688071022) (w 0x74c4a7814e9693 0x15b45a381610a52 0x20445a488170a7a 0x2a4c4cb820f0f9a)) (q (w 0x1bac40c875713c6 0x143c28686a10a06 0x2044241847f1672 0x278c4ba890d100e) (w 0x2ce640c83a50eae 0xb44160822f15b1 0x49409a8765058a 0x4d640f827f1636)))) (q (q (q (w 0x201c408812b1659 0x9dc57a4b1b8f9a 0xe2c08a84170b0a 0x4d43a78b1b06be) (w 0x25d44c2860d0d0a 0x24ec4ad84bb0d76 0x2ce440c8b45074a 0x207440589e5089a)) (q (w 0x1b5c24541358792 0x4d440a46d78d3e 0x10542c08b40826b 0x138417a89170de6) (w 0x20743e68807026a 0xe944f2880b0792 0x1aec4ba890d130a 0x4d622688191276))) (q (q (w 0x4d41f78aa3082d 0x202c4f28975130a 0x162404e83d8826b 0xd2c299444d8b16) (w 0x172409a45818aa2 0x4e411a82d08de7 0x1ebc1d387651547 0xd1257ac27f090e)) (q (w 0x2c6e1c68387007a 0x2bd422684e3097e 0x1a7c4cd86b10c96 0x295c2d085e50a12) (w 0x24344fa88071022 0x120c49d86bb12ea 0x2cc3c54af588fe 0x47c08e80670c4e))))) (q (q (q (q (w 0x20441d184af0d4a 0x11fc24187cd100e 0x2a1425d4b2d8026 0x13c07a87cf165a) (w 0xf8c233846b01b2 0x2cb624387af08e6 0xe945928af51031 0x120c40388110746)) (q (w 0x2052592c5a108fe 0x102440e86f315ea 0x24ec4ad8b2d1036 0x203409a860d065a) (w 0x14f45a346f38792 0x206448b8b2915eb 0x206c2d08b250de6 0x2044241847f165a))) (q (q (w 0x203440e87cd100e 0xcb409a84090792 0x265c4ba890d0c1a 0x1bce49d895b1526) (w 0x2cbc25d8381023d 0x149c199846d01b2 0x205c2e48815097e 0xdf456a853b0a9e)) (q (w 0x1834196813508e6 0x2a4c1078975121a 0x1bcc40f893b12b6 0x2b562bf83c9101a) (w 0x256c1d28b370975 0x1bcc56a88191276 0x2b0209ac135167e 0x140c2b4856f06ce)))) (q (q (q (w 0xd9c1af85268de7 0x207455381349583 0x265c34a8b36826b 0x4d440e8a9314b2) (w 0x1b22592cb4315ab 0x2c9417a89b70b4e 0xf2440e88071022 0x25d44c28ad51016)) (q (w 0x256c25983a10746 0x296459b81351276 0x168459f43c9826a 0x207452c8b37136e) (w 0x113209ac3c9026a 0x7740e443c98d7e 0x207455381348d93 0x26de55b84b6826b))) (q (q (w 0x3ec3d784871585 0x2b0e033869a956f 0xab456ac26904b9 0x112616f8448964b) (w 0xcbe194832f12a9 0x2ca623680a707d1 0x2fc596c5c71005 0xbd420a4b378f16)) (q (w 0x2536054894c9673 0x4d44074b3f87d2 0x151e2a38568826b 0x2d0623583c70b19) (w 0x2c525a1c33308d9 0xd5c2364b158ab2 0xfa400580a7168b 0x123c1754b4794c6))))))))) (q (q (q (q (q (q (q (q (w 0xde4576448f8926 0x266a576c5330a72 0x144a5a4cb1b0d5a 0xc7423f848315ee) (w 0x15b425c84bb031a 0x24ec4f1895b0ad2 0xccc4e745138eae 0x273e235846d078e)) (q (w 0x2bde1ea80c30835 0x2b0a5a5c5510a65 0xe3c1e583a30742 0x2cec57b8415070e) (w 0x10fc1754ac385ea 0x1340e4443f8882 0x110629985390aae 0x1ba22abc5bd0269))) (q (q (w 0x106c25883c7160a 0x200c06587411616 0x203409a82f50b82 0x24ec3188975130a) (w 0x2c2e2df880a960b 0x20544078135160a 0x19c5904b058aae 0x2bdc561838f084e)) (q (w 0x2b0e1d083a305ea 0x23d6200837311e9 0x10641c084b113bd 0x202c06582f51586) (w 0x20442e085bf1006 0x206c09a87cd100e 0x1d5c35c8975130a 0x11cc55d8557102a)))) (q (q (q (w 0x2c14407893b12b6 0x155e59484668963 0x201c4088a850a25 0x11aa289c4e10ba2) (w 0xd2c5404abb81ea 0x188c33181b49503 0x25d44fa85889587 0x2c862df8b46960b)) (q (w 0x2c02594c50109d9 0x170440a880305ea 0x206c25883d10b7a 0x12c609a8b0b026a) (w 0x2ce2574c3cd15d1 0x1d663ac8b0187a2 0xbaa585c0b90239 0x16ec2584b3986e6))) (q (q (w 0xccc3ad4135826a 0x2bb417285568963 0x10c381475b95de 0x2cee1fd89328e07) (w 0x47a5a6c3470aad 0x10541e3847101b2 0xe541cc82ed00b2 0x2d460ef81c8969f)) (q (w 0x2d4e03b80730f9d 0x2d564cd86ad0685 0x16242c782650b59 0x10141ff893296af) (w 0x2bc62178af096b3 0x2d325adc7471549 0x2c241754b4d85ca 0xd343ad4b099322))))) (q (q (q (q (w 0x2d7606c8adc8eb7 0x202a5afc48f08d9 0x2d6e40785bf16b6 0x14e45b0c0490731) (w 0x100459d4b6386a2 0x2d2e1a48b4a9677 0x11b4232c0a708c9 0x25025b2c34d1266)) (q (w 0xf1c06c841515ba 0x25061a6893308da 0x2a9239ac735096d 0x19643544aa5954e) (w 0x2b761628b18954f 0x142e285816909d5 0x2d6c40e8aa5101d 0x2c662c28276954b))) (q (q (w 0xe625adc0cb0241 0x6c17f4b678666 0xf9c07e847096d3 0x24261a4890896d7) (w 0x2db6275801f05f9 0x4625b7c36f0aed 0x146c52e4119876a 0x27125b8c2eb0772)) (q (w 0x26430d49c58772 0xcbc4b882ea96e7 0xdbc3d6432f8a9e 0x96613482588f5b) (w 0x272a4b8cb6f14b9 0x146453347ad8f5a 0x2dd612b82ac96df 0x1c0a5bbc6a10e55)))) (q (q (q (w 0x83c4f185291506 0x12fc549875714c2 0x14f409a88071022 0x277a381c8171032) (w 0x25d44c2841916d2 0x14ac01e811e94c3 0x29825b4c1b301d6 0x1a944cd869914ea)) (q (w 0x120c23f84ab075e 0x29d62808a5c94c3 0xe64176834709d2 0x2b8c52e4b798736) (w 0x29b4490839f00b2 0xbb450449218812 0x48420c84bb00b2 0x1cec19686c512b6))) (q (q (w 0x248239dc73d0e62 0x2c9c2f28501062a 0x202440388110e76 0x2bf239dc563026a) (w 0x1104577473d8e06 0x11b407d85c90e9a 0x11fc239873d069a 0x203424387af0906)) (q (w 0x203c552881f08f2 0x110640d81351012 0x1f3c5a9830b0739 0x1d3405380f9078a) (w 0xd343ad846d0aae 0x2b921e2cb651266 0xbfc4028415156e 0x266c0008b690d32)))))) (q (q (q (q (q (w 0x204425d83af14c2 0x11fc23987cd100e 0x2a9423c880d0906 0x1b7429e8135101e) (w 0x24ec3668631123a 0x2792000ca93041e 0x205400084ab0a26 0xf1440b87030a7a)) (q (w 0x202440c84411016 0x120c23f8473026a 0x121c3d78479101a 0x207c40d880f154a) (w 0xcb436289408003 0x203c25d86e70dba 0x2a942398b65073e 0x7221e2c1351012))) (q (q (w 0x1d3429985390aa6 0x202c1e289e50b7a 0xbac07d80f907ba 0xd341da83b908da) (w 0x11cc4098b651266 0x11e440684870f5e 0x4d4404880f154a 0xd1c1ee8b708883)) (q (w 0x47c06c846d08d6 0x1afa289cb7900b2 0x16842f2844d0632 0x12ec1cf8513103a) (w 0x1cc43188a190de2 0x24ec54989750dba 0x172440a84bf123a 0x11cc40388111026)))) (q (q (q (w 0x11e4406848308fe 0x205c40f880f154a 0x144e09a88091016 0x20742d084390791) (w 0x12fc5498a190b7e 0x202c28985c9102a 0x120c23f88071022 0x207c4078aa508f2)) (q (w 0x2b3439d43c9902e 0x16f440e85a10b96 0x2034241847f09c2 0xf244078aa508f2) (w 0x206c000881f0882 0x186c18c899a8a27 0x324209803b09d2 0x11ac06c8a8f023e))) (q (q (w 0x162c2c4809d078e 0xccc29685270bea 0x1bc425d839f169e 0x18c4366820f1432) (w 0x24ec54989750dba 0x144c40a84bf123a 0x11cc3e688071022 0x11e4406848308fe)) (q (w 0x4d4404880f154a 0x207c22083c9102e 0x2dca289c81b0002 0x163c4ef8a8f0072) (w 0x624205840f05f6 0x2a4c4ba8a190de2 0x1bf42de8815097e 0x2794215899b0d42))))) (q (q (q (q (w 0xf242048513085a 0x42b18441102e 0x11fc3e688071022 0x206c4078aa50906) (w 0xf262e28001903e 0x2cb2220cb37082d 0xf1c23580d90dd2 0x24ec31886cd0882)) (q (w 0x203400083c91016 0x11cc407881f08f2 0xf244058747154a 0x2c745524001901e) (w 0xf26000880d101e 0x2492220c2e51629 0x24f43744513873e 0x172440585cb1006))) (q (q (w 0x11cc1e3846b01b2 0x2a1a35fc3c9154a 0x172c401893b0d9a 0x1afe35f85c91016) (w 0x172435f85bd13c9 0x15dc40c46bf901e 0xbb427485010aca 0x149c1cf839b0a76)) (q (w 0x83c37884bb16ba 0x2a4c4ba86dd0c62 0x205c25f891d1276 0x119c23589330666) (w 0x20245528473101e 0x1afc40a83c9026a 0xe7c23247039036 0x83c50c84bb139e)))) (q (q (q (w 0x12fc48e8a930dba 0xcb45ae473b902e 0x12ec20f86e7073a 0xf141cf846d1016) (w 0x11cc4078b65069a 0xf2409a8809154a 0x203c381873b0e06 0xf240008aa508e6)) (q (w 0x1afc40a81351012 0x27a458747039036 0x4d44048473069a 0x2a9435f874d0792) (w 0x17645b684e88e77 0x266c34c864b089a 0x202c2df881d0872 0x2b043a388071022))) (q (q (w 0x25d41078a190de2 0x1cec40b84bf1526 0xf2409a844b101e 0xfcc40d86bf102a) (w 0x171434ccaa50e06 0x25dc23284668e07 0x96239dc375068e 0x11ac2ce80a50552)) (q (w 0x24ec3188b5a8553 0x1f3c182839b00b2 0x1194175846d069e 0x200c15483df07ce) (w 0x202439d88130b8e 0x203c2898609026a 0xf142648aa508e6 0x1c0c40580010d32))))))) (q (q (q (q (q (q (w 0x2b6a09ac6bf0792 0x16bc40e859f0b8e 0x2ab40008699026a 0x203c542880f0e06) (w 0x4d61e884168003 0x27aa154c3d10829 0x259415143c5923a 0x119605889de8793)) (q (w 0x2b72289c51d15b9 0x1a66289857d0462 0x186440c8617103a 0x17c235fc613103e) (w 0x8c45758ad90b6a 0x144c2bb857d0ab6 0x1c0e05c87108b6b 0x206a388ca6715b9))) (q (q (w 0x16f440a85bb15fe 0x153c21f88171016 0x144c388853b0ab2 0x185c40e8813084a) (w 0x184c40f86191032 0x2bac30185f08e77 0x1cec28987110ab6 0x206430b881d1012)) (q (w 0x203c309881f0c32 0x2e4532473b901a 0x180457585f08e7b 0x1cee39d80008c03) (w 0x9e2363caf90d8d 0x1b1457847478d0a 0x206c40186dd07a2 0x11ec2dd85c1096a)))) (q (q (q (w 0x202c3c582c70f5e 0xe7c1da843f165e 0x203440984250d7e 0x184c40f8617103a) (w 0x2b723d7c6191032 0x1f3628985f1052e 0xed41dc82eb0b66 0x207c3d785b50f9f)) (q (w 0x1864309881d1032 0x1cec00088130c2e 0xfec531473b901e 0x1ebe2ac854f05d6) (w 0x204639282431459 0x23d428987af0e21 0x206440f86bf0652 0x185c30c8613103a))) (q (q (w 0x203c39d80011026 0x1ebe309880e8d7f 0x207c30c86991031 0x1a6600087af101e) (w 0x90c29387070541 0x201440d8803097e 0x3642dd85c1102a 0x11ac2de82b50666)) (q (w 0x14ec40b83fb08ce 0xed4584832f05d6 0x18643098819103e 0x1a6419488f5101e) (w 0x1afc39d80011026 0x207430b880e8d33 0x1a6600086990d7f 0x207440c85b5103d))))) (q (q (q (q (w 0x16d630b86190c26 0x1c1e00087af103d 0x1c442ac854f1641 0x144c3e685af0b66) (w 0x1c442ad86008b5f 0x186440c85130b5e 0x1c1c34c8001101e 0x144e00086bf0e76)) (q (w 0x16d440c87cf103d 0x203c40986190c26 0x434c85130d7e 0x144e37184b68003) (w 0x16be2d485a714f5 0x1e322d9c0e508b1 0x70c15645b5885e 0x131e26385388c03))) (q (q (w 0x29ea34cc1a50405 0x2962287c50d0a1e 0x3ac31346bf887a 0x3b431246e381ce) (w 0x9a4156470781d2 0x3c00687d28e23 0x894100473b905e 0x1cee004873a8f5f)) (q (w 0x8023e6c12f0f19 0x1d410244f589ea 0x201605d878c8f9f 0xe72409c2270405) (w 0x604103481f80f6 0xf453f492182b6 0x25060158206927b 0x29e23680a708cd)))) (q (q (q (w 0x8124b2c0bb1375 0xfec23549bb844e 0x16742e744018802 0x269c58049cf8992) (w 0xdbc1aa49a787a2 0x111a4f2c5390a6a 0x2cf2222c44505c2 0x20bc39d444796ee)) (q (w 0x27a651f88388e77 0x8124f5c43d085e 0xafc39d4a2d80f2 0x13f40c04a618586) (w 0x2a160cb818094ff 0x2a1e03b80730fa5 0x152552c1790401 0x20ea02ac10f03ce))) (q (q (w 0x128c08f410f8e6e 0xc0c17541e781c2 0x164c1ff85b6955b 0x2b360b18206956f) (w 0xc2618480770735 0x162256dc99108d5 0x86c4ec47338e66 0x2e43cc4add82aa)) (q (w 0x2b961b583c295c7 0x11c423683fd1671 0x70459243218642 0x51c0a2820695d7) (w 0x21140d788ac95f3 0x267e4cf82a095fb 0x14ca511ca23053d 0x9ea584c53916a2)))))) (q (q (q (q (q (w 0x19ee0b6867b11fe 0xe6247fc2ed09dd 0x14e2190c39d0642 0x59c50a4b0f869a) (w 0x84c3b44b1582de 0x2c86121858c963b 0x2a9e1698aa705f9 0x7d22c6ca190b19)) (q (w 0x90c13a4b278ce6 0x188431b8052965b 0x18de0f4856080a7 0x2382511ca2303f5) (w 0xff42364b2f8766 0x11b259bcac707d2 0xff41f44b3988e6 0x2d3e0b688aa967b))) (q (q (w 0xe6a15dc3050575 0xc961dc8a5d064a 0xa7a537c39f14dd 0x9a412f4b518472) (w 0x2d4e191830c84bf 0x14e25aec4bf0b15 0x1db25b2c53506de 0xe325b4c06d00be)) (q (w 0xea42b74b6d85ea 0x19be33781fa96e7 0x263a5bbc06d13bd 0x2d3c415498f82da) (w 0x239454e87c4969f 0x2dee065841696f3 0x1ed25bec12f0f2d 0x1f125bfc83f01be)))) (q (q (q (w 0x12da5c0c84f01be 0x154c29a4b83890e 0x29960658a64970b 0x2a2a5c3c3a50715) (w 0x18dc29a4a8b8c32 0x26b435b463796ca 0x114e229860c935b 0x2e260da86250cc9)) (q (w 0x1a8a5c5c2230efd 0x1a8e462800d0012 0x2e3610e82190011 0x2e3e10e82190fe1) (w 0x212400680090fad 0x51c0a282008faf 0x2bca5c8c00d0012 0x2bce1018201008e))) (q (q (w 0x2e423ebc00f0fad 0xdd45054b91801e 0x17a25c9c5790afa 0x64c10045e98e6a) (w 0x7a430447358332 0x2b762ad8adc972b 0x2e5e1d383b310f1 0x2e6623c847b0f95)) (q (w 0x2e6e3e4843d0f09 0x2e76451843d0f2d 0x5825cfc54f0af1 0xcec1c34ba18dda) (w 0x1ee424388a49747 0x16843bf4b999732 0x16844504ba58f06 0x2ea612e82ac974f))))) (q (q (q (q (w 0x4d25d5c2f51049 0x12fc41849139226 0x23c1bb8056975b 0xabc00740898112) (w 0x27921bbc219043a 0x70c29c49e58386 0xabc39a8b90975f 0x2e644f34bb18562)) (q (w 0x2ece14b82d093cf 0x7fa3e7c1770f9d 0x2ed610f817700ea 0xf0a5dbc20f14d1) (w 0xe9425c4bb985ca 0x81402481ce9777 0x64c0aa8735177b 0x140c2b54bbf8332))) (q (q (w 0x2f0e1368a369783 0x80a5e2c5170af1 0xef409d4bc780b2 0x2f2e19d845a9793) (w 0x11aa1e0c3c105d5 0x1ccc2744bcd81f6 0x2f3e0d785288e67 0xe624c5c4331315)) (q (w 0x185c4754bd1869a 0x12d24d8c9b1116a 0x2b7e23d8adf1236 0x1d5a305c42f0c16) (w 0x1e3a495c4bf1256 0x2f564298bd38866 0x173440e84331015 0x200e401878b0b82)))) (q (q (q (w 0x2f5e3c685cd0f29 0x2f660ae81e913b1 0x22ca49bc42d126d 0x2f6e49b87a7085e) (w 0xb42498c9311105 0x2f7e10e8bdd8522 0x2f865ed89311121 0x21aa5f1c33b11bd)) (q (w 0x1e825f2c793085e 0x22c25f3c8ad085e 0x8025f4c7a5085e 0x8125f5c2050092) (w 0xc925f6c19b032e 0xd6447b432585be 0x14745c9435985be 0x2c2e0938b0a97df))) (q (q (w 0x136426481791721 0x11cc23589e697e3 0x8c4115873a97e7 0x20d41d2882497eb) (w 0x2fe6022805697ef 0x20925fdc0df0f61 0x20144134bfd80da 0x1a94032862697ff)) (q (w 0x291626c8a449803 0x132a523c4d9148d 0x7941c844cb89b2 0xe4626e855e83cb) (w 0x24c22afc02b14fd 0x128c55e4931926e 0x251e3088946926f 0x1a523f8c00f0fe1)))))))) (q (q (q (q (q (q (q (w 0x184448846958c1e 0x2af62538b7a94ff 0x2b7209ac49f0269 0x128c5894add82ba) (w 0x2b4e2548ad29627 0x2c024a2c4a31289 0x129c57b4b018942 0x2dee010800095ef)) (q (w 0x2eea5adc4a716b5 0xb545aa4bbb8c32 0x1d66250875896ab 0x182a5c4c13f1711) (w 0x5545f7460b824e 0x24be30a892e9807 0x27e252bc60f14ad 0x186455549f985be))) (q (q (w 0x2a262538a889557 0x269a53dc4d514f5 0x134c28749a78942 0x16be26a85ae8a1f) (w 0x1ff258ac13d1629 0x129c4b247fd89a6 0x2a862538aa092cb 0x1d8a4dec4a71379)) (q (w 0x1c06847638952 0x186454140cf819e 0x2a0e24c8af081a3 0x2e1a154c49f0551) (w 0x126c5dd449f8936 0x2bae0058aea95e3 0x1fd2555c49b1555 0x129457f47f58942)))) (q (q (q (w 0x1bce30a86f295ff 0xbd41d380630719 0x18ec0374b878932 0x4ac3e54bbb8c42) (w 0x21243eb4c05916a 0x1400381008faf 0x302605c878e980f 0x11cc2354c0b9042)) (q (w 0x303e25f84ea981b 0x13de01584f71509 0x1e0a608c2c11721 0x1ed2609c87f074e) (w 0x73a60ac75f074e 0x305e1008beb03be 0x13b260cc2df1415 0x58c1024c1b85ea))) (q (q (w 0x1bb42614c1d80b2 0x136c26e8578983f 0x21fc17a88d69843 0x5ec0ba89d89847) (w 0x9f42e3825e82f7 0x1482011c0070046 0x265c53f425f9832 0xd6418645218dbe)) (q (w 0xd66028861c861b 0x23aa60cc04d15e5 0x1dc2612c8d70a06 0x1440e44c2788f6) (w 0x21ba0e4c5350a66 0x1582614c7730752 0x239a615c53516ca 0x2be2616c8d30a06))))) (q (q (q (q (w 0x2e340068af9801e 0x1a5a617c219043a 0x8645c6800d001e 0x3c36d4c31843a) (w 0x30ce4648009001a 0x30d600283510c39 0x22c444a81351105 0x223c2d08892986f)) (q (w 0x30ee19d852c9873 0xca61ec1bd0401 0xdac3d640338662 0xdee1bd80568663) (w 0x2e4261fc0790119 0x1d52620c2b1055e 0x14c41ca85710772 0x15ec1c985328a63))) (q (q (w 0x14c63f385310eab 0x23323f3c3d10b11 0x233646488c50b42 0x1b6c4b685a10d45) (w 0x2334004800d001e 0x34007814a919b 0x23824b6c4d90012 0x228a621c8e50b42)) (q (w 0x20e2622c7c908fa 0x140c2f34c478b42 0x37406d86269893 0x312e05b862681b7) (w 0x251a626c353158d 0x10cc09a471b8e36 0xc161828396989f 0x303212fc25f1725)))) (q (q (q (w 0x183c5954c0d878e 0x31465e4857c9657 0x202629c21d1549 0x315629c86350726) (w 0x2ac262bc0fd15e5 0x70c6294c59869a 0x143c21885e498b7 0x9da218c60f14f6)) (q (w 0x21c0404a7b8486 0x9ac39a896c98bb 0x3400787888e6b 0x1e263ce80090f3a) (w 0x3c00680090dc9 0x240a346e5917a 0x243ed4c5f801e 0x1f6e439800f001a))) (q (q (w 0x318643a816d1049 0x2514631c0df0f71 0x32c4024c65823e 0x9ec209858e900b) (w 0x24a44af89f509de 0x5b414f86910d1e 0x12fc3d78ad9035e 0x51c34b8a070dca)) (q (w 0x1f5c121896d028a 0x51616082b5058a 0xba426d84430be1 0x24209c2e309be) (w 0x2b6616282c10b7e 0x1a8c0a284130019 0x16fc3ef85bd0b76 0xb1416085c10e76)))))) (q (q (q (q (q (w 0x104c0074ad995b2 0xb0416285bf15b2 0x2b6625f889a8827 0x319e437833b1129) (w 0x104c28e860314cd 0x21dc17a873e98d3 0x16fc4678c511116 0x1f0c3d080df0b7a)) (q (w 0xb1c15a88ad109a 0x8c428e8bb3173e 0x11ec3814c6b8826 0x1c0e4408a3f0676) (w 0x269a636c5bf0e7e 0x1e5c3d287950676 0x1cfc63687b6934f 0x2bfc44a4c6d8b7e))) (q (q (w 0x1eda637c8b11106 0x31bc63682f50e06 0x1e4a381c5bf134e 0x21b43da870115be) (w 0x842e8870310de 0x226c30589bc8e03 0x1f044fb88ab0f3e 0x318a305c5d10e02)) (q (w 0x182e305870181de 0x210c4208aff107d 0x298c30588511096 0x181c1cf844307f6) (w 0x2784628853b0ab2 0x16fc21285790afa 0xb1c15a85bd0be2 0x2ecc2dd8125173e)))) (q (q (q (w 0x31ac20982310a3a 0x5143ef441398d2 0x3c004873b0d46 0xa5426e855b001a) (w 0x16ec20982970526 0x15e20a2c5bd0b7e 0x104c2f781450596 0x104e6108b90828b)) (q (w 0x15660b181a50401 0x10bc09a89950969 0x2e43ca45ef817e 0x6bc419460b8196) (w 0x185c56247039042 0x1e9430b86be932b 0x25ba35fc0211162 0x269e006800f0012))) (q (q (w 0x80a4dec6171249 0x27860028025039e 0x210256fc0e10f65 0x2ffa57fc78f0176) (w 0x2e43cf460b8c16 0x1dca628c16d17ff 0x42631c12d025e 0x22a44d34c69801a)) (q (w 0x3c0048696934f 0x1a8a34bc8b9001a 0x2c9c30646a3801e 0x31ae1de857c964f) (w 0x9e2636c6110ead 0x37c5854c6f8196 0x31ce120827a98e3 0x99c0a74c758126))))) (q (q (q (q (w 0x21ba63bc4d7030e 0x1b4c5894c7980da 0x31f63668c3698f7 0x233a590c3d11641) (w 0x7e44a4883302da 0x320629e8bce98ff 0x1b821e4c3c908b5 0x5dc10246e18c86)) (q (w 0x321623f86a09907 0x151a643c3ab0d49 0x120c3fe45478756 0x120c23f86a49913) (w 0x32361a985389917 0x3212546c4391519 0x1bac0b04c858906 0xa1c1418628991f))) (q (q (w 0x324e5f0874e9923 0x176e2b585db0bf1 0x27ba64ac3e70c55 0x1645b349ef80ee) (w 0x152e1b3854a96cf 0x14a24eac07113a9 0x11e425c4c9788c6 0x326e1a680a69933)) (q (w 0xacc53f84870f6d 0x327e1a68026993b 0x3286039834f0731 0x2a3a651c0eb0c35) (w 0x77c5c94ca58c16 0x325c6364ca7978a 0x3bc53c4ca98a7a 0x32ae199834d1102)))) (q (q (q (w 0x1a324f6c50113d9 0x26fe44089bf01de 0x9e21bfc37f09d1 0xb0c3ef4cad8c16) (w 0x223451a876e995f 0x28d610482250446 0x1a6615180590d31 0x1641024cb1823e)) (q (w 0x286c60e89529967 0xcb451a87950c16 0x1d5c4f1860d0d0a 0x15fc5008883104e) (w 0x280250dc5c31112 0x21042bf8a1b0c1e 0x28d60b182009437 0x32c250dc0211435))) (q (q (w 0x32c6306832d0c66 0x15243528667036d 0xa7c1f98483063a 0x2b144a3856f0ada) (w 0x3ac4f18633124a 0x1a34636860d0766 0x221442c80211106 0x88c446876f0c22)) (q (w 0x90c0f68209044a 0x6de420888f104e 0x9ec02c816303fd 0x6943ca860b12a6) (w 0xcb43428633053e 0x8444186130c1a 0x6dc413888f0486 0xafc65741b79082))))))) (q (q (q (q (q (q (w 0x6de50d81b68ccf 0x220c4a3c12f0f29 0x32620dbc1b71437 0x2b12636c6110766) (w 0x8444183b3090e 0x31c30d4c998c22 0x32d65998990995f 0x2d0265bc0251509)) (q (w 0x2a4c3468a1901b2 0x846494b41937e 0x32e6121868c9927 0x86410e82c10fbd) (w 0x2efa65dc1b71126 0x224a65ec19f173e 0x32c265fc1b7058e 0x251c01080df0c2e))) (q (q (w 0x32fc3db88911106 0x3122658c8411976 0x846524cbb8c2a 0x251c0a2888d0c32) (w 0x1edc06f8cb11106 0x21040db8893058e 0x251e4b3802c836f 0x13ac27783150a29)) (q (w 0x90463a868c8a2b 0x31aa63ac60d0d0a 0x1e52652c2350a02 0x8d46354cb192a6) (w 0x5940eb8a14997f 0x7dc0fd85fd02d6 0xc84236805908e6 0x36407780eb1102)))) (q (q (q (w 0xa7c5a882a30482 0x1f74443888510b2 0x13ac2d38c889983 0x5b42fc85fd129e) (w 0x14e4444853b097a 0x6940d384c70a6e 0x1f7442c8cab1982 0x1b465844c78c26)) (q (w 0x202c41384c710d6 0x24ec36a86311122 0x1d0c30686330ce6 0x844ba86f1123a) (w 0x131e44988830c26 0x3226143816504e9 0x131e42081b7098d 0x1dbc13c8139155d))) (q (q (w 0x7ec104805f022e 0x170c444816d03ea 0x6bc15180df0f6e 0x202c41384c71116) (w 0x18cc3428673036e 0x224c44186130c1a 0x9ea263c8410042 0x2d02557c1fb022e)) (q (w 0x30e41218b2b08e6 0x209c44884c7111e 0x220c30980211082 0x32ac19044c79126) (w 0x221c02c806d10d6 0x32c4077888101b2 0x32ae2e188889683 0xb2651c0e71945))))) (q (q (q (q (w 0x24ec36a86311682 0x6bc445860d0c66 0x223c309824308a6 0x8444184c70b76) (w 0x224c0db880b104e 0x30465744c79082 0x32be0f9827a9683 0x6b40b581651425)) (q (w 0x28e413c4cb1834e 0x330e23c85fa9983 0x142a662c1af08a5 0x9045098627183e) (w 0x331e5cf888c983f 0xa8c0fd81171981 0x331a664c16d1983 0x13b410485010a06))) (q (q (w 0x331e00b801d03f2 0x22340fc8209173d 0x13bc28085030036 0x324437684c309d6) (w 0x69c60f8cc704f2 0x21644458cc9035a 0x307e0b687dd110a 0x2852660c1af1981)) (q (w 0x6b40d38283198e 0xa7c644827504f6 0x5b43ee888510b2 0x331c1218c1e998f) (w 0x1a143788cc11116 0x25d463a89670ce6 0x307e0b68a930c1a 0x2cb263ac6171956)))) (q (q (q (w 0x168c2c54a399472 0x32ae375814f0982 0x5ac65580e70c49 0x32240d681a71472) (w 0x90c0168cc5053e 0x28643428c75111e 0x307c549860d12ce 0x21043ee888510b2)) (q (w 0x131c0db880b104e 0x220c44886170042 0xd3424f886a9473 0x6944df85390666) (w 0xa7c13d81171116 0x1d34121802d198a 0x259c34285bb111e 0x24ec549860d0d76))) (q (q (w 0x186441384e102da 0x21044fb8145111a 0x6dc40585d10042 0x6de44184c71472) (w 0x131e03480650c49 0x32b24dfc54f0af5 0x13419049f78d0a 0x6da51cc5390c6a)) (q (w 0xefc1e04c1f8b82 0xf060d7829e877f 0x80263ac2211979 0x12fc2c7417b82f6) (w 0x1c3e387854c9913 0x12fc549820f0a59 0x32f637f8514995b 0x2f3a660c06d1289)))))) (q (q (q (q (q (w 0x2d9c2954cc7841e 0xdc0ec805296cf 0x17f405980b706d2 0x265c53981090546) (w 0x1b7c19686490c66 0x199a01bc0df0dce 0x199a029c1b70522 0x14e02982d1045e)) (q (w 0x2de3e385a10f95 0x228a084c9b90499 0x31aa0ecc8eb08f2 0x191c078424d8a32) (w 0x24fc0fd40f18c42 0x1f410243698242 0x1cec28e88348c8f 0xb4c16b841a8c93))) (q (q (w 0x7c410280008dbf 0x7c6104805902c6 0x4260a080990211 0x300a49fc2ed072d) (w 0xec464549b98386 0x56a664c4b70976 0x1ac0784ccb80f6 0x7845e24ccd80ce)) (q (w 0xe8c5364ccf83d2 0x81a536c2ef0856 0x1645ad4cd180fa 0x20c428b883499a7) (w 0x1db41d2877c99ab 0x384528476d972e 0xecc21688e294a3 0x22ba66bc4b9096e)))) (q (q (q (w 0xe9c4364cd98c22 0x336e25b84bb08f2 0x15f2489c4791225 0x33761de851d0466) (w 0x48266fc7e101e1 0x338e05d8ce180da 0x116262fc00d18bd 0x40a206c6d5081a)) (q (w 0x1df2672c00f001a 0x1a46004ce780be 0x79c1eb83ed06ba 0xc5c196845908b6) (w 0x2b143068a59134a 0x1166070847b1526 0x296449d840d151d 0x294623d8a50881b))) (q (q (w 0x2a3c366844f082d 0x1a8a600c93b14b2 0x11e43b846a3918a 0x33941564ce98f06) (w 0x12043524ceb98be 0x3bc2064ced890a 0x33be0d78a94881b 0x33c644080cb1051)) (q (w 0x79a679c1a503f5 0xd7422d4cf58c62 0x11dc5498ac5134a 0x1edc22c888e934b) (w 0x216444287dd1102 0x33ae3f88cea99ef 0x31a6004800f18d1 0x208267cc4870f8d))))) (q (q (q (q (w 0x28a446e4cfb81de 0x33631f80cc9453 0x9ea119c2330499 0x5b460d424d9422) (w 0x28461e88a5e8c7f 0x21e252fc2f509dd 0x1aba60dc8770a7a 0x1abe0068009001e)) (q (w 0x34004800f0d4d 0x22fc432860499fb 0x7a45c946058fe6 0x11cc2374cff8af2) (w 0x340e1e5869a9a03 0x1172152c1af0549 0x317a682c0ed067e 0x303a0edc19b03b6))) (q (q (w 0x51446e4d0782da 0x25b2684c8df11b2 0x1d7a685c2c50582 0x2392686c12b0262) (w 0x2362687c6190c26 0x20fa688c84f035e 0x6bc5114d1380da 0x2c7658e884e9447)) (q (w 0x5424a3c9470c99 0x2ec6004d1586a6 0x243f14c01885e 0x24923f1c00f001a) (w 0x2ec3d34d178766 0x4bc09587849a33 0x34762a78b6e9a37 0x234267ec8c119f9)))) (q (q (q (w 0x10f443e4d1f85ea 0xe944924d218f26 0x228c07788529a47 0x1f8e44c87e29a4b) (w 0xe9c3c0843d0eb9 0x349e25b84b91a42 0x23aa634c77718d1 0x294a694c7a9087a)) (q (w 0x1f22695c79316fe 0x121c43f4d2d890e 0x11e46094d2f8f6a 0x1f12698c4bb096e) (w 0x34a2699c8e5090e 0x224a69acd2708f2 0x23aa69bc7a9085e 0x34d46984d2d9a5a))) (q (q (w 0x8bc09c8bb29a63 0x34e609c82d09a6b 0x12e469083a51209 0x1d72482c923096e) (w 0x2572491c131025e 0x306c43f495d8522 0x34ee52b86a29a43 0x1b4e08f86d31795)) (q (w 0x25d4547898515cd 0x26144a14ae78176 0x2c224a1c97513be 0x27f42bb4d3d869a) (w 0x17924fec5e50a02 0x25d448685f70aca 0x4bc5bb887e9a7f 0xe7c4a14d418176)))))))))) (q (q (q (w 0x4bc5734943924a 0x1f8a548c12f1522 0x250a3f1c2c3057e 0x10bc5484ae7825e) (w 0x350e5bb886c9523 0xd8c48683f7088d 0x25d4281892f075e 0x722223c9bd14b2)) (q (w 0xb143a68d458a9e 0x261c4834d478b96 0x20fc436887b026a 0x10bc0978a9116ee) (w 0x30d26a4c5c70176 0x10bc5734d4b8c6a 0x350a573cd490176 0x10bc0978d410e6e))) (w 0x244c4704d418176 0x3502489c8e5113e 0x10bc0978a911286 0x2a4657382b50176)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,95),(17,6863017558367844556935),(19,114363102478471),(20,788221204657979531),(22,1414193508872806426),(25,128104380047494),(27,3936255772883612713417317975465829871642681360),(41,7896044221049846505558),(42,544755278406032920444406988938),(68,435806883542358030672054009992),(81,199565320208410),(83,120960977551507),(91,9298248970029465772060),(102,118477903405421912725274630),(103,14362787991),(104,13577312604388663763017),(109,15089733908563463725062),(120,1825580289944514897476308764278790),(132,282270278373146871828672757766),(135,76169041687463665823301664),(140,1085492868750647503),(141,316941969902744220258340618254),(154,12618090910408166268950),(162,16980582641),(163,94018043199622),(164,98416089710726),(165,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,95117554827398),(173,96218677321870),(176,194621209362531),(185,10847144907794660253702),(189,614091105974070521880817033386),(191,139104060407989),(192,1035927981128999046),(196,7302553858654636807934968194465862),(218,10994520702001000833034),(219,117660227911766),(220,10994736881380184383498),(228,8707921672960638042284),(229,1053944579064430763),(230,1053937981860438154),(231,1053944578930204810),(236,9298276025712023183453),(237,1049464069583937707),(242,130307833077937),(243,1288079523354746894),(248,51680335159311),(254,11142315338119445266446),(263,3416427),(281,1085494517682217105),(292,11289668611578937106450),(293,11289920813158069854226),(294,16624574905800796888285198),(298,1094477526070542490),(300,102266796662930),(301,1089973376620331187),(302,1089971177462849682),(303,5111781311226231937892171847663784),(338,11585037213481465954351),(340,12618090910408166268998),(349,1085481323139809415),(366,14794739153262386675778),(382,12027664488512367419398),(383,12027736546106405347334),(386,7674777890850203615367),(388,968388282986668167),(390,4746653365566915461945481910894726),(400,8412701699742960402574),(402,9298244509316563935374),(406,3547423),(407,9335137998015148269772),(408,5111781311226121239412233515655368),(410,2028466290842674116885172300431366),(414,157783878352922),(416,12175256455500821782538),(417,12175328513094859710474),(418,12175328519691929477130),(428,69521130766643865874161798),(436,28411490944058791521599502),(438,1062978719844114637),(443,1026923531257372819),(445,1067447680156934282),(447,108202698242201285848326219),(456,1135037413930541228),(475,1026937277300465809),(479,1085492868750647441),(480,1414189110826254383),(482,38690090848697360352739384),(484,28413151371721600143802394),(492,12470404365078758055954),(493,12470512453668838203410),(512,120411087610010),(518,316941969976585272188394233888),(520,8892375592454631850127),(521,8892141388229699272872),(526,11745468558),(528,788222854663643278),(529,35063092006408789468790858),(536,4192710258614144095408718211193115768867061794),(543,1121521666105204940),(544,9335169527061703000269),(546,16644776150),(547,1427416492866838577283415079489927483971092512),(548,16644776141),(550,916177787583101432530488442964),(553,576512433309761578),(556,174243681544441050604823563028229368578077),(560,1044962122311188519),(561,3481963),(562,680113918785617934),(583,1026942225773822109),(590,563003285842821152),(591,12322934001327489499150),(600,114363101438023),(608,194620672491619),(609,194621209395299),(610,16242262243),(611,14942159963120948363279),(612,15705358563),(613,1859799),(614,136355079839911),(634,1049465718582927530),(635,128106460790951),(645,13208413748962376736809),(647,2535600816102142132265419658395682),(648,13282160193960348811304),(649,316950432973853928304224698400),(650,891425031574052344718489354278),(656,1589839395522699356),(664,180359078403726419171366186796675605353169521405452422),(675,111225898334040836526579789),(677,2515288693821595332952751874785324),(678,13429788193594314162220),(683,8929215044004330766538),(684,96768767647783),(686,9335151511563212128460),(687,109413622153383),(688,1135039063399170220),(704,1085496717980950733),(710,1878064824006098994),(725,13724936101522781667380),(726,13724936103172250435636),(727,2535600817311215543840439949131810),(729,104575551798932480008347677),(730,819708464468779062),(731,1117027414004367540),(732,16645005533),(749,7708226811946787259666526789640240),(756,2596448045819348736855267885908000),(759,19109620065900255922225256093834280985),(763,4722929496601989464156),(768,1058448728716075162),(770,594245071879327059109264850984),(773,14362787863),(774,28992077918),(781,14351864145614343323654),(782,8486466158039661658246),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(789,990912328639144083),(790,76170997632377407489564826),(791,2973999),(792,3514655),(793,3547451),(794,129207784038539),(795,1135039063265132714),(799,108202698242195238399959087),(801,3449113),(802,3514649),(803,932341891634348167),(804,75264229273503114548084790),(805,3187027),(809,963867632808181806),(810,11142297321521979711530),(811,14499591230488700059682),(812,14499591248083033849922),(813,3187043),(814,1058448728581857446),(817,3186987),(819,117659019747414),(820,13872496542762679066649),(823,4722789847075960176654),(825,3547439),(827,3186995),(829,31131869222130632009891854),(831,8892393606303452627088),(832,8633918497494601515146),(834,3547447),(837,3350841),(838,576512433309761562),(842,1711436585998639196),(843,1035926881885814886),(844,11585348008035242688527),(845,2028448957264014187361744988487686),(846,3219787),(847,14647165200672710262850),(848,14942313105852063088706),(849,1089970077414260850),(850,15052993570294320398402),(851,1080944184179867760),(854,3187019),(855,8412526040113757782044),(860,3481935),(861,3514703),(863,1089937637928304672),(866,3383639),(867,1544798451580813394),(868,102266259726474),(870,3514711),(872,3383643),(873,264947581558443103175523385358),(874,3514715),(875,2515266406971510306941989988876316),(877,1116972981198831736),(879,1540282755446235158),(880,2892057),(881,15089733922307694616582),(882,1053941280395296874),(884,1288077325875019802),(887,2941243),(888,3449191),(889,4103505916690493054526937070523963172245274690),(896,119857236893723),(897,8633913996085943459883),(898,9298086821201158496334),(899,14942272563556993163270),(903,2515296122368525333366585419956258),(904,102816485294234),(906,3088753),(907,38690238422652149052342320),(908,1950088878576943126),(909,13023964328121953026096),(910,13208332681418425950255),(911,96218408665137),(912,1058466323049865370),(919,391845605993062425),(921,35063091988392191936053318),(922,1022418831984132266),(923,563003285842886688),(925,819754099772031030),(926,28411823044005510519136270),(927,436896997308579865),(928,576509136654090295),(930,576529479028686940),(931,1950089428668301334),(934,16242229475),(935,4722911482202540408888),(936,114852675792886373586575389),(937,1544791853705740358),(938,72846488553454369823391887),(939,28455207006),(940,38689869442725882091987023),(941,623994928667413969166757707983),(945,38688983926947801589170246),(950,1080977169931051089),(964,98967590600728),(982,5111781311226121239412233716981960),(983,132502896591014),(998,100062068129825),(999,792729753027223687),(1001,819735405792378934),(1003,837768498281513018),(1005,927840490828922958),(1007,963869287847886934),(1009,119858043002970),(1011,13651113095330339184727),(1014,5111781311226121239412233716990152),(1016,1026919683100868776),(1018,4722848418613416312911),(1020,1085489020191482032),(1022,2454431560583041301546289728946210),(1024,1135006073687965820),(1025,95663484747822),(1026,12214525975),(1032,1670898687632924698),(1033,1085463728873414798),(1039,932356186829086859),(1126,76171477310752275358351477),(1142,783705507583754289),(1143,12322934001327489499206),(1144,196819561537603),(1145,196819561537571),(1146,125359158403281),(1147,113813011112078),(1148,1612398074985767010),(1149,1360113478899417105),(1150,3383583),(1151,1612398074918617126),(1152,1117019159009239136),(1153,136354877718617),(1154,614090802635360566553709608992),(1155,1288079525166710806),(1156,1058459725644046478),(1157,932357836364963985),(1158,3449209),(1159,102261024579611),(1160,14020102025498623565916),(1161,2810223328227299740053708859338616850616680470),(1162,12987084341976047943712),(1163,13872496542763753201752),(1164,1035947773545725979),(1165,2892063),(1166,27717009502),(1167,11437445227251558113302),(1168,8486322025257252274310),(1169,9664471073),(1170,4722803383716452892704),(1171,8855473062466563088465),(1172,3481959),(1173,38689869460746878073749542),(1174,4722911475605470642232),(1175,4464634545523806421080),(1176,14362288217),(1177,1058466873409683663),(1178,1094495120404332698),(1179,1558296054712582203),(1180,8855419025868775497821),(1181,28723642462),(1182,262466865186225991416331493382),(1183,936862535503691847),(1184,896312544523829383),(1185,512545865469466838990804221974),(1186,1288079525166710798),(1187,1292596318933803034),(1188,11142315338119512449038),(1189,1094477525801844870),(1190,1053958323832209555),(1191,1711436585998581813),(1192,1364642366287462414),(1193,1288082823433101326),(1194,1139543212648366288),(1195,10537107514),(1196,129207784136843),(1197,3514721),(1198,132503433453728),(1199,3449143),(1200,3121439),(1201,626466576730762746629197480078),(1202,3247018808625516978190),(1203,3416379),(1204,2580767),(1205,3121499),(1206,124806650757288),(1207,80273610948704),(1208,9298244509318241714379),(1209,1040449725382910154),(1210,28186771550),(1211,1139531116141191322),(1212,1040432131049119914),(1213,3481903),(1214,3383607),(1215,1292563332980850710),(1216,1292563883072208918),(1217,16980418780),(1218,3449175),(1219,2810143),(1220,28413003779752412666134554),(1221,316949224343168704206558650393),(1222,2547999),(1223,38689426680315922522431502),(1224,1139536064883155144),(1225,1117010367546597430),(1226,4464548966684787605536),(1227,3416445),(1228,1135006074023149614),(1229,14315123807345938333762),(1230,1062978718233223343),(1231,2176968032516785356826),(1232,2176963526167573512214),(1233,1035891143395270680),(1234,38689205319406831163146266),(1235,98967590600800),(1236,1418692713071067178),(1237,968388282987126926),(1238,1508763056686546982),(1239,2744607),(1240,16913465473),(1241,16644964481),(1242,136351656714294),(1243,2596388618048186536256528225402902),(1244,623997044324275582642374926505),(1245,1085463728604979342),(1246,4464548966684519170080),(1247,1139543212648169648),(1248,1040449725315760270),(1249,13208413754460270542886),(1250,1085485721589465289),(1251,120410617782426),(1252,1053905541636317280),(1253,74962293209726508034818248),(1254,930969599781064652067789275161),(1255,614092012594657280801826586802),(1256,119857237196827),(1257,136354877939814),(1258,842269899086766219),(1259,28411527860064937077555214),(1260,74962293209726508034556072),(1261,100617059377294),(1262,1035930179346415643),(1263,576512431497592846),(1264,70729023428980979902242951),(1265,3481969),(1266,71032730812578761746538634),(1267,138553096110173),(1268,100063611895862),(1269,819708464468508697),(1270,132502963200105),(1271,1040445877024596103),(1272,1414189110826229786),(1273,8634062630277010899082),(1274,3449203),(1275,15975844238212045660198),(1276,8486488679886492393677),(1277,8634058125027579117706),(1278,7708246653142632420912230480904280),(1279,8486484158686758821927),(1280,8053997654),(1281,7651115062),(1282,111225898279992692725637137),(1283,1139543212648317098),(1284,113812742193233),(1285,1135037413930401964),(1286,1058466322848465038),(1287,1914089222441615402),(1288,4612203985716957077578),(1289,16616688732438838669006218255830958086),(1290,2028404384168011861222355525255174),(1291,2170465435547780508135207559380998),(1292,3416435),(1293,14362001441),(1294,4243016879570600378390),(1295,8633913992245169733770),(1296,12349341745),(1297,3947868971642804027406),(1298,118205889552480),(1299,138550948733084),(1300,9150639005139001606187),(1301,12148146336),(1302,932341891634348177),(1303,1058448728581857422),(1304,927808048926761015),(1305,111225898279992692725645329),(1306,96768768688167),(1307,1139544862318485724),(1308,71032804635591001771688075),(1309,106389641527148872540094481),(1310,8053850166),(1311,16710811702),(1312,1058466322915647686),(1313,13651108582383788974135),(1314,2040035),(1315,1859767),(1316,819734300642893839),(1317,9335079442422691348680),(1318,986406529451647123),(1319,819750799357165583),(1320,316941969976580766935808188438),(1321,1288077324331466777),(1322,626472622171585122908373622984),(1323,4612231017210527285304),(1324,4722803383716721393696),(1325,4722789871818260496410),(1326,9298244509318241714380),(1327,13208332681419566997542),(1328,100066833702966),(1329,8634067138824709456076),(1330,28412966746644430125793294),(1331,132506990739625),(1332,13356005721448725102666),(1333,1121528813870252208),(1334,38689205287875036433350678),(1335,132502963167313),(1336,38689205292379183065022486),(1337,10551960980964577091606),(1338,9298244509316631068777),(1339,85771570913304),(1340,12765709902292852490266),(1341,11437499272096421175318),(1342,6443163671),(1343,1711436585461702748),(1344,1139539913509396685),(1345,12618009843415447429145),(1346,1049465169229701254),(1347,7637771781922016583734),(1348,4464503924086947323918),(1349,13577312604388730871887),(1350,871548477747684348346489184288),(1351,576512431497625622),(1352,55313079050753001128321049),(1353,27918336094),(1354,576512433309696026),(1355,4722789853673566847002),(1356,4722789852024635015190),(1357,4722789871266356789270),(1358,38690238350587407785787421),(1359,12322848430735546228806),(1360,1012721393541574235948188811274),(1361,132503500464273),(1362,1040428282691272873),(1363,247614002861602096447494873094),(1364,38690090763120168722120729),(1365,508960090381549647),(1366,8523422699330979070151),(1367,767614100285683728870908674075),(1368,8486466158589753508040),(1369,1053937981860438159),(1370,13208413754460270772294),(1371,136355885244596),(1372,129758143275051),(1373,990912328638898323),(1374,1540279456911474743),(1375,38689094629935189986861085),(1376,1630361895557636173),(1377,2028384577127457100133599765872650),(1378,4722803383716721328160),(1379,986403780672577675),(1380,1396163716999209010),(1381,8707921672962785788108),(1382,96218677100583),(1383,132506990280809),(1384,100949475365906288218857546),(1385,1288072926284955665),(1386,133053122240658),(1387,12507189738243388162054),(1388,8486484121854260568154),(1389,9335079442422691332250),(1390,9335169526511208620205),(1391,837755298705260571),(1392,12175256455500821782571),(1393,6442901527),(1394,941365585442832528),(1396,2332724719933924086383570313297926),(1397,8929066404873044705419),(1398,9298240006267967611082),(1399,76171182131347190535807180),(1400,12987016787981905813536),(1401,792729753094414482),(1402,114852675792889122835538027),(1403,1540294300318351379),(1404,564555066033151200969620537478),(1405,76473450479738995181469900),(1406,1053944573828915243),(1407,117660226895895),(1408,103367400792108542938767439),(1409,2068998919981883390543564107759622),(1410,4722888963654916227154),(1411,120960976511003),(1412,8670987639222433071242),(1413,10551960978765352484889),(1414,1288114711418036256),(1415,1058470171944542378),(1416,1085496718383251629),(1417,1558314196654506013),(1418,2089335797133173826439968242941962),(1419,67963555842068352477073370509482319890),(1420,93696068076206599713513494),(1421,6775141880085588885621298107613254),(1422,8855274904080005603375),(1423,9335169527061367455961),(1424,111829918476942290041921591),(1425,7627077366491404415415201427030088),(1426,8929066404872709161106),(1427,4722789847626051567654),(1428,1612416766616059942),(1429,563016481593081948),(1430,11437499272096421175334),(1431,8929305058264664907793),(1432,9335169527061367455945),(1433,132506990485680),(1434,132506722107537),(1435,599229175598864247485581377675),(1436,120410080493661),(1437,1058466323519676623),(1438,1089992620221554834),(1439,73148646126798443791212718),(1440,14351864157160289263626),(1441,120960977158219),(1442,70730278001249820706291850),(1443,599233709292125307270466224332),(1444,3724368744495445259213762556098501381221564482),(1445,1085496717980852429),(1446,8929215044004330725581),(1447,1035927976296177703),(1448,1414162722278776874),(1449,1035947225669755014),(1450,262473514573395310948597170186),(1451,921139219441970303187357958226),(1452,1103511116020621519),(1453,1288077325875019790),(1454,13651113095330943262770),(1455,8412701696994047139994),(1456,936862535503929483),(1457,1058470171206344843),(1458,129207784546474),(1459,109415461452963107158966287),(1460,113259361722383),(1461,1094495119531794579),(1462,100949106390486919353589774),(1463,132506990731433),(1464,623997044324487280414646984908),(1465,111225898279992691517685777),(1466,1094477525197996179),(1467,4722789864668481716246),(1468,5111761478491907765276557250854944),(1469,1425454),(1470,119853277724705),(1471,927843788289327131),(1472,1080966175620202523),(1473,871548477895258300936769241117),(1474,1085496717980573866),(1475,100949106403997718168330257),(1476,163425616307353245215308726278),(1477,1089968428347703312),(1478,1026919682966675591),(1479,8412526043962652614802),(1480,8412526042313250930856),(1481,9298244509318241452204),(1482,139104597278893),(1483,1080977166776803345),(1484,1135026963334570077),(1485,1116978476005138460),(1486,1117012560865607769),(1487,1139543212648366256),(1488,224308023312483),(1489,100949253964441708053258310),(1490,9298248963432396005392),(1491,8929205985121787617370),(1492,73146911988722732079726738),(1493,7600878270131204579382),(1494,8486321992267675230262),(1495,1058470170803527855),(1496,8412557572458511982762),(1497,136901010202784),(1498,788223404620783751),(1499,15385147569556775780426),(1500,959381633421082768),(1501,1582191371073917348503010435743750),(1502,70729023428980979902275750),(1503,1053944579802652841),(1504,111225898316026438285582384),(1505,1139543212648267957),(1506,1121528814205984944),(1507,96768768688143),(1508,1085482423054246044),(1509,104576031423286146071388186),(1510,990912328639144093),(1511,13355929156955920621615),(1512,1058466322915647630),(1513,837736057117794362),(1514,1116994968142667834),(1515,5771804696),(1516,9150670554525783662760),(1517,16643727447),(1518,100617126486176),(1519,100617059377312),(1520,16644751449),(1521,9298212923638247186507),(1522,963883576465236046),(1523,128649974718551),(1524,133048558100567),(1525,96768768655499),(1526,128104850071694),(1527,76171514199766510232502441),(1528,70730536080009972552138919),(1529,1135022565288525917),(1530,1085467577835462710),(1531,8855364996965891448886),(1532,918845935957803149),(1533,819740898048262171),(1534,927841582420713487),(1535,126450682748951),(1536,38689205319406831834234905),(1537,9298280541963685331113),(1538,138548935098401),(1539,102265051635847),(1540,102258474147863),(1541,102266795671575),(1542,120406858768467),(1543,13208386729564038815782),(1544,9335079418780842295464),(1545,9298086833846011830353),(1546,7600761199081552486428),(1547,8744810635517526139046),(1548,792729752087707787),(1549,8855491110951476633678),(1550,96768767614991),(1551,136903560478806),(1552,16175112368),(1553,9298194954321929101383),(1554,9298276032309361516649),(1555,8043428987816261165072),(1556,927820695659610193),(1557,9298240006267967209642),(1558,9150675058121249792105),(1559,1026919682966675598),(1560,8486529193589360418918),(1561,1116991675178483832),(1562,8671005660219421343883),(1563,103372086783084842814472214),(1564,9298249001915302977622),(1565,13355924648408021327914),(1566,1058442681200779430),(1567,62871780364736984255660168),(1568,1026923531190263976),(1569,9298249016208954138736),(1570,9150566931049000927325),(1571,9150404784419448447030),(1572,113643749955257346237980728),(1573,123615100178949695544115210),(1574,1058466323049701515),(1575,103367622207080622914215958),(1576,1035858154019414039),(1577,127005338452137),(1578,71032730772026571004960902),(1579,8080516174183870578843),(1580,71032878391039350506381512),(1581,1058472918575866025),(1582,7711666852854114631814),(1583,1026919682631098536),(1584,8486430115490425069607),(1585,9663946777),(1586,86446239585475346231984142),(1587,981897975645864011),(1588,810742502202146832),(1589,1085495067438088337),(1590,871547570758171732196060299281),(1591,1396163716999208998),(1592,10551960980966120595481),(1593,11437247068317056942099),(1594,9335137971074227364009),(1595,14905496164052754554914),(1596,113256140496911),(1597,1292601818639646749),(1598,129666223359703027364331542),(1599,747786514375139103323181146126),(1600,109412398870107956040917039),(1601,792729753027199111),(1602,122408351372412926619615298),(1603,1010193227901060127682560852034),(1604,13651108587333000773682),(1605,123315045737123898500644930),(1606,1058470171944239243),(1607,222109000056931),(1608,123617129618052973334986786),(1609,9150548901257060188216),(1610,1094495670428459155),(1611,1914089222441812010),(1612,64682143544355127275266065),(1613,1058466873409659027),(1614,940899114287883687234563219542),(1615,1058466322915647623),(1616,986402681496150155),(1617,14351864159359312551942),(1618,132505043869801),(1619,623997044324487282614945054891),(1620,4612194984015730294826),(1621,549957784193497929607120731413282958934050),(1622,38689869460746878073782314),(1623,93693780387187691868045327),(1624,2028404386284037923464322595741730),(1625,96768768655375),(1626,76473450484243694521901232),(1627,1049465169229701263),(1628,4722884448507799199770),(1629,13872496542763753201720),(1630,1010267275345448851108805279782),(1631,132506722099345),(1632,10551947481162623344672),(1633,14020102025498824810587),(1634,4722848419710780194863),(1635,15385071005063971299375),(1636,555399311443244053174594868276047936487441),(1637,932341341543014539),(1638,1825612478804273427330400673480719),(1639,136905372786861),(1640,932341341542989959),(1641,1288108114348269600),(1642,9187527987483609186358),(1643,58491062446367912084334588903823769617),(1644,131950053400672),(1645,58490453889899880895847191819340480529),(1646,1121528812259319953),(1647,4421788142752551492939548494741510),(1648,10551960991960700026902),(1649,86441664482188444832104473),(1650,68916815309192502525001883),(1651,1080943082922696719),(1652,9298140877039728304144),(1653,68916815340722098231640220),(1654,123314123386407213708361757),(1655,4722848419710780170266),(1656,981902378725490711),(1657,1360181098864492558),(1658,1932094270068727822),(1659,40213568967672790863403695985217888288),(1660,8928926761944420720733),(1661,837769592356388891),(1662,1080962878159519856),(1663,1135039612953886896),(1664,986403780672307293),(1665,156546505898354161178027518096747805097990),(1666,12765628835850292445195),(1667,108203104088588605979025455),(1668,1053910490579599466),(1669,16980402344),(1670,85771571437601),(1671,138554572284001),(1672,8855491099955487432747),(1673,927843781712404495),(1674,8670956114573656211590),(1675,38689795628729638756548625),(1676,136347495620631),(1677,10469777441),(1678,1139543212648358057),(1679,8855473044873370263623),(1680,9298240005716868702286),(1681,38689795628729638756933664),(1682,1117012566838542363),(1683,7140022261009866486806498192883744),(1684,1135043453861503065),(1685,86445796998759652763746336),(1686,9298275991627162722397),(1687,9298086840441269624910),(1688,58491143595836943107211922425399435296),(1689,9298239962829606887517),(1690,136900540342417),(1691,1135024762163830873),(1692,101166882201745),(1693,4908788834487855891948499601391672),(1694,71032730817082911062605962),(1695,2596457950851521356260047210610769),(1698,76473450479738993033724076),(1699,76473487400253686019449006),(1701,8671005666816961405067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546101,get4 s2546101 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546101 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b4238859b15d9 0x2b9e1cf8a408b37 0x48408e806d16fd 0x14e09c805296ff) (w 0x33a44528b9d19b5 0x289a5cecd271a62 0x229266dc22f1a72 0x1da2698c85501de)) (q (w 0x47402f877101de 0x34ec6194d398242 0xe946994d3b9002 0x350e07c84689a83) (w 0x352643d83a70efd 0x22344448c39125d 0x238261cc89117c2 0x1f026a6c8e514ae))) (q (q (w 0x237a6a7c0b7122e 0x27f26a8c855035e 0x24741cf87310e86 0x2f8461c85a1124a) (w 0x172c50188931122 0x4bc13785cd0b82 0x22424fec5c71522 0x10f46a9c5cd0b82)) (q (w 0x33f469187da9aab 0x35366a688e28fb7 0x249c3be8ba5122d 0x148425b49278f02) (w 0x23a446d87c7090e 0x121c15987b68a43 0x35660e385389aaf 0x14a429d8b311395)))) (q (q (q (w 0x12fc239820f073e 0x29645498925035e 0xad46a288411116 0x291c16288871112) (w 0x17342e385cb1406 0x2a4409781ed04de 0x2a446aa89fd028a 0x2234691886a910f)) (q (w 0x4bc6aa85cd1663 0x2a9a6adc8871522 0x13a43db816f0902 0x1dbc2b2805309d6) (w 0x1bc41d983ab179e 0x296425f83af041e 0x222c5498975124a 0x223c444888d1082))) (q (q (w 0xd3467b4d5d910a 0x2d8c3b78b0900a6 0x3574492839f0766 0x1d3409785cd111a) (w 0x356c6aa837d03da 0x221c54885c70b96 0x2e4a029c9fd056a 0x221e0aa82310a32)) (q (w 0x24ec4ad8d3f0965 0x1e2415f8d1a93fb 0xb440f0875d19b6 0x3844214a91824a) (w 0x1e2267bc7b316c7 0x140c5024d3f857e 0x2f845508cc8940b 0x47c07585cd17ae))))) (q (q (q (q (w 0x247449d86dd0c62 0x1ea43ae813100be 0x1e6c3c387910f1e 0x33262e0805304de) (w 0x336e1618cdb1a7d 0x2f8452c84870f09 0x20c3d48a9119b6 0x14c2e08cc90b9a)) (q (w 0x1df429e8bc09523 0x2d72664c7830ef6 0x336e47088d91886 0x235c4698af5119d) (w 0x17346494af591a2 0x171c3d285a104fe 0xa4c02987a70f52 0x1e82149c2c71522))) (q (q (w 0x30d45844a9199de 0x2a442e5834d0b9a 0x1b43c985cb0e9a 0x1e5c318811f00b2) (w 0x171c3d284591276 0x1e443c3879b03da 0xa4c3c280df1a36 0x1ee2149c0530f1e)) (q (w 0x1e9a22cca73120e 0xa4a3cdc0530b82 0x2f6c5eb47b98566 0x1ee43c2848714b2) (w 0x14c3d485d104de 0x1ee468d40538f36 0x51c29c405380a6 0x1ee64a881f68f37)))) (q (q (q (w 0x34ca357c7bf0d5d 0x296449289270766 0x224a4a8c91d0e62 0x1dbc44687b71932) (w 0x25462e88951085a 0xb941a58aed0aad 0xecc01380109523 0xad40294b09873e)) (q (w 0x121c60a40538526 0x10bc44642939826 0xecc3e24bd78f46 0x29fc44f4c138ebe) (w 0x2f9e5f3888a982b 0x324e3c7842f1081 0x32663c18d1711c9 0x33be3c2842f0f6d))) (q (q (w 0x21f268bc5a1125d 0xca699c78100c6 0x7ac1bd40338342 0xdee09e8c7683d7) (w 0x30c263bc26f1009 0x12945b648b99172 0x2e8e2508ba296db 0x8a251c4a31a09)) (q (w 0x18442a34023804a 0x126e24d8a8c8a8f 0x2f023a8c6130ea1 0x125c6364a8d8c2a) (w 0x281630a8a049783 0x2b0a4eccc2113b1 0x129c5324ac3827e 0x152e26a854a94cb)))))) (q (q (q (q (q (w 0x338a618c1411961 0x129c4c444a5894a 0x216e42d8cde894f 0x17ba387c4d50e1d) (w 0x50450945ef8932 0x125e24b8a509313 0x335a254c4a916ed 0x185c24d44998932)) (q (w 0x284e3098cc28937 0x1c5a250c4a11795 0x4ac24b47178c22 0x29462c08a90892f) (w 0x2ee2548c3a70715 0x336c4684b7785c2 0xecc4934bb991c6 0xff41728b44924f))) (q (q (w 0x317a1f4c9f307d2 0xecc6134b4583be 0x296449289391826 0x2f2e1178bdc9273) (w 0x1dc44518a05113d 0x14f44564a059136 0x179428785f897bb 0xa2c48689970912)) (q (w 0x295c4ba8a931656 0xf54581428b8b42 0x105c20c806900ca 0x2ec252850d0242) (w 0x2f6c3cc892f0bca 0x1cc43f288b310ba 0x2614306832d123a 0x22cc2d0812512ea)))) (q (q (q (w 0x29f44ef448980a6 0x32fc3b94a7d824a 0x29f4036805f10de 0x1cc42d085e50a02) (w 0x2f8402988b5123a 0x22d44588489115e 0x171c02988b31106 0x37c15a88448913)) (q (w 0x4e43cc87bb14a6 0x18c453e805f0ee6 0x49402988831276 0x29ca244c5c10912) (w 0x84c3bd4c138176 0x269a613c1af1a22 0x31b64ae82b1055e 0x311442983d1157d))) (q (q (w 0x10cc3a74abf9146 0x1e244668c330fbe 0x1f2455f88ea988b 0x24b452b8c24957f) (w 0x32c6096875e984b 0x22c445a89e71655 0x4a40f34cc39166 0x1e0c45287cb00be)) (q (w 0x9fc1488c4499af 0xafc1618c32988b 0x337e09387c499b7 0x338e15882af1865) (w 0x341615882af0d45 0x22aa69fc2bf134d 0x2f842d0892f0b96 0x14c45988b5115e))))) (q (q (q (q (w 0x356e0938a729aab 0x35560298d551161 0x35760aa8a470391 0x356c0f08d3f0f75) (w 0x24ec13f863105a2 0x1e644228a570176 0x22c445a8c6d17c2 0x31b64ae88b31106)) (q (w 0x29de53b81271961 0x3554244805318d9 0x16c58a4c6d8b82 0x15045938247047a) (w 0x22b40d78cc51292 0x25ec546853b1aba 0x1d5c3b988ab0e26 0x269c5e585cb123a))) (q (q (w 0x229c45888af108a 0x14c0f6885d1166 0x226a02dc2d10412 0x91e20c813505ea) (w 0xb0415a82c500b5 0x269a02dc48918da 0x14c02d8291058a 0x269a02dcc6d0582)) (q (w 0x14c02d82c512ba 0x17042448c6d0582 0x16e1d48b6c80a7 0x14a1d4c6df10b1) (w 0x1c5448b40538b8e 0x14f44018489951a 0x207440b88150b42 0x8744cc881b1032)))) (q (q (q (w 0x9f236fc1570412 0x73c232c2a708ca 0x276c5f5820100b2 0x5540928b7b02ea) (w 0x9bc02985cb0dbe 0x16423246df8522 0x11960ba89db0402 0x20341768ae71011)) (q (w 0x313c20c8b730ade 0x1cc439c86c513c6 0x10cc28180bb122e 0x16842e5878b102a) (w 0x206440e880b0eca 0x8744cc822f1036 0x1b7c0ab80530412 0x12ec49389128e2b))) (q (q (w 0x24344c286dd186e 0x12ee090864f11fa 0x2bfc13e823708a5 0x2f8461c84bb0162) (w 0x8c09c80810eb6 0x1640d281c30592 0x5d4102820117d6 0x5540ab812516f6)) (q (w 0x1b7c029874d0522 0x1c6a13ec5cb0e2a 0x23743c084990766 0x22cc44888eb11c6) (w 0x14f42d084888933 0x22c445788ad1156 0x249c44f4489916a 0x3264492873108f2))))))) (q (q (q (q (q (q (w 0x2f84092891d14b2 0x22bc68b88aa8977 0x210236fc8b51162 0x24c4492471597a6) (w 0x12ec3ad81250eda 0x309461644bb8e9a 0x37c529471b925a 0xbd43ad883e8e73)) (q (w 0x1b1409a84191086 0x10cc2d089170e62 0x2144427884b15fe 0x214c3c7884110aa) (w 0xa2c3dd47658e9a 0x22d445888af0f32 0x25443c5c85d0fca 0x10b44fe480397c2))) (q (q (w 0x23344008cfd090e 0xac44d386af0fbe 0x22c2404c2b3055e 0x1ce442a45218a42) (w 0x24bc29085a10f52 0x2de445745219a9e 0x1cc45f08c390a42 0x1d0c57a893b0c62)) (q (w 0x250a290c125123a 0x269c3c487db0176 0xafc1618be10fb7 0x49440485210cce) (w 0x22cc69687448a43 0x237429e8cdb11d6 0x148629088eb11c6 0x199e15881c31855)))) (q (q (q (w 0x1d165f084bb0f15 0x1f94458828b0f31 0x1ea2145ca9d10ba 0x18c46a7828b1826) (w 0xa2e48e893b0e62 0x1f142438037096d 0x1fcc43288e50f46 0x20c3b2828b115e)) (q (w 0x4945f08c390e8a 0xb0c25d89a6806f 0xde01b8139057e 0x2afc578875b10f9) (w 0x238c44888e71a5a 0x336c145c91d0dba 0x148433380371166 0x2dec2e581250e9a))) (q (q (w 0x1a5a01bc27d00a6 0x17e43a4890d122e 0x33f43c4853d0866 0x1b943ef88cd1002) (w 0x1f1213ec2af0562 0x310225dc7a31826 0x14c0008c2108ca 0xb3c1668037024a)) (q (w 0x97e12f89d888cb 0x22cc4758d2d0a25 0x1d0c05b85f88a27 0x2112290c91d153a) (w 0x220c3cc87bb0e5e 0x14ec10181a50a42 0x148453e88828dcb 0x14ec09286e500b2))))) (q (q (q (q (w 0xbb45208c228a43 0x29c439f88a5073e 0x215405d80df092e 0x22d444987cb0f52) (w 0x7a412f85130a42 0xb3c09289d90a76 0x289c5f080530002 0x73a24bc03708ca)) (q (w 0x2fac01180810a62 0x2e440ba89db0402 0x125c09c82bf0586 0x172c3a682cf1842) (w 0xb3402984650002 0x11f405b4037806e 0x17e45d385fd0bf2 0x199c13e8ce2816f))) (q (q (w 0x34ea13ec74d043a 0xb44158827f0522 0x2dec5f0827d1456 0x9f602980370b96) (w 0x2f844018d0d0911 0x1e9c099849888cb 0x11944598d2d0f92 0x1b7c686895088cb)) (q (w 0x22cc686828a8913 0x8243a684650912 0xa2e2e58be10446 0x23ac46e8d2d1221) (w 0x35343a1871b1166 0x7a43a68535123a 0x7744bc8be103ba 0x28ac16882c904fe)))) (q (q (q (w 0x24bc45c428b8516 0xafc67e8c33119a 0x86410e828b17c2 0xb0c62244658b96) (w 0xa2c2328a2b05a2 0xdc0298b7b04fa 0xa2e029800084fb 0x41128a2b0825)) (q (w 0x7740bd441392ba 0x574115800103d2 0x14c01b827d0826 0x304c3e040378b8e) (w 0x14e444884b0f3e 0x5ee44684bb109d 0x9f645a842d1125 0x2a9a232ccdf0f45))) (q (q (w 0x1eea244c4eb003e 0x1aac17e4497824e 0x12ee1d98ce88933 0xa82289cb9b0f75) (w 0x49c3e3452181be 0x49c3d345318f4a 0xde2e680368dbf 0xda145c5cd0515)) (q (w 0x69414f46e5856a 0x1cfe5de82008e37 0x1f7a3a2c21d02ea 0x10b44d347498fb6) (w 0x25923b2c7df1866 0x1e2e0928d2b05ea 0x1e623edcb311105 0x34ac3c58b6d074a)))))) (q (q (q (q (q (w 0x28b402c80530fb6 0x5d44ed86310d76 0x2f8409287491276 0x5ea029c13b0446) (w 0xb0449d80530c62 0x1b9414582c5024a 0x14e01b82c7006e 0xd346a580a71611)) (q (w 0x296449c876d08e6 0x22ba0bdc74d124a 0x1db6471888d085a 0x1d2238ac71510a5) (w 0x1d144d38789025e 0xa2c16282c10dca 0x34340bd4749806e 0x9fc16882c70446))) (q (q (w 0x1a5c6198749078a 0xb145ef89a719fa 0xdc02982c10516 0xb1416087650b8e) (w 0xa2c0298bdf006e 0x5ee0b18a1e80a7 0x3172029c5cd00a5 0x8c2a789bf0eaa)) (q (w 0x5d44ed874517d6 0x2e44209874d0522 0x2b7461082c10b8e 0x14c14581ed044a) (w 0x8e2e580370dca 0x332201bc1311475 0x2faa029c5031466 0x4bc3d3428b82ea)))) (q (q (q (w 0x104e0a38c2a8523 0x24fa372c3a516d9 0x2bb40534749873e 0x25dc175478b869a) (w 0x11cc4db47db8602 0x200e238846d078e 0x11aa0e2c1c51919 0x50c2c74809892a)) (q (w 0x1445b0480d8282 0x205e1e88c88902b 0xa2a40cca5505d5 0x774503428b8442) (w 0x5d410048419a8a 0xb9c19848b98442 0x24463038cb48663 0x4641ca49139842))) (q (q (w 0x13c023861c922f 0xd561c98354924f 0xe6a49cc4bf1875 0xf54681493f877a) (w 0x24fe176893e87ab 0x2c524a1c3bd1941 0xd341904951847a 0x2c07f8b3692cb)) (q (w 0x25e60b18bea92ef 0x2666172836f0aad 0x25c24dbc7451721 0x1fb23d6c7ad09b6) (w 0x15da3f6ca5d09b6 0x18aa4fec4db09ba 0x8942be4a3387ca 0x52c0a9841294ab))))) (q (q (q (q (w 0x23c0f1805682a7 0x27c441040578116 0x27f45b8408b9066 0x78e0e08920811f) (w 0x24721bac3750a65 0x183c47244138042 0x305444e491d8c2a 0x183c30888e293e3)) (q (w 0x24ee010893a94e3 0x318c3cc4a7d92b6 0x3941e44abf9246 0x8452c43c98042) (w 0x2b9e1188bb294b3 0x19be010816d0cdd 0x34fa1b9c3730ff1 0x270a3fccae70586))) (q (q (w 0x5a413c4af582e2 0x24744754169850e 0x2b160108ac4923b 0x227a57fcbdd115d) (w 0x29a2584c86d074a 0x260408e4b318676 0x153c59949818042 0x21bc30b887c9667)) (q (w 0x269c30b8c32966f 0x28a430b88ac96c3 0x8414d8001035e 0x228c30b88948003) (w 0x2dce1178bb296e3 0x2c2a48eca711239 0x1e9c3e4883901c2 0x2c4c3da4a718042)))) (q (q (q (w 0x2de6036866e9627 0x2e6e3bc816d0ecd 0x21fa369c0210da5 0x14a25d3c86f0c26) (w 0x2ef643f88771836 0x338257fcaff1169 0x8441a87a30172 0x2f4e0e081469797)) (q (w 0x20d25eec0b90f45 0x20d25efc8d102da 0x22d25bcc8d116f2 0x1e3a5f5cd0f19b2) (w 0x844ba4c13825e 0x305621a860492eb 0x296a482c0211209 0x842f44a5b8042))) (q (q (w 0x476010811c8bd3 0x1052090c0210241 0x8425b44158042 0x47e010811e896f) (w 0x116a091c0210245 0x8422b445b8042 0x12e601084b888af 0x12ca25ac0210969)) (q (w 0x8420c44b38042 0x106e010841a8833 0x117220bc021082d 0x841c5445d8042) (w 0xe36010838c8717 0xe1a1c4c0210711 0x841c743878042 0x277e01089de871f)))))))) (q (q (q (q (q (q (q (w 0x28ea4ebc02113ad 0x8452b4a3b8042 0x29ce0108a7294af 0x2aa254cc0211531) (w 0x843a74aa98042 0x1836010860c8e9f 0x1d5a549c0211525 0x8458d47578042)) (q (w 0x262e010898a9637 0x2a5a58bc021162d 0x845474a978042 0x2a7e0108a9e951f) (w 0x24925a4c0211691 0x842d949258042 0x24ae010892a8b67 0x24ba582c0211609))) (q (q (w 0x84585492f8042 0x17de01085f69617 0x2caa60dc02118c9 0x843464b2b8042) (w 0x30960108c708d1b 0x26524dec0211379 0x8465449958042 0x30e60108cc4985b)) (q (w 0x114a38bc0210e2d 0x8465644538042 0x2c9e0108b26988b 0x263a206c0210819) (w 0x840f8498f8042 0x269601089a483e3 0x349a54ac0211529 0x846004c4f8042)))) (q (q (q (w 0x1cf6010873c9803 0x111a62ec0211971 0x843dc44478042 0xf1601083c48f73) (w 0xda2632c0211985 0x8412343698042 0x2a460108a90848f 0x34e222cc02108b1)) (q (w 0x846ad4c6d8042 0x2e0e0108b8298e3 0x24b25cec0211739 0x845bf492d8042) (w 0x2a760108a9c96ff 0x8a1d4c0210751 0x8469140238042 0x2a6e0108a9a9913))) (q (q (w 0x200a646c02119c1 0x8401b48038042 0xde67a893a8043 0x184c470814511d1) (w 0x80c5bd4c998c32 0x1ebe3d78b7a9943 0x1052654c6cd0831 0x318413d47538ea6)) (q (w 0x32c61028b7a995b 0x106a65ac9870835 0x940c04cb985ea 0xa545c84cc38406) (w 0x32dc1014cc5852e 0xf445894cb78402 0x21ae435887f10da 0x2b7e08e890715bd))))) (q (q (q (q (w 0x1dba589c5bf183d 0x18c4090476f80be 0x23a260fc1f70ce2 0x224a664c611056a) (w 0x1840904cd9856a 0x337e02f812099b7 0x10ee21b843b0d49 0x1c4c25c83670ad9)) (q (w 0x12e2670c3ab0dba 0xe3267ac3a108ee 0x37c08f49af935e 0x343e05986269a07) (w 0x1a6a60fc05f183d 0x7d268bc3ef0136 0x24434d41f5830e 0x67c351409187f2))) (q (q (w 0x10b453e84b287f3 0x8bc35144b38c2e 0x348e09787a494fb 0x183253eca7d05a1) (w 0x34ae0918d27865a 0x2a4a691cd231161 0x2c60c4d39932e 0x34ee0e1815a9833)) (q (w 0xd526a2c1af152d 0xc8c520435586d6 0x18646004d4b8652 0x23ee10988fa9a9b) (w 0x326630b8c9911cd 0x11726a7c3d114b5 0x20445904d5587a2 0x2c8625f88dc9023)))) (q (q (q (w 0x2be26adc22116f5 0x336a006c00d0012 0x7aa4d7c061135e 0x1161cc808d008a) (w 0x73c002807b06b1 0x141ac41cb8396 0x8021acc1cd1566 0x81c5bd4ab39986)) (q (w 0x261e4c3841695f3 0x9ea363c6c70829 0x32c4d74cc38486 0x2c0288ba8935f) (w 0x264020895080a3 0x1186176846092a3 0x196449486fb0311 0xc7416a83370e46))) (q (q (w 0x108c2c484d30bbe 0x12fc17a87330d8e 0x108e17a89ae866f 0x20822efc05f023d) (w 0x196663f884b131e 0x2a3a363c3d10835 0x2b7c421473381b2 0xdac565445988b2)) (q (w 0x94040436b8a66 0x2b2e17984e8935f 0x2b7e21980bb082d 0x17e25d4c6cd0835) (w 0x32c5474c7f9a72 0x16362c68a929abb 0x357e09f81430a59 0x106a6b0c06d0245)))))) (q (q (q (q (q (w 0x358e22e8123070a 0x116a6b2c0e11615 0x1ae43ab496b92d6 0x35a61de857a9acf) (w 0x70c1128bb105a1 0x8c415787de9763 0x283c3ab4d6b8562 0x35b623c84b6941f)) (q (w 0x1f7a6b7c5190af9 0x1d5a6b8c2af0562 0x184463f4d7388c6 0x182c4ef4c7f8a7a) (w 0x13ac49487569aeb 0xb441178d709aef 0x286c3088d749af3 0x6dc66c880b0ede))) (q (q (w 0x1a406d8c868edf 0x2a3c5628317086e 0x224c2438a9d13be 0x182c30c87b7056a) (w 0x35e444181390f2a 0x1f7444281b70ede 0x10de4058a1b10b2 0xe641cd83471559)) (q (w 0x2a412e476f876e 0x1f761d984b88f2b 0x1832556c2b5036d 0x10dc13f882713ee) (w 0x27de55688930c22 0x170c447893114ad 0x22444fb816d1112 0xb2c1668d711766)))) (q (q (q (w 0x9fc4058827036e 0xb2e5568893086e 0x32720bec17d19a1 0x186415a88931a72) (w 0xb36441888b036e 0xcb402c81e71101 0x1bdc1018c570f6e 0x180427586530566)) (q (w 0x28042cb84bd0a06 0x170c15a88891856 0x158c14d8a1b0afe 0xb3415881c303da) (w 0x1d320f3c1b70596 0xad46b88c2b18b6 0xb340f382b10386 0x79e0db82cb0ac6))) (q (q (w 0xa6c0e186530401 0x58c0db82cb03da 0x327444141e783ce 0x224c30884130e86) (w 0x6dc0f3888b056a 0xb2e0e18a0683cf 0x2b12166c2890e9d 0x184c44144379aae)) (q (w 0x194e19d8a0e8c23 0x47c09080c701b5 0x220c5f08b828e9f 0x1edc20986dd1436) (w 0x18446b882b30a3a 0x79c4468aad1126 0x349c08f480b836e 0x22061128b7a904f))))) (q (q (q (q (w 0x6dc0f38d6b1119 0x15f41cf84369113 0x2ab444986111436 0x202c0db81e7111a) (w 0x2020dbc8831112 0x11720f3c2031832 0x209441983d10676 0x16408f44379052)) (q (w 0x7ec6138b1c8c23 0xf434d480b83f2 0x16cc49b809707da 0x47c00b86d5134a) (w 0x37c547893b0c62 0x16ce5628a59062e 0x2ac2444c35d0681 0x136426489cb0a5e))) (q (q (w 0x2852297c4cb148a 0xa8c01d80170356 0x24ec3188a8f023e 0x1a92449ca9312ce) (w 0x2b12498c4270856 0x24ea4e5c613090e 0x283e17a89f79952 0x2672556c5a10bed)) (q (w 0xec44cd499d8a9e 0x12fc46843ad875a 0x30661588cfc963b 0x170401182b51239) (w 0x30661578c18923b 0x1f0a5c7cb8f0401 0x14b2613c8df08fa 0x33c420c4c879ae6)))) (q (q (q (w 0x3bc42742a98552 0x2aa43cc4c9d913e 0x164c2dc846a9553 0x181c1c845938b76) (w 0x1c64306439183d2 0x156c11589d88b73 0x16ec0aa89b11366 0xe44c447198b86)) (q (w 0x2c9c54a82fb0422 0x5b43378c391386 0x276440788af035e 0x1bc40f081e91566) (w 0x55442281dd12ea 0x22cc453885d03a2 0x220c2e3882b0b76 0x22b42e188ab0b8a))) (q (q (w 0xf02654c2b10e32 0x90c40781af1352 0x17442e08a3d1566 0x2dea4d4c8ab097e) (w 0x1bc40d784eb146a 0x26cc4808975190e 0x12fc4d489d9115e 0x90c55449a99156)) (q (w 0x2aa616289b0946b 0x22cc441882b146a 0x26a42de85c90b96 0x7a40ee82b1108a) (w 0xccc456815503c2 0x8a654cca91162 0x28d44154cd18b82 0x28d62e485cb1106))))))) (q (q (q (q (q (q (w 0x6bc61c89510545 0x13ac0b18201101e 0x1d5c48089671252 0x26a425f88af1526) (w 0x2aa451a88ab13b2 0x21740e881551166 0x7a40f088ad114e 0x2b3c68341d183ba)) (q (w 0x1a44162892917d6 0x90c4078c390782 0x16f451e8ab31156 0x7740e885d10b82) (w 0x784456815503d2 0x744158884483a3 0x15a429281fa83a3 0xe541ce839f00b2))) (q (q (w 0x13ac4e1886f05da 0x278c4bd89290c7e 0xf06407816d0eae 0x24041e081dd1565) (w 0x1c640f08ca902aa 0x171c41585bb1166 0x170c45585c51106 0xf0645681d11162)) (q (w 0x170c1e08bd9115d 0x5540e888b10b76 0x90c54b41d183c2 0x149663d8d648783) (w 0x90c61289690a41 0x1c661108aa48a43 0xb5416c852710c5 0x106c1f683da901f)))) (q (q (q (w 0x172444749518832 0x30943d2488f8196 0x26a64a987a492d3 0x4644c88b59146d) (w 0xd3451c49d98772 0x3f44a689f2946b 0x8c43514a398016 0x2e454d4a3d8456)) (q (w 0x26fc0cd89549553 0x23de1a688f68337 0x234a3dcc05f0f71 0x2fa4500488f911e) (w 0x2b3e522853492ab 0x1c4552874d13c9 0x34ec0e1821f00f2 0xd56025835496b3))) (q (q (w 0x275a5ecc06d071d 0x32d45ad4c7b80be 0x86c3f84ca98196 0x1c5e1d28716996b) (w 0x3366455812f0f3d 0x21ba4e4c9c91155 0x10bc3ae4d398952 0x296460684168ebb)) (q (w 0x1b1a606c975130a 0xdc45fc46c785ea 0x2f5e5eb88ae86e3 0x14d2123c24710d9) (w 0x8946104bf98386 0x17a630b85e89aaf 0x1e624a2cd271289 0x185c4224d6b8e5e))))) (q (q (q (q (w 0x2e9a6b8ca290002 0x103259bcb37028a 0x88c168440d88f2 0x35d62de88389ae7) (w 0xed448b84f90a5d 0xb7c1728b4b0692 0x14be01589fa8693 0x275a493c005124d)) (q (w 0x29fa476c8af11da 0x17044d949d793ce 0x26c46684b4b99a2 0x1e026bdc5c11af3) (w 0x2d826bec7730c2e 0x36061628d7f8582 0x281a4aec14512ba 0x5140d28a29148e))) (q (q (w 0x1ee606f87b89453 0x1e9a6a3c5c71a8d 0x1f245148d530e5e 0x8c163861710a6) (w 0x35ac4414a29828a 0x269a6b5c8450b9a 0x35ac3dd4d838582 0x351c6b882c71452)) (q (w 0x2d2c6bd81450046 0x2d2c59b8cd09453 0x30461628c109ad7 0x35ea6c2c0790735) (w 0x30461128c211822 0x8c4d8854f0ea9 0x26dc2e385c10e9a 0x30440ab815513b6)))) (q (q (q (w 0x304611285cb1842 0x55c513854f136d 0x35aa4dbc2251842 0x28a65a58a291822) (w 0x35e25a5c9b319a1 0x17045148c11856a 0x298c1ff8b469453 0xaac62b4cd18882)) (q (w 0x35ee21684b69ad7 0x361e17083dd15b5 0x2d126c4c51d0af9 0x49c39c4b4589ba) (w 0x2e0e3098b828e73 0x1f726c5c4910881 0x184c6b647dd8c32 0xde61bc89989adb))) (q (q (w 0x27323a2c1550e89 0x186467049998c1e 0x33861748d86939b 0x142528ca8114a1) (w 0xb9c1a4404f809e 0xd260aa89b680a3 0x2a724dbc12f1801 0xb5c68b4a9d8c26)) (q (w 0xaa620482a89803 0x2da1eac2d707a9 0x185c02940b78c1e 0xf1630a83c480a7) (w 0x3222307c60f1559 0x4bc6a64aad8c32 0x164e2c9859c9913 0x17a268bc07d1905)))))) (q (q (q (q (q (w 0x32c65c45e9885a 0x14ac31781fa9973 0x174c2ea87528c5f 0x18241f5853b066e) (w 0x22b46688b471392 0x22ac17a837d0ac6 0x22c44d88d8b1106 0x2f0c55b43378c2e)) (q (w 0x171c19b45d3946e 0x26c42e98a29078e 0x30ea19bc5cb0046 0x1d1400080e50146) (w 0xb1c4d388450f76 0x22b451482c1056a 0xb144588afb1392 0x22542e3874d0882))) (q (q (w 0x35e40118a2906fa 0x173419b40a38b96 0x28a41be8d8b14c6 0x2dda19bc5c71366) (w 0x171c2db89db010e 0xcdc51b8d47137e 0xad416282cf134e 0x26cc30b895d0582)) (q (w 0x35e40118a2906fa 0x26cc30b80a2866f 0x3302051c3370046 0xcde09286bd065a) (w 0xe2c25680ef0da5 0xcdc036833b024a 0x14cc0438ae4866f 0x73c1a4819b1666)))) (q (q (q (w 0xa2c45c82b5058e 0x291c1608b9113b6 0x28a41be822515ba 0x35e4011895d0b96) (w 0x14ec66386b48517 0x354c25f867f170e 0xdf42e388e71b16 0xcdc45185cb11aa)) (q (w 0xa2c40e8d4711ba 0x257445988531192 0x1e0451480231af2 0x1aec5c38d52866f) (w 0xcdc10481f70ce2 0x28a41be8d330f02 0x440e88d51166 0xa2c6a3802310a6))) (q (q (w 0xcde2e58d791192 0x37c036833d1a05 0x419b81390f92 0x49451488531a8e) (w 0x20746bc802312ba 0x35e415a88c90516 0xb046bc40019696 0x30446a381d0866f)) (q (w 0x185c4d388a90516 0x35e419b80010046 0x319c1e443379696 0xb1c3dd8911112a) (w 0x35c445683370462 0xa2c6088d47108a 0x8c6bc86171152 0x405184731696))))) (q (q (q (q (w 0x2d8a000ca2906fa 0x170400040238e02 0xbd44d68b6c8003 0x22c44e48d768147) (w 0xa4c52c428b9156 0x11e43cb4293924a 0x245425c842f1a6e 0x125c3cc43378812)) (q (w 0x18d469d43499a36 0x2e43c943c993ca 0x15ec0ed8576892f 0x76e5b2855106d6) (w 0x12b63cb80b91051 0x16de3d480b91075 0x22cc14480b91531 0x20fa2e9c82b0f32))) (q (q (w 0x306a2eac86d01de 0x2aca304c701067a 0x2c04041bd837a 0x2f8c4524635800e) (w 0x1e6405c8a8e8cff 0x2bfc32946b59056 0x2fac44a886f115a 0x1b4e05c89de8d7b)) (q (w 0x98c0844745825e 0x207633487a28ea7 0x2bea2d9c47b0b65 0x10f416641db83b6) (w 0x127c61448838c2e 0x11e443f48b98716 0x26b6036887892bb 0x27266318cdb0ee5)))) (q (q (q (w 0x32d24aec95d10d9 0xbd420a49db8442 0x15ac1d28d209453 0x2cf4238456b8ade) (w 0x2d1429c4a4788da 0xbb42764a638a66 0x2b7609b8924956f 0x21e259ec0bf0f3d)) (q (w 0x2cf44184b479a3e 0x14dc2aa843e967b 0x11b41fd804d0aae 0x14da5a5c35308ce) (w 0x2d2c1a585550d92 0x40db434b8922 0x28a459e84168aab 0x2d2e03581208d93))) (q (q (w 0x36225b1c3a5109d 0xb545a44b658442 0x2eac59e4b4986be 0x2dde20b8415157a) (w 0x20d44188a8d1071 0x24541d18c8a970f 0x17240db4bab896e 0x304619d838a97c7)) (q (w 0x2a52380c70119ed 0x8c46b74c1b835e 0x319e67d88289853 0x13a265acbed16f5) (w 0x43d844898912 0x31ca660c7850512 0x2c6420b40c5818a 0x149a4bec6c512fa))))))))) (q (q (q (q (q (q (q (q (w 0x13aa58cc35d06ca 0x269a639c18f030e 0x212a135c26b03d2 0x20ca663c84d097e) (w 0x10b44924bad975a 0x33de0d7865499a3 0x33ee59d8d4b05d5 0x24268fc0590e79)) (q (w 0x132c29c40918636 0x132e35d838e8637 0x18020dcc6650371 0xdb457d46659296) (w 0xbe434d436d8a9e 0xf5c1e68c3b007e 0x12841c78b190622 0xcec60887f5097e))) (q (q (w 0x1b543ab84630d72 0xd4440f43cd9276 0x12861d38adc86a3 0x23e22d6c72d0b59) (w 0x3bc22e469b8a02 0x1f9c442472d87a2 0x135c26888971186 0x24ec4928c7c8fcf)) (q (w 0x22166518a528feb 0x342247cc6cd082d 0x78a56ec6170c26 0x32a20f1c00500f6) (w 0x32aa57dc2ed00b2 0x17243e04b198d42 0x185420987311892 0x1e1421987b70b42)))) (q (q (q (w 0x18563e48cc114ae 0x252432a84c7191d 0x19bc0b047b7835e 0x188c0a7865b098e) (w 0x32043db820d0422 0x2e43d3465b835e 0x252605c89068f6f 0x30ba608c2cf1881)) (q (w 0x32da624ca2f055e 0x6da63ec1dd199e 0x17243054c818b7e 0xac40cf8b90991f) (w 0x32ae61082d11456 0x328a684c5c90aa9 0x34ce090811d00ba 0x34de09f81430a51))) (q (q (w 0x29644de83af1915 0x352e1008b7a9a8f 0x353628e86bf11cd 0x326452c86bf12a9) (w 0x263c44749559162 0x441b8cc913be 0x4ea447c21300be 0x1cf43d24d538566)) (q (w 0x238451e82d104fe 0x17c0008837111e 0x206c3bf8d531a46 0x29f239ec24f046e) (w 0x347c044488f8562 0x67415987a50a62 0x20dc13f86a3045e 0x22644782b10002))))) (q (q (q (q (w 0x2284235847312a9 0x441b87a51aca 0x1f1c4588c991a4e 0x1cf404481250272) (w 0x2c052824f0152 0x2260008ad5046e 0x20da052c42d1705 0x6763d280010da6)) (q (w 0x672298c213183d 0x67669188e11992 0xcb46b282b30f8d 0x1e9400088370c1a) (w 0x326445846d39142 0x265c59c85fc8e7b 0x1a04549853d009e 0x1ccc4b282af11b6))) (q (q (w 0x1cf436982b511d2 0x1644708089118a 0x21ec00088370172 0x206c0ce806d1a46) (w 0x35342be404f8f4a 0x121c4588ac5073e 0x1f1c3d288b1025e 0x8c415a88e90566)) (q (w 0x13e39e804f1a0a 0x20dc6918aa90f49 0x13c428873d0002 0x1d1441b40899142) (w 0x1e940368c990002 0x1a8a0cec8b11036 0x1cf430646d38582 0x1d1651a8d3c8e67)))) (q (q (q (w 0x17c090832d0e65 0x441b881b0172 0x2d4432d47339a46 0x39c3e382c711d2) (w 0x25ec231896701be 0x1cf43ab8a93151e 0x219c3fb88e10172 0x348c00088371186)) (q (w 0x2d9a3fbc8db035e 0x219e3ab89df08c6 0x32fc55182bf07f1 0x1f1c4b282c30fee) (w 0x48461280d900b2 0x441b88c5023a 0x1cf405c8d271a46 0x20dc40d87330efe))) (q (q (w 0x22402788510002 0x13e3d2819d10f6 0x2265f4843d1401 0x6762398b43093d) (w 0x3a4547809708b9 0x10621fcc93b0daa 0x29e2399c2f5085a 0xa2413c47f78666)) (q (w 0x44b488369037 0x1f1c39e860d065a 0xe944e5473d90a2 0x21464888a368f8f) (w 0x223e0aa81970e7d 0x358a19ec33d1849 0x2cba1e9c3d30186 0x22860278b8b044a)))))) (q (q (q (q (q (w 0x348c49280890f49 0x343c21d40899932 0x230e28b8ca68f4b 0xbb427e89c311a5) (w 0x1e4516839b02c6 0xe941d9887b0efe 0x1dfa469c39f009e 0xe941d9887b1b0a)) (q (w 0x1cf246dc39f009e 0x33145158aa31822 0x15ec65b81df168a 0x23142be8b6514d6) (w 0x30fa0efc001009e 0x5540ca8d3506e2 0x1e41cc82050abe 0x23841d288db10f6))) (q (q (w 0xe7c027877f03be 0x65600080891142 0x28ac60882bf0e79 0x29ac2bd8cb7168a) (w 0xecc470857d16ca 0xe7c02788c5032a 0x65600080891142 0x22842bd855b0da5)) (q (w 0x1afa0efc089073e 0x239c691813919f2 0x7a4351455f832a 0x77c474855f1456) (w 0xe94470857b1a92 0x2241cf88a110f6 0x157e02c89a883bf 0x23842be81df17da)))) (q (q (q (w 0x18c4027887b074a 0x22841cf8c991276 0x77e0448001106e 0x13342be88d311c1) (w 0x13c03c82050736 0xe7c64c89750de2 0x2240ca88e71142 0x13dc1cd419583be)) (q (w 0x15f42af84cd840a 0x6543bf83b311c2 0x2284000883703be 0x24ec3188089073e) (w 0x15f2027cc99009e 0x2a142084089899a 0x19745178baf004a 0x77e0008298832b))) (q (q (w 0xa662bc84f10a69 0x2542027c04f1161 0x15cc65b44118d86 0x13c60968cda899b) (w 0x163a2afc3c71511 0x186c34f823f079e 0x1534387870b0e1a 0x6c0eb818d0ace)) (q (w 0x7ec5938315007a 0x24a43068673181e 0xd845498a190eae 0x13a11fc4bf190e) (w 0x168463f43cf8b86 0x15040d585288a9b 0x15ce2e2804e8acf 0x2d5a32ecd671745))))) (q (q (q (q (w 0x12fc598469f8e56 0x1afe07087968d47 0x2cb42acc559053d 0x1b4e12186850c66) (w 0x11de23a84771335 0x196a385c5bb009d 0x118c12182390482 0x18343ab8c390ce6)) (q (w 0x1e9c0a287a28cb7 0x2a62386c6170c32 0x15cc1218c5d0222 0x1e34159878f04fe) (w 0x1e2411782d10002 0x1ea430982c3057e 0x2afc3cc8125058e 0x1ea2387c7991a36))) (q (q (w 0x2092386c6130e1a 0x21f239ec76700c2 0x20aa3bfc78100c2 0x1e623cbc8350c32) (w 0x14c43b8470d8e1a 0x4c44594531913e 0x245243dc781106f 0x25f436e48a18c2e)) (q (w 0x1e6405f8c369163 0x12dc2f588b2918b 0x13fc48686dd0a02 0xbb432788fd02c6) (w 0xd2425386e91302 0x32c02f88ec894f 0x17ae4158b4f0ee6 0x514688861915f9)))) (q (q (q (w 0x2b72469cb7b1ae2 0x354246dc8ad0c32 0x7b446988450c26 0x2002469c8db035e) (w 0xabc470c9a70c26 0x234c15a8bea91cf 0x23b625f851491d3 0x2556455861311ad)) (q (w 0x2fba4b4c6130ee5 0xac415788e10462 0x23a446982b51362 0x23a64b4878291a7) (w 0xe72473c2b111cd 0x184c41d49698666 0x1c324bec0011056 0x1c324d4c97d017e))) (q (q (w 0xe6c5b44a2d8172 0x4a43dc4a2f80b2 0x2554516867a8f73 0x28b62dd825a8cf7) (w 0x1f5c35787b90eed 0x8241188235001e 0x17145a98a2e8d5f 0x7ac40c808d080e)) (q (w 0x147c0d083910c06 0x5646b7857d0af6 0x2c054809f0d5e 0x96412d8b61000e) (w 0xad416382c5028a 0x16413488d30002 0x35a40f488e0813f 0x2e9c474823519ba))))))) (q (q (q (q (q (q (w 0x7ae4d8806d00be 0x17c59b83bd1af9 0x7ac0a2809f00da 0x185c429409f84d2) (w 0x2d6c0db4259908a 0x1a4c31880010b8a 0xd2411b88d3053e 0x51412d89b504b2)) (q (w 0x9a400082b5058e 0x333c4aa4407813e 0xa6c51182c902da 0x2152164c97d1362) (w 0x19ea357c8450c26 0x8dc46988e7110e 0x221c470467b92fa 0xb240b682c312aa))) (q (q (w 0x25f433d86af1446 0x9a411b809f080e 0xad4516409f91b6 0x9a400089b317d6) (w 0x184c3dd409f813e 0x4bc3fc42c98f96 0x7ac1b481250692 0x26c42de895502da)) (q (w 0x25f438680b911a6 0xb2406f833c880f 0x25f415782bf0d5e 0xcf6469870d080e) (w 0x101e02785c5036d 0x19ee0a2855b1afd 0x15ec0bf81e116c1 0x1ee6614867b028a)))) (q (q (q (w 0x514118822b1afd 0x13b4258862e8faf 0x15f42bd85010a76 0x7ec33686f10fae) (w 0x234c3dc89d302da 0xcf40a289b511b6 0x2d6a258cb370002 0x17140db82c714ee)) (q (w 0x5fc5b044ed8002 0x14ec1628a6702ff 0x12fc68385290a02 0x1bc431884ed009e) (w 0x19ac3368671041e 0x234c4e9816d03f6 0x17c00089b511b6 0x13b619e81451afa))) (q (q (w 0x5fe0a28b6f02fd 0x13fc0d1830b0061 0x934532816304fe 0x32c12c8243157e) (w 0x19ec2e481b7056a 0xb140bf81e50ae2 0x26d4469804f098a 0x12c427683b90002)) (q (w 0xcf40a28d7d00be 0xc627685c3166e 0x1120bfc2c10679 0x49405c836900b2) (w 0x5b416882c70e1a 0x8cc0cf81a113a6 0xef42ad817f16c2 0xc411a8cbf1ad2))))) (q (q (q (q (w 0xcf40a289b511a6 0xa7a018cb370002 0x5fe1218c0f0dde 0x67e19e81451b01) (w 0x46420283fd139d 0x17142e183910af6 0x8c40ac81450002 0x5b40bf82588347)) (q (w 0x2dbc28089d3056a 0x51400089b514ce 0x68c02788db0722 0xcf459b8031033e) (w 0x288a018c8d3013e 0x26d40b6824300da 0x1b4051409f8002 0x1714280839f036e))) (q (q (w 0x27c0278a670af6 0x2dbc4e9816d0462 0xad412c8001136a 0xcf40a2803111b6) (w 0x18fc5378b6c813f 0x1bc435d85c5036e 0x1b40fd866d0ce2 0x5b4118803111a6)) (q (w 0x419e8145136a 0x28c2e189d28147 0xe32051c33d028a 0xe7c0368a2308c2) (w 0x12fc4e985191ade 0x1a4435c84630a52 0xad412c8243053e 0x8c40008145136a)))) (q (q (q (w 0x14ec051804f098a 0x236c01888d3013e 0xcf40a28d81067a 0x213c30c88448063) (w 0x1f1430c87ba813f 0x5fe093878e8147 0xa7a0cfc0011815 0x161c38541a39312)) (q (w 0x33f430c89a683cb 0x2e6c1098bde8467 0x8ca185c1fb03ee 0x234219ec229045e) (w 0x25221b4c8ab0c32 0x1e5a1dcc0ef128e 0x1c321fec0310002 0x10163498631184a))) (q (q (w 0x16ec0278243053e 0xc4469809f0146 0x26cc1fe82c7056a 0xc60188beb0062) (w 0x29ba1fec23d0541 0x7e45b6863f0412 0x1b2c33986b91252 0x31ea230c16d0d9e)) (q (w 0x6da258c0b9025a 0x118420c44ed8196 0xef459b446185ea 0x146602f806d11d2) (w 0x35a22adc2950465 0x184c44a4619846a 0x8ac588462f914a 0x31dc4bf8b5a8457)))))) (q (q (q (q (q (w 0x25f4357824303d6 0x2f2459b463f824a 0x2d6c32886b916da 0x25f4092839f0a32) (w 0x22d42f788a48a33 0x428c81b68bdf 0x25540b6863f0566 0x9b44708ae70b7a)) (q (w 0x40db814512fa 0xa544704519809e 0x16ec28c4651852e 0x9b447082310afa) (w 0x51401885ed0456 0xdac2bb422b8b7e 0x1462a8805114a2 0x7b453388e70391))) (q (q (w 0x9b60188145148a 0x10045f984b51129 0x1a0c06c80e512b6 0xb24121827b1342) (w 0x238447382bf0d5e 0xdae1fd842512fa 0x33ec4f384b51189 0x256c20c82f5166e)) (q (w 0x2fc21280310d9a 0x25f400081b70e1a 0x22542c285248803 0x279c2f786130bfe) (w 0xb240928001036e 0x1182164c04f12fa 0xb244998ba703d6 0x1004341874b04f6)))) (q (q (q (w 0xdac0ab863f0566 0xb44175812507f6 0xe7c2ba832911ea 0x10942de895502da) (w 0x1c3405f853b009e 0x2914028826d09ba 0x6dc2f880310b76 0x411586510b7e)) (q (w 0x23a2028c14512fa 0x15f459a82090962 0x25540b6870d00a2 0x1460a2897d0b7a) (w 0x18bc3188c5916fd 0x9ec1dc8683057e 0x1abc0e482430ae2 0x25540b6803103da))) (q (q (w 0x55e47088e712fa 0x23840ab82bf0691 0x13c0db89a90e1a 0x14742dd85bf148a) (w 0x42de80510a36 0x7745c24051828a 0x2914028803102af 0x72614b855a80a3)) (q (w 0x7ae02882c517d5 0x27c53982c70145 0x1e5c0658beb056a 0x42df81b700a2) (w 0xb0419e8a768457 0x8ac09282d1058e 0x32c13d86830c62 0x90c0f581c9036e))))) (q (q (q (q (w 0xad404f85bb009e 0x1443cb8beb0b7e 0x1e5c1b4816d0002 0x1462de80510002) (w 0xc44d88d1d1b01 0x21020f5c0511366 0x26cc01881ed056a 0x1f22115c0511362)) (q (w 0x144136c7bb0c2e 0xa8c55c845a8593 0x11cc4888b7101ca 0x8c415a825909b2) (w 0x1bd436a86f70c66 0x342c533850109d6 0x5b44d980310a9e 0x8ac25e8001136a))) (q (q (w 0xb1c16481eb13a6 0x14da164c0511362 0x2cdc572806319e6 0x16c41df81191afa) (w 0x1bdc33982c9146e 0x299c599850109d6 0x153c68582310336 0x5b44d980311362)) (q (w 0x402889b513a6 0x8ac3a684d9097a 0x24444d9403183d6 0x1440ac8b6080a3) (w 0x2e7a028c2c1058a 0xb145b089b317da 0x18e0188b7b0582 0x29140cb85791365)))) (q (q (q (w 0xb14100853512da 0xc45bd86070582 0x96402c8608832f 0xad4163805100c6) (w 0x1460cb81a5024a 0x27c051872f1901 0x6943868051028a 0xad41638001032e)) (q (w 0xb140a281c880a3 0x26ca0cbc05105a2 0xb440cb8b6118ea 0xb140188b7b00a2) (w 0x13a028c2b50582 0x39440885330b22 0xad412c8b7106aa 0x26cc2a78001136a))) (q (q (w 0x108c59b40e58b3e 0x26d44c180e513b2 0xe7c4d98a370002 0x3960438d7d024a) (w 0x11043a687550785 0x65e599854f137e 0x17140db80e504d9 0xb444e98087032e)) (q (w 0x26cc4df8c751a3a 0xad4163800100c6 0xb1402889831722 0x146160803116f6) (w 0x27c05185210e19 0xad416380010f2e 0x16e030805a80c7 0x5142dd8063009d)))))))) (q (q (q (q (q (q (q (w 0x8ca028c05100c7 0x14404fc225043a 0xb04162803116f6 0xc404f8b7a80a3) (w 0x47204fc2c1058a 0x39615186930c62 0x6ac04b82671429 0x162c269801d0366)) (q (w 0x14a469b880f0b1e 0x118c4fa8c0f09de 0x2684348868f1252 0x14ec0c1802d133e) (w 0x236c25f824302c6 0x15e460b817913a6 0x14415a89b3111e 0x36040188b7b013e))) (q (q (w 0x178406f87c8832f 0x7261638929181e 0x175c13386290b59 0x4fc0d583f109ae) (w 0x1c8c14f858f0b16 0x12fc2f981c90d22 0xf1c2378b708393 0x149c2c7833308aa)) (q (w 0x72436987090e4a 0x90c25f819701b2 0xe4429d818311b6 0x305c0bc89d302c6) (w 0xad44d9888f0af2 0xc45bd809f00a2 0x37c13641979b02 0x231c4c441c9858e)))) (q (q (q (w 0x2af420d85e305f6 0x203c1e381b30356 0x83c4c2859d0546 0x1934327823712ce) (w 0x32c37489a11302 0x13c2e281b70392 0x2fc40bc89d3032e 0x14ec3018c1702c6)) (q (w 0x223c1688579024a 0x26cc6c08c750306 0xb140188b7b0002 0x236c04f82b50582) (w 0x1014016405180a2 0x16ec02782c70146 0x28c06f8051028a 0x1461638051028a))) (q (q (w 0x44da81450f2d 0x18c12c405180a2 0x33fa028c2b500a2 0x1444d840639956) (w 0x28e6678ab2813f 0x300c0438a4518a9 0x465b8ab30afa 0x804012809f00a2)) (q (w 0xc45bd82250406 0x19420cbc09f0b7a 0x65c1688ae70146 0x89404f80510002) (w 0x27a051c03116f6 0x28c5f541978b76 0x1445f540a380a2 0xb440ee8cc48393))))) (q (q (q (q (w 0x89461080a3013e 0x28720f5c03116f6 0x1a4c3188b5b183a 0x28c0d28243053e) (w 0x4940188b7b044a 0x1440f5897d0196 0x1abc4dc88e683d7 0x13c2df81b703d6)) (q (w 0x28c0288001032e 0x7240188b7b044a 0x1466938031813e 0x47c00080591241) (w 0x1384003893b0c62 0x1f2204fc0d90062 0x3cc04f80a38dbe 0x22446ae8838813f))) (q (q (w 0x27c46a85c90b96 0xc406c80f30146 0x28e02886e8813f 0x18320cbc0590241) (w 0x7ae34281c98062 0xddc100422b84f6 0x332c03e86db1192 0x20dc0cb423382b6)) (q (w 0x1edc13d86830c62 0x1e43c082ad046e 0x1f436d809f02c6 0x5d441c8ccb02b6) (w 0x2e3a04fcce30466 0x232438882ad16ea 0x65e4bf8cda82eb 0x4a40cb80cb1401)))) (q (q (q (w 0x27543c082b30f92 0x5d40b181810322 0x20e42bf809f10fa 0x14156823704aa) (w 0x49c3bf89de82eb 0xacc67187c9176a 0x1e9c05c8031013e 0x5d44a582551072)) (q (w 0x456a4175855a 0x2f1a0c8c00702ea 0x17d447183cd13b6 0x1fec46388690d46) (w 0x25d44fa858b1192 0x12fc19d8527046e 0x65e018875708c6 0x21f40cb82b511d5))) (q (q (w 0x23540c886db049e 0x65e04f8175009e 0x23740cb89f31145 0x27c0c886db0152) (w 0x181c2fe88ea832f 0xbd44488a3308e6 0x30cc69d8059071e 0x2fe4199853b03d2)) (q (w 0x1d0c0cb8baf13ca 0x21f449d84130d76 0x5d43a6809f11aa 0xc40c886db049e) (w 0x6440008aea8323 0x1cda0bac2ad02ea 0x22cc09285c517c2 0xad41688b5911d6)))))) (q (q (q (q (q (w 0x315c39a88a319c6 0x6460e182230562 0x1c4469d841d1865 0x172c56a41978386) (w 0x170c0cb82ad0c6a 0x338c0ba8aa5043e 0x2e320cbc1c3013e 0x20431a8af3055e)) (q (w 0x65c023809f1192 0x6444f240818386 0x20403a86db01fa 0x65c0e1809f008e) (w 0x1f2436f89de8103 0xf9444882b30196 0x27cc01880011072 0x20402c80fd0016))) (q (q (w 0x1d403886da8103 0x2a445838ad280e3 0x24ec23986b90c62 0x22cc1d38ac50eae) (w 0x21ec3c0887d00b2 0x1c6018808100e2 0x29c203acb75009d 0x24ec31880010566)) (q (w 0x1c601880711146 0x22442e687b71071 0x21ec4ef40819a32 0x1c403c80810062) (w 0x1b4413407180b2 0xb0c1a440818062 0x65e018893a8323 0x4fc0a0813d0499)))) (q (q (q (w 0x9362e381b68467 0x2c6c54f83610bed 0xf403586270d66 0x24ec35d8387071a) (w 0x3a41e942558062 0x9b610d8c3c84b3 0xb261a7848f1a85 0xf0412181f30b71)) (q (w 0xf8c02743298062 0xda62e3804e867b 0x13a128c251009d 0x252c027436b8b3a) (w 0xe462bf84c486ef 0x13a1dcc595009d 0x15fc12e43bf8b2e 0xf06018891484bb))) (q (q (w 0x17921e1c031096d 0xc42f343cd8062 0xf7e1ef804e87a7 0x13a1f1c3e7009d) (w 0xc42b643e78b32 0x101601885688803 0x17e2211c0310bf9 0xc425c44418062)) (q (w 0x11be01885fa88c3 0x96a258c57f0b9d 0x95c027425b8afe 0x12d6018856e84af) (w 0x277a08dc0310235 0x24d402744b78062 0x13162bf874c8973 0x2a6228cc03114b1))))) (q (q (q (q (w 0xc43a0451b8062 0x149601887628a43 0x2c8a209c0310825 0xc44ba454f8062) (w 0x156e0188a928aa3 0x262a2b4c0310ead 0xc454b456d8062 0x15c60188a8e8adf)) (q (w 0x13a2abc57f0aad 0xc43ac459196d6 0x165e2bf8b1e8b2b 0x24922ccc57f0eb5) (w 0x15fc592459d8062 0x16c62bf8aea8b5b 0x2c122dcc0311255 0x15fc5d245bb8062))) (q (q (w 0x17160188ac48b87 0x23322e3c57f1885 0xc434645cf8afe 0x17860188c388baf) (w 0x13a229c03108a5 0xc462245e3992a 0x179e0188b268bcb 0x12a22f6c031131d)) (q (w 0xc44d244a98062 0x17de0188a948bdf 0x313a2fcc03114d9 0xc44db45fb8062) (w 0x17fe0188c5c8bfb 0x3192223c031088d 0x15fc05b46038afe 0x166e2cd804e816f)))) (q (q (q (w 0x2ee2303c0311739 0xc449646098afe 0x184e0188a9a8c1b 0xde230bc0311005) (w 0x15fc6c543798afe 0x18be2bf89768c53 0x296a31fc0310cdd 0xc45bc46518062)) (q (w 0x19b62bf8b3e8cd7 0x353a337c03119e9 0x15fc1f446718062 0x1966018865887d3) (w 0x283a33dc0311125 0xc401b468d8062 0x1a3e0188c86806f 0x16ca329c0310ca5))) (q (q (w 0x15fc5a645b38062 0x1a8e0188d7a8d23 0x34aa357c0311819 0xc44fb46cb8062) (w 0x1036018840c8dbf 0x34e219bc031066d 0x15fc14546ef8062 0xc4149428b8062)) (q (w 0x1636018858c8527 0x291a2c9c593009d 0xc448246f58afe 0x1c260188d448def) (w 0x174a166c0310599 0xc44a245d38062 0x1c8e0188baa8e1b 0xd2a35ac0310d69))))))) (q (q (q (q (q (q (w 0xc42b5434b8afe 0x1cbe0188c1a8ad7 0x13a39ac57f0fcd 0x15fc3ca46658cca) (w 0x128601884a08e83 0x1fd23a5c0311a8d 0x219a2bfc0310afe 0xc41fc474d8062)) (q (w 0x1d560188cd087f3 0x197211fc031047d 0xc42ed465d8062 0x1d5e0188d668bb7) (w 0x129a32dc0310cb5 0x93402740318062 0x18e1128062809f 0x1d0a126cd291169))) (q (q (w 0x90c28d44a78826 0x15a425f8c968eb3 0x1d8e43a88770eb7 0x118c3298ad90a51) (w 0x10b445146538ad2 0x160c2204795912a 0x21342dc884a8b07 0x1ede2818c0e8f2f)) (q (w 0x20823dcc0591411 0x1f5e426884b1a0e 0x213c4228aad107d 0x20d455688248fcf) (w 0x1c2612187088feb 0x2a72401c06b0245 0x14ec220480f8266 0x206623d85189023)))) (q (q (q (w 0x20e43d884871655 0x209c15a883a904f 0xdfa413c5bf1056 0x6ac2d188890ffa) (w 0x1d6c22685270366 0x1bc43e88831175a 0x15a4231855113ea 0x266c35682dd0d82)) (q (w 0xdfe2918823105a 0xdfa226caad1069 0x10942ce84090b92 0x29043fa437f861e) (w 0xc8c1bf8833065e 0x10942ce839f105e 0xcbc3fa43239052 0xdfe212882f1676))) (q (q (w 0x15742938c291759 0xccc39d837f1066 0xf745ca8a4b0582 0x112419182eb0806) (w 0xe7c41485970a76 0x11cc23d84850902 0x14642ce84631076 0x20bc41c8569101e)) (q (w 0x4cc4138821084a 0x2d5a191c7b11056 0x119c1a58bad078e 0xd1c485872912e6) (w 0xebc412876705ba 0x20a441a8aad1476 0x11ec240839f028a 0x1b744fa883b08e6))))) (q (q (q (q (w 0x154440785190b3a 0x1094411882d0826 0x1ec44158133104e 0xc8c21f835b0ba2) (w 0x15c2099c78d105e 0x182c34642dd8c16 0x4cc30543239062 0xad463888208267)) (q (w 0x1ec43c681970c62 0x203c3c641338266 0x20ec3d884251056 0xb1c41d41338266) (w 0xd6e4c285508697 0xacc0994135826a 0x10943e6851886ff 0x2fd416844039056))) (q (q (w 0x152411e8b188abb 0x143c497854d0a1a 0xafc220855d106a 0x63c41187d1105a) (w 0x120c23f83cd04fe 0xb1c41d8c4714ae 0x20ac09984250806 0x104c3a187311072)) (q (w 0xdfc410855113ea 0x1e34097882a86ff 0x14362b9860a8807 0x13dc505836f072d) (w 0x8141de8c6b1ad2 0x37c2ff436f80f2 0x143e494856889ef 0x6ec559454989d6)))) (q (q (q (w 0x1c34414455d82aa 0x4ac3df45979042 0x4c400845a39152 0xb1c2d1401192de) (w 0x1c3621683c48b47 0x1dda194c3290d95 0x4de454879d026e 0x188c0b2821103f1)) (q (w 0x162a394c1151682 0x17840d384c106f6 0x5ac31286eb053e 0x9ec07580e702da) (w 0x1a1412183290a36 0x15444fa81c90c66 0x1ddc08885fe8eef 0x1f364c381208eef))) (q (q (w 0x20e46238a750799 0x17cc212882f087e 0x153a3fac551121a 0xe7c2ce454f8dfa) (w 0x1ff641584250806 0x1ff44f78abb0fa5 0xb242ce83b30ece 0x4cc41782eb07f6)) (q (w 0x1094415851908e6 0x6cc1a042c98806 0x20c45d6875b0a4e 0xfec5e688210592) (w 0x14f4225813305d6 0x11cc4178cfb1066 0x266c356855b041e 0x14641b1847f075e)))))) (w 0xdf421284030b3a 0xb26411882d1056 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,183),(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413281),(16,1585329197751664657),(17,981886983817371675),(19,114363102478471),(20,788221204657979531),(22,1414193508872806426),(24,337598494028160080727573132396428475449366),(25,15637487750),(27,50029926785038),(34,586846450401634976841080094856),(39,14362230870),(40,287),(41,61149599567608196705159238151102537776),(42,544755278406032920444406988938),(43,515044717463179285298995609736),(45,12322934004626561294353),(49,9298244509315221545120),(56,1116995523670302840),(58,842266599142613106),(64,43433863675930),(68,72845455409661261185933454),(69,94909310753744476157894682),(71,623997044324487271618285527244),(72,136128400686889749762659555718424179056646),(79,9150517408498885935224),(81,47832447057946),(82,106390084357094681826557981),(83,120960977551507),(91,940910600227007776968173052012),(98,11437373171306787553299),(102,118477903405421912725274630),(103,14362787991),(104,13577312604388663763017),(109,15089733908563463725062),(114,265735469906739222),(120,1825580289944514897476308764278790),(132,282270278373146871828672757766),(135,76169041687463665823301664),(140,1085492868750647503),(141,29319845686869884164816910),(142,157232310468630),(143,157232310468622),(144,157232310435854),(145,157231907782670),(153,977381185167450166),(154,517963990832963606),(155,15369109537),(162,16980582641),(163,94018043199622),(164,98416089710726),(165,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,9298240006262598221958),(171,132506923581613),(173,96218677321870),(176,194621209362531),(180,11437526317883373985814),(185,10847144907794660253702),(186,74961887160650264221007992),(189,8633913992243559088167),(190,1040445325121503367),(191,102258473967645),(192,1035927981128999046),(196,7302553858654636807934968194465862),(200,1417249),(202,4888642615820090189410923829395631),(203,428),(205,1139543212648169641),(206,827010140613364059372920627214),(207,12482723863),(209,52174227238944232049366363492227039238),(218,10994520702001000833034),(219,14362787926),(220,14905446625006609326090),(222,71032878224385271357874344),(226,1058470171944280203),(228,432),(229,70730646913613845308473515),(230,1053937981860438154),(231,1053944578930204810),(232,15704891488),(236,9298276025712023183453),(237,626470506330030860124707995828),(239,136351858458792),(241,8486434621845811880075),(242,136895842115635),(243,62266173752290751940788358),(245,311),(248,3288653839),(250,11142090152090762821673),(254,11142315338119445266446),(263,3416427),(277,30239925518358),(281,247723820377620494),(287,1382802750310584181911351040286974821047517218),(291,6937153602761000305435512970862614),(292,11289668611578937106450),(293,11289920813158069854226),(294,138555109113945),(296,102816485367922),(298,20771540456123826219167985284501749778),(299,102816350888050),(300,104584702257691367991533587),(301,837769598330101875),(302,819754100241612915),(303,623996742093032377854448730280),(309,130304544407648),(310,1085496714558021798),(318,1135024762164027481),(325,8634112117639264075814),(328,136347495702561),(329,76169927396920719559032864),(332,72846488553457116522037415),(338,11585037213481465954351),(340,103371201177185291808202822),(349,1085481323139809415),(356,36392018180064903293688848068048199734),(357,9335137998015013806255),(358,544999332492271641),(366,117659958247450),(382,12027664488512367419398),(383,12027736546106405347334),(386,7674777890850203615367),(388,968388282986668167),(389,747788327763868571996120236046),(390,4746653365566915461945481910894726),(397,129207046324394),(400,8412701699742960402574),(401,69521130654008241765867574),(402,9298244509316563935374),(404,4243016879570935824406),(406,3547423),(407,9335137998015148269772),(408,623996742093032377856395141320),(410,2028466290842674116885172300431366),(411,106394770266938567907999776),(414,120410953375858),(416,12175256455500821782538),(417,12175328513094859710474),(418,12175328519691929477130),(420,1277985),(421,100066095235126),(424,1058459725174530187),(426,119860794843279),(428,70730646913613844503167147),(429,343),(436,1499250),(437,1099002567986659442),(438,76473450479738995382894798),(439,5111763977948954719381432126767249),(440,111611974221965),(441,132505983885488),(442,1058470171273437386),(443,842271545871089778),(444,1067473522573025395),(445,1819518574713471015),(447,9150562441745373487158),(451,1504246261309063238),(452,12322785372643846045710),(453,1504246261309063182),(454,1504246261309030414),(455,1504245711217672206),(456,15705333875),(468,188030850195478),(470,117269494288329120636485649),(475,1026937277300465809),(476,15235440754),(479,15235178610),(480,1585320401054597152),(481,1585320401323098144),(482,544997684231733304),(484,71032730812578761746538665),(486,1693419988130267224),(487,1892466),(489,1693419988130267192),(490,2332724718724998253256490438705158),(492,12470404365078758055954),(493,12470512453668838203410),(495,120410819158130),(497,120410684416114),(499,14161436786),(500,579422134970316159343226077299),(508,50032745381907),(510,1414193508872790042),(512,1657386792527724592),(513,12214255649),(514,1657386792527921232),(515,12214747222),(518,4612122917624860860448),(520,1010262439420710375717817466898),(521,413),(522,1540279456911474758),(523,1540279456911474710),(524,1540279456911376406),(525,1540278906820018198),(526,11745468558),(528,788222854663643278),(529,208915598770268),(536,4192710258614144095408718211193115768867061794),(539,7018293144695921571928420030791706),(541,123314123386405014953541657),(543,1121521666105204940),(544,208915598835820),(546,16644776150),(547,20605488388512722794080815482061471776),(548,16644776141),(550,72542264228618128427761696),(553,3959832618),(555,1558296054712647754),(556,10552519497145680920598),(557,1558296054712582170),(558,1558295504352788506),(560,1585320401323032608),(561,3481963),(562,131951865233441),(567,208915598835804),(571,117269494288334069109948482),(580,59485062437019639940397353020015870024),(583,1026942225773822109),(587,113254932602903),(588,15052930516600733884422),(589,12987052816778052313120),(590,563003285842821152),(591,12322934001327489499150),(592,436897547668365329),(593,1558304301049856011),(594,10551929466763308433433),(595,381),(596,43433863675926),(598,119858981978135),(600,1117019165787865203),(601,544988887400505424),(602,1657386792259289136),(603,2147663886),(604,986406529451376754),(605,76170370064718250629636177),(608,194620672491619),(609,194621209395299),(610,15436898419),(611,14942159963120948363279),(612,15705358563),(613,1932087675817869326),(614,72846525437937515333279914),(630,117659958435863),(632,1288072925815160849),(634,1049465718582927530),(635,63225878470685),(645,13208413748962376736809),(646,12214747159),(647,359),(648,13282160193960348811304),(649,136349911556124),(650,891425031574052344718489354278),(652,53332488683552),(653,30790016974870),(656,48384350666807),(658,3357699279667998572614),(663,70730204160208885702017159),(664,594277110627219172277757411350),(675,13577366650333038387277),(676,57181517660198),(677,307042076882487431396084695084),(678,563016481593237611),(679,1000369195234265582234898202696),(680,420),(682,1753174),(683,8117553798412569755763),(684,11585348008035242885159),(685,416),(686,8486344547104082747565),(687,7785070982490776281102),(688,1135039063399170220),(691,13355951674954057474093),(692,424),(693,7464550728467797728579036809797680),(694,4464634531228745654297),(695,32438948806682),(696,2147696662),(697,1761394),(703,65894352893423178737778710),(704,1085496717980950733),(705,14020088509201847705651),(710,63779392602162),(712,986399381619105906),(713,8338914725095779025010),(714,4243215057748501389391),(715,8043618185727237685262),(716,623994324019996184869802205299),(717,623994324019964650324212531314),(718,53332220182560),(721,16980418593),(725,13724936101522781667380),(726,6899902032168378056819),(727,2535600817311215543840439949131810),(728,6899902034917157068915),(729,247617327665806401165731299357),(730,819708464468779062),(731,138550679928855),(732,517972787932479526),(733,63779392733266),(737,9297807598024261525520),(738,53332488618016),(739,9298239943588489093232),(743,76171477031524700146016371),(745,136351656443954),(746,981897980947316763),(747,3959832602),(749,940945655644524570919362306096),(751,1288055334098911249),(752,58827831918639),(753,990912327095312498),(754,517972787932512298),(755,26391433527334),(756,36574286124867380379582496),(757,4868347812307017084648201017221152),(758,463901001410535438),(759,436899196801646618),(763,3959767066),(764,3579060206902842753046),(765,106394622638968621897580576),(766,53332421566489),(767,63225878470682),(768,1058448728716075162),(769,9298276025714439250016),(770,594245071879327059109264850984),(771,871585959134110393705056444448),(772,7505115550093174195750185911320626),(773,14362787863),(774,66527433523256),(775,563016481593196636),(776,157239759601690),(777,50031738748950),(778,9150287690829002579996),(779,542278793642921171429886263318),(780,132506990534801),(781,14351864145614343323654),(782,8486466158039661658246),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,9335169526510470668403),(789,990912328639144083),(790,76170997632377407489564826),(791,8080637785668265795699),(792,3514655),(793,3547451),(794,113259563843727),(795,1135039063265132714),(799,463901001343385614),(801,3449113),(802,3514649),(803,932341891634348167),(804,75264229273503114548084790),(805,3187027),(808,50583642456090),(809,69521277926230652866912298),(810,11142297321521979711530),(811,14499591230488700059682),(812,747786514375157185341655736334),(813,2535581007247792619711620637384738),(814,481935193277063238),(817,3186987),(818,71031291772857637833588850),(819,9298240006267967332527),(820,13872496542762679066649),(821,72544035498868367010684970),(822,70730056608798486438461555),(823,12986944727088460570656),(824,517964540790104090),(825,3547439),(827,3186995),(829,17780452848009533727281872568123080722),(831,9298212975317508284491),(832,8633918497494601515146),(834,3547447),(837,3350841),(838,463919145969901590),(839,58830449360938),(840,8117553798412234236019),(842,1711436585998639196),(843,1035926881885814886),(844,11585348008035242688527),(845,1612416773058781282),(846,3219787),(847,1000367381956234640780901908562),(848,14942313105852063088706),(849,12987052816778924843040),(850,15052993570294320398402),(851,1080944184179867760),(854,3187019),(855,66194370657973198062354454),(858,100062000840730),(860,3481935),(861,3514703),(862,76171182126839191988600874),(863,119848713805848),(866,3383639),(867,103367400792108542871592982),(868,103371643899028217363316815),(869,1745010702),(870,3514711),(872,3383643),(873,130872714015390714592428087),(874,3514715),(875,2515266406971510306941989988876316),(877,1116972981198831736),(879,48384350666774),(880,2892057),(881,15089733922307694616582),(882,100949475365906288218857486),(884,1288077325875019802),(887,927794302950834198),(888,3449191),(889,4103505916690493054526937070523963172245274690),(890,8080637785666051260531),(891,9150666037726714495008),(896,119859250954267),(897,8633913996085943459883),(898,9298086821201158496334),(899,14942272563556993163270),(900,4243233054552609906714),(901,2039922),(902,4464621029226963460152),(903,14428676120),(904,102816485294234),(906,1117010367815032890),(907,4612194984015663063088),(908,1085494515534741673),(909,172634801659954),(910,13208332681418425950255),(911,96218408665137),(912,1058466323049865370),(913,8276094665860160089353458796740640),(916,3367566349224661081091790417276970943113256970),(918,12765664862997775466555),(919,58827831894042),(921,103367622153040725921095702),(922,1666451723256750181),(923,563003285842886688),(924,1288077326143430681),(925,819754099772031030),(926,927841588460568591),(927,8633913992795529773222),(928,950359589014364275),(930,71032804635591001771557038),(931,1950089428668301334),(932,932356183070220359),(933,8275532639873878335955689156395040),(934,62871780058454819286024214),(935,1012721392766761445256486690830),(936,14020088509751603503133),(937,282270278373169389826809610246),(938,544988887064903712),(939,335),(940,517946396499173398),(941,517973337956999210),(942,648571678628700176),(945,70730646877534465519370282),(946,9150548929847785488473),(950,1117024663345430617),(951,69823878784447326914224270),(955,34759052549880936172634145),(959,1117005966950203407),(964,98967590600728),(965,76171182131347190535807123),(970,1117012560395837527),(971,70730646787462470421659686),(973,8670987639219748421766),(978,16617317561419301641822431885672923142),(982,623996742093032377856596467912),(983,132502561013806),(987,108203325485551235583762470),(988,113812741693455),(995,4612194978516896579613),(998,3247018815222586720270),(999,792729753027223687),(1001,819735405792378934),(1003,7261682063565781206096727329161263),(1005,626466576730762747728709083290),(1006,12987016787981905428497),(1007,963869287847886934),(1009,119858043002970),(1011,8855364999164310536224),(1014,623996742093032377856596476104),(1016,1026919683100868776),(1018,40047739994198809649530086023211409462),(1019,12766061198457352970266),(1020,1121528809105104992),(1022,119311038857270),(1024,1135006073687965820),(1025,1288072925882269703),(1026,12214525975),(1028,1139531116342124698),(1029,747788327911460538984306098190),(1030,203417369329699),(1032,208923115102324),(1033,1085463728873414798),(1034,114363102224523),(1035,111829881547431942942285874),(1036,436899197539844125),(1037,11437526291493953937430),(1038,113647882025929857110384695),(1039,932356186829086859),(1056,9335137998015013798062),(1064,76473561187229983676522672),(1069,539769060099315557196938428422),(1077,856730677555863171585989828686),(1085,136349106503713),(1088,16174686254),(1089,544999333096251417),(1090,7890565463819542844999709120208902),(1091,1135039612953878697),(1104,12987052816778656350240),(1112,874021033058849703535061688342),(1116,100952906644960378473758734),(1121,76171514199766513923522731),(1142,7302553858654747528935655724089382),(1143,12322934001327489499206),(1144,196819561537603),(1145,196819561537571),(1147,1058466322848489614),(1148,1932092624492707862),(1149,1360149213027319825),(1150,3383583),(1151,1612398074918617126),(1152,1117019159009239136),(1153,136354877718617),(1155,1288079525166710806),(1156,1058459725644046478),(1158,3449209),(1159,102261024579611),(1161,1139543211708735664),(1163,8892357580805170086086),(1164,1035947773545725979),(1165,2892063),(1166,16107659447),(1167,11437445227251558113302),(1168,8486322025257252274310),(1169,9664471073),(1171,1035945575932190859),(1172,3481959),(1175,544999334170386520),(1176,123314123386405015691821122),(1177,1058466873409683663),(1179,1558296054712582203),(1180,109412029908202684592807978),(1182,262466865186225991416331493382),(1183,1085481319381712967),(1184,896312544523829383),(1185,1085487920612253835),(1190,1053958323832209555),(1191,1711436585998581813),(1192,846853145309220564801958363154),(1193,1288082823433101326),(1195,10537107514),(1196,129207784136843),(1197,3514721),(1198,9298140911124588765262),(1199,3449143),(1200,3121439),(1201,626466576730762746629197480078),(1202,8670996655768945770638),(1203,3416379),(1204,113812742193227),(1205,1715922041670549530),(1206,124806650757288),(1208,9298244509318241714379),(1212,96768768434215),(1213,3481903),(1216,2066283055127843782678),(1217,16980418780),(1218,3449175),(1220,2028404386284037923462673126735878),(1222,2547999),(1224,1139536064883155144),(1225,1117010367546597430),(1226,544988887400448032),(1227,3416445),(1228,113643639274792352479641625),(1229,14315123807345938333762),(1230,9335137998013403193519),(1233,1035891143395270680),(1235,98967590600800),(1237,968388282987126926),(1238,1080977167783157775),(1239,927833342124089482),(1245,1085463728604979342),(1246,544988887132012576),(1248,1040449725315760270),(1249,13208413754460270542886),(1250,1085485721589465289),(1251,120410617782426),(1252,10552186181290064814102),(1253,563003285104230429),(1254,15200626076826045120544),(1256,119857237196827),(1259,114857251004273410274369643),(1261,8892357563211104788655),(1262,1035930179346415643),(1264,70729023428980979902242951),(1265,3481969),(1266,71032730812578761746538634),(1267,138553096110173),(1268,100063611895862),(1269,819708464468508697),(1270,132502963200105),(1272,114856808354507320143347802),(1273,8634062630277010899082),(1274,3449203),(1276,8486488679886492393677),(1277,8634058125027579117706),(1278,16175112400),(1279,8486484158686758821927),(1281,7651115062),(1282,7464540824947335925644485429248047),(1283,1139543212648317098),(1285,1135037413930401964),(1286,1058466322848465038),(1288,4612203985716957077578),(1289,1711436585662947419),(1291,2170465435547780508135207559380998),(1292,3416435),(1293,14362001441),(1295,8633913992245169733770),(1296,12349341745),(1298,118205889552480),(1299,138550948733084),(1300,12618036865563303231567),(1301,12148146336),(1304,927808048926761015),(1306,8670996659618042208395),(1308,8634062628076712738963),(1311,16710811702),(1312,1058466322915647686),(1313,13651108582383788974135),(1314,2040035),(1316,819734300642893839),(1317,9335079442422691348680),(1318,986406529451647123),(1319,819750799357165583),(1321,1288077324331466777),(1322,132506722107567),(1323,563016481593032760),(1326,9298244509318241714380),(1327,13208332681419566997542),(1328,100066833702966),(1329,1058470170803470504),(1331,132506990739625),(1332,13356005721448725102666),(1335,132502963167313),(1336,10552654602935479500891),(1337,1288061931168702486),(1339,10470162465),(1340,12765709902292852490266),(1341,11437499272096421175318),(1343,1711436585461702748),(1344,1139539913509396685),(1345,12618009843415447429145),(1347,7637771781922016583734),(1349,13577312604388730871887),(1350,13577348635934797389872),(1358,563003285641101341),(1359,1504253408134668358),(1360,1012721393541574235948188811274),(1361,132503500464273),(1362,1040428282691272873),(1363,247614002861602096447494873094),(1365,508960090381549647),(1366,508960090113040416),(1367,767614100285683728870908674075),(1368,8486466158589753508040),(1369,8486322025807343861928),(1370,13208413754460270772294),(1371,1612398074985766950),(1374,1540279456911474743),(1375,1179681),(1376,1630361895557636173),(1377,247605539200129040543652315146),(1379,986403780672577675),(1380,1396163716999209010),(1381,13208337187768711700553),(1382,96218677100583),(1383,136905037275306),(1384,100949475365906288218857546),(1385,1288072926284955665),(1387,12507189738243388162054),(1389,9335079442422691332250),(1391,1540297598853333017),(1392,12175256455500821782571),(1393,6442901527),(1395,136905372278944),(1396,2332724719933924086383570313297926),(1398,9298240006267967611082),(1399,76171182131347190535807180),(1400,12987016787981905813536),(1401,792729753094414482),(1402,108203325476538536287461383),(1403,1540294300318351379),(1404,93469629595694),(1405,7342448203917374709792),(1407,1135039063197065312),(1408,103367400792108542938767439),(1409,2068998919981883390543564107759622),(1412,8855419053355559501905),(1413,1288059731944095769),(1414,1288114711418036256),(1415,1058470171944542378),(1417,16711630934),(1418,2089335797133173826439968242941962),(1419,8296332496021207130562548075782162),(1422,8855473046524315656291),(1424,9150638968851158327395),(1428,1612416766616059942),(1429,68727597850716),(1430,11437499272096421175334),(1433,1139543212648112304),(1434,132506722107537),(1438,1035927976699158551),(1440,14351864157160289263626),(1443,8855473096552094556231),(1444,454634856505789181738788928763192979030086),(1445,1288072926284922887),(1447,1035927976296177703),(1448,1414162722278776874),(1450,262473514573395310948597170186),(1451,921139219441970303187357958226),(1453,1288077325875019790),(1454,13651113095330943262770),(1455,8412701696994047139994),(1457,8855274878243026100282),(1460,113259361722383),(1462,12322888959833724805134),(1463,132506990731433),(1465,136900540366993),(1467,103371644007166285533864018),(1469,1425454),(1470,119853277724705),(1472,1080966175620202523),(1473,12987070831177165439005),(1475,911198831170329072692273528880),(1476,163425616307353245215308726278),(1480,8412526042313250930856),(1481,9298244509318241452204),(1483,1080977166776803345),(1484,1135026963334570077),(1485,8486322008206566809616),(1488,224308023312483),(1492,1932092074401251350),(1494,8634112154473641828406),(1495,1058470170803527855),(1496,8892389114797312303264),(1497,136901010202784),(1499,15385147569556775780426),(1501,1582191371073917348503010435743750),(1502,896344759624742151614636867626),(1503,1053944579802652841),(1504,106390084321065885076029457),(1505,1139543212648267957),(1506,1121528814205984944),(1509,86447051359318076710838304),(1510,990912328639144093),(1511,13355929156955920621615),(1512,1058466322915647630),(1513,842269349062525062),(1514,1116994968142667834),(1515,131955757547609),(1516,1504245711217672239),(1517,16643727447),(1518,131948911976471),(1519,8855473083357954695207),(1520,16644751449),(1521,15503638614),(1522,963883576465236046),(1523,128657222615129),(1526,128104850071694),(1529,1135022565288525917),(1530,1085467577835462710),(1531,8855364996965891448886),(1532,1062978719843836079),(1533,819740898048262171),(1534,927841582420713487),(1535,126450682748951),(1536,2028471242300489109506482273075206),(1537,9298280541963685331113),(1538,138548935098401),(1539,102265051635847),(1540,102258474147863),(1543,13208386729564038815782),(1544,1026923531123097761),(1545,102261091418145),(1546,39879294322437406574149104038595362856),(1547,8744810635517526139046),(1548,131953946067056),(1550,96768767614991),(1552,16175112368),(1553,9298194954321929101383),(1554,1288061932712206361),(1555,9298212941231439978587),(1557,9298240006267967209642),(1558,563012083009732650),(1559,1026919682966675598),(1560,247607957310063223079140941863),(1562,8671005660219421343883),(1565,13355924648408021327914),(1568,1026923531190263976),(1571,9150404784419448447030),(1572,1058471269308424334),(1573,123615100178949695544115210),(1574,1058466323049701515),(1576,1035858154019414039),(1577,127005338452137),(1579,8080516174183870578843),(1580,71032878391039350506381512),(1581,1058472918575866025),(1583,1026919682631098536),(1584,8486430115490425069607),(1585,9663946777),(1587,981886985562406939),(1588,810742502202146832),(1589,1085495067438088337),(1590,86446239720610822038487062),(1591,1396163716999208998),(1593,1612345298024603689),(1596,113256140496911),(1598,75264524651092974677385389),(1599,68727262290027),(1600,16711598166),(1601,792729753027199111),(1602,122408351372412926619615298),(1604,508960090314432537),(1605,123315045737123898500644930),(1606,1288072927291637782),(1607,15503638551),(1608,123617129618052973334986786),(1609,963872581348958266),(1613,1058466873409659027),(1614,1080983769819512859),(1615,1058466322915647623),(1616,96768432914478),(1617,14351864159359312551942),(1618,132505043869801),(1620,3210102802481504583694),(1622,6288116491816483782657345130455062),(1623,93693780387187691868045327),(1624,96768164479022),(1625,96768768655375),(1626,128104447197230),(1627,8597218666330316988586),(1628,12618036865013211848759),(1629,13872496542763753201720),(1630,1010267275345448851108805279782),(1631,132506722099345),(1632,85770027606044),(1633,11437499272096353927190),(1634,9187505471139035340972),(1635,8634112156672665083962),(1638,1825612478804273427330400673480719),(1641,1288108114348269600),(1642,9187527987483609186358),(1643,86447494243329625943932975),(1644,15435874337),(1645,1288072926284922897),(1646,1121528812259319953),(1647,1288055334098878481),(1648,1139531116678127770),(1650,68916815309192502525001883),(1651,1080943082922696719),(1652,9298140877039728304144),(1653,68916815340722098231640220),(1654,123314123386407213708361757),(1655,963856088674541596),(1656,981902378725490711),(1659,91277847448039477437923375),(1661,8670996655769617293516),(1662,1080962878159519856),(1663,1135039612953886896),(1664,986403780672307293),(1665,1288061931168702478),(1667,108203104088588605979025455),(1668,1892438),(1670,85771571437601),(1673,927843781712404495),(1674,8670956114573656211590),(1675,932341891634372743),(1680,9298240005716868702286),(1682,1117012566838542363),(1684,1135043453861503065),(1686,9298275991627162722397),(1687,9298086840441269624910),(1688,1135026965348057115),(1689,963203791195364248659031146513),(1690,136900540342417),(1693,1058448728514699406),(1694,71032730817082911062605962),(1695,94569275564128),(1696,76171181775491893016797263),(1701,96768433111086),(1706,12765664862997775466522),(1707,16175112367),(1708,1058470170803527819),(1709,132503030800430),(1711,199018785882147),(1712,1288072927291588630),(1716,1085497266461343889),(1717,986391134543929499),(1718,12987070831177367224352),(1721,101166815117457),(1722,127005807804470),(1729,139099765014624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546101 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eb43ad8ae10a4d 0x1ab429e88331062 0x16f4047899b106a 0x208c41682e1061e) (w 0x23e41988250be6 0xbcc17d88851335 0x145c66a8bad09d2 0x2f344108a5d0a02)) (q (w 0xbac16483fb106a 0x20b44128cfb011e 0x1ff409988230fa2 0x1bc42ce836308e6) (w 0x18c42ad820f0aa2 0x1e3421f81b7032e 0x146423f85f3105e 0x109441587371052))) (q (q (w 0xc8c0db408f8806 0x20bc21f85bd084a 0xf2c36b408f811e 0x20b441886c91602) (w 0x10941d185bd1046 0xd8c4158133020a 0xb26417843f036e 0x6dc67d85fd1051)) (q (w 0x2094417878d087e 0x15444c2808f0592 0x109441585190b3a 0x17f441542c98806) (w 0x20bc3c6843f036e 0xf2c1fb85ba85c3 0x1a841e8869e85e7 0xb245d682f30dae)))) (q (q (q (w 0x414411882d075e 0x167428c83630266 0x27d441584250806 0x10fc0db85d10aa2) (w 0xb262de808f105e 0xbcc36b83191595 0x20d419782e1175a 0x20ec2de88310592)) (q (w 0x20b421f81b7011e 0x4cc082882f1046 0x100c2ce851906c6 0x1544378882b084a) (w 0x3214623854e811f 0xb2641c8823105a 0xb8604785c90889 0x1cdc41d82c70265))) (q (q (w 0x100c21288291056 0xfdc1f785ba85e7 0x33ec5d687f50dae 0xec441a882505c2) (w 0x4e43b383b3074e 0x20bc411882d06fe 0xbcc2258133020a 0x16741b1808f0ffa)) (q (w 0x100c212882b0a32 0x110a047c08f088a 0x4ce04782e505be 0x4cc2df8449011d) (w 0x4ce134825a811f 0x20aa12dc5a10ad9 0x9a62018825089a 0x1542087c10f1055))))) (q (q (q (q (w 0x2f9443742df93ea 0xbce3ae877285c3 0x65a0ecc1d91165 0x129c53f43239752) (w 0x10bc3468696865f 0x5640af88a90b7a 0x23021bfc79d02ba 0x2fe445e832f1aae)) (q (w 0x1a1413c816d16f6 0x13643ac88490392 0x57c400869709ba 0xe9e239815d02b2) (w 0x32fc1cf81370b39 0x22a426e84db0aee 0x9fc2de83a68763 0x17c43ce80bf0e16))) (q (q (w 0x2eda1d3c4df09b6 0x230445e855b097e 0x10bc43983b1069a 0x16f434b88a906fe) (w 0x5640af870b1002 0x155c199879d02ba 0xba43ce80bf074e 0x22621bfc70b0812)) (q (w 0xb343ce43a7826a 0x15cc3b285188763 0x5740ac815f0e16 0x13dc3df43cb9152) (w 0xf2c000882f058e 0x21244c184730b46 0x14f43ad43cb856a 0x2bbc508889887ef)))) (q (q (q (w 0x298c1998ad110e6 0x200445482e709b2 0x57c1e585690d72 0xb9e460815d02b2) (w 0x1274212837f1131 0xf2c40088a90b3a 0x57c0ae85bf0fbe 0xfee2e0882f02b2)) (q (w 0xccc1d28ab110e5 0xb9c45e84bf14d2 0x200445482e31182 0x156c10787df0d2e) (w 0x5740ac815f0796 0xfec1cf89fd073e 0xb9e38585bd0b7e 0x24bc4cb84ab0d29))) (q (q (w 0xf2c40085cf0ab6 0x23240af815d02b2 0x22a41cf89fd1182 0x14ac0e985da87f7) (w 0x83c4cb89e31922 0x156c2b4870d0e96 0x226462c88bd0a7a 0x1d9455887370666)) (q (w 0x1a5c1fd85730fbe 0x217c3f484cf05c6 0x5740ac83cb1002 0x21cc17388c902be) (w 0xe7c4fe88c1074a 0x1d941d843fb9152 0xf3c2e485cf0763 0x5740ac83cb07f6)))))) (q (q (q (q (q (w 0x20bc17388c902be 0x10f43ce43fb8002 0x22a417388c90b3a 0x19a43ce42e787f6) (w 0x173c1d8882e87f7 0xf2c1e785cb0b92 0x23240af815d02b2 0x308411a81368763)) (q (w 0xa24386413785ce 0x441788a90f3a 0x1a5c3ef81371182 0x57c0ac815d0762) (w 0x24341fd41379192 0x15cc41785cf0aa2 0x22a446481370b9a 0x57c0ae81590796))) (q (q (w 0x10bc1bf83a6826f 0x20bc3ce8443017e 0x1c2c2df85c10fbe 0xb8c0af83cb026e) (w 0x22a4174815d02b2 0x5665fc8b7a826f 0x23aa0aeccdf0ef5 0x15453b415f84fa)) (q (w 0x33a42304055824a 0x4c43b8427d8ee6 0x1dec32d878285c7 0x1da43b587750ec2) (w 0x22bc1098cf685cf 0x22b43b988ab108a 0x7242e286731056 0xba61d98bde8427)))) (q (q (q (w 0x18b2175c13705d5 0x4dc4c8437f826e 0xec609b8962874f 0x22007c137001d) (w 0x4dc2474009826e 0xc8609b83208797 0x292a1fdc1370fe1 0x4dc56d4425826e)) (q (w 0x46609b8118887f 0x30ba221c1371721 0x4dc6204445826e 0x113609b8ce48893) (w 0x2d7a247c13718bd 0x4dc48b44a7826e 0x136609b87da899f 0x33aa006c1370019))) (q (q (w 0x4dc66244db826e 0x137e09b8bb089bb 0x28d21dbc137076d 0x4dc4ed4517826e) (w 0x155e09b876e8a9f 0x76a2b6c13712c9 0x4dc60841db826e 0x168e09b8c488aef)) (q (w 0x21422e7c1370e89 0x2fc40d4137826e 0x300c46181808bb7 0x360a316c001028a) (w 0xb1616282d1043a 0xb0c168821d1a7d 0x211406f86b48cd3 0xb0c0c887bb0562))))) (q (q (q (q (w 0x414a8297134e 0x1c2c27b88448d3f 0x8643dd89a7055e 0x1a7c1688669043a) (w 0x240a34fc0011056 0x6dc65d86ad8b92 0x1b264cc85a114ae 0x82454683cf1155)) (q (w 0x1b2451588b3115e 0x1c4c16088b515fe 0x1e642a88413121a 0x1a7c4598001115e) (w 0x7444d346c984fe 0xacc1a446c98d92 0x1e6405c8cb3096e 0x64c0cc80011056))) (q (q (w 0x64e3648bbf0d92 0xb4445582091519 0x1c4c57f88b3079e 0x1a7c0c982c50826) (w 0xb1445a854d115e 0x22bc34f88b30326 0xad40314193915a 0x18c5df81de80c7)) (q (w 0x64c1128a2b05a2 0x6645e28cb68333 0x9ac4d3857903ba 0x28ac1688063177e) (w 0x64e0008193044a 0xafc38584f70f75 0x15dc63e8845134e 0x20ac0a28c0319fe)))) (q (q (q (w 0x66611281930002 0x1684145827107a5 0x2d6c09081b70ae6 0x2fb4318890d00b2) (w 0x97c0cb85510a02 0x49441588b519fe 0x22cc00082250326 0x17fc20341998332)) (q (w 0x65c06f86310dd2 0xad416388450f76 0x32da0efc0011056 0x77c67f819903ba) (w 0x41128193024a 0x77e0d285f68333 0xafc3dd80df09ea 0x221c2bb89a7108a))) (q (q (w 0x664112819319fe 0x5e460b426b83a2 0xb0415a89a716de 0x8940cc81d104d6) (w 0x2d6c51281b68333 0xf8c1b541d19056 0x6941538bd307ee 0x74402c82031906)) (q (w 0x65c2cf89e70c62 0xacc45a8c7f065e 0x64c09282b50aee 0x13244568199115e) (w 0x64c16780011156 0x9ae647857083a3 0x22b42a685bd1165 0x66445a81d1115e))))))) (q (q (q (q (q (q (w 0x22e20e8c1d1079e 0x186437877300c2 0x72a0e8c2b503a1 0x5cc161820709c2) (w 0x29ec13d828502c6 0x15444af81ed0486 0x1e644e4886f00b2 0x187c32f81970c62)) (q (w 0x1eec09c877300ba 0x21743f284b701be 0x32c2b880eb01ce 0x20ac0c98125036e) (w 0x81e0e888450002 0x58c2ed870b1165 0x81c190834f143e 0x4e43cc89c910de))) (q (q (w 0x37c44a80590f76 0x12dc318895f01b2 0x65c2a885710c26 0x441581b70196) (w 0x64c0e88845024a 0x188c25f8566840f 0x9ec142828102e6 0x197c2b9824314f6)) (q (w 0x1dcc699805d0c3e 0x39c3dd81390f32 0x15c425b8a7301d6 0x20ac453885d0fca) (w 0x18c442281250002 0x83c2a8895f032e 0x2b8c45688af0ab6 0x7440f680011056)))) (q (q (q (w 0x64e10381930332 0xfb404d8ad707b5 0x1ac17a868d0646 0x26e25b85710072) (w 0xd8c06a809101ad 0x216406583a88123 0x6660cb86cd0b92 0xc8a0e8c0bf0f21)) (q (w 0xb6452142078196 0xc8a140c2df05ae 0x74442c82d705a6 0xa040e8c57310b2) (w 0x2fe42668a548517 0x9bc145883d0386 0xa2e0cc81d1098a 0xe1a140c2811079))) (q (q (w 0x15d40ca88570eae 0x131416a82d317f2 0x7441458281073e 0x13ba0cac19904de) (w 0xa06403816d0a1e 0x218416c82d3032a 0x8942bc41958332 0x13a429385010a76)) (q (w 0x15442b486f108c6 0x218c16c82d505a6 0xa040cc8861032a 0xb64169819910c2) (w 0x9cc2df83a8832b 0x2ad4277858f10d2 0x15444c286f113ea 0x219416b82d905a6))))) (q (q (q (q (w 0x65643081d1032a 0x6520e8c2df0b1d 0xda441141958332 0x17344114199832a) (w 0x172c4114281832a 0x1764478428b832a 0x154436686f1082a 0x170443481970b76)) (q (w 0xa2c430828110b2 0x208c16b82d905a6 0x47a0cac199032a 0x312a0ccc06701da) (w 0x15c2059c1950166 0x327a140c7990172 0xa2e577834d06ea 0xec215fcb0b0f51))) (q (q (w 0xb3e1a6839d083e 0x40623680a70201 0xb4e17583dd0849 0x34ec20e87110019) (w 0xd3425c42d58386 0xb661de830885af 0x20d216fc43d0a31 0x5540de430997ba)) (q (w 0xcbe6008416837b 0x9ec63780390ea5 0xcb434286e916b6 0x12ec472436b832a) (w 0x1b741e087370a32 0xecc17943758826 0x1b741ba833717ae 0x14840db42f38826)))) (q (q (q (w 0x2c0a183c2ed060e 0x10ac01c80e90036 0x4d425b85710646 0x9da19bc19507a2) (w 0x2e2456180c718e6 0x1154347852703aa 0x156c10784bf0b0a 0x3b42a886f112be)) (q (w 0xf321bac19501d2 0xea628484e90626 0x1faa1b6c36d1785 0xec609e814314be) (w 0xf021edc42d1141 0xc4c32e4415885e 0x107e0ca84ab08ee 0x15f20edc36d03b5))) (q (q (w 0x263408e42218442 0x2584211427784ee 0x441a436d823e 0x12ae2b880b9084b) (w 0x65c3188b0b0f45 0x20d407a87c501b2 0x4bc45740f58002 0x3d43d180cb0d5e)) (q (w 0x15cc3b688af111a 0x12ee1b488350e16 0xe0e36f83830b39 0x4ce00081330975) (w 0x9ec1bd81710c49 0x13a60ca80cb1592 0x23445ef86fb11d9 0x15142d285bd0cae)))))) (q (q (q (q (q (w 0x2cac211846f11c6 0x22fc3f98cfd0306 0x23945bd84130e86 0xac42b4892911b2) (w 0x13d607a87210976 0x24a428a874f0dfd 0x65c2b48b2b0c62 0x1640b188d1097e)) (q (w 0x80455287c508ca 0x87415382b30406 0x13d41588cfd0306 0x11cc3f982b511ca) (w 0x93c12988350c56 0x3d439088d90266 0x60e0ca84bb0152 0x2dec0d289ad0c7d))) (q (q (w 0xac415a86671856 0x12ec2e488d1098a 0x60c4f98253106a 0x4cc07a80a90016) (w 0x13de06584b689eb 0x159e5bd89ad08ca 0x159c29a8c5b0989 0x33f42b082a70566)) (q (w 0x271c12784bb0562 0x2c4f98253106a 0x13da127c0f50152 0x60c1274253935a) (w 0xad427a888d0266 0xacc23241838266 0x1642b689ac849f 0x23442e088350c7e)))) (q (q (q (w 0x69430085bd16f6 0x13d607a8183055a 0x15862dc82730835 0xc8402c824f16b5) (w 0xf1c2c78561168e 0xccc5268471111a 0x1a3c31886cd1432 0x234425f81970ab6)) (q (w 0x236448e88350b7a 0xab40d284bb09ea 0x1db227ac0f50306 0x22341e38abd0b7a) (w 0x29041dd807e8ac3 0x159e00580070606 0x1c9429b86330e35 0x12f4175858f06f2))) (q (q (w 0x213c0058d3d0ace 0xc841f083c70976 0x23621bcc0f508be 0x12ec42782430bc2) (w 0x17241bc44bd96f6 0x3d425e8c9b0e42 0xde625d884f0486 0x1f3225ec4ff11a1)) (q (w 0x22343d1812d17ae 0x117e22f8320825b 0x12fc0b1832b0979 0xbb42c7827b0736) (w 0x15441918a1912be 0x22341e380cb0ab6 0x15b41c888d907ca 0x742195c4bb01ea))))) (q (q (q (q (w 0x20d42e588d1097e 0x15b446c83c70656 0xd1c17584bb01ea 0x1db41e041d187c2) (w 0xe7c36e88af00aa 0xc0c2b0839b0d8a 0x179446885570b7a 0x90c42782ad034a)) (q (w 0xbac0e88001106a 0xf940058333068e 0x117c05480a107c2 0x3d402c856d11b2) (w 0x16422f846d0976 0x744236430381ea 0x2d6a0e8c0f508be 0x1584367832d00aa))) (q (q (w 0x6942f288d10aae 0x11b434882ad0666 0xf840058243109e 0xf9444680a90142) (w 0x15b446c845f0606 0x10940e884bb01ea 0xc0c1e3812c80ab 0x32c02a80790efa)) (q (w 0xf944468001106a 0x1fc2b6894c80ab 0x15407a800b000e 0x15b457d8a40800f) (w 0xacc41a866d08ca 0xedc44683c70002 0xf941f084bb01ea 0x1312003c00700aa)))) (q (q (q (w 0x12ec0058d3d06f2 0x163a03fc00700aa 0x20d41218379163a 0x23642ad8a190002) (w 0x1c4278055078e 0x1fc21240078976 0x17844274007800e 0x2dec00088350486)) (q (w 0x1c39088d90976 0x12ea02ac84f01ea 0x1e8c05c884f0eb2 0x8740868bb280ff) (w 0xa2447182c319fa 0x2ac05787a300fe 0x154099800701ea 0xa242df88e280ab))) (q (q (w 0x15413787a3019e 0x12ec02a80b10eb2 0x2e042554055909e 0x109402a84650f46) (w 0x13d459588e280ab 0x12ec003862b08e6 0x1e02a82b511ca 0x173415681a50cd5)) (q (w 0x1c43c80f50b92 0x223425287a280ab 0x21e40cb863100aa 0x27ca02ac24f000e) (w 0x2c02a8b7b0c02 0x108202ac0f5000e 0x2dec02c877d02f2 0x21e412984b719b6)))))))) (q (q (q (q (q (q (q (w 0x93c06581970c62 0x32c20d8b471832 0x22341e3891d106a 0x65c366805507ca) (w 0x236202ac183000e 0xe0c4a9407f897e 0x4bc000883500a2 0x21e43d18bd70176)) (q (w 0x173400388af111a 0x2f2c6b98b7a80a3 0x9fc09c88af025e 0x13c428d87c50efa) (w 0x18c43d180b9184a 0x14441a8243032e 0x154427800710f2 0x26b436540078976))) (q (q (w 0x2860ca8a1680a3 0xa055c1950c41 0x6543124003832a 0x2c60ca8626815f) (w 0x1bca067c1951541 0x65435040f5832a 0x4b60ca899a821b 0x186a099c1950d49)) (q (w 0x65430f4183832a 0x93e0ca8b1683a3 0x16ba129c1950e0d 0x654371426f832a) (w 0xcae0ca8b888607 0x36a1bcc1951629 0x65421840db832a 0x10860ca8c8487c3)))) (q (q (q (w 0x131a212c1951915 0x6545a04431832a 0x12960ca898888bf 0x152a255c1951945) (w 0x65461844bb832a 0x131e0ca8cec897b 0x422078c19501e1 0x6546664109832a)) (q (w 0x111e0ca844689e3 0x19ea21dc1950875 0x6543a744f5832a 0x14de0ca893089ff) (w 0x16ca1d6c1950759 0x6545dd454b832a 0x15860ca87228aaf 0x196a2b3c1950e95))) (q (q (w 0x65411f4575832a 0x68e0ca81a2847f 0x1e9223bc19508ed 0x65412a45a5832a) (w 0x16be0ca872884ab 0x26a2d9c1950eed 0x654048409b832a 0x2f7c3a381c88123)) (q (w 0x29820cac83516f6 0x45fa45c18002 0x8e08280228bb3 0x1cfa082c0010b59) (w 0x17cc05b461b93c2 0x152e095854a816f 0x1bd2029c56300a5 0xd3c0058409124e))))) (q (q (q (q (w 0x17342aa461f86d2 0xc822e6c5cb0c3e 0x1cc405461f869e 0x5540c0462180b2) (w 0x14026892082ab 0x173403d834f1382 0x60603d834f0642 0x207c27e80290641)) (q (w 0x1403d81810c3a 0x1f743b34029869e 0x1df203dc8351056 0x17ac5bd418185ce) (w 0x2bfc21188b485cf 0x187c0398abe89fb 0xe7c2d682128bd7 0x1cc00584cf072a))) (q (q (w 0x131428b83dd0092 0x12e423684730b92 0x2dec30f85eb069e 0x6021cac5cd0052) (w 0x84c31084fd05d2 0x1cc005807b020a 0x256c2f5861f0092 0x1d0c0e48673032e)) (q (w 0x2dec26285170826 0x17341a784b90052 0x1964104837280e7 0x1cc2d681c90ce6) (w 0xe5426c830105d6 0x11cc2e484c50a2e 0x2dec2e6800b08da 0x187c02480590052)))) (q (q (q (w 0x11c41ee834f0972 0xf1c6544049869e 0x182c5ed87cc80e7 0x6dc2f580590e16) (w 0x2c37a861f0b9a 0xd3c23883c70092 0xd3c18d8c348093 0x1360248047009a)) (q (w 0x1dec5cd85b90ef1 0x15cc0cb86310bbe 0xe7453b861d05da 0x17341a780051286) (w 0x12402380f901b2 0x160148b7b009a 0x293c3bd87090ed1 0x65c318811f0bbe))) (q (q (w 0x15cc16e410596f6 0x173402480d90303 0x1acc29f83408427 0x20840588bcf0d1e) (w 0x2eb441988350e06 0x83c06580c30fa2 0x36404542e98ab6 0x12407f81c90c66)) (q (w 0xa45bd804d0b9a 0x141424c85b88117 0x1f543eb816d0162 0xc06384884f1096) (w 0x22c06080b90f42 0x1bc408f801705d2 0x65c2a885710c62 0xd4225837d0426)))))) (q (q (q (q (q (w 0x140148b7b01b2 0x173402480ff009a 0x1242b989268117 0xca40bf87b28427) (w 0x22c20181b70196 0x17340148b7b01b2 0x12407f821301f2 0xc04122827a82ff)) (q (w 0x212c426806902da 0x72434283290d96 0x16ba174c5510de2 0x22ec426820d07fa) (w 0x45418086590fde 0x102417480c1018e 0x19cc31986f102fe 0x119410981c90aa2))) (q (q (w 0x134002808b0806 0x2dec2e6803506fa 0x3fc07c80d90052 0x3e41a440058092) (w 0x17dc41040358092 0x28c026cb7b0e06 0xd407f80d90052 0xd3c00289c1036e)) (q (w 0xa62e68049008e 0xe7401484f90a2d 0xd3c0248047000a 0x1464d879a800b) (w 0xa605380050296 0x11aa01acaad11c9 0x7541954047867a 0xcec61d85270093)))) (q (q (q (w 0x29e2878c0e8117 0x23e207cca9f0a6d 0xb3428d81970b0a 0x300208ac289017e) (w 0x6c0bfc31106c6 0x1ba420a85190072 0x104c36e812f12a6 0x1b3405f84170c62)) (q (w 0xe0c25b41d5832e 0xbd457b84f08427 0x28c443e42e98d8e 0xc6e0c186228603) (w 0xca664f834d0051 0xcf63cc82231245 0xd3e1e383cb1265 0xcd211fc23f0eb5))) (q (q (w 0x964292842b084e 0x18c417a859507a2 0x9660cb86d50d9a 0x5560e78155143d) (w 0x73e17a84cb032d 0x90c14480b904ed 0x126c22f8476866b 0x232c318895b0332)) (q (w 0xb21b9c4790ffe 0xcfc05843838d26 0x116c00b83d70266 0xdc2b886510bde) (w 0xcfe0cb86d501c2 0xe841c5835f0b89 0x11da1cac1970d76 0xe2c00d83130306))))) (q (q (q (q (w 0x6640748451070e 0x3360e880cc870f 0x247a1c5c4790c1d 0xf2e0e487c10d0a) (w 0xf5e00085b30805 0x12921fec12f0e1d 0xa842fb81a7035a 0x19a2150c1c90c66)) (q (w 0x21142b9875904fe 0x4941a480b90566 0xff43cc80010806 0x21143ac8572882b) (w 0x1e6405c827f0566 0x4201812505a2 0x10c40a7445187fa 0x12e62cf84408933))) (q (q (w 0x34fa115cb4f0455 0xff4228822f0452 0x2e42e483ca8453 0x1e640008403024e) (w 0x10545bd822907fa 0x100c2df87c90512 0x1e6411481270002 0x744354412787fa)) (q (w 0x49e0938abe8453 0xf2e3e586150f89 0x2dea1fec4870c1d 0x1e45bd41ff83fe) (w 0x89e1138b7a882b 0x9bc20284af0845 0x12cc2fa840484df 0xa1c1e6826f075e)))) (q (q (q (w 0x18344cb87130e62 0x9be216855b0826 0xd12228c12f0f41 0x2f9a257c0ab0d62) (w 0x1e8421e88dd0b7e 0x132e03583028967 0x1a1402c817b04f5 0x16720bdc1c9096e)) (q (w 0x88c46c877b0766 0x1b7a26cc451044a 0x12cc45d87ef03aa 0x441987a1017e) (w 0x18320eac5bf1116 0x2364278c59d14de 0x233c26c83c509fb 0x1e8446e828908a2))) (q (q (w 0x12cc0ea80011066 0xcd4426450f8b92 0x29ec426433581b2 0x1b3c46f82b50d0a) (w 0x2fc1448a8304b6 0x96e00088330f42 0x237c01884870f85 0x36419a82b501f6)) (q (w 0x114412d83c708d6 0x143c44580bf0512 0x75446e83cf0722 0x441987a10966) (w 0xf0c45885e88063 0x11441e7803108e6 0x75446e82890966 0x1e84287888b017e))))))) (q (q (q (q (q (q (w 0x13f2018c0011066 0xc446784d90e1a 0x12cc228850f1116 0x1e840ea88dd0512) (w 0x1f0a018c0011066 0x146446f847b058e 0xc444e84510e6e 0x3b45aa40318966)) (q (w 0x260425e80e4817f 0x39605c828904ee 0x20cc0ea888311b9 0x190212dc7a10002) (w 0x18f405680d50826 0x11443f780690956 0x10f4144803116f6 0x20cc05c81d511ba))) (q (q (w 0x2b607387a10002 0x22841e180150121 0x257c36e80d704f2 0xa2432788fd0c86) (w 0x169c0564015887a 0x48446f825b0b52 0x2dec07280eb002a 0x22ec0ea88dd0062)) (q (w 0x441980b90fde 0x1f0c16384510f42 0x54159884c802b 0x6b415140158f86) (w 0x2c415a884d01c6 0xc6426388df12ce 0x183428c8a9d0ab6 0x114445d87ef137a)))) (q (q (q (w 0x10f4144803116f6 0x2f400a81d511ba 0x1e840008833016a 0x16ac132851a8063) (w 0x35a048c10d0e56 0xc6418f83c10dc2 0x10f4144860d0122 0x1e840ea88dd0062)) (q (w 0x22ec22880011066 0x5424384850902 0x75446e843d059a 0x146400088330f42) (w 0x1e840ea88dd087a 0xb7c46e409188a2 0x2b622887a103aa 0x259c06a81070059))) (q (q (w 0x29ec341867d0c8a 0xb415a884c805b 0x244056848711be 0xa2421e80150062) (w 0x20cc3d081d511ba 0x15c200ac4510002 0x6c2dc402d81d2 0x10434740318032)) (q (w 0x62c0fa4091807e 0x30c207824e815b 0x2f60dd8b7a816b 0x2dea06ac2911165) (w 0x1a3441840d785aa 0xe41b1832e81c7 0x146436683110036 0x65c36f8571096e))))) (q (q (q (q (w 0x1f8444b857f112a 0x1f640bf40e5826a 0x84c28c859d10e2 0x15c425b80390036) (w 0x41e0cb86cd082e 0x41c20c410d8dbe 0x65c34686cd10de 0x21d410988aa820f)) (q (w 0x6c2ab4107820e 0x6b6346886e82ff 0x22b209ac135048d 0x8640de41bb83aa) (w 0x1040e741bd8002 0x28a41ea8067023e 0x261435c8a9f0746 0x14642ce80c9065a))) (q (q (w 0x1a340e485510ad2 0x2ebc5bd41cf85ea 0x5cc057866083ab 0x866487889483eb) (w 0x17bc6aa893d023d 0x91e0cb86d50c62 0x2d22127c0cb1985 0x2bc41d284270856)) (q (w 0x211c3f38ad105ea 0x96e427884b107e 0x60c2ab84770fb9 0x86e10d855c84ef) (w 0x1fac44d8b3d066d 0x21d455688d08523 0x2d407c8af08547 0xb364e683d481f3)))) (q (q (q (w 0x29a16ac3af0b39 0x6940b1875b13da 0x4fc09e81fa8623 0xcbe4c98268863f) (w 0x110a19ac6e9086d 0x1034223439183ba 0x10b422343d5885a 0x20b42238838882f)) (q (w 0x140c13744199062 0x12dc216877e886f 0x2bc4351887c8887 0x20944c980e2888f) (w 0x110c08340e38aaa 0x235404d887c8887 0x41c21687fb08a3 0x1206133844088f7))) (q (q (w 0x1bb205ac0b50a6d 0x2272242c4c30162 0x152c41444b38aea 0x20b43e888210f62) (w 0x17141c0845a897b 0x12f625e882a88b7 0x76423c83731075 0x18c408f857108b6)) (q (w 0x117c3114373832e 0x13660658d0888b7 0x118227ec39f0e99 0x10fa1d0c3a10906) (w 0x2ccc175813707fe 0xbc41c441378c52 0x2bc210806b0746 0xccc2c784c10dd6)))))) (q (q (q (q (q (w 0x11cc235846d078e 0xe8429b42f18a46 0x15c403586dd0606 0x84e25b82130826) (w 0x211442783a51329 0x238a1c4c83f10a6 0x2a2a1d1c6a3088e 0x15821ffc4d309aa)) (q (w 0xe8424d8133086a 0xb2418c83cc8843 0xbb402c80728593 0x124c267839908d2) (w 0x1ce1728347076a 0x32c18cc5730aa9 0xed60638120868f 0x111e2b880d90d5d))) (q (q (w 0x118625b84cb0ae1 0x118406380c10161 0x124e14e827a88d3 0x10b4265c0cb088d) (w 0x11c2aa44cf8aaa 0x145e32987628a1f 0x1222169c9c505a5 0x11d42c385850752)) (q (w 0xec49b845d0ade 0x1b542098731007a 0x11762a886f1032e 0xfe431c869d0685) (w 0x24f21a1c55700de 0x19c439680c306be 0x19c08f4525802e 0x10d421c80f48a97)))) (q (q (q (w 0x104c1c48aad0e26 0x213c41f83a5108e 0x126c21a80f48713 0xffc1d28aad15e2) (w 0x1b54077837287ff 0x1d0c5094373832e 0x1514294455d8826 0x2b3405345298356)) (q (w 0x15fe2d08440814f 0xe1e1d2838715e1 0xbaa2c2c1190735 0xca22cac3b71356) (w 0xf6c2398329873e 0x30242b843db8d46 0xd7402084ae8b3f 0x11021aecb6d071e))) (q (q (w 0x15521c7c4d709aa 0x1f436d40a38146 0x14390856d07c6 0x47406c8616895f) (w 0xb6c1b180f48b4f 0x14fc1b1840481eb 0x274058841085b7 0x48c401841b00ce)) (q (w 0x2542091c6cd0c62 0xd7436186b7130a 0x44408980e70606 0x4460938a1b05ea) (w 0xd7636c83950915 0x2d2a1b1c43b0f1d 0x104607583030166 0x28a29fcb63107d))))) (q (q (q (q (w 0x1ac1da40a38ae6 0x3ac0738378876b 0xfe40cc818286f3 0xcec318841f05f2) (w 0x65c2ce865d0b8a 0x212c41f853f109a 0x11b20ccc8470faa 0x121c3e042f995da)) (q (w 0x16a629b81ce883f 0xbd404d80f91559 0x211c425884f0a7e 0x65c35d84130dba) (w 0x3e62a886f10762 0xd721d8c33317b1 0x30b43ff435d87e6 0x16ae09f81430fde))) (q (q (w 0x2fdc10983a10169 0x20843e8883b04d2 0x104c36e8825105a 0x7d205ac1970d76) (w 0xc020fac187027a 0x74432f81730952 0x93c09e8019030e 0x15c44af803901ce)) (q (w 0x90c28d8551096e 0x2f5408a41738196 0x15540b988530f1e 0x2c220b9c4e10b92) (w 0x1f8a109c3c11ada 0x241c22c87711a6a 0x16be0c98b7a8783 0x108423483030a95)))) (q (q (q (w 0x228c3f08897114a 0x18c420986dd06e6 0xb1c1b9454b832e 0x2094414882b097a) (w 0x174a1b9c0011042 0x16ce00088450486 0x111a0b9c173079d 0x7d413d45cd885a)) (q (w 0x7d61218a7b01ce 0x323a0b9c5bd02e5 0xd2c3d845e98002 0x17a42308a730842) (w 0x104c0cb86dd0c62 0x20b4412882b1072 0x40b987d11042 0x10b407241738b7a))) (q (q (w 0x17242aa85710432 0xd2e26c85711a4a 0x118625b87b90b39 0x58c42985db0f1d) (w 0x15b40bd8a1f0486 0x15c44af805901b2 0x15540028551096e 0xc1e18384608bb7)) (q (w 0x5ca2d3c91b0b4d 0x13641a585c90bb6 0x17ae12185e08bb7 0x15b400a83070e2a) (w 0x12dc2b8805901b2 0xd2c2e481730002 0x16cc2ed8b7b09b2 0xbb4230434b8b7a))))))))) (q (q (q (q (q (q (q (q (w 0x20ac3c6842f0dbe 0xd2c2e485550bd2 0x20aa0b9c1730002 0x15542b88c670b9a) (w 0x5cc1e7434b9072 0x11862e6885282e7 0x357c34780b11741 0x13662ad820f035e)) (q (w 0xd341ed842d0b4d 0x16ce16387008b4f 0xf5a2edcc131089 0x257c1ebc24f027a) (w 0x100c0938a1b0aa2 0x2afa2f4c00102e6 0x49416885f58446 0x90c28d827f0c1b))) (q (q (w 0x286c00084030196 0xd7c600451b824e 0x2aac17782f7157a 0x1040cb86cd0a42) (w 0x5cc2f485da85df 0x5cc28d85da85ef 0x68a0b9c2f716f6 0x1ef40c2820d02d6)) (q (w 0x37c07581f703fa 0x72431986730226 0x225c2594185835e 0x3bc64e8d310466) (w 0x49c50d80cb0226 0x68e0008403058e 0x8620b9c173079d 0x1192171c0ef05c6)))) (q (q (q (w 0xccc2368495030a 0x39c0fe816b09b2 0x19cc06c811301d6 0x68c38041858392) (w 0x257c2ac827a8347 0xbde0e486330aa2 0x20d43818c2d1075 0x22b21afcbad1066)) (q (w 0x17ac1af4015802a 0x15c193839686bf 0xe9c2488059076e 0x1ec40808d03091a) (w 0x23ec1998767058e 0x6bc5d688350a5a 0x72433981970c62 0x5cc1af855b041e))) (q (q (w 0x1f0202bc0050002 0x2abc06f816d058e 0x6bc02b82430e12 0x724339855112be) (w 0x15e000817306be 0x11cc16f873913d1 0xb1c3d881010f1a 0x2eb4415852d0666)) (q (w 0x83c0cb8631035e 0x40b9835f0ab6 0x1de2080c015000a 0x5b43e088fb0272) (w 0x1c2455780df17be 0x6bc02b81010486 0x19cc2a8895f002a 0x15e0b980010392))))) (q (q (q (q (w 0x340c080c2c70f61 0xd7216fc00117fa 0x11a41518af100da 0x2d3c5ef816d18c2) (w 0x2abc06f80eb027a 0x15c16f82430e12 0x18c420986dd035e 0x19cc2a8895f032e)) (q (w 0x541af85f30392 0x15e225800102e6 0x49c50d83d70805 0x319c39742a38002) (w 0x27fc55742df8002 0xb7c1218709054a 0x19cc31982a300ae 0x42a881c912be))) (q (q (w 0x15e00a81af02e6 0xeec3e98a870609 0x1423884a707c6 0xa9406c82dc854b) (w 0x2fec02643058002 0x14f42958333060a 0x15cc2aa80b51076 0x20ac2ad820f00ae)) (q (w 0x6bc41a88fb0ece 0x7243398b7b002a 0x1c2c41c404d8002 0x1342f980b5882e) (w 0x20c4416882b106a 0x15c00085730aaa 0x235a026c17316f6 0x232a182c8b70aea)))) (q (q (q (w 0x83413d84a5071e 0xc1467b816d0422 0xa3a193c0eb0b56 0x2d44344835d885e) (w 0x10c435785cd015a 0xc9c3f988af032a 0x1d0c00a81af0002 0x19cc2a8895f0826)) (q (w 0x36406581c90c66 0x2d6c03486e901ce 0x6565bd81970c62 0x836108820d0949) (w 0x33dc0b6827b1702 0x65416387c10f7a 0x2d6c53980eb00d2 0x5402680cb0dd2))) (q (q (w 0x2dec02b85730aaa 0x15444af81970c62 0x1360b981c90ce6 0x18fc119830511a1) (w 0x44c3974195835e 0x6560008403032a 0x6bc089863f0309 0x100c06581950e5e)) (q (w 0x42b98555009a 0x2dec02b801502e6 0x2dec16f8014809b 0x1ba418c4185809a) (w 0x2abc034820c832b 0x33dc0b6863f112e 0x246407780eb193a 0x19cc2a8895f035e)))))) (q (q (q (q (q (w 0x65c31881950392 0x15c00a8173030a 0x1cba02bc04d16f6 0x2dec02680570346) (w 0xf1c680404d802a 0xa74199858f14fe 0x20c45d683f714d2 0x33c2b3405781b2)) (q (w 0x20e41a58993022e 0x15c2b985550e16 0x1340c9801501d6 0x1d0c41a87d1105a) (w 0x27d40cb86310826 0x5cc2ad820f0aa2 0x248202bc0011076 0x1e320c2c39d1282))) (q (q (w 0x209413483a10b4a 0x6940d98333030a 0x545d683f714d2 0x20b4418804d0326) (w 0x1b7400088350fa2 0x5cc2ad820f0826 0xa320d1c01700b2 0x253c2b3818b0d16)) (q (w 0x20e44c98b870e1a 0x15cc2aa8a530e16 0x15c2b8811f0346 0x64c00a883b0a7a) (w 0x20d44168831009a 0x18c420987430e26 0x15e0b98001032e 0x6ce00080df0201)))) (q (q (q (w 0x8f427a8507014d 0x17dc0d285d7012a 0x1f4441681731062 0x18c408f80590002) (w 0x1552053c571032e 0x6cc0538573016a 0x64c00a80570be6 0x20b40b98831009a)) (q (w 0x280a02bc001106a 0x64c41d840d0346 0x20a43098597009a 0x12f4163800100ae) (w 0x1e7a02bc00100ae 0xfc41ec40a782e6 0x12fc05ac58f0b16 0x2e418186c3014e))) (q (q (w 0x15444fa80cb018e 0x16ac12180e701de 0x15040d5875a8347 0x7d425f858b06f6) (w 0x29ec13d8019015e 0x7b42d581a3096e 0x3ac2a889f512be 0x2c4a0d1c24301ce)) (q (w 0x12fc294858b09d2 0x23443f988e50c12 0x27d44af82430346 0x5cc2ad820f0aa2) (w 0x108a0d1c0e701d6 0x14ac199846d08e6 0x156c10784130e86 0x13a463f41b38a7a))))) (q (q (q (q (w 0x257c0d9829d0356 0x36407380eb0aa2 0x6cc385815e8367 0x32c35780150b56) (w 0x1db20afc0d90326 0x10bc053815f0e16 0x15cc2aa80cb0d5e 0x1340c980150346)) (q (w 0x27c2053c0d900ae 0x225c2098743084a 0xf044e18d2482bf 0x5c425b805d0036) (w 0x3440af8303018e 0x327469887e10a7a 0x5407780a71232 0x104c389804d0326))) (q (q (w 0x154437881970c62 0x2d2053c17300ae 0x1f74037415f9346 0x2c431d842515e2) (w 0x17fc2b9406f8156 0x68e37480ab8aaa 0x15c0cb8631014e 0x5cc16389dc814f)) (q (w 0x159427484888367 0x171457881ab06ca 0xccc239852d0a4e 0x11c423587ab061e) (w 0x135c1f88809087e 0x12fc2c7858b078e 0x257c20986dd0486 0x83c2a889f50de2)))) (q (q (q (w 0x138c16d41ab8ab6 0x1f744a8848b1582 0xc0c2ab86c30db2 0x1b3420987130dba) (w 0x37c2ad820f032e 0x3bc04d80e701d6 0x79416387c883eb 0xbec13d84ef0646)) (q (w 0x1544378895f02e2 0x8f616387aa8423 0x1abc108842703e9 0x15540658b5b0b9a) (w 0x65c31881ab0ae6 0x8f407380eb0be6 0x2e020d5c0d901be 0x6cc0d581f5858e))) (q (q (w 0x29c0d185b303da 0x5402b81970c62 0xd0202bc04d0326 0x6443c440a786c2) (w 0x6463068297052a 0x183413f870d01aa 0x1e8c09781271436 0x15c0c98cd9025e)) (q (w 0x2bc2026c173009a 0xbe41a6887505e2 0x3ac06c84c50486 0x23443f588b701ce) (w 0x65c35d84130dba 0x15e46b855113ea 0x1c2c46a8573099d 0x3560b980011062))))))) (q (q (q (q (q (q (w 0x277406a82c700ad 0x5cc48c80011062 0x15e02681731156 0x72431982430e35) (w 0x5cc26281bd1856 0xc4c03740d5809a 0x9a424f806b11de 0xbe4199834d104a)) (q (w 0x1f4441a8c671076 0x1b7435d80d5105a 0x42628413032e 0x36402681ed02e6) (w 0x1bda06ac0e701d6 0x1c2c16b804708e6 0x1734257847a808f 0x1c2c02385550196))) (q (q (w 0x10d4244404782e6 0x1bb42b384c30872 0x1544378854b0606 0x151c07788970fc2) (w 0x68e20987130a06 0x5c425b801b1385 0x6e2a886f1018e 0xc0c0d185370acd)) (q (w 0x349428185470036 0x327469887e1112e 0x3bc06c8523008e 0x1c2c209871300ae) (w 0x68e000804d01aa 0x15cc2aa83db065d 0x1b740d18c671072 0x406a870b0826)))) (q (q (q (w 0x3d42e240d5809a 0xf141fa812d0756 0x270c26882711976 0x1aac36182fd016a) (w 0xffc479845f0606 0x31c05c87a70a06 0x17cc07380eb01de 0x104c39887130dba)) (q (w 0x90c2a889f50de2 0x814160844481eb 0x12dc13d805902c6 0x15444af852301ea) (w 0xbac18781f50486 0x15c2aa85bf19c2 0x131406a8a8101b2 0xa3a07ac04d02e6))) (q (q (w 0x12ac222868704c2 0x640c3842f040a 0x111c02c8163027a 0x2d6c1278ac90b9a) (w 0x18c412180f50196 0x4042a8895f032e 0x16cc06a80df0002 0x264c20c401981aa)) (q (w 0x105c69240f5906a 0x3d40238c9d112e 0x642b9870b0aaa 0x5cc00080d50be6) (w 0x15c07780d9009a 0x90c38d8c2a8033 0x131416380011056 0x18cc06f87bb037a))))) (q (q (q (q (w 0x15b443740478392 0x2d6c04d80d580b2 0x11c2b985550196 0x1f9410c81970c62) (w 0x5cc00080191056 0x15c07780d9009a 0x6f40ef8c2a8033 0x13400c8173098a)) (q (w 0x20e41ff8824808f 0x148c2aa8a3f059e 0x20d402388050be6 0x47c02c85ff1062) (w 0x15c436e87130c62 0x5cc0008413032e 0x40c08019009a 0x32c05540478032))) (q (q (w 0x4023882b0ae2 0x85425d40478032 0x12d420284750872 0xecc5e087dd0042) (w 0x140c1be845d0686 0x15542df883906e6 0x5c20987130dba 0x17bc3e8882d1062)) (q (w 0x47c2ff882b1052 0x5cc2b881970c62 0x15e000852303da 0x15c0618259048d) (w 0x1f4441588351052 0x5c2ff8831105a 0x65c2b88631023e 0x13429181730002)))) (q (q (q (w 0x28c02bc0470032 0xf54501409b8032 0x20b441a88291072 0x5cc000809b1062) (w 0x11e02b870b008e 0x15c402383471055 0x6600c800100ae 0x1acc1a2849f0f45)) (q (w 0x125c18f83950606 0x1aec08b80c70172 0x3ac0e48673032e 0x15e2548cac808f) (w 0x15c2258523008d 0x90c02684c50b9e 0x645bd855112be 0x1e4a023c00102e6))) (q (q (w 0x15c05c80470102 0x2dec02680010b9e 0x131400c855112be 0x9ea023c24302e6) (w 0x407789ff095a 0x5cc2a8895f16f6 0x6402385ff0486 0xa741068654808f)) (q (w 0x21d443888790137 0x164034856d00ae 0x3ac1a384b70952 0x19cc2a8895f01b2) (w 0x18c40ca80ab8392 0x425640f5832e 0x1a404d410181de 0x225c08084b704f6)))))) (q (q (q (q (q (w 0x3ac48c8c9d13fe 0x15444af800101de 0x26e0b981c90ce6 0x652080c1430909) (w 0x402380f50136 0x65c3188b7b009a 0x8aa023c1730032 0x45bd824315c6)) (q (w 0x3d600c804702e6 0x5cc00080ab0135 0x402380f50d6a 0x11e00c8b7b009a) (w 0x20945fe819d15e1 0x2dec06c8c670b9e 0x2ae21c82d48137 0x4cc5aa83f90161))) (q (q (w 0xfac2df88390156 0x17bc29285550b2a 0x19448485cf1052 0x20943b3805900d2) (w 0x2042ef8571023e 0x18c435d86d50136 0x131420981970dba 0x20b40b98b7b0a46)) (q (w 0x26e00088350fa2 0xa94236847300f5 0x1434254407b869a 0x104c36e807b104a) (w 0x36406f8c670f62 0x26c000850c80f7 0x13400c80471056 0x26c03d85710002)))) (q (q (q (w 0x13400080471056 0xbda00cc01916f6 0x32c0008403067a 0x90c09781271436) (w 0xa8a023c0010806 0x11c03dcb7b03d6 0x10b4177849e808f 0x1fac46888d510ea)) (q (w 0x1b943c9409b916e 0x65c35d81271436 0x1db4346887881eb 0x286c065809b01ea) (w 0x65c35d812f0806 0x26e0898001024e 0x1f403c83e30021 0x46002856d0e42))) (q (q (w 0x26e38580d90136 0x88c17a812305ed 0x32c3fd887b10fa 0x420181271436) (w 0xb1c61140f5832e 0x100c50d850304de 0x1ed443c8001024e 0x10b439985210fb2)) (q (w 0x1b340958cd901ea 0x49c50d80cb032e 0xc8a07ac0010806 0x18741768c07069e) (w 0xd342b688f7141a 0x1b2c02c80f50267 0x49c50d80cb0136 0x1c2c22580010806))))) (q (q (q (q (w 0x1340b98019008e 0x3d60b98cd88137 0x50e0b684930c7d 0x286c065811301ea) (w 0x15444af8b7b0806 0x400c81270136 0x31cc281828e81eb 0x10c4080868909d6)) (q (w 0x9ec13c80c50472 0x14443a87d918c2 0x1544378895f0002 0x1a40cb86311ac2) (w 0x4cc06586cb00ca 0x2dec07a86cb00b2 0x148c09780470136 0x286c0658173009a))) (q (q (w 0x400c8403024e 0xbe41998060808f 0xb1406c82230b32 0x2dec13f85ff05ee) (w 0x131412182a314f6 0x100c50d80cb024a 0x257c0cb86bb115e 0x14600081270aa2)) (q (w 0x286c08882f515e9 0x444374061824e 0x112c29180d900c2 0x88c17b40118fca) (w 0xbd402d81230ee6 0x65c35d87e50196 0xac38f84b480b7 0x2f44506861d073e)))) (q (q (q (w 0x16402d886f069a 0x22cc48080110d96 0x100c50d80cb0e16 0x104c38988ab0896) (w 0x409385510de2 0x32c08981428023 0x283202dc1271436 0x19463c810111fe)) (q (w 0x16c365805900d2 0x2dec1158b4f0482 0x257c37880510022 0x11c45588af0aa2) (w 0x32c0b9804d0a46 0x6420181271436 0x88c17140118002 0xa8c5bd85ff05ee))) (q (q (w 0x100c50d80cb0486 0x49c2a8895f0022 0x2df2023c0010032 0x14600c801101de) (w 0x286a030c1df0405 0x18204dc127086e 0x32c36580590bea 0x420181271436)) (q (w 0x31cc26982a081eb 0x9e406281010a92 0x1a40328cd902da 0x1b2c07a8b7b018b) (w 0x257c378804700a2 0x5cc02685230aa2 0x100c0938a1b0196 0x12d2028c0190002)))))))) (q (q (q (q (q (w 0x88c4808773010a 0x1c4c030870b0412 0x1292030c0590826 0x179c08081a718e6) (w 0x194106824104f2 0x2dec1158b4f00d2 0x1b2c4af86f100c2 0x22bc10c8551008e)) (q (w 0x4402888a71156 0x32c0b9804d0a46 0x6420181271436 0x1b0c0af40118002) (w 0x31c05c87870606 0x3bc12181730196 0x25e413d401981ce 0x257c4fa801902f6))) (q (q (w 0x6612182250aa2 0x15ba023c011002a 0x164101804d834a 0x11c1c18631023e) (w 0x11e00882250486 0xe5425084110875 0x1f4441688250e7a 0x1460cb86310ece)) (q (w 0xa743ad80a70d1d 0x2cc35986c3016a 0x3bc2a889f50176 0x1a3a030c0e701d6) (w 0x5540d2802b12d2 0x12dc02c8203040a 0x1441be800500c2 0x20c41128c670f1a)))) (q (q (q (w 0x5cc0008bad0fa2 0xc542078aa68057 0x303c2ce83eb06c2 0x4643ad868f0b72) (w 0x2240d28163073e 0x5c39e8203040a 0x15c408f8ad300b2 0x154431886f10056)) (q (w 0x20b45d68767032e 0x5cc00080471062 0xae0088225002a 0x15cc2aa870b0885) (w 0x11e0b9802b068e 0x80c20e85730395 0x89402384b700b2 0x44015834702e6))) (q (q (w 0x1c2c305834a808f 0x11c030c0010ae6 0x134409402b8056 0xe0c318811f00b2) (w 0x170200cc2430032 0x1d6a023caa3177e 0xc44409404d93da 0x1ec468180591376)) (q (w 0x20c40cb8631008e 0x8940b980010032 0x186c31687c88033 0x9fc551841d1982) (w 0x26ec409816304f2 0x154425b895f00b2 0x1e40444047844a 0xd1c0234079877a))))) (q (q (q (q (w 0x6403080a301be 0x6600a80110056 0x15542e6870b0f01 0x12dc636805f0ae6) (w 0x17ac0cb8631068e 0x1a1c1ae402b96f6 0x62c2aa84470b9a 0x15cc11c82790956)) (q (w 0x15c63087d919ee 0x257c00088750baa 0x32340e486730aa2 0x12dc03481970c62) (w 0x1860b985eb068e 0xef46b4853b0e99 0x17ac0d7834700c2 0x17ac0158195046a))) (q (q (w 0xae5bd81970c62 0x303c5fe8ca5149d 0x1865bd800103fa 0x15842d485a50199) (w 0xb1c1a0883b0952 0x39c18187b10d66 0x20b406f80ef01d6 0xd8420986dd0fa2)) (q (w 0x40d788310eb6 0x1864412408582e6 0x5bc0428081020a 0x14ec378867300c2) (w 0x1d6c2a881c90d1e 0x20c45bd81af175a 0x18600081730056 0x120c1d685370b39)))) (q (w 0x1784132846f08fe 0x82c06483790956 0x196425b81fd019e 0x20c45bd8767149e) (w 0x1d0c07587d1105a 0x19cc0cb86310826 0x858392 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,1805962143481282566),(2,14698537099),(3,131956093378672),(4,98967590600839),(6,810744151738220686),(7,98967590600851),(8,16107651131),(10,1917034),(12,8633913992240538542112),(13,4464621029224144437255),(16,1585329197751664657),(17,119859249913883),(19,114363102478471),(20,8670960626971927199878),(21,596743320406114248899328139296),(22,50029926727699),(24,517972787932028935),(25,15637487750),(26,76171181631376704605380640),(27,50029926785038),(34,586846450401634976841080094856),(35,4888640126639945755698180003168278),(36,32945368614000418885812230),(38,72844274403668141605183530),(39,14362230870),(40,4178627032051452425972213965086745),(41,7464550726651088202417856934846512),(42,1080984319642722416),(43,6288116491816483679071804720414742),(45,93695551315155562946371611),(48,4888640126639908727130635427602464),(49,1085496165607530656),(55,32154429971679019530210918059777461275238670090246),(56,1116995523670302840),(57,4888602994786734606008783814975520),(58,842266599142613106),(60,8892262988718240293009),(61,95665229619233),(63,8855491060922825105507),(64,43433863675930),(66,175120599325594506493692530593964110936661394391826459),(68,72845455409661261185933454),(69,60149737269758787654810196241998233606),(71,119309226369078),(72,58830448975883),(77,309521583996816496007298957345),(79,9150517408498885935224),(80,264949393471234821048244518918),(81,62675854032922),(82,106390084357094681826557981),(85,544997683828957216),(86,1360118426701742121),(87,1823976541990764550),(88,1841990940500246534),(90,916177787546131378791088799762),(91,114855996346436178429239404),(94,102815948431406),(95,2150183033501095941553142800908315),(98,32704556063863446257748544993450525106126301872143),(102,212942008510136900825406062598),(103,123623216985037856403734538),(104,13577312604388663763017),(106,8670956087630721826831),(107,1058448727105191982),(109,1841990941238583302),(113,74961887282264497394728982),(114,65894352893423179207540758),(120,222846737750257574251306500102),(124,326709291727616667761008809121908435402784),(128,4206335084793312657414),(131,8486430063813982421014),(132,34456525915544701768908806),(134,7600495455916540559382),(135,9297978718315480530976),(138,4464630028179209642009),(140,132505379938511),(141,29319845686869884164816910),(142,157232310468630),(143,157232310468622),(144,157232310435854),(147,1761313),(150,1747451636638908488),(154,846820508149536170096974290966),(155,626472622171607635956560248947),(162,16980582641),(163,94018043199622),(164,98416089710726),(165,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,9298240006262598221958),(171,132506923581613),(172,1062978719843835950),(173,96218677321870),(174,86446829827249105673650198),(176,194621209362531),(180,11437526317883373985814),(185,1892538),(186,74961887160650264221007992),(189,579412159893152001696259637270),(190,1040445325121503367),(191,193140106259071069617402273802),(193,1751918947952836614),(194,69520872489714885332385934),(196,7302553858654636807934968194465862),(200,136900941979672),(201,15704907872),(203,428),(204,4868357730335621983838402091892768),(205,1139543212648169641),(207,12482723863),(214,7600522481912418852886),(218,10994520702001000833034),(219,14362787926),(220,14905446625006609326090),(221,16712024170),(222,129208052736173),(226,1058470171944280203),(228,432),(230,1053937981860438154),(231,2332732150294759442171193404440608),(232,1769933346462318598),(234,1058470170803527726),(236,1135043460169924701),(237,9335137998015014060238),(241,8486434621845811880075),(242,136895842115635),(243,62266173752290751940788358),(245,311),(248,3288653839),(254,11142315338119445266446),(255,792727004046802990),(259,47834259308599),(263,3416427),(265,871582331249792817666055667744),(268,119859250462747),(269,8892366574258851537069),(272,1085495067505189033),(275,132503030603822),(276,1472695771055865862),(277,69519949675059811975553046),(281,247723820377620494),(287,20605366676720917908702815054700265506),(292,11289668611578937106450),(293,11289920813158069854226),(294,138555109113945),(296,102816485367922),(297,1824007879146037254),(298,2535588434585428005269529453412370),(299,102816350888050),(301,3925385812065101384541304703108755932794273824),(302,819754100241612915),(303,623996742093032377854448730280),(309,127005807083546),(310,1085496714558021798),(315,263407994056807601638647848295972595780321822222925830),(318,106394770266964405961097232),(320,52780249382938),(325,76171182131347190535807111),(328,4665494005707380626330798604795936),(329,76169927396920719559032864),(332,72846488553457116522037415),(340,103371201177185291808202822),(349,1085481323139809415),(351,10552672585441373036570),(356,281379258510763385941133587263205122780148179197894710),(357,9335137998015013806255),(358,37634949607943912820396177889016576816700924706822),(361,76473450407675353091375306),(364,1085485721588998279),(366,117659958247450),(368,117661569327182),(371,594280738807008921465844850720),(372,465525387689586840804952077866808587239439),(373,14228750536),(377,5111761497233430953399175376199712),(379,6494042076319836422166),(382,12027664488512367419398),(383,12027736546106405347334),(384,1117005962520502327),(385,1842004685469474822),(387,571990866776062484439521034262),(388,131953610063895),(389,747788327763868571996120236046),(390,4746653365566915461945481910894726),(397,247603725516224686323537100806),(399,166029410197518),(400,986402131404865678),(401,47834259308566),(402,9298244509316563935374),(404,1058466873409658961),(405,17531121683048928624328710),(406,3547423),(407,9150666042132076609590),(408,623996742093032377856395141320),(410,57494912166266088324436146942078353434),(411,2332729673507765141262236760932374),(415,156547669236556464984392350905939741900829),(419,7650861079),(420,1277985),(421,74961296860340146393055254),(424,1058459725174530187),(426,119860794843279),(428,70730646913613844503167147),(429,343),(433,123317296239900890797539386),(436,1499250),(437,8782565635006407006921444038983686),(438,4612172457766826491918),(439,5111763977948954719381432126767249),(440,111611974221965),(442,1304750141783338864900972575304476807391461403),(443,842271545871089778),(447,9298217479472999424154),(451,3925385819705789055910756245440643864077795355),(452,337599989004081432759877991137052702752800),(453,4612231017211466883163),(454,1504246261309030414),(456,810744701695385768),(458,436892599731879950),(464,12987070831176561827872),(465,871584749913088770774127009824),(468,113652235457531251960594505),(472,1504313881274138671),(474,1288072927828508679),(476,15235440754),(479,15235178610),(481,1585320401323098144),(484,71032730812578761746538665),(485,9298276037809067155484),(486,1693419988130267224),(487,1892466),(489,1693419988130267192),(492,12470404365078758055954),(493,871580820129416288927610495008),(495,120410819158130),(496,511805451490984386646572047264783700131874),(497,120410684416114),(499,14161436786),(500,579422134970316159343226077299),(507,4612203994514123972650),(508,50032745381907),(509,98968060395688),(510,4612231017211466883101),(512,1657386792527724592),(513,12214255649),(515,12214747222),(521,413),(522,113809185431598),(523,2515318406800869481699318296141856),(525,1540278906820018198),(527,8486204904174586175581),(528,1010265462141227400649450840096),(529,208915598770268),(530,15053106169082507141192),(536,1823983689890152463),(544,208915598835820),(546,98967926202510),(547,8080110801832988901398),(548,102816149790888),(550,8043591158639566749851),(552,41210733333608800110643659473445715990),(553,3959832618),(555,1558296054712647754),(556,10552519497145680920598),(557,247604632505755320172889169930),(559,1751930493898776586),(560,614084455036798209713737302038),(561,3481963),(562,131951865233441),(571,14315123814493904920648),(573,5030607096387571544766227908132886),(576,1711436585125748789),(583,98967590625448),(588,247603725626923168463912583183),(589,12987052816778052313120),(590,563003285842821152),(591,12322934001327489499150),(592,436897547668365329),(593,1558304301049856011),(595,986399382491603098),(596,43433863675926),(597,1751932692922064902),(598,119858981978135),(599,614089291958057221439232082034),(600,1117019165787865203),(603,2147663886),(604,208923651973228),(608,194620672491619),(610,15436898419),(611,15052993577442286829597),(612,15705358563),(613,8080110801832989089824),(614,72846525437937515333279914),(621,8043622688235273388188),(622,1121498023853416620),(623,1085496715363344544),(630,117659958435863),(632,72844274430684240670031904),(635,47832447057934),(638,62565896143706674222596118),(639,123623216840922668328001550),(645,13208413748962376736809),(646,12214747159),(647,990912324880449622),(648,13282160193960348811304),(649,136349911556124),(650,891425031574052344718489354278),(651,579425459663894030720105799722),(652,53332488683552),(656,48384350666807),(660,13356005718149585920045),(663,70730204160208885702017159),(664,594277110627219172277757411350),(667,15052993577442018517068),(671,8855364999164914704442),(678,563016481593237611),(679,1085466478256726191),(680,420),(682,1753174),(683,193132550029904561722414415878),(685,416),(686,68727262158939),(687,7785070982490776281102),(692,424),(693,7464550728467797728579036809797680),(694,1058466322848104590),(696,2147696662),(697,1761394),(699,102816082624673),(703,1711436585998639212),(704,1085496717980950733),(705,14020088509201847705651),(706,1085484072321990798),(710,63779392602162),(712,986399381619105906),(713,8338914725095779025010),(717,623994324019964650324212531314),(718,53332220182560),(719,837701420219367450),(721,129205167054990),(723,581898014790249665552722427926),(724,67792960517181004277531823269826805792),(726,6899902032168378056819),(727,15704260654),(728,6899902034917157068915),(730,819708464468779062),(731,138550679928855),(732,517972787932479526),(733,63779392733266),(737,9297807598024261525520),(738,53332488618016),(739,9298239943588489093232),(742,8080218893171848118294),(743,8670987648569691291822),(745,136351656443954),(746,981897980947316763),(748,132503232192566),(751,1288055334098911249),(752,58827831918639),(753,990912327095312498),(754,517972787932512298),(755,26391433527334),(757,517972784979566639),(758,463901001410535438),(759,436899196801646618),(763,3959767066),(764,3579060206902842753046),(765,106394622638968621897580576),(766,53332421566489),(767,63225878470682),(768,1058448728716075162),(769,9298276025714439250016),(770,594245071879327059109264850984),(771,871585959134110393705056444448),(772,7505115550093174195750185911320626),(773,14362787863),(774,12349464609),(776,157239759601690),(779,542278793642921171429886263318),(785,14315123789751604543522),(788,9335169526510470668403),(789,990912328639144083),(791,8080637785668265795699),(792,3514655),(793,3547451),(794,113259563843727),(795,1135039063265132714),(799,463901001343385614),(803,932341891634348167),(804,75264229273503114548084790),(805,3187027),(810,11142297321521979711530),(812,747786514375157185341655736334),(817,3186987),(818,71031291772857637833588850),(819,9298240006267967332527),(821,72544035498868367010684970),(823,12986944727088460570656),(824,517964540790104090),(825,3547439),(827,3186995),(831,9298212975317508284491),(832,8633918497494601515146),(834,3547447),(838,463919145969901590),(839,58830449360938),(842,1711436585998639196),(843,1035926881885814886),(844,11585348008035242688527),(845,1612416773058781282),(849,12987052816778924843040),(851,1080944184179867760),(854,136353871085657),(855,66194370657973198062354454),(858,100062000840730),(860,3481935),(861,3514703),(862,76171182126839191988600874),(863,119848713805848),(869,1745010702),(870,3514711),(872,3383643),(873,130872714015390714592428087),(874,3514715),(884,1288077325875019802),(887,927794302950834198),(888,3449191),(891,9150666037726714495008),(898,9298086821201158496334),(901,2039922),(904,102816485294234),(906,1117010367815032890),(907,4612194984015663063088),(908,1085494515534741673),(910,13208332681418425950255),(912,1058466323049865370),(919,58827831894042),(922,1666451723256750181),(923,563003285842886688),(925,819754099772031030),(928,950359589014364275),(932,932356183070220359),(936,14020088509751603503133),(938,544988887064903712),(941,517973337956999210),(945,70730646877534465519370282),(950,1117024663345430617),(965,76171182131347190535807123),(970,1117012560395837527),(971,70730646787462470421659686),(982,623996742093032377856596467912),(983,132502561013806),(987,108203325485551235583762470),(995,4612194978516896579613),(999,792729753027223687),(1001,819735405792378934),(1003,7261682063565781206096727329161263),(1006,12987016787981905428497),(1011,8855364999164310536224),(1014,623996742093032377856596476104),(1019,12766061198457352970266),(1020,1121528809105104992),(1024,1135006073687965820),(1030,203417369329699),(1032,208923115102324),(1034,114363102224523),(1035,111829881547431942942285874),(1036,436899197539844125),(1038,113647882025929857110384695),(1056,9335137998015013798062),(1069,539769060099315557196938428422),(1077,856730677555863171585989828686),(1088,16174686254),(1091,1135039612953878697),(1161,1139543211708735664),(1164,1035947773545725979),(1172,3481959),(1180,109412029908202684592807978),(1183,1085481319381712967),(1190,1053958323832209555),(1193,1288082823433101326),(1195,10537107514),(1196,129207784136843),(1197,3514721),(1198,9298140911124588765262),(1199,3449143),(1205,1715922041670549530),(1206,124806650757288),(1208,9298244509318241714379),(1213,3481903),(1218,3449175),(1225,1117010367546597430),(1227,3416445),(1228,113643639274792352479641625),(1230,9335137998013403193519),(1239,927833342124089482),(1253,563003285104230429),(1254,15200626076826045120544),(1256,119857237196827),(1259,114857251004273410274369643),(1262,1035930179346415643),(1266,71032730812578761746538634),(1267,138553096110173),(1269,819708464468508697),(1272,114856808354507320143347802),(1273,8634062630277010899082),(1274,3449203),(1276,8486488679886492393677),(1277,8634058125027579117706),(1279,8486484158686758821927),(1281,7651115062),(1282,7464540824947335925644485429248047),(1283,1139543212648317098),(1285,1135037413930401964),(1289,1711436585662947419),(1293,14362001441),(1295,8633913992245169733770),(1296,12349341745),(1299,138550948733084),(1301,12148146336),(1308,8634062628076712738963),(1311,16710811702),(1314,2040035),(1316,819734300642893839),(1318,986406529451647123),(1323,563016481593032760),(1331,132506990739625),(1332,13356005721448725102666),(1336,10552654602935479500891),(1339,10470162465),(1340,12765709902292852490266),(1343,1711436585461702748),(1358,563003285641101341),(1361,132503500464273),(1366,508960090113040416),(1369,8486322025807343861928),(1370,13208413754460270772294),(1371,1612398074985766950),(1374,1540279456911474743),(1375,1179681),(1379,986403780672577675),(1380,1396163716999209010),(1383,136905037275306),(1385,1288072926284955665),(1391,1540297598853333017),(1395,136905372278944),(1396,2332724719933924086383570313297926),(1398,9298240006267967611082),(1400,12987016787981905813536),(1401,792729753094414482),(1404,93469629595694),(1407,1135039063197065312),(1414,1288114711418036256),(1415,1058470171944542378),(1424,9150638968851158327395),(1428,1612416766616059942),(1429,68727597850716),(1430,11437499272096421175334),(1434,132506722107537),(1438,1035927976699158551),(1447,1035927976296177703),(1451,921139219441970303187357958226),(1453,1288077325875019790),(1454,13651113095330943262770),(1460,113259361722383),(1465,136900540366993),(1467,103371644007166285533864018),(1469,1425454),(1473,12987070831177165439005),(1481,9298244509318241452204),(1483,1080977166776803345),(1484,1135026963334570077),(1494,8634112154473641828406),(1502,896344759624742151614636867626),(1503,1053944579802652841),(1504,106390084321065885076029457),(1510,990912328639144093),(1513,842269349062525062),(1516,1504245711217672239),(1517,16643727447),(1520,16644751449),(1521,15503638614),(1529,1135022565288525917),(1531,8855364996965891448886),(1534,927841582420713487),(1535,126450682748951),(1536,2028471242300489109506482273075206),(1537,9298280541963685331113),(1538,138548935098401),(1540,102258474147863),(1543,13208386729564038815782),(1545,102261091418145),(1546,39879294322437406574149104038595362856),(1550,96768767614991),(1555,9298212941231439978587),(1571,9150404784419448447030),(1574,1058466323049701515),(1576,1035858154019414039),(1577,127005338452137),(1579,8080516174183870578843),(1585,9663946777),(1587,981886985562406939),(1588,810742502202146832),(1589,1085495067438088337),(1591,1396163716999208998),(1593,1612345298024603689),(1596,113256140496911),(1600,16711598166),(1604,508960090314432537),(1607,15503638551),(1609,963872581348958266),(1616,96768432914478),(1618,132505043869801),(1623,93693780387187691868045327),(1624,96768164479022),(1626,128104447197230),(1627,8597218666330316988586),(1628,12618036865013211848759),(1630,1010267275345448851108805279782),(1631,132506722099345),(1635,8634112156672665083962),(1641,1288108114348269600),(1643,86447494243329625943932975),(1644,15435874337),(1645,1288072926284922897),(1646,1121528812259319953),(1651,1080943082922696719),(1655,963856088674541596),(1656,981902378725490711),(1659,91277847448039477437923375),(1663,1135039612953886896),(1667,108203104088588605979025455),(1670,85771571437601),(1673,927843781712404495),(1674,8670956114573656211590),(1675,932341891634372743),(1680,9298240005716868702286),(1684,1135043453861503065),(1686,9298275991627162722397),(1687,9298086840441269624910),(1690,136900540342417),(1696,76171181775491893016797263),(1701,96768433111086),(1706,12765664862997775466522),(1708,1058470170803527819),(1709,132503030800430),(1716,1085497266461343889),(1717,986391134543929499),(1722,127005807804470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546101 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c0a6824b0bc1 0x2bc0b386750cf2 0x32432c81fd0956 0x3ac3e88831022e) (w 0x19cc2b9855501ce 0x29e00081730392 0x20c053870b0695 0x1554163883b010a)) (q (w 0x406f87b10ae6 0xac5bd81730ac6 0x645bd872f00c2 0x80200cc011002a) (w 0xa7c0d28203135e 0x7142df813706fe 0x15542568243044a 0x6400880010196))) (q (q (w 0x72431980ef01b2 0x9ea015c173098a 0x15444af84b7183a 0x2acc5518a2680c3) (w 0xa7c36981a504fe 0x18cc11281730002 0x4dc0ed40838486 0xac03c8083028a)) (q (w 0x4262824300c2 0x36400882250032 0x1672015c1730392 0x2242b6839f0f2a) (w 0x12dc2aa805908f6 0xac1a3870b0ae6 0x4411280190002 0xae07780d902e6)))) (q (q (q (w 0x16041a682d306fd 0x2162d384ae8107 0xac051802b0bfd 0x13c413f8aa28057) (w 0x20c2df883900a2 0x1e344f580d9044a 0x14600080df0f62 0x73c30b834d1049)) (q (w 0x131402885550c16 0x1f4441681731062 0x319c3c689eb01b2 0x21407140518002) (w 0x15cc3858a030c16 0x406c8c6700a2 0xac008801902e6 0x18cc34c811e8057))) (q (q (w 0x8940cb81c90c62 0x20e2048a3e80a3 0xae01580510021 0xf641f683ef0a31) (w 0x62c0a782670b1a 0x18fc2f68b2d034e 0x2d426884c102da 0xc0c05786ed0d86)) (q (w 0x90c0638117063e 0x257c07380eb01de 0x724339855113ea 0x9ec2e789fe80a3) (w 0x14202bcb7b00ae 0x15444af80570196 0x13145bd852301de 0xac00085ff0486))))) (q (q (q (q (w 0x13aa028c1730032 0x17544ff8771194a 0xb8435740579232 0x1642aa84a90ada) (w 0x40402b8085896e 0x12dc378806900be 0x148c0b980010aa2 0x39c2b980d90952)) (q (w 0xd1c5bd80ef01d6 0x4400c802b00a2 0x14602883470ae2 0x14ec00e83b10a65) (w 0x15e210857f0606 0x20c2aa80cf0b51 0x12a41ca80571072 0x319c2e7882517fa))) (q (q (w 0x1b743e8882d01d6 0x210441d84130e86 0x65c35d8631098a 0xe6202bcb7b1062) (w 0x173c1de88290fee 0x47c412876700b2 0x1b5402b80810bbe 0x21040cb883b0c62)) (q (w 0x21202bcb7b098a 0x36463385730a1a 0xac028805716f6 0x6400081730022) (w 0x14402b85728107 0x40b980110056 0x404182dd0032 0x64c2f58b7a8033)))) (q (q (q (w 0xae000882b002a 0x8943cc80b900c1 0x1202028c0011056 0x62c29a86230a76) (w 0x17b40d281a7165a 0x117c229874312be 0x22d4209855118f2 0x21042e7822b169e)) (q (w 0x3ac10c805116f6 0x131445587e5114e 0x4415824302e6 0xa0400880190056) (w 0xae00c80011056 0x1cc6b482c31415 0x33dc16387730412 0x15543398c7900be))) (q (q (w 0x15cc0e484b716f6 0x22ac00880150326 0xd1c06f87bb02e6 0x20ac06c802b0432) (w 0x157a028c0010032 0x15b4390877300b2 0x1554346886f00f2 0x15cc3cc88b317c2)) (q (w 0x5cc45582250e16 0x15e000882b068e 0x2dec25480d5096d 0x8641a3805100ae) (w 0x4415801101b2 0x1ad2015c02b0032 0x6601580190002 0x286c065822505ed)))))) (q (q (q (q (q (w 0x1ec0008403024e 0x6400084030486 0xe44559402b8022 0x8943068a2b177e) (w 0x14609281730002 0x1bb410b81610a51 0x12ac18188d70cea 0x27740b2816b058e)) (q (w 0x16c11981f703fa 0x100c50d80cb0226 0x19cc2a8895f035e 0x49c2ad820f0392) (w 0x2dec39781730002 0x442b1801500a2 0x14601580190262 0x1e45f0868d0f25))) (q (q (w 0x8940c88cd9157e 0x100c0938a1b0196 0x16c66c40738002 0x4201855112be) (w 0x5cc097807316f6 0x31203dc0190022 0x1544365895f0de2 0x100c0938a1b0196)) (q (w 0x2dec03d80838002 0xac028852300e6 0x640088173025e 0x6bc02d85f68057) (w 0x64c2a88b7b12be 0x22ac0008403002a 0x15c3fc84b080a3 0x16a02bc1730002)))) (q (q (q (w 0x1eec02b8b7b03d6 0x4406c80df0432 0x40938403024a 0x6401580511156) (w 0x1e40d6405782e6 0x6f426e8c6317b6 0x32c112860d00e6 0x420181271436)) (q (w 0x90c041405b9156 0x15c02d8b7b0456 0x32c01580510a46 0x640938a1b0806) (w 0x4600881730002 0x3c41c68313098d 0x66429f87e715e2 0x1b744228847107e))) (q (q (w 0x213c0cb86bb0826 0x30406380b1022e 0x213466380911042 0xc5417e40198faa) (w 0x21344258797181e 0x534195868e8057 0x163c05a837508aa 0xdf401582730b16)) (q (w 0x74436086a90032 0x32c06380c10006 0x208442587d5108e 0x2442a889f50de2) (w 0x122001c84d198e 0x163c3478527048a 0x11ac23683c70666 0x664578884308e6))))) (q (q (q (q (w 0x1b744228821107e 0x83c2a889f50826 0xc4663884f0ab6 0x212c4268001096e) (w 0x131a00cc1730022 0x1e5c60787dd062a 0x58c2ab80b101e2 0x140bd8a1f048a)) (q (w 0x1b743ea88470896 0x7b42a886f10826 0xc402c8cc70122 0xdf4425884d096e) (w 0x11dc21c8b568057 0x1f745e0844f08ea 0x1cac2ab81830042 0xac4218253005a))) (q (q (w 0x12dc018801906fa 0x211c66380910006 0x2114410884b0faa 0x27d420986dd109a) (w 0x213c0b980010aa2 0xe06c81ed0022 0x143a00cc011033d 0xe1c239884301f2)) (q (w 0x211c41f8aad15e2 0x18c420986dd0faa 0x36442781970d76 0x155438584608057) (w 0x12600888450ae6 0x1d0c29e84790845 0x105c42940518826 0x1442b9870b0aaa)))) (q (q (q (w 0xc00c80491086 0x5cc422884b108e 0x167c008884f109a 0xe00880011042) (w 0xbf2028c5bf10a5 0x32c06380c10452 0x16e1fb823e80af 0x1a4122823b0141)) (q (w 0x15444af84b704f6 0x141c02d8c0900e7 0x1f5442387d70f2e 0x5b42a886f1109a) (w 0x5cc42580011042 0x1e6131810880b7 0x9ec13c806900ca 0x1ee00c8571096e))) (q (q (w 0xc5bd816d00b6 0x15444af88211096 0x4442781730002 0xe00888451826) (w 0x2084425816d00f5 0x4008855112be 0x1e413c405b82e6 0x1da40b1805d00f3)) (q (w 0x16401c8047040a 0x12dc02480610046 0x2dec11280190ae2 0x15444af882100b6) (w 0x8e00180010022 0x17c2808cbf0ed1 0x5cc00087d71a26 0x6940268c0e808f))))))) (q (q (q (q (q (q (w 0x894102820302c6 0x12dc02c804716f6 0x213442580230032 0x5cc00885510de2) (w 0x444228c130006 0x1a403c827a8007 0x9da011c03902da 0x1c2c429801b0156)) (q (w 0x15b4421802d0046 0xac02c803906fa 0x642b884b701b2 0x104c2a886dd12be) (w 0x212c3ea8847109e 0x2114000882102e6 0x208200dc0030022 0xae0088001068e))) (q (q (w 0x1c541b582fb0a41 0x8142b981630aaa 0x8c5bd82250e16 0x15c425b895f00b2) (w 0x5cc42585510392 0x6c00080111042 0x444228c130056 0x74c05781b88037)) (q (w 0x45c31f85ed007e 0xe22015c0c1018e 0x10424f403f8842 0x82020c067023e) (w 0x155c05889cd06c6 0x1f54423817103e2 0x441081731096 0x7b436e8011108a)))) (q (q (q (w 0xa240288554808f 0x9e43c785fd0093 0x213c4228821008e 0xe42a8895f0826) (w 0x15b4421802d06fa 0x1642b880d90006 0x640008011096e 0x1e3c6448048808f)) (q (w 0x11c5bd816d04f2 0x2084425856d1086 0x257c4278003108a 0x12dc02c80d90aa2) (w 0x400880190ae2 0x2c401f404782e6 0x1842df824510a6 0x1da412d82230aaa))) (q (q (w 0x336c1da8b7b070e 0x11c41f8d130fce 0x642b884b70072 0x208442587d5108e) (w 0x6c0018523108a 0x18c420986dd109e 0x400881970d76 0x444228c1302e6)) (q (w 0xe7c24e8956807f 0x15b4044884308b2 0x3640cb8631108a 0x12dc02c82250ae2) (w 0x6400080110006 0x324c55e4003807e 0x14542df81e50aaa 0x1e3c144828510a6))))) (q (q (q (q (w 0x20fc1da80af0dfa 0x9140b182790006 0x1f541128061040a 0x6c42288211096) (w 0x1b34318803f0ac6 0x1544378895f032e 0x15c425b803900b2 0x5cc00080110032)) (q (w 0x140455b839a8007 0x17c3b48cbf077a 0xc5bd816d1a26 0x1bc400c84b700b2) (w 0x20840b9884b0aa2 0x304c01f80010022 0x482001c011108a 0xcb4342811d0046))) (q (q (w 0x10b410980348023 0x661d1895d03b2 0x21d443e870516b9 0x8e24e88288037) (w 0xd62ce89cb1a51 0x1674239832913cd 0xfe0cb895b0786 0x1d7c28984a10f69)) (q (w 0x121c2fd40478f0a 0x11e14980471a52 0x11a024c6ad17c1 0x452026c19712b6) (w 0x88c5bd40518866 0x1760e18b7a80b7 0x2dea030c07d16f5 0x7b40e6406782ee)))) (q (q (q (w 0x1ee0e08b7a80f3 0x2dea03ec21d16f5 0x87c5bd408382f2 0x2260ad8b7a810b) (w 0x2dea051c1ed1299 0x2bcc5bd40a78b62 0x2d64f28b7a8167 0x2dea05dc44516f5)) (q (w 0x315c5bd40c58892 0x37e0f6868081ab 0xd62071ccb716f5 0x345bd40e783da) (w 0x3ae3008b7a801b 0x2dea077c4df16f5 0xb2c5bd40f183ce 0x3e65598b7a81eb))) (q (q (w 0x28e2080c99d16f5 0x1c645bd410583da 0x4460be8b7a8213 0x2dea089cd6b16f5) (w 0xf245bd41159a2e 0x48e2a78b7a8243 0x2dea098c7cf16f5 0x19945bd41338aee)) (q (w 0x50e0f18b7a826f 0x2dea0a6c66716f5 0x191c5bd41558b46 0x57e2668b7a82b7) (w 0x2dea0b0c17516f5 0x27c5bd407180e2 0x59e1368b7a813f 0x2dea0b5cbd316f5)))))) (q (q (q (q (q (w 0xdbc5bd41718436 0x5d61a88b7a82e7 0x2dea031c06316f5 0x7b417341778442) (w 0x5ee6298b7a82f3 0x2dea0bec18516f5 0x49c50d41818322 0xa2c57680288307)) (q (w 0x5b413d4029869a 0x1fe03f88d0830b 0x25c20c3c5bf09d9 0x16141cc82ed1652) (w 0xc344fd418b8232 0x279c2e286028323 0x6564b883988327 0x20ea0ccc5450c09))) (q (q (w 0x1b3409a40238046 0xa6c0014135832e 0xc15a814c833b 0xad4001419f898a) (w 0x3ac1a9859a8347 0x352c06a8067026e 0xac4157896d00fa 0x68c001814d00ba)) (q (w 0x1840a541a7833e 0xd340be859103aa 0xda4001805d0286 0xc1a681d5098a) (w 0x67e0cf870a8357 0x2bc41c284ff098d 0x6be1598002835b 0xe745268061028d)))) (q (q (q (w 0x1a3c55a833305da 0x6942b48929097e 0xff20d9c00300f6 0x6ce0d988d70a7a) (w 0x6e646a83f711d5 0x29421684cb1075 0x1b740dc81b3036e 0x30520d9c1a50826)) (q (w 0x8ec2a185450752 0x1d6c2e38b830a16 0x238c472807f0c12 0xf2c0d9883511a2) (w 0x1b7400a85af035e 0x15a449484130e62 0x6ce0d2855113ea 0x6ce0d981270961))) (q (q (w 0x135441d87ff0359 0xfdc5de868f156a 0x104c36e84bf0eb6 0x118c49481c9065a) (w 0x21d2055c0ab0ad2 0x2ac0d6c8d70f8e 0x1a3c1c084fe8157 0x239403f84211396)) (q (w 0x20d43f988bf10f2 0xcb420986dd0156 0x6e447140ab8392 0x6e409580aa8373) (w 0x542d781af0796 0x1d6a0d9c1b3034a 0x14a0dec8ab15fe 0x2be46a584150412))))) (q (q (q (q (w 0x235a029c7b702c6 0xc04f80530a9a 0x20d42e3881c8383 0x1cc4389809f0382) (w 0xc2b489290826 0x24c048832a8383 0x7fc02c811f096e 0x58c00f820903a6)) (q (w 0x140c3db8ab50ad6 0xcb42098713097e 0x6742b489290392 0x66200fc0ab035a) (w 0x142c11d8751086a 0x171c1d0849b1706 0x2344472807f0c12 0x1b7400f883510f2))) (q (q (w 0x15a449484130e86 0x2bc200fc55113ea 0x7c43e88e31a5a 0x7040d783cb0256) (w 0x104c36e80150b5e 0x2ae0d381a30366 0x2d6c06c80590641 0xfdc199883b0dd2)) (q (w 0x272a0b1c1b70bca 0x2cf43e0853d09fa 0xcb40d7816311ae 0x69c2d780150392) (w 0x2ac2df82b5036e 0x4bc0c041638006 0xe7c1998026825f 0x239435389cb0bca)))) (q (q (q (w 0x58c3e2805511a2 0x16bc0978015035e 0x2ac15a8005034e 0x2ec65040558006) (w 0x36402c87110177 0x58e00186e916b6 0x20ec3d885b51705 0x1540d281af02c6)) (q (w 0x1b742df81b7056a 0x4bc0e4832d0826 0xc05581a70b5e 0x11b406c82be80ab) (w 0x12fc239868f0666 0x21fc46b87cb15e2 0xcb420986dd1076 0x1f020c0c1a50392))) (q (q (w 0x6661fb88750f8e 0x1e8a0c0c1a50302 0x1a3c4e5838112a6 0x21e4472807f0f8a) (w 0x68c0d78181106a 0x540e4832d034a 0x2ac0d385af025e 0x117c393418180aa)) (q (w 0x3641e3857116ae 0x1a3c199846d08ce 0x10425f847307e6 0x21fc46b8aad15e2) (w 0x104c36e883b0ffe 0x15a435c81c9065a 0x6660cc855113ea 0xab4053874113e5)))))))) (q (q (q (q (q (q (q (w 0x1ba0d6c0030e22 0x1ec43de806f8182 0x21c403741b3802e 0x5c0d987c7104a) (w 0xebc4e587c0802f 0xec29e801701a2 0x1c4c36e8199027e 0x15c42db83090826)) (q (w 0x68c0d680d9023e 0x4bc02a8181035e 0x72419680150b5e 0x5e05585d1034e) (w 0xa01dc1bd1159 0xabc001405584a2 0x2ae15c800280df 0xa0c0c2b70005))) (q (q (w 0x71c0014199837e 0x17602e80028367 0xa0dec3770005 0x3f400140ff81fe) (w 0x3ee07d800281fb 0xa07bc0f70005 0xaf400140f381e6 0x7061568002837f)) (q (w 0x6d20e1c19d0491 0x2f400141b5833a 0x1ee03d8002817b 0xa0e2c2b10005) (w 0xa9c00141c784ae 0x73615580028397 0xa051c0a30005 0x1d400141cf8c56)))) (q (q (q (w 0x746563800280eb 0xa053c0a70005 0x2f3400140b5816a 0x76e626800283b3) (w 0xa062c0c50005 0x178c00140d581aa 0x78e0ce885a83bf 0xa0f2c62f0005)) (q (w 0x356400140df81be 0x7ae26d800283cf 0xa075c0eb0005 0x56400140ef81de) (w 0x3d607a800282b3 0xa080c1010005 0x44c0014105820a 0x7b62d680028227))) (q (q (w 0xa0eac1d50005 0x4cc00141218242 0x4de09b80028267 0xa0a1c1430005) (w 0x554001414d829a 0x5860b0800282ab 0xa0f8c7110005 0x27c001407180e2)) (q (w 0x5ae0b58002813f 0xa0b8c1710005 0x35c001406380c6 0x35e0ce836a8007) (w 0xba2045c19d0115 0x67401541f5833a 0x460ce80108057 0x163a006c0890019))))) (q (q (q (q (w 0x30404a8097175a 0x2560f880ba8113 0x164a04bc33302f9 0x4540b581bd07c6) (w 0x2f4037848f00fa 0x2943d840c180f6 0x1ba4052c8391076 0x30406c8573036e)) (q (w 0x1b7419685af035e 0x69c26484130392 0x5c38581a3002e 0x21604281308183) (w 0x35c2e6813d08a1 0x4c0e4844b0196 0xe8c23981df028e 0xcbc2d784130dba))) (q (q (w 0x30403d8573036e 0x5c38581a7002e 0x3ec03080948183 0x58c00280a50fa6) (w 0x27c351847303be 0x2540b1882a812b 0x1b741968573036e 0x30400b84130392)) (q (w 0x25600b870b0346 0x41a06bc0170ae5 0x5842d7842d0196 0x724197832d161a) (w 0x25406b870b036e 0x5e00b81a70182 0x26a04ac4151a19 0x30143e487c10f56)))) (q (q (q (w 0x68c0d7812b08ca 0x5c0d384030b5e 0x26c09785ae8137 0x5e00081a7002e) (w 0x68c0d781730275 0x26e0b8888100c6 0x21f2060c05d002e 0x264c21688d51972)) (q (w 0x11b206bc1b716ee 0x123c1ab8d5b1226 0x1ec02e80ab0c52 0x129c19882ea820f) (w 0x123c6ad8cff0a3e 0x1744f983dd0302 0x4560b8810700f6 0x2eb441d8c470b11))) (q (q (w 0x2603780088263 0x4540048085008d 0x35c1f28147020e 0x104c0cb86dd0d9a) (w 0x16bc06089f3078e 0x17403d801702e2 0x11e440825e8013 0xbaa004c1cd0011)) (q (w 0x18408c82bb13f2 0x2141ad80d6810b 0xf8c1ef85af028e 0x1ec00b8593078e) (w 0x17426480090ae6 0x2c8446a4009839a 0x260e5800880f7 0x2160e088810225)))))) (q (q (q (q (q (w 0x18d459a808701dd 0x1dca060c00303da 0x134196886f15a6 0x3ec06a82270392) (w 0x3d40af80c101b2 0x2400b84c502b2 0xee40f3404d8356 0x19c09b8d1503b6)) (q (w 0x48c1fd8d4b0166 0x1340428055038e 0x136004801702e2 0x11c4071839302ed) (w 0x2a4091800f001a 0x7b40d681f10382 0x220406a40a982e2 0x2400b80a90167))) (q (q (w 0xf9c0e8404d809a 0x328403381510096 0x71c09183fb1a96 0x24026808500aa) (w 0x5a004c01702e2 0x494031812501de 0x302004c0170012 0x2b3c0af80b300ba)) (q (w 0x5c385805d0356 0x300c062404b8012 0x12c0a2804d9102 0x2600080170012) (w 0x5e030852f02b5 0x232c21c8435067d 0x1a5428c87ff114a 0x1d0c0d78b990796)))) (q (q (q (w 0x2400a81b90826 0x13140a681a50076 0x14f41c5404b8346 0x20ea02ac89b11ae) (w 0xf2a033c83107ee 0x2a60958085835e 0x5340d2803b0096 0x181a01dc4c50346)) (q (w 0x33c409a404b8272 0x60c06b842d07a2 0x14c02a40b3824e 0x171c50988e480a7) (w 0x542d78053113e 0x1c4c0b084c5029a 0x15a449484130e86 0x53400f808480a7))) (q (q (w 0x16bc0598161098a 0x5340cb86cd002a 0xec0298161098a 0x29200fc0090346) (w 0x15cc027819119a6 0x123c03e8017035e 0x2f40a1800900de 0x724196801f00ba)) (q (w 0xee0d184130dba 0x5c0c881af0129 0x174037848f00fa 0x2401d8127017a) (w 0x18405d403b8286 0x1d40f881c10292 0x17401d85ae809f 0xee00f8143009e))))) (q (q (q (q (w 0x101a011cbf70045 0x104c36e801f0032 0x6601d80090346 0x6400fc1af0691) (w 0x69402e86bc8033 0x6bc4e8811e80a7 0xe2d7800300b2 0x177421483e10881)) (q (w 0x2b240b4868d0506 0x8dc00181830196 0x1cc43a180530382 0x724209832d0d0a) (w 0x22ac3f2886f116a 0x6441588af1166 0xe00481a30076 0x18440064019839a))) (q (q (w 0x724196806f038a 0x7c00c800301b2 0x227c49c88788007 0x256405a401991a2) (w 0x1b546aa8cf08077 0x14e0db81970ae2 0xf443f082cd113d 0x5c17682090646)) (q (w 0x10ac0c889fb0026 0x2d6c07280590072 0x72419684130196 0x4e2a889f50e6a) (w 0x2c42f785370041 0x3243e888350aae 0x47c01e8cf10186 0x6dc029811d0dd2)))) (q (q (q (w 0x104c36e81c9065a 0x5e2a889f50e6a 0x8601d80a70169 0x78a01cc1bf0f69) (w 0x24c06383b31396 0x105408f84b70ee2 0x10c199817d00b2 0x12fc1fb8a69034a)) (q (w 0x227c44d889d114a 0x118c0e4832d1052 0xee262814d0ad2 0x117c02b86f90311) (w 0xce433b812c8087 0x10ac21382650386 0x43c40b8a690b12 0x20d44198bad1076))) (q (q (w 0xa441e8801301d2 0x16fc0db8735002e 0x118c0a1837d0076 0x5342a889f50ad2) (w 0x68c0018009098a 0x22a009c0030e16 0x12fc02083b507f2 0x235c46f887f0cfe)) (q (w 0x13140a688e5114a 0x65c35d81c9065a 0x6d200bc56908c6 0x3440e9812d0cc6) (w 0xfdc29e871708fe 0x22741d08af10082 0x21b444b889f1136 0x1c4c36e81c9065a))))))) (q (q (q (q (q (q (w 0xee0cb86bb0826 0x2362020cd210ec5 0x6602083a50032 0x115c20d838102fd) (w 0x32c5ad80e901da 0x16fc0db833507a2 0x11e45cb8019027e 0x118c00b803b093a)) (q (w 0x8c19686cd0daa 0x5340e481970ad2 0x68c009870b098a 0xc09780030012) (w 0x1ba40df89d08027 0x5e41585bf036e 0x4c2d7819f0005 0x341aa819a8007))) (q (q (w 0x281c08080ab12da 0xd542be400d80ba 0x14e40af888102aa 0x17426285350027) (w 0x33c41cf811a8033 0x15cc2be80591732 0x22040aa80e3035e 0x3640b8800d00ba)) (q (w 0x8e02e8143009e 0x6dc1cf80cb0235 0x15cc2be80591732 0x22040aa80e3035e) (w 0x3640b8800d00ba 0x17400c8143009e 0x25a01dc0090006 0x1b4408f8a7900b2)))) (q (q (q (w 0x1a8c37386dd065a 0x20ec23c8573036e 0x13c06c80230076 0x5c400681430032) (w 0x17404f80090006 0x29140098ace8047 0x24001805d0046 0x279c29d836c8027)) (q (w 0x38c0d7857900b2 0x36402e888102aa 0x1740a18019009e 0x4c0b8800d116a) (w 0x3ba006c0090006 0x36001800d024a 0x3aa009c4c50041 0x48404383bf01e2))) (q (q (w 0x38c07c857d004a 0x22043d7815501de 0x24006801300ba 0x264c40c400d8006) (w 0x1f2a009c7b11052 0x1ffc45288cb067e 0x146434a8439086a 0x32d40d780711732)) (q (w 0x220402380151726 0xc0b884130e86 0x66004800d0346 0xa010c12500c5) (w 0x4a011c00d0136 0x15cc65a81b719a6 0x18c023804b1726 0x72419681711102))))) (q (q (q (q (w 0x68c00c84130dba 0x3401180030012 0x1bfa009c00d0b5e 0x17e40fa818901b6) (w 0x2d6c1da82f5097e 0x1f8444d889d19e2 0x24a4366882910da 0x15444fa87350ad2)) (q (w 0x72419681b7066a 0x33a00cc1970daa 0x203429b80b100d6 0x38401c866f16ee) (w 0x641e880e901da 0x1cd436684130dba 0x6dc19a855113ea 0x65c36a81c9065a))) (q (q (w 0x17442b185bf002e 0x13438581c9065a 0x8c00180090026 0xc0068021001a) (w 0x1a6c1cd40038002 0x45c0674009832a 0x3633885370946 0x4e41980671069)) (q (w 0x20cc41d854d1069 0x16465840179072 0x8602d8ca08033 0x19c46aa833b184d) (w 0x20c03e80188047 0x1bc00b848f16b6 0x65c31880bd0346 0x3ac00185c9036e)))) (q (q (q (w 0x264c1e88206802f 0x1b340db82a90f2a 0x2a42d74019832e 0x5c07581a3004b) (w 0x72c0e08003079e 0x7b40e2800e802f 0x5c001817b03e2 0x18a00bc003079e)) (q (w 0xc0d188870266 0xee02e8039802e 0xa62023c4f30735 0xfec09181670aa6) (w 0x5c08480eb03e2 0x5e01c803b0006 0x5c06c826b0005 0xee0e680168073))) (q (q (w 0x3f407f814b03a9 0x6fc0a9404b869a 0x3a026c0f301ee 0x784081817b00de) (w 0x13ec27c8d4b02ea 0x3e31b81110096 0x12e0e2806f12d9 0x44402681a3001d)) (q (w 0xec0d180250006 0x532007c0170072 0xc0d1817b0096 0x16401040258076) (w 0x4a401186cb0ee2 0x49c06c886b0196 0x65c36a84030306 0x35402d8a768043)))))) (q (q (q (q (q (w 0xec0d783cb0042 0x9401c800f0346 0x3bc031400f802e 0xf3c01c8125001e) (w 0x16f400185cb0006 0x2da418540038006 0x232007c56912f6 0x5e0178077045e)) (q (w 0x335c50280e114f1 0x9c1998371002e 0x279c09585c5073e 0x1b5431883cb0c06) (w 0x5e2098713032e 0x123a010ca711145 0xa40d78153002e 0xc26281b30332))) (q (q (w 0xe7c0c940178346 0x39c40a8005024e 0x5c0d781c501be 0x5e0d1800304ba) (w 0x279c01086950499 0x18c4301812b007e 0x6bc2098743032e 0x13143c581af0796)) (q (w 0x840e280788043 0x68c00180170016 0xd46a08d2e8017 0x31e431f40178dee) (w 0x5c455882b0043 0x8445540178796 0xf2c00b84030256 0x2c0d181a50006)))) (q (q (q (w 0x10bc35f400b835e 0x3942b889d119de 0x34d45b9860b024a 0xbcc0bc4017836e) (w 0xc3058abf0a62 0xa42df8017036e 0x2c0d181a5098a 0x432010c199091e)) (q (w 0x182c37784a905c2 0x2dcc09285bf036e 0x6642478021001e 0x3e00581a50006) (w 0x2c2df81dd01cd 0xfa2010c003001e 0xccc2df810503ca 0x235c29e852b0a2e))) (q (q (w 0x19ac036863f119e 0x15a423180210082 0x68c005800f0026 0x18da005c003034a) (w 0x2c007c1a3098a 0x29fc69485188043 0x104c3a180150ba6 0x12c423981270047)) (q (w 0x27d430480a3039e 0x8a012c0030aa2 0x6bc012834913ce 0x27d40d182370c12) (w 0x7040f680210aa2 0x275c00a40218016 0x235c30581848047 0x1c53f85bf1076))))) (q (q (q (q (w 0x1c2df8016800f 0x104c3a181bb17e6 0x5e051855112be 0x29dc003860b02b9) (w 0x18c40e784730b7e 0x257c2098743032e 0x1f12003c0030aa2 0x8c4f88ce7006e)) (q (w 0x1c66b8a7717e6 0xfec0518237002e 0x6bc0e281ed0382 0x1d0c0cb86310346) (w 0x2c010800f0826 0xac08f40078006 0x2ffc25b400b896e 0x6bc0198044801f))) (q (q (w 0xef46b48cbf05b2 0x11200bc87f0f06 0x35a40f580218342 0x8e0d78c6b077a) (w 0x8c3b8855d0ee5 0x2e413c40258ada 0x9e03687930602 0x8c3c085c30049)) (q (w 0x82400b80270ada 0x195402c806d00be 0x257c2b4897b0c7e 0x96001816d0aa2) (w 0x5c01180b70f01 0x14ec0f580178462 0x1b402f8027069a 0x14e429a81af00b2)))) (q (q (q (w 0x9409f81a50016 0x55c291800302da 0x104c3a181970c62 0x7ea012c55112be) (w 0x15a44bd84b718a2 0x8e2b680228053 0x1b402f88750ef2 0x1a5c118800300b2)) (q (w 0xbe40885348057 0x16840158029034a 0x1d0c01288d511ae 0x13140ab80030826) (w 0x20a42ae882a804b 0xa641d8c4706fe 0x139c2be839f04a9 0x1ec2015c5230a02))) (q (q (w 0x34c06681af01ba 0x24c3e883d3079a 0x16ec5748bd88067 0x142427284e70056) (w 0x20b43e8816f0066 0x104c39881970d76 0xa40fd88250126 0x20e420484b7023e)) (q (w 0x65c318883b188e 0x2922014c56912f6 0xa402c8bfd0046 0x104c3a1802f034a) (w 0x20c42ec883b188e 0x55c0d18003004a 0x8e00384b1098a 0x65c318831f0015))))))))) (q (q (q (q (q (q (q (w 0x9d2005c56912f6 0x1ca012c23b0506 0x8fc0d881a908b6 0x237c25f85b90a16) (w 0x15a449487ff1196 0x15444af816d004a 0x142c269814e8053 0x6a425f8d07015e)) (q (w 0x2c04480c70362 0x25ec25b831f0c7e 0x944fa85691252 0xae2a8895f02da) (w 0x162c002823701bd 0xe7c1de84bf04fa 0xc9417287ed002a 0x24a40cb895b0316))) (q (q (w 0xc2a889f50ad2 0x75c3ec8498805f 0x142c050875b0bce 0x6c43884bf048a) (w 0x1b402f802f10ee 0x1684015805900d2 0x15a449480250052 0x5b42a889f512be)) (q (w 0x2c465e401b8006 0x224063818d0362 0x27d425b85ed0c7e 0x24a40b684eb0aa2) (w 0x32fc3c040298ad2 0xa4036805f10fa 0x1ec46e84eb0a02 0x158c0b6801b0ff6)))) (q (q (q (w 0x6e00185691252 0x1bf4325825307b1 0xfb418e85110df2 0x9cc52b83d30b1a) (w 0x104c398816504e2 0xf4a015c0c70b42 0x7ec0508287031a 0x31c015802503f2)) (q (w 0x12dc5ad811f0112 0x104c39881970c62 0x27d44af856912f6 0x233c45b87eb0aa2) (w 0x1eb41cc40258b42 0x21d43bc8325077a 0x9402c806d00be 0xc00d88d511ae))) (q (q (w 0xf418d401b8ac6 0x1d6c34780310a8a 0xd9c60040258c7e 0x16e2015cb2b0882) (w 0x244015816f003a 0x65c31884b7023e 0x15a449483a90e86 0x2caa00ec4130e62)) (q (w 0x194058882b084a 0xea404e801d00d2 0x20e462388330b16 0x20c4098883b175a) (w 0x27d400d87d1105a 0x15a42a887311252 0x1c00180230826 0x33743c1401b8346))))) (q (q (q (q (w 0x160a00ec80110fe 0x147453385150a76 0x1bf40d2848f015a 0x26411b84310382) (w 0x32c3748c6f04f6 0x17442b185bf036e 0x1d0c0cb863102da 0x15a4494897b0826)) (q (w 0x9ea011c55112be 0x15444af816d030e 0x63c637402b8006 0x13ac28a831505fa) (w 0x9f2017c16d0e3a 0x3202018c39f077a 0xc41cd40338646 0x17c011801c8063))) (q (q (w 0xc291800b00da 0x1de200ec02b0282 0x1b402f887519ba 0x7434b800f0047) (w 0x6c0ab81a30006 0xa200ec4c5000e 0x25ec18f800b097e 0x24fc019400b8ad2)) (q (w 0xbc25f85870ef6 0x10c405886fd0d56 0x61c0158141048a 0x15a449485d10ac6) (w 0x1a402c855112be 0xc02f806500da 0x31cc05080248053 0x9e413d809904c6)))) (q (q (q (w 0x16e418a80430ae2 0x21c43ec84bf1a0e 0x194014887710fe 0x5b4005806900da) (w 0x15a449485d10ac6 0x2e001855112be 0x7a42bd400f801e 0x1de434b83bd045a)) (q (w 0x1b402f802310ea 0x74001800b001e 0x3e003801b0346 0x299c2f8853b0971) (w 0x158c39d8649052e 0x1d0c04781c51076 0x68c00d800f0826 0x28842f6400f800e))) (q (q (w 0x31a200dc27f024a 0x71416882350462 0x9e413f801b00be 0x100c065812502da) (w 0xc2a8895f0306 0x235413f89988037 0x8c457382d10f3e 0x68c0e288d70d2e)) (q (w 0x1c20987310036 0x1bc0078183024a 0x3e18a8056800f 0x22ac4cb841f0845) (w 0x299c326810b0a76 0x8c573851d023e 0x11f44b5401b81b2 0x14ec199889b016e)))))) (q (q (q (q (q (w 0x14d429c8b0f0f82 0x6c46a81cd035e 0x1a5c46b808110ea 0x55c00380d90006) (w 0x113200dc4c500de 0x14d4587853b002e 0x6dc01381cd035e 0x55c0b686e9030e)) (q (w 0x104c3a184c500de 0x15c4040855112be 0x18c408f80590bbe 0x364001801b032e) (w 0x846b44017800e 0x1d9c65f81af077a 0x5c39d85d9104a 0x2042ef811f00b2))) (q (q (w 0x13140ab800701b2 0xc0cb863100de 0x13140e68636802f 0x5e0d18007002e) (w 0x6e06c8bff0ae1 0x1d843c0850900ad 0x541de8d070b72 0x2c192816d0fda)) (q (w 0x15a4494818b05ca 0x13aa005c00302da 0x1fcc03f871d001e 0x760b685691252) (w 0x16e4282878700ad 0x5b405c80151a0e 0x15a4494800b003a 0x1642b885df0102)))) (q (q (q (w 0x65c318811f00ca 0x1c00b801b01b2 0x3c2dc400b8006 0x2c43b87d91a0e) (w 0x15a4494801b02da 0x47c03285710102 0x36400b81970c62 0x2e0d18003000e)) (q (w 0x1004199874909dd 0x14f453481f303de 0x104c38988350026 0x156c10785510de2) (w 0x1644198831175a 0xef4004400f9076 0x209402c81a3001e 0x177c040811f0ece))) (q (q (w 0x1bc40058bad1062 0x3640e48551065a 0x1e0018007002e 0x72419686e917c5) (w 0x12dc0658be28013 0x3e27b81b68017 0x1a009c5bd000d 0xa007c00f0b92)) (q (w 0x20942e4860b0952 0x1443c94017800e 0x21f400385c9036e 0x3c001806d0026) (w 0x23ac02887a8801f 0x4e2e481b70b7a 0xb417f880d0451 0x643ca83130816))))) (q (q (q (q (w 0x6dc2a889f501ca 0x45c2b685c90037 0xdf4270800901b2 0x2c034806500b2) (w 0x1c2de8003001e 0x8dc657852a803b 0x1419080df0666 0x72434280590006)) (q (w 0x14f400d855b041e 0x1a4032837d09c2 0x45c00a85bd01b2 0x2c00e85c90012) (w 0x1c0d1800f0026 0x1db418340058006 0x45c2de8005115e 0x3c00585c90012))) (q (q (w 0x11c65f4005800e 0x17343b94009877a 0x16402f80090f02 0x6dc06585bd096e) (w 0xc003800f0b92 0xbb40184009800a 0x6436e805900be 0x32c2de8413096e)) (q (w 0x1400485c9036e 0x1c00781a30006 0x35d2004c017000b 0x2e0cb895b07b6) (w 0x19c421380bf08ad 0x1cdc1e883170756 0x2c414849d08f2 0x65c36a837d105a)))) (q (q (q (w 0x1c00485c9036e 0x148c0d180051076 0x1732005c0051056 0x6dc2de8839191e) (w 0x32007c82b0b92 0x11e41e883370756 0x3c414849d021e 0x20b43e884e11056)) (q (w 0x65c36a863106fa 0x20ec2e481b7106a 0x68c41a800b1066 0x2600280070012) (w 0x264c3aa82c90d45 0x311c41c81b71056 0x16f420986dd0e62 0x20ec2e480090ac6))) (q (q (w 0x1c27081a3000a 0x1c2c002c01f0002 0x2600283ce800f 0x12445587371135) (w 0x111c455400b91ae 0x6dc3058be10022 0xc0e480050ae6 0x360008009000e)) (q (w 0x34005850d0021 0x68c00280030392 0xe0008009000e 0x15cc1e38adf036d) (w 0x11cc3d8882903b2 0x10f428c8a9d0e6e 0x20ec4158551130a 0x1c001878d1072))))))) (w 0x7c00080050346 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h76 h79 h94 h95 h96 h97 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546101 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4016,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3220⟩,⟨⟨(R Z348 u79 79),Z4114,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1397,Z2342,Z3577⟩,⟨(R Z665 u79 79),Z1777,Z2647,Z3801⟩,⟨Z967,Z1962,Z2920,Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1215,(R u123 Z2212 123),Z3321⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u63 Z2396 63),Z3637⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1826 98),Z2697,Z3837⟩,⟨(R u82 Z1012 82),Z2013,Z2966,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1247,Z2257,Z3432⟩,⟨⟨(R u15 Z524 15),Z4146,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u96 (R u94 Z1539 94) 96),Z2511,Z3703⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,Z2757,Z3868⟩,⟨Z1063,Z2056,(R u127 (R u123 Z3051 123) 127),Z3955⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4091,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1288,Z2309,Z3505⟩,⟨⟨(R u15 Z622 15),Z4162,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u98 Z1736 98),Z2594,Z3760⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),Z2805,Z3898⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2097,Z3089,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,Z2170,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,Z1404,Z2348,Z3586⟩,⟨(R Z695 u30 30),Z1790,Z2655,Z3809⟩,⟨(R u18 Z974 18),Z1980,(R (R Z2933 u59 59) u61 61),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1222 96),Z2226,Z3328⟩,⟨⟨(R u65 Z452 65),(R Z4134 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 Z1479 94),(R u63 (R u15 Z2402 15) 63),Z3644⟩,⟨(R u15 Z779 15),(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨Z1027,Z2021,Z2978,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1256,(R (R Z2275 u76 76) u112 112),Z3458⟩,⟨⟨(R u15 Z530 15),Z4150,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u94 Z1551 94),(R Z2537 u97 97),Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,Z2768,Z3876⟩,⟨Z1070,Z2065,(R u127 (R u123 Z3061 123) 127),Z3959⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4099,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u94 (R u82 Z1319 82) 94),(R Z2324 u111 111),Z3536⟩,⟨⟨(R u15 Z631 15),Z4166,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨Z926,(R u34 Z1924 34),(R Z2880 u55 55),Z3902⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2114 u97 97),(R Z3094 u59 59),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4026,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1189,Z2181,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z411 1),Z4122,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1425 96),Z2363,Z3594⟩,⟨(R u15 Z725 15),(R u34 Z1800 34),Z2670,Z3823⟩,⟨(R u82 Z997 82),Z1985,(R u123 Z2940 123),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4044,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u96 Z1226 96),Z2231,Z3337⟩,⟨⟨Z512,(R Z4138 u112 112),Z512,Z512⟩,(R u96 (R u94 Z1528 94) 96),Z2453,Z3665⟩,⟨(R u15 Z786 15),(R u98 Z1841 98),Z2736,Z3858⟩,⟨Z1039,Z2029,Z2997,Z3944⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4062,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1268,Z2285,Z3464⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4154,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨(R u82 Z901 82),Z1894,Z2782,Z3881⟩,⟨Z1076,Z2076,Z3071,Z3983⟩⟩,⟨⟨⟨Z329,Z4106,Z329,Z329⟩,Z1349,(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨Z643,Z1753,Z2624,Z3787⟩,⟨Z937,(R u98 Z1938 98),Z2897,Z3908⟩,⟨Z1135,(R u34 Z2125 34),(R Z3123 u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1210 96),(R Z2195 u59 59),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z423 1),Z4126,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1444 u76 76),(R u63 Z2388 63),Z3620⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1811 34),Z2680,Z3830⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R u123 Z2954 123),(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4048,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1236,Z2240,Z3384⟩,⟨⟨(R u15 Z518 15),Z4142,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u94 Z1533 94),Z2459,Z3684⟩,⟨(R u96 Z817 96),Z1860,(R (R Z2752 u119 119) u125 125),Z3862⟩,⟨Z1048,Z2043,Z3017,Z3951⟩⟩,⟨⟨⟨Z300,Z4081,Z300,Z300⟩,Z1282,(R Z2299 u61 61),Z3489⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3749⟩,⟨(R u82 Z909 82),(R Z1903 u97 97),Z2793,Z3885⟩,⟨(R u18 Z1095 18),Z2086,Z3085,Z3993⟩⟩,⟨⟨⟨Z336,Z4110,Z336,Z336⟩,(R (R Z1366 u31 31) u59 59),Z2332,Z3560⟩,⟨Z653,Z1765,(R u123 Z2634 123),Z3793⟩,⟨Z950,(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z3912⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2135 34),(R (R Z3199 u30 30) u61 61),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4017,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),(R u94 Z3221 94)⟩,⟨⟨Z353,(R Z4115 u112 112),Z353,Z353⟩,Z1398,Z2343,Z3578⟩,⟨(R Z666 u79 79),Z1778,Z2652,Z3803⟩,⟨Z970,Z1965,Z2921,Z3917⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1216 96),(R Z2218 u111 111),Z3323⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 (R u15 Z2398 15) 63),Z3639⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1827 98),Z2700,Z3839⟩,⟨Z1021,Z2016,Z2969,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1248,(R (R Z2271 u76 76) u112 112),Z3434⟩,⟨⟨(R u15 Z525 15),Z4147,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u96 (R u94 Z1540 94) 96),Z2512,Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z2761,Z3873⟩,⟨Z1064,(R Z2059 u112 112),(R u127 (R u123 Z3055 123) 127),Z3956⟩⟩,⟨⟨⟨Z310,Z4093,Z310,Z310⟩,(R u18 Z1290 18),Z2311,Z3517⟩,⟨⟨Z626,Z4163,Z626,Z626⟩,(R u98 Z1737 98),Z2597,Z3762⟩,⟨Z917,(R u34 Z1916 34),Z2859,Z3899⟩,⟨(R u82 Z1114 82),Z2102,Z3090,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4023,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1185,Z2172,(R u63 Z3235 63)⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,Z1410,Z2354,Z3587⟩,⟨(R u94 Z700 94),Z1791,Z2656,Z3810⟩,⟨(R u18 Z981 18),(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4041 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1223 96),Z2228,Z3331⟩,⟨⟨Z455,(R Z4135 u112 112),Z455,Z455⟩,(R u94 Z1481 94),Z2446,Z3651⟩,⟨(R u15 Z781 15),(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨Z1032,Z2025,Z2990,Z3941⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4059,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1259,Z2276,Z3460⟩,⟨⟨(R u15 Z531 15),Z4151,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u96 (R u94 Z1643 94) 96),(R Z2538 u97 97),Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z2778,Z3878⟩,⟨Z1071,Z2067,(R u127 (R u123 Z3062 123) 127),Z3960⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4103,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u94 (R u82 Z1325 82) 94),(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨⟨(R u15 Z632 15),Z4167,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨Z934,(R u98 Z1932 98),(R Z2881 u55 55),Z3904⟩,⟨(R u82 Z1121 82),Z2117,(R Z3096 u59 59),Z4005⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,Z1192,Z2185,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z417 1),Z4123,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1427 96),Z2364,Z3595⟩,⟨(R u15 Z726 15),(R u34 Z1801 34),Z2671,Z3826⟩,⟨(R u82 Z998 82),Z1988,(R u123 Z2941 123),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4045,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1227,Z2233,Z3339⟩,⟨⟨(R u15 Z513 15),(R Z4139 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,(R u96 (R u94 Z1529 94) 96),Z2456,Z3670⟩,⟨Z790,Z1852,(R (R Z2747 u119 119) u125 125),Z3859⟩,⟨Z1043,Z2031,Z3003,Z3945⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4063,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1273,Z2287,Z3465⟩,⟨⟨Z575,Z4155,Z575,Z575⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨(R u82 Z902 82),Z1898,Z2783,Z3882⟩,⟨(R u18 Z1077 18),Z2077,Z3082,Z3984⟩⟩,⟨⟨⟨Z330,Z4107,Z330,Z330⟩,Z1355,Z2329,Z3543⟩,⟨Z650,Z1754,(R u123 Z2628 123),Z3789⟩,⟨Z940,(R u98 Z1942 98),Z2898,(R Z3909 u112 112)⟩,⟨Z1141,(R u34 Z2128 34),Z3177,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4031,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1212,(R Z2196 u59 59),Z3317⟩,⟨⟨(R u1 Z424 1),Z4127,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1447,(R u63 Z2390 63),Z3632⟩,⟨(R u15 Z746 15),(R u34 Z1812 34),Z2690,Z3831⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z2958,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4049,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1239,Z2241,Z3385⟩,⟨⟨(R u15 Z519 15),Z4143,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u94 Z1535 94),Z2460,Z3686⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1866,Z2753,Z3863⟩,⟨Z1051,Z2044,(R u127 (R u123 Z3045 123) 127),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z303,Z4083,Z303,Z303⟩,Z1283,(R Z2300 u61 61),Z3495⟩,⟨⟨(R u15 Z619 15),Z4159,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3756⟩,⟨(R u82 Z910 82),Z1905,Z2794,Z3886⟩,⟨(R u82 Z1103 82),Z2089,Z3086,Z3994⟩⟩,⟨⟨⟨Z342,Z4111,Z342,Z342⟩,(R (R Z1367 u31 31) u59 59),Z2333,Z3572⟩,⟨Z654,Z1766,(R u123 Z2635 123),Z3794⟩,⟨Z961,(R u98 Z1950 98),(R (R Z2909 u119 119) u128 128),Z3913⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),(R (R Z3200 u30 30) u61 61),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4018,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),(R u94 Z3222 94)⟩,⟨⟨Z362,Z4116,Z362,Z362⟩,Z1402,Z2344,Z3579⟩,⟨Z671,Z1779,Z2653,Z3805⟩,⟨(R u18 Z971 18),Z1971,Z2922,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1217 96),Z2223,Z3325⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3641⟩,⟨Z777,(R u98 Z1828 98),Z2707,Z3841⟩,⟨Z1023,Z2019,Z2972,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4056 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1251,(R (R Z2272 u76 76) u112 112),Z3437⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,(R u96 (R u94 Z1541 94) 96),Z2513,Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,Z2762,Z3874⟩,⟨Z1065,(R Z2063 u112 112),(R u127 (R u123 Z3056 123) 127),Z3957⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4095,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1297 18),Z2320,Z3524⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,(R u98 Z1739 98),Z2598,Z3763⟩,⟨Z922,(R u34 Z1917 34),Z2871,Z3900⟩,⟨(R u82 Z1115 82),Z2103,(R Z3092 u59 59),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4024,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1186,Z2174,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,(R Z1415 u32 32),Z2361,Z3591⟩,⟨(R u94 Z709 94),(R Z1796 u97 97),Z2664,Z3813⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,Z1224,Z2229,Z3333⟩,⟨⟨(R Z484 u2 2),(R Z4136 u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1499 u95 95) u125 125),Z2449,Z3661⟩,⟨(R u15 Z782 15),(R u98 Z1838 98),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨Z1037,Z2026,Z2991,Z3942⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4060,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1260,Z2281,Z3462⟩,⟨⟨Z536,Z4152,Z536,Z536⟩,(R u96 (R u94 Z1644 94) 96),(R Z2539 u97 97),Z3722⟩,⟨(R u18 Z894 18),Z1892,Z2779,Z3879⟩,⟨Z1072,Z2070,(R u127 (R u123 Z3063 123) 127),Z3981⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4104,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u94 (R u82 Z1332 82) 94),(R (R Z2326 u111 111) u125 125),Z3539⟩,⟨(R u15 Z633 15),Z1746,(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨Z935,(R u98 Z1936 98),(R Z2883 u55 55),Z3906⟩,⟨Z1129,(R u34 Z2119 34),(R u123 Z3099 123),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1198,(R Z2191 u59 59),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z420 1),(R Z4124 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1433 96),Z2365,Z3596⟩,⟨(R u15 Z729 15),(R u34 Z1802 34),Z2673,Z3828⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R u123 Z2952 123),(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,(R u96 Z1228 96),Z2235,Z3341⟩,⟨⟨Z515,(R Z4140 u112 112),Z515,Z515⟩,(R u96 (R u94 Z1530 94) 96),Z2457,Z3682⟩,⟨Z792,Z1854,(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨Z1044,Z2040,Z3004,Z3949⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4064,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1274,Z2294,Z3467⟩,⟨⟨Z588,Z4156,Z588,Z588⟩,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3739⟩,⟨(R u82 Z906 82),(R Z1900 u97 97),Z2787,Z3883⟩,⟨(R u18 Z1083 18),Z2080,Z3083,Z3985⟩⟩,⟨⟨⟨Z332,Z4108,Z332,Z332⟩,(R (R Z1363 u31 31) u59 59),Z2330,Z3545⟩,⟨Z651,Z1763,(R u123 Z2629 123),Z3791⟩,⟨Z948,(R u98 Z1943 98),Z2901,Z3910⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3194,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1213 96),(R u123 Z2199 123),Z3318⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1464,(R u63 (R u15 Z2392 15) 63),Z3633⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1813 34),Z2691,Z3833⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R Z2963 u125 125),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4051,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1242,Z2242,Z3412⟩,⟨⟨Z520,Z4144,Z520,Z520⟩,(R u94 Z1536 94),Z2488,Z3688⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,Z2755,Z3864⟩,⟨Z1053,Z2047,(R u127 (R u123 Z3049 123) 127),Z3953⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4085 u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1285,(R Z2302 u61 61),Z3496⟩,⟨⟨(R u15 Z620 15),Z4160,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3758⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z2802,(R Z3895 u76 76)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2091,Z3087,Z3995⟩⟩,⟨⟨⟨Z345,Z4112,Z345,Z345⟩,(R Z1388 u95 95),Z2339,Z3574⟩,⟨Z663,Z1768,(R u123 Z2640 123),Z3799⟩,⟨Z962,Z1958,(R (R Z2910 u119 119) u128 128),Z3914⟩,⟨Z1158,(R u98 Z2148 98),(R (R Z3201 u30 30) u61 61),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1181 u95 95) u119 119),Z2166,(R u94 Z3223 94)⟩,⟨⟨Z388,Z4117,Z388,Z388⟩,Z1403,Z2345,Z3581⟩,⟨Z678,Z1789,Z2654,Z3806⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),Z2932,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1218,Z2224,Z3327⟩,⟨⟨(R u65 Z450 65),(R Z4133 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 Z1478 94),(R u63 (R u15 Z2401 15) 63),Z3642⟩,⟨(R u15 Z778 15),(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3842⟩,⟨Z1025,Z2020,Z2977,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4057,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1254,(R (R Z2274 u76 76) u112 112),Z3445⟩,⟨⟨(R u15 Z529 15),Z4149,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u96 (R u94 Z1542 94) 96),Z2525,Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,Z2767,Z3875⟩,⟨Z1069,Z2064,(R u127 (R u123 Z3057 123) 127),Z3958⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4097,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3525⟩,⟨⟨(R u15 Z630 15),Z4165,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u98 Z1740 98),Z2604,Z3764⟩,⟨Z924,(R u34 Z1922 34),Z2872,Z3901⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2109,(R Z3093 u59 59),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4025 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1188,Z2179,(R u63 Z3265 63)⟩,⟨⟨Z404,Z4121,Z404,Z404⟩,(R Z1420 u32 32),Z2362,Z3593⟩,⟨Z719,Z1799,Z2665,Z3817⟩,⟨(R u18 Z985 18),(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61),(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z173,Z4043,Z173,Z173⟩,(R u96 Z1225 96),Z2230,Z3335⟩,⟨⟨Z491,(R Z4137 u112 112),Z491,Z491⟩,(R u96 (R u94 Z1527 94) 96),Z2450,Z3663⟩,⟨(R u15 Z784 15),(R u98 Z1839 98),Z2732,Z3854⟩,⟨Z1038,Z2028,Z2992,Z3943⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4061,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1267,Z2283,Z3463⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4153,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u96 (R u94 Z1646 94) 96),Z2541,Z3724⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,Z2781,Z3880⟩,⟨Z1074,Z2074,(R u123 Z3068 123),Z3982⟩⟩,⟨⟨⟨Z323,(R Z4105 u112 112),Z323,Z323⟩,Z1341,(R Z2327 u125 125),Z3540⟩,⟨(R u15 Z634 15),Z1751,(R (R Z2620 u55 55) u59 59),Z3786⟩,⟨Z936,(R u98 Z1937 98),(R Z2884 u55 55),Z3907⟩,⟨Z1132,(R u34 Z2122 34),(R u123 Z3106 123),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4029,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1208 u32 32),(R Z2193 u59 59),(R u63 Z3270 63)⟩,⟨⟨(R u1 Z421 1),Z4125,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1438 96),(R u63 Z2385 63),Z3613⟩,⟨(R u15 Z735 15),(R u34 Z1810 34),Z2678,Z3829⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),(R u123 Z2953 123),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4047,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1235,Z2236,Z3375⟩,⟨⟨(R u15 Z517 15),Z4141,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u94 Z1532 94),Z2458,Z3683⟩,⟨Z795,Z1855,(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨Z1046,Z2041,Z3015,Z3950⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4079,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1280,(R Z2297 u61 61),Z3488⟩,⟨⟨Z590,Z4157,Z590,Z590⟩,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),Z2789,Z3884⟩,⟨(R u18 Z1089 18),Z2083,Z3084,Z3986⟩⟩,⟨⟨⟨Z333,Z4109,Z333,Z333⟩,(R (R Z1364 u31 31) u59 59),Z2331,Z3553⟩,⟨Z652,Z1764,Z2630,Z3792⟩,⟨Z949,(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),Z3911⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),(R Z3198 u61 61),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,(R u123 Z2210 123),Z3319⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 Z2394 63),Z3635⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1815 34),Z2692,Z3835⟩,⟨(R u82 Z1011 82),Z2011,Z2965,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1245,Z2252,Z3424⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,(R u96 (R u94 Z1538 94) 96),Z2499,Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,Z2756,Z3866⟩,⟨Z1058,Z2053,(R u127 (R u123 Z3050 123) 127),Z3954⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4088,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1286,Z2307,Z3500⟩,⟨⟨(R u15 Z621 15),Z4161,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3759⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),Z2804,Z3896⟩,⟨(R u82 Z1109 82),Z2096,Z3088,Z3996⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4113,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1394,Z2341,Z3575⟩,⟨Z664,Z1769,(R Z2643 u119 119),Z3800⟩,⟨Z965,Z1959,Z2912,Z3915⟩,⟨(R Z1176 u95 95),(R u98 Z2151 98),(R (R Z3202 u30 30) u61 61),Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
