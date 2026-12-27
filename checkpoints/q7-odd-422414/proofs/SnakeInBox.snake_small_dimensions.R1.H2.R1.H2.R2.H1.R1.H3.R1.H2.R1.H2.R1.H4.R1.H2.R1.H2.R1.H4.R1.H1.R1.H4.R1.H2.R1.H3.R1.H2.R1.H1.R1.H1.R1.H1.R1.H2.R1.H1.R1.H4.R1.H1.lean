import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2537776 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11437260579666835849238) (lf 15705358563) (lf 3359091)) (node (lf 1204243) (lf 127007486189767) (lf 1080994218401956012) (lf 126458467762266)) (node (lf 1482921) (lf 1695823) (lf 13872528070710125068344) (lf 1482921)) (node (lf 12684992653) (lf 119311441748167) (lf 3162419) (lf 12684992653))) (node (node (lf 13355901063) (lf 101717040857256) (lf 15503777959) (lf 3219847)) (node (lf 434197) (lf 7047028807) (lf 62129722695729) (lf 434197)) (node (lf 127005338427527) (lf 7583965263) (lf 14020102025498824900668) (lf 127005338427527)) (node (lf 11745452175) (lf 136903762043093) (lf 3547567) (lf 11745452175))) (node (node (lf 10403045515) (lf 103366643826842) (lf 1080992019110232232) (lf 128654538260526)) (node (lf 963870385950048390) (lf 58829174317131) (lf 1666395641519816786) (lf 963870385950048390)) (node (lf 15637881001) (lf 63228026183699) (lf 8658067577) (lf 15637881001)) (node (lf 32439150206995) (lf 120410684874907) (lf 3490135) (lf 32439150206995))) (node (node (lf 3154239495) (lf 4228341807) (lf 15772246187) (lf 1687630)) (node (lf 14698111115) (lf 1053955576194228362) (lf 139104933028083) (lf 14698111115)) (node (lf 129205167055019) (lf 6241820755) (lf 3522835) (lf 129205167055019)) (node (lf 1089971177462849682) (lf 139103053766861) (lf 3309929) (lf 1089971177462849682)))) (node (node (node (lf 9799024774) (lf 101717107859607) (lf 57731273482279) (lf 3506547)) (node (lf 82814444134824463330082835) (lf 127007083520135) (lf 1974503) (lf 131956831289446)) (node (lf 30239724216359) (lf 12322848423588720590862) (lf 136905641238713) (lf 30239724216359)) (node (lf 34637770743847) (lf 118761685926086) (lf 3408183) (lf 34637770743847))) (node (node (lf 73735) (lf 1531963) (lf 62129454243913) (lf 3441021)) (node (lf 5838659603) (lf 14027399367) (lf 13577380161132188991536) (lf 5838659603)) (node (lf 1035927981128999046) (lf 16174948559) (lf 139104664527037) (lf 1035927981128999046)) (node (lf 3288719405) (lf 16711885013) (lf 3342661) (lf 3288719405))) (node (node (lf 13624369291) (lf 4094124085) (lf 59930565173291) (lf 113261912113206)) (node (lf 1261038683465875464) (lf 58829174300683) (lf 134706483585203) (lf 1261038683465875464)) (node (lf 58827026571307) (lf 118211795902611) (lf 3187075) (lf 58827026571307)) (node (lf 63225610002451) (lf 120960977551514) (lf 3440987) (lf 63225610002451))) (node (node (lf 43433863536647) (lf 1679561) (lf 62129722712141) (lf 1917034)) (node (lf 981886983751221386) (lf 5436448843) (lf 139104664576181) (lf 981886983751221386)) (node (lf 1053944578930204810) (lf 14832804051) (lf 3522845) (lf 1053944578930204810)) (node (lf 12416622771) (lf 6376087639) (lf 3457387) (lf 12416622771)))) (node (node (node (lf 4764852231) (lf 101167352037526) (lf 1612345848116297766) (lf 3375481)) (node (lf 12013723795) (lf 127008023044231) (lf 1925327) (lf 138554169589866)) (node (lf 56628540203047) (lf 14027448519) (lf 136905574121656) (lf 56628540203047)) (node (lf 11142112670088899641358) (lf 118211594469526) (lf 3522871) (lf 11142112670088899641358))) (node (node (lf 1138699) (lf 11584834534455803985946) (lf 13282196222757367775272) (lf 3441023)) (node (lf 47832446984199) (lf 15638077641) (lf 16175177937) (lf 47832446984199)) (node (lf 11879653543) (lf 1728595) (lf 139104597409980) (lf 11879653543)) (node (lf 7583703081) (lf 51133398212635) (lf 3457359) (lf 7583703081))) (node (node (lf 368653) (lf 8389107771) (lf 1630362445917274154) (lf 131953610063926)) (node (lf 3959644179) (lf 129207314784459) (lf 134156727763122) (lf 3959644179)) (node (lf 58827026554891) (lf 120410953375891) (lf 3350935) (lf 58827026554891)) (node (lf 100617462112403) (lf 6241869901) (lf 3318163) (lf 100617462112403))) (node (node (lf 13892706439) (lf 1630279) (lf 139104396091627) (lf 2064508)) (node (lf 1279072875734843404) (lf 7315529805) (lf 1135043461982863540) (lf 1279072875734843404)) (node (lf 7315267629) (lf 14564368533) (lf 3211559) (lf 7315267629)) (node (lf 12416622741) (lf 1810649) (lf 3342701) (lf 12416622741)))) (node (node (node (lf 10134610055) (lf 8120639541) (lf 128108608643271) (lf 3473785)) (node (lf 14161436819) (lf 1035945575462789254) (lf 1695919) (lf 14161436819)) (node (lf 100616656707719) (lf 936862535504150670) (lf 2072701) (lf 100616656707719)) (node (lf 11879702695) (lf 8120901719) (lf 3506491) (lf 11879702695))) (node (node (lf 9597722763) (lf 103916399648923) (lf 136905372803273) (lf 1425454)) (node (lf 12282159239) (lf 15638012041) (lf 1990771) (lf 12282159239)) (node (lf 12416589993) (lf 63227623530515) (lf 1056863) (lf 12416589993)) (node (lf 131953275011240) (lf 12765570287405265141786) (lf 3359063) (lf 131953275011240))) (node (node (lf 13691617421) (lf 138551150198964) (lf 15906726059) (lf 113262180548666)) (node (lf 6107389979) (lf 129206509461643) (lf 66528306159669) (lf 6107389979)) (node (lf 96218878664843) (lf 981902380739747986) (lf 3514795) (lf 96218878664843)) (node (lf 133603213631667) (lf 14832853205) (lf 3408231) (lf 133603213631667))) (node (node (lf 3288457225) (lf 56630687948871) (lf 139104396091565) (lf 128656685744206)) (node (lf 10403111055) (lf 15906513101) (lf 2039929) (lf 10403111055)) (node (lf 15906218155) (lf 12617996333166656897094) (lf 3440943) (lf 15906218155)) (node (lf 34638307680295) (lf 1859683) (lf 3457393) (lf 34638307680295))))) (node (node (node (node (lf 1138823) (lf 11437260579116744491030) (lf 16242229475) (lf 3391859)) (node (lf 5570224147) (lf 113812943986823) (lf 1135037413930401964) (lf 128657491050586)) (node (lf 1482925) (lf 52232104534087) (lf 13872496542763149099064) (lf 1482925)) (node (lf 15906349229) (lf 119311441748119) (lf 3326259) (lf 15906349229))) (node (node (lf 13356032135) (lf 136351858475188) (lf 1044962122311188646) (lf 3375485)) (node (lf 12080816274) (lf 4899528713) (lf 70926084186193) (lf 12080816274)) (node (lf 127005875298439) (lf 7583965261) (lf 14020102025498824769596) (lf 127005875298439)) (node (lf 11745419407) (lf 14564384969) (lf 3178821) (lf 11745419407))) (node (node (lf 11476787339) (lf 103366643761306) (lf 1117020816129196200) (lf 133052584837166)) (node (lf 5972877333) (lf 58829979623499) (lf 1666395641519816754) (lf 5972877333)) (node (lf 15637749897) (lf 12470512453668838203410) (lf 8658067569) (lf 15637749897)) (node (lf 63225475784723) (lf 120960977617098) (lf 3539287) (lf 63225475784723))) (node (node (lf 5301723143) (lf 4228309039) (lf 1062978719843958954) (lf 1753174)) (node (lf 14698373275) (lf 1053962173263995018) (lf 136905641320661) (lf 14698373275)) (node (lf 129205167022219) (lf 7852433491) (lf 3375385) (lf 129205167022219)) (node (lf 1089973376486105234) (lf 16980353237) (lf 3359083) (lf 1089973376486105234)))) (node (node (node (lf 1105927) (lf 100617327796375) (lf 57731273252903) (lf 3539315)) (node (lf 12013707411) (lf 127008023109831) (lf 1974479) (lf 133056342933606)) (node (lf 56628003282983) (lf 12322848423038629232654) (lf 136905641107641) (lf 56628003282983)) (node (lf 34637770711055) (lf 972895731106496662) (lf 3424567) (lf 34637770711055))) (node (node (lf 11275411590) (lf 32439015923739) (lf 62129454243881) (lf 3359103)) (node (lf 5838659591) (lf 14564270279) (lf 13577312604388730732592) (lf 5838659591)) (node (lf 1035927981531652230) (lf 16174948557) (lf 139104664395965) (lf 1035927981531652230)) (node (lf 3288719401) (lf 16711885001) (lf 3359055) (lf 3288719401))) (node (node (lf 13624500363) (lf 68723570860085) (lf 59930564976683) (lf 117659958689846)) (node (lf 1261056275651919880) (lf 120410416455883) (lf 133605898215603) (lf 1261056275651919880)) (node (lf 58827831877675) (lf 133605361361107) (lf 3195139) (lf 58827831877675)) (node (lf 11289668611578937106450) (lf 120410617757850) (lf 3473755) (lf 11289668611578937106450))) (node (node (lf 11745222795) (lf 1745097) (lf 62129722712109) (lf 1966192)) (node (lf 6241345549) (lf 6241755211) (lf 139104933028053) (lf 6241345549)) (node (lf 1053944579064422538) (lf 16443416787) (lf 3178789) (lf 1053944579064422538)) (node (lf 12685058227) (lf 6376087631) (lf 3506539) (lf 12685058227)))) (node (node (node (lf 4765048839) (lf 100617260679318) (lf 1612345848116068390) (lf 3408249)) (node (lf 14161207443) (lf 1035945575865450695) (lf 1925295) (lf 133057014022256)) (node (lf 56628003266567) (lf 13893198023) (lf 136905573990584) (lf 56628003266567)) (node (lf 11142112669538808283150) (lf 1777753) (lf 3359035) (lf 11142112669538808283150))) (node (node (lf 1812062219) (lf 11584825526706189451290) (lf 136905372803303) (lf 3473791)) (node (lf 12282159251) (lf 14027399305) (lf 16175145169) (lf 12282159251)) (node (lf 12416524455) (lf 50033618231379) (lf 139104597278908) (lf 12416524455)) (node (lf 97318457409704) (lf 12765570287955625001034) (lf 3490127) (lf 97318457409704))) (node (node (lf 112711552835723) (lf 139100906021045) (lf 1630361895557480490) (lf 133053121708086)) (node (lf 6107127827) (lf 120410282221707) (lf 133605831098546) (lf 6107127827)) (node (lf 58827831861259) (lf 133605092909203) (lf 3416479) (lf 58827831861259)) (node (lf 133602945179827) (lf 8389369947) (lf 3514795) (lf 133602945179827))) (node (node (lf 13892968591) (lf 47834058006599) (lf 139104127639757) (lf 117661569302606)) (node (lf 1269911) (lf 14027432139) (lf 1117027414004367540) (lf 1269911)) (node (lf 7315365933) (lf 16443482325) (lf 3309867) (lf 7315365933)) (node (lf 16443187381) (lf 1810641) (lf 3375473) (lf 16443187381)))) (node (node (node (lf 11208351879) (lf 8120639529) (lf 15638257863) (lf 3506553)) (node (lf 7748434236364146507923) (lf 1035945575865442438) (lf 1080992568866095278) (lf 7748434236364146507923)) (node (lf 127005875314855) (lf 1712209) (lf 70926889492573) (lf 127005875314855)) (node (lf 11879702671) (lf 8120901717) (lf 3522875) (lf 11879702671))) (node (node (lf 10403029131) (lf 102816351084699) (lf 136905372803241) (lf 117659421818926)) (node (lf 14429642887) (lf 8560262142083443769480) (lf 64329148555315) (lf 14429642887)) (node (lf 11879653513) (lf 63228026216531) (lf 1056831) (lf 11879653513)) (node (lf 1466419) (lf 121510733439179) (lf 3408215) (lf 1466419))) (node (node (lf 1171471) (lf 138551150198956) (lf 130307900334251) (lf 126456320278586)) (node (lf 12550627475) (lf 129207314768011) (lf 68727329415253) (lf 12550627475)) (node (lf 102815948431499) (lf 1089988771796639890) (lf 3547567) (lf 102815948431499)) (node (lf 133602945163411) (lf 14832853197) (lf 3424615) (lf 133602945163411))) (node (node (lf 5436219401) (lf 56630151012359) (lf 132507057627309) (lf 131955220676686)) (node (lf 10335993998) (lf 15906611405) (lf 70926621024313) (lf 10335993998)) (node (lf 12685025453) (lf 12617996333166656897046) (lf 3457327) (lf 12685025453)) (node (lf 11437260579666835947558) (lf 63229100089443) (lf 3482023) (lf 11437260579666835947558))))) (node (node (node (node (lf 1204359) (lf 101717107957927) (lf 16242262243) (lf 3424627)) (node (lf 3422773267) (lf 127008023060679) (lf 1135039063399170220) (lf 131956025983066)) (node (lf 12081004712) (lf 12322848423588720623686) (lf 13872528070709319761976) (lf 12081004712)) (node (lf 8707709976289488486540) (lf 119311441649815) (lf 3424565) (lf 8707709976289488486540))) (node (node (lf 7305658333200028598407) (lf 136351858475176) (lf 1908841) (lf 3391869)) (node (lf 14228553877) (lf 7047094345) (lf 70926084153393) (lf 14228553877)) (node (lf 819750800968704134) (lf 14027448525) (lf 14020102025498287898684) (lf 819750800968704134)) (node (lf 792729753094504590) (lf 16711885015) (lf 3227973) (lf 792729753094504590))) (node (node (lf 13624270987) (lf 102816283967642) (lf 1925227) (lf 102266795671606)) (node (lf 5972877321) (lf 58829979639883) (lf 1666395641519685682) (lf 5972877321)) (node (lf 8560118009301034123400) (lf 120410953392339) (lf 8658034801) (lf 8560118009301034123400)) (node (lf 32439284424723) (lf 990912328639266970) (lf 3359067) (lf 32439284424723))) (node (node (lf 5301985295) (lf 1432179320012849198) (lf 1941613) (lf 1785946)) (node (lf 120409073868947) (lf 1053962173398212746) (lf 136905641320629) (lf 120409073868947)) (node (lf 837765199746654346) (lf 7852499029) (lf 3522841) (lf 837765199746654346)) (node (lf 7852171315) (lf 16980353229) (lf 3391851) (lf 7852171315)))) (node (node (node (lf 1543626759) (lf 101167352135846) (lf 56631493189671) (lf 3342709)) (node (lf 14161191059) (lf 118211393151111) (lf 1974447) (lf 131957099724906)) (node (lf 56628540153895) (lf 114912858300615) (lf 136904835801273) (lf 56628540153895)) (node (lf 11142112670088899674150) (lf 118761685926038) (lf 3473719) (lf 11142112670088899674150))) (node (node (lf 13422895238) (lf 11584834534455804051498) (lf 66527500755017) (lf 3383707)) (node (lf 5838921751) (lf 15638012103) (lf 13577380161132188794928) (lf 5838921751)) (node (lf 1384489) (lf 16174948553) (lf 139104127525053) (lf 1384489)) (node (lf 7583703087) (lf 1117012018962530504) (lf 3408207) (lf 7583703087))) (node (node (lf 7453250302387237781643) (lf 4094124077) (lf 1630362445917470794) (lf 119858981978166)) (node (lf 1261056277933637640) (lf 129206509478091) (lf 134156727894226) (lf 1261056277933637640)) (node (lf 32438747488267) (lf 120410819158163) (lf 3293443) (lf 32438747488267)) (node (lf 11289920813158069854226) (lf 1810525) (lf 3490139) (lf 11289920813158069854226))) (node (node (lf 13892706443) (lf 1745101) (lf 68726792478765) (lf 1982578)) (node (lf 1279072873453092876) (lf 7315497035) (lf 139104933028021) (lf 1279072873453092876)) (node (lf 1417261) (lf 14832836821) (lf 3309861) (lf 1417261)) (node (lf 16443154611) (lf 6376054863) (lf 3178861) (lf 16443154611)))) (node (node (node (lf 9597689991) (lf 1515577) (lf 1612345298024710182) (lf 3424633)) (node (lf 12013756563) (lf 963883583378350214) (lf 1892559) (lf 12013756563)) (node (lf 10847144912192706764806) (lf 13893197967) (lf 1121530463204868280) (lf 10847144912192706764806)) (node (lf 11879702699) (lf 5973401685) (lf 3391803) (lf 11879702699))) (node (node (lf 5033287691) (lf 11584834533905444192282) (lf 136904835915977) (lf 3506559)) (node (lf 14429642899) (lf 15638143177) (lf 132507057856721) (lf 14429642899)) (node (lf 11342766217) (lf 63227757764691) (lf 139104060407996) (lf 11342766217)) (node (lf 131953275027628) (lf 12765570287955625000986) (lf 3539279) (lf 131953275027628))) (node (node (lf 11543879818) (lf 139100906021037) (lf 15906726115) (lf 136351656640566)) (node (lf 3959644171) (lf 129207314800843) (lf 2007157) (lf 3959644171)) (node (lf 10994520702001000833034) (lf 133605361344659) (lf 3449251) (lf 10994520702001000833034)) (node (lf 133603213615283) (lf 8389369941) (lf 3342691) (lf 133603213615283))) (node (node (lf 927837190347636870) (lf 56630151028807) (lf 139104127639725) (lf 119860592590926)) (node (lf 1269903) (lf 14832738507) (lf 1135041812513849524) (lf 1269903)) (node (lf 11879686315) (lf 9003002018649834406036) (lf 3359023) (lf 11879686315)) (node (lf 16443220149) (lf 1777873) (lf 3408241) (lf 16443220149)))) (node (node (node (lf 13355835527) (lf 136901614297269) (lf 15504007367) (lf 3539321)) (node (lf 172051) (lf 1646665) (lf 1974385) (lf 172051)) (node (lf 100617059360903) (lf 5436465229) (lf 68727329366077) (lf 100617059360903)) (node (lf 96218744414351) (lf 8120901705) (lf 3162431) (lf 96218744414351))) (node (node (lf 11476770955) (lf 846779546229620890) (lf 132506789159081) (lf 119858445107246)) (node (lf 14429905047) (lf 1663051) (lf 64329148424243) (lf 14429905047)) (node (lf 15637815465) (lf 50033618214931) (lf 778303) (lf 15637815465)) (node (lf 32439284441139) (lf 121510733439131) (lf 3424599) (lf 32439284441139))) (node (node (lf 3154239499) (lf 138551150149804) (lf 130307900137643) (lf 128655343566906)) (node (lf 14698111123) (lf 1053962173398221003) (lf 68727329415221) (lf 14698111123)) (node (lf 129205167038635) (lf 1089990970819895442) (lf 3383707) (lf 129205167038635)) (node (lf 133603213598867) (lf 16980353243) (lf 3457383) (lf 133603213598867))) (node (node (lf 1225023080049508360) (lf 56630687883271) (lf 139104127393965) (lf 133054732320846)) (node (lf 160532187676712) (lf 14832738445) (lf 13872528070710125199448) (lf 160532187676712)) (node (lf 11879686285) (lf 12617996333166656798742) (lf 3506479) (lf 11879686285)) (node (lf 11437260579666835947542) (lf 194621209395299) (lf 3506545) (lf 11437260579666835947542))))) (node (node (node (node (lf 1204363) (lf 101717107957911) (lf 1892455) (lf 3473779)) (node (lf 5570256915) (lf 118210990497927) (lf 1974507) (lf 133055537627226)) (node (lf 1368103) (lf 12322848423588720623630) (lf 136905641238745) (lf 1368103)) (node (lf 1433647) (lf 118211661586583) (lf 3359031) (lf 1433647))) (node (node (lf 1122313) (lf 136351858458792) (lf 66528037642343) (lf 3416479)) (node (lf 1237015) (lf 7047028745) (lf 13577380161132188991568) (lf 1237015)) (node (lf 1035923583082487942) (lf 14027448521) (lf 139104664527069) (lf 1035923583082487942)) (node (lf 1450033) (lf 136903762043081) (lf 3293509) (lf 1450033))) (node (node (lf 11476885643) (lf 1548349) (lf 59930565173323) (lf 1490998)) (node (lf 5973155849) (lf 50033081278475) (lf 1666395090623021106) (lf 5973155849)) (node (lf 1400875) (lf 133605092925651) (lf 3162371) (lf 1400875)) (node (lf 63225878470707) (lf 120960977617050) (lf 3391835) (lf 63225878470707))) (node (node (lf 43433863536651) (lf 178126521466952) (lf 68727060930667) (lf 1884262)) (node (lf 120409073868939) (lf 1679437) (lf 139104664576213) (lf 120409073868939)) (node (lf 1053937981860438154) (lf 14564368595) (lf 3490077) (lf 1053937981860438154)) (node (lf 93091568025198314593337364) (lf 1135028616763703500) (lf 3441003) (lf 93091568025198314593337364)))) (node (node (node (lf 2617368583) (lf 101167352135830) (lf 1612345848116297798) (lf 3252619)) (node (lf 10403111059) (lf 127007486173319) (lf 1925351) (lf 133056611369066)) (node (lf 30239724199943) (lf 14027448523) (lf 136905574121688) (lf 30239724199943)) (node (lf 11142112670088899674126) (lf 118761685827734) (lf 3506487) (lf 11142112670088899674126))) (node (node (lf 13423149193) (lf 11584834534455804051482) (lf 66527500754985) (lf 3408255)) (node (lf 47832446984211) (lf 14564335817) (lf 13577380161131920359472) (lf 47832446984211)) (node (lf 7046832169) (lf 1080978823360118984) (lf 139104597410012) (lf 7046832169)) (node (lf 7583703085) (lf 1794139) (lf 3440975) (lf 7583703085))) (node (node (lf 106507) (lf 68723570860077) (lf 1630362445917470762) (lf 126456051843126)) (node (lf 1269787) (lf 113813212455051) (lf 134156727894194) (lf 1269787)) (node (lf 58827831894059) (lf 133605361377491) (lf 3326211) (lf 58827831894059)) (node (lf 102816619602099) (lf 6241869909) (lf 3539291) (lf 102816619602099))) (node (node (lf 11745222791) (lf 14228750536) (lf 13429788193594314162220) (lf 2031736)) (node (lf 1279072875734843412) (lf 6241787981) (lf 136905641074869) (lf 1279072875734843412)) (node (lf 7315234859) (lf 16443449557) (lf 3326245) (lf 7315234859)) (node (lf 12685090997) (lf 14832836817) (lf 3244397) (lf 12685090997)))) (node (node (node (lf 10134560903) (lf 8120639543) (lf 15638257891) (lf 3449251)) (node (lf 14161240211) (lf 1035941177416278150) (lf 1892527) (lf 14161240211)) (node (lf 100617059377319) (lf 13893165199) (lf 136904768684216) (lf 100617059377319)) (node (lf 97318524477583) (lf 5973401673) (lf 3473723) (lf 97318524477583))) (node (node (lf 2885902347) (lf 103916399648939) (lf 136904835915945) (lf 3539327)) (node (lf 118209782145171) (lf 14564270217) (lf 1085497268139327664) (lf 118209782145171)) (node (lf 15637749927) (lf 63228026200147) (lf 1139544861982818492) (lf 15637749927)) (node (lf 131953275027624) (lf 12765570287955624935450) (lf 3342675) (lf 131953275027624))) (node (node (lf 13691363466) (lf 103916332548268) (lf 15906726091) (lf 1523770)) (node (lf 6107127819) (lf 120410416439435) (lf 68727597867123) (lf 6107127819)) (node (lf 102816082665643) (lf 1089990970954121427) (lf 3482023) (lf 102816082665643)) (node (lf 102816619585683) (lf 8389369933) (lf 3359079) (lf 102816619585683))) (node (node (lf 5435940877) (lf 56630687899719) (lf 139104396091597) (lf 126457662455886)) (node (lf 1237135) (lf 15906480331) (lf 1135043461982617780) (lf 1237135)) (node (lf 12684992683) (lf 1761367) (lf 3408175) (lf 12684992683)) (node (lf 1499191) (lf 14765719760) (lf 3441009) (lf 1499191)))) (node (node (node (lf 11208417415) (lf 136901614297257) (lf 15504007335) (lf 3187075)) (node (lf 3556941843) (lf 5436416071) (lf 70926084186217) (lf 3556941843)) (node (lf 127005875364007) (lf 5436465225) (lf 14020102025498824900700) (lf 127005875364007)) (node (lf 11745452199) (lf 14564384981) (lf 3350935) (lf 11745452199))) (node (node (lf 13624254603) (lf 103366643826858) (lf 136904835670185) (lf 126455514972206)) (node (lf 118209782145159) (lf 50033081294923) (lf 63228563054643) (lf 118209782145159)) (node (lf 12416524425) (lf 63227757748243) (lf 210015311609918) (lf 12416524425)) (node (lf 63225610018867) (lf 121510733373595) (lf 3473751) (lf 63225610018867))) (node (node (lf 5301723147) (lf 4228341815) (lf 15772442795) (lf 131953878499386)) (node (lf 12550627467) (lf 981897982156300426) (lf 13724918087124272185396) (lf 12550627467)) (node (lf 102816082649227) (lf 1089990970954113170) (lf 3522833) (lf 102816082649227)) (node (lf 837769598330101906) (lf 139103053766869) (lf 3506535) (lf 837769598330101906))) (node (node (lf 1225023082331226120) (lf 118211393167559) (lf 1135039063399415980) (lf 119861129461846)) (node (lf 1417385) (lf 8707854109071898132620) (lf 13872528070710125199416) (lf 1417385)) (node (lf 15906250925) (lf 12617996332616565440534) (lf 3522863) (lf 15906250925)) (node (lf 11437233557518980268054) (lf 133606435250403) (lf 3539313) (lf 11437233557518980268054))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e234ac34f0711 0x9c42074697835a 0x1a6e13883888d33 0x175a34ec697095d) (w 0x185c2bc469f8c5a 0x1852351c5db0d43 0x185c2fb46a58c2e 0x18b42ba46a78c2a)) (q (w 0x1aae21384fc8d53 0x1ab62ae862b0a7d 0x18aa357c62d0c21 0x1a7c30846b18c5a) (w 0x1ad631685928d67 0x105435bc5570bb9 0x1aee099820e8d73 0x14fc358c6b10c21))) (q (q (w 0x1abc2c346bd8d56 0x1afe31685f28d5f 0x4440c6462b8c56 0x1b0e0a382428d83) (w 0x8fa354c6a90be5 0x18d429f46c583b2 0x1b1e13086388c6b 0x63a34ec4270d39)) (q (w 0x77400446c9829e 0x160630f85808d97 0x13da366c0bd01f5 0xabc1c746cf83e6) (w 0xa1409346d18552 0x1afc2eb46d38046 0x109c20984a70dab 0x12a236bc54108ce)))) (q (q (q (w 0x119c21385050d4e 0x10841c746d98a82 0x1b760f481de8db7 0x1b7e0bb81790a61) (w 0x1b8633283dd0ce1 0x188a371c4e109a1 0x17ec2d846e58aba 0x16ce2e985b28dcf)) (q (w 0x15542c5457d8afa 0x1bae31685c48dd3 0x16522acc5590b31 0x15642e646ed8c4e) (w 0x1bae37586228ab3 0x15bc13385510b51 0x18c6318853e8ddf 0x1bc61f283e304dd))) (q (q (w 0x18e2379c5570af5 0x1bde33086f58932 0x198437cc32504dd 0x1bf607080088df7) (w 0xfb433f86ff81ba 0x18b42c3470187d6 0x16f630b85bc8e07 0x17fa2dcc62d0b71)) (q (w 0x18ca382c4af0ab6 0x15ee29f857b0bf6 0x156c2bf47078322 0x1c2e2e181910e13) (w 0xdf4386c5bd0b5d 0xf84137470f8612 0x1c4e31386248e23 0x99a38ac07301f5))))) (q (q (q (q (w 0x15442b747178b46 0x1384289455181fa 0x1c6602182448adf 0xe3238dc0e301f5) (w 0x1b4004471d86a2 0x1c8606d80088e3f 0x1ac07d472381be 0x1982393c0df0e4b)) (q (w 0x98c31c471f8e3e 0x1bb637685888e53 0x133a395c203045e 0x18b42d5472d89c2) (w 0x171e31385c68e5f 0x1cce1da87318b76 0xfda39ac5410cdd 0x10e4378826f0656))) (q (q (w 0x144c28b873789d6 0x1cee270850e8e73 0x16fa39ec5450cdd 0x1d06209873f8d6e) (w 0x644350c6a10b15 0x185c2d747438402 0x1d1e16b83c28e8b 0x1d26345833b0d01)) (q (w 0x19943a5c33b0cd9 0x1d3e21384128e9b 0x198c06e83e90cc9 0x1982380c7010e3e) (w 0xe323a8c6630e1e 0x155c2fc47538692 0x1d5631685e28bf3 0x129c3abc6a70a09)))) (q (q (q (w 0x9440a782308eb3 0x89408082228eb7 0x89630b86048447 0x972316c62d0c01) (w 0xbd4170475d83de 0x1cc3afc3c70796 0x1d8e14680248ec3 0x16223b2c62d0be5)) (q (w 0x18023b3c6030c4e 0x130c372c5230dca 0x1da629c81c704a2 0x223b5c6110a09) (w 0x1d623b6c0bb016a 0x1d6629c8467084e 0x1dbe0f481ef0481 0x184e28f87130c25))) (q (q (w 0x53c0c986a103f5 0x59a3b8c53d038e 0x1dce120824502ee 0x1dd603680710e46) (w 0x15ac3bbc61f0a8d 0x5443bcc0fd0002 0x91c12041518292 0x1df631386028ef7)) (q (w 0x7f2316c62d0c21 0x1dfe29e84c30ece 0x1dd23c0c14f0325 0x1d9c101477583ae) (w 0x17623c1c53d0986 0x22ecc6030c4e 0x222a3c5490a8e 0x17d22a4c0b90166)))))) (q (q (q (q (q (w 0x1e40c946038e26 0x15542b18579019a 0x8042c3858b0aba 0x2b429e82170732) (w 0x80435785048ac7 0x1e1631385768d5f 0x38c1e347878b2a 0x1b0e12386c28f13)) (q (w 0x166a3c5c1110401 0x135c291455b8ab6 0x1e3608884148b37 0x64235ac6b50c45) (w 0x109c3b546a98d52 0x1e3e21385048ed7 0x14ba2d5c6bf0b55 0x1d5c25746bf89aa))) (q (q (w 0x1c461ef87108eaf 0x13ca3c8c6ff0795 0x119435f479386de 0xef412147958982) (w 0x1e6607283c68f2f 0x165c3cdc5fb0bd1 0x14d40fa852e8f3b 0x14bc0fa84f28f3f)) (q (w 0x71c11747a18a6a 0x1e960a784508f47 0x53c228879d0461 0x1ea631385e48f4f) (w 0x113a3d5c4d50a61 0xd6a3cec2310f3a 0x185c2f347ad86d6 0x130422686058c0a)))) (q (q (q (w 0x130430284528f5f 0x1ec62ad822c8c0b 0x9123c2c7850bc9 0x4440fd47b381c6) (w 0x1ede1b985348f6b 0xfda3dcc4d50a01 0x1cc31c47bb8652 0x1efe29c878e8f7b)) (q (w 0x9443e0c4670a49 0x1f0e29c83cd0dc2 0xf0c1e480970df9 0x1f1624886608dfb) (w 0x1aea3e3c66307da 0x4ac09380990126 0x1c0438f84950796 0x9bc193831900e6))) (q (q (w 0x198437e83d907b6 0x198c1f4866507da 0x19bc212850e8e03 0x17cc3e4c69d095e) (w 0x53c0c685750aba 0x1a5c1e1865706d6 0x9bc1fa83f301c6 0xc9407d866b0cce)) (q (w 0x125437b831b064e 0x7c18c848b0932 0x14f429c870100e2 0x19941f68661020e) (w 0x1f1c334866307d2 0xfb433083170e03 0x13dc26747cb8cc6 0x4041ad85170f9b))))) (q (q (q (q (w 0x49c049820b0412 0x1f2c24c80fb0256 0xaac15683dd0796 0xf6c13782810802) (w 0x8c37f83c907b2 0xfb433083e90cca 0x1c063e387010cc6 0x19ba3e5c4670ce1)) (q (w 0x14d433847cf842e 0x1144123825108ca 0x16542f287d18462 0x53c0c685770aa6) (w 0x126437b866b0d2e 0xefc07186570916 0x41c29e80fb019e 0xfa433283ed0cc2))) (q (q (w 0xaf43e386690cc6 0x4aa3e3c01f0e02 0x2cc3e9c499092a 0x1f1c37f800901f6) (w 0xfb4330870105ae 0xc5433183e90cca 0x1c0433183ed0cc2 0x1c400f80fa8e03)) (q (w 0x7c41b880a48f8f 0xe7c13740a58136 0x7c61c8838d04fe 0x2404b83130721) (w 0x2f418a80fb0092 0xaac14b43718e02 0x1f5e1c8838d0fab 0x2403a8351023e)))) (q (q (q (w 0x2f437f80fb008a 0x1c0433083eb0cca 0x9fc1c7437186e2 0xc341c747d98746) (w 0x9bc1b3836907ee 0x89a0f8c7d903e2 0x76410784cf03e6 0xd7420087c701d2)) (q (w 0x1400182cb059a 0x9bc1d281190246 0xe3c1c883670746 0xdc400f87010046) (w 0x1f6e1e080fa861b 0x19823eec3eb0cca 0x8c1c887dd061a 0x1c041b8801b003e))) (q (q (w 0xc6436886fa861b 0xd9c00d830d0602 0x1c04011838f0722 0xc0c20a4371803e) (w 0x15542f285db08a6 0x64c2bb85790aa6 0xc0e29e83fb029e 0xc8434b86a90d39)) (q (w 0xc0c33484870cd6 0x19bc336865700ca 0x3ec1d2834f01c6 0xdc433083eb0cca) (w 0xe3c1c886670c72 0x7c0118123023a 0x41c29e85390036 0x121423143718e02))))))) (q (q (q (q (q (q (w 0x121c369804301fe 0x1b6c00484030346 0xd441a7826f071e 0xf741b483db07e2) (w 0x1bfc07d86fd0796 0x1b4e1a783ca8d53 0x1f7637e83f10db5 0x199a3efc4670959)) (q (w 0x41c31c83030fba 0x1aa433480fb00b6 0x1bfc369866d017a 0xc341f5866506e2) (w 0xfc41c643038e02 0x9723f0c3c50d53 0x73c1ee812701fe 0x91412186fd0fba))) (q (q (w 0x10c03583030cae 0x3ec3f083510012 0xfac33280bd0dfe 0xc0e1b8830d0e02) (w 0x3ea186c6170bb5 0xc0c3308391062e 0x49a3eec701017a 0x1a8c20946bb8d76)) (q (w 0x1a5c213814f031a 0x124437b866b0cd2 0x1c8c32b848b0932 0xe94333866f0fba) (w 0xe441c682710516 0x19841b881070a7a 0x1a8e38080bd0606 0x53c0c687870469)))) (q (q (q (w 0x124433586690d2e 0x4cc10781bb0916 0x41c29e8639024e 0x1c8c32b80cf0cc2) (w 0x1c0405e830306e2 0x125418186610932 0x49a3eec3030cc2 0x2641078133092a)) (q (w 0x1f7407d871f00e6 0xdc438080bd0d46 0x1bea181c3030cc2 0x9ba1b8c661064e) (w 0xf6c1e146a387b6 0x1f7624c812a8df7 0xdc41cf83890516 0x1f8638083030602))) (q (q (w 0x1f8400f80230715 0xc043808371073e 0x7c01183908fc3 0x1f961b6826e8fc7) (w 0x1f723f3c3fb0829 0xc623f4c4950606 0x1fa43f5c01b0046 0xfc41e147e18fc2)) (q (w 0x1e4400f80230716 0x1f8433083eb0cca 0x1c438f47918e02 0x8c1c7471f8cc2) (w 0x19843e9801f0fc3 0xd141cf866507d6 0x1fa63c883030e02 0xdc424a87eb0fb9))))) (q (q (q (q (w 0x1f763f483030cc2 0x13409480ff00b1 0x1bfc035819f092e 0x1943a1419f87b6) (w 0x19bc33582170d2e 0xaec0538515065a 0x4dc09a838f09ea 0x49414281010266)) (q (w 0xe8c0cf86390256 0x241ed83dd04de 0x191c083853d0dfa 0xd3c1a887e90606) (w 0x1e443ee83eb0cca 0x14cc33841358e02 0x8bc26a84d7048e 0x154c30885950a02))) (q (q (w 0x7ec2c385890aba 0x33c0718657038e 0x9bc10b83db0792 0xe4c1d283a30cde) (w 0x191c083853d0a72 0xd3c33687e90606 0x1e443ee83eb0cca 0x7c011838f0e02)) (q (w 0xf1a09ac701026a 0x143c337419f8d52 0x1b5a2c4c4d509ae 0x19bc1fb86e10642) (w 0xfac334866b0a2e 0xab4249848d0266 0x4a433082ab0552 0xc4c33382970256)))) (q (q (q (w 0x4d418181070842 0xf1a095c02304e2 0x2d41c846a985ea 0x1b5e095870106a2) (w 0xfac3a1c7d30cc1 0x2418186d70cca 0x1e4609a80450daf 0x1dc23e9c0dd01f5)) (q (w 0x9143378657042e 0x40409981e10a2e 0x41c31c812500ca 0x12c00383030c8e) (w 0x1b5c16d86690092 0xe241a7866d026a 0x1c041f586650256 0x19c426b8782824b))) (q (q (w 0x195c12b8537038e 0x145c122866f09e6 0x404099848103c2 0x199c09483fb01fe) (w 0xac41968125092e 0xeec1a7866d07ee 0x19a407d80a70712 0xfac33283a305b6)) (q (w 0x1c0958647020e 0x12c13582690092 0xc0c3c881350dae 0x49618187430e02) (w 0xe220dcc1030371 0xb4c1378345073e 0x4ac38083eb0cca 0x1d0c09a86d7024a)))))) (q (q (q (q (q (w 0x112425441258606 0x17dc224c18d0822 0x15742aa85750bae 0x1efc30886150a6f) (w 0x19bc10b84270d2e 0x19ac3348393074a 0x122c248838f0cce 0xc0424a86f70932)) (q (w 0x1c04083853d0a72 0x7c09583030c8e 0x1f6c3f1412b824a 0xfac332801f0036) (w 0x4d4092812b0cc2 0x178c3e841258e02 0x9ba095c53d0b26 0xfda09ac36f056e))) (q (q (w 0x1bfc0128135061e 0x8c412385330626 0x17a41df85570b2e 0xbdc22882e105c6) (w 0xaf4092853d08ca 0xc0e3348049019e 0x124179830f05c1 0x4d401286fe8daf)) (q (w 0x4d6024812505c6 0xfa404b83910cc5 0x14ba380c66501d2 0xefc36b83f7026a) (w 0x198c1f686610596 0x12438083c10722 0x12418982e0826b 0x5ec25b866a8daf)))) (q (q (q (w 0x95c33386ab084a 0xe4c337861109fa 0x157426a81f50522 0x14d437f83f7074a) (w 0xfb4331812b0a5e 0xbcc189866105ca 0xc0c09a86d705ea 0x33c15e85390cd2)) (q (w 0x199209ac6570092 0xb34168866107d6 0xe7c1d1826e859b 0xf04331838d0607) (w 0x12433082df07da 0xfa40f886628daf 0xb3436b82d50cca 0x12424c82e083e3))) (q (q (w 0x5ec12b46d783e2 0x14bc29a81f5034a 0x18e436b82f505ee 0x49409a8147029e) (w 0x4d632b81f10cd2 0x85410b82110c8d 0x1d6619087588e87 0x14140c9840908a5)) (q (w 0x155c30885770bd2 0x16542cb855d0aa6 0x1940a782310256 0x1d64335848d0c72) (w 0xe4c33786670e86 0xfdc1c883a50522 0xfb41e086630dfe 0x14f429c866105ca))))) (q (q (q (q (w 0x12406782bd024a 0xbd412881f10cd2 0xc4c380475985e6 0x195c02487590596) (w 0x19aa189c1350ce2 0x114423387018916 0x8c42cb85570bd2 0xb8436b8639029e)) (q (w 0x4d433882510626 0x12406782bd0a7a 0x4d632b81f10cd2 0xb92189c28d0721) (w 0x14da36bc04901c6 0x191c30886150222 0x84421387bf0d2e 0x122c09f86670cd6))) (q (q (w 0x1d0c24a86f70932 0xe943b1866f005e 0x198c1fb87230726 0xfa413482f505e6) (w 0xc04071866505c6 0x7c433481350dae 0x124092853d0a72 0xbcc154826e826b)) (q (w 0x3ea0f8c3f7071e 0x1a840c64135826a 0x14f410b85630402 0xeac1374537815a) (w 0x4d2350c3670ac7 0x44429b4315862a 0xc8434b87568a6f 0x1224211866b084a)))) (q (q (q (w 0x89a36bc1250a72 0x84412e875781fe 0x7ac3c981e10a5e 0x53c32b82450486) (w 0x14bc3384759828e 0x1d6430284d509ae 0x1d0c36b866707f6 0x1bc33484050c72)) (q (w 0x2417b82cd0cde 0xe4c18183a50cda 0xd3c1e083510776 0x4941c8838f0662) (w 0x199409a8045057a 0x19841f6866307d6 0x1aa418142cd862a 0x1bfc0048351071a))) (q (q (w 0x4d402282cd003a 0xfb433183eb0cca 0x9209ac3150cc2 0xf2415986fd01ea) (w 0x494181826f07ee 0x18b426242cd826a 0x19c40e384d70a02 0x1e4c10885330c8e)) (q (w 0x3fc080813f04ae 0x943a18657005e 0x14e41e486fd01c6 0xe4c3368135024a) (w 0xc5613483310cde 0x181609a80f50791 0xc52316c14f0cad 0xb341c783a50c0a)))))))) (q (q (q (q (q (q (q (w 0x100a166c34f068a 0x19a418ac463091e 0x4d416683c28c0b 0x19bc29b8646859b) (w 0x4fc0a185150422 0xc9c1b8802f06d6 0x195c18c814f07ea 0x19a40718071004a)) (q (w 0x12441e486fd0cce 0x19841e184950dee 0x494166866307da 0xc0c1c74143826a) (w 0x145618c8325059b 0x109c3df86b30821 0xfec33782170222 0x19a41c983a50c8e))) (q (q (w 0x12441fb82130cd6 0x19b424a86670916 0x2641a4835306e2 0x1cc31c871f024a) (w 0x4d41f486630a2a 0x50c33283eb0cc2 0x19941f486630722 0x1a5c36c41438286)) (q (w 0xf9433786710e86 0x19a41c98303074a 0x122c248838f0cd6 0x198424a86670932) (w 0xb321a4c143024a 0xd241f5866507b6 0x9f40a842cd8286 0x113c20a842b09ba)))) (q (q (q (w 0x17942ed84a90a3e 0x154c2aa85f30c46 0x15d42bb85790aba 0x191c1fd81110322) (w 0x2641aa82130cda 0x19a41e584670d2e 0x20406e86670cd6 0x1c7c24a848b0922)) (q (w 0xc6424c805b0f7a 0x199437083d906e2 0x198c1f683e90cc2 0x14e40a183cd059a) (w 0x20609a81250a7a 0x143c28b81f309e9 0x26402180088287 0x3ec1208243003a))) (q (q (w 0x94432b80e30796 0xfb438f42cd848e 0xd3c1aa80fb0cc6 0xfb43304349877a) (w 0xe3437f86630506 0x20415581350796 0x195c38c80088a2b 0x191c33181c706a2)) (q (w 0x180426281bb0426 0x148c1f686230aba 0x7418b85890cc2 0xef41a480fb0cda) (w 0xab416685150662 0xf641ed826f0556 0x49429c83cd0dc2 0xb363328081026a))))) (q (q (q (q (w 0x12a40c68409089d 0x17cc2bb85e90693 0x165c2ae85530aae 0x119c11885930b2a) (w 0x53c29e853904a2 0x11f40f582568a2b 0x13842978533099e 0x100434b85150ce2)) (q (w 0x1244333866b0cd2 0xa3c32b84990916 0x38c33086f7075a 0x198c1ad83ed0dfa) (w 0xaac1b3838104de 0xfdc1e180cf012e 0x20409a82cd0792 0x4d41e1428f8cca))) (q (q (w 0x14de1ec86a2859b 0xfac33083170101 0x103c22384a88b27 0x15542eb812b0bee) (w 0x53c30886150aba 0x195c21387bf0d2e 0x33c391866b0cd2 0x164c07d848b0922)) (q (w 0xe4c1d2866f0e86 0x9c4092853907ee 0x126431c8081051a 0xfac33084950cce) (w 0x4ae14783e90cc6 0xa3c1f583170cc1 0x1a5c28a45938102 0x19ac33486570a2b)))) (q (q (q (w 0x122c24880cf0e46 0x1bc4338859301f6 0xa3431c86670256 0x198c24c84950fb2) (w 0xa3c1f583e90cc2 0xe64280412b8102 0x18e22c9c4d7051f 0x3fc0da45158a2a)) (q (w 0x14e43e441b5836e 0x10940a241b78d2e 0x4ac18880808bcb 0x14f43ce46158cc2) (w 0x130421285888d47 0x15742eb8601081e 0x6940d384ad0be6 0x94423386a3028e))) (q (q (w 0x1a8e1fd81250a72 0x95c0bd81770349 0x19c4297853503ea 0x494334849b0d46) (w 0x1a8e33586670cae 0x6de2ae85f3036d 0x63c29a857509ea 0x594032810302ee)) (q (w 0x118c31c8697028e 0xcac33586a30926 0x19b4201826f05f2 0xcc41a78381068a) (w 0x741488667059a 0x33c07086ff01c6 0xc6c13881350a7a 0xc04040812b0552)))))) (q (q (q (q (q (w 0xfb433183eb0cca 0xfac33283c90c2a 0x4ac1f981350c2a 0xeec38f83188103) (w 0xc9c13f83890126 0xf6413780810602 0x912095c3db0606 0x1dfc09ac6570376)) (q (w 0x59604080a70ed2 0x199c166c3fb0cd1 0x1a8e07b80808c2b 0x71c12886e50989) (w 0x122433546b38a72 0xfec23386670daf 0x91c12181630cd2 0x1b6629c85230a3e))) (q (q (w 0x63c33381ad0dad 0x19a431c83fb00ca 0x9140a3816302be 0x15d430084c50376) (w 0x195c36c86230aba 0x6da36bc53d0d66 0x7f433485870926 0x19ac10a83fb0642)) (q (w 0x10d421c85130cce 0x135c2c484bb0cde 0x29c29e86d709aa 0x1bb40fe41b78102) (w 0x51c0e38251045a 0x164120804d0cae 0x88408181ef03d2 0x19bc289843f042a)))) (q (q (q (w 0x14f426a84d70b12 0x12ee3238081014e 0x7a410b85130cdd 0x6ec0f0877f03da) (w 0x188c29182470482 0x130432b86010aba 0x14e40db84bb0d66 0x19b43238081014e)) (q (w 0xcc41dd834f0d46 0x9bc1d786e1079a 0x2d41ed830307b2 0x19843b680e1017a) (w 0x592095c0810256 0xf2c02582db059a 0x16240a1866f042e 0xebc37083cd0cda))) (q (q (w 0x59607083dd07b2 0x145c12e80ff0441 0x7b40ef84f70486 0xb6c20084d3099a) (w 0x199c0b286d30096 0x4ac1c482ad050a 0x1db405a864701c2 0xf6c1378303017a)) (q (w 0x4ae04083d907ba 0xf0c1e380490ed9 0x5960958081069e 0xf1a0dbc76d0101) (w 0x1241e142cd8256 0x6de09581b7059a 0x119c26087650959 0x882166c5390b12))))) (q (q (q (q (w 0x145c27684bb8272 0x109c232866f0a5e 0x69c29c84af095a 0x18043ca844c8d47) (w 0x1a8c2f9855d0bc6 0x6940d382cd0ce2 0x19ac18d81250936 0x108c334866707f6)) (q (w 0xfdc09282b1065a 0xb6c1378405017a 0xb5c169804b008a 0x4ac07083c9057a) (w 0xe1c19881650cda 0x6dc1a280810706 0x17ca095c0810eda 0x59625482010e06))) (q (q (w 0x6de21284d50a1d 0x17cc31184a90a3e 0x109428b42cd8a72 0x175c1008413042a) (w 0x14f4166855d0b0e 0x85c21381648baf 0x1a5c23385d70cde 0x1244088866b0cd2)) (q (w 0x19c437b84990916 0xa2c13f86670de2 0x29c29e853904e2 0xfdc1e680bd0c8e) (w 0x19941f586610102 0x177422441658256 0x15542ab85f30af2 0x161c2c5858d0aba)))) (q (q (q (w 0x14e410b84270402 0x882224c1110a7a 0x133c21f855583d2 0x19bc270850f0a26) (w 0x199c33586970892 0xf9c13786690802 0x125424c848b06ba 0xda417a82d90dee)) (q (w 0xfdc0b283890632 0x1c7c3b68661014e 0x2f432380b507d6 0x596040812b0cca) (w 0xe1418182cf0631 0x1c7c3b6866102ca 0x4ac33280b507d6 0x50422041658102))) (q (q (w 0x19bc167c50f0a26 0x6b433386690892 0xdac37b84950922 0x2f432380a70712) (w 0xdc41cf83270102 0x19840b283290cd6 0xc44095866507d6 0x19941f5866102ca)) (q (w 0x3cc040412b8256 0x51c0a7813482cb 0x15d42c3818d0406 0x112433782cd0aba) (w 0xfc408884670d2e 0x126424586670cd6 0x29c29e86f7092a 0x152432382d50cd2))))))) (q (q (q (q (q (q (w 0x19941f6866105ae 0x1b841e681650102 0x4d6095866307d2 0xf1a166c79b08a1) (w 0xfa43328165026a 0x19ba09ac12b0cc6 0x19ac35086970892 0x126424583f70cce)) (q (w 0x29c18786f7092a 0x191c16a86690596 0xfb433082d70a92 0x199409a83bb0102) (w 0x4d6095866307d2 0x199437080f30791 0x19ac28a866882cb 0x122c24886570cce))) (q (q (w 0x33c07184950932 0x59433286610792 0x198c1f683e9026a 0xd2216ac0810256) (w 0x154c2ba85e30bea 0x53c31186250aba 0x18e429e85390f86 0xfb433083e90932)) (q (w 0x1d7216cc12b0cc6 0x914120820d02b6 0x30416c865703b2 0x19ac33484670d2e) (w 0x122c24880090cce 0x1c7c18c80210502 0x49404983bd06b6 0x9bc04081650a32)))) (q (q (q (w 0xf641b8849907b6 0x19841f4866505aa 0x4d4095866307da 0x3e40108318824b) (w 0x4941e540f98dfe 0xb541ec837101f2 0x19941f686610102 0x4d4095866307d2)) (q (w 0x3e619386f88103 0x49a092c7050afd 0x1aec109412b8266 0x15743118524826b) (w 0x43bb85a282cb 0x124c20042d584ce 0x13da188c49705b3 0x9ba1a4c52b03ea))) (q (q (w 0x76410943d9865a 0x14560ec82448893 0x14d229cc6ef01f9 0xdbc2974553848e) (w 0xcac258826f0aaf 0x15d6270852e8abb 0x9722bfc43f0a1d 0x3022c3c52b03ea)) (q (w 0xf2c369858b8126 0x175e15582948b47 0xf222eec1330209 0x13322f1c3e105a2) (w 0xf74299460186e6 0x10fc1d3850e8d43 0x143c0a085128d47 0xe44155838c8d67))))) (q (q (q (q (w 0x1aa635483ca8daf 0x140236cc1d909a5 0x135c358c53f0d62 0x1bb62e3862e8dcb) (w 0xb52377c53f0766 0xe3237cc2bf058e 0x12417046fd874a 0x13ca382c3c70786)) (q (w 0x120a3acc1ed0992 0x38c120475d85f6 0x114c11584c68ec7 0xecc0b285c48457) (w 0x1716233844c82cb 0xcce19e833305a9 0xf6219ec3a90ac5 0x17ec2e5432b8656))) (q (q (w 0x114c1d983d98bd2 0x8fa2f4c2c50ac7 0xe423b4c1ed03ea 0x174c30447718516) (w 0x133a3bbc5cd0982 0x58c28a477f83b2 0x1e4609881268f07 0x18ba3cac62f0a7d)) (q (w 0x189629f86250c4e 0x16a4133462f8a3e 0x1e7618d83f68b53 0x103a3dec06d01f5) (w 0x174c2e046d58daa 0x1efe19783f68b83 0x14fc11a855b0c6d 0x16462d085908f87)))) (q (q (q (w 0x1f2629f81fd0c6e 0x1f461c480210719 0x17ec319c6330a7d 0x1f4414b83888bf7) (w 0x1f7610f85168fb7 0xfda3f4c3a5059d 0x7c09347ed874a 0x1fc6106820f0fdf)) (q (w 0x83410781010fdd 0xbec17c83f68fdf 0x1fd619084a68fe7 0x103a315c62b0a7d) (w 0x24c10747f7884e 0x16962d282668ff3 0x1e523fdc425094d 0x8c42cac5950c4e))) (q (q (w 0x1ff60fa82408c4f 0x143a3ffc4330a1d 0x142c107480186d6 0x1bee16886fa9007) (w 0x147a402c1370881 0x169c133480789aa 0x134c0f684f684cf 0xe943ed45a7899a)) (q (w 0x17362e985cc9013 0xcba405c0e70795 0xf8c297480d84da 0x20461cf87da901f) (w 0x176a2cac595045d 0x139c40745db8e8a 0x16c62fd85b08e8b 0x17ee29f86ed0769)))))) (q (q (q (q (q (w 0x1bc429746ed81b2 0x205613c83049027 0x3ea40bc28b0711 0x464109481980ea) (w 0xd261b983489037 0x1caa355c5450d55 0xfbc2ae472b84be 0x1576040875087df)) (q (w 0x22a6c54d0001 0x152c000454f8a9e 0x2262b080888003 0x3f22a5c56b01f9) (w 0x16140f340fd8ada 0x9962ce826483cf 0x79a29fc6370a7d 0x174c2b341e78c2e))) (q (q (w 0x157e2d0855e8ac3 0x15a22b2c5a10ac9 0x168404445678b42 0x99630f82648113) (w 0x1692000c6210001 0x17442a645698c1e 0x99e2e882668a9b 0x153a2b5c59f0b05)) (q (w 0xdac3ac454f8b3e 0x160e130875a8adb 0xfba2c2c5450d39 0x1cc3ba43ef865a) (w 0x167e17a83f68b3b 0x143a2d0c2c51029 0x171c2d645a58966 0x174e20084cc8ba3)))) (q (q (q (w 0xa5a307c6b50a41 0x2642674617803a 0x188600d82128c3f 0x187e266861f06b1) (w 0x1e5231bc0d90769 0xb14377469d8b8e 0x10b421785388d6b 0x83405c87908ddf)) (q (w 0x11c0b34751841e 0x1404981348eb3 0x1dd60bb825c8eb7 0x1e4600380970ee5) (w 0xf2240ac62b0959 0x207e071881d85a6 0xc2a410c6a50a09 0xda430048238e1a))) (q (q (w 0x133c1b584d28c03 0x209e39883b8904b 0x1202414c489065d 0x20b6299882b8306) (w 0x1bac1db482f901e 0xf4c06c85250dd7 0x138c3ff483184a2 0x20d631584a69067)) (q (w 0xc1a41bc09306b1 0x10c0b345b18b62 0x12b430185209073 0x20f619884d09077) (w 0x205241fc69d076d 0xcc41e3481588ce 0x7643b94841819e 0xd3c17983c29087))))) (q (q (q (q (w 0xe42422c3db0fda 0xea441948478522 0x130411285ae9067 0x18c13d83089093) (w 0x21362e883b29097 0x213e1da873106f5 0x214630485cd0769 0x90c11f80db03c1)) (q (w 0xecc2e685fc90a7 0xb140b245fd894e 0x17342ef485588ce 0xb1413c840f0766) (w 0x1304223851e90af 0xc2a42cc7130766 0x16ac182485b8dce 0x99c2f0485d894e))) (q (q (w 0x217e24487da8bc3 0xde4226879b0b7d 0xcec162827907f6 0x218e07183c890c3) (w 0x2002432c4870e09 0x21a638288678966 0x13ac416c82d0a5d 0x21b6198838c90d7)) (q (w 0x9023adc0990eb5 0x1722437c0cf0376 0x1ddc1d94871844a 0x21ce00e83908eef) (w 0xecc13883310711 0x21de244840090eb 0x155a2f8c5510be1 0x147a2abc7a106da)))) (q (q (q (w 0x119c28f48798e26 0xe24049835c90f7 0xd1c266487d871e 0x13a4267487f89ce) (w 0xbbc175830489d3 0xd4006854e85d7 0xd0c2db8309060a 0x361bc837d0106)) (q (w 0x20e02282f705c1 0xe3a177c0bf108d 0x121c200434384e2 0x211e26685b78912) (w 0x21ea440c2850711 0xb6c1e4488389ae 0x91412a8166910b 0x13dc36787ee910f))) (q (q (w 0x2226148838e8fdf 0x90c445c1eb03c1 0x7f2447c245111b 0x25c1ad48918376) (w 0xb4437d88938792 0xde244ac26d07b6 0x2643c8489784f2 0x21f244cc35b0f23)) (q (w 0x21f244dc26b0552 0x131244ec26b050a 0x11dc3d0489f8662 0x228e17083c89143) (w 0x1c141ad8007012e 0x229e0ec820c914b 0x2222454c3210b09 0xa1c1c748ab8176))))))))) (q (q (q (q (q (q (q (q (w 0x10c62f08430915b 0x14ba2f0c5ab0959 0x7a40f148af88ee 0x48c458c2130422) (w 0xe4c28948b38172 0x9ba45bc215116b 0x22221d0c3a70742 0xdcc0a148b9817e)) (q (w 0x9ac21c81429177 0x224e44983c2917b 0x22fe23a82550a69 0x230627682530a65) (w 0x230e31882250981 0x2dc462c1d70425 0x232610e8512918f 0x1f72465c1f509e9))) (q (q (w 0x40427a48cd886e 0xcec44b48cf8882 0x23461e782d4912f 0x2322401c803099d) (w 0x57411f48c989ca 0xd5426948d383b2 0x235e388857491ab 0xf0a46cc1830a65)) (q (w 0x15d246dc2fb05ee 0x236c1d048dd87c2 0x76412048df869e 0xe8446f88dc91c3) (w 0x237e23c853091bb 0x238e13784770ae9 0x224a472c1d90fe1 0x13ac16748e78596)))) (q (q (q (w 0x21ac13748e984d6 0x9bc23987a090d7 0x9ac13f887c91d7 0x10bc086841091db) (w 0x10be17a87e4821b 0xe32403c467100d 0xe32477c353016e 0x100430f48f186a6)) (q (w 0x23d6200860091e7 0x143a47bc1dd0489 0xd341e348f9886a 0x54e0a98452869b) (w 0x205a47dc36706b9 0xa2e145838f0126 0x228240bc5c10c11 0xbe441548a184da))) (q (q (w 0x120217cc5330a5e 0xcec1bd482b84da 0x23fe19d837891fb 0x1daa480c427095d) (w 0x1cc41bf476b8d5a 0x156411849038766 0x239e1ed88e68ab3 0xcf41d283db1125)) (q (w 0x23ae37888ea920b 0x1682483c4ed0a25 0x17aa484c2c5109a 0x1644100490b8b66) (w 0x243e192833c921b 0x1442488c36f09e9 0x2cc0f1491383ea 0x20ea48ac20d0422))))) (q (q (q (q (w 0xa341c7483b8a76 0x24661cc8654922f 0xf2a48dc1630489 0x7ac122491d81c6) (w 0xd9c266491f8486 0xd9c1ac436f86de 0x248e0f585329243 0x1cce47f833b0e65)) (q (w 0x24961e480970785 0x225a41bc367106d 0x225a411c2791046 0xde2413c33b104e) (w 0x2082398c3b90e62 0x16840064821884e 0x249e2dc872f07da 0x24a60bd817f0a69))) (q (q (w 0x24ae0ea84e5099d 0x24b61218095047d 0xba497c0070181 0x1c441e34931827e) (w 0x22ee45d850e8e23 0x233e0a188cf059d 0x85426087670401 0x1d9e287851709aa)) (q (w 0x642499c709031d 0x2d43e94125824a 0x24d60f5825c8fa7 0x82c122493782f6) (w 0x24ee47d838e9273 0x77a49ec0910011 0x24fe26984cd03da 0x1f5a4a0c46d0a41)))) (q (q (q (w 0x69c0d2494386a2 0x25161908107095e 0x134a4a3c34f09a5 0x25261a784cd03da) (w 0xd3c4a481df09a5 0x25360af888e9297 0xe3a4a7c7870461 0x2546146831306ce)) (q (w 0x8b2242c2fb0909 0x1e1422849538f0e 0x255613884148f0b 0x83a4abc28504dd) (w 0x49c080813303c6 0x42c3bc49599162 0x71c262410b8226 0x257615e831892b7))) (q (q (w 0x13124afc3930a1d 0x258e0e389618efa 0x7ea0c6c7090319 0xab41c74965838e) (w 0x7bc1104967856a 0x232a4b4c5130d66 0x743ea48cb8a56 0x118a3eac391071a)) (q (w 0x25ae16883c905f6 0xd0a4a9c9530325 0x24c07d43438726 0x1384266496d81ba) (w 0x24be001892e92df 0x1002443c8870481 0xda41e44971892a 0x25d6405897386b6)))))) (q (q (q (q (q (w 0x24f24bbc54901f5 0x25e6108820d0172 0x97c0de824b0459 0x92e23e8534837b) (w 0x25ee0a783fb089d 0x4524bec2ad0531 0xa62000c0010ae2 0x1443bc41158556)) (q (w 0x13843bf404f809e 0x118c11b81de80a3 0x14bc29882f503d6 0x8dc231457188e6) (w 0x118e29785310776 0xf223cbc52d0f2d 0x11643cb85330472 0x144436e846308ae))) (q (q (w 0x9bc1d082b50c3e 0x133c26680990ae2 0x14c222bc36f09c2 0x7a4082847504aa) (w 0x115c28986b30dba 0x138426784cd0132 0x116613c830888af 0x64a231c321095d)) (q (w 0xf6c1e445718af6 0x1ca639486468af7 0x22383c1110e0d 0xb442bd479781be) (w 0x15ee3da863885a3 0x144a3dac543094d 0x25fe26786b30aaa 0x19ec34482790615)))) (q (q (q (w 0x260e07182429303 0x15ca3d8c7b10a7d 0x4a20aac1550a9a 0xc1a094c1a5092e) (w 0x37c12145738ba2 0xef41b4835c930b 0x1f7c2d58306930f 0x13ca4c4c321058a)) (q (w 0x262e29a853106e6 0x14ec16286eb0f81 0x14ec4c446eb8a7a 0x209436749898a7a) (w 0x1bc00446cf899e 0xf4c428498d80d6 0x38c3368665098a 0x2146067853d0892))) (q (q (w 0x18e439182610cad 0x195a4c7c11f0246 0x191c090825f0e46 0x195a090c98f0e52) (w 0x9e4331498f8d8e 0x7bc11f49918cce 0x265635c85ca9327 0x13ca4cbc36906b1)) (q (w 0x10c07d47b78f6e 0x236646c852e9333 0x1e424cdc0950425 0x264a4cec24502ba) (w 0x4cc0d2499383d2 0x1edc278499f8272 0x1ede1d2822689e3 0x84c08f8499052d))))) (q (q (q (q (w 0xe441c682ab012a 0x268605e8009012e 0x84c4d084210269 0x2404b8391012a) (w 0x47c03a4421817a 0x4d24d1c7d51343 0x133a4d2c0bd0242 0xb1441849a78622)) (q (w 0x26a60f989a69063 0x1cec1f349ab8f6e 0x26a411349ad8fda 0xaa44b3835d135a) (w 0xe3c14b826904d6 0x47c3eb8133000e 0x38405e8205134a 0x26ac1ae49a98842))) (q (q (w 0x1c3eb89a906ce 0x4cc05e842101c2 0x126410289a5023e 0x1f5a4d2c205134a) (w 0x259c28749a98932 0x26ae11387b70fd2 0x123424c87d70992 0x7a44c7899f092e)) (q (w 0x11c4d282131162 0x2f421080070082 0x2640d182128083 0x1cc05e84970faa) (w 0x1b3403580090d9a 0x84a020c98f0082 0x263c113811d03d2 0x69424981688843)))) (q (q (q (w 0x4e4099898f00de 0x10824d2c00301fe 0x26b602089a5017a 0x26be1c6850b0999) (w 0xc444d7834f01d1 0x47403788b101f6 0xc00289ad131e 0x191a020c0bd0082)) (q (w 0x26b632b825f84be 0xc124d4c4971351 0x1044d649b1858a 0x7a40f7823c935b) (w 0x24ea11ec99f0442 0xe324d9c7e30046 0x1bc07d40a5814a 0x1d843e949b58176))) (q (q (w 0x38c4da800906a2 0x3ea3b0c16102be 0x26d400480b50342 0x21723e9c9ad02be) (w 0x19ac162832108ce 0x14f429d86650ce2 0x216e42d85ca90bb 0xc124dbc3b304e2)) (q (w 0xee419085cb0dce 0x26ee08e82129373 0x26e633582c51371 0x123437b833104e2) (w 0xe941c6838f0cca 0x1c844dd82230cd2 0x5840af81870a7a 0x8ec07980cf0ec2))))))) (q (q (q (q (q (q (w 0x24c2390c9ad0fa6 0xe3c01287d3856e 0x1ac366823c9263 0x264c110423d81be) (w 0x26b4390898d133e 0x1104400835c937b 0x125c2468287071a 0x76449887b7044e)) (q (w 0x4744c9899f01c6 0x2403789b51376 0x1c8411e89bd017a 0x3d41214801935a) (w 0x144d188c4937b 0x268c1d282229347 0x1cc390823d071a 0x2d44d680db01f6))) (q (q (w 0x26412242239002 0x200406d8223047b 0xe3a111c9ad0e42 0x36c0048023074a) (w 0x264c122822701be 0x2f44d68133040a 0xfda390c2230e52 0x2403682971052)) (q (w 0xd9c1b4838f003a 0x11241ae826b04da 0x26b411c80fb118a 0x88c39480bd0426) (w 0xf2404187a09003 0x9741ee8495091e 0x50a041c22701fe 0x4141c782550836)))) (q (q (q (w 0x1124041821f074a 0x1ca4109823903d2 0xc5c15686168107 0x4141c782550286) (w 0x7a4224821f074a 0xc0a30bc7290426 0x1e840f8882985ee 0x3fc12e83dd0792)) (q (w 0x11240418617044e 0x1ca4109823903d2 0x8e407d8801068a 0x1ca44d680bd0426) (w 0x178418540838446 0x19ac16281ad0642 0x1994334871f0c72 0x123c12e87a108ca))) (q (q (w 0xfc43db848901fe 0x202c14b839f074a 0x74004804500da 0xe341c882710556) (w 0x8e407d805b0106 0x2314224853d0a76 0x2f410981e9135a 0x26f4041c2230e52)) (q (w 0x16220f8c9ad0e42 0x19c419788510966 0xdac336853307ee 0x261c1ae838104da) (w 0x84c07181bb0662 0x37c0048287051a 0x1ca405e8449118a 0xf4c30985008b13))))) (q (q (q (q (w 0x19b4337867109ae 0x22a22f0c53b0cca 0x12dc30c866b0bf2 0x178426b84650a02) (w 0x19b4333866f0ce2 0x14cc09c81410cc2 0xfd41f887b70f26 0x16241c688090726)) (q (w 0x24c414682870522 0x1b3406f80e30012 0x112410a853b03e2 0x84c0f489ad118a) (w 0x20c1118729017a 0x121c33540838e42 0x10c00e800883e3 0x243f18212851b))) (q (q (w 0xa3436680df0476 0x2922c4c0bd0722 0x2f42c480db03ae 0x16263b78104814b) (w 0x4cc39481d7133a 0x29405e80db118a 0x26b411187290106 0x59c16883028bc3)) (q (w 0xd740f487b701fe 0x6c1b384490426 0x10c1468009071e 0x20c05280bd01f6) (w 0x17844d682230e52 0x59c22f84ce851b 0x184e113810303e6 0x200c082815d0801)))) (q (q (q (w 0xd9c1ae8613043a 0x48c0998023071e 0x38c11d80090426 0x2942f0828d01be) (w 0x26b439480bd0106 0x24f407d40838446 0x88e49e8818814b 0xa3629e884d0615)) (q (w 0x17861c4841d0fb5 0x14c2309c53d109d 0x194387461789c2 0x1c3e29e82790642) (w 0x1c8629e885b076d 0xafe16382bf0665 0x8fa163c2fb0901 0x68412242fb84a6))) (q (q (w 0x200e26a883c9003 0x1994336833b1211 0xf9a405c53d0cc6 0x14ca426c26904d6) (w 0x2012163c531058e 0x213e2888513056a 0xc12428c4270951 0x12da42dc3790e1a)) (q (w 0xb142d848a98872 0x122422145b187d6 0x8942634931896e 0x268e19583f6933b) (w 0x103a4d6c2c5076d 0x1414b49bd8bb6 0x20d24dfc35d10fa 0x113a41ac54308ce)))))) (q (q (q (q (q (w 0x15f40c849c1829e 0x16062c0854a9387 0x96a4e2c43504dd 0x18ca12cc2590206) (w 0x20fa12dc3fb0d72 0x9235cc26101b2 0x20fe03780b9023a 0x7b4264809903c5)) (q (w 0x9443758668938f 0x124c37b866b07a6 0x33c24686650ce2 0x78c07d80e109c2) (w 0x984114898d0012 0x68c07d46eb83da 0x84408e86eb012a 0x94441d49c9841e))) (q (q (w 0x69c338832108ce 0x138433586690dee 0x78c2468493034a 0x135413082290416) (w 0x2e4059800902b2 0x268c15888049397 0x9e437b480587ee 0x148c311869f0826)) (q (w 0x944402c805079a 0x14ec27084e30ce2 0x41c21284d504c2 0x202c33449cd8cce) (w 0x19ac24986f70642 0xdcc27a873907ba 0x123422049cf8a26 0xf344e749d18562)))) (q (q (q (w 0x199c4e689d107ee 0x4144e5820d023e 0x145c4e480f704c2 0x199a4e4c6630a26) (w 0x944083811f100a 0x7b42778671041a 0x98429d89c909da 0x109428984d50cc6)) (q (w 0xf2c42e44ef8a2e 0x69427082790096 0x271c0f186690dee 0x199c05980f701e6) (w 0x84410689790926 0x45c466843b027a 0x145c21284ef0202 0x198c13082290a26))) (q (q (w 0x12bc1fd86d4827b 0x69c13c83210cda 0x69433486f7134e 0x12340ac84930cd6) (w 0x2cc05c82070012 0x109410f821d020a 0xd642e941598a12 0x20fc00480e10926)) (q (w 0x110413582ad0572 0x3ec04a848d1162 0x87c33181590426 0x131a0acc6670a12) (w 0xfec19d840f0bb2 0x124c3af86690cca 0x264336866104f2 0x3d410981bb03b6))))) (q (q (q (q (w 0x1ac4c6807301ee 0x14ec114866702b2 0x109409e866304c2 0x9ac4064159892e) (w 0x22ec0a183f709df 0xcec42485a08ba7 0x22922ecc3fb0a7a 0x1b561f9889305e6)) (q (w 0x199436a86e107ed 0x174c28c84eb0bb2 0x123437b866b0642 0x19b424986690932) (w 0x125c33384d504c2 0x79a2ecc6630a1e 0x151c2a881c1013e 0x17c16087170b52))) (q (q (w 0x1cbc18483051096 0x14840d886230c52 0x9e419084671076 0x123437b86690cd6) (w 0x98429e853b0926 0x1764270867104a2 0x143c26a84970cce 0x5b410a866302b2)) (q (w 0x4f410f821d020a 0x56619884d2813f 0x198c29e880b1212 0x1cb433641c18cca) (w 0xee4338833b03cf 0x16b40e085c707a6 0x1bfc33282c50b42 0x19ac07d8321019e)))) (q (q (q (w 0x123437b81a30cd2 0x47433383110926 0x27c08f8209040a 0xe541cb866f027a) (w 0x14f41c986630732 0x19a204fc25f04c2 0x124c24686f71372 0x3840678665027b)) (q (w 0x4744c680090d9a 0x84413883310132 0x1041c7838d041e 0x8a41c9809f017a) (w 0x10612f82610a7a 0xf1204fc1ed0419 0x1f6a0e0c3db05a6 0x263a104c389055a))) (q (q (w 0x131a020c2290082 0xf1619d88fd102e 0x3ea2a8c7230d99 0xab428b45a9816a) (w 0x26541dc45d98712 0x18a629e82c507f6 0x24f236ac1870ded 0x2016120824302be)) (q (w 0x20da218c2730861 0xdcc465480b8706 0x205e04b8986901b 0x166a3efc5430fbd) (w 0x150c3e0459b8a82 0x20de1f488fc8f83 0x26ea41dc98d0e51 0xfac2d0485d817e)))))))) (q (q (q (q (q (q (q (w 0x226e157889a8b43 0x176244bc3eb112d 0x1445945d9874e 0x10c613c84309167) (w 0x1b9235ec5450d79 0xfac2f446e58a82 0x209e1f588268bd3 0x240a398c3e90e61)) (q (w 0xfb442d48cb87d2 0x23f61d4890490b7 0x4f242bc3ed10ad 0xfa447f413d830e) (w 0x23b61d388ec91ff 0x2532441c5451105 0xfac35a4903800e 0x1cce1f487328d6b))) (q (q (w 0x2422411c3ed1045 0xfb4430490587da 0x4f6040813c90c3 0xefe02483bf05c5) (w 0x21ca3e6c8250f99 0x47445848738032 0x25361fd84109213 0x263a4c3c2790825)) (q (w 0xb144114995891a 0x1cc330875f0cca 0x1ce33480fb00b6 0x1f5a4cac2291329) (w 0x2540f149b98132 0x78c00281269377 0x272e0f5820e9393 0x8424e6c297071d)))) (q (q (q (w 0x47c42749cf8032 0x83c0f689ba93a3 0x209c33649bb81f6 0x96433284e1058a) (w 0x47407d80cf0dfe 0x19a424b86670346 0x1cc33642598926 0x1ac0ed8073812a)) (q (w 0x4140bb81a5131a 0x844109821f138e 0x125c333849304b2 0x4744d4425983ea) (w 0x20c1078211138e 0x97c02082590cc6 0x98437b8229131e 0x274e4e8821084b3))) (q (q (w 0x19b4332833b0c51 0x3ec26780cf0dfe 0x41c0d1811d040a 0x124c334831104be) (w 0x199c041866304f2 0x1bdc114898f092e 0x26403949d584c2 0x1ce4c6806b03b6)) (q (w 0x5dc4ea8213034a 0x87410f8663020a 0x10412c89d30106 0x199c249825f132a) (w 0x966114898f092e 0x170c2ad82510465 0x19c4266833106f2 0x2540a386df03c6))))) (q (q (q (q (w 0x1cc07d81a5019e 0x41410982790376 0x87410f89d50cc6 0x10429e89d30106) (w 0x98437b899504be 0x124c24b86670622 0x8ca4eac229131e 0x119c128853b0c1e)) (q (w 0x5e40f186170ce2 0x6940678095028e 0x198c082807301f6 0x20c10e821f0376) (w 0x97c02082110426 0x125c33389950cd6 0x8a44c784930cd2 0x78e4ea84d504b2))) (q (q (w 0x97c08e80950dd5 0x19b2119c229131e 0x9e4413873102b2 0x8cc10780830cc6) (w 0x33c37f8665058a 0x78c0d1811d01f6 0x1bdc12f804113aa 0x125c333831104c2)) (q (w 0x8a44c784930cd2 0x14f4190830482b3 0x201c26741e384f2 0xf341b4835b0dc2) (w 0x14ec33283cb0792 0x271c1f885128467 0x8cc1e583c9040e 0x78c15e82c50cca)))) (q (q (q (w 0x16ec373871301e6 0x198c13c837d0b7e 0x56405380bd0166 0x124c18886670cd2) (w 0x19ac4c786f7092e 0x10413082290a7a 0x1fd20acc99504be 0x17e435b840f088e)) (q (w 0xf2c19883790b7e 0x109c020853d0a76 0xaf424b866704f2 0x124c33482c50cca) (w 0x98437b8229131e 0x25e44d284208467 0x374004811d0172 0x1994119825981c2))) (q (q (w 0x1bdc337825f058a 0x263c249866904c2 0x96412f42338452 0x78a12cc229131e) (w 0x135435586110e5e 0x1cc43368331099a 0x33c12c8665104e 0x9e4188866f0082)) (q (w 0x8a44c784970cce 0x108611982610dee 0xdf42df86e703c5 0x9e4020853d014e) (w 0x8a44c784970cce 0x84a307c2610dee 0x183c07d81a300e6 0x97c02082330842)))))) (q (q (q (q (q (w 0x263c24b86670926 0xfc429740738452 0x1194233838f0ce2 0xc8409e84a704e2) (w 0xb141dc85cb0bf2 0x96419889c70cca 0x47407d89a9019e 0x2f410782110346)) (q (w 0x109c03986630106 0x125c24986670cd2 0x98429e853b0dee 0x19bc114898f04be) (w 0x5644ca866b00e7 0x8ce22387f682b3 0x9ac13683690f7d 0x1086279853084b3))) (q (q (w 0xcca223c41f099d 0x474004427784ee 0x98437b46eb92f2 0x98419086f68f7f) (w 0x201e12b85328feb 0xde41b183610a3d 0x17d42dc89270e26 0x19c43ef84670be6)) (q (w 0x12e430b82790cd2 0x2e445886f70926 0x14f429d8009023a 0x97c02082610452) (w 0x5fc0bd87f5034e 0x19a21b0c6c702b2 0xf4c3e0851f8926 0x1c4c070866504a2)))) (q (q (q (w 0xaf430749278bea 0x20c33180fb009a 0x19b444b86f6932b 0x249c33286710c2e) (w 0x17cc2dc899501c2 0x5f40bd804104c2 0x125c333836102fe 0x4143638175131a)) (q (w 0x56409c825f043a 0x1f2a130c0830cc6 0x124c45886690c2e 0x5ec36382290332) (w 0x97c10e810502fe 0x1fd413084ad0272 0x98629d8159034e 0xd8413080f31329))) (q (q (w 0x1b1c4c684970cce 0x5f40ba80830cc6 0x4e412f821d020a 0x266c07d426182b2) (w 0x66e059819b0332 0x98412f81590d8e 0x13844e942618cde 0xdf43ef80a70ce2)) (q (w 0xcec2de85f30cda 0x168442d85af0e5e 0x97c020853d04f2 0x12743638159034e) (w 0x2742020c2c50fea 0x84408e87d7138e 0x97c11480bd041e 0x147a1b0c49d0d8e))))) (q (q (q (q (w 0xc041b086630082 0x199436384070f7e 0xd8624b86668083 0x3ea020c6c70082) (w 0x65c37f853d8166 0x1baa0cbc9790012 0x1620cbc197000a 0x1341e4817d05fa)) (q (w 0x5640ca860f057a 0x384366866301f6 0x65c363806b04be 0x56412f866f0082) (w 0xee2020c2610d8e 0x13e40394059858a 0xb1422940418082 0x566041820e80e7))) (q (q (w 0x1b1c0bec48d0cd5 0x81411f40418082 0x65e0478240832b 0x14e212fc7590481) (w 0x764367421b8436 0x11e427888de84c3 0x183e213846289e3 0x229a363c4250845)) (q (w 0x6123acc8e50262 0x6540d247bf80ae 0x1f2e0e78104832b 0x19f23fac36b09e9) (w 0x125c20048df8642 0x192e48c864a91cb 0x233a48cc3fb0fed 0x109c27f48cf86e6)))) (q (q (q (w 0x274050804e924f 0x1332027c0f101de 0xd3c3e840ef869e 0x180e30187de81e3) (w 0x23c12249958f82 0x229c00f820e9337 0x1f2c10749a583b2 0x1f9200fc01f0232)) (q (w 0xaae1c683910556 0x20da3f2c3210fbd 0x20ac27949c78732 0x273a415c2c71316) (w 0xabc28b49cf8036 0x73c27a42af8562 0xc844ca49d183b2 0x275e3be84c293ab))) (q (q (w 0x179242bc33b10ad 0x2dc1074027804e 0x84408d87ca8bcb 0x18942cd49d9841e) (w 0x200c29146258a82 0x1ab42e68623076a 0x2fc10848038c6a 0x3613c800c93b7)) (q (w 0x277628889110a2d 0x85c1cc80ad0d5d 0x87410f81048d5f 0x13d41b587d093bf) (w 0x94c12044f59222 0x1ff63fe877e93c3 0x278e31a85b30615 0x13424f2c0f70631))))))) (q (q (q (q (q (w 0x44432449e78f22 0x1e1436449e98cee 0x14423c2c041029e 0x1043d349eb89c2) (w 0x10413186448f4f 0x5ae0b587be93db 0xc1a3dfc04112c9 0x14fa4b2c18f0afa)) (q (w 0xd3c0cf418d831a 0xab415a869493df 0x2416b820893e3 0x1a5426884190122) (w 0x10bc1b9860101e2 0x27bc36989f104de 0x3c61a783c70d52 0x10be02085430c65))) (q (q (w 0x80a2cac0410b29 0xcec4ad46d3838a 0x137c2b5860c92b7 0x22d20e6c1e5039a) (w 0x1a5c33544df89aa 0x18360ec84d08ad7 0x117e188845f02cd 0x20523abc1030ead)) (q (w 0xeda45ac5430642 0x44420845598ab2 0x72e2c081ca93e3 0x1ab22c0c79b089d) (w 0x10cc28849f38082 0x119c2c0842e93eb 0x27de06780fa885f 0x27e6269882506b1)))) (q (q (q (w 0x27ee292844b076d 0xfda473c26d11cd 0x11dc19e49fd81f2 0x227e26a889e93ff) (w 0x14ca3d1c0410f45 0x149c2874a0189c2 0x152e126854a9407 0x1ec2502c545124d)) (q (w 0x77a3d8c041029e 0x10142114a078132 0x10944af4a09891e 0x8b60a7822c92bf) (w 0x282e0f981ef0a61 0xb1a506c3fb098d 0x283e08184ed03d6 0x11ba0e9c1d309d1))) (q (q (w 0x1ea422945f18be2 0x832508c3fb0f2a 0x1e920f5c1eb03de 0x45c48a47a5858a) (w 0x53c4a786c89427 0x28560bd825c929f 0x1dd612087750489 0x1e3250bc3310c19)) (q (w 0x10fc28b4a1984f2 0x90c0c189349437 0x27461b989d0943b 0x187a50fc80d0a25) (w 0x97c11f4a2189c2 0x154e1e6855284bf 0x644511c0650cc1 0x289e10a8516944b))))) (q (q (q (q (w 0x270e08889c308b1 0x1dea514c1bb0b29 0x10cc28b477b8376 0x4143e589e08867) (w 0x28ae275851293c3 0x28b620081230011 0x1b724c3c111130d 0x28be26684cf0132)) (q (w 0xdf2518c33505a9 0x41213bc37b04ee 0x4444a64a3382ea 0x28de0fa84ce946b) (w 0x12ba4a9c14f12a5 0x19433a44318862 0x28ee0f589149473 0x8441c880230fad))) (q (q (w 0x28fe1b785a6947b 0x1d6c458802312b1 0x15bc40584cc9483 0xe142eb480b89c2) (w 0x18ac2314a438042 0x8c093462b835a 0x1fc44e48914948b 0x18be233862e922b)) (q (w 0x224e4c00301d1 0x61c24d4a4785ae 0x2409189789493 0x293607089ee9497) (w 0xefa527c04500e9 0x2f40ac43bf85ea 0x1b5636a872882b3 0x8ba2b5c1870ad5)))) (w 0x104118422f8082 0x8d602082348463 0x1b22132c04104c9 0x6c98082))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,30829600828698431366184966),(6,465561775529117577133050984819696410951759),(15,6899911046515666509959),(19,6789194545579405680649),(32,516155),(39,10478164998020776804358),(40,9335174031210079281335),(44,104576031423285595711594522),(57,13355924648408021327914),(64,95),(65,14429921343),(68,130869245464505973024653331),(79,1103483076057931942),(82,806229005225246854),(119,1099011914909573335),(120,1094502817254269082),(124,14228791503),(126,222104838832168),(133,31131758528153741401669642),(134,13208413748962376736809),(138,1035947225669755014),(144,127004801458239),(146,2596428235151315378489095767769102),(148,55012618834602977764950150),(149,1035929630799093894),(154,8486326530506415587462),(158,788179968072400922),(161,9298280542513307254996),(168,32340684347767820887670790),(169,13355924648406880313355),(170,17531121683048928624328710),(172,118209782366271),(178,2596457946921700691196017059119164),(181,4787228084062333391904306187575434),(190,1433712),(198,38689094494803559316799526),(202,465521978879489530049099808910),(203,846779546229465235),(205,100617193644179),(207,986406529988247702),(218,16107577518),(219,136903694131305),(220,131953543487656),(222,11585118260682304167978),(224,986403780873633931),(229,17531416866987304787705874),(230,36272091640008663909163026),(233,1139544311555612853),(241,100949475365900790123806783),(243,1139547610090455154),(245,103916131229862),(248,1925232),(260,8597218685024632193230),(269,36573105438660073663922220),(273,7600864798369482096774),(274,3449203),(277,7505387856700126030729720984199195),(278,94904624722236330264117295),(279,1414163272303001626),(280,1414163272302936090),(281,886401642303830731208834768966),(282,1414162721943142426),(286,950362337122140307),(293,1139531665762648237),(300,1080982672120635598),(301,316947410622438425180156444710),(303,8633923006042299809964),(304,76171477315281164759933111),(306,213859239903278),(307,222656742391880),(315,56826586140754563383757954812007759878),(325,1040450275608486035),(326,227808473316528056540720521230),(327,13872528070710125060152),(341,995413729243398294),(343,136903225057464),(351,27506272503543844001349638),(355,9335151511563211866284),(358,1914089222441615402),(359,9187577558973267247304),(360,129207314784410),(362,3099395317538511470598),(364,15436898479),(373,12322848430735546228806),(375,1040449725516931207),(380,9335151511563212128465),(381,1139513522210095274),(385,14564384972),(390,3449191),(392,1859759),(393,968389382498336903),(394,1090000867967975594),(405,16174973137),(409,27506272503542194532073478),(414,16711885004),(417,118207567044679),(420,136355885326525),(422,990912328840200339),(432,1433702),(439,133605831155925),(440,14228791374),(464,136903762043084),(479,128657693171867),(482,284755831186615783449415794710),(492,2974043),(503,139104395927761),(528,76473708765686721662124212),(535,37783101309056862575353898),(536,4103511361042210243021773371984268521439100968),(537,1121528813870317752),(547,1099011915244781735),(548,1094477526070509718),(555,9335174031210683580598),(556,100949106390486919353589774),(559,124806113878154),(561,13577380161131920351280),(578,1135039063399309484),(605,101717040857265),(623,136901546647641),(628,1139544311555596466),(631,131955691233486),(632,76473708765689468830515373),(634,9298262528113656627335),(650,1094477526070542490),(655,1433706),(667,14832853192),(668,3099395317540793450536),(670,100615649910926),(671,237503102304318),(675,213856219643910),(676,12282159242),(677,1747430194484248616),(678,222652312666118),(679,224851335921670),(680,968376736503939206),(681,139104059367485),(682,101717040849064),(683,9335169527061367455961),(684,1906774311216278323433512003518490),(685,3547451),(686,64685131804301781553561614),(687,3547409),(688,3514653),(689,264948790558054204299589271594),(690,3547417),(691,3547421),(692,218258695880776),(693,16106528815),(694,136355885244595),(695,1139547611231617208),(696,38689094494803009225408526),(697,12802463769505168965646),(698,1139547611231781084),(701,93698170950976262201860146),(702,2744623),(703,1121530462131003561),(704,1914089222441812010),(705,11585118287070851620890),(706,13577587331113430081616),(707,134705007009964),(708,842274846687953050),(709,963886330949066886),(712,3547447),(713,113643749973274493660618808),(714,4722789854223926706202),(717,14020088512500852293692),(718,8634008574435555172495),(719,118761216123083),(720,100949254004974105169363023),(721,73450324125320197769977990),(722,1121530463808848081),(723,9298276039463033012434),(724,118207835955342),(725,3023183),(728,38689574240771459292577806),(729,3514703),(731,1974499),(732,3383639),(734,3449175),(736,3514711),(738,13356005721448725102666),(739,3416411),(742,3514715),(744,2842959),(745,76171514204273412153213134),(747,977398780709625990),(748,1121514518809747640),(749,2941263),(750,101716906573991),(752,8375794705195242995912),(753,1139539913039519898),(754,968375087236792467),(756,32342381650910976496230442),(760,37480832969660159670714408),(764,3481969),(765,38689094629935189986885658),(766,21269940112270350630573205797030461514),(768,133605831188693),(769,14056981996249687916592),(770,1090000865753120874),(774,1099011913835569335),(775,111225898316026437949841456),(777,227808473537925018619830550550),(778,128658296430691),(779,1139547611231781052),(783,9003105606939157643476),(784,824256598411174023),(786,37783396492988639789695036),(787,38689094494810157191872538),(788,19109822912278910582534009236425588762),(789,38689795660254835544408111),(790,102261762416683),(791,316950433269073898224575283262),(792,230906032537662),(793,233105055793214),(794,235304079048766),(795,12765570287955625001019),(805,1117010367546597430),(842,1094495120471548102),(843,11677868081),(844,1612398074985767010),(845,118761685925959),(846,190773858123838),(847,3383655),(848,139104597270716),(849,1121530462063894697),(850,3449209),(851,3088753),(852,120410617782426),(853,13872496542763753201752),(854,227057741840446),(855,38690090808156165465628710),(856,38690090862203211029659704),(857,136905573990569),(858,38689574245281106435366974),(859,3481959),(860,38689094629935189449990191),(861,69519986937908557633470598),(862,36574286196931022201487422),(863,139104060407925),(864,91277699689437103546294314),(865,102814672461867),(866,1094478076094898346),(867,1040455772025438313),(868,11142315338119512449038),(869,1094477525801844870),(870,118209782169742),(871,9298276039463032791218),(872,118211527385238),(873,93694038682141518159069203),(874,12214452287),(875,118211594494102),(876,1094498968359362743),(877,1040450275608158358),(878,837771247731761298),(879,139104596893867),(880,14832074842),(881,1139547611231568050),(882,37783396492988639521259576),(883,3481935),(884,3449143),(885,828762948495360138),(886,38689094629935189986885691),(887,36573880323514957748928556),(888,16980353224),(889,3481903),(890,1695790),(891,639022),(892,27506161805062804009533446),(893,129207314825421),(894,136903627784342),(895,14698111110),(896,1695856),(897,3383607),(898,8634067138824709456076),(899,316943783365179566349508534286),(900,3547439),(901,12654745684133082873870),(902,2810191),(903,279805581965369832403850616854),(904,1139531116342476954),(905,3416445),(906,113811198787734),(907,213310893555784),(908,842270997189091467),(909,120409073827982),(910,986407080079573139),(911,9799065678),(912,227808473205825071900833038350),(913,12550627462),(914,96217603424395),(915,102816082477195),(916,12215238719),(917,18136064257745605194104854),(918,1139547611231699122),(919,3383631),(920,27506309415048039130251290),(921,34760011924706101771681818),(922,16644055165),(923,9335174032310597918936),(924,1139547611097399480),(925,1139547611231748312),(926,16644055153),(927,2941271),(928,1544791853705510950),(929,91269532426297),(930,139104530301141),(931,990912328639307915),(932,8929260079443331440723),(933,133047014580307),(934,133055537406035),(935,13208413754460270542886),(936,8486331036855090684078),(937,972895731307430035),(938,3383659),(939,16644513965),(940,73450729886136926427553966),(941,1035943925054292115),(942,1135037413930541228),(943,8634062630277010899082),(944,986406528444915883),(945,120409141239986),(946,3039601),(947,41376927422658410936198717563786805270),(948,134702725243050),(949,316949224232528776009641082936),(950,14429642890),(951,102816753819802),(952,1040449725517127830),(953,8633918497494601515146),(954,1135009922515615898),(955,287236849347507371761057022026),(956,1918659564040838266886),(957,102814672461875),(958,3416435),(959,1099011914909311159),(960,91277847263391892178780174),(961,8966176068551893532811),(962,32644945066125572801159182),(963,2580783),(964,120960977617083),(965,93695551328666912121282582),(966,13208332681418425950255),(967,113643749955255696299327544),(968,1053958323832209555),(969,1117027414004408500),(970,228707009282110),(971,102814740267142),(972,990912328639144083),(973,3481963),(974,14765719633),(975,139104060407989),(976,9335169527061367455956),(977,11585073225236054728730),(978,109411771653779054783848495),(979,32644945066126123295170586),(980,3416427),(981,139104060145781),(982,1103514963975757970),(983,35063092006408789468790858),(984,38689574254271261716135983),(985,120409074057386),(986,13577366650333306880080),(987,977399329055998120),(988,13873054995715153657912),(989,132505916866767),(990,113809789468811),(991,11437499272096421175334),(992,14020088508102268911676),(993,38689094494809606832078874),(994,1925198),(995,113810661916807),(996,38689094494807957900247062),(997,842273747646120104),(998,9298276039463032750258),(999,16643465271),(1000,118761685926023),(1001,14564139145),(1002,8486470663288824971407),(1003,8486470663288824971398),(1004,118211393167510),(1005,8486475169637500305608),(1006,1121523865061089449),(1007,13577366650333239574576),(1008,972895728220422279),(1009,118211594215559),(1010,13577366650333239566384),(1011,13208386729563971436582),(1012,9187577558973267239112),(1013,936862535503896711),(1014,136903963369680),(1015,623996742240588306150480822446),(1016,8486331036855090659496),(1017,15906570445),(1018,1135041812513841332),(1019,13208413754460270772294),(1020,950360688727310483),(1021,13577853047339735679056),(1022,73450582312183786861117594),(1023,1121530463808970968),(1024,842270998598467727),(1025,40378910957826702094111176657683841050),(1026,6936818041062713122950),(1027,9335151500564874297516),(1028,9187514494833246453960),(1029,76473745663672971553079447),(1030,134706416558269),(1031,139104597410005),(1032,8486470664938361307336),(1033,139104597409992),(1034,316950433158366405036788400176),(1035,133055739748507),(1036,7600842269375960531078),(1037,824256599686299783),(1038,990912328303329419),(1039,990912328303599755),(1040,127244165425920274514772024),(1041,284757342233196325944452268046),(1042,133605831123122),(1043,284757342233196325944452268058),(1044,130306692276427),(1045,626472622208523650349258932396),(1046,9335151511563212128460),(1047,76473561182725833756418252),(1048,316950432973898964300431220795),(1049,1121529914053157077),(1050,37783101309060161110409278),(1051,12618090910408166268950),(1052,1053937981860438159),(1053,100065357193279),(1054,134156727500883),(1055,891813343278465159),(1056,120960976576539),(1057,73450877460088965743984778),(1058,1121529912576630989),(1059,134156728017106),(1060,1508769654561849426),(1061,12322888963682015502343),(1062,138553297944777),(1063,9187577558973266985127),(1064,111225898316026438285582384),(1065,8929070911221921120426),(1066,21270183513565901537836806884918157372),(1067,2332742055024220950795652145274959),(1068,4650209049288385189583074884517069763633700946),(1069,26599578134329822517215302),(1070,968374537145409671),(1071,8892303539259110441160),(1072,284758853980834210783664201807),(1073,120960977551547),(1074,8892321555856643178700),(1075,9187564034979104710865),(1076,41377110008942423982986738212496064716),(1077,76473745650166570851860680),(1078,118761685434451),(1079,103366642786331),(1080,3039579),(1081,118211594018951),(1082,856719797112265680849350508615),(1083,16175153379),(1084,15385161086953331720284),(1085,114852675792886373922201692),(1086,8929206035155875692742),(1087,1139544311555875029),(1088,1040450275608510665),(1089,114852565094406983399596124),(1090,1058466873409224843),(1091,76473192009122789901680778),(1092,1040450275608019079),(1093,1089975025887764626),(1094,73146911988722182323912850),(1095,8929066404872709161106),(1096,11437787504121840328726),(1097,8929215044004330766538),(1098,1090000317138518221),(1099,103367400792108542938767439),(1100,73148646126798443791212718),(1101,1089990971021205705),(1102,8929264583050610270409),(1103,1666466566462398514),(1104,9335169527061703000269),(1105,70730278001249820706291850),(1106,599233709292125307270466224332),(1107,1094477526137757862),(1108,9187564045973885362352),(1109,127008090284167),(1110,972895730502123655),(1111,1139544862318362829),(1112,8929061901822569136274),(1113,1089998115900416135),(1114,37783101309054662545489968),(1115,136905572950073),(1116,1040450275608289415),(1117,9298280542513307295960),(1118,9298280542513911234761),(1119,1139539913106481325),(1120,1139547609687875765),(1121,38689906390261073732845630),(1122,842273746773524627),(1123,968376736504135827),(1124,1121529912375042229),(1125,27808651550416138681237526),(1126,1121523315305275561),(1127,5111783788315420822729688700616904),(1128,28110882955774698757111814),(1129,8966176069101918019757),(1130,1094498968963268755),(1131,9335174031210750632136),(1132,139104597278893),(1133,130306826453197),(1134,9335174031209609765079),(1135,1089984367172657233),(1136,1094478076094898330),(1137,76473745663681218024734920),(1138,15705333935),(1139,1089991520709894349),(1140,9335174029561080512725),(1141,9335169527061300281544),(1142,9187568539678377894089),(1143,1094493471136735379),(1144,1094493471136465043),(1145,73753441168080973772538068),(1146,1094503367748329685),(1147,1094477525197996179),(1148,1121530463137759433),(1149,1089990971155439762),(1150,1121529362820833482),(1151,12618090910408166268998),(1152,111225898316026437949849648),(1153,8929066404873044705419),(1154,264950301641537240492568870991),(1155,1139547609419415733),(1156,73146875099735434166681735),(1157,2974031),(1158,15975159621799385546774),(1159,136903761993935),(1160,1135041812513890484),(1161,1121523863249158325),(1162,599232499111769452597506064552),(1163,972895730904776839),(1164,108203325485551235583762502),(1165,1058448728715903115),(1166,120410617757883),(1167,102816485294234),(1168,981904030141407378),(1169,1139544860908757171),(1170,120960977551507),(1171,113643749955257346237980728),(1172,139102986313901),(1173,1121529913046163637),(1174,103366643761299),(1175,117659959222411),(1176,74962293209714411527602344),(1177,15975159617400802197518),(1178,138551150141612),(1179,138551150141617),(1180,6899906535768877908119),(1181,73148055835491134084399250),(1182,98416425255046),(1183,8966135548799832473746),(1184,114852675792886373519163437),(1185,69521315270132641979064454),(1186,7464360064542151384570358294765607),(1187,1094498968963571890),(1188,1094498968963571893),(1189,73450582456316567458594962),(1190,13208386729564038815782),(1191,264937908971150433195214979086),(1192,968391031765778567),(1193,264937908971150434294726705166),(1194,1612398074918617126),(1195,1040449725651321031),(1196,599232499111764944048062873734),(1197,111829918476942290041921591),(1198,936862535235256395),(1199,136905573081177),(1200,1878064824006098994),(1201,15385107038257963032631),(1202,1906744597028558015456429025345550),(1203,128107534688406),(1204,1121530462130905270),(1205,8670987648569556943002),(1206,120410684416142),(1207,1139547611231699154),(1208,15705333967),(1209,73148092724475682144600210),(1210,599229175598864247485581377675),(1211,100615649869962),(1212,101167352037514),(1213,109412029912708484048576559),(1214,1049465171377447046),(1215,9187577560622266253494),(1216,6774919088359350094984720541106190),(1217,120409141239978),(1218,103366643761291),(1219,108202698242195238399959087),(1220,309519165923762284773838815246),(1221,9335169527061367193780),(1222,11745247375),(1223,12483674175),(1224,126458199138375),(1225,102816753819818),(1226,37783101309053563100954672),(1227,995415378779332754),(1228,94018580168843),(1229,842270998262898835),(1230,1896078671618916402),(1231,833262149740863630),(1232,69823066965553753801965702),(1233,132505916866772),(1234,1094477526137757831),(1235,134156727500975),(1236,968389380350853254),(1237,604187283206913101444439933078),(1238,104576031423286146071388186),(1239,75264598406562216347639958),(1240,100949253964441708053258310),(1241,73148055835466941607329927),(1242,118209245298823),(1243,492728548786953075409384194062),(1244,69521167655632812249342086),(1245,74055635513298410416554126),(1246,1508763056686776390),(1247,4908912642396202648349303235002568),(1248,13355929156955920621615),(1249,17115717207659283387569644421469560846),(1250,1121524415823773900),(1251,12618117945200271351830),(1252,981886983751221383),(1253,851281496925184150),(1254,69521204589668203077222534),(1255,101167351849095),(1256,9298262516566905512115),(1257,75264635363083714307678358),(1258,37783101309053563033845808),(1259,1878064824006230066),(1260,8523238036351483216022),(1261,968375087236694151),(1262,9298280542513306992820),(1263,136901614297260),(1264,9334894775044209442970),(1265,38689094571379048176926734),(1266,936862535504150679),(1267,73753441168057331587858579),(1268,8486430115490425069607),(1269,1139547611231748280),(1270,102266795712559),(1271,1094495120403939478),(1272,13208337187768711438383),(1273,227057741840443),(1274,1121530463808970936),(1275,10067492891),(1276,8966135553199758000274),(1277,517286689427102108695301729244003095109658),(1278,120960776306895),(1279,1139547611097571545),(1280,1139547611231649980),(1281,9335174027911947329752),(1282,13872496542763753201720),(1283,950361788171845811),(1284,1089998668676251814),(1285,139104060121269),(1286,13651108587333000773682),(1287,9335174029561348661427),(1288,316947410622438425180424880170),(1289,73146875104243433854066857),(1290,138551150149809),(1291,1099011912292032595),(1292,108202661326189092844003375),(1293,1121515067961442473),(1294,9298226469077651898522),(1295,9187568541327712297144),(1296,76473745663672971553325268),(1297,13824811023),(1298,11142761196131889569830),(1299,136904768684089),(1300,6604510890821396422682),(1301,1139547609419653304),(1302,8634098644228005576842),(1303,9003105606937009922230),(1304,284752506234715910802440798214),(1305,98967926169768),(1306,108203104088588605979025455),(1307,1094498966950027442),(1308,981897974504611855),(1309,8929075414271926919334),(1310,69521167673662056447795350),(1311,9298276039463033053394),(1312,599232500034174211926862971030),(1313,119310837670039),(1314,1035937327380496551),(1315,986402131471908998),(1316,1080992568866095151),(1317,1040432681274458250),(1318,1094495120403906699),(1319,927853135346655366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537776,get4 s2537776 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537776 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c222cc3ed08b1 0x2440cb49b187d6 0x1ff60e787fc832f 0x253a428c54510a1) (w 0xf8c417494f8082 0x272e0f789ca905f 0x962278c10309e1 0x1042ac425986ce)) (q (w 0x279e0ee89e68ab3 0x1f0a383c2630e0d 0x10431347c38082 0x278e1f589e28c4f) (w 0x26b213bc3e904ed 0x10411643eb87d6 0x20be273882e845b 0x20521e2c3e90789))) (q (q (w 0x98c4e143e98a86 0x361f6800c902b 0x228a1f6c04512e9 0x1d7c1ad836904da) (w 0x38c4d985509147 0x24ea4d6c0bd01ea 0x8ba439c873003a 0x1c1f6493b8ab6)) (q (w 0x171c3be88589367 0xc6c21284b690b3 0x62420849c3834e 0x1d5435683fb089e) (w 0x119c42885f30d3e 0x29461fd83c48d3f 0x220a34fc4270d3d 0x124416f46038c06)))) (q (q (q (w 0x9e43404883862a 0x1162529c37d106e 0x111c0f54a558642 0x296606c868094af) (w 0x1a9e42886a70d55 0x1312355c1d70011 0x13f23b2c4630eca 0x1a9403f84ff018e)) (q (w 0x118c2ff85f70abe 0x1ac2a840c78642 0x75c10886eb023a 0x17de05e81590106) (w 0xd3c37d83030fb5 0x21460808a128bff 0x9ba509c34f0785 0x2f410848819102))) (q (q (w 0x14e02982fe94b7 0x135429a84650d4d 0x297603286c88d4f 0x1e9a52fc1d70bc9) (w 0x2dc38e47a7848e 0xb5c07083c88e3b 0x76435d844894c3 0xb6c16b849a8d77)) (q (w 0x75c05b813494c7 0x84c04c88b094cb 0x27e429583c894cf 0x914200804b0efe) (w 0x2782534c7830482 0x29a2535c24304aa 0x56c4f04a6983b2 0x1c53449e194d6))))) (q (q (q (q (w 0x29ae355824094d3 0x1982536c1d70489 0x166334866500b2 0x2352537c06b0d99) (w 0x9e433e48d583b6 0x9ac1b389cc94e3 0xcec50649cd86ba 0x19b412d8668941b)) (q (w 0x122c3304a738cce 0xdf4538868a94eb 0x27343eb4a71906e 0x29de38f86cc939b) (w 0x29e60ed875b09a5 0x25d253dc4870cd1 0x260c535804b000e 0x1c16d897494fb))) (q (q (w 0x1fe604c87f894ff 0xb820f6c1ed1245 0x1982491c7250e2a 0x29c1084a819322) (w 0x195c4bd866c9507 0x134a4bdc6690cce 0x26a542c095012e 0x1ca04dc1d70f22)) (q (w 0x1b32543c66107f6 0x2a2653e89830086 0x201a19fc33f1461 0x201e27083dd11b2) (w 0x14ca518c25906b5 0x9844d246a78d4e 0x22c407186cc84c3 0x2fc002811d00de)))) (q (q (q (w 0x2a3608c81049517 0x144a8835d0625 0x21ce002887292a3 0x2a3e13484731025) (w 0x912548c0e10f79 0x1bc41fb4a9382be 0x76c1a984d2952b 0x2a662488400952f)) (q (w 0x221a54dc3f5071d 0x1eb44164a9d83ae 0x1c0738974953f 0x25ce4b983ca92eb) (w 0xf0a015c02b0575 0x3741a64aa185a6 0x9b417b8892869b 0x2a9602280089547))) (q (q (w 0xf1c0d188c514cd 0x68e06e80b301f6 0x250a40ec0e11039 0x161c52b4943816e) (w 0x1454120815b04ba 0x123c24b81d91086 0xd443cc484381c6 0x295e55087048f33)) (q (w 0x293e24b8a4f0791 0x268636689a10425 0x15440ec80df0e31 0x1c6616b89748aa3) (w 0x1bc2550c3bb0631 0x233c1674aa784fe 0xc0c1a786fa919f 0x1c1237dc39f11d6)))))) (q (q (q (q (q (w 0x23c21a5c26d0696 0x38444248eb816a 0x23c64ab8694910b 0x255e27089691401) (w 0x3ea554c2a90711 0x2043564aab80e2 0x2abe3e78646955b 0xe3a558c2f505b9)) (q (w 0x20c2559c01d0032 0x198433884670a86 0x20433586650cd2 0xe3c55982969063) (w 0x1a7255ac0bd0d9a 0x9442ac469d8102 0xb1455bc08101b2 0x2aee03289649573))) (q (q (w 0x200a49ec0bb1279 0x28a604080411452 0x1994334814f1571 0x123431c8661079a) (w 0x15c255ec4870ce2 0x1f722b8c0810222 0x20442a4abf8876 0x2ad44e4829690ab)) (q (w 0x272605e838f109a 0x28a612880d91451 0x150c3354ab5879a 0x2ad655e8ab51583) (w 0x13324f9c08113e5 0xe2420cc50f0832 0x19921b9c36906e6 0x1c1a55ac671156a)))) (q (q (q (w 0x20431b4abd80ca 0xe3405e893e9587 0x171c561493f91d6 0x20402086ec958b) (w 0x24fc376c3310cca 0x1bb44404ac78802 0xf941e68229158e 0x64a376cab507c6)) (q (w 0xb141858453081a 0x1c24373879b029e 0x1942e785cb0cd2 0x18e402086670c6e) (w 0xcc449f440d8102 0x12342448401081a 0x19aa114c229079a 0x1994114873d8e7a))) (q (q (w 0x191a114c6ed0cc2 0x1bb60408aaf0f92 0x444198869b0e9d 0x19bc33586470c6e) (w 0x1e542e380810cce 0x2040208631061a 0xe3419886368d37 0x171c243869b017a)) (q (w 0xf3424986390f2a 0x204114848f0082 0x18dc243873c8c6f 0x22b2114c6650452) (w 0x81c4bf4637817e 0x10d44b38401099e 0x1384287856f0de2 0x22b655a82290d37))))) (q (q (q (q (w 0x115c11084551415 0x1bc422ac967017a 0x15bc27086b30a1e 0x8a655a8229115a) (w 0x8a4456c3a30de1 0x1ad43344229956a 0x19c249fc7290cc2 0x263c35a47358e6a)) (q (w 0x12243ed8331091a 0x1cd41e686590cba 0x1dfc0ec87ee8cbb 0x1004198848d127e) (w 0x1cd41e684890fb6 0x1976114884d0cba 0x213432e836910bd 0x15ac45a465d87e2))) (q (q (w 0x19c4330866b0cd2 0x223f7c0810e52 0x23bc45c885f8aa2 0x195c24b86390fde) (w 0x1fbe32e83f10452 0x119c21383210bf9 0x19ac3348667058a 0xf3433886610cde)) (q (w 0x169c19880810e6a 0x169e32e87ef0802 0xda4300839f0bc1 0x195a2d3c84d0b4e) (w 0xda440845e18452 0x19ac30786668bfb 0x1ab42f986610cde 0x1aea307c0810e52)))) (q (q (q (w 0x197605e84490fc2 0x18e439a856b0c1e 0x178424383f10926 0x169e33285a7091e) (w 0x19a416280650615 0x1b9c307c0810cc2 0xe3c2e582710d5b 0x1dd406780f3076a)) (q (w 0xcc41d2897f0992 0x199432e80811256 0xf3432b848d0c72 0x122440484010452) (w 0x1f862d3884d074a 0x19ac16283211575 0x1fbe040856b0cd2 0x88c02681470cc2))) (q (q (w 0x107407b80f309a6 0x10764558389071a 0x19ac3f786c310a9 0xcc456086690e46) (w 0x19c4455841d0cc2 0x22ac32b885f0e52 0x18e424b83a511d6 0x2ac411483cd092e)) (q (w 0xdcc1f382fd0fc2 0xbf633285a7074a 0x3cc1c782710279 0xe9432b8775019e) (w 0x139424d88090662 0x20241d282cf0992 0x213411482fd0cca 0x121c09ec7e10b4e))))))) (q (q (q (q (q (q (w 0x199c55e86468453 0x2b042b586610102 0xdce32e89c885fb 0x18e41b982fd0ce1) (w 0x20241a982290926 0x169c1d2813d091e 0x55c082413d909a 0x8a6121824103aa)) (q (w 0xe341c78331136d 0x1f4436542fd8102 0x46c106437389a6 0x19c220ec1d913be) (w 0x44432845a79582 0x1154287465d8d12 0x18c222ac56f0d46 0x21d430746318102))) (q (q (w 0x16342c786e70b9a 0x19417e80a70402 0x19a433382c50222 0x198433287cf0102) (w 0x1ca424488ad0c72 0x191c09e83cd091a 0x19a435a86648b1f 0xcc424b87290e7a)) (q (w 0xf941e688ad1102 0x4f42c7866107c6 0x164405388908d47 0xcc429f82ab09a6) (w 0x1b0e04083cd0d6a 0xdcc1a480df1009 0x1f8615584cd0fa2 0x1f3c33286c30cd1)))) (q (q (q (w 0x4f4200873d07ca 0x191c35186610b1e 0x29c05080c88d87 0xe6c133838f01fa) (w 0x6bc234807904e2 0xc1c18285050362 0x1b9c3528463094e 0x172c2e485650bf2)) (q (w 0xa7419883b30b9e 0x1bc43f084270642 0xf343e7866f0cd6 0x204162873d07ca) (w 0x1ca433383f10c8e 0x100436186690cca 0x4f4330858f0d46 0x19409240798bc2))) (q (q (w 0x286335856b0642 0x19bc3358111084e 0x18e4330873d0cce 0x1e424784870926) (w 0x1e424987290c8e 0x326249872880f3 0x1a6a092c0810bf5 0x6be09e8079074a)) (q (w 0x13841d284550de1 0x6be09e8079035e 0x20416285730765 0x11563ab89a484cf) (w 0x15ce47080470d89 0x22b4477863710bd 0x6bc2f0813d0de2 0x163e12a88d2835f))))) (q (q (q (q (w 0x6bc3ed85fd137d 0xde604083788bc3 0xed21dbc081076d 0x2041d943b58102) (w 0xdf6040837c8767 0xdea1bfc08106fd 0x2041dc437b8102 0xc1e04083068773)) (q (w 0xc12184c0810611 0x20418543058102 0x59604081648617 0x1f222fdc0810dc9) (w 0x20435845fd8102 0x14fe040853e8d47 0x18d2358c0810f29 0x20431946358102))) (q (q (w 0x1b0e04087768c67 0x212a372c0810f85 0x20417547778102 0x158e040856285d7) (w 0x1ae23cac0811301 0x20441a46b98102 0x96e040825a8f87 0x1af23e4c0811185)) (q (w 0x2044b246bd8102 0x189604086248f9f 0x15622cac0810b29 0x20440145598102) (w 0x200e04088b48fc3 0x27ea217c081085d 0x2043d848118102 0xfa604083e88f63)))) (q (q (q (w 0x63241ac0811421 0x204383418d8102 0x205604088148e0f 0x1a7a313c0810c4d) (w 0x2043b5469f8102 0x18be040862e8ed7 0x294a315c0810c55 0x20442c484b8102)) (q (w 0x217e0408a7290b3 0x29c202cc08100b1 0x18c19940818102 0x1684185831d00be) (w 0x178202fc279058a 0x27fc25b43338a6e 0x21d619589a30bc3 0x218a440c5c106f9))) (q (q (w 0x88409c84b705ee 0x7a436e832b067a 0x1d041bc450d8a1a 0x191c33381111502) (w 0x143428884250cc6 0x143624583a50726 0x156c36ec2510459 0x19a432b83790b86)) (q (w 0x1dfc33186711502 0x121c24686390a1a 0x6ec04c84890916 0xcc42db84cf0c3e) (w 0x238c1d28393108e 0xf4c55b450d8756 0x1e1616287848e83 0x2b4088870b06f9)))))) (q (q (q (q (q (w 0x160c32b470b8a76 0x19941e480cf01c6 0x16fc2ad86e70c1e 0x1d02423c6690b86) (w 0x199432b82c5029e 0xcc432388db0db2 0x211c1be8379015a 0x1d06330866905ee)) (q (w 0x94436487870459 0x1d643a886570376 0x12dc0d3870b0c8e 0x10043348a810e82) (w 0xe4c33886670cc6 0x18e419e832b1446 0xe94244848b091a 0x142c28383ab11c6))) (q (q (w 0x8b64d184870a1a 0x169411683a907ed 0x19b411683a909c6 0x14362d9860e845b) (w 0x169613c89870bbe 0x109428b84bb096d 0x12ee33086470b4a 0x195a286c50d0cc9)) (q (w 0x169633886690dba 0x1b640dd850d0b32 0x12ec53c835913f2 0x198413c86390cca) (w 0x187c27286630cce 0x1fcc336822d0c02 0x1224246860104de 0x19b424584870b6e)))) (q (q (q (w 0xfc4116884d045a 0x122c09e44bb845a 0x4f6336822d0976 0xcac419848711e9) (w 0x4f6116866d027a 0x3fc09c875d096d 0xae14d802a8977 0x13a286c0bd0172)) (q (w 0x253c2cc81ab0ac2 0xaea027c2510b06 0x195a2b0c01d002a 0x1b84027c669009e) (w 0x158407d80cf01c6 0x160e1d783cd0016 0x160c0048a4d0055 0x88446a850d1446))) (q (q (w 0x122424686390976 0x139424584870b6e 0xcb421c850f0a2e 0x19b409e85370756) (w 0x16dc30f402b845a 0x4f627083e307ba 0xe9428784390de1 0x170a09ec4e1027a)) (q (w 0x4f401544bb921a 0x21a2116c66d045a 0x122c4d183f704da 0x287c1fb44e5890e) (w 0x166600c88728b07 0x18e236ec1f30441 0x53c3e74741892e 0x27c289475d858a))))) (q (q (q (q (w 0x175c211409f843a 0x17922ebc437119a 0x2dc3a941d183a2 0x1d4e05f89168bcb) (w 0x692029c47b00a5 0x11ee0af80e71272 0x1f5a220c9670881 0x246a3c3c0050eb6)) (q (w 0x1c4c358483381be 0x21a60a786e4908f 0xc7c03180d311a1 0xc2c17580590066) (w 0x16ec37385c71362 0xc041bf88cb0b7e 0x9e41d78445058a 0x1b9c307826480c7))) (q (q (w 0x2b41cb85cb0e2e 0x3ec06780590e62 0x1f2132c0a7075e 0xe4c1fb831b018a) (w 0x16f402c837901d6 0x16b42d7855f0b8e 0x99402d830b0b6a 0xf3418083d1079e)) (q (w 0x9e422282c5075e 0xe5413242eb80c6 0x16c2de8379063a 0xecc14689050b92) (w 0x1114162806305d6 0xc12031c2790602 0x1be4076828d00ee 0x16f41bf80a90186)))) (q (q (q (w 0x172c2e485670dce 0xe5c1ca83b50b9e 0x16d42af807e80ef 0x18e42b583051446) (w 0xfdc24984870636 0x2a405580c50df2 0xe5c1ca83930602 0x3163ce83048187)) (q (w 0x194076c4930c71 0x16fc373879d0612 0xe4c1e680c306fe 0xafc069807684cb) (w 0xa361cb83950df2 0x1d92175c1bb0789 0x1354330866b0ad6 0x144c2488487084a))) (q (q (w 0xe4c1cc866f0a2e 0x18e410381bb0a76 0x199419d88330926 0x19b405e866314fe) (w 0x2e400487230f06 0x1c3c333431d8166 0x121c24786610cd6 0x2f433180a70922)) (q (w 0xc7618e84930c72 0x26b22b3c6210269 0x1dc44b45cf934a 0xcec1da85c90b7a) (w 0xde418f82be8c43 0x177c2d985c108b2 0x7644fc83f9082a 0x1884390866d051a)))))))) (q (q (q (q (q (q (q (w 0x199c33286631502 0x20c2e7428d8cc2 0x18e42488a23051a 0x33c083811d0242) (w 0x1c8c00580e301b6 0x199c5408620857f 0x1cca2efc6630cc2 0x108a03bc33b00ee)) (q (w 0x2334202802f0572 0x125c39442b9891e 0xe4c1cc866f0572 0x73c15c82268c43) (w 0x292c10987d3027e 0x188430980ad0c8e 0x48403b8271004a 0x195c330800b0bbe))) (q (q (w 0x3d407980cf0082 0x19b419d80050006 0x19aa03bc6650cc6 0x199215cc66714aa) (w 0x75c4cd4613906e 0x394049875e8c43 0x1c3e19d80628df3 0x134a38bc3d31329)) (q (w 0x18c28f47218622 0xdf228fc6610676 0x147a398c6110b72 0x199439486670932) (w 0x1d963368729092e 0x9140b084990df1 0x36c00387210eca 0x2cc39480930122)))) (q (q (q (w 0xd820b0c0410cae 0x1c8633486f98e1e 0x16b23b2c06306c1 0x19ac0f1846710f2) (w 0x14ec26684d5091a 0xf4c3b28331058a 0x239439484970cce 0x199433487210cda)) (q (w 0x1c8639484990cc2 0x2abc1cc87310a01 0x133426a84e10cde 0xddc29d84971322) (w 0x1ca424c8661014e 0xcc447287210ce2 0x198433286690eca 0x19b2280c7290932))) (q (q (w 0x126433085010df2 0x140633486650e52 0x1fea37cc4990e51 0x14dc37082bb08ce) (w 0xaf41e483f107e6 0x16fc2fc86e703c6 0x2a04335837f0642 0xcc424b848d0cce)) (q (w 0x5c37c86610ebe 0xddc29d80090042 0x3cc3948161014e 0x24bc28083af0cd2) (w 0x5e394849306ee 0x14064708a6904b9 0xddc38789750cc9 0x19a40b080b90012))))) (q (q (q (q (w 0x10432b8017063a 0x10c41bf46f98cda 0x4b41e783d1138e 0x1cbc4f085bd0be6) (w 0x99c18386710b5e 0x19ac2b583211312 0x199c162833b0912 0xfb431c86f90cca)) (q (w 0x16c03580450e3e 0x2405383770a76 0x19b418e866902c2 0x5c05c87230a2a) (w 0xc1a218c0410cae 0x1cc651187218642 0x19bc4e385bf0dce 0x198416287658bae))) (q (q (w 0x122424a86390cd6 0x19b433480a7092e 0x914105831d080a 0xddc28a89750cca) (w 0x2e439181610012 0x1e0e0208657002e 0x19bc47483710b05 0x19841c983990916)) (q (w 0x199c1fd870f078a 0x25d4332825d0f06 0x58400480a706ee 0x19b4121831d0cd2) (w 0x73c10381bb0a2a 0x5c05c8723048a 0x1e0e07f80410cae 0x19941e283930b05)))) (q (q (q (w 0x29c1bb8719061e 0x19b412181610012 0x91410381bb0a2a 0x10432b80b90e46) (w 0x2034382430f802e 0xddc1c986b30f5a 0x1f4e24686388f3b 0xc2c20a866b0316)) (q (w 0x16fc37386b703c6 0x1994169879d06fa 0xc3c3308a810e1e 0x58400480a706ee) (w 0xfec3c182bd0486 0x1c8c28a866d0cce 0x5c18e86690172 0xfda0c5c0410cae))) (q (q (w 0xc3e29781e38962 0x22943d6825906ce 0xb5c16983dd14ae 0xe641e2866504ba) (w 0x199c1fd818b0cde 0x58400480a706ee 0x19b4121831d0cd2 0x9140e781bb0a2a)) (q (w 0x195c00b80b90e46 0x62e3c180ff0082 0x9741ee8a9f14ad 0x1fc01384ae8f3b) (w 0x16d4397855f0be6 0x15ac5118321060e 0x18e43358661036a 0x62c24b8489092a)))))) (q (q (q (q (q (w 0x81c29d8783057a 0x2e439182450416 0x9e0208657002e 0x1f7c0c5c5ab060d) (w 0x19842b58a230642 0x1e0e24485ab8cd6 0x18e4338831d0cd2 0x82c4f08937034a)) (q (w 0x1f2c0c0804d057a 0x10c41218245004e 0x2402086570e46 0x1fee0b080170172) (w 0xc3422981890829 0xc2c2d685af0f52 0x199c54083fb1446 0x19a41bb86610ff6))) (q (q (w 0x18e428a866d063a 0x82c4f08937034a 0x1f2c0c0804d057a 0x10c41218245004e) (w 0x2402086570e46 0x6260b080170172 0x119c19d83d302c9 0x122c38c866b0cca)) (q (w 0x60402682bd0312 0x9c4f087cb0ce2 0x90c33682470862 0xddc29d8515048a) (w 0x58405c80090e46 0x195c00b831d0cd2 0x1ff428040278082 0x1dec292404d8802)))) (q (q (q (w 0x1d541128623098e 0x119c22783d30bce 0x59602086570a76 0x19bc1c984d50d65) (w 0x8944e388370982 0x19c44f080a70b7a 0x25d4332833b02ca 0x134336866707f6)) (q (w 0xddc025815b092a 0x9c0a3848b0cd6 0x584004831d0cd2 0x195c00b80b90e46) (w 0x7940e541818082 0x62602084c70982 0xe541cb827d05a9 0x18242e0883706fe))) (q (q (w 0x34c0c4c33b0312 0x29c2b182c3076a 0x2784096803103ee 0x199419d81650ce2) (w 0x113c23585c912ea 0x19b41fd81810bce 0x24025815b009a 0xddc0b080b90e46)) (q (w 0x9c0a384950cce 0xc74334848b0cd6 0x72e0208657002e 0x20dc0e183970a71) (w 0x2741e785c10112 0x1354260860b0c12 0xf341d881890a5e 0x11ac0e5845308d2))))) (q (q (q (q (w 0x6042f3844f08ca 0x59433889e1025a 0x25d41fd86650676 0x19ac333804d0cda) (w 0x29c1bb848b092a 0xc418e866903ee 0x9c0ad804b028e 0x2e439181610012)) (q (w 0x2260208657002e 0x18e4053811b0ec9 0x1994162840502be 0xc74334837712ea) (w 0x122433580410cae 0x12c25c86f90cce 0x5c05c8009004e 0x596044866102c2))) (q (q (w 0x9041e9824710a9 0x5944f087cb0ce2 0x199c19d84890cd6 0x12e44ba86f90cca) (w 0xc7433483770a76 0x24013815b0096 0x5c05c872302c2 0x22433080410cae)) (q (w 0xdec26a8a1682cb 0x16f43378399051e 0x179c10a89df0d4a 0xfe420f8073114e) (w 0x29c29d83af13f2 0x22433081470cd2 0x594336804d03b2 0x1c8c004802702b6)))) (q (q (q (w 0x58400b831d0172 0x226020865706ee 0x19941e483dd1085 0x594336804d0112) (w 0x24013804b02b6 0x5c05c831d0e46 0xddc020865702c2 0x272c0bb8104802f)) (q (w 0x112428a88e10236 0x13624788a2804f 0x231438f83ed0602 0x27643b781050236) (w 0x38c07d802706ee 0x2260208657002e 0xc00280710099 0xfb4004404d81c6))) (q (q (w 0x5dc12281d702c3 0x224026816594fa 0x38c07d8377004e 0x13600b80410cae) (w 0x174a044c0e302c9 0x1d5c257833d084a 0x295439782110be6 0x19ac2b582550642)) (q (w 0x574243896b0486 0x1bc38f88a30c72 0xc00280710036 0x16c1bb853b0112) (w 0x195c071801701f6 0x13420186670082 0xf7451887888113 0x9140e7825d090e))))))) (q (q (q (q (q (q (w 0x3ec03888a30112 0x195c0718003002e 0x5961bb80050082 0x6c0b282370425) (w 0x195c071801701f6 0x1eb43c441658082 0x218a0c0c3dd0d42 0x626020865708c2)) (q (w 0x15ac33784d7018d 0x109421e843f0cd6 0xfc41f985370576 0x1f2c0c086710312) (w 0x18e40b289830482 0x7400a871f1146 0xc002807100de 0x3ec02d83770a76))) (q (q (w 0x10432b80e3002e 0x83a00ac0890cda 0x248c04d40c7843e 0x2343d0845d05ee) (w 0xf744318789069a 0x272c08280c704ba 0x29f40b081d7048a 0x3ec1bb8089002a)) (q (w 0x10432b80e3002e 0x14540ce8566802b 0x13400a81d90892 0x10432b80e301f6) (w 0x20043944015802e 0x195c07180fb002a 0x1d7a026c0170082 0x20ec02680990926)))) (q (q (q (w 0x1ca438a80fb00d6 0x195c0718017002a 0xb5200ac6650082 0x1f442d80ab0546) (w 0xf441e78399138e 0xee406b80eb01a6 0x157c2e385bd0766 0xc1c2da85ad0b5e)) (q (w 0xb52026c0150676 0xf3c06b80d30156 0x16f41d983b9106e 0xcec2d685af0b8e) (w 0x226244866680fb 0x19ac1fb83931046 0x54026831b0642 0x19a419081f0809b))) (q (q (w 0x225a046c015058a 0x199a04dc4590e1a 0x35e04d80d3891e 0xb1433480150732) (w 0x136026808d002a 0x23600a851f0ccd 0x18e424b80eb8602 0x136180804d1446)) (q (w 0x94c11c881b0209 0x1a7c33886a704aa 0x14ec391856b0732 0x12443348639002e) (w 0x125433380410cae 0x122c33584990e52 0x159a0b0c04d0cc2 0x58407d871f03ae))))) (q (q (q (q (w 0x5c0208657092a 0x13433084990e52 0x5862478668809b 0x61c24b80eb0ded) (w 0x23624b808c81d7 0x171426086bf0ce1 0x172c2e4879b044a 0x59615e82f70772)) (q (w 0x14cc0c0c3d30ce1 0x9c428582390e66 0x1fac18c82110426 0xc941fb839302ca) (w 0x1c8c06780150676 0x1244334801701f6 0x3ac39480410cae 0x122c335804d0cde))) (q (q (w 0x1f7c42c85f482cb 0xb3c33884d507a6 0xc6c07c832711d2 0xfec0b2833d07ee) (w 0x122c334866b0ad6 0x5419d853b0922 0x19bc07586670c72 0xc8404d4165809a)) (q (w 0x29ec132866b0313 0x2a042ef80630cd2 0x2c0b286611446 0x195c07d80cf0e46) (w 0xcec00b83770082 0x199c0758639002a 0x10c50e831482cb 0x195c3918009008a)))) (q (q (q (w 0x30c1bf41cb8082 0xc842d7809b0b7a 0x19a4243866b14aa 0x75c38f899100c6) (w 0x199c0b2805b0ace 0x5c1bb80410cae 0x3ac39480150676 0xc840c584ae8137)) (q (w 0x15ac16284250cd6 0x7438f84230912 0x16c29d80050036 0x59608d85d68187) (w 0x5944f087830ce1 0xddc18082c500ea 0x123c33480c30e46 0x195c00a86390e52))) (q (q (w 0x125433040c38082 0x123c20280c302cb 0x3ac026866f0136 0x1c84335404d8972) (w 0xb142e584890dce 0x12543308a2300b2 0x19a402680fb019e 0x3ac31c809b091e)) (q (w 0x541d780170676 0xa342c78180809b 0x27e40058a230802 0x33c06d87230242) (w 0x541d7837701f6 0x195c0ec8449020e 0x9a005c0170082 0x11240ec85670242)))))) (q (q (q (q (q (w 0x9e02086570e52 0x31c10e81050016 0x18e439481d9041e 0x2e0208657002e) (w 0x1c4c33883d310f5 0x13342d684d509c2 0x18c19083310b42 0x199c20086690cd6)) (q (w 0x2c24b8493091a 0x13433680150a76 0xa9c282400b8602 0x1b9c30880cd00be) (w 0x170c2df85b90aca 0x14ec13c806306fa 0x2b41b08399002a 0x19bc3238729155e))) (q (q (w 0x1c8c08e81668137 0x89c3b7899301be 0x112410787570266 0x26c020865703b2) (w 0x19c204dc445002e 0xf4c1ac845b0e8a 0x36c15f860d099e 0x89c3b781f31326)) (q (w 0x764224820f0266 0x195c00a83af06ee 0x19a406480170082 0x134336800b0136) (w 0x2a6204dc6d50017 0x76422489f90242 0xebc1bb80db0136 0x19840208657002a)))) (q (q (q (w 0x5c026866d0016 0x1c5401380fa8137 0x19b400586610136 0x1772005c017009a) (w 0x9e107817703de 0x764224851511c2 0x26e0208657009b 0x195c12280270481)) (q (w 0x1c3c33040278082 0x292c00486670f8e 0x195c0ae815b0cd2 0x26c33680150082) (w 0x266453540c7802e 0x75c11b80c7003e 0x9c10280410cae 0x14b430240c7802e))) (q (q (w 0x1c7c022825d00c6 0x464333800901f6 0xcec00580ff0236 0x5400b809b0cda) (w 0x32602086570486 0x15ac33483210c05 0x18e40e5866f0cd6 0x1c7c00d85831262)) (q (w 0x3ec1f883f3131a 0x9540bd8671109a 0x90c06487cb0306 0x73c0eb8205018e) (w 0xebc0208657004e 0x19b400583cd002a 0x199a013c0170136 0x19a4202870f0186))))) (q (q (q (q (w 0x233a061c66d002a 0xfc4061848f090e 0x1f2c1138255109a 0x541d780410cae) (w 0x19a2063c00b03d2 0xa6c190848f04ce 0x158425b82bb0cd6 0xfc429686f107e6)) (q (w 0x4e40a0813f04ba 0xf341bb80c701fe 0x54336833b0016 0x31e180805b03d2) (w 0xe6433581890ccd 0x117c33784870846 0x3fc10f81411072 0x30a064c04300b6))) (q (q (w 0x324082822702ba 0x90c0218009003a 0x3ec4c6871f018e 0x231404d866d002a) (w 0x84c0f480410cae 0x9e00b80270422 0x5c38a808d0cd9 0x23da046c0270e52)) (q (w 0x9c394883b0342 0x3ec0208657011a 0xafc2244027802e 0x10432b84930e52) (w 0x9c00583cd002e 0x27e40908400811b 0x5c1bb81d90892 0x9c06d8015075e)))) (q (q (q (w 0x5e04680410cae 0x1b9c2d0831f00bd 0x541f580630b96 0x9c067800b079a) (w 0x1b5202fc08d0cd2 0x17c1b04063802e 0x5e00b872900c6 0xebc1bb830100ed)) (q (w 0x1c8c00583cd002a 0x5c0208657004e 0xc6424883be80bf 0x19bc24588ce80c7) (w 0xa0c47f86f10732 0xfcc24a806304e2 0x17c330871f07e2 0xcec1da85c90b7a))) (q (q (w 0x36c39180170cda 0x2c1e68027019e 0x2e0208657002a 0x1ca400ac5cf0421) (w 0x2ec06d80830932 0x10432b87230cc2 0x2a6a00bc00b0cc6 0x10432b87230176)) (q (w 0x1722013c00b0cc6 0x124c02c86671042 0xe4c198866b092e 0x2abc1c78391091a) (w 0x33c29d87ed0cde 0x2ec00b830101c6 0x195c00586630e46 0x9e39480270082))))))))) (q (q (q (q (q (q (q (q (w 0x6bc1f888170715 0x2ec06d801480bf 0x38c02f8026802b 0x5400b83010176) (w 0x2c33180830e46 0x2672013c0410cae 0x16431485c903f2 0x195c0718665019e)) (q (w 0x19a41fd83010082 0x1fdc2ed89b080bf 0x2024337817d0642 0x19b41fd805f0662) (w 0xa1c13886470602 0x124c33482910cce 0x1c8c00a8729004e 0x199400586630106))) (q (q (w 0x5c020865701c6 0x19bc55787b880bf 0xdcc40484cd0726 0x171c35280590662) (w 0xc844d885ad0b5e 0x33c29d848d0cd6 0xc04071866501be 0x19a41438271002e)) (q (w 0x5439484930802 0x1c8c01382910106 0x2c33180410cae 0xfd4029401580be) (w 0x16ac17e83f10606 0x11402d8639058a 0x278433883d313b2 0x84404d89cd0236)))) (q (q (q (w 0x17dc4e78075017a 0x20c52f8a770602 0x198c33280150d9a 0x5e02086570016) (w 0x278400b81cb0cd1 0x8440ac89cd0236 0x273c03a80bd0136 0x297c53b83010bee)) (q (w 0x198c00a86cd0106 0x5e02086570016 0x1b6c49a80ff1489 0xf241f883dd071e) (w 0x1d402280171512 0x84404d8301139e 0x56452f8a770d9a 0x5404185f7017a))) (q (q (w 0x10432b800b0cc6 0xc0c28b8348802f 0xc4416983c7099a 0x240c2d180f1069e) (w 0x1d844c180030e4a 0x67c04c883a804f 0x20c013893d01f6 0x5c3948761048a)) (q (w 0x195c0058663002a 0x1db433140278082 0x5440040538016 0x5c02086570e52) (w 0x14a02fc01501f6 0x1ca400a805f1526 0x14e0208657002e 0x3ec38a84970fa9))))) (q (q (q (q (w 0x1ca40058663002a 0x3fc094405f802e 0x7fa03bc935126e 0x18642c885f9128a) (w 0x2abc21384ff0c3a 0x135403b84e10cde 0x125c1888667099a 0x2014481866b0daa)) (q (w 0x3dc49e815f091a 0x14ec02f80a70176 0x195c0058663002a 0x5c39486470082) (w 0xfda02fc0530376 0x15bc24c807905f2 0x240c03b84c90926 0xe0c0af848d100a))) (q (q (w 0x20ec07d80bb127a 0x9c029805f0132 0x20c00a80170e52 0x10432b800b0cc6) (w 0x202c46e856e8017 0x5e19d8124802b 0x1e22013c48b0b4d 0x121c2d340539132)) (q (w 0x1e61628a7480bf 0xde424584891501 0xe94331833b0726 0x20e39a85a70056) (w 0x16ec2e380790765 0x19c433483d30106 0xe94331833b00be 0x1e639a85a70056)))) (q (q (q (w 0x1f4a041c96d06b5 0x13a046c5a71446 0xf1c3c48639019e 0x123428d83310156) (w 0x16f4226837906fa 0xc2c2d685af0f52 0x23447e8669057a 0x12e43338a8107f6)) (q (w 0xe9433183930056 0x14dc338805f0cd2 0x1cd41d580790cca 0x169c24486610b4e) (w 0xcf403c866511ce 0x169c01584b9074a 0xbd416f404f8e6a 0x1e60c8863880bf))) (q (q (w 0xc6c19d88491361 0x13941fb84d50cca 0x13c25c88bb0a1e 0x198c013866104f2) (w 0x19a4244866707f6 0x1cd42d3802b090e 0x14dc42b8664811b 0x109425983f7079a)) (q (w 0x199c33483fb011a 0x19842448487117a 0xac25c8663004e 0x9e02787350b4e) (w 0xccc4d1886707ed 0x23624584890fb6 0x79413d810b02a9 0x8ac01b816f010a)))))) (q (q (q (q (q (w 0x1304263840f0822 0xc341dc8073089a 0x16bc2e387a90efa 0x26e16283fb0b5a) (w 0xac25c88bd0119 0x169c39a804f004e 0x124434d887c804f 0x1cf407c83f707ba)) (q (w 0x3e41fb8aa7004e 0x23a2015c0270916 0x1cf4013804f892a 0xae1d2802b0916) (w 0xac061c48b0e79 0x126424581b48057 0xdc41f1886a818f 0xc040138327064a))) (q (q (w 0x1b82064c0c30916 0x9c28c86630676 0x127c34c831881d7 0x1e6c0c7844f00b6) (w 0x182c30387090d6e 0x7bc08241218a76 0x1b7c16385130253 0x48426084d50afe)) (q (w 0x1bc41fd8563057a 0x19a433586670dc2 0xf340a380270a32 0x3ac24c863907ee) (w 0x2884336415987ee 0x18e42b5815902fb 0xfdc1f184010932 0xac06180c90916)))) (q (q (q (w 0x3262488495004e 0xe401f897d0631 0x6140b584950006 0x144c2c185170a4e) (w 0xe62b783f707ca 0x149c0c2803b00ad 0xe412a82430a26 0xf94064802b036a)) (q (w 0x9c061848b07ee 0x2b0a01cc4910932 0x1bc20acc95b10e2 0x30c01c81051436) (w 0x30c48383f7004e 0x16443c54039804e 0xdfc24c85c30c72 0xa04336866701d6))) (q (q (w 0xaec39d80ad04e2 0x30c29d813f0282 0xac3318039042a 0x4fe1fb80270de2) (w 0x13b40f78491058d 0x30c323813f020a 0x277c24580270072 0x2b0a01cc0390186)) (q (w 0x4fe32b897b07b2 0x24b4121871f00c5 0x119433680eb027e 0x126431c85310c3e) (w 0x143c21a82ad0802 0x19941f183cd0602 0x18e013849107ee 0xec09082430c59))))) (q (q (q (q (w 0xfec02b84c1007e 0x1bdc3338697030a 0x125424c80eb018e 0x135427085270cda) (w 0x324015830100c6 0xe4378866b07ca 0x122c1fb84910cd2 0x257201fc0c3004e)) (q (w 0x53c4a7855900b6 0xab437b869701b2 0x95428784990cae 0x19a401f82470a56) (w 0xf3406183010922 0x9c37886650cd6 0xe624583f70072 0xc04245804f06e1))) (q (q (w 0xe601c80c3004e 0x1acc28988d90251 0x9c27583df0a66 0xfc1ee89fc807f) (w 0xe60618039004e 0x122c01fc3ab0e79 0xcf439e404f8072 0x18e01c82cb0916)) (q (w 0x25c412b81ed099d 0x2804547847d10c6 0x224c13788d709c2 0xac39e83dd0752) (w 0x18c013804f0072 0x12ec1bd40638916 0x87c3238111015a 0x14ec10a81ef020a)))) (q (q (q (w 0x1cfc1bd40c38e7a 0x32608880ad0822 0x84410680a705d5 0x144421280c90c8e) (w 0x14bc23e80c3109e 0x9c1f2873d0a66 0x2a72061c33b0cce 0xc6407a871f00da)) (q (w 0x195c05682710c8e 0x17040a7883711fe 0x135426086090242 0x19b419d83fb0186) (w 0x19a420086971442 0x124433384990dee 0x9c07c83930602 0x198c02783a904de))) (q (q (w 0xe403186650056 0x19ac24a848b0e7a 0x41c541406d8916 0x17043238411106e) (w 0x181c30480c90d6e 0xfec3d784c1093e 0x199433386690676 0x135428586630cd6)) (q (w 0x19b417b82f50a5e 0x10041d48a2104de 0x122c24886390e7a 0xe4c01580270932) (w 0xaf4031804f0072 0x127c226402b80da 0x12540154039881e 0x1994510874a8057))))))) (q (q (q (q (q (q (w 0xfaa027c663004e 0xac33040638b9a 0x30e1f7802680db 0x191a064c5b706dd) (w 0x218404440eb815a 0x1b41c9855708ca 0x198c064866d0cd2 0x121c3828665073e)) (q (w 0xac1b6826d06ce 0x8c2064c3a9004e 0x2292090c17302de 0xf341d9413f87ba) (w 0x16ec23285c70aae 0xb1444b88610676 0x199c331813f0cca 0x19841c980270606))) (q (q (w 0x22820b5c6690056 0x12240b5417387ca 0x3240138173090e 0x60619e816b8cda) (w 0x130433383fb14f5 0x19220c4c5bb0efa 0x41409880ad0422 0x844327419f814e)) (q (w 0x225c0828131015a 0x62404080a7033e 0x206331802b0676 0x212c1fd89d70b75) (w 0x1aa433a867f0d06 0x84444c8239014e 0x6ec08281311476 0x88a0c4c17b0ea2)))) (q (q (q (w 0x222c0028007012a 0x1c2c326419f8056 0x14c12b41cb9472 0x69c31c81cb00a7) (w 0x21d40bd80810312 0x22bc26a850b0a0e 0xf943cf8535091a 0x604013848908ee)) (q (w 0x324336816b074a 0x1b413c802b0726 0x6260b583a50cc6 0x2040c480530d01) (w 0x141c285887502f6 0x1e7c29a848d09aa 0x12241f28477115e 0x3241c980270302))) (q (q (w 0x121c0b583a50cda 0x206281866e80a7 0xe4c2bd87030c22 0x14ec013852f09aa) (w 0x12e41168647155e 0x12c17f416b80a6 0x33c3b98245007a 0x6ec26983310772)) (q (w 0x9bc21285cd02d6 0xac33082c50802 0x95c09b8141114e 0x110c07f80c9091a) (w 0x19a43cf82b5080e 0x14d406184b9045a 0x20201ec02700a6 0x229c557803d0c36))))) (q (q (q (q (w 0x13543cf839304ae 0x3fc21285350a5e 0x101c22181370282 0x14c25c822d056a) (w 0x8e412b403d804e 0xf4332894701e2 0x14d43cf80c9075a 0x110c07f8401004e)) (q (w 0x14c25c822d080e 0x91201ec089056a 0x95c06787731332 0x134c4a3833100b2) (w 0x15ec10081bb014e 0x15dc2bc85c70dd2 0x2abc32381110322 0xac51186670b6e))) (q (q (w 0x9c3cf853502f6 0x69c29d848d0c72 0x30c01e8489096e 0x296c02984b9045a) (w 0x5ec08281390262 0x12dc013879f0a6a 0x95a040c0c3007a 0x2a0438586470eb2)) (q (w 0xac51180810cc6 0x122433381a70726 0x41409c848d0c72 0x14c3cf853502f6) (w 0x30c01e84b7004e 0x22413c870a807b 0x191c01586610726 0x19ba040c3030cc6)))) (q (q (q (w 0x30e02984b9045a 0xaf416288630cc9 0x1b9c364830b0cae 0x19842e185bf0e12) (w 0x1e1433240c98056 0xcc436c87050cae 0x16dc54080c906f2 0xac33083930912)) (q (w 0xc0c33184650cd2 0xf423b86390102 0x104a040c053004e 0x86404e82c90216) (w 0x334065830b09f6 0x1ec2b286e70d6e 0xdf42ae85c30b7e 0x1ee0d4802b1502))) (q (q (w 0x1994307890b0f49 0x95c299856d0e0a 0x9c10984490cae 0x276334802b0cc2) (w 0x15344a9824901f9 0x1aec01881bb0cae 0x4cc08c8009041e 0x29e4082809d020e)) (q (w 0x18e4334802703a6 0x2ac05480eb0a76 0x6ac0d4807b014e 0x12242db86671502) (w 0x18e40618a230102 0x19a401586610726 0xc0c331847908ca 0x8b4013803d08ee)))))) (q (q (q (q (q (w 0x121c24680530972 0x2394510403d87e2 0xf439e83a9074a 0x14e1d78445004e) (w 0xe4c0158a8110b5 0xf439e83a50cc6 0x2140aa407b858a 0x114c115816f001e)) (q (w 0x218420a8033078a 0x1a243ca83fb04f2 0x16fc3cd86b70dce 0x16ec2e383b90efa) (w 0x3e162833b06f6 0x3c25188610ccd 0xe4c015849700f6 0x14c336833b030e))) (q (q (w 0xf439e83a50cc6 0x209c02d89f6801f 0x3c05383611046 0x198c1c980530cda) (w 0xb1401e873d074a 0x216c139807c801f 0x19ac5118321060e 0xb1417383930056)) (q (w 0x198c19d800f0c72 0xea401f826f074a 0x19aa019c03d0e7a 0x17ac2d98731007a) (w 0x288423283f9089a 0xac019866d0aea 0xea413783e5074a 0x9c01e803f0e7a)))) (q (q (q (w 0x3c31c82c5075e 0x941388304801f 0x1cac2cb81070dce 0x3fc0e387a3005e) (w 0x2419080eb0c8e 0x3744dd865704ae 0x198c07980f50f12 0xb4c15e866d0cd6)) (q (w 0x14bc285879f1126 0x14d435480cf048e 0x9bc1f283a51546 0xf401f873d0752) (w 0xce0078665004e 0x216c5408a4f0105 0xf041ad80050642 0x224c15e80330662))) (q (q (w 0xe9433183930056 0x1cf41d4826f07ca 0x9c0078665007e 0x1002019c03d0cd6) (w 0x7bc3968511082e 0x1384071880703da 0x28042ba82f70792 0x1cf41d4826f07ca)) (q (w 0xcc013803d007e 0x3e222800f0cca 0x18e4511832101ad 0x198c1c9802b0926) (w 0x2254332866d0cd6 0x9c1f284730aea 0x1cf41d4826f074a 0x1b40078669007e))))) (q (q (q (q (w 0x1c341bf400f807a 0xf60e386568067 0xfe015853b1449 0x191c07581c70405) (w 0x129401f8639107e 0x1c242c8830d0826 0x2a0406285b50b5e 0x123c33181070cce)) (q (w 0x195c170838b004a 0x38407983c10012 0x14ec07a80dd01c6 0xaa415982bd0cd6) (w 0xcbc158873b0cda 0xf741fb802b05e6 0x14e013873d001e 0xb84110804b133d))) (q (q (w 0x124c4c684ed017a 0xd44157850f071e 0xbcc013800f0056 0xc1a03dc2a90562) (w 0x16c54080eb0066 0xd6c041848f0346 0xc6c03d8663114a 0xac439d82bd09de)) (q (w 0xfdc01582f3065e 0xf1c198873d001e 0x1ee01383dd00a6 0xb6c00280750105) (w 0x1cec27788a506b6 0xfdc179832f0562 0x9c1ee802b0e7a 0xf4323407d801e)))) (q (q (q (w 0x2f426281e1048a 0x143c1c784d509da 0x16b43be807d06a2 0x288c3e78307028e) (w 0xcc403d86390d2e 0x1cec3368053078e 0xbcc19782b10552 0x1cf4015853b057a)) (q (w 0xf741fb831b0cd6 0x16b201ec00f004e 0xc2432384d512c6 0x19b41388a41059e) (w 0x284c444838f0da2 0xcc41fb831b0e7a 0x218c32b80f30786 0x24941e480e10012))) (q (q (w 0xac31c8a23007a 0x14e007802707ba 0x1cf44ab88c9100d 0x1ee007802707ba) (w 0x1304123893b0c15 0x13541fd81c70a6a 0xb3c33486470fe6 0x124c3338a8b04de)) (q (w 0x224c44480530da2 0x195c004807b0cda 0xcc406780e101e6 0xf0c1e4892510c6) (w 0xf741fb84ef007a 0x1cf4007802b004e 0x1b9c4d88668807b 0x8bc0bb8597062a)))))))) (q (q (q (q (w 0x1e7c29a824704ae 0x195c06c81c7004e 0x9c4336831b0cca 0x226c13787f310fa) (w 0xfdc01584ef007a 0x289c0fe4053801e 0xe343ed80a70836 0x16443be84c50662)) (q (w 0x3b203dc5b50b5a 0x26c418486691446 0x288c0c7407d8056 0xc5431c8697028e) (w 0x206015853b0926 0x1fbc0a8802900fd 0x14ec31c86971446 0xf4332866b0056))) (q (q (w 0x141ae40298cd2 0xa424b8809052e 0x157c0e481bf0102 0x1f42da807b0e12) (w 0x135412a8105025a 0x14c460852f0a6a 0x21f413782710fe6 0x255c277866d1136)) (q (w 0x9c29d83f70636 0x1994335800f0056 0xa6323873d007a 0x19a416283fb0071) (w 0x1c243d4830d0102 0x1f42da85ad0b5e 0xab4190850f0a4e 0x19b443e866704e2)))) (q (q (q (w 0x1bc41f181af113a 0x19ac007802b004e 0xe639e803d0cca 0x26404b89a1052d) (w 0x15d41ae8005000e 0x1b441c6826f0fe6 0xa405e84ef071e 0xac013803907ee)) (q (w 0xa601e873d001e 0x3ec10982390a69 0x2e400e80231166 0xe615482950526) (w 0x14d428482551475 0x108c04f81050a5e 0x123c202800f119a 0x15f41834053804e))) (w 0x18e434b8a23007e 0xb140298107023e 0xc84015848f0cd2 0xa7)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30829600828698431366184966),(5,63),(6,56831271426894235342291427456484769871),(7,1777793),(10,76473745663672971351752855),(11,38689869393186286123597850),(15,6899911046515666509959),(19,2064513),(20,1080982121625952335),(21,1695873),(25,1508753709428424726),(28,5132048864037627629852492310306999),(30,131956093231183),(31,1360158009187491878),(32,516155),(38,1094477526070411414),(39,75263971181234363581866067),(40,9335174031210079281335),(41,338961451387347864572846328591620802043983),(44,12766200861180406939674),(47,995415378242396298),(49,15827788350986566361114),(54,1056846),(57,13355924648408021327914),(59,623978908260229533159916683398),(60,11142617080943813640206),(62,12323006055623059693638),(64,91282828668014896346046577),(68,1974374),(70,1121528812863676616),(77,829454586886590367537233018959),(80,72540272011778416244547622),(82,806229005225246854),(98,12323415951908559994950),(99,1695921),(105,1925222),(117,12214525975),(118,1925166),(119,1099011914909573335),(124,14228791503),(134,13208413748962376736809),(138,1035947225669755014),(144,1414190210337841178),(146,4722780864068645797914),(148,103916265373864),(149,1035929630799093894),(154,8486326530506415587462),(158,1139547611231822045),(159,626470808524551736640463814860),(161,9298280542513307254996),(168,32340684347767820887670790),(169,13355924648406880313355),(172,287236849126132929328277053495),(176,1892458),(178,1892430),(185,1139547061408899277),(190,76473745587107379573063794),(197,1661872248267030542),(198,4722645732437975711782),(202,465521978879489530049099808910),(203,103366643605651),(205,100617193644179),(207,8929075412072568045697),(215,1094496220117393614),(218,16107577518),(219,136903694131305),(220,131953543487656),(222,11585118260682304167978),(224,986403780873633931),(230,36272091640008663909163026),(232,968375087236817043),(233,1139544311555612853),(241,132507057750232),(243,1139547610090455154),(245,103916131229862),(246,139102986346675),(248,1925232),(260,8597218685024632193230),(269,36573105438660073663922220),(274,3449203),(276,8965964399368870363290),(278,136905371951218),(280,1414163272302936090),(281,886401642303830731208834768966),(282,1414162721943142426),(286,950362337122140307),(293,1139531665762648237),(300,131955691249870),(301,38689869460746876463071270),(303,8633923006042299809964),(304,76171477315281164759916679),(307,32342160285473544417697806),(315,6936839127603273488371326264623110),(325,1040450275608486035),(341,995413729243398294),(343,136903225057464),(348,12323506031598225711118),(355,9335151511563211866284),(358,1914089222441615402),(359,9187577558973267247304),(360,129207314784410),(362,3099395317538511470598),(364,15436898479),(375,1040449725516931207),(381,1139513522210095274),(382,534855082268526168386226962446),(385,14564384972),(386,1504246261309063238),(387,1504246261309063182),(388,1504246261309030414),(389,1504245711217672206),(390,3449191),(391,1139544862318362840),(392,1859759),(393,968389382498336903),(394,1090000867967975594),(405,16174973137),(409,8486497688185728516296),(414,16711885004),(415,34759827421229969580310534),(417,118207567044679),(421,8966171583096624423118),(444,1540279456911474758),(445,1540279456911474710),(446,1540279456911376406),(447,1540278906820018198),(464,136903762043084),(473,1558296054712647754),(474,1558296054712647706),(475,1558296054712582170),(476,1558295504352788506),(500,4612194984014522073136),(501,12765628834750780792858),(502,599229175598796675348692066443),(518,579425458040067128680260427835),(524,75264635376620353927921863),(526,75264598429064819509657769),(528,76473708765686721662124212),(535,4612194984015730008106),(537,1121528813870317752),(544,8855486620552029077654),(547,1099011915244781735),(548,1094477526070509718),(554,9150679538086008168583),(555,9335174031210683580598),(556,12322888959833724805134),(559,124806113878154),(561,13577380161131920351280),(573,542274261241364605049249054859),(578,1135039063399309484),(623,136901546647641),(628,1139544311555596466),(631,131955691233486),(632,9335169527061702738093),(634,9298262528113656627335),(640,4929195050789858443869563278016651),(646,4706088545754927845858890942316695),(650,1094477526070542490),(667,14832853192),(668,3099395317540793450536),(670,100615649910926),(671,28992077886),(675,213856219643910),(676,12282159242),(677,1747430194484248616),(679,224851335921670),(680,8966085996559346000006),(681,139104059367485),(682,101717040849064),(683,9335169527061367455961),(685,3547451),(691,8486326530506415587471),(692,218258695880776),(693,16106528815),(694,136355885244595),(695,1139547611231617208),(696,38689426536200734379425806),(697,1094478076094898315),(698,1139547611231781084),(702,2744623),(704,1914089222441812010),(706,13577587331113430081616),(707,134705007009964),(708,842274846687953050),(709,963886330949066886),(711,9335147005211651268781),(712,3547447),(713,113643749973274493660618808),(714,576493741612089370),(716,1089990971020664967),(717,14020088512500852293692),(718,8634008574435555172495),(719,118761216123083),(720,100949254004974105169363023),(722,11585690314051038887983),(724,118207835955342),(728,38689574240771459292577806),(729,3514703),(731,1974499),(734,3449175),(736,3514711),(738,13356005721448725102666),(739,3416411),(742,3514715),(744,2842959),(747,5050891987919620723782104919621766),(748,1121514518809747640),(752,76473745654669070766309552),(753,1139539913039519898),(754,972895731307700371),(756,32342381650910976496230442),(760,37480832969660159670714408),(764,3481969),(765,4612231017210124419128),(766,4722645736836559159318),(767,73450914547251691101208776),(768,133605831188693),(775,12323478996806590316591),(777,12618554794363924963350),(778,128658296430691),(779,1139547611231781052),(783,9003105606939157643476),(784,842273747041968275),(786,4612231017210392854588),(787,576493741612023834),(789,4722875446807444832303),(790,102261762416683),(791,38690238436166247341850686),(792,28186771518),(793,28455206974),(794,28723642430),(795,972895730502393991),(805,1117010367546597430),(814,8855473083357954695207),(842,1094495120471548102),(843,11677868081),(846,23287824446),(848,139104597270716),(849,4722911482202137542712),(853,842273747645841542),(854,15680786418221728710703),(855,38690090808156165465628710),(856,27918336062),(857,136905573990569),(858,38689574245281106435366974),(859,3481959),(860,4722780864068108902447),(861,73450729886136376067539078),(862,4464634545523806371902),(864,91277699689437103546294314),(865,35063091961364546388115530),(866,1094478076094898346),(867,1040455772025438313),(868,11142315338119512449038),(869,1094477525801844870),(870,118209782169742),(871,9298276039463032791218),(872,118211527385238),(873,93694038682141518159069203),(875,118211594494102),(876,1094498968359362743),(878,134702591033512),(879,139104596893867),(880,14832074842),(881,1139547611231568050),(882,576493191252230170),(883,3481935),(885,828762948495360138),(886,9150404786065024368662),(887,36573880323514957748928556),(888,16980353224),(889,3481903),(890,1695790),(891,639022),(893,76473708734152178757460168),(894,136903627784342),(895,14698111110),(896,1695856),(898,8634067138824709456076),(899,4722830383871055749134),(900,3547439),(904,1139531116342476954),(906,113811198787734),(907,37783101309053013345140784),(908,8929210537655454359691),(909,120409073827982),(910,986407080079843475),(911,9799065678),(913,12550627462),(914,96217603424395),(915,102816082477195),(919,3383631),(923,9335174032310597918936),(924,1139547611097399480),(925,1139547611231748312),(926,16644964481),(928,1892398),(929,91269532426297),(930,139104530301141),(931,990912328639307915),(932,8929260079443331440723),(934,133055537406035),(935,13208413754460270542886),(936,8486331036855090684078),(937,972895730905047175),(939,16644513965),(941,1035943925054292115),(942,2170443156859309931684232843091982),(943,8634062630277010899082),(944,986406528444915883),(945,120409141239986),(947,41376927422658410936198717563786805270),(948,134702725243050),(949,38690090848697359949873208),(950,14429642890),(952,1040449725517127830),(953,8633918497494601515146),(954,1135009922515615898),(955,1504258905759932423),(956,1918659564040838266886),(958,3416435),(959,1099011914909311159),(960,91277847263391892178780174),(963,69521167655635012883234963),(964,120960977617083),(965,93695551328666912121282582),(966,13208332681418425950255),(967,113643749955255696299327544),(968,1053958323832209555),(969,1117027414004408500),(971,102814740267142),(972,990912328974688403),(973,3481963),(974,2698716878978810755363339769848559630921384075),(976,9335169527061367455956),(979,57125729955436995786694682),(980,3416427),(981,139104060145781),(982,1103514963975757970),(984,4722848401019082522671),(985,120409074057386),(986,13577366650333306880080),(987,977399329055998120),(989,132505916866767),(990,113809789468811),(991,11437499272096421175334),(992,14020088508102268911676),(993,4612194984016132833342),(994,1925198),(996,4722888963654916128830),(997,842273747646120104),(998,9298276039463032750258),(1000,118761685926023),(1001,1974318),(1002,8486470663288824971407),(1003,8486470663288824971398),(1004,118211393167510),(1005,8486475169637500305608),(1006,1121523865061089449),(1007,13577366650333239574576),(1008,4929066279031579836464804787617818),(1009,118211594215559),(1010,13577366650333239566384),(1011,13208386729563971436582),(1012,9187577558973267239112),(1013,936862535503896711),(1014,136903963369680),(1015,72544182662975247513673770),(1016,8486331036855090659496),(1017,15906570445),(1018,1135041812513841332),(1019,13208413754460270772294),(1020,116010826260627),(1022,8966135536155247419546),(1023,1121530463808970968),(1025,4612194984014454964272),(1031,139104597410005),(1032,63145347830456800377835441619514777626),(1033,139104597409992),(1034,255041945181199821217651351566),(1035,133055739748507),(1036,7600842269375960531078),(1038,120960977576075),(1039,990912328303599755),(1042,133605831123122),(1044,130306692276427),(1045,626472622208523650349258932396),(1046,9335151511563212128460),(1047,9335147007963584700620),(1048,9298240005717674803259),(1049,129205167079563),(1050,38689869460746876731506730),(1051,12618090910408166268950),(1052,1053937981860438159),(1054,134156727500883),(1056,120960976576539),(1058,1121529912576630989),(1059,25569525822),(1060,1508769654561849426),(1062,138553297944777),(1064,8929061902373466005673),(1065,8929070911221921120426),(1070,968374537145409671),(1071,73148646198809848877400102),(1073,120960977551547),(1074,8892321555856643178700),(1076,4722848400468722704410),(1077,76473745650166570851860680),(1078,118761685434451),(1079,103366642786331),(1080,3039579),(1083,16175153379),(1086,8929206035155875692742),(1087,1139544311555875029),(1088,1932092624492609558),(1089,73148720008353628869181578),(1090,129207382007947),(1091,76473192009122789901680778),(1094,73146911988722182323912850),(1095,8929066404872709161106),(1101,1089990971021205705),(1102,8929264583050610270409),(1103,1666466566462398514),(1104,9335169527061703000269),(1105,599233709255209296722970951818),(1107,1094477526137757862),(1108,9187564045973885362352),(1110,139103053750487),(1111,1139544862318362829),(1112,8929061901822569136274),(1115,136905572950073),(1117,9298280542513307295960),(1119,1139539913106481325),(1122,842273746773524627),(1123,968376736504135827),(1125,27808651550416138681237526),(1129,8966176069101918019757),(1130,1094498968963309715),(1132,139104597278893),(1133,130306826453197),(1134,9335174031209609765079),(1135,1089984367172657233),(1140,9335174029561080512725),(1141,133605160050835),(1142,9187568539678377894089),(1144,73450766923757856256327884),(1145,73753441168080973772538068),(1148,1121530463137759433),(1149,1089990971155439762),(1152,111225898316026437949849648),(1153,8929066404873044705419),(1154,264950301641537240492568870991),(1156,73146875099735434166681735),(1158,15975159621799385546774),(1159,136903761993935),(1160,1135041812513890484),(1161,1121523863249158325),(1162,599232499111769452597506064552),(1164,108203325485551235583762502),(1166,120410617757883),(1167,102816485294234),(1168,981904030141407378),(1171,113643749955257346237980728),(1172,139102986313901),(1173,1121529913046163637),(1174,103366643761299),(1175,117659959222411),(1177,15975159617400802197518),(1178,138551150141612),(1184,114852675792886373519163437),(1185,69521315270132644193656966),(1187,1094498968963571890),(1188,1094498968963571893),(1189,73450582456316567458594962),(1190,13208386729564038815782),(1192,8929206034605582499975),(1194,1612398074918617126),(1195,9335174031209676865718),(1196,599232499111764944048062873734),(1197,111829918476942290041921591),(1198,936862535235256395),(1199,136905573081177),(1200,1878064824006098994),(1203,128107534688406),(1204,1121530462130905270),(1206,120410684416142),(1207,1139547611231699154),(1209,8929210537655118545042),(1210,8929210537655118815371),(1211,100615649869962),(1212,101167352037514),(1217,120409141239978),(1218,103366643761291),(1219,108202698242195238399959087),(1221,9335169527061367193780),(1222,11745247375),(1224,126458199138375),(1227,995415378779332754),(1231,833262149740863630),(1233,132505916866772),(1234,1094477526137757831),(1235,134156727500975),(1236,968389380350853254),(1237,604187283206913101444439933078),(1239,75264598406562216347639958),(1241,73148092724462484783751307),(1242,118209245298823),(1244,69521167655632812249342086),(1246,1508763056686776390),(1247,4908912642396202648349303235002568),(1248,13355929156955920621615),(1249,1085497259615461425),(1250,1121524415823773900),(1251,12618117945200271351830),(1254,599232500292500697545736077446),(1255,101167351849095),(1256,9298262516566905512115),(1257,75264635363083714307678358),(1258,37783101309053563033845808),(1260,8523238036351483216022),(1261,968375087236694151),(1262,9298280542513306992820),(1263,136901614297260),(1264,9334894775043940892811),(1265,38688983890914605919617038),(1266,936862535504150679),(1267,9003105611335123452051),(1268,8486430115490425069607),(1269,1139547611231748280),(1270,102266795712559),(1271,1094495120403939478),(1272,13208337187768711438383),(1273,27717009467),(1274,1121530463808970936),(1276,8966135553199758000274),(1280,1139547611231649980),(1281,9335174027911947329752),(1282,13872496542763753201720),(1283,950361788171845811),(1284,1089998668676251814),(1286,111829881547431942942285874),(1287,9335174029561348661427),(1290,138551150149809),(1292,108202661326189092844003375),(1296,76473745663672971553325268),(1297,13824811023),(1300,8965694149300797005883),(1301,1139547609419653304),(1302,8634098644228005576842),(1303,9003105606937009922230),(1305,98967926169768),(1306,108203104088588605979025455),(1307,1094498966950027442),(1310,69521167673662056447795350),(1311,9298276039463033053394),(1313,119310837670039),(1315,986402131471908998),(1316,1080992568866095151),(1317,1040432681274458250),(1318,1094495120403906699),(1320,284758551601751309691830812694),(1322,12322934004626561294350),(1323,8634067138824709456011),(1324,1035947767908229147),(1326,11142315349115366932527),(1327,968376736571383955),(1328,120960977592459),(1329,8855473103705027756171),(1330,69521167570066619963170950),(1331,8929174493463661822102),(1334,842273747041992851),(1335,968374536943911051),(1338,1974350),(1341,1974378),(1342,599229175598801197092744413318),(1343,73148683042805687247913099),(1344,126458200178759),(1346,133605830647955),(1347,109415387251655096578826282),(1348,599229174639565999459250823302),(1350,824257699399393415),(1351,139104597401805),(1352,120410416005259),(1354,139102718132424),(1355,1094498968694874259),(1358,626468388938756412872705859722),(1360,66801232157986431163744398),(1362,111610229284998),(1364,972895731106586825),(1365,113809789468807),(1366,27717009470),(1367,16644489273),(1368,1053963823470985419),(1369,118761685377159),(1372,37782879880570134352846890),(1375,1121528812863414441),(1378,1878051628255952955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537776 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec2d083fb1091 0x2042be807c80f7 0x6dc04d407f8642 0x1fc33485a100f6) (w 0x3c01586671502 0xcec33583210e7a 0x199401486630cda 0xe4029407f807a)) (q (w 0x3c015802707ee 0xf4332866b0e7a 0x99c51187408073 0x19a401c83cd00a7) (w 0x19ac190802b091e 0x1994331866d0676 0x14c3344039807a 0x256a029c02b091e))) (q (q (w 0xf34029408190e2 0x199419d866b0642 0x33c02c4053807a 0x16b432b85c7048a) (w 0x1fbc183875d028e 0x18e434b819f1446 0xac29d8535092e 0x19a4162866b0642)) (q (w 0xf43328027091e 0x199433680530676 0x198c03f8039007a 0x123c24040398052) (w 0x1c8c120405381fe 0x1d7409182050cae 0x19a42028a230846 0x125c23a86390d2e)))) (q (q (q (w 0x14a40298221020a 0xaa4157850f09da 0x14ec1fb832f086a 0x199439e802b004e) (w 0x1fcc3358321007a 0x149c47c4053801e 0x3c01380530de2 0x102425540538e7a)) (q (w 0x18e434b803f0982 0x124c384877d0be6 0x19a42da85ad0e5e 0xc8426a807b00fa) (w 0x12aa01fc4650676 0x1cbc24985f30d2e 0xf34482807d0cd2 0x143c21282b107ee))) (q (q (w 0x199c540826f007e 0x11943f9805311d2 0x9c336833b0072 0x199439e800f0056) (w 0xc840148663007a 0xfe44de40398cd6 0x199c5408a2100fa 0xf4332802b11d2)) (q (w 0x1cec212866b0642 0xfe013873d001e 0x1bc443587f31025 0x138401f848f086a) (w 0x3c01380390e76 0xeca014c0290e7a 0x9e419d83050ba2 0x44448685b48073))))) (q (q (q (q (w 0x191c10a8639060a 0x17642498271014e 0x198c43e87d70d9a 0x14ec25c835d0072) (w 0x3c19086650e7a 0x1bc41e682bd0cd6 0xc0138ab107c6 0x17c0248045000e)) (q (w 0x101c014802b007a 0x19b40d7803e80a7 0xf4015840700a6 0xf40158ab101a6) (w 0x29c1bf403f8052 0x3142d785bd01f6 0x226c3318a81009e 0x100c0248045057a))) (q (q (w 0xf416e82df091e 0xbcc13782b10e76 0xfdc01584ef0052 0x9c39e800f007e) (w 0xc3408887e68053 0x183c24485af0cce 0x18e4015848714f6 0x9c405e8647091a)) (q (w 0x3c3318389071a 0xf619d83310052 0x1ffc01fc2090a1d 0xedc2e8860e8093) (w 0xb1431c802b01b2 0x1ab42c6404f8cd2 0x191c55780eb03fa 0x6ec02786570db2)))) (q (q (q (w 0x18e4243840109a6 0x9e41e6853b091a 0x6bc33184890cce 0x3c01387451346) (w 0x19b401583af0052 0xa4198803d045a 0x22c0f680a2809f 0xf8c273837509a2)) (q (w 0xebc20388f280a7 0x268c293808906ee 0x3c336847100a6 0xcc401e8027009e) (w 0x6bc0f140538052 0x19b402780530cc6 0x3c01583af007a 0xbcc432403d8052))) (q (q (w 0x19941ee83c307ee 0x13e007802b004e 0xf60148331007a 0xa2029c9bf06ad) (w 0x12d454a405f8912 0x280c0f1407b8872 0x9c007802900f6 0x268c275880e80f7)) (q (w 0x199416286c280fb 0xa4116803d07f6 0x9c26a83dd079a 0x1f424386690cce) (w 0x9c007802900f6 0xa4244800f0a1e 0x1cdc21c881280fb 0x3c014807b00fa)))))) (q (q (q (q (q (w 0xbc401c407b804e 0xaac09686630be2 0x94c40b80f3020a 0x794298824504aa) (w 0x51c0a484650376 0x13042f4844d098e 0x103431c83fb0cae 0x1464244848d0cce)) (q (w 0xa425c8173093a 0x8942e5879b004e 0x19a416283b30b92 0x121c1e6803d00f6) (w 0x14ba01cc6650052 0xe4187407b8962 0xe6013800f0052 0xdac2d087db0cc5))) (q (q (w 0x268c373831b065a 0x13041e6860707ee 0x19a416283fb0d86 0x135424484870cce) (w 0x3c01586650072 0x1ea01cc03d0052 0x13c1fb89a306d6 0xa401c83af07ba)) (q (w 0x1e9a01cc027001e 0x119429980d9058a 0xd2c3a284e70cca 0x19b4013802b07c6) (w 0x1992027c6690072 0x268c1e683dd081a 0xf40148639009e 0x123402f8027001e)))) (q (q (q (w 0xca027c0290cae 0x198c2d080eb04f2 0x139c43f86650efe 0xfdc4d1831b0696) (w 0x3c014803d0056 0x199c01c866d004e 0x13c02f84010cd2 0x12343c88358801f)) (q (w 0x9e446580eb0db2 0x19940d782c50cc6 0x3c1e683dd07c6 0xac3348401009e) (w 0x19b40138029007a 0x121c02f86670072 0xc6c183400f8052 0x4d404a80fa804f))) (q (q (w 0x2cc003800500ea 0x3e007806c8053 0xed2015c0df13c1 0x2e445840338676) (w 0x8943184039800a 0x2ab42f9403d8986 0xf4c514404f895e 0x1b62e0837e80bf)) (q (w 0x92a03dc8470a41 0x2584358407d84aa 0x18ca041c33b00ff 0xb3431940858dce) (w 0x26e0f789128117 0x27628786dd0a2d 0x1ea04fc79b0c65 0x78203dc4670a86))))) (q (q (q (q (w 0x13ac07c40a38132 0x1a8a054c3f70a66 0x244421940c3842e 0xb1404540c593ea) (w 0x16dc51b825e8117 0x3260ea8103090e 0x199a065c74d00b1 0x22b42ab40cd8fee)) (q (w 0xb8417b87a081a7 0xf743af83c9068a 0x15143c7864e81af 0x2142d040dd8caa) (w 0x9e4440863481e3 0x42e1d186fa81fb 0x5264b389ef0285 0x5563f683a50665))) (q (q (w 0x223204fc09f08a5 0x1ac20b5c83302c6 0x71c372416f801e 0x6260c584ac8303) (w 0x1c07287910ebd 0x62e0b1898481cb 0xe3455983510011 0xf61fd803c8323)) (q (w 0x19e433b8a0d0ce5 0x144a0cfc6750cfa 0x68e3fa835b06ce 0x6a607c890f11d1) (w 0x6ae33686130cc5 0x414378807d10d5 0x6de5048437086a 0x1aaa03ec3e500f9)))) (q (q (q (w 0xadc01641cb8172 0x294431e402d828a 0x190c31d86410c7e 0x3f43a4837a828b) (w 0x16f4112819f0cc6 0x122c07ec00b0c62 0xe4c007826f0382 0x37c05381bb0752)) (q (w 0x2f421c81d70346 0x3144ee81cb090e 0x3160ec8207039e 0x144c4e884b307ed) (w 0x73c0ec89dd018a 0x3c07e40c5840e 0x290c50484870f12 0x29c12185870916))) (q (q (w 0x67a07ec393017a 0x1c240c780650916 0x2c318853f044a 0x58c2448a7d028a) (w 0x69c07e8147046e 0x14441c9802d0f5a 0x3fc21d8abf001e 0x2f406f80c50056)) (q (w 0x75c0ec81bb091a 0xc1058207014e 0x2c31a402d8396 0x3f644080c5801e) (w 0x8940d584df0989 0xcec06286310b82 0x19b400586630cca 0x29c0ec81bb001e))))))) (q (q (q (q (q (q (w 0x1e220a2c0bd040e 0x27740d184350a6e 0x75c53185d70056 0xc1058207039e) (w 0x37c53f8405005a 0x76405e871912ea 0x1e720cfc1cb028a 0xb4c0cf847b02f6)) (q (w 0x29f41f689750e32 0x2f406f814514fe 0xc0e781d703b2 0xd72016c02d0396) (w 0x56c0c2414586d6 0x68e1d48a2a833f 0x16220d5c3210611 0x2b41be41c18266))) (q (q (w 0x75619e85168397 0x84208ac3850229 0x14243ab41e3805a 0x1b140bc8a33096e) (w 0x76407f87f1099e 0x12dc28487cc83cb 0x7940c1825502f6 0x76426780ff0fe2)) (q (w 0x1f3429484b683cb 0x133c09c821f0282 0x12dc294825c8273 0x4e44538751026e) (w 0x121c0f2825f020a 0x133c24684890192 0x7642db88250656 0x8c0108448826f)))) (q (q (q (w 0x18840bb81968273 0x5de0cb80088283 0x24c0a0845f0db1 0x1aea0a0c0070c42) (w 0x1345428311083e 0x76400281410426 0x107c3e284008283 0x27e20cbc1d90426)) (q (w 0x142c1c781e581c6 0x1340a0825504c2 0x133c0f981050272 0x764109820f0266) (w 0x7960ec81e48273 0x7943a9850b044d 0x41409c88d30936 0x4cc02681410246))) (q (q (w 0x83c26781f30426 0x50409b879703b2 0x1e5a091c197009a 0x84c0268123023a) (w 0x22091c14103b2 0x9543ba80df0172 0x4ce0a081d90206 0x7ac4d38447024d)) (q (w 0x2209bc10103ea 0x4dc0b287970a02 0x5040ec80b9017a 0x5da099c1230266) (w 0x48c09985730172 0x4d404780088247 0x41c2b5818c811f 0x125404780b90426))))) (q (q (q (q (w 0x51c02386610916 0x18e40078241047e 0x283433240478016 0x19a433386630cda) (w 0x4ce3188225011f 0x3c03880fb01c6 0x6ec00584950922 0x19b209bc123005a)) (q (w 0x3c3348667007a 0xcf4054813e807b 0xc0c4d1413987ba 0x15b4122416587ba) (w 0xf2440f804b105a 0x5de07383dd078e 0x1c420cbc1e30419 0x3ea0f1c26b068a))) (q (q (w 0x796071806f0172 0x4640f5c21f032d 0x32624680c883df 0x29920fac26d105d) (w 0xf8445041f9800a 0x7fe1ed881c83fb 0x1b02105c0051285 0x1d1c52b422184c6)) (q (w 0x8ae00185508447 0x164a116c3d31571 0x1c54e422f8a82 0x906005885e846f) (w 0x2a22125c5430c5d 0x1c0b5425d81be 0xf6005803c82d7 0x28212fc00f0dd9)))) (q (q (q (w 0xe9c0a440a18016 0x108c52187dc8293 0x46c24a821f0422 0x8408a4261886e) (w 0x9962a2876a822b 0x15c2120c00f0481 0x39c4d9426384c6 0x42e1d2810a84cf)) (q (w 0x97a05bc0b70f0d 0x20f41bd425f8016 0x2acc004427389aa 0x93c4a042818086) (w 0x34c41483c88507 0xd140b240d387ba 0xee425f807282cb 0xcec1e68ac4851b))) (q (q (w 0x21452a428f8d62 0xa4e2718418810b 0x7761a981dd09a5 0xa5650081830ae9) (w 0x86a14bc27906f1 0x86e1cd839d0432 0x191c55780a70f15 0xa6e00586cd01f6)) (q (w 0x1b12151c6370011 0x1aea153c57302ce 0x192c06e42b1934a 0x1940d6881481bb) (w 0x199c493866e856b 0x3c55686110cd6 0x199c480866e856f 0x271215dc00f0cd6)))))) (q (q (q (q (q (w 0x24a415fc3e507c6 0xcec3d587c88597 0x5ec0bf800f0016 0x2964121865a859b) (w 0xfec0078017019e 0x5d40bd800b059a 0xb2c49483dd079a 0x118c33a42cd8cd2)) (q (w 0x6d455684990be6 0x1a1421281a7001e 0xf7416686f10872 0x18ca166c00b1252) (w 0x237c2d042d3801e 0x1a4c18082d30dce 0xb7649483dd0d0e 0xb7433e84990369))) (q (q (w 0x5fc30b868b0d1e 0x10e4166800b02f6 0x6d649482cb0de2 0xab40da887d0cc5) (w 0x5fc30b83e30de2 0x6d649483dd02f6 0x1964324833b02b1 0x3c35c41598cea)) (q (w 0xb3632686450597 0xb764c386b705a5 0x1d2432d80810765 0x56416682dd0d02) (w 0xb74329408193da 0x27b4040868b0cfa 0x62c48a86630c72 0x124c441849110fa)))) (q (q (q (w 0x14243788435055a 0xc5429882bd09aa 0x3fc0818425036a 0xf941f183cd02ea) (w 0xf740bd817f0c2e 0x185c33640819252 0xa3a0acc17b02fe 0x56400786650082)) (q (w 0x1992020c92907ba 0xa3e49481b587ba 0x49406782430cad 0xa3c19d800f0016) (w 0x5ec49483cd02ea 0x10633181590082 0xaac4e6819b0eb5 0x9fc143809d0a1a))) (q (q (w 0x21f437882a9050a 0x3fc30b80810082 0xf941f1817b02fe 0xaea020c92907ba) (w 0x20633586610642 0x24a41f180410841 0x276081817f02f6 0xf7404e80c7035d)) (q (w 0x1b9c185409d9252 0xb1418340c78c66 0x56613c8918824b 0x1aca0bac4670f69) (w 0x1a74065417b89c2 0x53c31340cb801e 0x19ac13286668337 0x19d4041867c84ff))))) (q (q (q (q (w 0x1e6c22640838ce6 0x199433482c50c66 0xcf40544285801e 0x92041c00b0106) (w 0xaa41598009040a 0xfdc07a832f055e 0xac0418301067a 0x3c07f81450dfa)) (q (w 0x11e446c84d500fa 0xb412181bb125a 0x95429a8179047e 0x21ac19e82a28107) (w 0x13ac04180e70272 0x11e445f88d900fa 0x14d40bc8243125a 0x1254277408384aa))) (q (q (w 0x8fc0dd84d5007a 0x14d423c88bf02f2 0x1e4c1fb84f304aa 0x20e08188d90106) (w 0x8fc0dd800f0265 0xf7424a817904aa 0xaaa054c00b0106 0xd7403e80a9017a)) (q (w 0x5e412a892d07c6 0xf2054c08307ba 0x135418080470376 0x95405485310932) (w 0x220a023c491092a 0x1f423a815d0316 0x2a604183dd04aa 0xec19e8041033d)))) (q (q (q (w 0x65a01dc25500fa 0x61402081990a16 0x55c121803b00ae 0x40c4c585310936) (w 0x11c054825500fa 0x274c4c681948077 0x24b411f802d0936 0x126c3ab86ea81eb)) (q (w 0x5e4015892d01ea 0x3fc01d852702fe 0x11c054808304aa 0x11e181889c8077) (w 0xcec00b886f00fd 0x3c1e682550016 0x3d6331808309aa 0x81414481b70ead))) (q (q (w 0x24b40158a4b0012 0x40c07a86df047e 0x2a401d825501fe 0x1b8433680830de2) (w 0x1bc2054c0830a32 0x1f401d80a9008e 0x22a201dc08307ba 0x1041f186f10656)) (q (w 0xec2788479067a 0xee12a807d0106 0x5e4004861708a9 0xec36285730282) (w 0x15ac3f2403b84aa 0x19c13140418cd6 0x2bc3694047829a 0xba4178844c80cf)))))))) (q (q (q (q (q (q (q (w 0x15bc0bd81288107 0x28bc28940a99402 0x28040288256815f 0x882028c1d3052a) (w 0x42c1fb40f5829e 0x42e1d786710dc2 0x2641c883170fad 0x3ec1d78599048a)) (q (w 0x1ef44e640998972 0x12e42cc80990012 0xc2a04cc0fb075e 0x1c44741298b66) (w 0x206411e87708267 0x166404c81330012 0x26607d83af0972 0x263412284971371))) (q (q (w 0x12e42cc80990e2a 0x206204cc0fb075e 0x98c3338133892a 0x51c02181a10c72) (w 0x3c32385990132 0x3ec02d83af0972 0x4e60ae81c08133 0x231c0ce81330255)) (q (w 0x1664021800914be 0x3ec1d784b90132 0xe4413889e28133 0xb141e982fd11f6) (w 0x19a4005800f0cca 0x19ac2b589d48257 0x9741e682470912 0x49c338812b10c6)))) (q (q (q (w 0x13402d80ff13c2 0x240228669017a 0x263431c871f0036 0x24d2093c6cd14da) (w 0x218c12e8245036a 0x6c05e804d075e 0x19c2099c6cd008a 0x2734095811b13c2)) (q (w 0x1c7c3de81270266 0x13400d8a6d0012 0x49e366805b017a 0x122433583210b61) (w 0x3c3328599139a 0x2c334805b017a 0x5da095c71f0602 0xf7406b80d31346))) (q (q (w 0x78c12a87cb043e 0x3fc49a40d78ce2 0x52429b41458a32 0x218c1e686250cde) (w 0x2acc1a28009008a 0x14640a287b7071a 0x4ac4c1824701ae 0x84438f81cf0602)) (q (w 0x2c09388c50426 0x2f4026866d0d9a 0xc545598aa481af 0x57412181830f6e) (w 0x642093c1cf0f96 0x5140c585fb0726 0x19bc00582150426 0x4ae05e8211043e))))) (q (q (q (q (w 0x78c13786d10215 0x49c09586710bc6 0x844109804d0cda 0x42e36680bd118a) (w 0x42c2cc848f1399 0x1b34462871f0602 0x2762085c0bd009a 0x1144e683150306)) (q (w 0x81438f80090602 0x264122824303ae 0x2f4026866d0cca 0x49e366810b0036) (w 0x4cc0c581830629 0x1343668043008a 0x49e093810b017a 0x297c0eb81390489))) (q (q (w 0x42c00d81270012 0x1edc4e7410b8d9a 0x73c07f80090502 0x1d843b9883903ae) (w 0x35c02180990cca 0x1b34026866d0216 0x26440634099817a 0x7c2063c00b001e)) (q (w 0x2c331800f010a 0x42e243856a81af 0x199c007805b0e0e 0x49e0378639091e) (w 0x121c13f83a50cdd 0x25e410a83930016 0xc1c781270c8e 0x6c00e848f0032)))) (q (q (q (w 0x1402d871f01ae 0x2a206bc48f0cce 0xb1406340a9852a 0xb52093c6650cd2) (w 0xcdc039803704f6 0xc2c041829f0682 0x49435a83fb07d6 0x18cc3cd86e7058a)) (q (w 0x15aa01bc6350b9a 0x109c51a40738652 0x22c409b82128107 0x33c555412b8602) (w 0x2e410981bb10d2 0x19ac2b587de8267 0x6340838132826f 0x122c37b856b029e))) (q (q (w 0x195c00783010016 0x2aaa099c0090cd2 0x124409941398172 0x2407181388267) (w 0x4ac1d641458266 0x9b419287f30fd6 0x122c416852f04d2 0xf341e982bd0ce2)) (q (w 0x4e406780170772 0xcec007800b0172 0x48c33686630cca 0xcec3e484d50602) (w 0x199c1fd81450cca 0x19b406285cd092a 0x3c180800b0246 0x19a433181330012)))))) (q (q (q (q (q (w 0xc00280178922 0x4ce2e0837a8257 0x1d4a09cc0051211 0x14fa0a2c12b074a) (w 0xc4a0a4c00f0016 0x24c026414d817e 0x76436c89f9012e 0x40608081b882bb)) (q (w 0x4920bcca3f0fa1 0x1f6a0bfc32100ca 0xa4c1c4418b9552 0x8020c8c3a104de) (w 0xe640e54195842e 0x20ac08b81ea8333 0xb1c11f87690f96 0x2663918098833f))) (q (q (w 0x9ca0dac3dd0791 0xe6406286a30b82 0x6de00780bd0cc6 0x6da092c3210249) (w 0x29c0058215040e 0x21c00041b78cde 0xdf41bd81930026 0x31429f85c10e12)) (q (w 0x288c334814f10d2 0x2c00781f7091e 0x195c0968741080e 0xc405384950cc6) (w 0x6ec05e86630732 0x6dc4538979041a 0x19aa000c11b0cde 0x19c41fc8489085e)))) (q (q (q (w 0x53c10f843713d6 0x195c13083ff0cd2 0x1d0407f8001083a 0x4e1cc80fc8003) (w 0x5dc3328a230249 0x98433586690cc2 0x122402086710056 0x17cc06285b30cc2)) (q (w 0x3c0058741155a 0x1b22043c669080a 0x122451180ff8ad6 0x14fc38480870cae) (w 0x19a43a0800b001e 0x70c19c84c6810f 0x17b42f785470ad2 0x4bc250846f0be2))) (q (q (w 0xa8401a801102e2 0x1c244a68193031a 0x1df431986b70a7e 0xfec04f82ed0d62) (w 0xd612886248023 0xfdc4d183470315 0xa2c0fc41258f76 0x4b6559800900ea)) (q (w 0x5c605482bf0e75 0x19b20bbc4570cd9 0x210403f41b7928e 0x25720c0c1c70302) (w 0xf741e341b984e2 0x70e367866c8383 0x12fc0e5c4d30cd9 0x4ca0e9c33107f2))))) (q (q (q (q (w 0x1b8c33641e38662 0xe9441b866283d7 0x2bc33641f18726 0x81619082b4815f) (w 0x1644110c00f0a7d 0x95e4188656847f 0x13a12ec00f0c69 0x334335404f801e)) (q (w 0x98603289e8819b 0x19b2136c0650cf5 0x133c3364273869e 0x9fe266866c84f7) (w 0x19b2140c4d10cd9 0x132c33642898d96 0x78625c81e08517 0x19b2147c4b906b9))) (q (q (w 0x3c27e429389c2 0xa7e25c835a852b 0x19b2150c4b906bd 0x132433642a386aa) (w 0xabe00784ac8557 0x1492159c00f094d 0x3c25442b5801e 0xb1e0078520857f)) (q (w 0x19b2166c00f0a45 0x76c33641d983b2 0x50e25c814283b7 0x17f216ec6d90cd9) (w 0x112433642df801e 0x7d60fa866c85c3 0x21f2173c8450cd9 0x21fc33642e98972)))) (q (q (q (w 0xbc60078aac85d7 0x18c2179c00f0d45 0x180433642f9801e 0xc26412866c85fb) (w 0x19b2185c6950cd9 0x12e444d430f91ba 0xc5e30f866c8627 0x23b218ec00f13e5)) (q (w 0x252c336431f8972 0xcce25c8958864b 0x22c219bc9490cd9 0x24ac33643398972) (w 0xd1e25c89028683 0x19b21a4c4b91175 0x3c2d8434d935e 0x96e007825a869f))) (q (q (w 0x19b21a8c9a70cd9 0x3bc33643538f9a 0xd56453866c81df 0x1aba1abc4e90cd9) (w 0x12e427a4359801e 0xd7625c882a86b7 0x19b21afc00f0b29 0x19b21b0c00f0fc2)) (q (w 0x234c336436d8ffa 0xdc64f7866c86df 0xc521b9c9e70cd9 0x3c40843158972) (w 0xdde00787b086eb 0x20d21bcca010cd9 0x3c0c6437f801e 0xe160078706831b))))))) (q (q (q (q (q (q (w 0x214a1c5c00f0c4d 0x3c315438d8972 0xe5e2ff866c872b 0x21421cdca4d0cd9) (w 0x12e4133439d8972 0x90625c824084cf 0x19b21cfc6bb0cd9 0x235433643a7952e)) (q (w 0x7f625c81fc8753 0x25421d6c4b914cd 0x12e44e643b18972 0x8ae115866c876b) (w 0x19b21dbc4b90e31 0x6bc33643b9950a 0x98e0078262835f 0x2821a5c34b0cd9))) (q (q (w 0x8a433640a1801e 0xefe2c7866c8453 0x19b21e0c8f10cd9 0x23ac33643c392ae) (w 0x19b4007805e878b 0xe625c803880bf 0x28220b9c4b902e5 0x145433643c78972)) (q (w 0xf6625c88a2879f 0x14a09fc4b9027d 0x25bc33640538972 0xf7e39d866c87b7) (w 0x19b200ac0150cd9 0x3c0c4413d827a 0x27e007809e8313 0x19b2045c00f0115)))) (q (q (q (w 0x12e40b540c98192 0x3c600780f082d7 0x23a091c1230cd9 0x12e401e408f8972) (w 0x34e25c80d2807b 0x223a026c04d0cd9 0x12e447d43e18972 0x5060a0866c87c7)) (q (w 0x21203fc00f00fd 0x3c1414085801e 0xf9625c89728507 0x19b2065c4b90195) (w 0x3c43442a7854e 0x30e00780c287db 0x19b20bdc17b0cd9 0xac433641dd83ba))) (q (q (w 0x11e00780468563 0xda0cdc00f0335 0x6443364037801e 0x4e625c81388323) (w 0x28a054c0a90cd9 0x5e433640a38972 0x146028866c82f3 0x67a0aec15d0cd9)) (q (w 0x4336419f8972 0x21e25c80868003 0x19b2008c00f0021 0x5c43364125824a) (w 0x3e007818082e3 0x16203cc69700f1 0x2c12e81818b9a 0x126406787e30662))))) (q (q (q (q (w 0xfbe4da80e30926 0xade26a800b056d 0x4ec0d2823b06a2 0xe045578025005e) (w 0x125c24683a50746 0x1fcc15b852e804b 0xfdc1438aaf065e 0x6bc012838f0786)) (q (w 0x12340028259051e 0x26d40718499092e 0x9603780bb07de 0x199c33582650cdd) (w 0x1bf41c98aaf0016 0x125c24680250fa2 0x8ec0cf40258176 0xb8442e803b0472))) (q (q (w 0x123405d89b5004a 0x26aa012c3ef0926 0x7a411d835b133e 0x26d410882e110ba) (w 0x2ec1f78497091a 0xe32017c02500de 0x4060d28101142a 0xc0a09dc259051d)) (q (w 0x1f441f883f505fe 0x55c02a847f0276 0xb9424680050202 0xfbc24980030932) (w 0x38c012806f005e 0xcc40c0402f936a 0x2c0bc805584ba 0x40402a86fc8203)))) (q (q (q (w 0x33c012800b005e 0x124c24c83110176 0x1992012c9b501c6 0xa32017c667150e) (w 0xbc43114055858a 0xf4c031825c8203 0x9400440638016 0x67e06d80df0303)) (q (w 0x3ec0d0823d1351 0x67c0128181016a 0x91403580768303 0x604537815f0486) (w 0x97a012c025033e 0xc44082899f002a 0x6ec48f8347014e 0x29bc393806b048a))) (q (q (w 0x57c121802504aa 0x8c2012c19f0302 0x3641e9825106ea 0x1de26a82cc80d7) (w 0x6064da87250011 0x67e16983fb0b01 0x19820d2c7090441 0xf2108c669045a)) (q (w 0x191a116c647038e 0x8c63338669146a 0xbe211dc1c707d9 0x95641b823d8b7a) (w 0x62212fc425078d 0x6ec1404287858a 0xade4f88666851b 0x2ba06cc0d90cc9)))))) (q (q (q (q (q (w 0x288c09340af8726 0xf1c33341278cc2 0x109403c81ab0816 0x97402787090b66) (w 0x12742b5800b0442 0x16c17083210c72 0x263400d801d0032 0x1b1c02740198e3e)) (q (w 0x38c3af87730516 0x7400183010016 0x35c38f83210036 0x16c32383850cce) (w 0x263431c849d0ad6 0xb941a7866485cb 0x16c00580d70cd2 0x13a06bc71f0642))) (q (q (w 0xe1433380d704be 0x7402d800b0c8e 0x18e424e856b0036 0x6438f8321131a) (w 0xabc23283148033 0xbc433385f3010e 0x2641e78663010a 0xc8439183010016)) (q (w 0xc1c2258160809f 0x17cc2d9818f055e 0x884178825d0e12 0x18e424e856b0016) (w 0x16c38f898d0642 0x21c1c28666810f 0x10c2b5804f0c8e 0x18e400c8009008a)))) (q (q (q (w 0x16c24e898d0e3e 0xee404883708033 0xa32022c325036e 0x37c1a3404f89aa) (w 0x1b6036825c810f 0xca048c2510ce1 0x4043e0403387a6 0x406233819e81af)) (q (w 0x4e2128c3930529 0x2fc1d84139817e 0x48c1db82a0817f 0x8f41bd425d8602) (w 0x97e55083f6847b 0x97a048c0910cad 0xb8a12fc34501f2 0xaea146c3190b3e))) (q (q (w 0x125416782f10be6 0x1cc1b583270636 0x12641b3800b0c72 0x199a157c0f90652) (w 0x125411085910536 0x5214dc00b0c72 0xa6c0f3817b0aaa 0x100414782f507ce)) (q (w 0x3cc1b4831904be 0xfdc07b84950932 0xabc0498383070e 0xfdc1dd828c802b) (w 0xe4c11e40f78632 0xc038802101ee 0x2c00a86630b16 0x12441578331014e))))) (q (q (q (q (w 0x19ac06b86e0802b 0x48c24580910cd2 0xa7c1d7849107ba 0xfdc1e68369132e) (w 0x2f404983010016 0x291c4f24021802a 0x844908495022a 0x5405e80b90126)) (q (w 0x4e009866e8043 0x7d404887170ce1 0x19ac33482a10cca 0x1cc004825d14c2) (w 0xda4194831b0c72 0x84248849901f2 0x24c00a80b9017a 0x860f681de802b))) (q (q (w 0x24ca038c28f035d 0x1ce0c6822104c2 0xddc2a382490a95 0x8ec0e380d501a2) (w 0x652049c109021e 0x7c0cb40f7815a 0xe8200fc103043a 0x3e614980a9115e)) (q (w 0x22da084c52707ed 0x1fc16f825509aa 0x2c30a809e80ff 0x154c0cd409f888a) (w 0x11941d780d90596 0xb140a7800b0116 0x3e60d780f88117 0xc0404582110ce1)))) (q (q (q (w 0x1de2045c14f088a 0x7bc082410f825e 0x32e0658662822b 0x452097c34504dd) (w 0x9e407e4115803e 0x5ee0fa817c81fb 0x5f60dd84d504f5 0xbea0cac00b047d)) (q (w 0x4d20efc1050f96 0x2c1784135830e 0x84600582de83df 0x1b22110c7150c71) (w 0x2c31c868d034a 0x79c1ab8226834b 0x2c08880f6847b 0x63e005818e81ef))) (q (q (w 0x8020c9c00b0325 0x2c0fd42018016 0x80e005820283f7 0xbca11fc00b0bf5) (w 0x2c17c42498016 0x5be005816e84ab 0x1d9a12ec00b05a5 0x2c3e1425f8016)) (q (w 0x96e005825a84c3 0xd62137c00b0d79 0x2c1b0428d8016 0xa6e0058802851f) (w 0xdfa150c00b07d1 0x2c0c642af8016 0x9960058264831b 0xe52125c00b0495))))))))) (q (q (q (q (q (q (q (q (w 0x2c03d42bb8016 0x3c600580f080f7 0xa12042c00b0109 0x2c06142858016) (w 0x19e00580668187 0x4201bc00b006d 0x2c00740118016 0x1e60058078801f)) (q (w 0x402039c00b00e5 0x2c01a41018016 0x1b6005806c806b 0x67a06bc00b01ad) (w 0x2c3c0419f8016 0x1fe005807e8597 0x802005c00b0195 0x18e432e81490b22))) (q (q (w 0x13c10840cb8ca2 0x1c44cb404f8492 0x6a619481a880e3 0x38454880150795) (w 0x1c240a442cf85ae 0x7760ee804485a7 0xb5e13283430e9d 0xa2e200828b05dd)) (q (w 0x84406284bd0265 0x30e10b80ad0186 0x832099c259053d 0xb240a9420d8386) (w 0x846316866882a7 0x31210bc0a70405 0x8d2094c2790252 0x16dc1a9405580aa)))) (q (q (q (w 0x7cc0f48280846b 0xb5c053820083d3 0xf8c1c841f38222 0xd43384201871e) (w 0x1a4212cc6570cde 0xf3426a852b059a 0x9ac1e04281848e 0x18e20c8c3a10322)) (q (w 0x6ec0e9415782ae 0x74e0888a190406 0x13e06281e3009d 0x78e1fe854f0ba9) (w 0xf7437080910b35 0x9ea14fc3af079a 0x135422782c987f2 0xa0e0a5828308da))) (q (q (w 0x1fe4083821505ad 0x4e43eb83b5075a 0x52c236844e859b 0xfdc21282508297) (w 0xbdc4164251896e 0x9cc0a6800885af 0x1da0a6c3a9059e 0x1b5c1cb4077879a)) (q (w 0x185406642df84e6 0x74610e81d085c7 0xf6a172c21f0739 0xc3c02442d985b2) (w 0x14ba024c2730526 0x1354198882d11b6 0x642177c4c3098e 0x25520c8c27305ce))))) (q (q (q (q (w 0x6fc0a842f18222 0x443c641518392 0x38416d83e48023 0x444e040e1800e) (w 0x170c2c880f68023 0x2c40e9806c837f 0x2864023806703c6 0x1644222811104f2)) (q (w 0x2c612a830d0292 0xf6a0e4c8770089 0x7ca0f1c1e7140e 0x52412a8591061a) (w 0x30e1cc80c283e7 0x3c213cc4270519 0x45c31c428d8642 0x47608e8638822f))) (q (q (w 0x1d2037c06f0c71 0x61c0b34075830e 0x6ce0c381b282cf 0x18e20afc15f0c71) (w 0x68431c411f823e 0x6760ce86388343 0x18e2179c1870b09 0x61c3c842f58622)) (q (w 0xbee0c3833285f3 0x221a17fc3470c71 0x267c31c4307830e 0xc4642e8638861f) (w 0xe7a192c18706e5 0x61c0fc4327830e 0xca6393863883f3 0x1dca114c2290c71)))) (q (q (q (w 0x61c2b3432f830e 0x2de0c380b68667 0x8da014c1870051 0x61c0724237830e) (w 0x7960f2863881cb 0xac2153c187054d 0x61c09642b1830e 0x1e60c38078825b)) (q (w 0x18e20c0c1810c71 0x21c31c4025804a 0x6960c381a4810f 0x18e2065c1870195) (w 0xb3431c418785ca 0xb6616c8638859b 0x1fa09cc1390c71 0x6ec1bb407f8676))) (q (q (w 0x7ea127c24f0506 0x28143df817d82fa 0x5242c881ef0c22 0x109c088841107f2) (w 0x19ac5578255061a 0x121c0fdc1f70cce 0x662141c0ed0cae 0x3ac33141999502)) (q (w 0x7ee0fd865685cb 0x822141c2830cdd 0xd0e28b8513113e 0x195c33380b10cc1) (w 0xb941d283428163 0x4443df8203042a 0x5242c881f70cce 0x195c0e38255044a)))))) (q (q (q (q (q (w 0x85614180ed0922 0xcf41ef8425056d 0xa4c0bb8a8f07f2 0x3b412a830d042a) (w 0x14e20bbc28303ee 0xfe417842b78852 0x198c1d280450616 0xc340fb86670162)) (q (w 0x3b4248828304aa 0x17c33240b1842a 0x85432b80b10ce2 0x5f202fc48f02ee) (w 0x2c60a482490b22 0x8941ee861505dd 0x195c0e3805f04aa 0x9840d882b682ef))) (q (q (w 0x136c190829b0582 0x8b40a585c509ba 0x19ac33086690c2a 0x5bc3d486670ce2) (w 0x7dc32b81770dea 0xe9401f414b80be 0x136413a8538807f 0xfc33787f7021a)) (q (w 0x11ac234833106c6 0xa1404784c709aa 0x19843348615045a 0xc340fb86670cd6) (w 0x17c12a8225038e 0xfe37a86570296 0x8c407a84a11381 0x199c33586690c2a)))) (q (q (q (w 0x524384865703ee 0x5bc3d48255061a 0xfe3a0803f00be 0xf7435084d5001d) (w 0x8ec1bb824701b2 0x17c01f8669029e 0x1692007c657038e 0x17c01f81490ab6)) (q (w 0x3e0078657038e 0x7dc0f38a0f03c5 0xbd401fc00f00be 0x4360d68a5c811f) (w 0xf1413d81af0041 0xe6433186f5008a 0x281413284d50726 0x1d042008667155e))) (q (q (w 0x3c33581f70cde 0x23c02f81ef0c22 0x11403586648043 0x2abc13283990cc6) (w 0x195c00784010cce 0x19bc33886690cd6 0x5242ad81ef0c46 0x17c0fb80c50b9a)) (q (w 0x2ba035c0210e82 0x1ec075837d09aa 0x11404886631502 0x100437a88310ce2) (w 0x19a4335865703ee 0x1704035800f0042 0x863a0805f018a 0x7ec24a810d0cc1))))) (q (q (q (q (w 0x195c33586690cde 0x524384805f0042 0x11944e0866880d7 0x10040b883ab1026) (w 0x195c01f829307f2 0x1ac0b787a9001e 0xb52007c05f0042 0xa94191806101aa)) (q (w 0x7141ea86c9057e 0x15ac09b819b056a 0x188c2f980910b4a 0x5242ad870903de) (w 0x3c33884670cae 0x17c010866b0cd2 0x7f40b28704801f 0x1f4c007402187ba))) (q (q (w 0x1860458a74807f 0x2c2035c6650cd2 0x23e20086670222 0x5242c880930f7d) (w 0x198c0e4806a8127 0x1644337866701ee 0x7dc55780930292 0x195c02f8669007e)) (q (w 0x1224007406b801e 0x6ec164406b80d6 0x91c23283771382 0x3e2049c5330a5e) (w 0x44400840498092 0x19a43338615029e 0x9540b787a9061a 0x146402f803f0023)))) (q (q (q (w 0x7b40f140af8cae 0x1004057813d03ce 0x1ac007805f03ee 0x2702035c00f0912) (w 0x185400883770a3a 0x5bc3d48669007a 0xfc02f8657038e 0x261c034810e8023)) (q (w 0x19c2458661008e 0x7dc022824f0cc6 0x16440f786230802 0x5bc3d48255061a) (w 0x6f4088870901ea 0x98c33881490ab6 0x199c32b8669029e 0x3c01f805f00d6))) (q (q (w 0x18433240118022 0x195c334800f0022 0x3c244805f007e 0xc7c0d48a94801f) (w 0x25417d4011874a 0xf605e86cd026a 0x6e201fc00f0c8d 0xc6c17940458636)) (q (w 0x33415e82710632 0x19bc30a814f055e 0x195c33586690cce 0xc340f785f30922) (w 0x63a023c6f504aa 0x11c02d856b0422 0x1bd40a487090922 0x33c0dd83ec808f))))))) (q (q (q (q (q (q (w 0x2f4366805f826a 0x17e02f80fa80c3 0x9dc23482c308a1 0xc416783990cca) (w 0x2cc009800904fa 0x184331805f014e 0x199c334866b0cae 0x170424882110cde)) (q (w 0x1bd40b787a9018a 0x16c07f4031807e 0x5c0a680e880c3 0xc00280b91556) (w 0x52438480610062 0x100437a86570cd2 0x122c023803f0922 0xa8c0f54031892a))) (q (q (w 0x514167800903b6 0x543ec87e8808f 0x7d420083db062e 0x11c24a80678526) (w 0x1b414e833e808f 0x198c053811300ba 0x63436482710532 0x15ac18c803d00be)) (q (w 0x19c438481a900c2 0x67c0a482bd05da 0x199c0a2809f0202 0x19ac32386690422) (w 0x1bd4018800f0cae 0x3440e6403d8922 0x35c0cd837706ca 0x19a4338809100f6)))) (q (q (q (w 0x1bd400786570cd6 0xc4023803109f2 0x122c01e8491007e 0x1bfc0c04031892a) (w 0x47c1da80bd0416 0xc409c80bd0672 0x89c0b4830e807b 0xa2c18840478eae)) (q (w 0x28f43eb834d01da 0x82c01e405d84e6 0x3b4334405f8062 0x97435b815900c3) (w 0xc433086670cde 0xfc02f80698cc6 0x199c166866e80d7 0x1adc01f80bd0062))) (q (q (w 0x19ac034806b04ba 0x3c02f864680d3 0xcfc053806c80d7 0xc1402d82c101f6) (w 0x1bfc19080850eee 0x54c20780390852 0x19a41208615020e 0x198c01886611502)) (q (w 0x9743cd86b70dce 0x1ac32b803f01da 0xa040c240398cce 0x42412d819d00ae) (w 0x41c36682690fda 0x9c415480ed013a 0xeb404b80530a1e 0x1bf4220838f0286))))) (q (q (q (q (w 0x1c0e881050bca 0x188c1d2803d017a 0xf60c3803103de 0x199419080f100c1) (w 0xf433180310cc2 0x199c01c8069007e 0x81c0ea40398cd6 0x9cc17381b70412)) (q (w 0xf617a83a500ba 0x11a02bc3dd00a1 0x1f5416f839b03d2 0x191c13980bd147a) (w 0xc12007c031001e 0x1b9c35b82b30466 0x3b4334825d0bf2 0x19bc54084270642))) (q (q (w 0x3c01886610cce 0x32007c66b0072 0x13541b2817512be 0x19c403d80d70642) (w 0xebc33086670cd2 0xc401e866301da 0x17e417a80570122 0x3142e0825d0dce)) (q (w 0xe4007803f0cd6 0x2814126821a801b 0x6ec26a835f04de 0xcc41e881cb04fe) (w 0x19a406c805907d6 0x1984333866f0cca 0x184420086570cd6 0xc406285cd03de)))) (q (q (q (w 0x3e01c800d01da 0x1440bd83a700e1 0x3b420082d903ea 0x3401c80ed04ae) (w 0x360078031007e 0xaec03c840b0355 0x8c19c400f9446 0x2f405b8201076a)) (q (w 0x3c33340238062 0x1b9c018866b0cc2 0x36006825d0de6 0x4340b0400f8e82) (w 0x34007825d0de6 0xe601886610cae 0x15ac136848f0349 0xe432f8031001a))) (q (q (w 0x10e41a4400d801e 0xe63e9800c801f 0x268c0aa83dd001d 0x3401883450656) (w 0xc4093400f874a 0x121c0fe8704807b 0x482023c00d0062 0x10b4377833f01aa)) (q (w 0xa5416383d70432 0x24426b8035047e 0xcc419a80470ce2 0xe6407e82970156) (w 0x1d0402f86670cc6 0x156c30880310cc2 0xa7c06285c10292 0x19bc32b831d0c46)))))) (q (q (q (q (q (w 0x198c1cc8296806b 0x121c02380210662 0xc433084890cce 0x29ea023c00d0cde) (w 0x2f419c81070596 0x6ca028c657001a 0x1bbc25b811902da 0x8643a182fb084a)) (q (w 0x8bc05382950636 0x2a04009839908b2 0x199c01480510cc6 0x195c18e8611001a) (w 0x97437381490e12 0x135c018866100ca 0xb1c23284890cde 0x24426b83d707aa))) (q (q (w 0xd4023867104b2 0x31431185c1053e 0xfc32b866f063a 0x121c01e4013801a) (w 0xe4011c023001a 0x1992014c013007e 0x1543344035938e 0x199406c848f0422)) (q (w 0xa401886570cc2 0x3142ad879b0b9a 0x4c01c814904ba 0x2f400786fc8027) (w 0x270a007c03f0026 0x103c22c818f08ca 0x19a45118a81033e 0x198433382110c2a)))) (q (q (q (w 0x1b9c0a48709001a 0x198c018825d0d6e 0xe40068487001e 0x122401f80390046) (w 0x10244e0400f801a 0x9441c9829508ca 0x24c19589a309aa 0x3c01883dd0696)) (q (w 0x6ec1064013801a 0x41c0d380130b4a 0x8443348193031e 0xc432b86671446) (w 0x156c0f786110b6e 0x1c24337825d0f36 0x343e984870292 0x1f4a009c03f001e))) (q (q (w 0x198433286690116 0x8e24380310cae 0x342448013001a 0x9cc1a68a3c8027) (w 0x1dc13d4029817a 0xaf40dd86230792 0x4a41bb81ef019e 0x199c1088a230716)) (q (w 0x121c33086690ce2 0x198c02b80910072 0x3424485b70052 0xc40078013007e) (w 0x3600680230cae 0x91417f80a30ebd 0x32007c00d123e 0x94c0064013839e))))) (q (q (q (q (w 0xa60b1800c8047 0x32018c2890019 0x38c006403981ce 0xfe06f800c807b) (w 0x32023c2390019 0x90c006405181b6 0x15e122800c80ab 0x3202ec1d90019)) (q (w 0x57c006405f82ae 0x1960eb800c80c3 0x32034c15b0019 0x1674006406b8e46) (w 0x1ee16e800c80ef 0x32042c2e10019 0x1c6c006408b85f2 0x24e1a0800c8123))) (q (q (w 0x3204ac3070019 0xd540064097918a 0x27e1b6800c813b 0x32051c36f0019) (w 0x99c00640ab864a 0x2c6193800c815f 0x3205bc1f90019 0x8a400640cd8652)) (q (w 0x3563ba800c81a3 0x3206bc32f0019 0x20cc00640d9879e 0x37e431800c81b7) (w 0x32071c2370019 0x394006402b8056 0x326064800c81cb 0x32073c16b0019)))) (q (q (q (w 0x1e64006407d80fa 0x3c648e800c81d3 0x3207ac1230019 0x65c00640f783ca) (w 0xb6016800c81f3 0x32026c04d0019 0x1d8c00640fd87c2 0x4260a0800c81ff)) (q (w 0x3201dc03b0019 0xac4006410d854e 0x44e0ae800c821f 0x3208fc22b0019) (w 0xefc00640998132 0x48e3d9800c8243 0x32094c12d0019 0x21c0064025804a))) (q (q (w 0x6600c800c810f 0x3200fc01f0019 0x454006412d8d56 0x360ef800c822b) (w 0x9cc0ee81790011 0x11c1de8378826b 0x13dc17e8222826f 0xcdc0778273026a)) (q (w 0x87c08b80f881df 0x41410e80f8822f 0x17e08b805f033a 0x3ea08bc92f0199) (w 0x25b209ac0b900de 0x152404841398342 0x4b20a0c06100be 0x48c066c02d019a)))))))) (q (q (q (q (q (q (q (w 0x25da07bc0f70282 0xf2202fc06100be 0xf743e9852f05ae 0xbe01786688247) (w 0xf6a0a0ca8105c5 0x62a09bc1e7026e 0x1fa2029c31300a6 0xc4c0c5805306d6)) (q (w 0xab41744053874a 0x5543f6826b0692 0x48a029c3a500a6 0xbd40768293026e) (w 0x1d7c09c83d88247 0xf401286f5001e 0xd4337400f810e 0x21e32380ad006b))) (q (q (w 0x19ba056c0dd0ca1 0x2abc05680dd8332 0x3140f785c10c22 0x1f4c37a80250cc6) (w 0x1acc4b480d0815b 0x244053837b0726 0xc419882ab00de 0xc601286630ebe)) (q (w 0x352037c025022d 0x3c04981230062 0x17040378401015a 0x3e07686f5018a) (w 0x19ac330828d0cc9 0x1bd400786670cd2 0x1f4c012866301da 0x1bd4067800a801f)))) (q (q (q (w 0x3b4007803d0063 0x18c338406f804a 0x18e33486610cca 0x1bd403787d302f6) (w 0x33c01e80ad0802 0x3e01280ed001e 0x19ba037c11d0011 0x11c1ae40938282)) (q (w 0x24c02640138026 0x1adc03085490442 0x9400780ed04ba 0x36437a8092808f) (w 0x3b412e86b7008e 0x84a023c025001e 0x1bd400540618172 0xf4067802501da))) (q (q (w 0x17403080088127 0xfc028806f0126 0x11e3e9800f008e 0x15c02380cd001d) (w 0x3c023813500be 0x3b420081130062 0x3c012804701ee 0x198414d8670801f)) (q (w 0x1992012c6690cd6 0x3a018c6710066 0x3ac101400f8e82 0x20c33440338c8e) (w 0x11e333866f0c8e 0x10ac101827d02a1 0x8c4088810104b6 0x17e33386710cd2))))) (q (q (q (q (w 0x18612e86f3031d 0x1be16d80290629 0x1bc02a81830909 0xa644280390052) (w 0xe610f811b01f1 0x7c31b835b0fd1 0x2074097401f874a 0xfda037c5370446)) (q (w 0xf941b382bd004e 0x840e083dd027e 0x4b406b402182e6 0x19ba013c00f059e) (w 0xa4410040838186 0x18651180608127 0x29600780750149 0x59a056c46100ad))) (q (q (w 0x35c07e81e10206 0x1d42d480088187 0x35a066c0e7001e 0x19aa068c00f014a) (w 0x2ec1d840198032 0x2424a80b681b3 0x2de00780bd0f7a 0x11a063c0c70cc1)) (q (w 0x2fc0954047892a 0x444212825e817f 0x191c33386150462 0x39e073800881db) (w 0x15207bc0bd0769 0xf4049405582ce 0xf62049c0bb00a2 0x3f2057c0e5015e)))) (q (q (q (w 0x22021c0c30086 0x2205dc0e9110a 0x33438e84870052 0xb4418180bb07ba) (w 0x2ee03a896c8053 0x2ec07880a50159 0xa4070800f01ce 0x2b603a80fa814b)) (q (w 0xa407080a50a92 0x123c07b4029801e 0x3343668075000e 0x42c0394075801e) (w 0x2960a3800f091e 0x19843318a230571 0x123c05dc0c50b66 0x1d603a800f090e))) (q (q (w 0x2b600380b30159 0xa6248802900e9 0x1842b58489005d 0x12c0da816f0f52) (w 0xa400480fd028e 0x104338402f801e 0x18633486610097 0x69c25b84250461)) (q (w 0x1a419680730906 0x12240ff806f028e 0x95418680c301fa 0xdc0444069801e) (w 0x288c334866507a6 0x18403486610ce2 0x3c01481ef0be6 0x10c07d402f805e)))))) (q (q (q (q (q (w 0x3c014802f0182 0xbc00380d0805f 0xcac2f0402f8052 0x68c39c843b0262) (w 0xe410f8a4901f2 0x5fc3324037801e 0x70433086690cd6 0xe606285b30266)) (q (w 0x19845118021024d 0xe424480c50b66 0x86007802b006e 0xf92012c56b0049) (w 0x288c0638127057a 0x8401280378912 0xa401780990012 0x3c01780ad001e))) (q (q (w 0x199c08882408043 0xe941c482710c8e 0x54014800f092a 0x11c065402f8042) (w 0x29c0178aaf0916 0x954004830d0f7a 0x84014800f092a 0x3043de8008805f)) (q (w 0x19aa017c021005e 0x22c37e4039808e 0x10c02387008087 0x3c05a8255061a) (w 0x10e01780210052 0x191c075807f0cc9 0x1c04a81bb0cc6 0x1704043808b0382)))) (q (q (q (w 0x22c0e08663018a 0x10c0178029001e 0x122c02f866a800f 0x5242c8800f092a) (w 0x3ac3238255061a 0xa400380210cc6 0x20c32340078086 0x41c0a3818c805f)) (q (w 0xb407c856b00ae 0xac3de821f0916 0xae00780e30012 0x173403680450765) (w 0xcec1e982a1014e 0x199433587bd018a 0x19c433180190cd2 0xb6245856b002e))) (q (q (w 0x122433582d300f1 0x25c02d8333020e 0xb4032853d0166 0xae013800f0056) (w 0x1ef405380350cc5 0x9c00780e30012 0x2dc01580c50b82 0xae0148021000e)) (q (w 0x2dc01580270059 0x3c0148021000e 0x9c03b853c804f 0x1e0148021000e) (w 0x3f2010c3a51565 0x12440038005014a 0x14001800f0186 0x121c00c4027800e))))) (q (q (q (q (w 0x1224093402981f6 0xec01480af004a 0x2aac00281150042 0xa2010c0b901f6) (w 0x1c01380b9000a 0x1d5c49a8054804b 0x8044ed821301a6 0x7400280030252)) (q (w 0xe05c80fb0036 0x9400180370031 0x2e455580fb0042 0x3c0038005004e) (w 0x19aa003c06b0007 0x191c3308667040a 0x6e24780198cc6 0x1bf400d803b0229))) (q (q (w 0x6200dc4870276 0x66247848700a6 0x64243801f0175 0x3c24780f30036) (w 0xc003803d00a2 0x198c04986668033 0x191c0178a23070a 0x17cc040401b8ad6)) (q (w 0x123c243856b03de 0x1f4200cc019001e 0x164198800b074a 0x33c06285cd0012) (w 0x6401e8051007e 0xc0c436401d8006 0x33c00580590eda 0x2e001803d007e)))) (q (q (q (w 0x1734035801b02e6 0x740078019018a 0x4c109401b8006 0x173400540138076) (w 0x4640098173018a 0x59c00380b9001a 0x6401f801b0076 0x18c001801d001e)) (q (w 0xc01e80cf0032 0x3601886628017 0x3b2009c4910015 0x1994075833b03e2) (w 0x3142e080110cc6 0x2c24a8255061a 0x4c001803d001e 0x6e245800a8033))) (q (q (w 0x125400880170031 0xc01e8051007e 0xc3401c40118016 0x4c005800f04aa) (w 0x2fc00340118022 0xc01e801b0022 0x36400640078016 0x33c03580c50b9a)) (q (w 0x1c0058003007a 0x199c0df80dc8007 0x46c0008084800f 0x2c2000c023020a) (w 0x8d403e8085151a 0x4943f683030706 0x6dc18480710656 0x12242db80c900f6))))))) (q (q (q (w 0xc02e800f0212 0xdc40dd82168017 0xe12006c03d036e 0x121c007856b1446) (w 0x46323848f0cce 0xc6c2b58a230311 0x19c43f682c508ce 0x6440b881af0cca)) (q (w 0x1984007866b1492 0x4e00183a50cd2 0x213408881950019 0x16dc04681250cce) (w 0xe9400980490912 0x199200bc003001e 0x288c06f8321050e 0x204c23282f70ad6))) (q (w 0x5c41d5833d0de2 0x19ac33486610526 0x6600780031492 0x19c40f785f30081) (w 0x198400780190037 0x1d8cd2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335092936727086858354),(1,115),(3,614087780616310729124730036271),(5,132505581240503),(6,93700089934861601302044710),(7,46),(8,15772270774),(9,1121528264315822286),(10,14161666199),(11,1121524964505796663),(12,1139547611030438094),(13,1135039054673993775),(14,136905305702606),(25,1396215945881862182),(29,16980041901),(30,1794203),(37,13577938677304903983151),(38,100615649935474),(39,36574212297355938035589142),(46,12282388594),(51,626472924366164553916940410994),(53,1269894),(54,47834259308566),(61,124258908299378),(66,100616455241842),(71,579425456084811334407837638703),(72,14698070158),(76,14429905030),(77,136904768463029),(78,101167352037490),(79,1017914133247639666),(80,1080921090475548710),(81,1058449278807416946),(84,1139547609688113266),(85,1099006961804787759),(98,428),(100,16174719090),(106,138550546153626),(107,1053940179675463727),(109,15772041355),(117,12214525975),(119,623996741834741925980799418482),(122,12281856078),(127,14698381490),(132,12282126450),(134,8633923003842873409583),(135,8486331036853211119663),(137,1017933376915955826),(138,136901479989383),(143,118209782046834),(144,1139539910623338610),(146,8892366592403075424370),(158,1139547611097440370),(164,432),(191,12322934006825852985391),(202,311),(215,995415378846400626),(224,139102919475354),(225,9298276030114432434290),(233,7261870192064704909931283600498710),(247,413),(249,64984227425315542352191535),(286,9335070416529591173234),(293,563013732679901276),(298,420),(313,120410953375858),(316,4464621029226292109350),(319,134155586912370),(327,53801811172330366824841242),(329,139104933027954),(331,12618036865563303231567),(351,1657386792527921200),(359,14698537099),(373,1139534964968824946),(390,3449191),(405,16174973137),(414,16711885004),(493,1139547610090717298),(676,12282159242),(693,16106528815),(712,3547447),(729,3514703),(731,1974499),(736,3514711),(911,9799065678),(1111,1139544862318362829),(1168,981904030141407378),(1263,136901614297260),(1302,8634098644228005576842),(1316,1080992568866095151),(1344,126458200178759),(1367,16644489273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537776 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x4f4457833d0151 0x74a00fc0030526 0x9540368591061a 0x12243338a810292) (w 0x5c33180eb003a 0x191c00786610022 0x1e0038662802f 0x7601e82730381)) (q (w 0x199406285b302fd 0x19a4001800f003a 0x19ac334800f0036 0x3ac1cc804e8037) (w 0x1984001801b0cc6 0x5c3378aaf0c8e 0xe4c047401b8022 0x7419581af07ee))) (q (q (w 0x1224200800f05d6 0xe4c092401d8006 0x7407781af011e 0x10043378647001e) (w 0x122400380030912 0x2abc33780110036 0x1e0078647002e 0x123c4ef8549021d)) (q (w 0x17406d800f0242 0x152402640118006 0x70a00bc003007a 0x1408c8a2d047a) (w 0x2f404c8085041e 0xa3a002c05d023e 0x28c1e980cf048e 0x199405c8115009a)))) (q (q (q (w 0x4400b80090ce2 0xc084805d01b6 0x2400580128013 0x26c20b809e8017) (w 0x17401e80ff01aa 0x87403580d48023 0x107c042809d0172 0x6452480110226)) (q (w 0x24001805d001e 0xf406a40098016 0x7c2db80c90226 0xc02e800b0012) (w 0x21408380a08013 0x123c33384270a92 0x3c24380db0cd6 0x19bc001805d0cc2))) (q (q (w 0x4086400b8012 0xc007803b1492 0x198402580070016 0x2c0f785f30cd2) (w 0x1ea000c00f000e 0x199c20082970662 0x3142e080010912 0x2c00286630732)) (q (w 0x198400380090cde 0x1624880018006 0x199c337811104f1 0x2003c6470cd6) (w 0x2440334009892a 0x122c05580150e3e 0xc04007829307b6 0xca005c4010006))))) (q (q (q (w 0x3406b86630376 0x191c007803d059e 0xc000830101ea 0x9fc1d28920801b) (w 0x109426a850f0156 0x15ac1e982bf0496 0x17cc200866b08ce 0x19a4005867103de)) (q (w 0x2e332800f0006 0x2c08881950019 0xc0407a86470cce 0x240028401001e) (w 0x1600180010916 0x1c33581f30cc5 0xc0407a8647155e 0x1433780030002))) (w 0x122c00780090cce 0x2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h32 h55 h59 h61 h76 h79 h80 h95 h97 h111 h112 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3903 u32 32) u72 72) u96 96)
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2537776 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1366 u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3833⟩,⟨Z406,Z1778,(R Z2802 u114 114),Z4127⟩,⟨(R u82 Z907 82),Z1958,(R Z3094 u59 59),(R u82 Z907 82)⟩,⟨(R u82 Z1119 82),Z2198,Z3553,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1441 u76 76) u96 96),(R u119 Z2639 119),Z3868⟩,⟨(R u14 (R u12 Z471 12) 14),(R u34 Z1802 34),Z2872,(R u14 (R u12 Z471 12) 14)⟩,⟨Z962,(R u8 Z2021 8),(R Z3199 u61 61),Z962⟩,⟨(R u119 Z1171 119),Z2252,Z3620,(R u119 Z1171 119)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1496 u95 95) u125 125),(R Z2696 u114 114),Z4029⟩,⟨(R Z562 u76 76),Z1855,(R (R Z2933 u59 59) u61 61),(R Z562 u76 76)⟩,⟨(R u82 Z1011 82),Z2083,(R u63 Z3265 63),(R u82 Z1011 82)⟩,⟨Z1241,Z2320,Z3722,Z1241⟩⟩,⟨⟨(R u8 Z306 8),(R u63 Z1568 63),(R u119 Z2742 119),(R (R Z4067 u32 32) u96 96)⟩,⟨(R u79 Z659 79),(R Z1901 u97 97),Z2992,(R u79 Z659 79)⟩,⟨Z1064,(R u34 Z2122 34),Z3410,Z1064⟩,⟨(R Z1285 u81 81),Z2363,Z3799,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1375,Z2598,Z3840⟩,⟨Z429,Z1782,(R u127 (R u119 Z2837 119) 127),Z4154⟩,⟨Z922,(R Z1983 u55 55),Z3112,Z922⟩,⟨Z1140,(R (R Z2217 u111 111) u123 123),Z3574,Z1140⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z1447,Z2653,Z3876⟩,⟨(R u12 Z516 12),(R u98 Z1826 98),(R Z2881 u55 55),(R u12 Z516 12)⟩,⟨(R Z967 u81 81),(R u112 Z2045 112),Z3221,(R Z967 u81 81)⟩,⟨(R u8 Z1185 8),(R u112 Z2261 112),Z3641,(R u8 Z1185 8)⟩⟩,⟨⟨(R u65 Z238 65),(R u14 Z1506 14),Z2707,Z4038⟩,⟨(R (R u12 Z586 12) u16 16),Z1868,Z2948,(R (R u12 Z586 12) u16 16)⟩,⟨Z1027,Z2094,Z3318,Z1027⟩,⟨Z1251,(R (R Z2326 u111 111) u125 125),Z3737,Z1251⟩⟩,⟨⟨Z319,(R u98 Z1735 98),Z2756,(R (R Z4074 u32 32) u96 96)⟩,⟨(R Z669 u78 78),(R u34 Z1906 34),Z2998,(R Z669 u78 78)⟩,⟨(R Z1074 u81 81),(R u98 Z2148 98),Z3458,(R Z1074 u81 81)⟩,⟨(R u82 Z1316 82),(R u63 Z2394 63),Z3806,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R u65 Z446 65),Z1792,(R u127 (R u119 Z2846 119) 127),Z4161⟩,⟨Z935,(R u119 Z1990 119),(R (R Z3119 u123 123) u128 128),Z935⟩,⟨(R Z1154 u55 55),(R (R Z2222 u111 111) u123 123),Z3579,(R Z1154 u55 55)⟩⟩,⟨⟨Z194,(R Z1471 u61 61),(R Z2671 u50 50),Z3883⟩,⟨Z532,(R u98 Z1837 98),(R u119 Z2888 119),Z532⟩,⟨(R u82 Z997 82),Z2064,(R (R Z3225 u125 125) u128 128),(R u82 Z997 82)⟩,⟨(R u8 Z1201 8),Z2285,Z3684,(R u8 Z1201 8)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R u14 Z1510 14),(R (R Z2724 u55 55) u61 61),Z4046⟩,⟨(R u14 Z624 14),Z1886,(R (R Z2961 u123 123) u125 125),(R u14 Z624 14)⟩,⟨Z1039,Z2103,Z3328,Z1039⟩,⟨Z1264,(R u14 Z2338 14),Z3756,Z1264⟩⟩,⟨⟨(R u79 Z344 79),Z1746,Z2781,(R (R Z4078 u32 32) u96 96)⟩,⟨(R (R u14 Z695 14) u16 16),(R u34 Z1917 34),(R Z3013 u114 114),(R (R u14 Z695 14) u16 16)⟩,⟨(R u18 Z1089 18),(R u98 Z2158 98),Z3500,(R u18 Z1089 18)⟩,⟨(R u82 Z1328 82),(R u112 (R u80 Z2474 80) 112),Z3817,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u12 Z1410 12),Z2623,Z3862⟩,⟨(R u65 Z452 65),(R Z1796 u97 97),(R u127 (R u119 Z2852 119) 127),(R u65 Z452 65)⟩,⟨Z951,(R Z2006 u111 111),Z3177,Z951⟩,⟨(R u119 Z1162 119),(R u12 Z2233 12),Z3595,(R u119 Z1162 119)⟩⟩,⟨⟨(R u65 Z221 65),Z1479,Z2690,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u79 Z555 79),(R u98 Z1841 98),Z2912,(R u79 Z555 79)⟩,⟨(R u82 Z1007 82),Z2074,(R u63 Z3235 63),(R u82 Z1007 82)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z2302 u61 61),Z3716,(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R (R Z1549 u78 78) u96 96),(R u119 Z2730 119),Z4053⟩,⟨(R u14 Z628 14),Z1894,Z2969,(R u14 Z628 14)⟩,⟨Z1052,(R Z2112 u97 97),Z3337,Z1052⟩,⟨Z1274,(R u112 Z2356 112),Z3786,Z1274⟩⟩,⟨⟨(R u8 Z359 8),Z1763,Z2794,Z4109⟩,⟨(R u79 Z761 79),(R u98 Z1943 98),Z3071,(R u79 Z761 79)⟩,⟨(R u82 Z1109 82),(R Z2191 u59 59),Z3539,(R u82 Z1109 82)⟩,⟨Z1352,Z2488,Z3829,Z1352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1367 u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3835⟩,⟨(R u1 Z421 1),Z1779,(R Z2804 u114 114),Z4128⟩,⟨(R u82 Z910 82),Z1969,(R Z3095 u59 59),(R u82 Z910 82)⟩,⟨(R u82 Z1120 82),Z2200,Z3561,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1443 u76 76) u96 96),(R Z2644 u123 123),Z3873⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u34 Z1803 34),Z2873,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨Z963,(R u8 Z2027 8),(R Z3200 u61 61),Z963⟩,⟨(R u119 Z1174 119),(R u112 Z2254 112),Z3632,(R u119 Z1174 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1497 u95 95) u125 125),(R Z2697 u114 114),Z4031⟩,⟨(R u12 Z569 12),Z1860,(R (R Z2934 u59 59) u61 61),(R u12 Z569 12)⟩,⟨(R u82 Z1012 82),(R Z2089 u33 33),(R u63 Z3266 63),(R u82 Z1012 82)⟩,⟨Z1245,(R (R Z2323 u111 111) u125 125),Z3724,Z1245⟩⟩,⟨⟨(R u8 Z307 8),(R u63 Z1571 63),(R Z2751 u125 125),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u79 Z660 79),(R Z1903 u97 97),Z2994,(R u79 Z660 79)⟩,⟨Z1069,(R u34 Z2125 34),Z3432,Z1069⟩,⟨(R Z1286 u81 81),(R u112 Z2367 112),Z3801,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1381,Z2604,Z3841⟩,⟨(R u65 Z440 65),Z1789,(R u127 (R u119 Z2840 119) 127),Z4155⟩,⟨Z924,(R Z1984 u55 55),Z3113,Z924⟩,⟨Z1146,(R Z2218 u111 111),Z3575,Z1146⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1464,Z2654,Z3880⟩,⟨(R u12 Z521 12),(R u98 Z1827 98),(R Z2882 u55 55),(R u12 Z521 12)⟩,⟨(R Z969 u81 81),(R u112 Z2051 112),Z3222,(R Z969 u81 81)⟩,⟨(R u8 Z1188 8),(R u112 Z2266 112),Z3680,(R u8 Z1188 8)⟩⟩,⟨⟨(R u65 Z239 65),Z1507,Z2710,Z4039⟩,⟨(R (R u12 Z587 12) u16 16),Z1880,Z2958,(R (R u12 Z587 12) u16 16)⟩,⟨Z1032,Z2096,Z3319,Z1032⟩,⟨(R Z1256 u17 17),(R (R Z2328 u111 111) u125 125),Z3738,(R Z1256 u17 17)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1736 98),Z2757,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u14 Z680 14),(R u34 Z1910 34),Z3003,(R u14 Z680 14)⟩,⟨(R Z1075 u81 81),(R u98 Z2151 98),Z3488,(R Z1075 u81 81)⟩,⟨(R u82 Z1319 82),(R u63 Z2396 63),Z3808,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3859⟩,⟨(R u65 Z447 65),(R Z1793 u97 97),(R u127 (R u119 Z2847 119) 127),Z4162⟩,⟨Z936,(R u119 Z1996 119),(R (R Z3120 u123 123) u128 128),Z936⟩,⟨(R Z1155 u55 55),Z2223,Z3589,(R Z1155 u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1472 u61 61),Z2678,Z3884⟩,⟨(R u79 Z550 79),(R u98 Z1838 98),(R u119 Z2891 119),(R u79 Z550 79)⟩,⟨(R u82 Z998 82),Z2065,(R (R Z3226 u125 125) u128 128),(R u82 Z998 82)⟩,⟨(R (R Z1229 u72 72) u96 96),(R Z2297 u61 61),Z3686,(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨Z283,Z1533,(R (R Z2726 u55 55) u61 61),Z4047⟩,⟨(R u14 Z625 14),Z1887,(R (R Z2964 u123 123) u125 125),(R u14 Z625 14)⟩,⟨Z1043,Z2106,Z3331,Z1043⟩,⟨Z1265,(R u14 Z2339 14),Z3763,Z1265⟩⟩,⟨⟨(R u79 Z346 79),Z1751,Z2787,Z4103⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1932 98),(R Z3015 u114 114),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3524,(R u18 Z1094 18)⟩,⟨(R u82 Z1329 82),(R u112 (R u80 Z2476 80) 112),Z3826,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u12 Z1414 12),(R u119 Z2626 119),Z3863⟩,⟨Z455,(R Z1798 u97 97),(R u119 Z2855 119),Z455⟩,⟨Z952,Z2011,Z3191,Z952⟩,⟨(R u119 Z1165 119),(R u12 Z2239 12),Z3596,(R u119 Z1165 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1490,Z2691,Z4023⟩,⟨(R u79 Z556 79),Z1850,Z2921,(R u79 Z556 79)⟩,⟨(R u82 Z1008 82),Z2076,(R u63 Z3236 63),(R u82 Z1008 82)⟩,⟨Z1235,Z2307,Z3718,Z1235⟩⟩,⟨⟨Z300,(R (R Z1550 u78 78) u96 96),Z2733,Z4059⟩,⟨(R u79 Z656 79),Z1898,Z2971,(R u79 Z656 79)⟩,⟨Z1057,(R Z2114 u97 97),Z3339,Z1057⟩,⟨Z1277,(R u112 Z2357 112),Z3787,Z1277⟩⟩,⟨⟨(R u8 Z372 8),Z1765,Z2795,Z4110⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1948 98),Z3089,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R Z2193 u59 59),Z3540,(R u82 Z1113 82)⟩,⟨(R Z1363 u59 59),Z2499,Z3830,(R Z1363 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1369,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3837⟩,⟨(R u1 Z423 1),Z1780,(R Z2805 u114 114),Z4129⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1979 u55 55),(R Z3096 u59 59),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1126,Z2205,Z3566,Z1126⟩⟩,⟨⟨Z139,(R (R Z1445 u76 76) u96 96),Z2647,Z3874⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u34 Z1811 34),Z2877,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R Z964 u81 81),(R u112 Z2039 112),(R Z3201 u61 61),(R Z964 u81 81)⟩,⟨(R Z1176 u95 95),(R u112 Z2255 112),Z3635,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1499 u95 95) u125 125),Z2700,Z4034⟩,⟨(R u12 Z574 12),Z1866,(R (R Z2935 u59 59) u61 61),(R u12 Z574 12)⟩,⟨Z1021,Z2091,(R u63 Z3269 63),Z1021⟩,⟨Z1247,(R Z2324 u111 111),Z3733,Z1247⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z1574 u15 15) u32 32),Z2753,(R (R Z4069 u32 32) u96 96)⟩,⟨Z663,(R Z1904 u97 97),Z2995,Z663⟩,⟨(R Z1070 u81 81),(R u34 Z2134 34),Z3439,(R Z1070 u81 81)⟩,⟨(R u18 Z1297 18),(R u112 Z2369 112),Z3803,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1389 u95 95) u123 123),Z2610,Z3849⟩,⟨(R u65 Z441 65),Z1790,(R u127 (R u119 Z2841 119) 127),Z4158⟩,⟨Z926,Z1985,Z3117,Z926⟩,⟨(R Z1151 u55 55),(R (R Z2219 u111 111) u123 123),Z3577,(R Z1151 u55 55)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z1469 u61 61),Z2655,Z3881⟩,⟨(R u12 Z522 12),(R u98 Z1828 98),(R Z2883 u55 55),(R u12 Z522 12)⟩,⟨Z970,(R u112 Z2054 112),Z3223,Z970⟩,⟨(R u8 Z1192 8),(R Z2273 u76 76),Z3682,(R u8 Z1192 8)⟩⟩,⟨⟨Z244,(R u14 Z1508 14),(R (R Z2721 u55 55) u61 61),Z4040⟩,⟨(R (R u12 Z590 12) u16 16),Z1881,(R (R Z2959 u123 123) u125 125),(R (R u12 Z590 12) u16 16)⟩,⟨Z1037,Z2097,Z3325,Z1037⟩,⟨(R Z1259 u17 17),Z2329,Z3739,(R Z1259 u17 17)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1739 98),Z2762,(R (R Z4076 u32 32) u96 96)⟩,⟨(R (R u14 Z693 14) u16 16),(R u34 Z1911 34),Z3004,(R (R u14 Z693 14) u16 16)⟩,⟨Z1076,(R u98 Z2154 98),Z3495,Z1076⟩,⟨(R u82 Z1323 82),(R u63 Z2399 63),Z3810,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1394,(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R u65 Z449 65),(R Z1794 u97 97),(R u127 (R u119 Z2849 119) 127),(R u65 Z449 65)⟩,⟨(R Z941 u17 17),(R u119 Z2000 119),(R Z3121 u123 123),(R Z941 u17 17)⟩,⟨(R u119 Z1159 119),(R u12 Z2227 12),Z3591,(R u119 Z1159 119)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1473 u61 61),Z2681,Z3885⟩,⟨(R u79 Z551 79),(R u98 Z1839 98),Z2897,(R u79 Z551 79)⟩,⟨(R u82 Z999 82),Z2067,(R (R Z3227 u125 125) u128 128),(R u82 Z999 82)⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z2299 u61 61),Z3688,(R (R Z1232 u72 72) u96 96)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1535,(R u119 Z2727 119),Z4048⟩,⟨(R u14 Z626 14),Z1892,Z2965,(R u14 Z626 14)⟩,⟨(R Z1044 u17 17),Z2109,Z3333,(R Z1044 u17 17)⟩,⟨Z1268,(R u14 Z2348 14),Z3774,Z1268⟩⟩,⟨⟨(R Z349 u72 72),Z1752,Z2788,Z4104⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1936 98),(R Z3016 u114 114),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1103 82),Z2166,Z3536,(R u82 Z1103 82)⟩,⟨(R u82 Z1332 82),(R u112 (R u80 Z2479 80) 112),Z3827,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1424,(R u119 Z2632 119),Z3864⟩,⟨(R u14 (R u12 Z460 12) 14),Z1799,Z2859,(R u14 (R u12 Z460 12) 14)⟩,⟨Z960,(R u8 Z2015 8),Z3195,Z960⟩,⟨Z1167,(R u12 Z2243 12),Z3606,Z1167⟩⟩,⟨⟨(R u65 Z226 65),(R Z1494 u95 95),Z2692,Z4024⟩,⟨(R u79 Z557 79),Z1852,Z2922,(R u79 Z557 79)⟩,⟨(R u82 Z1009 82),Z2077,(R u63 Z3246 63),(R u82 Z1009 82)⟩,⟨Z1236,Z2309,Z3719,Z1236⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z1552 u78 78) u96 96),Z2736,Z4060⟩,⟨(R u79 Z657 79),(R Z1899 u97 97),Z2972,(R u79 Z657 79)⟩,⟨Z1058,(R Z2115 u97 97),Z3341,Z1058⟩,⟨Z1280,(R u112 Z2358 112),Z3789,Z1280⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z1766,Z2799,Z4111⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1949 98),(R Z3092 u59 59),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1114 82),(R Z2195 u59 59),Z3542,(R u82 Z1114 82)⟩,⟨(R Z1364 u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3831,(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1370,Z2594,Z3839⟩,⟨(R u1 Z424 1),Z1781,(R u127 (R u119 Z2834 119) 127),Z4130⟩,⟨Z917,(R Z1982 u55 55),Z3111,Z917⟩,⟨Z1129,Z2211,Z3572,Z1129⟩⟩,⟨⟨Z141,(R (R Z1446 u76 76) u96 96),Z2652,Z3875⟩,⟨Z512,(R u34 Z1815 34),(R Z2880 u55 55),Z512⟩,⟨(R Z966 u81 81),(R u112 Z2042 112),Z3220,(R Z966 u81 81)⟩,⟨Z1182,Z2257,Z3639,Z1182⟩⟩,⟨⟨(R u65 Z237 65),Z1500,Z2706,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u12 Z585 12),Z1867,(R (R Z2938 u59 59) u61 61),(R u12 Z585 12)⟩,⟨Z1023,Z2093,Z3317,Z1023⟩,⟨Z1248,(R (R Z2325 u111 111) u125 125),Z3735,Z1248⟩⟩,⟨⟨Z316,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2755,(R (R Z4073 u32 32) u96 96)⟩,⟨Z664,Z1905,Z2997,Z664⟩,⟨(R Z1072 u81 81),(R u98 Z2145 98),Z3456,(R Z1072 u81 81)⟩,⟨Z1311,(R Z2380 u78 78),Z3805,Z1311⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨(R u65 Z443 65),Z1791,(R u127 (R u119 Z2843 119) 127),Z4159⟩,⟨Z934,(R u119 Z1987 119),(R (R Z3118 u123 123) u128 128),Z934⟩,⟨(R Z1153 u55 55),(R (R Z2221 u111 111) u123 123),Z3578,(R Z1153 u55 55)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z1470 u61 61),Z2656,Z3882⟩,⟨Z528,(R u98 Z1836 98),(R Z2884 u55 55),Z528⟩,⟨(R u18 Z983 18),(R Z2060 u72 72),(R (R Z3224 u125 125) u128 128),(R u18 Z983 18)⟩,⟨(R u8 Z1198 8),Z2276,Z3683,(R u8 Z1198 8)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z1509,(R (R Z2722 u55 55) u61 61),Z4044⟩,⟨Z618,Z1882,(R (R Z2960 u123 123) u125 125),Z618⟩,⟨Z1038,Z2102,Z3327,Z1038⟩,⟨Z1262,(R u14 Z2336 14),Z3741,Z1262⟩⟩,⟨⟨(R u79 Z343 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2779 u50 50),(R (R Z4077 u32 32) u96 96)⟩,⟨(R (R u14 Z694 14) u16 16),(R u34 Z1916 34),Z3007,(R (R u14 Z694 14) u16 16)⟩,⟨(R u18 Z1083 18),(R u98 Z2157 98),Z3496,(R u18 Z1083 18)⟩,⟨(R u82 Z1325 82),(R u112 Z2472 112),Z3813,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u12 Z1404 12),(R u119 Z2621 119),Z3861⟩,⟨(R u65 Z450 65),(R Z1795 u97 97),(R u127 (R u119 Z2850 119) 127),(R u65 Z450 65)⟩,⟨Z948,(R u119 Z2003 119),(R (R Z3122 u123 123) u128 128),Z948⟩,⟨Z1161,(R u12 Z2232 12),Z3594,Z1161⟩⟩,⟨⟨(R u1 Z211 1),Z1478,Z2682,Z3886⟩,⟨Z554,(R u98 Z1840 98),(R Z2911 u128 128),Z554⟩,⟨(R u82 Z1000 82),Z2070,(R Z3229 u128 128),(R u82 Z1000 82)⟩,⟨(R (R Z1233 u72 72) u96 96),(R Z2300 u61 61),Z3706,(R (R Z1233 u72 72) u96 96)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R Z1547 u78 78) u96 96),(R u119 Z2729 119),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u14 Z627 14),Z1893,Z2966,(R u14 Z627 14)⟩,⟨Z1051,(R Z2111 u97 97),Z3335,Z1051⟩,⟨Z1273,(R u14 Z2349 14),Z3784,Z1273⟩⟩,⟨⟨(R u8 Z357 8),Z1754,Z2793,Z4108⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1937 98),(R Z3017 u114 114),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1107 82),Z2170,Z3538,(R u82 Z1107 82)⟩,⟨Z1341,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3828,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1429,(R u119 Z2633 119),Z3866⟩,⟨(R u12 Z462 12),(R u34 Z1800 34),Z2870,(R u12 Z462 12)⟩,⟨Z961,(R u8 Z2018 8),(R Z3198 u61 61),Z961⟩,⟨(R u119 Z1168 119),(R u112 Z2250 112),Z3613,(R u119 Z1168 119)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1495 u95 95) u125 125),Z2693,Z4028⟩,⟨Z558,Z1854,Z2932,Z558⟩,⟨(R u82 Z1010 82),Z2080,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u82 Z1010 82)⟩,⟨Z1239,Z2311,Z3721,Z1239⟩⟩,⟨⟨(R u8 Z304 8),(R u63 Z1566 63),(R u119 Z2739 119),Z4061⟩,⟨(R u79 Z658 79),(R Z1900 u97 97),(R Z2989 u50 50),(R u79 Z658 79)⟩,⟨Z1063,(R Z2116 u97 97),Z3399,Z1063⟩,⟨(R Z1282 u81 81),Z2361,Z3791,(R Z1282 u81 81)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z1777,(R Z2801 u114 114),Z4114⟩,⟨(R u82 Z906 82),Z1955,(R Z3093 u59 59),(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R Z2196 u59 59),Z3543,(R u82 Z1115 82)⟩,⟨(R Z1365 u59 59),Z2525,Z3832,(R Z1365 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
