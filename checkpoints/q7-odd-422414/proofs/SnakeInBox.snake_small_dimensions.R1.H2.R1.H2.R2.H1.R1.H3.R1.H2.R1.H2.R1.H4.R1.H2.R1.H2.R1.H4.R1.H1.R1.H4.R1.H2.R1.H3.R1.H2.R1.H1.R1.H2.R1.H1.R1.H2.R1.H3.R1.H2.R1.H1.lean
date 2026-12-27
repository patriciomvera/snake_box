import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2539081 : Store4 := (node (node (node (node (node (lf 155655) (lf 14564368595) (lf 3457383) (lf 155655)) (node (lf 10551960966121102983190) (lf 123709890977997) (lf 117658348077086) (lf 10551960966121102983190)) (node (lf 7717937171) (lf 8389500973) (lf 7717937171) (lf 7717937171)) (node (lf 58829979607051) (lf 3195173) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 43433863553039) (lf 119311441649815) (lf 3375481) (lf 43433863553039)) (node (lf 270365) (lf 6376054863) (lf 2064508) (lf 270365)) (node (lf 12617998490) (lf 16376553682) (lf 12617998490) (lf 12617998490)) (node (lf 15906480331) (lf 3408183) (lf 15906480331) (lf 15906480331))) (node (node (lf 3422773267) (lf 729161) (lf 3441023) (lf 3422773267)) (node (lf 6912532487) (lf 1892455) (lf 119861129461846) (lf 6912532487)) (node (lf 21475328048) (lf 206715971502168) (lf 21475328048) (lf 21475328048)) (node (lf 1712209) (lf 3547567) (lf 1712209) (lf 1712209))) (node (node (lf 50029859676187) (lf 120960977551514) (lf 138548129792016) (lf 50029859676187)) (node (lf 11812593806) (lf 860201) (lf 138554169589866) (lf 11812593806)) (node (lf 118211393167559) (lf 3285391) (lf 118211393167559) (lf 118211393167559)) (node (lf 63228026216531) (lf 3490135) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 4764852231) (lf 16443449557) (lf 3244397) (lf 4764852231)) (node (lf 88521357615247) (lf 139103053766861) (lf 128653464518686) (lf 88521357615247)) (node (lf 11363716799950764785684) (lf 7047094321) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 129207314784459) (lf 3326245) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 43432789794823) (lf 118761685827734) (lf 3473785) (lf 43432789794823)) (node (lf 270353) (lf 53332555800657) (lf 117660227125306) (lf 270353)) (node (lf 4094124085) (lf 7852679253) (lf 4094124085) (lf 4094124085)) (node (lf 15906611405) (lf 3359035) (lf 15906611405) (lf 15906611405))) (node (node (lf 1237015) (lf 52233044189259) (lf 85771570872336) (lf 1237015)) (node (lf 58827831894059) (lf 1612345848116297766) (lf 123159932829786) (lf 58827831894059)) (node (lf 178126521466952) (lf 1711436585662906428) (lf 178126521466952) (lf 178126521466952)) (node (lf 5436465225) (lf 3342661) (lf 5436465225) (lf 5436465225))) (node (node (lf 50029859659787) (lf 53332555817037) (lf 113260167282716) (lf 50029859659787)) (node (lf 3288719401) (lf 1630362445917470762) (lf 3288719401) (lf 3288719401)) (node (lf 126458200129735) (lf 3416479) (lf 126458200129735) (lf 126458200129735)) (node (lf 12470512453668838203410) (lf 3244381) (lf 12470512453668838203410) (lf 12470512453668838203410)))) (node (node (node (lf 1638537) (lf 52232775720983) (lf 3457393) (lf 1638537)) (node (lf 87971601760398) (lf 8265136760400524181660) (lf 1523770) (lf 87971601760398)) (node (lf 170427658059798) (lf 202317119488048) (lf 170427658059798) (lf 170427658059798)) (node (lf 128657491853515) (lf 3359023) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 113810124972175) (lf 53332287348809) (lf 3375485) (lf 113810124972175)) (node (lf 123705863954577) (lf 12986944728738332016672) (lf 128655343566906) (lf 123705863954577)) (node (lf 4094074909) (lf 13724936101522781667380) (lf 4094074909) (lf 4094074909)) (node (lf 12322848423588720623686) (lf 3277117) (lf 12322848423588720623686) (lf 12322848423588720623686))) (node (node (lf 2080563219) (lf 12765570287955624935450) (lf 102264245534736) (lf 2080563219)) (node (lf 1433647) (lf 1900775) (lf 138553095848026) (lf 1433647)) (node (lf 14228750536) (lf 1139544861982818492) (lf 14228750536) (lf 14228750536)) (node (lf 6510223433) (lf 3244363) (lf 6510223433) (lf 6510223433))) (node (node (lf 120407194837147) (lf 68725718605901) (lf 126454307012636) (lf 120407194837147)) (node (lf 401453) (lf 1933547) (lf 401453) (lf 401453)) (node (lf 14027399367) (lf 3547567) (lf 14027399367) (lf 14027399367)) (node (lf 133605361377491) (lf 3490145) (lf 133605361377491) (lf 133605361377491)))) (node (node (node (lf 112710479126669) (lf 12617996333166656798742) (lf 3424627) (lf 112710479126669)) (node (lf 270367) (lf 6510338079) (lf 1835104) (lf 270367)) (node (lf 1414163272303001642) (lf 1666395641519685682) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241787981) (lf 3277107) (lf 6241787981) (lf 6241787981))) (node (node (lf 7674638256168252833928) (lf 6510288981) (lf 3539325) (lf 7674638256168252833928)) (node (lf 56628003282983) (lf 1013430876934635680) (lf 126457662455886) (lf 56628003282983)) (node (lf 95509714816837451367415836) (lf 206715971502168) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 114363102478534) (lf 3440961) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 5838659591) (lf 121510733373595) (lf 123154966773776) (lf 5838659591)) (node (lf 1360113478899417102) (lf 1908841) (lf 128658296356966) (lf 1360113478899417102)) (node (lf 47834057990151) (lf 3162371) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709085556881) (lf 3293523) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 8117414157133615939732) (lf 68725987057741) (lf 1294366) (lf 8117414157133615939732)) (node (lf 3959857203) (lf 8389501035) (lf 3959857203) (lf 3959857203)) (node (lf 15638077641) (lf 3440927) (lf 15638077641) (lf 15638077641)) (node (lf 7852433491) (lf 3342691) (lf 7852433491) (lf 7852433491))))) (node (node (node (node (lf 141838208024582) (lf 14832804051) (lf 3359083) (lf 141838208024582)) (node (lf 10551960966121102983182) (lf 139103322218715) (lf 119857371365406) (lf 10551960966121102983182)) (node (lf 11289920815357093109778) (lf 13429788191944845393964) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12175256455500821782538) (lf 3227941) (lf 12175256455500821782538) (lf 12175256455500821782538))) (node (node (lf 25840603750411) (lf 118761685926086) (lf 3408249) (lf 25840603750411)) (node (lf 6509830173) (lf 6376054815) (lf 119858445107246) (lf 6509830173)) (node (lf 12617998490) (lf 1990866) (lf 12617998490) (lf 12617998490)) (node (lf 13758980237) (lf 3424567) (lf 13758980237) (lf 13758980237))) (node (node (lf 5570453523) (lf 123709622509781) (lf 3473791) (lf 5570453523)) (node (lf 10847144907794660253702) (lf 57731273482279) (lf 123159664394326) (lf 10847144907794660253702)) (node (lf 21475328032) (lf 2072701) (lf 21475328032) (lf 21475328032)) (node (lf 53331750412365) (lf 3178821) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 32437673615379) (lf 120410617757850) (lf 86871887822876) (lf 32437673615379)) (node (lf 11812593806) (lf 1908936) (lf 138554706460786) (lf 11812593806)) (node (lf 127007486189767) (lf 3293443) (lf 127007486189767) (lf 127007486189767)) (node (lf 50033618214931) (lf 3539287) (lf 50033618214931) (lf 50033618214931)))) (node (node (node (lf 2617434119) (lf 1761367) (lf 3285391) (lf 2617434119)) (node (lf 88521357582479) (lf 139103053766813) (lf 133051511095326) (lf 88521357582479)) (node (lf 20804157478) (lf 202317388120144) (lf 20804157478) (lf 20804157478)) (node (lf 129207314800843) (lf 3162407) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 43433863667727) (lf 118211594469526) (lf 3539321) (lf 43433863667727)) (node (lf 794657) (lf 12986944728738600517712) (lf 119859250413626) (lf 794657)) (node (lf 4094124077) (lf 7852679221) (lf 4094124077) (lf 4094124077)) (node (lf 1695823) (lf 3391803) (lf 1695823) (lf 1695823))) (node (node (lf 253975) (lf 51133398212635) (lf 86871082516496) (lf 253975)) (node (lf 4094042157) (lf 1612345848116068390) (lf 126458467762266) (lf 4094042157)) (node (lf 1679561) (lf 1711436585126035516) (lf 1679561) (lf 1679561)) (node (lf 6510223439) (lf 3162439) (lf 6510223439) (lf 6510223439))) (node (node (lf 50031738740763) (lf 68725987057755) (lf 117658213859356) (lf 50031738740763)) (node (lf 3288719377) (lf 1630362445917274154) (lf 3288719377) (lf 3288719377)) (node (lf 5436416071) (lf 3449251) (lf 5436416071) (lf 5436416071)) (node (lf 120410953392339) (lf 3318163) (lf 120410953392339) (lf 120410953392339)))) (node (node (node (lf 1812062219) (lf 52232641470487) (lf 3482023) (lf 1812062219)) (node (lf 87421510402190) (lf 6510338139) (lf 1687630) (lf 87421510402190)) (node (lf 33539064487963) (lf 1990771) (lf 33539064487963) (lf 33539064487963)) (node (lf 5436448843) (lf 3457327) (lf 5436448843) (lf 5436448843))) (node (node (lf 113811198713999) (lf 6510288983) (lf 3391869) (lf 113811198713999)) (node (lf 123705863938193) (lf 15101305049) (lf 138550948364346) (lf 123705863938193)) (node (lf 8389107765) (lf 139104664576213) (lf 8389107765) (lf 8389107765)) (node (lf 12322848423588720623630) (lf 3350935) (lf 12322848423588720623630) (lf 12322848423588720623630))) (node (node (lf 5838659603) (lf 12765570287405265141786) (lf 113259361976336) (lf 5838659603)) (node (lf 26941189349415) (lf 15571148998) (lf 126458870415456) (lf 26941189349415)) (node (lf 1630279) (lf 3129438) (lf 1630279) (lf 1630279)) (node (lf 123709085573325) (lf 3457359) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 120409073885339) (lf 68725718605853) (lf 128653330300956) (lf 120409073885339)) (node (lf 401449) (lf 15839617226) (lf 401449) (lf 401449)) (node (lf 14564270279) (lf 3383707) (lf 14564270279) (lf 14564270279)) (node (lf 119861130461395) (lf 3514795) (lf 119861130461395) (lf 119861130461395)))) (node (node (node (lf 1171471) (lf 12617996332616565440534) (lf 3277173) (lf 1171471)) (node (lf 6509830175) (lf 6376087639) (lf 1884262) (lf 6509830175)) (node (lf 1414163272303001626) (lf 1666395090623021106) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 7315628109) (lf 3309875) (lf 7315628109) (lf 7315628109))) (node (node (lf 1812127763) (lf 729173) (lf 3359103) (lf 1812127763)) (node (lf 6912548903) (lf 63229100089443) (lf 128656685744206) (lf 6912548903)) (node (lf 139100906021021) (lf 25233883240) (lf 139100906021021) (lf 139100906021021)) (node (lf 114363102478478) (lf 3473729) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 1753239) (lf 120410684874907) (lf 126453501706256) (lf 1753239)) (node (lf 1360113478899384334) (lf 860263) (lf 133056342933606) (lf 1360113478899384334)) (node (lf 12027664488512367419398) (lf 3187075) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 123709085524113) (lf 3342675) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1302559) (lf 53332555702301) (lf 95668115193886) (lf 1302559)) (node (lf 7717953587) (lf 7315742797) (lf 7717953587) (lf 7717953587)) (node (lf 15638143177) (lf 3490079) (lf 15638143177) (lf 15638143177)) (node (lf 6241853525) (lf 3359079) (lf 6241853525) (lf 6241853525))))) (node (node (node (node (lf 1543626759) (lf 16443416787) (lf 3391851) (lf 1543626759)) (node (lf 10551960966121102950414) (lf 123709890977949) (lf 123155906297886) (lf 10551960966121102950414)) (node (lf 4094074931) (lf 16913375436) (lf 4094074931) (lf 4094074931)) (node (lf 120410416455883) (lf 3260709) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 43432789794827) (lf 972895731106496662) (lf 3424633) (lf 43432789794827)) (node (lf 2214830097) (lf 6375989279) (lf 138550143057966) (lf 2214830097)) (node (lf 1532058) (lf 2007157) (lf 1532058) (lf 1532058)) (node (lf 14832771277) (lf 3506487) (lf 14832771277) (lf 14832771277))) (node (node (lf 3557007381) (lf 123709622509769) (lf 3506559) (lf 3557007381)) (node (lf 3288670247) (lf 57731273252903) (lf 128657222615126) (lf 3288670247)) (node (lf 175925887369248) (lf 1711436585663037532) (lf 175925887369248) (lf 175925887369248)) (node (lf 5436465229) (lf 3227973) (lf 5436465229) (lf 5436465229))) (node (node (lf 50029859659795) (lf 1810525) (lf 1277980) (lf 50029859659795)) (node (lf 1433742) (lf 1925227) (lf 1433742) (lf 1433742)) (node (lf 127008023060679) (lf 3326211) (lf 127008023060679) (lf 127008023060679)) (node (lf 12470404365078758055954) (lf 3391835) (lf 12470404365078758055954) (lf 12470404365078758055954)))) (node (node (node (lf 4764917767) (lf 52232775721043) (lf 3375473) (lf 4764917767)) (node (lf 87971601793174) (lf 123709890928797) (lf 138549069316126) (lf 87971601793174)) (node (lf 20804157462) (lf 202317388120112) (lf 20804157462) (lf 20804157462)) (node (lf 119860593524939) (lf 3211559) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 81605370723237347941498886) (lf 1777753) (lf 3187075) (lf 81605370723237347941498886)) (node (lf 6509830161) (lf 12986944728738600517664) (lf 123157785346106) (lf 6509830161)) (node (lf 4094124061) (lf 8389566549) (lf 4094124061) (lf 4094124061)) (node (lf 52232238784587) (lf 3473723) (lf 52232238784587) (lf 52232238784587))) (node (node (lf 5838725143) (lf 12765570287955625001034) (lf 1179664) (lf 5838725143)) (node (lf 7315267629) (lf 1612345298024710182) (lf 128657491050586) (lf 7315267629)) (node (lf 1745097) (lf 16980549853) (lf 1745097) (lf 1745097)) (node (lf 5436465169) (lf 3211591) (lf 5436465169) (lf 5436465169))) (node (node (lf 85232590957988797898440714) (lf 53332555816989) (lf 119857237147676) (lf 85232590957988797898440714)) (node (lf 401455) (lf 1630361895557480490) (lf 401455) (lf 401455)) (node (lf 5973286983) (lf 3482023) (lf 5973286983) (lf 5973286983)) (node (lf 133605092925651) (lf 3375457) (lf 133605092925651) (lf 133605092925651)))) (node (node (node (lf 5033287691) (lf 12617996333166656897094) (lf 3359091) (lf 5033287691)) (node (lf 1318945) (lf 6510338135) (lf 1753174) (lf 1318945)) (node (lf 33539064422427) (lf 1666395641519816786) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241755211) (lf 3522863) (lf 6241755211) (lf 6241755211))) (node (node (lf 113811198828687) (lf 5973401673) (lf 3416479) (lf 113811198828687)) (node (lf 160532187676712) (lf 15101305041) (lf 119860592590926) (lf 160532187676712)) (node (lf 8389107757) (lf 16913440980) (lf 8389107757) (lf 8389107757)) (node (lf 12322848423038629232654) (lf 3375425) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 2080563207) (lf 121510733439179) (lf 117657408552976) (lf 2080563207)) (node (lf 26941189316623) (lf 15571148998) (lf 128657893703776) (lf 26941189316623)) (node (lf 47834058006599) (lf 2072801) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709085573321) (lf 3490127) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 120409073901723) (lf 68725987057749) (lf 133051376877596) (lf 120409073901723)) (node (lf 401425) (lf 1925322) (lf 401425) (lf 401425)) (node (lf 15638012103) (lf 3244303) (lf 15638012103) (lf 15638012103)) (node (lf 133055269994707) (lf 3539297) (lf 133055269994707) (lf 133055269994707)))) (node (node (node (lf 17043571204107) (lf 119311441748167) (lf 3342709) (lf 17043571204107)) (node (lf 2214846481) (lf 6376087631) (lf 1917034) (lf 2214846481)) (node (lf 1414162721943142426) (lf 16376553682) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14027432139) (lf 3391797) (lf 14027432139) (lf 14027432139))) (node (node (lf 3422740499) (lf 6510288969) (lf 3383707) (lf 3422740499)) (node (lf 3154436103) (lf 194620672491619) (lf 133054732320846) (lf 3154436103)) (node (lf 16912982202) (lf 25233883224) (lf 16912982202) (lf 16912982202)) (node (lf 114363102445710) (lf 3506497) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 1269787) (lf 120960977617098) (lf 128652524994576) (lf 1269787)) (node (lf 11812593806) (lf 7047274537) (lf 138553901154406) (lf 11812593806)) (node (lf 12027736546106405347334) (lf 3195139) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1728595) (lf 3359063) (lf 1728595) (lf 1728595))) (node (node (lf 18144022454287) (lf 105181121517887267174711324) (lf 102265185058846) (lf 18144022454287)) (node (lf 3959840787) (lf 7315742765) (lf 3959840787) (lf 3959840787)) (node (lf 1663051) (lf 3522847) (lf 1663051) (lf 1663051)) (node (lf 7852466261) (lf 3408231) (lf 7852466261) (lf 7852466261))))) (node (node (node (node (lf 2617368583) (lf 14832836821) (lf 3457387) (lf 2617368583)) (node (lf 88521357615255) (lf 139103053766869) (lf 126454441230366) (lf 88521357615255)) (node (lf 7852236853) (lf 7315726385) (lf 7852236853) (lf 7852236853)) (node (lf 129206509478091) (lf 3309861) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 43433863536651) (lf 118761685926038) (lf 3449251) (lf 43433863536651)) (node (lf 6509830173) (lf 1843297) (lf 113262180548666) (lf 6509830173)) (node (lf 1548349) (lf 8389566579) (lf 1548349) (lf 1548349)) (node (lf 15906513101) (lf 3522871) (lf 15906513101) (lf 15906513101))) (node (node (lf 1736853) (lf 1794139) (lf 3539327) (lf 1736853)) (node (lf 7046832169) (lf 1612345848116297798) (lf 133055269191766) (lf 7046832169)) (node (lf 21475229728) (lf 1711436585663037500) (lf 21475229728) (lf 21475229728)) (node (lf 53331750412361) (lf 3293509) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 32437673615371) (lf 53332555817045) (lf 102265050841116) (lf 32437673615371)) (node (lf 1450033) (lf 1630362445917470794) (lf 1450033) (lf 1450033)) (node (lf 127008023109831) (lf 3350935) (lf 127008023109831) (lf 127008023109831)) (node (lf 12470512451469814947858) (lf 3490139) (lf 12470512451469814947858) (lf 12470512451469814947858)))) (node (node (node (lf 4765048839) (lf 48934106587159) (lf 3441009) (lf 4765048839)) (node (lf 87971601793166) (lf 123709890863261) (lf 1425454) (lf 87971601793166)) (node (lf 20804059158) (lf 202317387923504) (lf 20804059158) (lf 20804059158)) (node (lf 128656686547147) (lf 3309863) (lf 128656686547147) (lf 128656686547147))) (node (node (lf 96217938927759) (lf 5973401685) (lf 3219847) (lf 96217938927759)) (node (lf 123705863954589) (lf 12986944728738600452128) (lf 126456320278586) (lf 123705863954589)) (node (lf 8389107771) (lf 8389566517) (lf 8389107771) (lf 8389107771)) (node (lf 44535523106831) (lf 3522875) (lf 44535523106831) (lf 44535523106831))) (node (node (lf 712727) (lf 12765570287955625000986) (lf 95667175669776) (lf 712727)) (node (lf 7315365933) (lf 15571148998) (lf 133055537627226) (lf 7315365933)) (node (lf 1745101) (lf 16980484317) (lf 1745101) (lf 1745101)) (node (lf 6510223437) (lf 3342663) (lf 6510223437) (lf 6510223437))) (node (node (lf 102815008792731) (lf 68725718605909) (lf 123155772080156) (lf 102815008792731)) (node (lf 3288719377) (lf 15839617226) (lf 3288719377) (lf 3288719377)) (node (lf 5973352521) (lf 3514795) (lf 5973352521) (lf 5973352521)) (node (lf 133605361361107) (lf 3440993) (lf 133605361361107) (lf 133605361361107)))) (node (node (node (lf 2885902347) (lf 12617996333166656897046) (lf 3391859) (lf 2885902347)) (node (lf 2214846493) (lf 6510338127) (lf 1785946) (lf 2214846493)) (node (lf 32439015923739) (lf 1666395641519816754) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315497035) (lf 3162419) (lf 7315497035) (lf 7315497035))) (node (node (lf 7674566190327676371080) (lf 729175) (lf 3441021) (lf 7674566190327676371080)) (node (lf 3154452519) (lf 15101304993) (lf 123159127523406) (lf 3154452519)) (node (lf 8389107741) (lf 7852597337) (lf 8389107741) (lf 8389107741)) (node (lf 114912858300615) (lf 3408193) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 5838725143) (lf 121510733439131) (lf 119856431841296) (lf 5838725143)) (node (lf 1360113478899417126) (lf 1892550) (lf 138553498501216) (lf 1360113478899417126)) (node (lf 56630687948871) (lf 2064608) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709085573265) (lf 3162451) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 1286173) (lf 53332555767837) (lf 138548935098396) (lf 1286173)) (node (lf 1450158) (lf 1941613) (lf 1450158) (lf 1450158)) (node (lf 14564335817) (lf 3244315) (lf 14564335817) (lf 14564335817)) (node (lf 5973385299) (lf 3162467) (lf 5973385299) (lf 5973385299)))) (node (node (node (lf 17043571204103) (lf 119311441748119) (lf 3252619) (lf 17043571204103)) (node (lf 6509830175) (lf 6376087583) (lf 1982578) (lf 6509830175)) (node (lf 1540283) (lf 1999091) (lf 1540283) (lf 1540283)) (node (lf 14832738507) (lf 3359031) (lf 14832738507) (lf 14832738507))) (node (node (lf 5570224147) (lf 794713) (lf 3408255) (lf 5570224147)) (node (lf 6912598055) (lf 194621209362531) (lf 138552290541646) (lf 6912598055)) (node (lf 4094042145) (lf 25233784920) (lf 4094042145) (lf 4094042145)) (node (lf 113813011087502) (lf 3522881) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 32437673631771) (lf 120960977617050) (lf 133050571571216) (lf 32437673631771)) (node (lf 1441967) (lf 860233) (lf 133056611369066) (lf 1441967)) (node (lf 12027736550504451858438) (lf 3227907) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 50033618231379) (lf 3424599) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 17044242358287) (lf 123709890978005) (lf 113260301500446) (lf 17044242358287)) (node (lf 7718002739) (lf 8389501005) (lf 7718002739) (lf 7718002739)) (node (lf 58829979639883) (lf 3178789) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852499029) (lf 3424615) (lf 7852499029) (lf 7852499029))))))
set_option maxRecDepth 65536 in
private def p2539081 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113a272c1f10445 0x542273c0f501da 0x54c16344e982ee 0xfee21e83fa89d7) (w 0xed2276c2db09a5 0x1ac04044ef887a 0xefe1b883be89e3 0xee4279c4270849)) (q (w 0x1094213840e89eb 0x13e607a814689ef 0xe4227dc06b0959 0x109c1f74391887a) (w 0xd021f7c2b1084a 0x11141a9434185b6 0xdec222c36f084b 0xd4a27fc08509fb))) (q (q (w 0x140e1b985018876 0x10f421045058842 0x142621e83ec8a0f 0xd4c1f6843d0875) (w 0x1082286c2b10a17 0xb6c1a082c707f6 0xea621e83a88a1f 0xe7a200c36d0801)) (q (w 0x62c12e45078a0e 0x144e282833a8a23 0x6f4274c19d09d1 0x10ec21e840c8a2b) (w 0x14661da81468a2f 0xdf2280c50106e6 0x107c204437d86e2 0xc0e0a48303078a)))) (q (q (q (w 0x1032204c0bf01ad 0x3b40a343918722 0x1476282833c8a37 0x6fa28fc06b0105) (w 0x32406c45158a2a 0x148e0eb81bc8a43 0xe5a292c0b10121 0x4bc0a04397885a)) (q (w 0x3a4170830c8a4f 0xea61d483b481d3 0xfc2274c20109d1 0xef61de83f187e6) (w 0xf521e9c41307a5 0xdac1d143d587e6 0x10cc21a83b686d7 0x120a294c1450747))) (q (q (w 0x10d41d5452b8536 0x5241b383c88a5b 0x7540a8452f8712 0x11041a945318502) (w 0xa240c282608883 0x36c1b683928a67 0xa5424a40db8776 0x5421c9c499052b)) (q (w 0x10f41cf453583a6 0x14de27a833c873f 0x43c1cfc39f0769 0xe961b783a48a73) (w 0xf721efc42707bd 0xdac1bc43dd887a 0xe561b8839486f3 0x10ca144c28902a1))))) (q (q (q (q (w 0xdbc1bd453b886a 0x40c1b0839886df 0xf0c0a44361870a 0x2d41b3838886f7) (w 0x1264149849686cf 0xe2621a83e48527 0x13021ccc52b0901 0xe661cc82a3053e)) (q (w 0xf96097812d08ed 0xd4c0a284ef0875 0x13be15d84d48903 0xa6624c829908f1) (w 0xc12295c36d0821 0x10f420141a7834e 0xcfa29ec4210807 0x51a27bc30b09ee))) (q (q (w 0x106206dc0eb01b6 0x14f419d40eb884e 0x14fe21e84148833 0xe8c0a14541876a) (w 0x4dc2a1c3490747 0x36e05f80da8a8b 0x13da2a3c421067d 0x108a27bc2f905b6)) (q (w 0xcec1a284238a76 0x50c1d4811a8a93 0x152e21683588753 0x153605a800306fe) (w 0x105a2a7c3290679 0x8440864551886a 0xda421083a1067a 0x84620a841706e6)))) (q (q (q (w 0x83408685070679 0x83610883190426 0x84620b843507f9 0xa109c3270919) (w 0xc621acc35b06b2 0x141c19f435b864e 0x54c1124369821e 0xdc61b883ae844b)) (q (w 0x83607f83270419 0xeea1b9c2db067d 0x4b41d4436d86da 0xdb61b684108743) (w 0xa221d4c0ff0741 0xe7c0864287850e 0x104c20342898286 0xebe21a8404873f))) (q (q (w 0xff624c82970925 0x362202c3710231 0x10b41eb43918722 0x12fa203c3c307af) (w 0x9fc2984411864e 0x105601a848e8827 0x8a220bc2f90695 0xc3a283c24502c2)) (q (w 0x109c1ff453185f2 0x109e0b381be87ff 0x5422a9c28104c1 0xa0412e45558502) (w 0x156610381508aaf 0x8a22adc19f04bd 0x9140a844e989d2 0x80c0a8455d8486)))))) (q (q (q (q (q (w 0x155613f85548abf 0x88a2b0c2b7011d 0x75429a41b7836e 0xc2a583c28a6b) (w 0x3f42a643c38292 0xa7424940f981f2 0xa8424a40fd892e 0x14bc05a454b8926)) (q (w 0x12ec15084c48a5f 0x115415084528ac7 0x15960f8822688ab 0x97a2b3c18b0371) (w 0xd8405a4569850a 0x156e2ad826286c3 0x136151804d0101 0xab22b5c3270a39))) (q (q (w 0xe2421f456d8a16 0x972126c353049a 0x4dc0a1456f831e 0x14de29b81428ae3) (w 0xc6a2b9c0750241 0xb9a08bc2ed022e 0x77c1e1457585f2 0x18412841df83c6)) (q (w 0xfbc19f41e382fe 0xe21f7c2db047e 0x59c11540398022 0x15e6119833e8aef) (w 0x23a2bdc1330285 0xe941f0457d80e2 0x15fe0e382b0874b 0xac22c0c23f0559)))) (q (q (q (w 0x10ec21e83ed0396 0x13f4278443d86a6 0x161621f83528b07 0xd4c2198435087d) (w 0x52221fc3450867 0x11141f343c98792 0x110e2218352888b 0xaaa2c3c0950119)) (q (w 0xf82155c43b0a12 0xdc422343e187e6 0xe9a08ec353023a 0x43422383a78782) (w 0x10ee02783c186a6 0x15b2284c1c10615 0x8b411145898156 0x5a60b481b88b17))) (q (q (w 0xcfa2c6c1cb061d 0x145c1a945058a0a 0xf761ee85468a2f 0x5222a3c2db058d) (w 0x10d42c243c5878a 0x6242ab43ab8756 0xf1e1e381488aaf 0xd4a066c0cd0605)) (q (w 0x101c0a442ab8556 0xf9e1f983e68293 0xbba1f9c0570219 0xeac08d4407831a) (w 0x13c614f84f08757 0xa1b1c3630005 0xd74001436586ca 0xe1af800286bb))))) (q (q (q (q (w 0x2d21afc37f0169 0xe0c05a437f8702 0xe0e1c280b48703 0x42205ac3870169) (w 0x111c1a94109873a 0x42621a810886a7 0xf2a1c2c42d07ed 0x10b41c54387885a)) (q (w 0xd76217835c8717 0xa1bfc42f06fd 0x107c1c04003883e 0xe7620f83c48703) (w 0xf621c1c40b0705 0xfac1b143c587d6 0xf1e1f583c686c7 0xf1a1b2c3b306c9))) (q (q (w 0x6e21d9c235045e 0x1fc0da43cb82a6 0xf7c1e982530436 0x161422084430712) (w 0xf4e0c482ee836b 0x8161918205063d 0x50a1ecc1ef0645 0x5fc12643df825a)) (q (w 0xfae28183b4849b 0xe6a1fbc517061d 0x6140b4439b86c6 0x107e0c881b88817) (w 0xc3a216c13506cd 0x11140f1442f8a56 0xefc050857083c7 0x13d419f44358872)))) (q (q (q (w 0x7741904439828e 0xb5616c82d48643 0xfda222c4fd0101 0x7c419143f785f2) (w 0x13d60ce825c888f 0x50a27ec4f30675 0x14f42ba451787d6 0x14f619382bb0682)) (q (w 0xc0618082ff0a5d 0x5722c7c1370a6d 0xbd21b2c365079e 0x77411345918316) (w 0x51c1b683108b27 0x5260a481e68b2b 0xaaa0afc00902bd 0xbe41a241e78396))) (q (q (w 0x6cc0af81b08557 0xccc0f6831c82bf 0x6640ca81b08367 0xe741f4827c8363) (w 0xc5402181e484fb 0x66c0664043862e 0x33616d830b0622 0xb9a0f2c1530451)) (q (w 0xaaa0cac19b032a 0x5d416842ab864e 0x67c203417585ae 0x3cc29342e785de) (w 0x504183833a85df 0x3cc0a04317868e 0xd24197832d0602 0x1242c943338696))))))) (q (q (q (q (q (q (w 0xfa60c78260873b 0x72c285c50b055d 0x165e0e582ae8b27 0x50a0fac1f504b9) (w 0x4bc0a24599825e 0x6960d28150828b 0x5a21e5c17d0795 0x14420b4c1b902e6)) (q (w 0x6140fa45118402 0x854006815c83eb 0x81c288400d842e 0x166e19383488a23) (w 0x1676281842106e5 0x167e07880f306cd 0xb7616e80bb0591 0x6e2042c0570109))) (q (q (w 0x15c278421d843a 0x157e0cf855e89e3 0x51a144c0ff0511 0xed4158833f0612) (w 0x110428183f109e6 0x78410b45a1884a 0x169619385368b47 0x13922d3c4310665)) (q (w 0xcb418045a982c2 0x96c0df45ab865e 0xdb61b6853084b7 0xd8a2d6c23f0ad9) (w 0x5422d7c06500d2 0xc72146c28f051a 0x6f2100c2090402 0xb6c21c4209806a)))) (q (q (q (w 0x38218ec0ed051f 0xa1c12f40e181ce 0x544103825e850f 0x8461088314840f) (w 0xb5a1c0c38107a1 0x3241c843d182ce 0x156c10343918a62 0x81e115822702e6)) (q (w 0x69221cc539028d 0x5c413182610406 0x80e27481bc834b 0x98e09685390285) (w 0x51607a836d0289 0xff401ac03501c9 0x2a427c44e98532 0x156e223849e8a73))) (q (q (w 0x36c2d8c3d10935 0x6c20a8393089a 0x126405582990062 0x24414c40db87fa) (w 0x6940dd45b381b6 0x28c13141a5837e 0x15f403a84650922 0x6fe24d80bf011e)) (q (w 0x59c0df426385ae 0xff4247804904c6 0x13a414c85b30726 0x6fe06d84990526) (w 0xb3415d85910939 0x4b408d83ad0802 0x8aa131c0bf01fe 0x98c24d425b84b6))))) (q (q (q (q (w 0x127c12d815302ce 0x123c2328491088e 0x96e02e807500e2 0xa4a131c0ed01ad) (w 0x13a40df808704b6 0xaec18a425b8532 0x2fc07684388527 0x35e1ca80d6859b)) (q (w 0x13a402482cd091d 0x42a0dfc1bf012a 0x6fc04942cd81fe 0x24e2d8825b0532) (w 0x59c21382030aed 0x24e04983fc82cf 0xcea0dfc22d03c9 0x59411441e5864e))) (q (q (w 0xa5406d80928407 0x36e21183468127 0x134a049c0930931 0xa6c24b425b817e) (w 0xa6616c82d0852b 0x134218ac3550125 0xa3a1c9c4cf064e 0x68417a428f846e)) (q (w 0x73418841a185e2 0xff601584fe875b 0x154a10bc057042d 0xc1417841898312) (w 0x10141a943058342 0x9cc2948416880b 0xcea211c137014a 0xfe415f40db81b6)))) (q (q (q (w 0xbc226442786ce 0x14a629f831889d3 0x137a2a9c4110979 0xc9c22f4577864e) (w 0x16c04645b188c2 0x7640ed815080b7 0x3b416d830c811b 0x76e1c3835e83b3)) (q (w 0xe1e15380930b11 0xb1a2d9c17f04a1 0x32417442118422 0x28e051846285d3) (w 0x5ee0bd8173059d 0xb3e0eb80330375 0x130a2dac0ab0a01 0x3722dbc237047e))) (q (q (w 0xcc24740dd8036 0x85e15182168b73 0x147a14dc29b0b45 0xa8c042451f853e) (w 0x102e0a5840a810b 0x165a0dac2a50369 0xa5c0f34597852e 0x93614e824c83cf)) (q (w 0xb2211c0f50845 0x642016c00306ea 0xcd418f419184b2 0xb3a1bac205066b) (w 0xaec16445a38316 0x6960c581a48593 0xbf617e82fb0a5d 0xb8a2ddc19d0319)))))) (q (q (q (q (q (w 0x1372171c2d102ea 0xbc29245bd85b6 0x16fe16d84da8a4b 0x12f22e0c2db09b1) (w 0xec22e1c45f039a 0xb6c19d43b18706 0x171e2cf83c88b8b 0x89c11581730ab1)) (q (w 0x1566219859a8457 0xda611b804f06d1 0x6e22cdc0ff0219 0x24a2e4c22304aa) (w 0x16b425645cb856a 0xa7c23f45ad8126 0x35c1a945cd853a 0x81e0f8820681af))) (q (q (w 0x5de0b8817709c9 0xc7a2e7c057021d 0x149c27045d1864a 0x10b6099842c8ba7) (w 0x482178c2f705e1 0x39c06f45d580de 0x9e413a83c88baf 0x9e611e857e84eb)) (q (w 0x109e193832f084d 0x42c086800b0185 0x17661da85268aff 0x30a2edc1990615) (w 0xc0a2eec35f0716 0x19c1ac419b8336 0xc0e07a83ac80cf 0x7ce191820503e5)))) (q (q (q (w 0x7d21d6c1d30815 0xd620fac14f0502 0x524127440b80aa 0x73e0e785c6849f) (w 0x149a2e3c38b06bd 0x18c03345df81da 0x19e028840a80c7 0xcc2202c0c90809)) (q (w 0x7f619d833f03fa 0x102e23a832708ed 0x1b21cdc39b0205 0x123a001c00306ee) (w 0x6c06a806d81c6 0x1041cd40e381ce 0x4e61d8813886ef 0xe01280290005))) (q (q (w 0x16321cdc0ed0901 0xef428d43b181da 0x9dc1e443bd8b2e 0x15c260427784f6) (w 0xf0e03283c284f7 0x142c1c4819304a1 0x9d20c9c2690b0a 0x3b42804251885a)) (q (w 0xeae07f83aa84eb 0x94a240c2f90975 0x12ba0c0c0690302 0xaec17444c18b8a) (w 0x26e04d80a28b1b 0x28e25f84810695 0x1786259806b09a1 0x178e25980c909c1))))) (q (q (q (q (w 0x118422882f90b19 0x15da2c6c45d08be 0x67c0c8457785f2 0x60614f81808323) (w 0xff20cfc29704f1 0xa742d94279854a 0xff611b84a8852f 0x16fa2d9c1cd0721)) (q (w 0x12b22dfc5bd064e 0x103a254c4a90466 0x3bc2d9440f89fa 0x13f61ca852081df) (w 0x4222d9c2730969 0xc7424d4045808a 0x2b605684e88213 0xaec0a981dd0421))) (q (q (w 0x13aa108c2db064e 0x13a4072431d87f6 0x584299815089d7 0x1be03784648a67) (w 0x11e22f2c28b04bd 0xa9425a45e7813e 0x1232241c5cd0906 0xa9425c45cd86aa)) (q (w 0x4dc2d245e9890e 0x12cc1d084768b4b 0x132c14f84868743 0x134414f848c8bd7) (w 0x17be14e84568bdb 0xe4e2a9829d0725 0x124a2a0c54106b5 0x12fa2f8c479054a)))) (q (q (q (w 0x125a2f9c48d054a 0x11ea24bc479053e 0x165223dc4a3053e 0x14f424545f585b6) (w 0xa8c23c45f7890e 0x10642ba42a3892a 0x162a20cc2bb05b6 0xa4c19c815303ba)) (q (w 0xfec29f84f30a8e 0xb6c15d8431086e 0x6de0db825c8527 0x14f42fb829f099d) (w 0xa7c24443398bd6 0x16442f84575899a 0x17de14982aa8b17 0x12ea2fcc2a50979))) (q (q (w 0x122a2fdc489054a 0xc9c2fb45f98bf2 0x133c14f848a8bef 0x5a42958508853f) (w 0x14f41a0817d0852 0x5a616d82f9045a 0x5a21e5c3cb0a1d 0x127424d849f064e)) (q (w 0x6fc1b941698942 0xed41fd82db0596 0x12fa0dfc3b909e6 0x11f2165c4d1053a) (w 0x115a152c4a7054a 0x114a245c29d039a 0xa7423644538bde 0xe8c1a3450988d2)))))))) (q (q (q (q (q (q (q (w 0x10840ee85288747 0x8b42ae833d0aae 0x7741ad450f8126 0x1241da82270a7e) (w 0xae404a82890286 0x24c07f812f0a1e 0x13d42b74289864e 0x3fc2a0852689eb)) (q (w 0x14a60c2855c8a1f 0x97221cc0bf0871 0x84424e421d843a 0x6e4250849b093e) (w 0xc9c20c41b984ba 0x128424d849f093a 0x143a108c5f107a2 0x5f4108425d81ea))) (q (q (w 0x17c41e883550372 0x846151858b0126 0x14d2287c55d0125 0x74c28781b703d6) (w 0xa8c04985f10422 0x120c1e583388423 0xa7c2f582bb064e 0x6540b6852e8673)) (q (w 0xfec20182c705ba 0x4cc09a833b0842 0x17dc14981fb068e 0x17ac16d82bb0672) (w 0x120c1cc83d105f2 0x8442ba829f064e 0xb6c207830a82db 0x7041e882f90bd6)))) (q (q (q (w 0x120c1cc857502da 0x5b6108829f064e 0x24c17a81870ab9 0x11ea0c3c4830732) (w 0x51c28d80e701be 0x25419d842b077e 0x17ac16d81870572 0x120c1cc809307a2)) (q (w 0x17b40b6829f064e 0xf441cc41878422 0xc2a149c2110906 0xcec214852b05e2) (w 0x70414985eb05b6 0xa7c2f6832702da 0x24c1aa8211030e 0x5b624b82a3088e))) (q (q (w 0x10dc27982d50675 0x5b413281650556 0x61e2f983270bf6 0x17ec0c385f70bd1) (w 0xa0c2f985f904ca 0x5b413f828102a2 0x95417a41878126 0x24c140855d0446)) (q (w 0x494152421182da 0x8ac1d380490b36 0xcec12a82590856 0x5942f482db05ea) (w 0x5440c383270422 0xa0414185f90be6 0x596049816d04fe 0xacc2e4816102a1))))) (q (q (q (q (w 0x61e049827f0502 0x596223816d02ca 0x59404982b502d9 0xbd20b2c4970546) (w 0x13720b6c3230abe 0x84626d84710b4a 0x1134249802101dd 0x123c2508491093a)) (q (w 0xe4c2c7402180ea 0x122c2d940ef8596 0x12ca111c30f0696 0x49c1f281370ae6) (w 0x3d4217422b82ca 0x154c2d883bb039a 0x84212ac5370286 0x13cc1b9833f0532))) (q (q (w 0x8ac05081430772 0x6b429e422b845a 0x1274171849b09ee 0x8b42508493093e) (w 0x24c1aa80fd088e 0x1c41158464835b 0x24c2ab818903e2 0x24c1aa855d02ca)) (q (w 0x13320d6c0fd035a 0x120417c822b853a 0x8ae11584ba84b3 0x4dc29b857704a9) (w 0x24c0b280b1012a 0xc3c19582fc8503 0xb8416f833d0a9e 0xeec2ca84f30a56)))) (q (q (q (w 0x3d429c81cd0772 0x138c2708461097e 0x59405880950502 0x10c26f42818126) (w 0xe141eb82f9057a 0xcdc16d837b0746 0xc9c2e1830a8507 0xa0a149c33b0aee)) (q (w 0xa4c19b83a305fe 0xeec29f84f30a56 0x15c409b83b50772 0x16f2141c2470416) (w 0x7342ca82d905a2 0xa0c23084bf01ea 0x254140823b0482 0xa0604981650162))) (q (q (w 0x3d429c81cd06d9 0x11dc234844908e6 0x21e043825e839b 0x73414081f10aca) (w 0x24c15c80af0162 0x24c2aa81ad02ca 0x16c2140c09306aa 0xe8c19b85530606)) (q (w 0x594058809504aa 0x21c11342558126 0xf4c0a8408782ca 0xeec295825505ee) (w 0x7ac04a81370ae2 0xa0404982b9010e 0x1d42334255835a 0x11d40a882890312)))))) (q (q (q (q (q (w 0x7ac0b280af04aa 0xa0404982b9010e 0xea42594255835a 0x5440c4805d00ea) (w 0x25412a84e308ee 0x21c0f58165015e 0x6b414080930572 0x24c15c808703e2)) (q (w 0xc540498555035a 0xc0407d80448313 0x90413982e1099e 0x3bc1a4833b0476) (w 0xedc29d81370726 0xb2c2b883b909e6 0xcd40a78406808b 0x88c17b8259008a))) (q (q (w 0xedc1dd853b0a56 0x114c09b857101ea 0x25405780b10a12 0xb2c0b280930572) (w 0x1160c481ad062a 0x3be09b8435082d 0x6b61c980a10a85 0x142413280ef0455)) (q (w 0xb2c0498045051a 0x112077c189062a 0x4dc0d680ef02da 0x114132828d0a12) (w 0x24c0c483150596 0x53c0f7856e808b 0x53e07a828e81df 0x152a0b6c5d10a6d)))) (q (q (q (w 0xa8425f4045808a 0x116a0c4c355092a 0x2a422441ad8846 0x1240df41ef8142) (w 0x108c26741bf8872 0x102c19385b109be 0xbe416d85488447 0x150c09b847308e2)) (q (w 0xd40b2422b8446 0x13740d68470806b 0x105407241ad8996 0x9060b2823b891e) (w 0x2fc07681bf0a35 0x6fc0d684d8837f 0x2c4057809506aa 0x90404983d102ca))) (q (q (w 0x9cc1154241808a 0xefc27c84488457 0xcec06d842b026e 0xed206dc2f90446) (w 0xaec29c8209063a 0x36c2718461094a 0x5940d682db037e 0x133206dc09306aa)) (q (w 0x36c23984e10456 0xdd206dc09306aa 0x6fe04981ad86aa 0x6ea06dc1ef01b5) (w 0x23e0b2808f0322 0xa34047803101b5 0xf4412081650572 0x8260df8093008a))))) (q (q (q (q (w 0xd5419e85bf067d 0x163422742238126 0x49c2ea853908b6 0x59427380db0282) (w 0x145206dc09306aa 0x90c0b280910442 0x100c06d42218126 0x88c2158421077e)) (q (w 0xd4110803107a2 0x1140df8209045a 0x112201ac24102ca 0x36e2d884610a8a) (w 0x24c0dfc3550609 0x54201ac0350413 0xdd40f581b9030a 0x155415c808707a2))) (q (q (w 0x24c1aa80350412 0x14a410e4087808a 0x24c01a8555010e 0x2240dd4035808a) (w 0x127a043c16504c2 0x8dc250849d0a7a 0x5441ec82e30936 0x21c0be818b030a)) (q (w 0xa54049855506aa 0x21e0228035092a 0xb8c1d683d902a1 0xd424a82950126) (w 0xb8c0b44185808a 0x6140fa81510a22 0xd542aa80870572 0x125414a80450126)))) (q (q (q (w 0x82420f4035806a 0xd40a5849502c2 0x17d2022c0fd052a 0x394010408781ea) (w 0x2c40a583e90112 0xc1404982b702ca 0x8601a8045062a 0x127c0ba85f70935)) (q (w 0x9941ba849d0942 0xc5401082b9060a 0x8601a8093048a 0x22623582a108d1) (w 0x12f2010c0210a95 0x141a0bac4c70542 0x24c0b281bd0116 0x22e01a802102c2))) (q (q (w 0x91404581870571 0x8402280350126 0x11ac0a784708117 0x5940578095026e) (w 0x2bc09b84490126 0x58604981650162 0x616230814f09b9 0x25411b816102d9)) (q (w 0x5b6171808b092a 0x59405880950309 0xb8c0b681858126 0x24c045849506aa) (w 0xd40b182d682db 0x53c2d841878042 0x8dc0b085370422 0x59405880af012a))))))) (q (q (q (q (q (q (w 0x5b40c381850126 0x24c0458355092a 0xc8c12b805a815f 0x114057808b02ca) (w 0x2c6054844c80b7 0x145420a80310212 0x24c15c822d02e6 0x8401a814d02ca)) (q (w 0x16e02d8187015e 0xc40f7853901b5 0x1644215808f077e 0x125411b81870446) (w 0x2bc045802102ca 0x24c142826500b6 0x159c0b4408f808a 0x23c15c8173030e))) (q (q (w 0x8402280350126 0xc5402d80af0116 0x840e080868043 0x1162e58020806b) (w 0x70407a836d0a71 0xd426c405b8042 0x3d42ca85bd00b6 0xd605480210382)) (q (w 0x116c2fb82490831 0x115c230845f0b62 0xf440eb803508ba 0x8404980fd06ea) (w 0xa5424a809306aa 0x7c42aa84f4810f 0x21c010809302ee 0x9840ce818e8117)))) (q (q (q (w 0x117c02d84de811f 0x2bc1938544815f 0xa1404681ef039a 0x84049826504fe) (w 0x113206dc08b010e 0x974258405b80b6 0x8207ec05b08ba 0x512047c087011e)) (q (w 0x1d407e4109814a 0x7ac04680af011e 0x24c06d84f503ba 0x22c043802102ca) (w 0x11841698034815f 0x1554046817902e2 0x21c010809304fe 0x2940468460806b))) (q (q (w 0x17403884770742 0x3fc27a808f03d6 0x840b280930966 0x2bc01a84e3010e) (w 0x1d4047408b8116 0x21c0b280350116 0xd60498355015e 0x22e01084130125)) (q (w 0x5442ae81eb036d 0x8404981d503a6 0xd601a80870116 0x3bc046810908a9) (w 0x704049820d02ea 0xd42b180870042 0x125404482a1094e 0x594047807500e2))))) (q (q (q (q (w 0x62401a8045010e 0x16a01ac0350126 0x1274010809303ae 0x24c1aa84a1006a) (w 0x860498355060a 0x105c26640358a06 0x16e1f58598808b 0xbac14b8115082d)) (q (w 0x140c1cf83e70862 0x8417c8443084a 0x4bc022407582fe 0x16e010805a808b) (w 0x1272043c12f0145 0x161429d808700ea 0x11203ac02104ca 0x8413280750866))) (q (q (w 0x1d605d810e808b 0x14ec1a582f705cd 0x8409782650b0a 0x142a022c4a1008a) (w 0x72c25a40878042 0x22e1aa80448113 0x9341f8858109a9 0x1622046c021084a)) (q (w 0x99425b808f847e 0x236132808c8127 0x23e010808f0991 0x934051c0ab09a9) (w 0x236132808f011a 0x22c04680210125 0x1212045c32303ba 0x23604d846f012e)))) (q (q (q (w 0x23e05580990909 0x114045834f05cd 0x6a40d98290808b 0x3b40a0408b85ce) (w 0x25e01085008127 0x9d204dc0210a2d 0x28423240a58042 0x2640508462815f)) (q (w 0x36e06f848e8177 0x37e04b80a501ce 0x3be25b823f070d 0x12b207ec1dd0449) (w 0x2ac2d641098156 0x1140d684ad04ca 0xe24028824e808b 0x11140c9816f0472))) (q (q (w 0x84285856d0b0a 0x1274190824c828b 0x13aa0a7c265069a 0x128c1df814701ea) (w 0x29c15783bd07ea 0x53c23684c90396 0x3bc010837504ca 0x512077c1ad04ca)) (q (w 0x12d4234847f00c2 0x78c2424061896e 0x516010846f09aa 0x5140a7c0210b25) (w 0x175c0a34145811a 0x165c25183f5077e 0x51404684c9077a 0x82c077808d00c2)))))) (q (q (q (q (q (w 0x1860d6831304ca 0x1841ba83550115 0xdd409d811e80c3 0x202022c061008a) (w 0x8410a40618042 0x22e01082b08103 0x20a077c0210559 0x8415740838042)) (q (w 0x5860108218828b 0x94a0b2c0210435 0x8427f41698042 0x5be010856c82db) (w 0xfba0b8c0210ad5 0x841e041738042 0x5de010843a82eb 0x144a0bcc0210a39))) (q (q (w 0x841a941858042 0x6260108440830f 0x10920c5c0210b09 0x84221418f8042) (w 0x57e010815e833b 0x111208ec0210239 0x840d841a98042 0x36010800c835b)) (q (w 0x16d20d8c0210a19 0x8421f41b38042 0x6e60108558836f 0xfda0e6c0210809) (w 0x8406b41d38042 0x64e010819281af 0xeaa0eac0210735 0x842ce41e38042)))) (q (q (q (w 0x826010850483eb 0x1682105c0210879 0x842c1420d8042 0x70c13481448043) (w 0x8561be81868423 0x61c01a83bf0b4d 0x14ec0c54219825e 0x8761df81868437)) (q (w 0x11ba110c0c90239 0x85a111c4ad07be 0xf840c74217846e 0x86e10d8346844b) (w 0x9bc0b481810785 0x5640aa838904e2 0x5fc0da818b049a 0xe7c0ce415583c2))) (q (q (w 0x86e17c821a836b 0x43c082803d06c1 0xefc1d381430216 0x25c0c380f301e2) (w 0x8ae0828360807b 0x21a045c1cb0115 0x7141e4424184d6 0xc9c0db41c58392)) (q (w 0x77e0ef80808393 0x166a0dac1b505d9 0x8dc0278161074a 0x5940fb81e88487) (w 0x4a41af41e982c2 0x5d403f80670236 0x1fe0c3837101f2 0x22a0fbc04b0041))))) (q (q (q (q (w 0x3b4036408b847e 0x13bc269424981ce 0x93e0768530849b 0x582129c2150a3d) (w 0x8740a04161809e 0x9561198340843b 0xa1a077c23301dd 0x6ea0a6c14d03d6)) (q (w 0x5720ddc1d70062 0x38c2e7415d858a 0x1e609e807881c7 0x11fc25a806b094d) (w 0x85610a8082827b 0x25a12bc04b0351 0x13b419d425981ea 0x9ae2e2848684bb))) (q (q (w 0x11fc25a81f7094d 0x119c09b84b284e7 0xaec2a3413787ca 0x5640f4427582ae) (w 0x7a601a85d882b3 0x9fe25882bb095d 0x1022140c2330361 0x8940b242838192)) (q (w 0x8040bd81508513 0x33c1c0818282f7 0x84c13540cf832e 0x65e052848e8307) (w 0xe9c0a380e30109 0x822042c3bf06fa 0xd12071c2db0466 0xf24196817903f6)))) (q (q (q (w 0x10c41da8141085a 0x103418682df006a 0x72c0b941fb806a 0x6a401f816882e7) (w 0xfe0c783e700ca 0x8320b0c23702c1 0x44c0ba4169847e 0x45a089c1a90136)) (q (w 0xa2c0ee826102fa 0xc9c10d41178bca 0x27604e82588403 0x84e133826906f5) (w 0x3fc16680d30231 0x96616d836881a7 0x127a130c25b09a6 0xb7c10442678646))) (q (q (w 0xf242cf8140851b 0x5660008158851f 0x11f2015c02b0429 0x112a10ac48d0a4e) (w 0x6da148c0a90132 0x12ba0dbc27105fe 0x7c424f42938a8e 0xa5618f849e83e3)) (q (w 0x127a0f6c1ed093d 0x139424f4205840a 0xa662d4849e852f 0x127a14ec375093d) (w 0x81c24f429f8aca 0x7ce0f9849e840f 0x127a022c045093d 0x8fc26b417b82f6))))))))) (q (q (q (q (q (q (q (q (w 0x1bc050809a8543 0x1be092811f024e 0xb22050c0ff02e9 0x7440e742a385b6) (w 0x12b410584a6839f 0x88607f822083a3 0x11f2112c2250535 0x34a14dc5cf059a)) (q (w 0x29c23840d3827e 0x2b424c40a789a6 0xa961328350815b 0xae2156c0490b0d) (w 0x8cc10642af8382 0xace0e780868563 0x482087c04f021d 0x58c0c64121824e))) (q (q (w 0xb5c0d082f502a2 0x1a40414163840a 0x3dc01c4069804a 0x2cc00c814b01a2) (w 0xe612b84848033 0x2ce16380fd0635 0x12b2068c1c30289 0xe9c2e740f786aa)) (q (w 0x51609f82b281fb 0x3c4079813904da 0x63604c848c8297 0x5460a8817b0405) (w 0x5ec0a881ed044d 0x35407e41518342 0x15c0b68187012e 0x194004836481ab)))) (q (q (q (w 0x6a414482310026 0x260f0822502da 0x71c03480670425 0x63c0d8816f06de) (w 0x4341bc806080cb 0x36608a80d880c3 0x123a07ec1f104bd 0x49c04d40e581ca)) (q (w 0x46400b811a822b 0x3fc0258060802f 0x19411c837a80c3 0x63c1b7806900ce) (w 0x35e12d80d680cb 0x135425684fd030d 0x46e04c84788233 0x2ba0bdc569015d))) (q (q (w 0x78a0bdc17b00e2 0x1c42488465025a 0x6860bd81f100ba 0xa14023835500f1) (w 0x5ec0f581a1015e 0x2ac24c4047812a 0x11e08d804700f3 0x6e2008c011006d)) (q (w 0x1142508491025e 0x25415c835504ca 0x12840b88266806f 0x116116821f06aa) (w 0x123c2ae8019015d 0x6601b80450a4a 0x9142ae81a30021 0x6442b04011812a))))) (q (q (q (q (w 0x6ec00882b9037e 0x4604a80190062 0xbcc24e824903a5 0xd540e084a1034e) (w 0xe44179849c8033 0x124425080ed034e 0x6400d802f091e 0x75c2dd81c106aa)) (q (w 0x2c403c80470022 0x4bc1aa818c8023 0x6404c847c8033 0x39c07680da8033) (w 0xd41da80190282 0x3cc1af40198022 0x4400c808e8063 0x65c008c11b00de))) (q (q (w 0xbc07081b28033 0xc2a00cc4990032 0x103419b83270336 0xaa411c823d006a) (w 0xb3416182bc806f 0x9dc13481390086 0xd9c1e283c707f2 0xe7418c4043816a)) (q (w 0x94402180fb021a 0x108401b833b018e 0xe9c0c58551006a 0x8e411e822d030e) (w 0xde0658233098a 0x512021c3090675 0xdc04380430656 0xed411c81470136)))) (q (q (q (w 0xe3a01bc0350842 0x13ec264404386c6 0x15c0268009008b 0x2624a818f06de) (w 0x192023c5c70afd 0x63c1f88211033e 0x54424a404d895a 0x12ca032c04900ae)) (q (w 0x4141bb407982e2 0x6a40ba801d003e 0x82a00ec09b02da 0x12d4264801f847e) (w 0x90407d814a815f 0x25c026809b02ea 0x129c25682390396 0x1ac03040b183a2))) (q (q (w 0x6a2030c0af0162 0x19c0af81c90496 0xb7c18483070766 0xcec05a835f079e) (w 0xc9c099842d036e 0x1a41aa84b300f2 0xf5407880f30842 0x25c01a809b06de)) (q (w 0x1840fb84a7031e 0xd5426840af8582 0xefc2558143025e 0x18405780b1830e) (w 0x2be07a851880c3 0x12b410683d10951 0x8cc1e88494818f 0x12b206dc20d0197)))))) (q (q (q (q (q (w 0xf4400440fb841a 0x2603081ab0582 0x18400480db0991 0x59404283e28013) (w 0x54c24a81e100ae 0x75c01981bd07a2 0x294247809d08a2 0x1252042c0610012)) (q (w 0x61c1be83d109e2 0x216030808501b7 0x148c24a81530485 0x27422b803307a2) (w 0x21425580a5091e 0x2604c80610012 0x5d411c81050295 0x82c02680970136))) (q (q (w 0x13625681cb0482 0x19c09581290061 0x84012809b012e 0xb2018c04d04a6) (w 0x5241f384bb0302 0x274002806500a2 0x94c0108193031e 0x83411e8239094e)) (q (w 0x4f425b80a50562 0x16004807b0062 0x8a413e81530359 0x1254024812f025a) (w 0xf54116823d0472 0xac404381130136 0x224255818f0416 0x1600284b50992)))) (q (q (q (w 0x5d42bf80550085 0x3c4079803f0456 0x25c0a180a502fe 0x1a41d383bf0962) (w 0x860fb818706fa 0x9ca002c0b10009 0x1ec0b180050042 0xfca002c0090582)) (q (w 0xf4401f84950456 0x3cc22882cf02fa 0x27424783a701e2 0x31c0c380970136) (w 0x260028009014a 0x2600480db0009 0x9ec22b803302cd 0x44c04e848f0092))) (q (q (w 0x1400484ab014a 0x3cc02340058132 0x50c04b812b0252 0xe9c004c0ff014a) (w 0x8601a8187076a 0x3cc012802900fd 0x9604b816d01e2 0xa014c04b0141)) (q (w 0x53c25640038202 0x1240504031894e 0x129c04584ac8067 0xdac004803507da) (w 0xb0401a8189076a 0xfca004c07b011e 0x6241b580c701fe 0x23c00483d1092a))))) (q (q (q (q (w 0x15c089400980f6 0x1741038494807f 0x9e401580d50092 0x8fc07d402b894e) (w 0xa7c116820c8087 0x1252026c1130092 0x14021804d007e 0x156c24a40438012)) (q (w 0x1402184ad007e 0x24c06140098012 0xd7c1ed838b02b2 0x87407880f30b3e) (w 0x63c1f08035076a 0x2404f8498807f 0x4dc0a1400986aa 0x6a400184a68087))) (q (q (w 0x1dc050817502da 0xed400480430096 0xe0028247006a 0x40a021c04b0225) (w 0xe5c2bf80c30002 0x4d4079835f0716 0x25c0a1803d0af6 0x14160802b0966)) (q (w 0xed40c4836b0006 0x60218009006a 0xe25882010965 0xf4424a823700f1) (w 0x15c08980090002 0x1600083d1092a 0x1c00980410059 0x5b40d4801d02ea)))) (q (q (q (w 0x15c0d5803d01aa 0xf4424a80570226 0x604c8001000a 0xd9c1e3827701a1) (w 0x11ba002c131016a 0x2602e805f022e 0x130411c832b0295 0x108407d80970286)) (q (w 0x12b42558035076a 0xd7a00ec3430002 0x374041402b80c6 0x4ac00580c50056) (w 0x42c07381130252 0x29424780970286 0xdbc01a83b501fe 0x740c4836b031e))) (q (q (w 0x12bc0b984a68017 0x7600585910002 0x3cc02a81290bb9 0x940a1810b01e2) (w 0xed425c80ff012e 0x960c4836b006a 0x8f40a281cf0199 0x50c10681290472)) (q (w 0xd0c0528025012e 0xd420683b505ca 0x2c2c88001003a 0xbdc0e2830a803b) (w 0xca409383510b3e 0x50c14583250656 0x12dc111825d012e 0xed400584d305b6))))))) (q (q (q (q (q (q (w 0x7401a8421081a 0x7600585910002 0x8e4078800504f9 0x65404b814305ba) (w 0x129c01881d1033e 0xed425884af04fe 0x6241ff803507da 0xdc15d80b2800b)) (q (w 0x83424a8049045a 0x3fc158810d0057 0x294002802505b6 0x3ac1ff836b0686) (w 0x740c583af0312 0x1600582470002 0x3c408381db02b5 0xac4260823d001e))) (q (q (w 0xa8c16e80970286 0x12bc13f80fb0526 0xd421083b50962 0x33a007c18907fe) (w 0x2e40da81290046 0xac401581128047 0x3c01082db01fe 0x3ac1ff80050356)) (q (w 0x16000801d0312 0x6bc24780e10621 0xd420684b7014a 0x8c0ea400f8036) (w 0xd420681d90192 0x6c00781ab01ca 0x151c15184ed0106 0x135425684d30012)))) (q (q (q (w 0x2c1238005049a 0xdbc1ff80eb075e 0x740c781890316 0xc9c0c240058002) (w 0x12cc004c4af05b6 0x16f4150833e8017 0xed42cc80350842 0x14000800b006a)) (q (w 0xa4259400586aa 0x16c0044005800a 0x52a002c0050002 0x25c0a184c1020e) (w 0x12ac25781f50472 0x401a8421076a 0x7d2004c5e101ee 0x1ac265800b847e))) (q (q (w 0x3c1aa8044801f 0x2600085e10012 0x9942998597094d 0x12a407e8297029a) (w 0x12cc15381f5045a 0x12bc01a83ed01ee 0x3e00280010966 0x3f40ee82170929)) (q (w 0x6e26b828504be 0x165c116829908d1 0x1794143826502de 0xd41f681f101fa) (w 0x9f40ff8178803b 0x97c0ee808102d6 0xa0407782650332 0x91c00e84950466))))) (q (q (q (q (w 0xf8401a83ed00be 0x2402e800f031e 0xd5424c401d800a 0xa840fa401d803a) (w 0x11dc00d84dd054e 0x17c0c783e1003a 0x140008009001e 0x10740fe400980ba)) (q (w 0x2412b400f86ce 0x2d406085ae8013 0x12ac09a80f3007a 0x25c2cc8143095e) (w 0x95c01a83b50af6 0x156c00280090002 0x1d4115401b800a 0x5d41b581350082))) (q (q (w 0x125402b81890136 0x12bc00280090036 0x16c02581a90002 0xa32002c0990012) (w 0x260088495046a 0x46200dc32f062d 0x1f406c401d8156 0x8e1ee81608043)) (q (w 0x9625c823706e5 0x582014c1f5095d 0xae0c7815707c2 0x962014c3fd0051) (w 0xbc247402d817e 0xc6274848e805f 0x123a01bc5a3091d 0x4424a403d815a)))) (q (q (q (w 0x121400584868083 0x39c036400b800a 0x8ec0054043812e 0x3c4094800e808b) (w 0x25c04d842101e6 0x126276800f806a 0x32025c0a50089 0x106c1e6833103f2)) (q (w 0x4ac094838306fe 0x38c16f82e10126 0x2ac130400d8466 0x116022804b0082) (w 0xd4057803101c9 0x16dc011400b8016 0x12dc27681570986 0x4402080ab09a6))) (q (q (w 0x294005c0450016 0x10413080ab0047 0x692005c00b0046 0x1232011c41500e2) (w 0x11f4005835500b6 0x176c1474045800a 0x864135801b0b56 0x14ec1da842101e6)) (q (w 0x87411782350a56 0x7d40ce818b006a 0x12e097848705b6 0x1140208355091a) (w 0x116002847d0016 0x10a026c3550015 0x12442cc8461005e 0xed4026809701ea)))))) (q (q (q (q (q (w 0x1460528045006a 0x4401480ff02ed 0x7ba02ac0510082 0xfa011c023006e) (w 0x4bc027810f0036 0xe9c012802b09ba 0x61c1da84210862 0x91c0148023006a)) (q (w 0x14402080110016 0x2e02a8045009a 0x92011c23b0089 0x108402880410056) (w 0xf1a011c023006a 0xccc05a826f04e2 0x149c00d800901e2 0x1374265812f05de))) (q (q (w 0x10842188023095e 0x1440058035076a 0x1040168009809a 0x177c26e400b80a2) (w 0xd41da800b095e 0x1142004c009009a 0x25c02180f5005e 0x8e10684848017)) (q (w 0x11a004c2e30011 0xb340958129018a 0x61c1d3809b012e 0x4ac00b402581fe) (w 0x30c1c6835d06fe 0x14c170832b0536 0x5e429683a700b2 0x62c0c381750412)))) (q (q (q (w 0xd6c2e6401781fe 0x5d400b8551041e 0x11f407f80410316 0x3fc0bb8040802f) (w 0x16405e81108053 0x25401980908057 0x4005847c805b 0xb04012400b80aa)) (q (w 0x422005c0550016 0x23c005402586aa 0xcc00080168067 0x600580550582) (w 0x401683550079 0xb200bc00b004a 0x74a016c109007a 0x4fc1168265055e))) (q (q (w 0x25400180790556 0x401680350862 0x12cc00484b10016 0xa40054001802e) (w 0xe05280018002 0x2dc2a6400b804a 0x98c094812b00a6 0x8840e680130142)) (q (w 0xe54051801d0192 0x61c1d380ff0056 0xd5407680410012 0x2e00180010016) (w 0xaac074819903f5 0x12cc076824f05f2 0xd4218840d0962 0x4e00080090016))))) (q (q (q (q (w 0x2401a83b50ba5 0x123200bc0130016 0x28402e8021055a 0x5c11081cd03d2) (w 0x61c1ca800b0006 0x34c000801301fe 0xe9c1b880030026 0x3a000c001030e)) (q (w 0x2e243800385b6 0x25c07a800308b5 0x1400584950032 0xe00084910686) (w 0x124400182b10091 0x121a001c0010686 0x2e020848501c6 0xc94053825504b9))) (q (q (w 0x40f982950afa 0x10400880350842 0x140058095007a 0xbdc152400b8006) (w 0x3409383b103ce 0x8cc0bc8093064a 0x407680d70af2 0x108420683b50686)) (q (w 0x1040c783e1006a 0x28c248800b0192 0x11fa001c0090006 0x121401180cb003e) (w 0x1162005c003000a 0x1262006c01902d2 0x3d400684950562 0x392005c00b012e)))) (q (q (q (w 0x36005808f007a 0x541d981df019d 0xbb416f815d05f6 0x107415f81fd05d2) (w 0xd9c05a83f9079e 0xebc0c783e10842 0x2dc07685210316 0xe540648263017a)) (q (w 0x24c0958129030e 0x5da008c035076a 0x4ac008802701f2 0x24c29080b7017a) (w 0xb041a180ed04c6 0xe5401a83b50082 0x3405180c9030e 0x2c00080030922))) (q (q (w 0x16f400740038012 0xd41da80010b32 0xc1ab400b8922 0xb8c005400386aa) (w 0xa341e4400b8006 0x7fc21381950766 0x3c410d859f016a 0x4bc00d84170582)) (q (w 0x1234025821505de 0xebc24880050912 0x10841da818b0a76 0x240058041006a) (w 0xbc07240058006 0x2a4230400d800a 0x3d40188248801f 0x14006800f0a4e)))))))) (q (q (q (q (w 0x2c01a83b50922 0xec08e40058006 0x5407c835902ea 0xd7c1fc82bf036a) (w 0x98c00380b706ce 0x4ac2f182830a42 0x24c29385d30252 0xed4248800101da)) (q (w 0xc0c38395006a 0x612000c0050012 0x100416d82750822 0x4940004003833a) (w 0x13842e081e4800b 0x2003c0350842 0x47c000400980e6 0x3609180008017))) (q (q (w 0x2007c13b0001 0x484000401180de 0x3c04681148003 0x37a006c357001a) (w 0x17401c400f8bce 0x44047800f001a 0x3e1aa829c801b 0xc14009c3550019)) (q (w 0x1402e8256802b 0xd421080130306 0x2ea002c00d001e 0x410040098012) (w 0x541aa8007031a 0xa42000c00d000a 0x4e00280e50b72 0x1372007c00f0019)))) (q (w 0x60c26584b902aa 0x108402080070006 0x40048355006a 0x540098005001a) (w 0x61718011001e 0xed400581270125 0x1006a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2539081 : (runProg 5 (evenMask 217) (s2539081,get4 s2539081 0) p2539081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h32 h55 h56 h59 h60 h61 h67 h69 h73 h76 h95 h96 h97 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have u84 := (R u82 (R u81 Z901 81) 82)
  have u86 := (R u82 (R u81 Z902 81) 82)
  have u90 := (R u82 (R u81 Z903 81) 82)
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have u12 := (R u81 (R Z3921 u76 76) 81)
  have u33 := (R u81 Z3991 81)
  have u50 := (R u81 Z4003 81)
  have u114 := (R u81 Z4004 81)
  have u91 := (R (R (R (R (R Z1389 u83 83) u89 89) u92 92) u95 95) u123 123)
  have u27 := (R (R u81 Z3984 81) u91 91)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have good : Claims4 f s2539081 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u98 Z2145 98),Z3789,(R u1 Z9 1)⟩,⟨(R Z747 u31 31),Z2357,Z3970,(R Z747 u31 31)⟩,⟨(R u27 Z1251 27),(R u56 Z2768 56),(R u27 Z1251 27),(R u27 Z1251 27)⟩,⟨Z1872,Z3489,Z1872,Z1872⟩⟩,⟨⟨Z310,Z2205,Z3858,Z310⟩,⟨(R u32 (R u12 Z789 12) 32),(R u63 Z2399 63),(R u81 Z4016 81),(R u32 (R u12 Z789 12) 32)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z2961 u89 89) u123 123) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨(R u98 Z1937 98),Z3574,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u1 Z423 1),(R u60 (R u12 Z2243 12) 60),Z3883,(R u1 Z423 1)⟩,⟨(R u27 Z937 27),Z2594,Z4114,(R u27 Z937 27)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u60 (R Z3097 u28 28) 60) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨Z2011,Z3620,Z2011,Z2011⟩⟩,⟨⟨Z622,(R (R Z2326 u111 111) u125 125),Z3917,Z622⟩,⟨(R (R (R Z1178 u83 83) u85 85) u119 119),(R u60 (R u56 Z2665 56) 60),Z4161,(R (R (R Z1178 u83 83) u85 85) u119 119)⟩,⟨Z1777,Z3324,Z1777,Z1777⟩,⟨Z2076,Z3722,Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z2157 98),Z3813,(R u1 Z101 1)⟩,⟨Z752,Z2363,Z3976,Z752⟩,⟨(R Z1311 u28 28),(R u56 Z2878 56),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z1886,Z3496,Z1886,Z1886⟩⟩,⟨⟨Z318,(R (R Z2221 u111 111) u123 123),Z3862,Z318⟩,⟨(R u32 (R u12 Z794 12) 32),Z2446,Z4054,(R u32 (R u12 Z794 12) 32)⟩,⟨(R u32 Z1501 32),(R u60 Z2968 60),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u98 Z1948 98),Z3589,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z512,Z2278,Z3896,Z512⟩,⟨Z1038,(R (R Z2616 u55 55) u59 59),Z4124,Z1038⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3200 u61 61) u64 64),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u56 Z2017 56),Z3641,(R u56 Z2017 56),(R u56 Z2017 56)⟩⟩,⟨⟨Z633,Z2331,Z3949,Z633⟩,⟨(R u56 Z1189 56),(R (R Z2722 u55 55) u61 61),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z1796 u67 67) u97 97),Z3331,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,⟨(R Z2089 u33 33),Z3745,(R Z2089 u33 33),(R Z2089 u33 33)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84),Z2177,Z3829,(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84)⟩,⟨(R (R Z775 u95 95) u111 111),Z2377,(R u81 Z3986 81),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨(R (R Z1903 u69 69) u97 97),Z3536,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩,⟨⟨Z335,Z2228,Z3873,Z335⟩,⟨Z812,(R Z2460 u64 64),Z4060,Z812⟩,⟨(R u32 Z1512 32),(R Z2990 u50 50),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z1979 u55 55),Z3602,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩,⟨⟨(R u27 Z524 27),(R Z2300 u61 61),Z3902,(R u27 Z524 27)⟩,⟨Z1129,(R (R (R (R Z2642 u83 83) u113 113) u119 119) u123 123),Z4132,Z1129⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3228 u125 125),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R u56 Z2028 56),Z3665,(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩,⟨⟨Z648,Z2337,Z3955,Z648⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R (R Z2748 u85 85) u113 113) u119 119) u125 125),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u98 Z1826 98),Z3339,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2102,Z3762,Z2102,Z2102⟩⟩⟩,⟨⟨⟨Z288,(R Z2195 u59 59),Z3837,Z288⟩,⟨(R u32 (R u12 Z783 12) 32),(R u63 Z2392 63),(R u81 Z4000 81),(R u32 (R u12 Z783 12) 32)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u34 Z1916 34),Z3559,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z405,(R u60 Z2235 60),Z3879,Z405⟩,⟨Z924,(R Z2483 u111 111),Z4108,Z924⟩,⟨Z1525,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z1525,Z1525⟩,⟨(R (R Z2005 u111 111) u119 119),Z3616,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨(R u27 Z532 27),Z2311,Z3909,(R u27 Z532 27)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2647,Z4153,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1764,Z3317,Z1764,Z1764⟩,⟨Z2052,Z3704,Z2052,Z2052⟩⟩,⟨⟨Z720,Z2343,(R u81 Z3962 81),Z720⟩,⟨(R u27 Z1236 27),(R u56 Z2755 56),(R u27 Z1236 27),(R u27 Z1236 27)⟩,⟨(R u98 Z1837 98),Z3463,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨(R u34 Z2125 34),Z3774,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z2148 98),Z3801,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z748 u31 31),Z2358,Z3971,(R Z748 u31 31)⟩,⟨(R Z1260 u17 17),(R Z2778 u50 50),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z1874 u33 33),Z3491,(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩,⟨⟨Z314,(R (R Z2217 u111 111) u123 123),Z3859,Z314⟩,⟨(R u12 Z790 12),(R u63 Z2401 63),Z4024,(R u12 Z790 12)⟩,⟨(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R (R (R Z2964 u89 89) u113 113) u123 123) u125 125),(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R (R Z1497 u85 85) u95 95) u125 125)⟩,⟨(R u98 Z1938 98),Z3575,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨(R u1 Z426 1),Z2250,Z3884,(R u1 Z426 1)⟩,⟨(R Z940 u17 17),Z2598,Z4115,(R Z940 u17 17)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z3177,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨Z2013,Z3632,Z2013,Z2013⟩⟩,⟨⟨Z630,(R (R Z2328 u111 111) u125 125),Z3940,Z630⟩,⟨(R (R (R Z1180 u83 83) u95 95) u119 119),(R (R (R (R Z2699 u84 84) u114 114) u120 120) u124 124),Z4166,(R (R (R Z1180 u83 83) u95 95) u119 119)⟩,⟨Z1778,Z3325,Z1778,Z1778⟩,⟨Z2077,Z3724,Z2077,Z2077⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2170,Z3823,(R u1 Z102 1)⟩,⟨Z755,Z2365,Z3978,Z755⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨Z1892,Z3498,Z1892,Z1892⟩⟩,⟨⟨Z320,(R (R Z2222 u111 111) u123 123),Z3864,Z320⟩,⟨(R u32 (R u12 Z796 12) 32),(R Z2456 u64 64),Z4055,(R u32 (R u12 Z796 12) 32)⟩,⟨(R u32 Z1502 32),(R u60 Z2969 60),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z1958,Z3591,Z1958,Z1958⟩⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z2285,Z3897,(R u27 (R u12 Z518 12) 27)⟩,⟨(R u18 Z1087 18),(R (R Z2619 u55 55) u59 59),Z4127,(R u18 Z1087 18)⟩,⟨(R u98 Z1735 98),(R (R Z3201 u61 61) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u56 Z2019 56),Z3642,(R u56 Z2019 56),(R u56 Z2019 56)⟩⟩,⟨⟨Z634,Z2332,Z3950,Z634⟩,⟨(R u32 Z1190 32),(R (R Z2724 u55 55) u61 61),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u34 Z1800 34),Z3333,(R u34 Z1800 34),(R u34 Z1800 34)⟩,⟨Z2091,Z3756,Z2091,Z2091⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2183,Z3830,(R u1 Z205 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z2385 63),(R u81 Z3994 81),(R (R Z776 u95 95) u111 111)⟩,⟨Z1453,Z2912,Z1453,Z1453⟩,⟨(R u34 Z1906 34),Z3540,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨Z336,(R u60 Z2229 60),Z3874,Z336⟩,⟨Z818,(R u128 Z2473 128),Z4064,Z818⟩,⟨(R u32 Z1513 32),Z2997,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z1982 u55 55),Z3613,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩,⟨⟨(R u27 Z528 27),(R Z2302 u61 61),Z3906,(R u27 Z528 27)⟩,⟨Z1130,(R (R (R Z2644 u83 83) u113 113) u123 123),Z4135,Z1130⟩,⟨Z1746,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z1746,Z1746⟩,⟨Z2039,Z3684,Z2039,Z2039⟩⟩,⟨⟨Z654,Z2339,Z3956,Z654⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R (R Z2749 u85 85) u113 113) u119 119),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u98 Z1827 98),Z3341,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R (R Z2112 u73 73) u97 97),Z3763,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨Z300,(R Z2196 u59 59),Z3847,Z300⟩,⟨(R u12 Z784 12),(R u63 Z2394 63),(R u81 Z4006 81),(R u12 Z784 12)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u34 Z1922 34),Z3560,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R u1 Z417 1),(R u60 (R u12 Z2239 12) 60),Z3880,(R u1 Z417 1)⟩,⟨(R u27 Z926 27),Z2499,Z4109,(R u27 Z926 27)⟩,⟨Z1536,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z1536,Z1536⟩,⟨(R (R Z2008 u111 111) u119 119),Z3617,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨(R (R (R (R Z562 u67 67) u73 73) u76 76) u91 91),Z2320,Z3912,(R (R (R (R Z562 u67 67) u73 73) u76 76) u91 91)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u60 (R u56 Z2652 56) 60),Z4155,(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1768 u33 33),Z3318,(R Z1768 u33 33),(R Z1768 u33 33)⟩,⟨Z2055,Z3706,Z2055,Z2055⟩⟩,⟨⟨Z724,Z2344,Z3963,Z724⟩,⟨(R u27 Z1239 27),(R u56 Z2756 56),(R u27 Z1239 27),(R u27 Z1239 27)⟩,⟨(R u98 Z1839 98),Z3465,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R u34 Z2128 34),Z3784,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u98 Z2151 98),Z3803,(R u1 Z99 1)⟩,⟨(R Z749 u31 31),Z2359,Z3972,(R Z749 u31 31)⟩,⟨(R u18 Z1293 18),(R (R (R Z2805 u86 86) u114 114) u120 120),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1880,Z3493,Z1880,Z1880⟩⟩,⟨⟨Z315,(R Z2218 u111 111),Z3860,Z315⟩,⟨(R u32 Z791 32),(R u63 Z2402 63),Z4033,(R u32 Z791 32)⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),Z2965,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u98 Z1942 98),Z3578,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u12 Z471 12),Z2254,Z3885,(R u12 Z471 12)⟩,⟨(R u18 Z971 18),Z2604,Z4119,(R u18 Z971 18)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z3198 u61 61) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u56 Z2014 56),Z3635,(R u56 Z2014 56),(R u56 Z2014 56)⟩⟩,⟨⟨Z631,Z2329,(R u81 Z3942 81),Z631⟩,⟨(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),Z2700,(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119)⟩,⟨Z1780,Z3327,Z1780,Z1780⟩,⟨(R Z2086 u33 33),Z3735,(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2171,Z3826,(R u1 Z103 1)⟩,⟨(R (R Z773 u95 95) u111 111),Z2368,Z3980,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R (R Z1900 u69 69) u97 97),Z3500,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩,⟨⟨Z323,Z2223,Z3866,Z323⟩,⟨(R u32 Z797 32),(R Z2458 u64 64),Z4056,(R u32 Z797 32)⟩,⟨(R u32 Z1503 32),(R u60 Z2977 60),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z1960,Z3594,Z1960,Z1960⟩⟩,⟨⟨(R u12 Z519 12),(R Z2297 u61 61),(R u81 Z3899 81),(R u12 Z519 12)⟩,⟨(R u18 Z1089 18),(R (R Z2620 u55 55) u59 59),Z4128,(R u18 Z1089 18)⟩,⟨(R u98 Z1736 98),(R u128 Z3215 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u56 Z2021 56),Z3644,(R u56 Z2021 56),(R u56 Z2021 56)⟩⟩,⟨⟨Z643,Z2333,Z3951,Z643⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2726 u55 55) u61 61),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u34 Z1801 34),Z3335,(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨Z2093,Z3758,Z2093,Z2093⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z2191 u59 59),Z3833,(R u1 Z207 1)⟩,⟨Z777,(R u63 Z2388 63),(R u81 Z3996 81),Z777⟩,⟨Z1455,(R (R Z2933 u59 59) u61 61),Z1455,Z1455⟩,⟨(R u34 Z1910 34),Z3543,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z346,(R u60 Z2231 60),Z3875,Z346⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u128 Z2475 128),Z4104,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1515 32),(R (R (R Z3017 u90 90) u114 114) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z1984 u55 55),Z3614,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨(R u27 Z529 27),Z2307,Z3907,(R u27 Z529 27)⟩,⟨Z1135,(R (R (R Z2645 u83 83) u119 119) u123 123),Z4136,Z1135⟩,⟨Z1751,(R u128 (R u127 Z3293 127) 128),Z1751,Z1751⟩,⟨Z2042,Z3686,Z2042,Z2042⟩⟩,⟨⟨Z660,Z2341,Z3958,Z660⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R (R (R Z2752 u85 85) u113 113) u119 119) u125 125),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u98 Z1828 98),Z3385,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R (R Z2114 u73 73) u97 97),Z3764,(R (R Z2114 u73 73) u97 97),(R (R Z2114 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨Z302,Z2198,Z3849,Z302⟩,⟨(R u32 Z785 32),(R u63 Z2396 63),(R u81 Z4008 81),(R u32 Z785 32)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z2959 u113 113) u123 123) u125 125),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u98 Z1932 98),Z3564,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u1 Z420 1),(R u60 Z2240 60),Z3881,(R u1 Z420 1)⟩,⟨(R u27 Z934 27),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4111,(R u27 Z934 27)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R (R Z2009 u111 111) u119 119),Z3618,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨Z618,(R (R Z2323 u111 111) u125 125),Z3913,Z618⟩,⟨(R (R (R Z1176 u83 83) u85 85) u95 95),(R u60 Z2656 60),Z4157,(R (R (R Z1176 u83 83) u85 85) u95 95)⟩,⟨(R Z1769 u33 33),Z3319,(R Z1769 u33 33),(R Z1769 u33 33)⟩,⟨Z2064,Z3716,Z2064,Z2064⟩⟩,⟨⟨Z726,Z2354,Z3965,Z726⟩,⟨(R u27 Z1247 27),(R u56 Z2757 56),(R u27 Z1247 27),(R u27 Z1247 27)⟩,⟨Z1852,Z3467,Z1852,Z1852⟩,⟨(R u34 Z2131 34),Z3786,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u98 Z2154 98),Z3806,(R u1 Z100 1)⟩,⟨Z751,Z2361,Z3975,Z751⟩,⟨(R u18 Z1306 18),(R u56 Z2872 56),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1881,Z3495,Z1881,Z1881⟩⟩,⟨⟨Z316,(R (R Z2219 u111 111) u123 123),Z3861,Z316⟩,⟨(R u32 Z793 32),Z2435,Z4053,(R u32 Z793 32)⟩,⟨Z1500,(R u60 Z2966 60),Z1500,Z1500⟩,⟨(R u98 Z1943 98),Z3579,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R (R (R (R Z509 u66 66) u73 73) u76 76) u90 90),Z2276,Z3886,(R (R (R (R Z509 u66 66) u73 73) u76 76) u90 90)⟩,⟨(R u18 Z983 18),(R (R Z2615 u55 55) u59 59),Z4121,(R u18 Z983 18)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z3199 u61 61) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨Z2016,Z3639,Z2016,Z2016⟩⟩,⟨⟨Z632,Z2330,Z3945,Z632⟩,⟨Z1182,(R (R Z2721 u55 55) u61 61),Z1182,Z1182⟩,⟨Z1789,Z3328,Z1789,Z1789⟩,⟨(R Z2088 u33 33),Z3739,(R Z2088 u33 33),(R Z2088 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2174,Z3828,(R u1 Z104 1)⟩,⟨(R (R Z774 u95 95) u111 111),Z2370,(R u81 Z3982 81),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨(R (R Z1901 u69 69) u97 97),Z3505,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩,⟨⟨Z334,(R u60 Z2226 60),Z3868,Z334⟩,⟨Z807,(R Z2459 u64 64),Z4059,Z807⟩,⟨(R u32 Z1504 32),(R u60 Z2978 60),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z1965,Z3596,Z1965,Z1965⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),(R Z2299 u61 61),Z3900,(R u27 (R u12 Z522 12) 27)⟩,⟨(R u18 Z1094 18),(R (R (R Z2641 u113 113) u119 119) u123 123),Z4130,(R u18 Z1094 18)⟩,⟨(R u98 Z1739 98),(R u128 Z3217 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u56 Z2025 56),Z3651,(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩,⟨⟨Z647,Z2335,Z3952,Z647⟩,⟨(R u56 Z1192 56),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u34 Z1810 34),Z3337,(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨Z2096,Z3760,Z2096,Z2096⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z2193 u59 59),Z3835,(R u1 Z211 1)⟩,⟨(R u32 Z780 32),(R u63 Z2390 63),(R u81 Z3998 81),(R u32 Z780 32)⟩,⟨Z1464,(R (R Z2934 u59 59) u61 61),Z1464,Z1464⟩,⟨(R u34 Z1911 34),Z3553,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z401,(R u60 (R u12 Z2233 12) 60),Z3876,Z401⟩,⟨(R u27 Z922 27),(R u128 Z2477 128),Z4105,(R u27 Z922 27)⟩,⟨(R u32 Z1516 32),(R u60 Z3085 60),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z1985,Z3615,Z1985,Z1985⟩⟩,⟨⟨(R u27 Z531 27),Z2309,Z3908,(R u27 Z531 27)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R (R Z2646 u83 83) u113 113) u119 119) u123 123),Z4140,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1763,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z1763,Z1763⟩,⟨Z2046,Z3697,Z2046,Z2046⟩⟩,⟨⟨Z671,Z2342,Z3960,Z671⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),Z2753,(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩,⟨(R u98 Z1836 98),Z3445,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨(R u34 Z2119 34),Z3765,(R u34 Z2119 34),(R u34 Z2119 34)⟩⟩⟩,⟨⟨⟨Z305,Z2200,Z3854,Z305⟩,⟨(R u32 Z787 32),(R u63 Z2398 63),(R u81 Z4012 81),(R u32 Z787 32)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z2960 u89 89) u113 113) u123 123) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u98 Z1936 98),Z3572,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u1 Z421 1),(R u60 (R u12 Z2242 12) 60),Z3882,(R u1 Z421 1)⟩,⟨(R u27 Z935 27),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4113,(R u27 Z935 27)⟩,⟨(R u32 Z1620 32),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2010 u111 111) u119 119),Z3619,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z621,(R (R Z2325 u111 111) u125 125),Z3915,Z621⟩,⟨(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119),(R u60 (R u56 Z2664 56) 60),Z4159,(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R Z1770 u33 33),Z3321,(R Z1770 u33 33),(R Z1770 u33 33)⟩,⟨Z2065,Z3719,Z2065,Z2065⟩⟩,⟨⟨Z735,Z2356,Z3969,Z735⟩,⟨(R u27 Z1248 27),(R u56 Z2767 56),(R u27 Z1248 27),(R u27 Z1248 27)⟩,⟨Z1866,Z3488,Z1866,Z1866⟩,⟨(R u34 Z2134 34),Z3787,(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2539081 ok2539081)
