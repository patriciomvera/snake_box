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
private def s2531648 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 12322848423588720623630) (lf 3293509) (lf 17314168838)) (node (lf 18144022454295) (lf 1777753) (lf 1179664) (lf 18144022454295)) (node (lf 11142112670088899674126) (lf 1013430876934635680) (lf 138553095848026) (lf 11142112670088899674126)) (node (lf 4228243487) (lf 958569) (lf 4228243487) (lf 4228243487))) (node (node (lf 25840603766799) (lf 6510223377) (lf 3490139) (lf 25840603766799)) (node (lf 18144022470673) (lf 12765570287955624935450) (lf 1687630) (lf 18144022470673)) (node (lf 1466419) (lf 127558852591782) (lf 1466419) (lf 1466419)) (node (lf 56630687883271) (lf 2072801) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1237141) (lf 133605361361107) (lf 3391851) (lf 1237141)) (node (lf 12081004712) (lf 105180088500219139439820828) (lf 95668115193886) (lf 12081004712)) (node (lf 1531963) (lf 129207784521898) (lf 1531963) (lf 1531963)) (node (lf 15638012103) (lf 3211543) (lf 15638012103) (lf 15638012103))) (node (node (lf 50029859676187) (lf 52232775721043) (lf 3375481) (lf 50029859676187)) (node (lf 128654538801323) (lf 6376087631) (lf 128655343566906) (lf 128654538801323)) (node (lf 8389107771) (lf 1666395090623021106) (lf 8389107771) (lf 8389107771)) (node (lf 128657491853515) (lf 3522863) (lf 128657491853515) (lf 128657491853515)))) (node (node (node (lf 2617434119) (lf 113813078204559) (lf 3342663) (lf 2617434119)) (node (lf 86441664369572614550798358) (lf 6510288983) (lf 113259361976336) (lf 86441664369572614550798358)) (node (lf 96768768688294) (lf 194621209362531) (lf 128658296356966) (lf 96768768688294)) (node (lf 401441) (lf 2072701) (lf 401441) (lf 401441))) (node (node (lf 43432789794823) (lf 123709085573321) (lf 3375457) (lf 43432789794823)) (node (lf 6509830175) (lf 120960977617050) (lf 1884262) (lf 6509830175)) (node (lf 16308936883) (lf 860233) (lf 16308936883) (lf 16308936883)) (node (lf 127007486189767) (lf 3195139) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 1466523) (lf 16309215443) (lf 3285391) (lf 1466523)) (node (lf 11745435815) (lf 123709890977997) (lf 119857371365406) (lf 11745435815)) (node (lf 32439015923739) (lf 8389501005) (lf 32439015923739) (lf 32439015923739)) (node (lf 1663051) (lf 3522847) (lf 1663051) (lf 1663051))) (node (node (lf 50031738740763) (lf 52232641470535) (lf 3219847) (lf 50031738740763)) (node (lf 4094009387) (lf 6375989279) (lf 123159127523406) (lf 4094009387)) (node (lf 8389107757) (lf 134156727894226) (lf 8389107757) (lf 8389107757)) (node (lf 6241787981) (lf 3391803) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1812062219) (lf 113813011087502) (lf 3490127) (lf 1812062219)) (node (lf 88521357615255) (lf 123709622509781) (lf 126453501706256) (lf 88521357615255)) (node (lf 1450033) (lf 16242229475) (lf 1450033) (lf 1450033)) (node (lf 1745097) (lf 1711436585662906428) (lf 1745097) (lf 1745097))) (node (node (lf 113811198713999) (lf 123709085524113) (lf 3260771) (lf 113811198713999)) (node (lf 123705863954589) (lf 53332555817045) (lf 86871887822876) (lf 123705863954589)) (node (lf 16308986035) (lf 1630362445917470762) (lf 16308986035) (lf 16308986035)) (node (lf 126457663258823) (lf 3326211) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 47830836371463) (lf 6241820755) (lf 3482023) (lf 47830836371463)) (node (lf 11879653513) (lf 121510733389981) (lf 133051511095326) (lf 11879653513)) (node (lf 102816351084699) (lf 202317388120144) (lf 102816351084699) (lf 102816351084699)) (node (lf 58829979607051) (lf 3326245) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 12550643867) (lf 12617996333166656798742) (lf 3539325) (lf 12550643867)) (node (lf 11879686315) (lf 12986944728738332016672) (lf 119861129461846) (lf 11879686315)) (node (lf 103916399599773) (lf 2007157) (lf 103916399599773) (lf 103916399599773)) (node (lf 14832738507) (lf 3375425) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 5033517067) (lf 6510223439) (lf 3424599) (lf 5033517067)) (node (lf 87971601793166) (lf 51133398278219) (lf 1277980) (lf 87971601793166)) (node (lf 3288719377) (lf 1612345848116297766) (lf 3288719377) (lf 3288719377)) (node (lf 47834058006599) (lf 16980549821) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 114908697059469) (lf 63228026200147) (lf 3408231) (lf 114908697059469)) (node (lf 123156108116112) (lf 68725718605901) (lf 123155772080156) (lf 123156108116112)) (node (lf 1458342) (lf 129207851638955) (lf 1458342) (lf 1458342)) (node (lf 5973352521) (lf 3482023) (lf 5973352521) (lf 5973352521))) (node (node (lf 1761431) (lf 16443416787) (lf 3424627) (lf 1761431)) (node (lf 10994736874783114616842) (lf 6510338135) (lf 117660227125306) (lf 10994736874783114616842)) (node (lf 102816283967642) (lf 1990771) (lf 102816283967642) (lf 102816283967642)) (node (lf 129207314784459) (lf 3244331) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 14698143899) (lf 118761685926086) (lf 3441023) (lf 14698143899)) (node (lf 1433647) (lf 15101272273) (lf 138552827412566) (lf 1433647)) (node (lf 516155) (lf 8389566549) (lf 516155) (lf 516155)) (node (lf 15906611405) (lf 3522881) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 1543626759) (lf 12322848423588720590862) (lf 3342661) (lf 1543626759)) (node (lf 18144022454287) (lf 53332287348821) (lf 85771570872336) (lf 18144022454287)) (node (lf 11142112670088899641358) (lf 1859683) (lf 126458870415456) (lf 11142112670088899641358)) (node (lf 499761) (lf 958553) (lf 499761) (lf 499761))) (node (node (lf 25840603750411) (lf 101553310987325458780586000) (lf 3178845) (lf 25840603750411)) (node (lf 2214846493) (lf 12765570287405265141786) (lf 1753174) (lf 2214846493)) (node (lf 20535787571) (lf 127008761233574) (lf 20535787571) (lf 20535787571)) (node (lf 12027664488512367419398) (lf 2064608) (lf 12027664488512367419398) (lf 12027664488512367419398))) (node (node (lf 1269911) (lf 14698586323) (lf 3457387) (lf 1269911)) (node (lf 1368103) (lf 105181121517887267174711324) (lf 102265185058846) (lf 1368103)) (node (lf 33539064487979) (lf 1941613) (lf 33539064487979) (lf 33539064487979)) (node (lf 13490512009) (lf 3359007) (lf 13490512009) (lf 13490512009))) (node (node (lf 50031738724379) (lf 48934106587207) (lf 3424633) (lf 50031738724379)) (node (lf 128655344107691) (lf 6376087583) (lf 138550948364346) (lf 128655344107691)) (node (lf 68723570860077) (lf 134706483716307) (lf 68723570860077) (lf 68723570860077)) (node (lf 1679437) (lf 3162419) (lf 1679437) (lf 1679437)))) (node (node (node (lf 4764917767) (lf 114363102478534) (lf 3342667) (lf 4764917767)) (node (lf 86441664369572614550798350) (lf 5973401673) (lf 117657408552976) (lf 86441664369572614550798350)) (node (lf 96768768688270) (lf 194621209395299) (lf 138553901154406) (lf 96768768688270)) (node (lf 1441185969645944864) (lf 68727329366109) (lf 1441185969645944864) (lf 1441185969645944864))) (node (node (lf 43433863667727) (lf 114912858284177) (lf 3490145) (lf 43433863667727)) (node (lf 2214830097) (lf 120960977551514) (lf 1917034) (lf 2214830097)) (node (lf 1532083) (lf 15638003880) (lf 1532083) (lf 1532083)) (node (lf 127008023060679) (lf 3227907) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1728667) (lf 16309248211) (lf 3375473) (lf 1728667)) (node (lf 15503532199) (lf 139103322218715) (lf 123155906297886) (lf 15503532199)) (node (lf 11584834534455804051498) (lf 8389500973) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 50033081294923) (lf 3178789) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 10671595675) (lf 47834326425623) (lf 3375485) (lf 10671595675)) (node (lf 7315234859) (lf 1843297) (lf 126457662455886) (lf 7315234859)) (node (lf 8389107741) (lf 134156727894194) (lf 8389107741) (lf 8389107741)) (node (lf 7315529805) (lf 3473723) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 2885804043) (lf 1712209) (lf 3539279) (lf 2885804043)) (node (lf 88521357615247) (lf 123709622509769) (lf 128652524994576) (lf 88521357615247)) (node (lf 3288719405) (lf 16242262243) (lf 3288719405) (lf 3288719405)) (node (lf 1745101) (lf 1711436585126035516) (lf 1745101) (lf 1745101))) (node (node (lf 113811198828687) (lf 1728595) (lf 3309923) (lf 113811198828687)) (node (lf 123705863954577) (lf 53332555817037) (lf 102265050841116) (lf 123705863954577)) (node (lf 16443154611) (lf 1630362445917274154) (lf 16443154611) (lf 16443154611)) (node (lf 126458200129735) (lf 3350935) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 152837887811590) (lf 7852499029) (lf 3506545) (lf 152837887811590)) (node (lf 1400875) (lf 139103053766813) (lf 138549069316126) (lf 1400875)) (node (lf 103366643826858) (lf 202317388120112) (lf 103366643826858) (lf 103366643826858)) (node (lf 12175328513094859710474) (lf 3162407) (lf 12175328513094859710474) (lf 12175328513094859710474))) (node (node (lf 14698127515) (lf 12617996332616565440534) (lf 3359103) (lf 14698127515)) (node (lf 12684992683) (lf 123709890961617) (lf 123159664394326) (lf 12684992683)) (node (lf 139100906021037) (lf 8389566579) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906480331) (lf 3408193) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 112710479126669) (lf 5436465169) (lf 3490135) (lf 112710479126669)) (node (lf 87971601760398) (lf 51133398212635) (lf 1294366) (lf 87971601760398)) (node (lf 401453) (lf 1612345848116068390) (lf 401453) (lf 401453)) (node (lf 56630687899719) (lf 1139544861982818492) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 114909770817679) (lf 63228026216531) (lf 3424615) (lf 114909770817679)) (node (lf 2392108) (lf 68725718605853) (lf 126454307012636) (lf 2392108)) (node (lf 1458326) (lf 129758144512202) (lf 1458326) (lf 1458326)) (node (lf 7047094345) (lf 3514795) (lf 7047094345) (lf 7047094345))) (node (node (lf 14429708439) (lf 14832836821) (lf 3277173) (lf 14429708439)) (node (lf 129205167038635) (lf 6510338127) (lf 119859250413626) (lf 129205167038635)) (node (lf 1548349) (lf 1666395641519816786) (lf 1548349) (lf 1548349)) (node (lf 129207314800843) (lf 3309867) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 14698373275) (lf 118761685926038) (lf 3473791) (lf 14698373275)) (node (lf 26941189349415) (lf 123709622460577) (lf 123159932829786) (lf 26941189349415)) (node (lf 516143) (lf 1675407238955417684) (lf 516143) (lf 516143)) (node (lf 1695823) (lf 3178821) (lf 1695823) (lf 1695823))))) (node (node (node (node (lf 2617368583) (lf 12322848423038629232654) (lf 3162439) (lf 2617368583)) (node (lf 18144022421519) (lf 5973401685) (lf 86871082516496) (lf 18144022421519)) (node (lf 11142112669538808283150) (lf 63229100089443) (lf 128657893703776) (lf 11142112669538808283150)) (node (lf 499745) (lf 860249) (lf 499745) (lf 499745))) (node (node (lf 43432789794827) (lf 123709085573325) (lf 3244381) (lf 43432789794827)) (node (lf 53328528793629) (lf 120960977617098) (lf 1785946) (lf 53328528793629)) (node (lf 20536246323) (lf 1908841) (lf 20536246323) (lf 20536246323)) (node (lf 12027736546106405347334) (lf 3162371) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 1466519) (lf 133605361377491) (lf 3244397) (lf 1466519)) (node (lf 161631296610310) (lf 105181121531399715324264476) (lf 113260301500446) (lf 161631296610310)) (node (lf 33539064487963) (lf 8389501035) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564335817) (lf 3408159) (lf 14564335817) (lf 14564335817))) (node (node (lf 32437673615371) (lf 48934106587159) (lf 3449251) (lf 32437673615371)) (node (lf 1417261) (lf 6376054863) (lf 117661569302606) (lf 1417261)) (node (lf 68723570860061) (lf 134706483716275) (lf 68723570860061) (lf 68723570860061)) (node (lf 5436448843) (lf 3277107) (lf 5436448843) (lf 5436448843)))) (node (node (node (lf 4765048839) (lf 114363102478478) (lf 3359055) (lf 4765048839)) (node (lf 86441664369572614550765582) (lf 6510288981) (lf 119856431841296) (lf 86441664369572614550765582)) (node (lf 96768768655502) (lf 133606435250403) (lf 138554169589866) (lf 96768768655502)) (node (lf 178126521466952) (lf 1711436585663037532) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 96217938927759) (lf 123709085573265) (lf 3514795) (lf 96217938927759)) (node (lf 6509830173) (lf 120410617757850) (lf 1982578) (lf 6509830173)) (node (lf 16308986035) (lf 1925227) (lf 16308986035) (lf 16308986035)) (node (lf 127008023109831) (lf 3260675) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1728691) (lf 1744981) (lf 3441009) (lf 1728691)) (node (lf 15503581351) (lf 123709890977949) (lf 126454441230366) (lf 15503581351)) (node (lf 11584834534455804051482) (lf 13429788191944845393964) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 58829979639883) (lf 3227941) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 102815008792731) (lf 12617996333166656897094) (lf 3391869) (lf 102815008792731)) (node (lf 7315267629) (lf 12986944728738600517664) (lf 128656685744206) (lf 7315267629)) (node (lf 103916399665309) (lf 134156727763122) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315628109) (lf 3522875) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 5033287691) (lf 5436465229) (lf 3244369) (lf 5033287691)) (node (lf 88521357582479) (lf 119311374647496) (lf 133050571571216) (lf 88521357582479)) (node (lf 3288719377) (lf 1892455) (lf 3288719377) (lf 3288719377)) (node (lf 14228750536) (lf 16980549869) (lf 14228750536) (lf 14228750536))) (node (node (lf 95668115996815) (lf 50033618231379) (lf 3342691) (lf 95668115996815)) (node (lf 123705863938193) (lf 53332555816989) (lf 113260167282716) (lf 123705863938193)) (node (lf 16443220149) (lf 1630361895557480490) (lf 16443220149) (lf 16443220149)) (node (lf 5436416071) (lf 3416479) (lf 5436416071) (lf 5436416071))) (node (node (lf 1302679) (lf 14564368595) (lf 3359091) (lf 1302679)) (node (lf 58827831894059) (lf 139103322218653) (lf 117659421818926) (lf 58827831894059)) (node (lf 103366643826842) (lf 202317387923504) (lf 103366643826842) (lf 103366643826842)) (node (lf 120410416455883) (lf 3211559) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 120409073885339) (lf 119311441748167) (lf 3383707) (lf 120409073885339)) (node (lf 15906218155) (lf 15101305049) (lf 126458199326806) (lf 15906218155)) (node (lf 139100906021021) (lf 7852679253) (lf 139100906021021) (lf 139100906021021)) (node (lf 14832771277) (lf 3473729) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 112161730035853) (lf 6510223437) (lf 3359067) (lf 112161730035853)) (node (lf 87421510402190) (lf 12765570287955625001034) (lf 1425454) (lf 87421510402190)) (node (lf 401425) (lf 127558852821190) (lf 401425) (lf 401425)) (node (lf 56630687948871) (lf 778303) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 7674566190327676371080) (lf 1522279352254496851) (lf 3457383) (lf 7674566190327676371080)) (node (lf 1482921) (lf 68725987057749) (lf 128653330300956) (lf 1482921)) (node (lf 1360022) (lf 129758144512170) (lf 1360022) (lf 1360022)) (node (lf 14027399367) (lf 3547567) (lf 14027399367) (lf 14027399367))) (node (node (lf 1269787) (lf 16443482325) (lf 3309941) (lf 1269787)) (node (lf 129205167055019) (lf 6510338079) (lf 123157785346106) (lf 129205167055019)) (node (lf 4094124077) (lf 1666395641519816754) (lf 4094124077) (lf 4094124077)) (node (lf 119860593524939) (lf 3359023) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 8117288054694580748428) (lf 118761685827734) (lf 3506559) (lf 8117288054694580748428)) (node (lf 26941189349391) (lf 15101272225) (lf 126458467762266) (lf 26941189349391)) (node (lf 516127) (lf 139104664576213) (lf 516127) (lf 516127)) (node (lf 44535523106831) (lf 3195205) (lf 44535523106831) (lf 44535523106831))))) (node (node (node (node (lf 4764852231) (lf 114912858300615) (lf 3211591) (lf 4764852231)) (node (lf 17044242358287) (lf 53332287348809) (lf 102264245534736) (lf 17044242358287)) (node (lf 96218744414351) (lf 194620672491619) (lf 133055940280416) (lf 96218744414351)) (node (lf 4094042145) (lf 206715971502168) (lf 4094042145) (lf 4094042145))) (node (node (lf 25840603750407) (lf 114912858316945) (lf 3318163) (lf 25840603750407)) (node (lf 2214846481) (lf 990912328639266970) (lf 1835104) (lf 2214846481)) (node (lf 1482931) (lf 860263) (lf 1482931) (lf 1482931)) (node (lf 118211393167559) (lf 3187075) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 1728663) (lf 14698602707) (lf 3342701) (lf 1728663)) (node (lf 161635054706694) (lf 123709890978005) (lf 117658348077086) (lf 161635054706694)) (node (lf 33539064422427) (lf 7315742797) (lf 33539064422427) (lf 33539064422427)) (node (lf 15638143177) (lf 3490079) (lf 15638143177) (lf 15638143177))) (node (node (lf 50029859659787) (lf 52232775721031) (lf 3187075) (lf 50029859659787)) (node (lf 3288703019) (lf 6376054815) (lf 119860592590926) (lf 3288703019)) (node (lf 4094009373) (lf 133605898215603) (lf 4094009373) (lf 4094009373)) (node (lf 6241755211) (lf 3359035) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 13423149193) (lf 114363102445710) (lf 3457359) (lf 13423149193)) (node (lf 86441664369572064459407374) (lf 6510288969) (lf 123154966773776) (lf 86441664369572064459407374)) (node (lf 96218677297294) (lf 15705358563) (lf 96218677297294) (lf 96218677297294)) (node (lf 1679561) (lf 1711436585663037500) (lf 1679561) (lf 1679561))) (node (node (lf 113810124972175) (lf 123709085556881) (lf 3162467) (lf 113810124972175)) (node (lf 6509830161) (lf 1810525) (lf 2064508) (lf 6509830161)) (node (lf 1990835) (lf 1630362445917470794) (lf 1990835) (lf 1990835)) (node (lf 117661570236615) (lf 3293443) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 1237015) (lf 5973385299) (lf 3457393) (lf 1237015)) (node (lf 15637749927) (lf 121510733455517) (lf 128653464518686) (lf 15637749927)) (node (lf 11584834534455803985946) (lf 138554371571884) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 50033081278475) (lf 3309861) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 120407194837147) (lf 12617996333166656897046) (lf 3416479) (lf 120407194837147)) (node (lf 7315365933) (lf 12986944728738600452128) (lf 138552290541646) (lf 7315365933)) (node (lf 139100906021045) (lf 133605831098546) (lf 139100906021045) (lf 139100906021045)) (node (lf 14027432139) (lf 3350935) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 2885902347) (lf 5436465225) (lf 3342675) (lf 2885902347)) (node (lf 87971601793174) (lf 1794139) (lf 138548129792016) (lf 87971601793174)) (node (lf 401455) (lf 1612345848116297798) (lf 401455) (lf 401455)) (node (lf 1630279) (lf 16980549853) (lf 1630279) (lf 1630279))) (node (node (lf 113261375783055) (lf 63227757764691) (lf 3359079) (lf 113261375783055)) (node (lf 123156108132508) (lf 68725718605909) (lf 117658213859356) (lf 123156108132508)) (node (lf 11946737814) (lf 130307900137643) (lf 11946737814) (lf 11946737814)) (node (lf 5973286983) (lf 3449251) (lf 5973286983) (lf 5973286983))) (node (node (lf 14429708439) (lf 14832804051) (lf 3391859) (lf 14429708439)) (node (lf 10994520702001000833034) (lf 6510338139) (lf 113262180548666) (lf 10994520702001000833034)) (node (lf 103366643761306) (lf 202317119488048) (lf 103366643761306) (lf 103366643761306)) (node (lf 129206509478091) (lf 3309863) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 12550660251) (lf 119311441748119) (lf 3408255) (lf 12550660251)) (node (lf 15906349229) (lf 15101304993) (lf 128657222615126) (lf 15906349229)) (node (lf 1135011022027194524) (lf 68727329415253) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 15906513101) (lf 3506497) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1171471) (lf 6510223433) (lf 3391835) (lf 1171471)) (node (lf 1318945) (lf 12765570287955625000986) (lf 1523770) (lf 1318945)) (node (lf 97318457409704) (lf 127558852821158) (lf 97318457409704) (lf 97318457409704)) (node (lf 47834057990151) (lf 25636356158) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 7674638256168252850316) (lf 14430150867) (lf 3359083) (lf 7674638256168252850316)) (node (lf 1482925) (lf 68725987057741) (lf 138548935098396) (lf 1482925)) (node (lf 11946737814) (lf 129758144315562) (lf 11946737814) (lf 11946737814)) (node (lf 14564270279) (lf 3383707) (lf 14564270279) (lf 14564270279))) (node (node (lf 32437673631771) (lf 1761367) (lf 3252619) (lf 32437673631771)) (node (lf 102266259734699) (lf 6376087639) (lf 126456320278586) (lf 102266259734699)) (node (lf 4094124061) (lf 1666395641519685682) (lf 4094124061) (lf 4094124061)) (node (lf 128656686547147) (lf 3457327) (lf 128656686547147) (lf 128656686547147))) (node (node (lf 1302559) (lf 118211594469526) (lf 3539327) (lf 1302559)) (node (lf 11142112670088899674150) (lf 15101206689) (lf 128657491050586) (lf 11142112670088899674150)) (node (lf 4228341791) (lf 138554908508340) (lf 4228341791) (lf 4228341791)) (node (lf 12322848423588720623686) (lf 3227973) (lf 12322848423588720623686) (lf 12322848423588720623686))))))
set_option maxRecDepth 65536 in
private def p2531648 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8320e2c1c50329 0x6f4106450f8426 0x8408045118422 0x10de23a84368a27) (w 0xfc41e1c4750785 0x145e19385028a2b 0x22228cc47507e1 0x55228dc17d00d2)) (q (w 0xef41fc451d8086 0x147e02c827a87f3 0x1132290c46508c5 0x11361ab846308ca) (w 0xf72231c06909b9 0xc9c1c3452388ea 0x9fc022836e8a4b 0xf0c21445278492))) (q (q (w 0x14ae23e839e8a53 0x234296c3c70776 0x14c6239839e8a5f 0x14d62308533877e) (w 0x149c1b1805904fd 0x10a423a84728a4f 0x14e61788537873e 0x149418b843708c1)) (q (w 0x11d41f34437864e 0x10f61dc843c87cf 0xd9429dc0590275 0x69c0ca81d70676) (w 0x149e1be83950a4e 0x4ea29ec5350a49 0x4bc1b7853f808e 0xf7628c83dc8a83)))) (q (q (q (w 0x128a2a1c1db0549 0x33c19545278a4e 0x151612282a4819f 0x12aa0e2c1ef0389) (w 0x11d422545278a4e 0xd5c2a4c4730a8f 0x40a2a5c327073e 0x8ac0ca454d82f6)) (q (w 0x4bc09d454f844e 0xefc0bc85308aa3 0x84428881b28a63 0xf261de83c88aa7) (w 0xd341e6845f0889 0x113429244458176 0x1136193811d0442 0xcea2aac12d0275))) (q (q (w 0xe540ed82a506c6 0xc342a04363872e 0xdc429e43978952 0xe5e16c83970512) (w 0x150604d80430131 0xe5e1d08397094d 0x155e26080dd0985 0x4bc2acc0550275)) (q (w 0x5f40bc85570ab7 0x83a1cbc39702f6 0x65c243802f0456 0x137c1448437089a) (w 0x14f2115c3a109ba 0xb6414484a902f2 0x4e22abc371089b 0xedc21d83190186))))) (q (q (q (q (w 0x13ec16f839f08f2 0x5e42ab85030a2e 0xc0c1d083710456 0xe640a98395067a) (w 0xa8c13183168457 0x118420f843b0a4a 0x11e41df83b5076e 0x1a41cf847308ee)) (q (w 0x145c27d84cb05be 0x13c09d43b58a06 0x5e422683b4876f 0x14d41c343b58742) (w 0xb64193828902fa 0xed426e84df0986 0x75c0a981950456 0xc0c18683650392))) (q (q (w 0xdc41cb833d067e 0x149c1be83990742 0x8ae2558363072a 0xcfe16b82d909e1) (w 0x13ea1b1c0790551 0xcfe19f84f305be 0x4e21b2c0690115 0x354080437d8196)) (q (w 0x2a4053848e872f 0x13741448538876b 0xe141ab444d89b2 0x10a422582f1070b) (w 0x145e116820e891f 0xf8a293c0b30135 0x2ec09283cb08ce 0x14d602d809c87c7)))) (q (q (q (w 0x7121f3c3e707e1 0x117c1ff41c584aa 0xb040c684250aaf 0x15761d084ae8583) (w 0x5f40c585150119 0x157e0bc818a8a2b 0xfdc2b0c42d0855 0x103e228840e8ac7)) (q (w 0xfca208c42d0821 0x13221f9c46d08de 0x11d420e456585be 0x15a623783e88acf) (w 0x13e22b3c56708d5 0x6522b5c50105be 0x6b4105456d8452 0x15b6164856c8adf))) (q (q (w 0xf7a23cc479073d 0x8940ca43df8772 0x134c17384f88ae3 0x131417384e489f3) (w 0xba417284c689cb 0x119420c44e589ca 0xf861de83e08833 0x11b22b9c0cd027d)) (q (w 0xeec1e3457588de 0xf1e1fd818c8777 0xece05d83b307a1 0x62a1e8c18d0806) (w 0xb6426c45638ac6 0x91c13d457789ba 0x15ee019809c8af3 0x25a2bec30d0679)))))) (q (q (q (q (q (w 0x10322bfc05500f2 0x107a206c42908ea 0xb9c26a441f88de 0xd410744c18982) (w 0x15962b284c689ab 0x159417382e309e1 0xc8606683208acb 0x12fa2c0c0cd021d)) (q (w 0x11ca25fc16102be 0x14661cf818b0a32 0x133a18dc3270635 0x16162688583860a) (w 0x137c266805f0975 0x11f6216847c8b0f 0x10fa1dcc3b9089d 0x119422c444f88ea))) (q (q (w 0x16260f781e088b3 0x115221fc547087d 0x7c40ef445588ea 0x5520efc2a9055a) (w 0x113c23545478256 0x13ea2c6c32f0b17 0xe922c7c4e905c2 0x41e5859188ce)) (q (w 0xbc24345938176 0x115a2cac4d70986 0x11bc21c459788de 0xdcc269443988ae) (w 0x4041ee818a88af 0x30c090813687bb 0xe9c1d280008b33 0x38e07880e2874b)))) (q (q (q (w 0x139a078c3e7029d 0xb6e2c782d705b6 0x129a1d3c3bd07d9 0x25a16ec49b05ba) (w 0x1ec15443bd808e 0xfb6228844287cf 0xfae199814f07d6 0x52a220c46f0881)) (q (w 0xdcc2774443874e 0x15ae03c856a88a3 0xab22b6c2c70ad9 0xd141c9458f83b6) (w 0x69c14881948b37 0x6c22cec27f04f6 0x167e13f827b037e 0x69e14981a704f9))) (q (q (w 0x10ea2d0c34506a9 0xbf404b443b88ca 0x168e0d6821088cb 0x6522d2c2c90555) (w 0xb2415245a78592 0x7c60f882a88b53 0x6520e2c1c504f9 0x169a2d5c2910526)) (q (w 0x16341c945a7858e 0x15c611485708b1b 0x25c2d6c0490275 0xe4a2d8c0550b5f) (w 0xfea1dfc3bf08d6 0xfee0c680010b22 0x5622c8c13506fd 0xb7c25245b3825a))))) (q (q (q (q (w 0x158c17645b58946 0x16de11082f08ac7 0xda2229c42d08a5 0x16e612082a904ba) (w 0xbb22ddc1db0415 0xab2294c0890a52 0x4b41b741f183e2 0x16fe29b82ec8b7b)) (q (w 0xa742e0c41f08ed 0x73c1fd45c3873e 0x5241b045c58396 0xefc20e4149866a) (w 0xd1419743bf853a 0x3e0e1800e883b 0x88c0c685570829 0x88e11a83fa8387))) (q (q (w 0x28624080a10931 0x102a20ac1ad04fd 0x40e983b107de 0x102e229842a83a7) (w 0xbc2215c06f0131 0x11cc23a84290432 0x11f420d4453873e 0x14b428d4473873e)) (q (w 0x11f623b839e88eb 0xe7c236846f08ed 0x6321c6c38d08db 0x11ec1cf44038806) (w 0x106e216841a88ef 0x9e223dc04504f5 0x6cc10541b18362 0x4ce099837e8aaf)))) (q (q (q (w 0xc5a2a4c549073d 0xffc0c645c7864e 0xc74067832287ff 0xfa4237847c819f) (w 0x155a237c14f07d3 0x7642d445c983ae 0x1006200818c8b53 0x4ce1b4813306dd)) (q (w 0x25a210c42d0841 0x77419d442d80aa 0xfa61f4814c8b97 0x17061cf85c1053d) (w 0x9e22e6c2c70a85 0xb8c28d4279835a 0x15ae2b584f88a37 0x21d7c3af0001))) (q (q (w 0xea400043b18762 0xeae1d580008753 0x2ea000c3ad0001 0xf3405d43ad8796) (w 0x2ee1e780ba8797 0xe7a0c6c3fd0319 0x119c217439f88fe 0xf3e2338404879b)) (q (w 0xea21e9c46707a5 0x11a40c643a988d2 0xeae22f83aa831b 0xffa1e5c45f0795) (w 0x112421843fd88be 0x6224800087ff 0x10021d7c427075d 0xfbc1d84401884e))))))) (q (q (q (q (q (q (w 0xfbe2bb844c8763 0x101614582850801 0xa8c13980870409 0x11dc20f8419081e) (w 0x170a213c47d08f2 0x3cc070442f839a 0x10c6025815902aa 0xdba224c53307e1)) (q (w 0x26212cc36b04b2 0x1441d8409980ba 0x117e0b483b2889b 0xd42233c381071d) (w 0xc0c06744698a92 0x1526098836c88ff 0x22220bc3b1082d 0x92413f40898a5a))) (q (q (w 0x159e2b3829e8a5b 0xefe1a281cd077d 0x59403185670721 0x159e07a834e80c7) (w 0x4841db45778682 0x18e15d80628b87 0xd2e1a5834907a1 0x6922e7c313019d)) (q (w 0x1462204c3b10812 0x13429f45d182c2 0x174e181835c8a7f 0xcea2eac30d0265) (w 0xdec1c345d7861a 0x7a40f381fe86f7 0x174e09085d28bb3 0xb0e1fe84250585)))) (q (q (q (w 0x70619181c1063d 0x5ce0ac817301c1 0x17121fec04b0555 0x674136442580a2) (w 0x10c602684308bb7 0x85610a834906a1 0x4e22eec30706b5 0xb3c0ca45df825a)) (q (w 0x7e42b342cf85a2 0x3620fcc33b0682 0xbba168c3cb07b2 0xff415243cb8a6e) (w 0x159e03982a88a6f 0xd6a2f0c1610abd 0x4fa2f1c47908b2 0x8ec2ed45e58256))) (q (q (w 0x92c1b7447388e6 0x179e13b813a8bb7 0xc5a0fac1f50329 0x1341b545e9887a) (w 0x7e429b436986d2 0x82c0df855683f3 0x3d607a80de837f 0x6920fcc1db03f1)) (q (w 0x2e137826d0016 0x9e40d6804704f9 0x17b60d4820a8bd7 0xff60ed83fd0a85) (w 0x101a2a1c3730721 0x46c1d9418d831a 0x147e124851e880f 0x17222f7c1d70415))))) (q (q (q (q (w 0xf9409145c9831e 0x1006200845c8247 0x9e222ec24b0acd 0x71c0674279808e) (w 0x12c0218414838f 0x71e0e3831c8be3 0x65218ec2810bd5 0x102c1ab41f783ee)) (q (w 0x9ba205c2210b6e 0x8ec13645b78476 0x17d609081388be7 0xd3a2fbc30d019d) (w 0xe561ca837f017e 0x157a2fcc24b0559 0xab2224c15f0892 0x17ee123827f0412))) (q (q (w 0xd022fec0dd02b1 0xca41a545ff861a 0x180e03283b08c03 0x43a089c1130759) (w 0x772071c10d01c6 0xd04086c33d03e6 0x1006200837a821f 0xf401f80d1001d)) (q (w 0x175c1868576801f 0x55c02481528aef 0x184171808a82af 0x181e0d481948c0b) (w 0x96e0ca825b0551 0xd6a05ec0bd06fd 0x7c412d44398872 0x3c6078855e83e3)))) (q (q (q (w 0x55212dc0550139 0x95c0fa455f808a 0x6f60de82ad0556 0x83a0fac589041d) (w 0x91c2cf41c5838a 0x3a607485928b13 0x16ba2c9c0cd0279 0xcfe19f82dd00b6)) (q (w 0xb7403c842d05b9 0x15c04b433f867e 0xd0407a833a8b5f 0x8440de820c81eb) (w 0x182608b80fe837b 0xcfc16e80910b59 0x182e182835a8123 0x68a306c119090d))) (q (q (w 0x24429a418d831a 0x165c1af409185ba 0xd7e1f080fe8347 0x183e25382d70949) (w 0x6b42d181c50829 0xb7404a8588838b 0x162616d8091067e 0x9fc13d81ab03e1)) (q (w 0x162416d8093048e 0xcfc16e8091012a 0x24c2fd860e8357 0x2440d5833f012a) (w 0x5cc0aa409185ba 0xb6404884a28127 0x11409c4091894e 0xdb20b9c13d012b)))))) (q (q (q (q (q (w 0xe8404841ab808e 0xcf40f9834083e3 0xb660ce820283e7 0x14ba16dc21b06ad) (w 0x7642d242dd8056 0x131402f84b483b3 0x110c1cf433f89ae 0xebc1ed434182c2)) (q (w 0xc3419140d781ae 0x110e024813e87b7 0x7fa2c4c0cd006d 0x1ac2d745a3839a) (w 0x16be124859e8b4b 0x6522fdc10702b1 0xdcc24a423f847e 0x72c1114495892e))) (q (q (w 0x374087460f839e 0x18461a284ce821f 0x8be11782310329 0x45c309c32706a5) (w 0x185e0e682a08c2b 0xc5a30cc0750551 0xd1423444398872 0x186e06580c088d3)) (q (w 0x10b230ec289094d 0x128a221c0550886 0x734286461d8c3a 0x1886187836e8c3f) (w 0x188e0c781e10a21 0x132a312c0770139 0xed61da8485015e 0x189e20180230761)))) (q (q (q (w 0xd922dbc2df0b6d 0xb84239436585c6 0xf760bd83dc88e7 0xd022e8c1790ba1) (w 0xba4213434182f2 0x5fe0bf8364884f 0x10ba1b2c2df0be5 0xdfc1b5442f85c2)) (q (w 0xabc15445f384b2 0x18ae07783d08c53 0x6f2316c3050631 0x10d4185462f83b6) (w 0x4ec026859e8c63 0x13bc0ce850a8c67 0x18de035842c8c6b 0xcaa0d9c6230365))) (q (q (w 0x149a18fc31f0382 0x7cc1a7432b805a 0x1542d6434f867a 0x15ee02a857b0a4f) (w 0x141c27d85b709e5 0x141e0e6833489e7 0x562311c0750555 0x46424246398086)) (q (w 0x18a611986288c77 0x1312236c46d0a85 0xa2c1c34543833a 0x164a31ec34b0c02) (w 0x1044102463f80b6 0x5ac1c946418a56 0x16ac2f54643868a 0x5e406a83ea8c8b))))) (q (q (q (q (w 0xb8417184c487d7 0xd7e1af839e8c8f 0x3a2324c17908ed 0x4e08180ff0026) (w 0x62a1f4c17907d1 0x5c06c464b822e 0x3660bc814b029a 0x6ae09781ab0275)) (q (w 0x13ca326c02b09d1 0x5f424d44f38836 0x19460c0849a8c9f 0x8040ce81cd0a11) (w 0x34408f46538406 0x11ea01ec03f007a 0x157c04b403f809a 0x3dc0ab406d80da))) (q (q (w 0x34606e833d069e 0x47e15f82bd0805 0x55e2de80470aa9 0x3fc0808005018d) (w 0x33404a8592857b 0xafe0ae83b2812b 0xaf2233c46706a5 0x38a15ec3ad07a6)) (q (w 0x11ee06683d38062 0x17d2198c3ed0661 0x1941d2455f819a 0x195602f84b68beb) (w 0x15922c5c58b071d 0xb6a32bc4e503b6 0xb2c2b242db823a 0x45c2e846598122)))) (q (q (q (w 0x9c01183ae8cb7 0x197e09785da8cbb 0x5540ac80f302ed 0x14a6030852882ef) (w 0x1462330c17b0939 0x79c0e94663822e 0x794013862683a7 0xa7c1508605049e)) (q (w 0x16fc20f81b90792 0xad423e83cb073e 0xad4294406180c2 0xa7e06581728373) (w 0x11bc1dd80fd02fd 0x1a40b0852b0ba2 0x40c061813c81fb 0x14a61dd8604856b))) (q (q (w 0xf2c20f81e50541 0x47a0f2c2b308fa 0xf04029411f88be 0x3f60be80fc80a7) (w 0xf0605680af0905 0xa8a241c34509d9 0x130a302c06703a2 0x1362313c4d70056)) (q (w 0x2a424d46558caa 0x126c05284988ccb 0x120e24184ee8ccf 0x1002334c1db01e9) (w 0x87c0f4852104a6 0x16fc23c83270a7a 0x71c13e44018a72 0x3542864521835a)))))))) (q (q (q (q (q (q (q (w 0x71c13c466b89c6 0x6e425a4279835a 0x102a0dcc21909ce 0x17c401b440b8232) (w 0x17c602d80970136 0x532336c05b0275 0x5e40a7414d82f2 0x52e0bc814a829f)) (q (w 0xb621cbc179072d 0xb842d142d985ca 0x168e171860485cb 0x18ca28ec0450a39) (w 0xb7c329460580b6 0xb7617482dc85bf 0x1122237c17908dd 0xb84320444982f2))) (q (q (w 0x18616b80608c67 0xb7216bc2e10c2d 0x29403041818302 0x2962a184cc80c3) (w 0xb7606a81190925 0xb8626d82bb0965 0x13f2050c0a10935 0x3dc1a74543833a)) (q (w 0x185e066831e869f 0x12ba091c0010245 0x340c6464186e6 0x4ac336400d8632) (w 0x16a42d581b0831b 0x9e429041b1848a 0x65c061831a84f3 0x194e095853a8a43)))) (q (q (q (w 0x19b610581970b8d 0xe8a2bcc0590af1 0xb41e0466f85d6 0x4fa1e0c6370136) (w 0xb405c404d809a 0x55404e809702ea 0xbac095805500ee 0x19bc330817d0936)) (q (w 0x2e60bc849e805b 0x102c240402d805a 0x1312205c4a9064e 0xf400e85c90372) (w 0x15402380b707ce 0x84c15782eb009e 0xbc40618219026e 0x7c291856101fe))) (q (q (w 0x158c1ee83f107ee 0x56c0ba840b0316 0x5640aa80db01a6 0x19bc09586530126) (w 0x76016849d022e 0x126c24c80610949 0x7403d807100ee 0x187200ec02d093a)) (q (w 0x76175801d0ca6 0x199424c817500d9 0x19bc00e809f015a 0xf629f82a8803b) (w 0x123c30a821d0c55 0x45c29986630896 0x27c216866480c3 0x10041ba853c80db))))) (q (q (q (q (w 0x152c10f8061051a 0x12a424e8389022e 0x1b4030c02d0cde 0xa2413d84a28127) (w 0x16640a640b78502 0xf841d385950206 0x152c1cf81850432 0x7c05480af022e)) (q (w 0x2bc03584ba815f 0x2b404f805d0136 0x2a424e849b0086 0xb400e809300c2) (w 0x14640778612803b 0x94c20184070766 0x87c299844b0a7a 0x18629c85bf043a))) (q (q (w 0x2dc13e85210099 0xa0414484a300b2 0x12a423c843b00c2 0x4ac0ac402d805a) (w 0x2a4262406181ba 0x1b6036802c8127 0x1b404f80430781 0xb4332801d005a)) (q (w 0xb60c6864e803b 0x1b6024804b06dd 0x13da04dc0b10135 0x139a057c4cf05ce) (w 0x2de32384c905d2 0x36e13082670871 0x3fe24d82e90941 0x5d627e82e30999)))) (q (q (q (w 0x154418780450bb5 0x76c02185f8808b 0xaa2022c551008a 0x92c03c842d05ee) (w 0x11602284e50122 0xc3c2d485ab0a3d 0x11412280910cbe 0x1294171849a808b)) (q (w 0x11402c85b4831b 0xc0c0cb84368373 0xdbc13f828106e2 0x4bc124851f06da) (w 0x1142da81b902ea 0xb9c26640458ab6 0x1154305417589ea 0x149421b846104d2))) (q (q (w 0x13442c2845701b6 0x7c425182e7064e 0x36e0578175008a 0x76c0fc86590a6d) (w 0x1594022831101b6 0x8fc2ce404589ca 0x14da06dc1d5034e 0x15e42cf80db05ea)) (q (w 0x1140488059048e 0x36e01f813a808b 0xd42022c0450319 0xf20bac32f087e) (w 0x636022803d80f2 0x1140d3c2f70afd 0x6362da8091031a 0x16b402d846501b5)))))) (q (q (q (q (q (w 0x634022805b0122 0x12dc0b283ea808b 0x636173865509b2 0x115c0b2858b0665) (w 0x130c26884b101aa 0x71a0b2c4f9031a 0x92c0ca83130352 0x334260418d84aa)) (q (w 0x1240b0813f07d6 0xaa4261805d0086 0x2bc0e4804507ce 0x6e62b285370cae) (w 0x10c426a80b502c9 0xc0404a81a90982 0x92c121818d032a 0x75405783450372))) (q (q (w 0xb9c29b81c90cae 0x2441d084a309f2 0x59602284e50aca 0x130406181170205) (w 0x11c404a81c107c2 0x5ac2c683930606 0xd1425182e70962 0x83c05781c9003e)) (q (w 0x6540d485bb0416 0xb2416382cd09f2 0xe740b282af0596 0x11427285650122) (w 0x24201ec03d02cb 0x16d40b2803d034e 0x59602c852c807b 0x16ac2f780cf0626)))) (q (q (q (w 0x2440d685eb0526 0x173a0c6c03d008a 0x63407f41a784ea 0x70608b83528373) (w 0x16c04884650af1 0x6e60dc803d00f2 0xfc29a8589027d 0xbf413d805b0096)) (q (w 0x16c02280910166 0xf40c681b9016e 0x6340dc80b70b62 0xfe0258096807b) (w 0x46431d82e70915 0xf411286448097 0x25e02280ff0122 0xc4c06782070a6d))) (q (q (w 0x3fc2b28229008a 0x14da05bc091007a 0x25c2b280b70cae 0xbcc2f58044816f) (w 0x15920c6c03d0122 0xf4048818d0ada 0x168205bc0b701fe 0xc8422584c10096)) (q (w 0x5d41978325089e 0x81c1a2865f0606 0x2bc1d0856b0392 0x9042e682a9054a) (w 0x25c2b285710ada 0x24407f822d016e 0x12e01e8213008a 0x8bc2f880cd0885))))) (q (q (q (q (w 0xf4048829105f6 0x12a022c0450096 0xbfc01e403f807e 0x16c022827b007e) (w 0x15fa01fc0910096 0xf4048804b05fe 0xd8a01ec03f0b6a 0xb6c249403f8496)) (q (w 0x12e01e8532808b 0x1412048c09309d1 0x1742049c4cf0152 0xf41df4097807a) (w 0x2de0538480815f 0x126207fc03d0795 0x73420e41758146 0x6e619382da831b))) (q (q (w 0x7c626280a70911 0x199c25c80a30995 0x81e33284a683f3 0x1332105c0e707c5) (w 0xc0c0c642258b8e 0x8fe22781330453 0x192a120c1750935 0xf400e424b82f6)) (q (w 0x95c12e8548803b 0x95e01e85c084ab 0x9b2046c03d0119 0xf4176425d807a) (w 0x22e01e808a84c3 0xa82047c03d011d 0xf414e4267807a 0x9b601e82ee84d3)))) (q (q (q (w 0x9ca138c03d04e1 0xf41374273807a 0x9ee01e82a284df 0x80213ec03d091d) (w 0xf41014201807a 0x7fe01e81fe8407 0x1452102c03d0409 0xf4297427f807a)) (q (w 0xa7601e85be851b 0xe7a031c03d00c5 0xf423c42a1807a 0xb1e01e847c8547) (w 0x11da164c03d0a55 0xf404442e3807a 0xb9e01e85d88113 0x2a174c03d0a61))) (q (q (w 0xf429c400b807a 0xbbe01e834085db 0x178a178c03d08d1 0xf422442f3807a) (w 0xbee01e853c85ef 0x11b217fc03d0719 0xf41f44321807a 0xcce01e8648864b)) (q (w 0x14621a0c03d0cb5 0xf41af4351807a 0x79601e81e486bf 0x3f21b1c03d08dd) (w 0xf433140fd807a 0xe3601e845286df 0xb2201ec03d08e9 0x106c138439d8a52))))))) (q (q (q (q (q (q (w 0x73416f84f6873f 0xefe04a849c85bf 0x49c29d43c18496 0x9b40f68354824f) (w 0xf2e10e84290896 0x3a2128c25107f5 0x40c08080170012 0xf241f0808d0116)) (q (w 0x91e123841481d3 0xd321eec40d04d9 0x62a1a6c0d50bc2 0xad2074c3f901d2) (w 0xf2415042b587c2 0xfa62ba82c687cf 0x92a1b7c17b06dd 0x46428943eb82d6))) (q (q (w 0x18e208cc07f0ca2 0x107c13d43f78256 0x7d60fa82108803 0x95a205c0cd0645) (w 0x84c0ff440d8476 0x10b611d827a882b 0x104e20983c90115 0x53e07780eb029d)) (q (w 0x9ca209c4130401 0xabc13644378476 0xd5c025844a84db 0x66e0cd83168873) (w 0xe1617183b90709 0xe3a21fc41b0591 0x9ac10243e987d2 0x802135c411011e)))) (q (q (q (w 0x68c16342df85be 0xadc2d183fa8347 0x67c0cc841f0572 0x73421382c7085e) (w 0xac04741998476 0x107e1f682e2833f 0x181a1f4c34507d1 0x153c106820f03aa)) (q (w 0x109e20882c883ab 0x110e0b8816d0181 0x40c08282dd0c19 0xa0c14384028207) (w 0x18e1b98062820b 0x674141c39f0591 0xe7e08e809685bb 0x16f217fc37305fd))) (q (q (w 0x177c0668047061e 0x193c163444981ba 0x9fe0ad827e889f 0x81219ac41f0669) (w 0x18a4137441f8056 0x10661518419053a 0xd4e269861106a5 0xb2221bc19d086d)) (q (w 0x37419e445382f6 0x5fe1f3817e88ab 0x107201ec1790079 0x189424f44578392) (w 0x126c02a803302f2 0x1dc26b40338cc2 0x274019849b02f2 0x17ec33044658936))))) (q (q (q (q (w 0x4fc019817909ae 0x135c23280770256 0x15424d81790066 0x1fc32740338936) (w 0x7bc10740338066 0x170c19241ef8422 0x8cc12e42118112 0x5960d6816488cb)) (q (w 0x3ce1fb80f30a39 0x1f2234c0470b79 0xec2a7803904aa 0x155c0c8837e8073) (w 0xce42a980350072 0x177c22480cb01c2 0xfdc020805500b2 0xe640bb80f30182))) (q (q (w 0x6ac09a8043025a 0x12842aa851d08d2 0xe61448260806b 0x182201dc19d08c9) (w 0x3ac1a6404182f6 0x32e0be80e880fb 0x832070c17b0569 0x1052074c51103ee)) (q (w 0x150c27840f38392 0x4b621382df0406 0x1314273806909ad 0x5f61f3808a826b) (w 0x12120c8c61f0a01 0x193426541ab823a 0x12cc0b584e283ef 0x67412e4203897e)))) (q (q (q (w 0xd84090857284ab 0x9861ac83030622 0xeb215ac01f0409 0xb7e0c5839301da) (w 0x52c00b80e705a1 0x16c24d4017829a 0xe84103414b8276 0x9240b2862085a3)) (q (w 0x6ac1a84165825e 0xc0c2f482e28357 0xdfe1938356869b 0xe660ce83050b8d) (w 0x13b21f3c15f0969 0xeec13543f781aa 0x105606a836284d7 0xcba0d5c64f0355))) (q (q (w 0x892224c2e307da 0x9ac20040a5814a 0x193c0e6844f08a6 0x45c1aa42258056) (w 0x36006831684d7 0x2b624c80ad094d 0x81218bc28905d9 0x10fc13942058822)) (q (w 0x100609885fc86ab 0x90e12182cf0acd 0x32a035c06b0779 0x13ca010c1150042) (w 0x3d208ac2c905da 0x8415040f583ae 0x11c021858e8043 0x5ec1c282ec808f)))))) (q (q (q (q (q (w 0xd3c19e417b822e 0xddc18382f2859f 0x7341d785c50866 0x2c431b434f839e) (w 0xe1602a864e86ef 0x56409b81070139 0x193c03b864f0256 0x1de33080b9070a)) (q (w 0x72415783dd0401 0xa9205cc2ad0552 0xf0c0e4842904da 0x2e402e808b0826) (w 0x9b60f584448173 0x1d430c81d9034d 0x45c1cb41a78526 0xe8432082fa83b3))) (q (q (w 0xe241a68132870b 0xc9c1c284ad0aba 0x15bc0cb82750952 0x16ac14081d70bde) (w 0xd3625080330522 0x19b20b2c1650941 0x15c401982e3087a 0x12721c2c2910942)) (q (w 0xdfc08880fb0212 0x171c06980c3036a 0x10f400683350632 0xb8c1ba81c90896) (w 0xc9c17d83850096 0x12a40b284ad060a 0x16ac0f1828104be 0x1572006c4ab0066)))) (q (q (q (w 0xfb40e38303083a 0x6b4255803305c6 0x15c4006856f0392 0x15c41a684a10522) (w 0xbea006c2910942 0x12bc1b980fb80ee 0x1522084c4ad0742 0xdb20b2c55504ee)) (q (w 0x5840a681210bce 0x126c0b2849f00d2 0xbec1d383710b62 0xbf425780770542) (w 0x4240d884a50742 0x340fd82930502 0xf342ee41098952 0x3bc30083ad0472))) (q (q (w 0x117c201416586e6 0x11640b282ff056e 0x18020b2c3290546 0x5941c8838f056e) (w 0x596025846b06e6 0x9d41ad8303038d 0x59425285a90466 0xa8c2308459070e)) (q (w 0xa0425683730096 0xc5419685ab03c6 0x9d42ea41ad8212 0xa4c1c481ad0bee) (w 0x4262ae81090522 0x6b617e85b10c9d 0x103c17241098212 0x86c06782e3032e))))) (q (q (q (q (w 0x33c1f68228819f 0xad400740cf85c6 0x63418181c7032e 0xb8c0e6840f07da) (w 0x12b20c6c4af0036 0xbfc2358233047e 0xaec0b58643015e 0x33c24040af868a)) (q (w 0xa4c0578499031a 0x6b400682910b56 0xe8425782fd05f2 0x69a057c1090956) (w 0xfa2067c619048a 0x1174256818d86e6 0x16ac067849f02c2 0xe8425782f5035a))) (q (q (w 0x2bc25281090956 0x4cc1818448819f 0x12b42a282450392 0x33c24c816b031a) (w 0x12bc1a280af094a 0xa440d683a105ea 0x184a057c1090956 0x112c1bc8403080e)) (q (w 0xbc402582fb042e 0x16ac0f18281068a 0xc9c084800d0956 0x6b42ae80af0952) (w 0x2be21382e4801b 0xb60bc802d093d 0x15e02b800d01b5 0x33e08e80a7012d)))) (q (q (q (w 0xd4400b81210a75 0xd5a06dc16106de 0x59416041098312 0x93408483270652) (w 0x28c1808213045e 0xe3c1a480db013e 0x12042358569055e 0xba422783210772)) (q (w 0x6341b98333019e 0x12b41d084af02c2 0x126c016800d05d6 0x1202016c49f00ae) (w 0x147c0164057823a 0x12b2006c653001a 0x61c1af402d87b6 0xacc1e340cf86c6))) (q (q (w 0x6c00740db8562 0x18da007c22703de 0x129200dc0ad013e 0xbca0b2c2730476) (w 0xfb4197842f0716 0x5e60e6807705c6 0x119a0c3c5af0959 0x63620184070696)) (q (w 0x12420bec02b02f9 0x29c24d41a7814e 0xdcc17941ad8902 0x5840a641b18476) (w 0x15f4256414d80d2 0x7be12284ac83c7 0x12b2094c1290959 0xc34256422786d6))))))))) (q (q (q (q (q (q (q (q (w 0x4c609884ac8453 0x12b2117c3590625 0x8ac256423986ce 0x8fe12484ac8457) (w 0xc42097c12f0959 0x16e4256424586b2 0x4ce09984ac8493 0x12b212fc5d50959)) (q (w 0x96425642758ab6 0x9de2eb84ac84b3 0x12b2148c3690959 0x15dc256429388ba) (w 0xad61ac84948567 0x12b2172c5f30959 0x197c25642f18bfe 0x1b603684ac85eb))) (q (q (w 0x12b201fc03f0959 0xd425642f98b66 0xbee20084ac806b 0x4520abc1570959) (w 0x354020411586b2 0xcc217ec4db09fe 0x13b417fc2e3060a 0x18b2019c03309d6)) (q (w 0xbf424e430d864e 0x16da17ec0c3019a 0x27c2d24311887e 0x8dc12982f28627) (w 0x66e0dd819a84a7 0x68a005c23b0015 0xd1417f41bb8476 0xbfe335811885e7)))) (q (q (q (w 0xd5412784170479 0x44014819d05ba 0x19a211ec28d0112 0x63c159424f8452) (w 0x2fc1d082e48633 0x8a40ab80df025e 0x962016c02d019a 0xe5414840bf825e)) (q (w 0x2fc01681e303e6 0x6a40ee402d8452 0x8a40f982f1032a 0x37e11480bf005a) (w 0x75e0d481d70329 0x6be12f823f035d 0x8a40eb85cb031e 0x2fc13b83a1005a))) (q (q (w 0x64c15940bf8452 0x37c05f83370742 0xe840d7802c831f 0xe8418c402d831e) (w 0x64e06f80bf066e 0x654083815701e9 0x64c01680e90452 0x63c06f80bf066e)) (q (w 0xa4405e831e805b 0x8a41d0818f005a 0x94033808a805b 0x2f6166830080cf) (w 0x91a05fc25104dd 0x1c20440df80b2 0x2241aa82870022 0x3a611d8311051a))))) (q (q (q (q (w 0x9ec00882e707f5 0xa142e2863304d2 0x3d603b823b0516 0xb220c7c077062d) (w 0x1dc150419380ee 0x6be03b82ec832b 0x1dc14181fd05d9 0x33410480e283bb)) (q (w 0x1dc1f741e38816 0x40603b810083e7 0x2320c5c0770315 0x1dc045408d80ee) (w 0x23e03b808e8117 0xa720fec0770519 0x1dc025420980ee 0x8fe03b82a28097))) (q (q (w 0xb8a123c077058d 0x1dc044425f80ee 0x9a603b84728113 0x4a07fc07701fd) (w 0x1dc190401380ee 0xa1e03b835084ef 0xaf20f2c07703c9 0x1dc1c6428d80ee)) (q (w 0x95e03b8256853b 0x40a150c0770819 0x1dc16e410380ee 0x66603b81988547) (w 0x1062159c0770739 0x1dc14142bd80ee 0x84603b82108507 0x4b20d1c0770345)))) (q (q (q (w 0x1dc0bf412d80ee 0xb1e03b82de82ff 0x10e2010c0770041 0x1dc1a742c980ee) (w 0x45603b811485bb 0x33a05cc0770171 0x1dc07840cf80ee 0x5f603b817c81e3)) (q (w 0x6c2057c077015d 0x1dc17941b180ee 0xb8e03b835485bf 0x94a0cfc077033d) (w 0x1dc11e425380ee 0x19e03b8066847b 0x6ea172c0770621 0x1dc07441bb80ee))) (q (q (w 0x3a603882f880ef 0x22c0c581470201 0x6541dd83f907c2 0xfc41e0414788a6) (w 0xcbc07580d68317 0x4ea06bc1cd0a0e 0x942075c1310a3a 0xeb2098c1b503d2)) (q (w 0x4ea0b4c28702d2 0xea41ea4251825e 0x53c1c940c5818a 0x2a4261414f82c6) (w 0xbb615782a082c7 0x64a179c2190171 0x9fa102c19d040a 0xa4091427f809e)))))) (q (q (q (q (q (w 0xeec03381fd007a 0xe9406d41238326 0x7fc1008007036e 0x14a0ffc0670536) (w 0x5f424e40538752 0xbe606581948537 0x1262188c00d094d 0x2ea15dc2770576)) (q (w 0x58c26e43178cba 0xc66166856682c7 0x2b600683130159 0x1272189c22d0359) (w 0x3410340318062 0x45c17c40ad815a 0xf1c1e781a485f3 0xc860148602834b))) (q (q (w 0xa320eec1dd03f9 0x18c40cd432982ba 0x2fa0cdc60f0762 0x6d4003801103d2) (w 0x2240fe82090836 0x45427d81930506 0x4c40d740bf85ca 0x7f400880070412)) (q (w 0x64c20d826f0112 0xa8c20d84e904e2 0x77428140118326 0x36a008c01109d6) (w 0xd940da800b079e 0x64c10481af0836 0x36e23184fa8017 0x41208ac29f0c2d)))) (q (q (q (w 0x2c03b81e5089a 0x41610f81ae80ef 0x134c267823b02f1 0x4c626385830992) (w 0xa0404082ed0601 0x106c04f836505c6 0x18a0bcc23b0326 0xa2400840638476)) (q (w 0x42e085849c8023 0x164a0dac1170a99 0x79604481dd809e 0xf142b4855f0299) (w 0x10b20eec1dd0a36 0x71425182a103a6 0x13c00f8023004e 0x64c01e817f0842))) (q (q (w 0xc7425141c580d2 0x3f40ee849c83a7 0x12740ff81e481fb 0x5ec07f83bb0822) (w 0x137410c829d0326 0x77626d84d701ff 0xa6c0ffc06903c9 0x13c2b9428380d2)) (q (w 0x16602c85928537 0x8c013807700a5 0x7fc24e82f9007a 0x8e03483150506) (w 0xf60be81e50939 0x1294034802309d2 0xc0c08a402383ba 0x604091849d06ba))))) (q (q (q (q (w 0x4542e9857280a7 0x13c04382f9093a 0xe84271837300a6 0x135c2278597007a) (w 0x13ba029c02300fe 0x21e07e80778742 0x14e01180530506 0xf040b083a10a01)) (q (w 0x6541fc84db01fb 0x8e01180530247 0x14e08e822104f9 0x862438021077d) (w 0xa320eec3390b01 0x7140ae81ff81aa 0xf8424e824b022e 0xc540ca81e507f2))) (q (q (w 0x128a0e2c06903f6 0x88614082890bd6 0x71624f81c50045 0x13c2518383017d) (w 0x5142c9805906ba 0x16608a81e50606 0x13fc05fc24d03ad 0x354107820d07a2)) (q (w 0xa341e58213043e 0xbe408b817b003e 0xf040ae8059093a 0x113c1fc83e10b2e) (w 0xc5403f81950096 0x71427d849f0046 0x6541fc80fc8047 0x127c01181c500b3)))) (q (q (q (w 0x6c412982c48047 0xec42118435060e 0x541d240fd874a 0xb8c0478423000e) (w 0x6c4129804f058a 0xf2408a830304c2 0x108413d81e7032a 0x1a4150823b0326)) (q (w 0x1c14281a4802b 0xb8c172808f036e 0x79c0ca83c9033e 0x8ec0c9842104f6) (w 0x6407e40078542 0x2140288101072e 0x5424e8117000e 0x10842cb827b03ce))) (q (q (w 0x64c22782a107c2 0x28c054807f032a 0x128c24f80690476 0x129418a8023015a) (w 0x6614180fe802b 0xdbc011c15d062d 0x4d40bf81e5093a 0x129403f801909ae)) (q (w 0xf3420381688033 0x138c20e8309086a 0x1a427081cd0742 0x3f60168315007a) (w 0x110407e808709ad 0x5400c807f089e 0x5fa00cc0190246 0x25424e836f0046))))))) (q (q (q (q (q (q (w 0x45c0118146810f 0x21c24f402386de 0x83405f83d0810f 0x84c10e821f041e) (w 0x51c0bd815d003e 0x25424e836f022e 0x127408b81fe817f 0x12340ae83d301fb)) (q (w 0xf8402983c105fa 0x13fc0ca804b07f2 0x136c00c8315017e 0x16427d4019810e) (w 0x6604384db0032 0x404069810d05e1 0x45c015819507c2 0x8a404a8091093a))) (q (q (w 0x38a029c07f005a 0x4bc09f4059819a 0x16400f808f009e 0x14c0ca83c9019a) (w 0x6400a849f00d2 0x12ac11284a0810f 0x1a40298087093a 0x1fc05684a3093e)) (q (w 0x14e2528019002a 0x5403f802d040d 0x61420a40158032 0x36c049847b093a) (w 0x2a403f8163076a 0x21e00a80530032 0x7c00781e10419 0x6541f084ab072e)))) (q (q (q (w 0x11ec116849d022e 0x54043849f016e 0x6403f8241013e 0x77408a400f80a6) (w 0x5600f802b093a 0xf200cc21902f5 0xa2414e405380ba 0x1442fa8112810f)) (q (w 0xac0c0817d028e 0x127401582f88127 0x163a05bc4a1012a 0x3342b9804d0092) (w 0x7c2874047808e 0x12740ed82f902f6 0x12600780b7008e 0x57c0de80730971))) (q (q (w 0x137417c836f003e 0x76c023849d0092 0x138a023c00f016e 0xb34165820304ee) (w 0x14c1554049855e 0xf2029c4d70092 0xe42039c49900be 0x114427783c107e6)) (q (w 0xb34165820300e6 0x14c29b800f055e 0xaa2029c00f008e 0x13c02e80cd009a) (w 0xbe40fe803d093a 0x11c26b80150092 0x51a01ec053001e 0x25424e8049822e))))) (q (q (q (q (w 0xf601e8053002a 0x1282026c34100ed 0x8a417a403d807a 0xf601e8053801e) (w 0x14dc2d3856d0bd9 0x3c023803d03b6 0x11e03f8207007b 0x94c31e40738742)) (q (w 0x1de174846106e6 0x5406981170201 0x45419d833d093a 0xe3c1a180770606) (w 0xba40ca846b07c2 0x12bc0b0837304ee 0x128401e80ad0946 0xb341fe8073093e))) (q (q (w 0xf4023807f0482 0xb341494015801e 0x14a023c241007b 0xe426e4015802a) (w 0x135c00c84dc80a7 0x1de0fb82f880e7 0x45424e802300e5 0x1fc1038015045e)) (q (w 0x32c0b383168047 0xf5c0634073850e 0xa1c013865d0026 0x11941534013828e) (w 0x7940f1819700ba 0x9e0c9841b0816 0x1cc0ea824d0585 0xf2c10f801f023e)))) (q (q (q (w 0x840f9805305f2 0x10a4251829709ba 0x65408b836f0096 0x12740118279001e) (w 0x14e00a822f022a 0xb0c0cb823704b9 0xf2c109821f041e 0x10a40c780390512)) (q (w 0x2de0c9841b0096 0x7c05b81ff0a09 0xd040a3815d02be 0x127408b836f00a6) (w 0x3c14b8315022a 0x9e40ca83e10946 0x8e00a822f0046 0x8a029c0510be9))) (q (q (w 0x1272011c07f040e 0x2e400f862700b2 0x7cc26b807f03de 0x5426b84dd0432) (w 0xa6a02cc00f0046 0x17415482bd0472 0x2de10481e5055e 0x3c205cc02b05e5)) (q (w 0xcfc1f380d5022e 0x2e603f80b909da 0x7bc05c82d30525 0x45c194836e8173) (w 0x65427683e101aa 0x127405c84a3010e 0x540078315012a 0x16602c80230746)))))) (q (q (q (q (q (w 0x1641df807f00ed 0xaf202cc07f040e 0x12ca03bc08900ba 0x164c24e80730526) (w 0xfc40ca83c10306 0x13c10482af0096 0x37c251828900ee 0xabc05b802680e7)) (q (w 0x45c00940278412 0x9c24e819507c2 0x37c251828900e6 0x1640078015062a) (w 0x25407e40138046 0xfc41f083c102ba 0x141426e804b032a 0x81c00a83150026))) (q (q (w 0xc84044401380fe 0x189c17c402383fa 0xe84009402780fe 0xac1a084ee80b3) (w 0x25424e80270092 0x189c0da402780b2 0xac1fb80ce8093 0x1fc02481b50106)) (q (w 0xc7a024c19507c2 0x127402480c3053e 0x9c00a822f022a 0x3c0098027008e) (w 0x90c14a402780fe 0x9e418081c70352 0xbfc24b4047859a 0x6541f080210682)))) (q (q (q (w 0x8b405a80468043 0x1641b782030042 0x45424e800f0026 0x8600a8027045e) (w 0x125a023c09f008d 0x8b41358493068a 0x5d405380470426 0x12c225822f0742)) (q (w 0x8bc0108115093a 0x9c0078013002a 0x80c025818a8043 0x574335828c804f) (w 0xf0408b849f0682 0x2541f883e1093a 0x5418a804b032a 0xf40ba401580b2))) (q (q (w 0x4c0078021002a 0xaac1848456801f 0x224011805d086a 0x56007801c8027) (w 0x8ec12a819d01e9 0x5600a84a68043 0x184c1ab80ef04d9 0x52011c3270306)) (q (w 0x8c254403d8742 0x10141b880fa808f 0xb541a183470736 0x126430984a30176) (w 0x126255800d0952 0x166025844b0045 0x128a01ec03d095d 0x3429280bb080a))))) (q (q (q (q (w 0xe3c0f680ed0952 0x25c13b846108d6 0x127c0b083730096 0x3601e800f002a) (w 0xdba039c0690949 0x13c12840778046 0xbd204ac089010f 0x58410840b5861e)) (q (w 0x1ce039849e816f 0xf403980b7093d 0x2e600e8310816f 0x4611e80110a05) (w 0xbbc073834101b1 0x41ec83e5024a 0x25c00880510756 0x12840b08195074e))) (q (q (w 0x23402982c68003 0x18bc155801f055e 0xa5c196800103b6 0xfc4032805d02c2) (w 0x64c1dd804b08d6 0x605c84a3016a 0x5a008c23d0951 0x6541d380110b86)) (q (w 0x161c16680128023 0x4e14b807f047a 0x4a41d680e50181 0x4f409d85f50192) (w 0x44009804f00a2 0x25c14b8093093a 0x58403f844f0882 0xe440f682c08023)))) (q (q (q (w 0x6dc1428383071e 0x4cc11982e304de 0x7c317830f0492 0x106c14b838903fa) (w 0x21c025846b0326 0x417580110942 0x17402f80b90946 0x58405b800d001e)) (q (w 0xd8a000c03d093e 0x58404b83250416 0xf4006849f0002 0x10dc02880f48003) (w 0x106c2088269033a 0x12a2006c1930842 0x342524011801e 0x405684a30022))) (q (q (w 0x6fc18040138942 0x27c03f81ad045a 0x10b415781c9015a 0x108405684a30542) (w 0x4c03984a50326 0x4e00a8001001e 0x88a00bc069093d 0xa401282a30516)) (q (w 0x128c13d8205010a 0xa2c2124025815a 0x9414c825505c6 0x108420d82b9056e) (w 0x2b4251819d0326 0x72c202837a80a7 0x118412b8267046a 0x10cc0c984210096)))))))) (q (q (q (q (q (q (q (w 0x95202fc3ff08b6 0xb9c01284050532 0x106c208843300be 0x128c0ce81930842) (w 0xb9c012405f815a 0x128c0ce82d7039a 0x1418d4025815a 0xa2c131808f0446)) (q (w 0x624309400584ca 0xb62032c5250716 0x73c04280510336 0x108420880250546) (w 0x128c11f843b0326 0x17c1854069815a 0x64c2108411004a 0xe8427786350b8e))) (q (q (w 0x10ec05684a3064e 0x140344025847e 0x2b42518215039e 0xc9c1dd804b0896) (w 0x99c12b823f0876 0x9425081930842 0x4c00a8011002e 0x632002c00f0002)) (q (w 0x19426b828b02c2 0x1415c82b700a6 0x11ac230844b0946 0x5400b80250096) (w 0x405680110026 0x53c1f14005801e 0x12c235849f029a 0x422012c195074e)))) (q (q (q (w 0xadc032828b0386 0x29c25180250572 0x12c230844b0152 0xf419381fb015a) (w 0x440098017000a 0xa92002c4a50002 0xa0411980bd01e6 0x4e166827104e6)) (q (w 0x2f415282810075 0xb6410282130392 0x27c0ce8013010a 0x106c20880ad0946) (w 0x4425082cd0326 0x400a807f0482 0x1942cd4011800a 0x127c25584af02c2))) (q (q (w 0x8b405e83fd0502 0x4425483a1035a 0x11ac00a8241059a 0x1fc025844b08c2) (w 0x14000800f013e 0x1614781048003 0x1584104803903a5 0xabc01f400f8326)) (q (w 0x4e30e829c8023 0x18d4280821b015d 0x127200ac49709de 0x37424e40178192) (w 0xde07c8036804b 0x10c201cc1070939 0x43c24e403b81f2 0xfe2bd849c807b))))) (q (q (q (q (w 0x1272029c32b0939 0x18424e405f8c7e 0x19622a849c80c3 0x1272034c2fb0939) (w 0x3e4127407381a2 0x21e05684a280ff 0xaa2046c15f0931 0x2c4166806f00d6)) (q (w 0x142c1cf849080d7 0x23e16d848080df 0x12f2049c3410a19 0x132a053c4930156) (w 0x424d40a9803a 0x10840a4842c815f 0x110411f84590326 0x2ba05ac23b048e))) (q (q (w 0x6cc0fa403f807e 0x2e61d08352816f 0x13341a0805906dd 0x1da02cc0010986) (w 0x112c26e85030682 0xfc196801d0096 0x12641f5804680ef 0xfc402a809b06de)) (q (w 0x1dc01f804b0896 0x11e01f832d00b2 0x7c08b805501c1 0xcb402c8195008e) (w 0x16c40574047807e 0x12ba023c047013e 0xbdc0ad815d0092 0x112c08b836f0682)))) (q (q (q (w 0x7c0ec40498096 0x127c02484a680b3 0x12601f8047003a 0x45c05483270171) (w 0x1de025844b099a 0x29a054c09f0a81 0x27c054802f0c6e 0x40548076814f)) (q (w 0x2a60238049007e 0x121c05586370965 0x29c054802f00b2 0x1dc0ca83e1013e) (w 0xfc00080470092 0xb240f5807c8003 0xc1c1ae83810382 0xecc0a18435088e))) (q (q (w 0x112c1f08459051a 0x65411f815d07e2 0x11e08b836f0096 0x6541b783e10651) (w 0xadc31e4049822e 0xfc196804680ef 0x11e24f8001062a 0x8a41d1822b0521)) (q (w 0x1f60238001065a 0xf8400f802f0205 0x654061807904b6 0x8bc14f803f063e) (w 0xbe03e8001015e 0x128c1f0800b05f9 0x7ec13c831f032a 0x1f4117829f062a)))))) (q (q (q (q (q (w 0x2e0008221005e 0x1414017c0d50091 0x2c03cc4dd0093 0x403e8315007e) (w 0x2c008800e8017 0x127c0248001015e 0x1f40008315007e 0xac415f84028017)) (q (w 0x7a427f800506de 0x127c007802f035e 0x2c03e8315007e 0xfc03c80010442) (w 0x1603e8001062a 0x12bc25280630931 0x11c03f802c8017 0x3e0028001007e))) (q (q (w 0xfc24f802f0125 0x41d0800f062a 0x27c2bf4005800a 0x9da007c005015e) (w 0x2c10184e305c2 0x18dc007802d010e 0x2bc00d83a1013e 0x119a000c001000a)) (q (w 0x13842718117068a 0x16404c84148017 0xe84101800b014e 0x654225846b07c2) (w 0x401f801b0096 0x2bc002809f0c6e 0x1602f801c8003 0x4c005c0010941)))) (q (q (q (w 0x1625380af000a 0x1600280190015 0x16c00f811701c1 0x1600284a68017) (w 0x3e04b8023050d 0xe841018057050d 0x46057800500d6 0x14008805500a5)) (q (w 0x18140574011815e 0x6e424340138002 0x6600084d709be 0x3e12f83b9001d) (w 0x9a418d800901e9 0x1224246819d086e 0x103c196800f023a 0x10f40c984210836))) (q (q (w 0x684062400984be 0xc3405a85c703a2 0x427684e7060a 0x112007c25f087a) (w 0xc9c004800f0732 0x97c21e83b90002 0x14c00c84a900a6 0x12a2004c25f0772)) (q (w 0x3e0b284a1033a 0x4c2518009009e 0x1400881930836 0x2bc13a80af0002) (w 0x46059857e8013 0x2424f80010099 0xdc2154013800a 0xc9c04740198162))))) (q (q (q (q (w 0x92a00dc3f50772 0x6e004801b011a 0x4c00d83a100dd 0x2bc0088019093e) (w 0x4600080050012 0x16c2009c08d06dd 0x6600280af0166 0xee403780150045)) (q (w 0x4a00ac3a104be 0x16c0ca800b0136 0x127c00480af000a 0x1400a836e8017) (w 0x2424f83410002 0x4400c800b0946 0xddc1d080268003 0x600280af0002))) (q (q (w 0x16c2002c01d094d 0x60578001013e 0x2004c53f0559 0x1a4000400b8282) (w 0x4e16f84d28023 0x200ac16f0001 0x94000401982da 0x7603d80008037)) (q (w 0x2011c0750001 0x1c4000402582a2 0xb60a98000804f 0x2017c1550001) (w 0x4ac000403782b2 0x1160b88000807f 0x201dc03b0001 0xf400040478bca)))) (q (q (q (w 0x1263298000807b 0x2026c5470001 0x5dc000404f80c2 0x15e311800080a7) (w 0x202cc4430001 0xd4000405b80ca 0x17e0398000806b 0x2030c1570001)) (q (w 0x2c06b406381d2 0x607580008017 0xb2032c01702e5 0x120c019406982b6) (w 0x1434182800a8067 0x19c12f83ed0a16 0x89a005c1950792 0xe8402f406b8b22))) (q (q (w 0xe84002406f848a 0x133400984ce80e3 0x140416f84fe8027 0x7c159407389fa) (w 0x1be037800480eb 0xb203cc043030d 0x8c120406b80d6 0x46037801080f7)) (q (w 0x142a037c0310359 0x4c4262407d8332 0x1f4284407f899a 0x1f60398033086e) (w 0x10c0608017026d 0x17c00d802d002a 0xfc027802d01ee 0x7ec01a824500b6))))))) (q (q (q (q (q (w 0x7400840158036 0x10f404a80a48037 0x90403c84a304be 0xf41818245004e) (w 0x4402e80150036 0xabc13b84ae8023 0x56c1d0853f0552 0x7ec01a8005009a)) (q (w 0x11403280c0800b 0x2da00ac04d0032 0x49c039801300ea 0xfc01b805301a6) (w 0x1400880710932 0x5600a81fb006a 0x54056806f016d 0x77a002c011000a))) (q (q (w 0x5600280110a7e 0xeba00dc03f006d 0x126405d82b30052 0xa1c00b811b00b2) (w 0x64c1dd80670272 0x56c06980730066 0x64400682dc802f 0x144096827b042e)) (q (w 0x1f411d80850102 0x64c210841b010e 0x5c006c0730066 0xbc187806101a6) (w 0x124187806100fe 0x44002801500e2 0x222002c01b007e 0x64c1dd808b0006)))) (q (q (q (w 0x5600e80048007 0x5e00280250a75 0xc401380a10115 0x17400880b7003e) (w 0x5ac15d401d800a 0xc00580270932 0x5c00e8033001a 0x64c1dd801500e6)) (q (w 0x14069805d0026 0xc3c03680710022 0x6aa001c0050022 0x42c00f80310116) (w 0x64c1dd82870222 0xc002805d00d2 0x126c01381748017 0x1fa005c0050016))) (q (q (w 0xedc044400d8296 0x2c002805d001a 0x2e0088071002a 0x28c24c80270009) (w 0x1601f800b0936 0x14097825900d5 0xc008830f00e2 0x27401c80468007)) (q (w 0xfc01b800300aa 0xe1df80030a4e 0x1609080d3006d 0x2e12f83df0201) (w 0x104069803f0059 0xdbc0ad81730186 0x36001819507c2 0x32003c00709cd))))) (q (q (q (q (w 0x904006401185a2 0x8c423f835a8027 0x80200ac1f108a2 0x2f410980150056) (w 0xb8c13781970502 0x72418c8233013e 0x106c20882cd00ae 0x21c11f84590326)) (q (w 0x8bc19c801a802b 0x65c1098301038e 0x72404f841f0402 0x2c00281a2802f) (w 0x21400b811708a2 0x15c0c98411002a 0x90418c82cd0466 0x34008807b0746))) (q (q (w 0x66425540058006 0xb2008c087094a 0xc0c09080d3059e 0x6c400881bb0016) (w 0x12bc2528373022e 0x1410383a1010e 0x46250800d0006 0xac0428083000d)) (q (w 0x21c00180050022 0x22002c315001a 0x8c01582050392 0x21c25481f90122) (w 0x4c29f8318800f 0xc002800d000e 0x12a401084a4800f 0x106c208800f00a2)))) (q (q (q (w 0x1c04381930842 0x16250800d000a 0xea003c2070019 0xc64166805703b6) (w 0x1c00280030026 0x2e08b800a8013 0x140cb831302f1 0xdf2007c00d010e)) (q (w 0xc0c06083610242 0x4430d83228023 0x1340228019001e 0x129411d823f08b2) (w 0x21c00480070026 0x3e0098027001a 0x65c28b801f0015 0x46043822d02f2))) (q (q (w 0xad430980770721 0x4408b81a7092e 0x134069815b0232 0x112c01f8027006e) (w 0xf84025846b08c2 0xc2528087032a 0x1400383a10026 0x126c004800d001e)) (q (w 0x1e01f8558800b 0xac13f4005800a 0x45c24d82510002 0x600280350006) (w 0xc01a802b0015 0x126c002806301a6 0x380010482 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2531648 : (runProg 5 (evenMask 217) (s2531648,get4 s2531648 0) p2531648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h28 h32 h55 h56 h59 h60 h61 h67 h69 h76 h95 h96 h97 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u91 := (R (R (R Z3923 u12 12) u27 27) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s2531648 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z1982 u55 55),Z3639,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z725,Z2223,(R (R Z3895 u12 12) u76 76),Z725⟩,⟨(R Z1153 u55 55),(R Z2483 u111 111),Z4132,(R Z1153 u55 55)⟩,⟨(R u63 Z1573 63),(R u60 (R u28 Z3086 28) 60),(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨Z308,(R u56 Z2031 56),Z3739,Z308⟩,⟨Z779,(R Z2300 u61 61),(R (R Z3928 u12 12) u76 76),Z779⟩,⟨Z1235,(R (R Z2645 u119 119) u123 123),Z1235,Z1235⟩,⟨Z1766,(R u128 (R u127 Z3293 127) 128),Z1766,Z1766⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z2096,Z3803,(R u73 (R u65 Z434 65) 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2351,Z3963,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1447,(R (R Z2752 u119 119) u125 125),Z1447,Z1447⟩,⟨(R u98 Z1828 98),Z3424,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z622,Z2171,Z3858,Z622⟩,⟨(R (R Z1072 u69 69) u81 81),(R u63 Z2396 63),Z4060,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u32 Z1504 32),(R (R Z2938 u59 59) u61 61),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z1903 u69 69) u97 97),Z3543,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1997,Z3651,(R u1 Z102 1)⟩,⟨Z747,(R u60 Z2229 60),Z3906,Z747⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4153,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z3177,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩⟩,⟨⟨Z318,Z2042,Z3758,Z318⟩,⟨(R u32 Z787 32),(R (R Z2325 u111 111) u125 125),(R (R Z3934 u12 12) u76 76),(R u32 Z787 32)⟩,⟨(R u91 Z1265 91),(R u60 (R u56 Z2664 56) 60),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨Z1778,Z3319,Z1778,Z1778⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u73 Z2106 73),Z3823,(R u73 (R u65 Z449 65) 73)⟩,⟨(R u91 Z948 91),Z2357,Z3971,(R u91 Z948 91)⟩,⟨Z1464,(R u56 Z2767 56),Z1464,Z1464⟩,⟨Z1852,Z3467,Z1852,Z1852⟩⟩,⟨⟨Z634,Z2181,Z3868,Z634⟩,⟨(R u18 Z1081 18),(R u63 Z2402 63),Z4105,(R u18 Z1081 18)⟩,⟨(R u32 Z1515 32),(R (R Z2959 u123 123) u125 125),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u34 Z1916 34),Z3591,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z2010 u111 111) u119 119),Z3686,(R u1 Z205 1)⟩,⟨Z751,Z2250,Z3912,Z751⟩,⟨Z1182,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1182,Z1182⟩,⟨(R u98 Z1736 98),(R (R Z3200 u61 61) u64 64),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z336,Z2055,Z3771,Z336⟩,⟨Z807,Z2330,Z3940,Z807⟩,⟨(R u73 Z1280 73),(R (R Z2722 u55 55) u61 61),(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨(R (R Z1795 u67 67) u97 97),Z3327,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨Z530,(R u34 Z2122 34),Z3830,Z530⟩,⟨(R u82 Z1008 82),Z2364,Z3978,(R u82 Z1008 82)⟩,⟨Z1490,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1490,Z1490⟩,⟨Z1872,Z3496,Z1872,Z1872⟩⟩,⟨⟨(R u73 Z650 73),(R Z2195 u59 59),Z3879,(R u73 Z650 73)⟩,⟨(R u82 Z1103 82),(R Z2460 u64 64),Z4114,(R u82 Z1103 82)⟩,⟨Z1534,Z2965,Z1534,Z1534⟩,⟨(R u98 Z1936 98),Z3614,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u56 Z2019 56),Z3719,(R u1 Z213 1)⟩,⟨(R (R Z774 u95 95) u111 111),Z2281,(R (R Z3918 u12 12) u76 76),(R (R Z774 u95 95) u111 111)⟩,⟨(R u56 Z1192 56),(R (R Z2616 u55 55) u59 59),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z1751,(R u128 Z3216 128),Z1751,Z1751⟩⟩,⟨⟨Z383,Z2070,Z3786,Z383⟩,⟨(R (R Z829 u76 76) u96 96),Z2337,Z3952,(R (R Z829 u76 76) u96 96)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2745,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨(R u34 Z1810 34),Z3335,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R u91 (R u73 Z554 73) 91),(R u98 Z2151 98),Z3837,(R u91 (R u73 Z554 73) 91)⟩,⟨(R Z1046 u17 17),(R u63 Z2388 63),Z4054,(R Z1046 u17 17)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2912,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z1886,Z3521,Z1886,Z1886⟩⟩,⟨⟨(R u73 Z657 73),(R (R Z2217 u111 111) u123 123),Z3883,(R u73 Z657 73)⟩,⟨Z1129,(R u128 Z2478 128),Z4123,Z1129⟩,⟨(R u63 (R u32 Z1557 32) 63),(R u60 Z2977 60),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u98 Z1948 98),Z3619,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1983 u55 55),Z3641,(R u1 Z99 1)⟩,⟨Z726,Z2224,Z3896,Z726⟩,⟨(R Z1154 u55 55),Z2488,Z4135,(R Z1154 u55 55)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R u60 (R u28 Z3087 28) 60),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩⟩,⟨⟨Z314,Z2033,Z3742,Z314⟩,⟨(R u32 Z780 32),(R Z2302 u61 61),(R (R Z3929 u12 12) u76 76),(R u32 Z780 32)⟩,⟨(R (R (R (R Z1256 u9 9) u17 17) u26 26) u27 27),(R (R Z2646 u119 119) u123 123),(R (R (R (R Z1256 u9 9) u17 17) u26 26) u27 27),(R (R (R (R Z1256 u9 9) u17 17) u26 26) u27 27)⟩,⟨(R Z1768 u33 33),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),(R Z1768 u33 33),(R Z1768 u33 33)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u73 Z2097 73),Z3806,(R u73 (R u65 Z443 65) 73)⟩,⟨Z917,Z2354,Z3965,Z917⟩,⟨Z1452,Z2753,Z1452,Z1452⟩,⟨(R u98 Z1829 98),Z3460,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z628,Z2172,Z3860,Z628⟩,⟨(R (R Z1074 u69 69) u81 81),(R u63 Z2398 63),Z4064,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1509,Z2946,Z1509,Z1509⟩,⟨Z1905,Z3553,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2005 u111 111) u119 119),Z3670,(R u1 Z103 1)⟩,⟨Z748,(R u60 Z2231 60),Z3907,Z748⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4157,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R u32 Z1630 32) u64 64),Z3194,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩⟩,⟨⟨Z320,Z2044,Z3762,Z320⟩,⟨(R u32 Z791 32),(R (R Z2326 u111 111) u125 125),(R (R Z3935 u12 12) u76 76),(R u32 Z791 32)⟩,⟨(R u91 (R u73 Z1273 73) 91),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u91 (R u73 Z1273 73) 91),(R u91 (R u73 Z1273 73) 91)⟩,⟨Z1780,Z3321,Z1780,Z1780⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u73 Z2109 73),Z3826,(R u73 (R u65 Z450 65) 73)⟩,⟨(R u91 Z952 91),Z2358,Z3972,(R u91 Z952 91)⟩,⟨(R Z1469 u61 61),(R u56 Z2768 56),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z1854,Z3488,Z1854,Z1854⟩⟩,⟨⟨(R u73 Z645 73),Z2185,Z3873,(R u73 Z645 73)⟩,⟨(R u18 Z1083 18),Z2435,Z4108,(R u18 Z1083 18)⟩,⟨(R u32 Z1516 32),(R (R Z2960 u123 123) u125 125),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u34 Z1917 34),Z3594,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z2011,Z3688,(R u1 Z206 1)⟩,⟨Z752,Z2254,Z3913,Z752⟩,⟨(R u32 Z1184 32),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u98 Z1739 98),(R (R Z3201 u61 61) u64 64),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z346,Z2064,Z3773,Z346⟩,⟨Z812,Z2331,Z3945,Z812⟩,⟨(R u82 Z1323 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z1796 u67 67) u97 97),Z3328,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨(R (R (R Z536 u9 9) u12 12) u27 27),(R u34 Z2134 34),Z3831,(R (R (R Z536 u9 9) u12 12) u27 27)⟩,⟨Z1023,Z2365,Z3980,Z1023⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z1875 u33 33),Z3498,(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩,⟨⟨(R u73 Z651 73),(R Z2196 u59 59),Z3880,(R u73 Z651 73)⟩,⟨(R u82 Z1107 82),Z2472,Z4115,(R u82 Z1107 82)⟩,⟨Z1535,(R u60 Z2966 60),Z1535,Z1535⟩,⟨(R u98 Z1937 98),Z3615,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨Z288,(R u56 Z2021 56),Z3722,Z288⟩,⟨(R (R Z775 u95 95) u111 111),Z2285,(R (R Z3919 u12 12) u76 76),(R (R Z775 u95 95) u111 111)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2619 u55 55) u59 59),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1754,(R Z3228 u125 125),Z1754,Z1754⟩⟩,⟨⟨Z388,Z2076,Z3787,Z388⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50),Z2339,Z3955,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨(R u34 Z1811 34),Z3337,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R u91 Z557 91),(R u98 Z2154 98),Z3847,(R u91 Z557 91)⟩,⟨Z1058,(R u63 Z2390 63),Z4055,Z1058⟩,⟨Z1500,(R (R Z2933 u59 59) u61 61),Z1500,Z1500⟩,⟨Z1892,Z3524,Z1892,Z1892⟩⟩,⟨⟨(R u73 Z663 73),(R (R Z2219 u111 111) u123 123),Z3884,(R u73 Z663 73)⟩,⟨Z1130,Z2479,Z4124,Z1130⟩,⟨(R u63 (R u32 Z1562 32) 63),(R (R Z2990 u26 26) u50 50),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z1958,Z3632,Z1958,Z1958⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1984 u55 55),Z3642,(R u1 Z100 1)⟩,⟨Z729,(R u60 Z2226 60),Z3897,Z729⟩,⟨(R Z1155 u55 55),Z2499,Z4136,(R Z1155 u55 55)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R u60 (R u28 Z3091 28) 60),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩⟩,⟨⟨Z315,Z2039,Z3745,Z315⟩,⟨Z781,(R (R Z2323 u111 111) u125 125),(R (R Z3930 u12 12) u76 76),Z781⟩,⟨(R (R (R (R Z1259 u9 9) u17 17) u26 26) u27 27),Z2647,(R (R (R (R Z1259 u9 9) u17 17) u26 26) u27 27),(R (R (R (R Z1259 u9 9) u17 17) u26 26) u27 27)⟩,⟨(R Z1769 u33 33),Z3317,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z2102,Z3813,(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),Z2355,Z3969,(R (R (R Z938 u17 17) u20 20) u27 27)⟩,⟨Z1453,(R u56 Z2755 56),Z1453,Z1453⟩,⟨(R u98 Z1836 98),Z3462,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z632,Z2174,Z3861,Z632⟩,⟨Z1076,(R u63 Z2399 63),Z4103,Z1076⟩,⟨Z1510,Z2947,Z1510,Z1510⟩,⟨(R u34 Z1906 34),Z3559,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2008 u111 111) u119 119),Z3680,(R u1 Z104 1)⟩,⟨Z749,(R u60 Z2235 60),Z3908,Z749⟩,⟨(R (R Z1180 u95 95) u119 119),Z2525,Z4161,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3198 u61 61) u64 64),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z334,Z2046,Z3763,Z334⟩,⟨(R u32 Z793 32),(R (R Z2328 u111 111) u125 125),(R (R Z3937 u12 12) u76 76),(R u32 Z793 32)⟩,⟨(R u91 Z1274 91),Z2700,(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨Z1789,Z3323,Z1789,Z1789⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z2117,Z3828,(R u73 (R u65 Z452 65) 73)⟩,⟨(R u91 Z961 91),Z2359,Z3975,(R u91 Z961 91)⟩,⟨(R Z1470 u61 61),(R Z2778 u50 50),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z1866,Z3491,Z1866,Z1866⟩⟩,⟨⟨Z647,(R Z2191 u59 59),Z3874,Z647⟩,⟨(R u18 Z1089 18),(R Z2458 u64 64),Z4109,(R u18 Z1089 18)⟩,⟨Z1532,(R (R Z2961 u123 123) u125 125),Z1532,Z1532⟩,⟨(R u34 Z1922 34),Z3596,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u56 Z2014 56),Z3691,(R u1 Z207 1)⟩,⟨Z755,(R (R Z2273 u76 76) u124 124),Z3915,Z755⟩,⟨(R u32 Z1190 32),Z2594,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z3214 128),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2065,Z3774,(R (R Z347 u67 67) u69 69)⟩,⟨Z818,Z2333,Z3949,Z818⟩,⟨(R u82 Z1332 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u34 Z1800 34),Z3331,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R u91 (R u73 Z550 73) 91),(R u98 Z2145 98),Z3833,(R u91 (R u73 Z550 73) 91)⟩,⟨Z1038,Z2371,Z4023,Z1038⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z1880,Z3500,Z1880,Z1880⟩⟩,⟨⟨Z654,Z2198,Z3881,Z654⟩,⟨(R u82 Z1109 82),(R u128 Z2473 128),Z4118,(R u82 Z1109 82)⟩,⟨Z1536,(R u60 Z2968 60),Z1536,Z1536⟩,⟨(R u98 Z1942 98),Z3617,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u56 Z2025 56),Z3733,(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2297 u61 61),(R (R Z3922 u12 12) u76 76),(R (R Z776 u95 95) u111 111)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2641 u119 119) u123 123),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1763,(R u63 Z3246 63),Z1763,Z1763⟩⟩,⟨⟨Z401,(R (R Z2089 u9 9) u33 33),Z3789,Z401⟩,⟨(R u82 Z907 82),Z2341,Z3956,(R u82 Z907 82)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R Z2748 u119 119) u125 125),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z3339,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z618,(R u98 Z2160 98),Z3848,Z618⟩,⟨Z1064,(R u63 Z2392 63),Z4056,Z1064⟩,⟨(R u32 Z1502 32),(R (R Z2934 u59 59) u61 61),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z1900 u69 69) u97 97),Z3536,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩,⟨⟨Z719,(R (R Z2221 u111 111) u123 123),Z3885,Z719⟩,⟨Z1132,(R u128 Z2480 128),Z4127,Z1132⟩,⟨(R u63 (R u32 Z1563 32) 63),Z2997,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z1965,Z3633,Z1965,Z1965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1985,Z3644,(R u1 Z101 1)⟩,⟨Z735,Z2228,Z3902,Z735⟩,⟨Z1167,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4138,Z1167⟩,⟨(R u32 Z1620 32),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨Z317,Z2041,Z3756,Z317⟩,⟨(R u32 Z785 32),(R Z2324 u111 111),(R (R Z3931 u12 12) u76 76),(R u32 Z785 32)⟩,⟨(R u91 (R u73 Z1264 73) 91),(R u60 (R u56 Z2652 56) 60),(R u91 (R u73 Z1264 73) 91),(R u91 (R u73 Z1264 73) 91)⟩,⟨Z1777,Z3318,Z1777,Z1777⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u73 Z2103 73),Z3817,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R (R Z941 u17 17) u20 20) u27 27),Z2356,Z3970,(R (R (R Z941 u17 17) u20 20) u27 27)⟩,⟨Z1455,(R u56 Z2756 56),Z1455,Z1455⟩,⟨(R u98 Z1839 98),Z3465,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z633,Z2175,Z3866,Z633⟩,⟨(R u18 Z1077 18),(R u63 Z2401 63),Z4104,(R u18 Z1077 18)⟩,⟨(R u32 Z1514 32),Z2958,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u34 Z1910 34),Z3589,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R Z2009 u111 111) u119 119),Z3684,(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨Z750,(R u60 Z2240 60),Z3909,Z750⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),(R (R Z3199 u61 61) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z335,Z2052,Z3765,Z335⟩,⟨(R u32 Z797 32),Z2329,(R (R Z3939 u12 12) u76 76),(R u32 Z797 32)⟩,⟨(R u91 (R u73 Z1277 73) 91),(R (R Z2721 u55 55) u61 61),(R u91 (R u73 Z1277 73) 91),(R u91 (R u73 Z1277 73) 91)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3325,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨Z512,(R u34 Z2119 34),Z3829,Z512⟩,⟨(R u82 Z1000 82),Z2362,Z3976,(R u82 Z1000 82)⟩,⟨(R Z1471 u61 61),(R (R Z2805 u114 114) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z1867,Z3495,Z1867,Z1867⟩⟩,⟨⟨Z648,(R Z2193 u59 59),Z3875,Z648⟩,⟨(R u18 Z1094 18),(R Z2459 u64 64),Z4113,(R u18 Z1094 18)⟩,⟨Z1533,(R (R Z2964 u123 123) u125 125),Z1533,Z1533⟩,⟨(R u98 Z1932 98),Z3613,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u56 Z2017 56),Z3706,(R u1 Z211 1)⟩,⟨(R (R Z773 u95 95) u111 111),Z2276,Z3917,(R (R Z773 u95 95) u111 111)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2615 u55 55) u59 59),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1746,(R u128 Z3215 128),Z1746,Z1746⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2067,Z3784,(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z826 u76 76) u96 96),Z2335,Z3950,(R (R Z826 u76 76) u96 96)⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),Z2736,(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R (R u91 Z1388 91) u92 92) u95 95)⟩,⟨(R u34 Z1801 34),Z3333,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u73 Z551 73),(R u98 Z2148 98),Z3835,(R u73 Z551 73)⟩,⟨(R Z1044 u17 17),(R u63 Z2385 63),Z4053,(R Z1044 u17 17)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z1881,Z3505,Z1881,Z1881⟩⟩,⟨⟨(R u73 Z656 73),Z2200,Z3882,(R u73 Z656 73)⟩,⟨(R u82 Z1120 82),(R u128 Z2477 128),Z4119,(R u82 Z1120 82)⟩,⟨(R Z1552 u96 96),Z2971,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u98 Z1943 98),Z3618,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨Z300,(R u56 Z2028 56),Z3735,Z300⟩,⟨Z777,(R Z2299 u61 61),(R (R Z3924 u12 12) u76 76),Z777⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2642 u119 119) u123 123),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1764,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1764,Z1764⟩⟩,⟨⟨Z403,(R u73 Z2094 73),Z3801,Z403⟩,⟨(R u82 Z910 82),Z2343,Z3960,(R u82 Z910 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2750 u119 119) u125 125),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R u98 Z1827 98),Z3341,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z621,Z2170,Z3854,Z621⟩,⟨(R (R Z1070 u69 69) u81 81),(R u63 Z2394 63),Z4059,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u32 Z1503 32),(R (R Z2935 u59 59) u61 61),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z1901 u69 69) u97 97),Z3540,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩,⟨⟨Z724,(R (R Z2222 u111 111) u123 123),Z3886,Z724⟩,⟨(R Z1151 u55 55),(R u128 Z2481 128),Z4128,(R Z1151 u55 55)⟩,⟨(R u63 Z1569 63),(R (R Z3017 u114 114) u124 124),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z1979 u55 55),Z3635,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2531648 ok2531648)
