import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131951999451166) (lf 90119) (lf 90119)) (lf 11879686315) (lf 7583965201) (lf 8121131123)) (node (node (lf 113811198828687) (lf 117661569302606) (lf 113811198828687) (lf 113811198828687)) (lf 1499191) (lf 12617996333166656798742) (lf 3522847)) (node (lf 85231410240267290920763402) (lf 4094107697) (lf 778271) (lf 3408215)) (node (lf 811043) (lf 58829174300683) (lf 1117020816129196200) (lf 3391869))) (node (node (node (lf 4764917767) (lf 15704342563) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 63228026216531) (lf 66528305946681)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 828762948696850582) (lf 5973401625) (lf 3162419)) (node (lf 1286173) (lf 1745101) (lf 1859683) (lf 3490145)) (node (lf 10847144904496058220550) (lf 1053955576194228362) (lf 129207784521898) (lf 11678122000))) (node (node (node (lf 2885902347) (lf 16107552880) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 133605361344659) (lf 208914994790460)) (node (lf 17044108140563) (lf 136351858475176) (lf 51133398212635) (lf 3375425)) (node (lf 10551960966121102983182) (lf 118210990497927) (lf 1612345848116297798) (lf 3359083)) (node (lf 3825606697) (lf 15906611405) (lf 62129722695761) (lf 548888))) (node (node (node (lf 17043571204103) (lf 117660227125306) (lf 17043571204103) (lf 17043571204103)) (lf 1482805) (lf 14832804051) (lf 3547567)) (node (lf 118209782145159) (lf 4094124061) (lf 6241869853) (lf 3424585)) (node (lf 2214846481) (lf 7047159881) (lf 66527500755017) (lf 3506547)) (node (lf 10994736873683535806474) (lf 114363102478534) (lf 64329148555347) (lf 113260167282716)))) (node (node (node (node (lf 1335431) (lf 1425571) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 132505178595529) (lf 7852679221)) (node (node (lf 114909770817677) (lf 128656685744206) (lf 114909770817677) (lf 114909770817677)) (lf 1396146674501828646) (lf 119311441649815) (lf 3260709)) (node (lf 102814874558611) (lf 175925887434784) (lf 6376054863) (lf 3539287)) (node (lf 1859747) (lf 99740291233316286277107722) (lf 58830516477995) (lf 3539325))) (node (node (node (lf 10134610055) (lf 16241680498) (lf 10134610055) (lf 10134610055)) (lf 3288670225) (lf 102157552558725185994768402) (lf 1693419988130136120)) (node (node (lf 12013707411) (lf 16643981413) (lf 12013707411) (lf 12013707411)) (lf 3825655833) (lf 5973385241) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 56630151028807) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 127005875364007) (lf 6241755211) (lf 7315742797) (lf 119856431841296))) (node (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (lf 63225610002451) (lf 1089990970819895442) (lf 3162371)) (node (lf 47832447000599) (lf 32439015923739) (lf 12765570287405265141786) (lf 3506497)) (node (lf 10805829783) (lf 127007486173319) (lf 128108608643271) (lf 3309933)) (node (lf 11879653543) (lf 44535523139655) (lf 1657386792527921232) (lf 827416))) (node (node (node (lf 43432789794823) (lf 128655343566906) (lf 43432789794823) (lf 43432789794823)) (lf 4094107701) (lf 16443449557) (lf 3277077)) (node (lf 31338296188951) (lf 4094124061) (lf 761933) (lf 3342667)) (node (lf 270365) (lf 14564270279) (lf 108807456308923179341512744) (lf 3342709)) (node (lf 129205167055019) (lf 113813011087502) (lf 1666395641519816786) (lf 10603487262)))) (node (node (node (node (lf 89070240874630) (lf 12483584058) (lf 89070240874630) (lf 89070240874630)) (lf 15906349229) (lf 132505178546321) (lf 136905641320661)) (node (node (lf 7674638256168252850312) (lf 119861129461846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416639155) (lf 118761685926038) (lf 3260711)) (node (lf 120409073885339) (lf 614467) (lf 6241853521) (lf 3440987)) (node (lf 1417385) (lf 129207314784459) (lf 1630361895557480490) (lf 3441023))) (node (node (node (lf 13355901063) (lf 12483674170) (lf 13355901063) (lf 13355901063)) (lf 132503030849709) (lf 133605092925651) (lf 136905574121688)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 3825639449) (lf 66526426767385) (lf 3522871)) (node (lf 8117414157133615939724) (lf 47834057990151) (lf 133056612294818) (lf 3424615)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 110016382146554406048989228) (lf 136349106503696))) (node (node (node (lf 13624270987) (lf 12214640694) (lf 13624270987) (lf 13624270987)) (lf 92487031319405306755432466) (lf 7852433491) (lf 3260675)) (node (lf 30238650327047) (lf 1414162721943142426) (lf 990912328639266970) (lf 3195205)) (node (lf 720663361889681550) (lf 1035945575462789254) (lf 127558852821190) (lf 3441009)) (node (lf 12416589993) (lf 12322848423588720623686) (lf 132507057856721) (lf 16241279000))) (node (node (node (lf 113809185431687) (lf 13825065027) (lf 113809185431687) (lf 113809185431687)) (lf 7852236853) (lf 9003002018649834406036) (lf 3522841)) (node (lf 32437673631771) (lf 103916332548268) (lf 121510733389981) (lf 3457359)) (node (lf 270353) (lf 15638077641) (lf 132506789404873) (lf 3424633)) (node (lf 8633913990596238000266) (lf 5436465225) (lf 134706483716307) (lf 102265185058846)))) (node (node (node (node (lf 1543626759) (lf 14630469667) (lf 1543626759) (lf 1543626759)) (lf 11879702695) (lf 1728595) (lf 134706416484532)) (node (node (lf 3422724115) (lf 126458467762266) (lf 3422724115) (lf 3422724115)) (lf 12416639127) (lf 5973401685) (lf 3244331)) (node (lf 120409073868947) (lf 630857) (lf 1585318752055656480) (lf 3375457)) (node (lf 1368103) (lf 120410416439435) (lf 129758144512202) (lf 9663873040))) (node (node (node (lf 1138699) (lf 14631157850) (lf 1138699) (lf 1138699)) (lf 132503030800529) (lf 133604958691475) (lf 136904768684216)) (node (lf 10182981059645553156114) (lf 94300641405253634983526424) (lf 119311374647496) (lf 3440955)) (node (lf 18144022454295) (lf 118211393167559) (lf 958565) (lf 3178857)) (node (lf 3288670247) (lf 15906480331) (lf 132507057627309) (lf 1335320))) (node (node (node (lf 918828891648401546) (lf 133053121708086) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213631667) (lf 7852499029) (lf 3350935)) (node (lf 118208171532435) (lf 102816351084699) (lf 1810525) (lf 3342661)) (node (lf 2214846493) (lf 7047028807) (lf 1908841) (lf 3539313)) (node (lf 1400875) (lf 12322848423038629232654) (lf 132506990543024) (lf 11678220316))) (node (node (node (lf 113810124955787) (lf 15435874371) (lf 113810124955787) (lf 113810124955787)) (lf 12416622741) (lf 48934106488855) (lf 3359007)) (node (lf 50029859659795) (lf 1499311) (lf 121510263619740) (lf 3162451)) (node (lf 1335331) (lf 50033081294923) (lf 136905372803273) (lf 3539321)) (node (lf 4094042157) (lf 7583965261) (lf 134156727894194) (lf 119857371365406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051511095326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 101553901283135817486237712) (lf 66528306159701)) (node (node (lf 6420178585566483398790) (lf 119860592590926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 31339772796967) (lf 12617996332616565440534) (lf 3178789)) (node (lf 85232590831888008332066826) (lf 4094042145) (lf 6376087639) (lf 3424599)) (node (lf 1368227) (lf 58829979607051) (lf 1117024664621220008) (lf 3416479))) (node (node (node (lf 10134560903) (lf 15704809578) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 50033618214931) (lf 66527500640313)) (node (node (lf 5570453523) (lf 15704342629) (lf 5570453523) (lf 5570453523)) (lf 1515577) (lf 66526426882121) (lf 3277107)) (node (lf 33537319477275) (lf 14228750536) (lf 63229100089443) (lf 3514795)) (node (lf 127005338443943) (lf 1053962173263995018) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 16241770610) (lf 5033385995) (lf 5033385995)) (lf 63225878454323) (lf 1089990970954121427) (lf 208914994659388)) (node (lf 17044108140551) (lf 33539064487979) (lf 12765570287955625001034) (lf 3408193)) (node (lf 10551960966121102950414) (lf 127007083520135) (lf 1612345848116297766) (lf 3391851)) (node (lf 3288670217) (lf 14832738445) (lf 62129722695729) (lf 13825064984))) (node (node (node (lf 43431850270727) (lf 119859250413626) (lf 43431850270727) (lf 43431850270727)) (lf 3825639475) (lf 16443416787) (lf 3383707)) (node (lf 819742003734659206) (lf 499771) (lf 6241869853) (lf 3162443)) (node (lf 270367) (lf 7047028745) (lf 66527500754985) (lf 3539315)) (node (lf 129204361732267) (lf 936862535504150670) (lf 64329148555315) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 12214255651) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 114912858284177) (lf 8121131093)) (node (node (lf 7674566190327676371080) (lf 131955220676686) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146674501828630) (lf 118211661586583) (lf 3309861)) (node (lf 120407060603027) (lf 175925887369248) (lf 6376054815) (lf 3211609)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 1630362445917470794) (lf 3359103))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 7583703081) (lf 102158438002440724053245970) (lf 1693419987324829752)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 8120639543) (lf 8120901705) (lf 3408183)) (node (lf 6936696433977169445004) (lf 43435608825863) (lf 133606435250403) (lf 3342691)) (node (lf 127005338427527) (lf 6241787981) (lf 7315742765) (lf 9664503824))) (node (node (node (lf 13624254603) (lf 113261912113206) (lf 13624254603) (lf 13624254603)) (lf 63225878437907) (lf 1744981) (lf 3187075)) (node (lf 30238650327059) (lf 1414163272303001642) (lf 121510733373595) (lf 3522881)) (node (lf 10805829775) (lf 127008023044231) (lf 128108608643239) (lf 3285391)) (node (lf 12416524455) (lf 44535523139599) (lf 1657386792527921200) (lf 15435874328))) (node (node (node (lf 9961593089371192508422) (lf 131953878499386) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3825639445) (lf 14564368533) (lf 3211543)) (node (lf 84628054252200188107210772) (lf 499765) (lf 6241755165) (lf 3375437)) (node (lf 2214797329) (lf 15638012103) (lf 108807751456828358694338600) (lf 3252619)) (node (lf 129204361715851) (lf 1712209) (lf 1666395641519816754) (lf 10940039198)))) (node (node (node (node (lf 1105927) (lf 548899) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 1080978823360118984) (lf 136905641320629)) (node (node (lf 7674638256168252833928) (lf 14362124374) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107957927) (lf 118761685827734) (lf 3309863)) (node (lf 120407194820755) (lf 680003) (lf 6241787937) (lf 3473755)) (node (lf 1482921) (lf 120410282221707) (lf 130307900334283) (lf 3473791))) (node (node (node (lf 13356032135) (lf 1425475) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 118211795902611) (lf 136905574121656)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 8120639541) (lf 103972048106303450790821912) (lf 3211577)) (node (lf 8117414155484147122316) (lf 56630151012359) (lf 827491) (lf 3457383)) (node (lf 8486322021408760414342) (lf 100344827939109294114947084) (lf 132507057873101) (lf 10469212184))) (node (node (node (lf 11476885643) (lf 126456051843126) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 6241853525) (lf 3285391)) (node (lf 47830836371463) (lf 12550824107) (lf 120960977617050) (lf 3227973)) (node (lf 1318945) (lf 1646665) (lf 127558852821158) (lf 3457393)) (node (lf 15637815465) (lf 100948774286038799349235726) (lf 132507057660081) (lf 16643981336))) (node (node (node (lf 113810124972175) (lf 14362001475) (lf 113810124972175) (lf 113810124972175)) (lf 12416622771) (lf 1761367) (lf 3244315)) (node (lf 50029859676187) (lf 1532087) (lf 121510666338508) (lf 3490127)) (node (lf 88521357631633) (lf 15638143177) (lf 132506789404841) (lf 3449251)) (node (lf 3288703019) (lf 7583965263) (lf 134706483716275) (lf 10603749406)))) (node (node (node (node (lf 2617368583) (lf 14631067738) (lf 2617368583) (lf 2617368583)) (lf 11879702671) (lf 50033618231379) (lf 136355885252788)) (node (node (lf 3422740499) (lf 128657491050586) (lf 3422740499) (lf 3422740499)) (lf 101717107859607) (lf 66526426882133) (lf 3309867)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 1585318752055590944) (lf 3408225)) (node (lf 56628540153895) (lf 129206509461643) (lf 129758144512170) (lf 86871082516496))) (node (node (node (lf 1812062219) (lf 1425509) (lf 1812062219) (lf 1812062219)) (lf 797232803100295312) (lf 133605361377491) (lf 7852630109)) (node (lf 117110136348821) (lf 136901614297269) (lf 136354006204616) (lf 3506491)) (node (lf 18144022421519) (lf 127007486189767) (lf 1892455) (lf 3211625)) (node (lf 3825541159) (lf 13758980237) (lf 130307833036972) (lf 1425432))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602945163411) (lf 6241820693) (lf 3449251)) (node (lf 118209782145171) (lf 1548349) (lf 6241869909) (lf 3162439)) (node (lf 2214846489) (lf 5973352521) (lf 66528037642343) (lf 3359091)) (node (lf 58827831877675) (lf 114912858300615) (lf 132506722107568) (lf 100066027552796))) (node (node (node (lf 113811198697611) (lf 15704342595) (lf 113811198697611) (lf 113811198697611)) (lf 16443187381) (lf 47834326425623) (lf 3408159)) (node (lf 32437673615371) (lf 1499295) (lf 778331) (lf 3277139)) (node (lf 319523) (lf 58829174317131) (lf 136905372803241) (lf 3187075)) (node (lf 3288702989) (lf 5436448785) (lf 134156727763122) (lf 10604027934))))) (node (node (node (node (node (lf 1138823) (lf 136350046027806) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 132505178595533) (lf 66528306159669)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 31339772796951) (lf 119311441748167) (lf 3195173)) (node (lf 85232590957988797898440714) (lf 3825606689) (lf 6376087631) (lf 3473751)) (node (lf 1400995) (lf 99739700883462732043010058) (lf 1925227) (lf 3473789))) (node (node (node (lf 11208302727) (lf 16107044899) (lf 11208302727) (lf 11208302727)) (lf 3288702993) (lf 63227757748243) (lf 1693419988130267224)) (node (node (lf 10134659219) (lf 16107044965) (lf 10134659219) (lf 10134659219)) (lf 3825655861) (lf 66526426882073) (lf 3309875)) (node (lf 33537319477261) (lf 1630279) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 127005875314855) (lf 1679437) (lf 7584194667) (lf 102264245534736))) (node (node (node (lf 5033517067) (lf 16644423800) (lf 5033517067) (lf 5033517067)) (lf 32439284424723) (lf 981902380739747986) (lf 208914457788476)) (node (lf 30238650343447) (lf 33539064487963) (lf 12765570287955625000986) (lf 3440961)) (node (lf 10551960965571011592206) (lf 127008023109831) (lf 1612345848116068390) (lf 3457387)) (node (lf 7046832169) (lf 15906480269) (lf 62129722499121) (lf 14362001432))) (node (node (node (lf 43432789811215) (lf 12483076154) (lf 43432789811215) (lf 43432789811215)) (lf 4094074931) (lf 14295916693) (lf 3244303)) (node (lf 963870386419851410) (lf 4094124085) (lf 761941) (lf 3195211)) (node (lf 2214830105) (lf 99135754527527676485877768) (lf 66528037642313) (lf 3277173)) (node (lf 129205167038635) (lf 114363102478478) (lf 64329148424243) (lf 131951865233436)))) (node (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 132505178595473) (lf 8121131061)) (node (node (lf 7674638247921714299016) (lf 133054732320846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146674501730326) (lf 118761685926086) (lf 3326245)) (node (lf 102814874558603) (lf 175925618933792) (lf 6375989279) (lf 3359067)) (node (lf 1384611) (lf 129206509478091) (lf 1630362445917470762) (lf 3383707))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 7583703057) (lf 102158438020455122562727954) (lf 136905641238745)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 5973286937) (lf 3424567)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 128658297348258) (lf 3359079)) (node (lf 127005875298439) (lf 7315529805) (lf 7584194637) (lf 126453501706256))) (node (node (node (lf 10403045515) (lf 117659958689846) (lf 10403045515) (lf 10403045515)) (lf 92484965266054652776169490) (lf 5973385299) (lf 3195139)) (node (lf 47830836371475) (lf 1414163272303001626) (lf 120410684874907) (lf 3547567)) (node (lf 10671579287) (lf 963883583378350214) (lf 128108608413863) (lf 3375473)) (node (lf 11342766217) (lf 44535523106831) (lf 1657386792527724592) (lf 15704342552))) (node (node (node (lf 113809185431691) (lf 133053390143546) (lf 113809185431691) (lf 113809185431691)) (lf 7852204085) (lf 16443482325) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 499757) (lf 761885) (lf 3359055)) (node (lf 2214797329) (lf 13490512009) (lf 108807751488355205353373736) (lf 3375481)) (node (lf 129205167022219) (lf 5436465229) (lf 1666395641519685682) (lf 11678236702)))) (node (node (node (node (lf 1006706695) (lf 1335363) (lf 1006706695) (lf 1006706695)) (lf 11879702699) (lf 941365585509941392) (lf 134706483601589)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 101717107957911) (lf 118211594469526) (lf 3326247)) (node (lf 120407194820747) (lf 811075) (lf 5973352481) (lf 3490139)) (node (lf 1482925) (lf 129206375243915) (lf 130307900137643) (lf 3506559))) (node (node (node (lf 109960827576454) (lf 13825851470) (lf 109960827576454) (lf 109960827576454)) (lf 132503030849681) (lf 133605361361107) (lf 136905573990584)) (node (lf 14161240211) (lf 8120639529) (lf 136903762043093) (lf 3359035)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 860261) (lf 3506535)) (node (lf 8486322024707295297670) (lf 14027432139) (lf 132507057873069) (lf 10603446296))) (node (node (node (lf 13624369291) (lf 128655075131446) (lf 13624369291) (lf 13624369291)) (lf 133603213615283) (lf 7852466261) (lf 3293443)) (node (lf 47832447049751) (lf 12550824091) (lf 120960977551514) (lf 3260741)) (node (lf 18144022470681) (lf 5436416071) (lf 127558852591782) (lf 3482023)) (node (lf 15637881001) (lf 12322848423588720623630) (lf 132506990739664) (lf 86871887822876))) (node (node (node (lf 113811198713999) (lf 14630469699) (lf 113811198713999) (lf 113811198713999)) (lf 16443154611) (lf 48934106587207) (lf 3293467)) (node (lf 50031738724379) (lf 1532079) (lf 121510666338460) (lf 3539279)) (node (lf 10805821596) (lf 8560262142083443769480) (lf 136904835915977) (lf 3473785)) (node (lf 4094009387) (lf 5436465169) (lf 134706483585203) (lf 113260301500446)))) (node (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 11745452199) (lf 63227757764691) (lf 2039929)) (node (node (lf 5570224147) (lf 131956025983066) (lf 5570224147) (lf 5570224147)) (lf 12282388631) (lf 5973401673) (lf 3326251)) (node (lf 6862900449933387776138) (lf 1679561) (lf 1585318751787155488) (lf 3440993)) (node (lf 56628540137479) (lf 129207314768011) (lf 1062978719843958954) (lf 9663963152))) (node (node (node (lf 2885804043) (lf 15436464230) (lf 2885804043) (lf 2885804043)) (lf 1080961228892078224) (lf 120410953375891) (lf 7852499005)) (node (lf 116560313360530) (lf 101717040857256) (lf 1794139) (lf 3522875)) (node (lf 17044242358287) (lf 113812943986823) (lf 57731273482311) (lf 3309929)) (node (lf 2751782921) (lf 14832771277) (lf 131957301805228) (lf 12214255640))) (node (node (node (lf 1171471) (lf 12482797626) (lf 1171471) (lf 1171471)) (lf 133603213598867) (lf 7852433429) (lf 3482023)) (node (lf 118208171532423) (lf 4094124085) (lf 6241869901) (lf 3293511)) (node (lf 2214846489) (lf 7047094345) (lf 62129454243913) (lf 3391859)) (node (lf 58827831861259) (lf 114912858267791) (lf 1085497268139327664) (lf 102265050841116))) (node (node (node (lf 113810124955783) (lf 16107044931) (lf 113810124955783) (lf 113810124955783)) (lf 16443220149) (lf 12617996333166656897094) (lf 3440927)) (node (lf 50029859659787) (lf 1433759) (lf 778327) (lf 3342675)) (node (lf 352291) (lf 58829979639883) (lf 132506789159081) (lf 3219847)) (node (lf 7315267629) (lf 7583965257) (lf 133605831098546) (lf 126454441230366))))) (node (node (node (node (node (lf 1204359) (lf 1425443) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 114912858316945) (lf 7852679253)) (node (node (lf 26940249612303) (lf 126457662455886) (lf 26940249612303) (lf 26940249612303)) (lf 31339772698647) (lf 119311441748119) (lf 3227941)) (node (lf 120407194837147) (lf 175925887434800) (lf 6376087583) (lf 3490135)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 59930565173323) (lf 3506557))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 63228026183699) (lf 1693419988130267192)) (node (node (lf 10403094675) (lf 16241279077) (lf 10403094675) (lf 10403094675)) (lf 3825655849) (lf 8120901717) (lf 3326259)) (node (lf 85837127663781805736280084) (lf 47834058006599) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 127004935774343) (lf 5436448843) (lf 62129722712109) (lf 9664225296))) (node (node (node (lf 10403029131) (lf 102266795671606) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 1089988771796639890) (lf 3129438)) (node (lf 47830836387863) (lf 33539064422427) (lf 12765570287955624935450) (lf 3473729)) (node (lf 10805829787) (lf 118211393151111) (lf 1612345298024710182) (lf 3244397)) (node (lf 7046897705) (lf 1695823) (lf 62129454063665) (lf 14630469656))) (node (node (node (lf 43432789794827) (lf 126456320278586) (lf 43432789794827) (lf 43432789794827)) (lf 7852171315) (lf 14832836821) (lf 3178773)) (node (lf 963870386419851398) (lf 4094124077) (lf 6241820701) (lf 3244363)) (node (lf 2214830097) (lf 14027399367) (lf 66528037642281) (lf 3309941)) (node (lf 129204227498123) (lf 114363102445710) (lf 63228563054643) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 12482723875) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 132505178579089) (lf 112434528969722038816768052)) (node (node (lf 7674638256168252850316) (lf 136353267253326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396146124410372118) (lf 972895731106496662) (lf 3162407)) (node (lf 120407060603019) (lf 581699) (lf 6376071249) (lf 3391835)) (node (lf 1417379) (lf 113813212455051) (lf 1630362445917274154) (lf 3408255))) (node (node (node (lf 11208417415) (lf 12215238710) (lf 11208417415) (lf 11208417415)) (lf 11216124826914660876304) (lf 120410953392339) (lf 136905641107641)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 66524279136281) (lf 8120901657) (lf 3506487)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 133056343859362) (lf 3408231)) (node (lf 6715398561535624495238) (lf 5436448781) (lf 7584194605) (lf 128652524994576))) (node (node (node (lf 11476787339) (lf 119858981978166) (lf 11476787339) (lf 11476787339)) (lf 92487031301390908245950482) (lf 6241820755) (lf 3227907)) (node (lf 47832446984211) (lf 1414163272302936090) (lf 120960977617098) (lf 3178821)) (node (lf 10671546511) (lf 1035941177416278150) (lf 127008828350631) (lf 3408241)) (node (lf 15637749927) (lf 43435743043599) (lf 1657386792259289136) (lf 16107044888))) (node (node (node (lf 96216999387271) (lf 136351925076026) (lf 96216999387271) (lf 96216999387271)) (lf 4094074901) (lf 16443416725) (lf 3490073)) (node (lf 1269787) (lf 499741) (lf 121510733455517) (lf 3440975)) (node (lf 270361) (lf 14564335817) (lf 136905372803303) (lf 3408249)) (node (lf 6862972516324592599178) (lf 62127843434573) (lf 1666395090623021106) (lf 100066161770526)))) (node (node (node (node (lf 2617319431) (lf 13825064995) (lf 2617319431) (lf 2617319431)) (lf 97318524510351) (lf 1080978823225868432) (lf 136905641074869)) (node (node (lf 1812111379) (lf 14630559834) (lf 1812111379) (lf 1812111379)) (lf 12416639143) (lf 1777753) (lf 3162411)) (node (lf 120409073901723) (lf 598083) (lf 1585318752055656528) (lf 3318163)) (node (lf 98967590600866) (lf 129207314800843) (lf 129207851638955) (lf 3539327))) (node (node (node (lf 109962438189190) (lf 14362722390) (lf 109962438189190) (lf 109962438189190)) (lf 132503030833297) (lf 120410819158163) (lf 1121530463204868280)) (node (lf 14161436819) (lf 8120639513) (lf 136903762043081) (lf 3391803)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 893029) (lf 3539303)) (node (lf 1384489) (lf 14832738507) (lf 130307900154029) (lf 286744))) (node (node (node (lf 13624500363) (lf 131953610063926) (lf 13624500363) (lf 13624500363)) (lf 133602810945683) (lf 5973385237) (lf 3326211)) (node (lf 84023517546404981246148614) (lf 12550758555) (lf 120410617757850) (lf 3293509)) (node (lf 2214846493) (lf 5973286983) (lf 127008761233574) (lf 3506545)) (node (lf 8560118009301034123400) (lf 12322848423588720590862) (lf 132506990739632) (lf 10940022812))) (node (node (node (lf 96217938911371) (lf 827459) (lf 96217938911371) (lf 96217938911371)) (lf 12685090997) (lf 48934106587159) (lf 3490077)) (node (lf 32437673615379) (lf 1532063) (lf 121510666272924) (lf 3260753)) (node (lf 10805821584) (lf 1663051) (lf 136904835915945) (lf 3506553)) (node (lf 7315234859) (lf 62127843434513) (lf 134156727894226) (lf 117658348077086)))) (node (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 11745452175) (lf 63228026200147) (lf 66528306077785)) (node (node (lf 3422773267) (lf 136354072559706) (lf 3422773267) (lf 3422773267)) (lf 100617327796375) (lf 8120901719) (lf 3211569)) (node (lf 8043618172539877081226) (lf 1745097) (lf 1585317652275527712) (lf 3473761)) (node (lf 10846928731713944436742) (lf 981897982156300426) (lf 129758144315562) (lf 10939924496))) (node (node (node (lf 5033287691) (lf 15704899690) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 133605092909203) (lf 208914994790492)) (node (lf 1237015) (lf 136351858475188) (lf 51133398278219) (lf 3350935)) (node (lf 10551960966121102983190) (lf 127008023060679) (lf 57731273252903) (lf 3342697)) (node (lf 7046766631) (lf 15906513101) (lf 1974385) (lf 12482723864))) (node (node (node (lf 17043571204107) (lf 113262180548666) (lf 17043571204107) (lf 17043571204107)) (lf 6863008549520194945170) (lf 14564368595) (lf 3514795)) (node (lf 118209782210711) (lf 4094124077) (lf 761947) (lf 3342663)) (node (lf 2214846481) (lf 5436416009) (lf 62129454243881) (lf 3424627)) (node (lf 10994520700901422022666) (lf 113813078204559) (lf 1990771) (lf 10469531676))) (node (node (node (lf 113811198697607) (lf 16643981379) (lf 113811198697607) (lf 113811198697607)) (lf 16443154581) (lf 12617996333166656897046) (lf 3490079)) (node (lf 50031738740763) (lf 102266796621982) (lf 778319) (lf 3359063)) (node (lf 417827) (lf 50033081278475) (lf 1080992019110232232) (lf 3375485)) (node (lf 7315365933) (lf 5436416017) (lf 2007157) (lf 128653464518686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4245ac43b0919 0x22e61f988b789fe 0xf9245dc36f0645 0x1cb245ec3e906ce) (w 0x1e3433c48bf8f1a 0x4fc460c6c10cf3 0x23163c686c09187 0x231e45984af0f9d)) (q (w 0xf92464c0ff027d 0x233603a88cb880e 0x1b22365c6610d95 0x233e33f830d0cbe) (w 0x1b14468c7730ee1 0x1dc43b9875091a7 0x235629585508ea3 0x1dc446bc7730e39))) (q (q (w 0x147246dc51d11b3 0x189246ec1630a02 0x3fc43348df8ab6 0x19e438c48e19132) (w 0x191a472c14311c7 0x1db2473c6630f16 0x1e3438c48e98f1a 0x23b63c6878a91d7)) (q (w 0x23c632388ef8e32 0x22fc3b648f38a3a 0x23d62ad88df0a82 0x1cca47bc78d0d69) (w 0x23ee2a388f98cba 0x1db247ec25b0021 0x23fe32388ed91da 0x23a4354490191be)))) (q (q (q (w 0x24161cb84ce9207 0xf9a483c1cf0b05 0xed445d49098052 0x1d32486c3e71217) (w 0x102c191490f8f1a 0x19843404911880e 0x24563ca86469227 0x1a0432386610f2d)) (q (w 0x246619283e8922f 0x50248dc32508f9 0x247e0b1891d81fe 0x1fe2486c90d07d1) (w 0x23ca490c4fb0a02 0x248e430886f093e 0x1474492c6230b9d 0x1b0438c874d061a))) (q (q (w 0x61c12e8010924f 0x1a863bd86a09253 0x24ae0c5824f0d06 0xc1a496c2ab0511) (w 0xb94320430785c6 0xdbc249492f8c1a 0x243c396493186ce 0x1014191472d8b92)) (q (w 0x50a487c367069e 0x97a499c15d018a 0x23dc360493584e6 0xb8c18482cb126f) (w 0x117c485493982c6 0x24f60d485529277 0x24fe3c087830e35 0x1b244a0c7230e41))))) (q (q (q (q (w 0x25163aa86f09287 0x1ab2379c7230de5 0x238c28d465b8cb6 0x1e043c186c28d5b) (w 0x252628187f8928f 0x252e085810f0021 0x1c644a6c78d0e19 0x254632f86ba929f)) (q (w 0x19ec35bc7830d6d 0x25464a8871492a7 0x2556408894b10c5 0x424086881b0021) (w 0x1dfa084c9550222 0x2044008410d929a 0xc6c32c86d89023 0xd141f0481b8d1a))) (q (q (w 0x255e3c8864692ab 0x20da4acc9430615 0x256e27e88810102 0x22063fa850b1101) (w 0x220428685090fed 0x44c08a80109103 0x257e3c686a892bb 0x1b024b0c8d30c51)) (q (w 0x8fc166496392be 0xa3432f86ae92cb 0x1dcc38149678cfe 0x12044b5c67d12d3) (w 0x25be3c686fe92db 0x196c33e49718eda 0x2036406801092e7 0x25d6426849f10b5)))) (q (q (q (w 0x1e024bbc96f0e31 0x197c33f49798f06 0x94432986a28cbf 0x1b3c18d46538d12) (w 0x62c32c868c8cff 0xc6c13586d90cb3 0x1a3605884d284d7 0x20d24bdc4fd10c1)) (q (w 0x167a03bc07900ee 0x2cc00841e983d2 0x25fe49f851e92fb 0x166a4c0c0530021) (w 0x13f428d49838a56 0x261e3c686ec930b 0x1e0c38749898e32 0x263619c83e69317))) (q (q (w 0x263e3f6850b106d 0x1fb441b896d0285 0x25264a487f692db 0x252428585071121) (w 0x26461cc84ce9293 0x191c18588c50f15 0x264e17787d8918b 0x42467c8cf0285)) (q (w 0x14043fb49959012 0x14043fe499789fa 0x266e29187fe9333 0x267e280899d9006) (w 0x16724d0c5010fd5 0x16761c681e30b6e 0x176a0d8c1830361 0x16024d1c1c9039e)))))) (q (q (q (q (q (w 0x26962ec85d706e2 0x50a3cac7230f29 0xdcc2ed49a7922e 0xed420b49a986de) (w 0x26ae1f383e906de 0x21124d6c65d0ea5 0x26c641b89af893e 0x105a4d9c3bf0b79)) (q (w 0x1d024dac31f0642 0x26de3b687418f1a 0x1d462e487510c55 0xafa4dcc34907cd) (w 0x135a15fc2c10326 0x1dcc3af42c18832 0x26ee1da83a28ebf 0x1d6a4dec3e707d2))) (q (q (w 0xedc1d0475b8f1a 0x8ea4dfc4d309ae 0x251c18449c183a2 0x1dfa4e2c6431387) (w 0x1d324e3c58b0e82 0x10bc19149c98eb6 0x1d743c186aa9397 0x273e46c851e939b)) (q (w 0x274606e80d90021 0x1d424e9c3eb07cd 0xb323a8c5a50ab6 0x1f124eac309126e) (w 0x1dec32449d782de 0x62c001868313b3 0x180e301862893b7 0x20124eec4af0c51)))) (q (q (q (w 0x1e0c3ae49df8c02 0x17ac4e6828a8ebb 0x278e15487c493c3 0x192632586490005) (w 0x147a325c36706a1 0x1aa4145451f895e 0x27963b6823f0cc6 0xf9a4f3c9790e9d)) (q (w 0x18042f649e98062 0xa34481862a93d7 0xfa432583e493db 0x278e4f183088c97) (w 0x27be15482ab0fa5 0x123a4f8c2ab105d 0xabc3da448f864a 0x27d6204832293e7))) (q (q (w 0x27de01480ad0021 0x190a330c6610d79 0x16624fcc4ed05d2 0xabc4ee49fb8a42) (w 0x273e25789cf13bb 0x1dfa297c1890a5d 0x27fe16689fd91ee 0x280602980550b41)) (q (w 0x1682501c39707d1 0x1b1a502c04f00a2 0x14043fa465d8cba 0x24841cb86c789fe) (w 0x275617089d4940f 0x275232ec65d0ea5 0x14043da49d5848e 0x282e28087ee9413))))) (q (q (q (q (w 0x42506c2470bdd 0x258c14549a19342 0x14043f649638612 0x284608c84d2941f) (w 0x1d12509c5010ffd 0x91c16647458eaa 0x1d0e3c18742942b 0xf9a50bc463088d)) (q (w 0x148c2c84a198812 0x287633082ca9437 0x1be250fc5a30ba9 0x288636786f98ef6) (w 0x1b3c371c77b0dc5 0x2652511c31b070a 0x135a512c07d0102 0x16943224a27872e))) (q (q (w 0x28ae4b7874c9453 0x1732516c43b09ad 0x1dcc3984a2f8b4a 0x28ce1a283e89463) (w 0x125251ac04d07c9 0xc8a51bc02f0066 0x24c42488a3988ce 0xce41f04931877a)) (q (w 0x28f61b484909477 0x134a474c8e90dd9 0x24ec2494a3f876e 0x17640e985809483) (w 0xd1c24a4a438baa 0xc8c23384d2948b 0x29262308322948f 0x18c431c827b0c31)))) (q (q (q (w 0xef452489309497 0x18c2526c33909aa 0x9cc15e4a4f8bfe 0x18d40ea857e94a3) (w 0x271c3224a538c62 0x1ee63dc8010938f 0x198e331877f0c89 0xc6c00189d90d9d)) (q (w 0x90412289da93b3 0x6360c6801094ab 0x20da40dc81b0315 0xb3252bc8350a12) (w 0x140c41c4a598cc2 0xaa43dd4a5b906e 0x13fc41a4a5d905e 0x29861b4834c94bf))) (q (q (w 0x13da4acc9590a31 0x147227ac4f50642 0x1c8c3ab44f78802 0x299621d849094c7) (w 0x134c533c46d0bed 0xe5c1f04a69886a 0x18c40ea863494d7 0x28f651e849483ab)) (q (w 0x1462329c6530315 0x3bc26c813f11c6 0x29b621d8a2d099e 0x4fa51fca3f09ad) (w 0xb3a537c50b018e 0x153c2974a7185d2 0x29ce3c1867a8a9f 0x57c16689530281))))))) (q (q (q (q (q (q (w 0x23b43144a7585c6 0x29de30088ed8c8e 0x1e3a53cc8f10a31 0x191c2618a7b9316) (w 0x29fe27d84df14fb 0x2a061bc837f13b1 0x2a0e1b883670aa9 0xb3a542c52b0bed)) (q (w 0x1541d04a8792a6 0x50a544c4d3099e 0xc22545c28b12e6 0x25841844a8d85de) (w 0x2a3e1e085ba92c3 0x2a462c882c90bdd 0x2a4e26186630e19 0x11c6245848908e1))) (q (q (w 0x17dc2ac85ff0c49 0x16942c54a958aa2 0x2a662b785da952f 0x2a6e24089770a39) (w 0x2324539ca730e1d 0x276254ec0ff098e 0x11f40668a9f8836 0x108c54f4aa18902)) (q (w 0x15042af819e953f 0x1e4c3234aa38a8e 0x1ccc553c755154b 0x2aa62ac85da8e67) (w 0x176c2ea820d151d 0x1c543918914951f 0x2ab6471851c9557 0x2abe03283f50282)))) (q (q (q (w 0xe7a558c0f1027d 0x1252559c323085e 0x137c2634ab5868a 0x28d602a8a34956f) (w 0x2ae6262894f0a31 0xe1c32b86bf0dd1 0x298c3904abb8006 0x15741fe85c894c7)) (q (w 0x65c2da8582957b 0x1eea55fc6150c22 0x5743dd4ac1818a 0x14744c483d09587) (w 0x2b1e4b9828a958b 0x9cc564c5b5032d 0x2b2e31a81d514a6 0x1462566c0c90f75))) (q (q (w 0x4fa46bc70311ae 0xfcc2e44aad955a 0x2b462b98552959f 0xfc428e4ad3834a) (w 0x1c641ff851c95ab 0x1e2c26e878d0636 0x1afc36c864714f2 0x34c06680030cae)) (q (w 0x2b5e41d88071066 0x1eea56cc4df14f1 0x2b763d08adb82da 0x150256fc1590fb1) (w 0x1f62570c7290a52 0x138c16d8ae38266 0x1c1a572c63f0c82 0x12043cac6470f2a))))) (q (q (q (q (w 0x2ba648b88c895cf 0x29e2575c78f0c8d 0x2ba44184aed89da 0x31c3dd4aef8fda) (w 0x2bce56187ec95e3 0x1e3a57ac4af0f75 0x191c57bc7810f06 0x137c57dc63f15f3)) (q (w 0x1b6418d4afd8bfe 0xf4435f83ed0db3 0x15840cf8a810d2a 0x15042a384230ac6) (w 0x1c0c39886f108fa 0x1e4c29087730eaa 0x2bf432385f70f22 0x112c41d88071066))) (q (q (w 0x3a43dd4695865e 0x146457fc48101d3 0x1dbc38d87010c52 0x137c31f87810f06) (w 0x137c28c4b018bfe 0x2b3656684809607 0x4fa582c16f0f75 0x2b7e077811115be)) (q (w 0x1e34583c77f0c81 0x2c2e25287ba9613 0x65c2de81a715a1 0x1544019855295a3) (w 0x18545688191157e 0x2c36190852b0bee 0x12d42fd829d0921 0x5745774b0f8c22)))) (q (q (q (w 0xbcc588c7ed0a0e 0x2c5648b813e9627 0x2fc06f8b130f75 0x132206fc4690922) (w 0x2ae426e8abb1556 0x195c35f86fd0856 0x57406180c10006 0x201c41987bb1622)) (q (w 0x13ec239844b0b0a 0x2aae41887ed01fe 0x2aaa588cb110f75 0x2aae01c83c705f6) (w 0x156c399c7330a81 0x2aaa58bc8411627 0x96c12c801115ea 0x2c3c42280df0bf6))) (q (q (w 0x294a06fc5df1012 0x18d2555c1d51592 0x9545554ac9926a 0x12440578aab9592) (w 0x2c3e30884b50bf6 0x1e0c3b789dd0f75 0x168c26f863f0f02 0x1aa258cc5ff105e)) (q (w 0x23ae145851911d6 0x191258dc0c502ba 0x5bc1848947928e 0xbdc4188b1d85c6) (w 0x137c58d87ed163f 0xabc27d823f0b46 0x17ec41784970f76 0x58c4754b1b9632)))))) (q (q (q (q (q (w 0x13ec26f882f13e2 0x2c7a475c23f0fda 0x23ac3dd82af09be 0x124405f882f0b46) (w 0x2c7e1f5851a91d7 0x17ec58d8af511d5 0x202458788451632 0x150206fc83901be)) (q (w 0x57456c472d8e5a 0xa8c58e48eb8fda 0x105c2e8863309be 0x23ac17b80731062) (w 0xc842d184970f76 0x174431848eb8c22 0x18444758a53161f 0x23ae1a883e107d2))) (q (q (w 0x137c28b893f0c7d 0xb8c4184b198bfe 0x3544948b109637 0x5844794b118fda) (w 0x1fb4588806d0f42 0xafc0eb4b1187d6 0x17442e98197006a 0x4420b82570b6a)) (q (w 0x6d4588807900e6 0x26c441b8809105e 0x58456b8aee806b 0x1dc03687ed0f42) (w 0x96c12c80110072 0xc8440485fb006a 0x2c6441b83c70896 0xfa42d183eb1362)))) (q (q (q (w 0xd6475835107c2 0x172401ccaa70ea5 0x37c52d803480ef 0x5bc56c40359072) (w 0x1eec0dac50501bf 0x294a0ebc48d092e 0x125c56642bf892e 0x1cc42a085590c62)) (q (w 0x191c3c887730e06 0x20f41978505105e 0x2b0c56c45d18c22 0x23ae17d85050fda) (w 0x23ac553c4a10f75 0x18442fb85210ba2 0x156c1f9872c8ba3 0x1c1e391870691d7))) (q (q (w 0x198a566c0d515cd 0x191c418878b05c6 0x2b5e3f6866385ee 0x14144178ae7959a) (w 0x2bbe2d1832f09be 0x245c06980690289 0x14143f680ff0d2a 0x191234ac8310b46)) (q (w 0x1a5248bc64715ee 0x2bbc140825905f6 0x168c2828afd0bf6 0x2bbe0f689288d2b) (w 0x211441b89b10d29 0x1e2c1718b0895ef 0x20f2584c8310c8e 0xb8c52c4b11962e))))) (q (q (q (q (w 0x191c3f6879701fe 0x96452cc83105f6 0x2c662fd823f162f 0x75c41b85d115ed) (w 0x20e401a8835069e 0x2c0f74035907a 0xfac1e841d784be 0x2bde33087968ba3)) (q (w 0x1502590c64705a2 0x1dfc398863f0c3e 0x1e2c3c8878d0ee6 0xb344fe86449647) (w 0x4408d883105d2 0x1f64077823f0166 0x11b42fd88091296 0xd426b84cf09b2))) (q (q (w 0xe6c00840358b46 0x1234248834f015e 0x14fc23d828e9297 0x1894261882f1602) (w 0x1dbc355870d04b6 0xe6c3c1878d0022 0x18fc41a87810efe 0x168c40484df0d2a)) (q (w 0x17f411f85ff06ee 0x164c2fb8611108a 0x1a5648088408a7f 0x2c2c41c853f1079) (w 0x17dc308884514b6 0x134a29fc8370b26 0x252c29f839d12fa 0x17dc2fe846908da)))) (q (q (q (w 0xd601a85931012 0x1c9429fc6cb1519 0x1ac636686b08edf 0x27f6323828b0f2e) (w 0x2b5a585c0c9055e 0x1eec26f8a7902ba 0xc42484b258b46 0x13ec5924b27891a)) (q (w 0x2bf2592cb27092e 0x5bc53c4b298b46 0x296c5948b189657 0x2ca601a8839164a) (w 0x2cb61f2802d07c1 0xfac597c8f10a2d 0x2b9a599cb2d1663 0x137c5998835065e))) (q (q (w 0x296c594882f0b46 0xd441c8b25106e 0x2a9c41b4ae7907a 0x2cce30889ae9653) (w 0x26ba591cb230c8d 0x202459985fb1556 0xd45928837000e 0x2ccc58c49af892e)) (q (w 0x20dc52d8ae7135e 0x26be41c8035164a 0xd1c555c02907d1 0xbdc58d4ae7948a) (w 0x3544fe4b198fda 0x20bc17b87ed13e2 0x2c5c11f880904be 0x2c9c422883714b6)))))))) (q (q (q (q (q (q (q (w 0x18542348611047e 0x26bc2c985f70bfa 0x26be01a80071072 0x1416a86630239) (w 0x198e27e85a3000e 0x20da4f8c2e90599 0x11b459385fb0cc6 0x133c26c84ef08ce)) (q (w 0x198e4d7803509ae 0x2c9c52b82d51611 0x17f453485ff08d2 0x198c2c983970bee) (w 0xd601a85a3135e 0x198e2e48a630a2d 0x97a4d7c2d903dd 0x2bbc2de819715a6))) (q (q (w 0x6ba569c52b040e 0x14ac55f8553053e 0x664147882e853f 0x16f42b98553053a) (w 0x1e0c355829f0322 0x12c02a8ae50f02 0x2bc0088ad30b42 0xc842d18491017e)) (q (w 0x18542ff8809161a 0x8fc236846f08d2 0xd429585f70bfa 0x6bc1cd88fc853f) (w 0x16842a88553069a 0x14ac0c88207157e 0xc944d88b008d57 0x16f40cb85730aa2)))) (q (q (q (w 0xa7c41b8a5b0d56 0x2c3419085a31072 0x21142fe86151012 0xd429585f70c22) (w 0x133c02a897c853f 0x17f4236829f14d2 0xd42958b0d0bee 0xd3c24640359012)) (q (w 0x23c3d0429f964e 0x17404381530446 0x23e2ff8afa810f 0x56457146ab8bee) (w 0x443f680b30152 0xb6c3d0806d00e6 0x1dfc28b86450802 0x29e43c5878d0e32))) (q (q (w 0x210415f88090c8e 0x25f603987ec91fb 0x2c4c4224abf8f42 0xf841f2832511fa) (w 0x23f641e884115ce 0x1e3438c82bf0a2d 0x123215fc6470f16 0x23ac3318325092e)) (q (w 0xfcc15f88450ab6 0x20f442088fd106a 0xf84596835091fb 0x23ac15f884495a7) (w 0x2b4c41a832f07e6 0x20f442088fd106e 0x146c471814091d7 0x1e8407f840102c2))))) (q (q (q (q (w 0x4403c806d0fda 0x20241f28b2d00ba 0x23aa471c83109f6 0x148426f84fb0be6) (w 0x23ac04785fa91d7 0xf041dc85a30d56 0x13ec2d983c5077e 0x1aae01a832309be)) (q (w 0x23ae0278aef03dd 0x20e247ec053135d 0xf041dc86ab099e 0x75a355c0350646) (w 0x154c01981a515de 0x65c30d85770aa2 0x17dc2fe85a104ea 0xee42db86ab0a56))) (q (q (w 0xd640480350646 0x1c6420081610a35 0x1e43c687a10fda 0x191c008878b00da) (w 0xf945968ad3087e 0xafa0ebc8411012 0x75c41a83f3011e 0x23e42080350b46)) (q (w 0x58c262894f0a35 0xbec41887ed01fe 0x23a0ebc4fb05e6 0x23e27d83bf09be) (w 0xc8c22f846314a5 0x198a047c035011e 0x1e8429084011646 0x440f6806d0b42)))) (q (q (q (w 0x2b4c192843f11c6 0x20241f083e5165a 0x137c1df84fb0b46 0xafe01a883d0ab6) (w 0x20d41f98af50cc5 0x156c27d85a3057e 0x23c26f883d108a 0x28ac23e42bf9082)) (q (w 0x1aae1f9832f0b92 0x18ac23f80e90a39 0x1d543ba87050e3e 0x2b4c1f585c90ea6) (w 0x20dc4d886ab106a 0x156c15f83230862 0x168c420808f108a 0x13ec41e80350832))) (q (q (w 0x1eec25081b4811f 0x20dc5878ad3106a 0x11fc06a8b1881d3 0x1e343c386ff0c8a) (w 0x1c8438c882f0e46 0x168c1f5851703ae 0x1f620dac4df09f6 0xb6c0778123025e)) (q (w 0x2c0c32284c502a6 0x1dcc38c877f0e22 0x11f437f87030f1a 0x6d45698835065e) (w 0x118441b80e91362 0x10c4232845f08c6 0x23c2d9832309be 0x20f401a84190b46)))))) (q (q (q (q (q (w 0x5843f6408f89f6 0x44038807d0f42 0xcbc41a839b07ce 0x6d428c847d064a) (w 0x1c643808acb1362 0x1c34387878d0f06 0x20dc2fc84df0986 0x10e4218845f08c6)) (q (w 0xddc2c983b90646 0x106440484fb011e 0xf5a03ec83d006a 0x1bbc28e85cd010e) (w 0x1e343b987190e9a 0x13f423e86ff0e06 0x4fa043caa707e6 0x1064043408f81aa))) (q (q (w 0xf145698835065e 0x16cc42083b9077e 0x10ec41b84350646 0x20f401a807d1072) (w 0x1e5423e407d8b46 0x1c9c3bd86ce810f 0x4b43ec40e98636 0x1d9a091c15302b2)) (q (w 0xa4c49a42bf8e2e 0xa4431a46ab8c6e 0x154c0e586388d9f 0xb4c49a41cb8aee) (w 0x65c30985f90c6a 0xfcc40481d70396 0x16dc2d08955106a 0x65a0ebc3b9077e)))) (q (q (q (w 0x118c30983230b6e 0x1c460f785a08ddf 0x1c7e2bb81a50aa5 0x1dd630982530bf1) (w 0x10040a980930f41 0x1e0c38d85170a32 0x13ec26f863f0f02 0x11044c084d48127)) (q (w 0x7340e480931072 0xf142a985a1034e 0x15dc1dc83c1077e 0x17fc23186ef0646) (w 0x14ac01a85a31012 0x2bbc355409380fa 0x15442a9834b090a 0x20d41f986630ab2))) (q (q (w 0xee41df89550b42 0x168c4048323088a 0x14ac04985f9016e 0x1b720e6c03500fa) (w 0x8419b860f057e 0x11fc1f983fd04e2 0x1c0428b863f08fa 0x1e343c187190efe)) (q (w 0x130c549870d0e1e 0x20dc10385a106ee 0xc8422584310b7a 0x12f427d84df039a) (w 0x168c2ef883b1066 0x14ac29d80350832 0x73630e884100fa 0x16dc2d088fd09a9))))) (q (q (q (q (w 0x10d419183b90782 0x17e441c82bf8a56 0x1f42958093039a 0x24e40480351082) (w 0x1bba0e6c6d30635 0x125c03e852b0396 0x1112355c809006a 0x14ac20c832303ae)) (q (w 0x2dc26f84bd00fa 0x4d43ec41d7806a 0xecc28d812502a6 0x1d2c36a831b07f2) (w 0x18fc138860f0eca 0x1e3437587190efe 0xddc2618a930e1a 0x844109849d0b42))) (q (q (w 0x11842de8837040e 0xc84225843108ca 0x137c35585f903ae 0x177c41d883309f6) (w 0x1f429584190b46 0x24c24b861d1082 0x69c0084093806a 0x13542bb80530aa6)) (q (w 0xee41e086ef0b42 0x110415f83230bf2 0x20240498839086a 0x24e03e852b006a) (w 0x1e84091897d07c9 0xfcc20080ef106a 0x1c3428b8519098a 0x1dfc3c1878d0e36)))) (q (q (q (w 0x186c13f863f0f02 0x48e26f84fb0bfe 0x20d4092c3f3165d 0x17e405b844512aa) (w 0x13ec25e84190246 0x18fa091c4df0a56 0x97a0ebc5c913ce 0x48a1d9c1a515de)) (q (w 0xf041df83c515ea 0xd42d183230772 0x24c422884100fa 0x441cd834c8247) (w 0x16842a885530066 0x1aae0c882070b06 0x154c1298349035d 0x1b4e2c181970aa2))) (q (q (w 0x15442a983490765 0x145a1d9c1930a56 0x238c3c683eb0e32 0xd2423e8aef0dfe) (w 0xecc0e78557064a 0x13ec42088090da6 0xd3236ec52b0b42 0x1544375c5530066)) (q (w 0x198c3c0c5590ddf 0x155a47ec83507e6 0x440d3897d8692 0x1b4c36e89818736) (w 0x210420c85a311fa 0x17e44d8883709f6 0x10e421886ab08c6 0x14ac04980350246))))))) (q (q (q (q (q (q (w 0x147236ec80900fa 0xfac096871902a6 0xf9402980490f1a 0x11f447580110dfe) (w 0x73c2ab83250692 0x260429585a10766 0x11f21d9c52b0da6 0x1d4c19287550e0a)) (q (w 0x160c0e785c90aae 0x20d41f986ef0ab2 0x1b7427087d90766 0x20dc4d885f90d56) (w 0x10c4232846308c2 0x168c40481230872 0x1f429580350832 0x48e27d80931082))) (q (q (w 0xece2a889070aad 0x443128b2d0f01 0x13542fc80530bfe 0xf04220843b057e) (w 0xc8c1dc85a1077e 0x1e343b6852b086a 0x26c427e847d0dfe 0x48c41c843b106e)) (q (w 0x211401a84191012 0x14ac04983b3064a 0x15bc318409380fa 0x168447583e48247) (w 0xafe29580110736 0x155c270c02b07cd 0xafe29582bf0692 0x155a355c39f0e21)))) (q (q (q (w 0x1aac002834d035e 0x15cc0cb825304aa 0x6d2355c52b0dde 0x16d440482bf1362) (w 0x17e409186ab106e 0x10c422f84631072 0x16cc1918439086a 0x106440480930b6a)) (q (w 0xd603e852b006a 0xb4403ec0ff1631 0x297418440938596 0xafe26f8b2e836b) (w 0xa840f781910361 0x17ec248862f05e6 0x2bca0d8c25b01b6 0x10041f287a100e6))) (q (q (w 0x1e3438c851707d6 0x137c53c86470f16 0xa861c684fb1082 0x17403989a70fd9) (w 0x100428a83e50f42 0x2744579451587d6 0x101c56e462f9012 0x18bc00581ed11c6)) (q (w 0x1e3438c85150a36 0x13ec26f86470f16 0x125c24880bf071a 0xd41c6859f0542) (w 0x13ec15f42a19082 0x125c420883507e6 0xa8619182a1053e 0x125c4178ac114d9))))) (q (q (q (q (w 0x283c24881b102b2 0x25744fb80110fda 0x2b9c1f28a350b3e 0x29c441841b19012) (w 0x1aec2cf81d905ae 0x125c28b87210e46 0x20d452f829f07e6 0x13c41de87d90362)) (q (w 0xe4407784cf09b2 0xd41508839147e 0x146a0d8c8410646 0x1e3438c82a19586) (w 0x137c15fc6470f16 0x2a0406784828a2b 0x14a42a3819d153e 0xc6c36b87170e52))) (q (q (w 0x22e424e849906fe 0x1c0c39886f10a2e 0x1e343b987550e32 0x13f43c587910f26) (w 0x2612355c3f3065e 0x2b4c1f5840715ba 0x1e3441a8719071a 0x137c323878b0d56)) (q (w 0x161441d88071066 0x20f44208323074a 0x1aae41b84fd105e 0x1c64369caa70a2d) (w 0x191c27e878b0f1a 0x2b4c41a86dd87e6 0xe4426784d9077a 0xc8c27e86ab1072)))) (q (q (q (w 0x2b4a355c8371082 0x177c3554711871a 0x6c2a346ab8362 0x1ca434985291546) (w 0x126418d86d70e2e 0x1bc428b83d7093a 0x1dcc3aa87190e62 0x1e2c3c887930f1a)) (q (w 0x13f441d88071066 0x2b823a9c3f3065e 0x2a7c32a855d0e2e 0xdfc21180190006) (w 0x22e41eb847d0902 0x1e3439a86ed0dfe 0x145c39087190e46 0xdfe1f9832f09fa))) (q (q (w 0xe3456983eb1309 0x58c3c688350e32 0x191c3f6878b0ea6 0x16142ef84df05f6) (w 0xa0441e8841074a 0x191a3c0c83709fa 0xef456988350ea6 0x20e41c884cf09b2)) (q (w 0x16142ef84fd0f02 0x6c441b8323074a 0x1aac140883d1082 0x2a0407e84c68363) (w 0x108c20d80d31542 0x1e0c387847d0902 0x1e443b987030f1e 0x1c3e2ff86428d57)))))) (q (q (q (q (q (w 0x145a3a9c5210a81 0x12323c0c48112ee 0x1cc42a083250976 0x13ec32387910ee6) (w 0x166429088450ab6 0x1e0e01a8323071a 0x7bc2fd81950c35 0x14c00881190166)) (q (w 0x167c3c18839147e 0xd4404838d15ce 0x1b5c18d47838646 0x150438b83290f1f) (w 0x17dc0c585210d16 0x17fc305860d0382 0x1d5c46f862b0b9e 0x1c8439187770e6a))) (q (q (w 0x156c33185170b5e 0xe44267466387e6 0x198c26c84df1072 0x20d452f829f092e) (w 0x20ec40388330f06 0x210419183a5107a 0x191a3abc1b1108a 0x14842fb47838a0e)) (q (w 0x17f413a861a91c7 0x23fc31548fd8bee 0xe345988ad291ff 0x26c426f8663106a) (w 0xe9441d88071066 0x20dc281883d108a 0x1d5c0d888410646 0x295c4d88662920f)))) (q (q (q (w 0x13641de8ad3106a 0x241c41c8391099e 0x20ec40388330eae 0x210419183a5107a) (w 0xa7a0d8c1b1108a 0x197418546638976 0x241e46c86248eaf 0x17ea4aec1590a31)) (q (w 0x8040cb88eb0c26 0x2cb42ea85d90af6 0xe34202859f07ca 0x25de59587ba91d7) (w 0x141414f8981892e 0x183a4c2c4df106a 0x20c4183826d0ece 0x1b5c17b86430e2e))) (q (q (w 0xc6c11187ed1632 0xfc420d85d90d56 0x20cc28b847d07d6 0x141430e883b100e) (w 0x1dfc38c86c109be 0x1dcc381878b0f1a 0x6fc2b646ab8f22 0x14a44d7c5410a8e)) (q (w 0x1b5c38b87290e7a 0x1aac24e84990636 0x191c3c887730e62 0x20cc4c28837065e) (w 0x16142ef883b100e 0x20f430e85bf074a 0x6c447588350a0a 0x1aae40480350646))))) (q (q (q (q (w 0x1b5e0b18171157d 0xc8c01a84051485 0x290a475c6ab0362 0x198c4d889859662) (w 0xd427d84df11d6 0x29e2331c6ab0362 0x262428d46ab9586 0x2a02475c06507aa)) (q (w 0x158400f84230836 0x15042a383d108fa 0x1e3439a86ed0dfe 0x1e0439087190e46) (w 0x176237fc32f0a2e 0x14c1de81ef0402 0x202451f84cf05ae 0xc6a39ac3910b3e))) (q (q (w 0x1cd441c47819442 0xd419181b10cc6 0x7b414e8ac88363 0x2bc4a580110b3e) (w 0x202425a8491164e 0x125c06f87ba8cc7 0x130a06fc61114a6 0x1aa4386828b08ee)) (q (w 0x20bc18686c10f1a 0x125c31a82a30522 0x88c1bb8b0515b2 0x8fc30885d915a6) (w 0x12f452d883701be 0x20c2354c4df006a 0x8fc0ec82d30126 0xa44145882e8127)))) (q (q (q (w 0x11dc24b86350546 0x167c1bb84c315b2 0x1abc35d870d0126 0x1c8438c87230f1a) (w 0x10343d08adb0a36 0x8fc30886a907d6 0x12f452d883701be 0x1752354c4df006a)) (q (w 0x167c2ac83770ba2 0x1cc437880930a82 0x1b343b987550d7a 0x191c3cb87910f26) (w 0x37c3548835065e 0x12f452d883d106e 0x1c8c38a40df806a 0xd433180de8d53))) (q (q (w 0x18442fd85f70a42 0x46c26b40df8362 0x252c0088ac90cc7 0x2c9c31a80af0532) (w 0x2b22386c4b50922 0xb4c05984670d9e 0x1b3e2cf84d7099e 0xb3424080c71631)) (q (w 0x1b343b986bd0e06 0x20c432387970f22 0x134c3dd80ef05aa 0x1af611f849708ce) (w 0x1af431885590e65 0xe5c41a832f14ae 0x202438688370d9e 0x2bdc32346bd907a))))))))) (q (q (q (q (q (q (q (q (w 0xb6459088308d9f 0x167c26b81d901de 0x1af441c4703847e 0x14842fd803501be) (w 0x37e0d886110bee 0x166235ec0d50515 0x1a52386cb271296 0x7bc0c88201134a)) (q (w 0x16642cd839b05a6 0x1cc641e88451012 0xdfe26f85ad06fd 0x2bf41bf89851081) (w 0x20dc4d88731106a 0x201c41985f30e1a 0x16142ef883b1012 0x17fc41e80df006a))) (q (q (w 0xdfe0d884df08d2 0x7b43ec80590265 0x20c407780f303ca 0x190c464813f05b6) (w 0x1c8c36687870d02 0x58428d87210e4a 0x273a2f9c7a109be 0xbec41787bb02e2)) (q (w 0x167c3d085f30fda 0x290c1f583db081a 0x123405f83251622 0x17ce26f88450922) (w 0x26c44c286951079 0x211419080350be6 0x11bc23485ff01be 0x14840d884df08da)))) (q (q (q (w 0x21022f9c37f0bfa 0x23d41f586819486 0x20dc4d8832f0dfe 0x14842f98835053e) (w 0x20cc26f837f0bfa 0x20f401a883b100e 0x11a42ff80df108a 0x23a446f437f8362)) (q (w 0x2bfc31445f39172 0x1e343aa876d0e0a 0xf4456286ed0de2 0x17cc4208a4307d6) (w 0xa7c41b89b1065e 0x133c1bb8397106a 0x211401a837f1072 0x11a42ff883d01be))) (q (q (w 0x20e21bfc1b108da 0x53426945f3920a 0x124427d8a0f1072 0x296c4828a568d2b) (w 0x11a4236837f0d2a 0x2b642f9437f8362 0xfcc34045f382de 0x1e3438c851d07d6)) (q (w 0x20d40b786470f16 0x125c06f87bb0be6 0x17ce01a81b108ce 0x2c2c41782f314b1) (w 0x21142fd823f0f76 0x1a0641b80df06fe 0x8ea34ac6cf0599 0x64c58889a5081a))))) (q (q (q (q (w 0x13c0f3825f07ca 0x252c008859f03da 0xa7c057829d064a 0x1a04248848d164e) (w 0x37c42280351012 0xdfc2fb85210bf6 0x2c1456246818be6 0xddc5888a4307d6)) (q (w 0x20f4422832f0e06 0x97a367c9b1106e 0x4740f782fb032a 0x135c16980530166) (w 0x24141cb84ef0b3e 0x20d414f86ce8ddb 0x17cc34088390dda 0x37c0d880351012))) (q (q (w 0xdfc2fb85210bf6 0x1bb427d883881bf 0xdfc2fd80df14be 0x37e0d880351012) (w 0xe7a0d8c76f0a31 0xdfe2cd859900ae 0x137c3c188ef0a35 0x191c53d84c48be7)) (q (w 0x1b3e19783d08d03 0x20c2376c32f1171 0x29a407782d905a2 0x189216cc23f03b2) (w 0x211437789b10ab2 0x1dcc35c82d88de3 0x4459386f10ee2 0x17fc4048a690166)))) (q (q (q (w 0x17dc30884690bfa 0xb661908057073e 0x1c54321807d156d 0x1aec3c687230efe) (w 0xb4c04988310d6a 0x123203ec4df09f6 0x1f441c4093868a 0x260c16c839700fb)) (q (w 0xddc2fb85fd0bfe 0x37c01a852b0b32 0xc8c1c8807c85b3 0xddc2fb85ff05b2) (w 0x260c29585fd0b32 0x175203ec03501be 0x62429640df8ade 0x6be0c181ae85b3))) (q (q (w 0x7ba296c1890a61 0x6140f841ef830a 0x6ce0c181b283e3 0x24d212fc18704bd) (w 0x1e45124531830e 0x7860be81e080f3 0xe222b4c5350ad1 0xc441c343898622)) (q (w 0xe161888384870f 0x15b22b5c5350ad5 0x14e4307456d8a6a 0x9460bf82508c1f) (w 0x932127c17f049d 0x5ec0cf424d82fe 0x16c629b85b0833f 0x10a2216c3130859)))))) (q (q (q (q (q (w 0xc4c21544298626 0x77e0be81de8857 0xcda0d0c17b0341 0x6042934337861e) (w 0x14960c085248a4f 0x24ca294c1810a51 0x256c4cb46b58a02 0x1bc628388c88d73)) (q (w 0x247a37fc4fb156d 0x5fc49547038a02 0x1c561888aba8e1b 0x2a02390c4fd1535) (w 0x13fc56247318622 0x1cd62868aae8e67 0x2ab23aac4fb15b1 0x13ec55c476f8a02))) (q (q (w 0x17ce28085f28ee3 0x25b23c1c50115bd 0x24568478b931e 0x195632a80028f1b) (w 0xa32bc6570005 0x193c001464d8c9a 0xe32880028c9f 0x62a328c6830315)) (q (w 0x1a1c0c546838d0a 0x1a1e344818a8d0b 0xc6a0c5c68b0315 0x1b5418d46898da2) (w 0xd9637083648637 0xd92323c7970c8d 0x1c8c33743658ee6 0x19de39186768cdf)))) (q (q (q (w 0x1c9a338c6cd0ce1 0x1dec36d468b8ef6 0x1a3e3bd868e8d9b 0x1b9234bc77b0d2d) (w 0x1df432646d18efa 0x1a0e3be86828c9b 0x193a344c77d0d11 0x1dac342464f8ed6)) (q (w 0x7363b581cc8d0b 0x1bda348c74b0d21 0x1d2c00146d58e96 0x1a1e3a586868007) (w 0x19d218dc74b0635 0x1c5c32a46758e2e 0x1b6e38b878e8cab 0x1a9a34ec6bf0d39))) (q (q (w 0x1afc32b46a78d7e 0x60e0c180108caf 0x420c4c1890021 0x614008417982f2) (w 0x61e0c38010830b 0x420c7c18f0021 0x1fac00846bf902a 0x1b9640f80108dc3)) (q (w 0x4237bc8290021 0x1f5c0084717904e 0x1c9e41680108e47 0x423a5c8230021) (w 0x240cb40118f3e 0x3600681968013 0x149a007c00f032d 0xc542924197862a))))) (q (q (q (q (w 0x149e18a85288a4b 0x14920cbc533032d 0x14cc29345258a66 0x14a627f86b88a4f) (w 0x2a72047c50b011d 0x58439a46b98a0e 0x1dae2858acc8e6b 0x26523b9c97b1245)) (q (w 0xf823bdc3e5009e 0x4f41ec477d864a 0x25a44a284c90906 0x2bac4ab8aa51316) (w 0x1e460d6825e8f1f 0x2dc0c3834b0889 0x1b3e1be86ce8f27 0x176a3cbc5a50b91))) (q (q (w 0x16ec10681910b02 0x1e7e07a89f08b03 0x61a3ebc2950a61 0xc223f5c00d0012) (w 0x2dc2fc480985c2 0xf042ec4815888a 0x208e19088fc903f 0x206a413c35b1035)) (q (w 0x1b02414c5610ac6 0xe42e6482d91ce 0x1fb417d882e8073 0x23a606380c91193) (w 0x11fa477c6550d49 0x2b4a48fc62912e2 0x1ac414549238716 0x24ce2308a669257)))) (q (q (q (w 0x24d62fc84630bf9 0xe8a4a5c1410fd9 0xf9c1f0895b80a2 0x176c10685ba92db) (w 0x1d1455249718baa 0x25ee41f8841152e 0x261606980cd0cad 0xbb432c498f8286)) (q (w 0x191408684c6934b 0x43617484e301ea 0x1d5a4e8c6110245 0x1064471475785c6) (w 0x279e416830c91c7 0x2c6a4f8c9470615 0x106448d49f785e6 0x288632b86fc9237))) (q (q (w 0x3400780091329 0x28ae20c85fa944b 0x206a52bc0bf02a1 0x169448b4a5983b6) (w 0x2a3a48bc83f1082 0x88c4f84a5b8ade 0x15bc2ea85db0b46 0x299e2d2884093e3)) (q (w 0xe1201cc5a50071 0x4444184a6d808a 0x2a3418487d905c6 0x29ee1c583e494e3) (w 0x20c2540c41909a5 0x109c3984a9b85e6 0x2a7e57c8642953b 0x247a550c5a30c7d))))))) (q (q (q (q (q (q (w 0x20b4184491f8192 0x2a8e4a283d8905b 0x190a556c8c10611 0x81c2de4aaf8bca) (w 0x166455cc5a1156f 0x24c1ed852f1577 0x2fc2494abf891a 0x2b16064847e9583)) (q (w 0x1cf248fc2af123d 0x1b6c3a44ac98db6 0x2b360ff8acb8b62 0x2b46341873b0ad1) (w 0x2a5a56cc0511329 0x180429188df136e 0x2c9c0568994936f 0x134c02a8adb8922))) (q (q (w 0x2b862178adf899e 0x133451a8b2d1329 0x2b96300896095c7 0x2bce2d785ad1035) (w 0x2bde08a81131329 0xcda57ec6610f3d 0x133a36fc6570dbe 0x2c0620c8aff86ee)) (q (w 0x25a4379848307a2 0x2aea581c957122a 0x15bc3774abb872e 0x2c2e20c84909613) (w 0xa8c586c5ff0c69 0xa6e14d84909623 0x2f2589c5ff03ad 0x29e09a8131014e)))) (q (q (q (w 0x175205ec02d0929 0x5a44ac413187d6 0x2c6e3c0842a962f 0x145a53ec37d14f9) (w 0x250423e84c30792 0x2bac48a89691316 0x1a44ec4b2392ae 0x2cbe0e38568964b)) (q (w 0x2cce4768b318c4a 0xbec4188247105d 0x2c8e2108b22966b 0x2cde2cc83770985) (w 0x2ce603e852b0832 0x289259dc3210975 0x5bc1844b3d846e 0x173c0e08626967f))) (q (q (w 0x2c42244b418ace 0x16c25a1c493091a 0x2d1631f864303fe 0x15422d8c7470b61) (w 0x2d1e19f87478ae2 0x287a5a4caf51089 0xcfc5a14b4b8ab2 0xcfc2a84b4d863e)) (q (w 0x2d4618e837e969f 0x17525a9c52b168d 0x175a5aac36b06ce 0xc325abc5d906e2) (w 0x2d4459c4b598446 0x18fa59cc4bd0a56 0x25da5a8c5a308a2 0x14ac47e4b5b9692))))) (q (q (q (q (w 0x120400c83d896bb 0x14ac2cc4b5f8662 0x2d8e26f8b5a96c3 0x67a5b2cb050a39) (w 0x18ac0de8015050e 0x15841b283d70a8a 0x20ec348831b07e2 0x6f64688a311066)) (q (w 0x9a436d82ed0315 0x189432081c70ac2 0x1bec216860114ee 0x20ec2d184e9037a) (w 0x25e446888071066 0x113c48a86f315d6 0x25a423e8481013a 0xf42143c32f12ae))) (q (q (w 0x195a1b2c3ab0752 0xf443d0803f00c6 0x17541f5841107ae 0x290a348c8071066) (w 0x195a5b3c53b07d6 0xf5c1e8803f0032 0x2da43488b6696d3 0x26c4240847d013a)) (q (w 0x20cc4038837065e 0x18942ac85610db2 0x6f437d842d0c02 0x113c04e828706ca) (w 0x2344379847d0902 0xcbc4ab891512d2 0x2d8c42288331076 0x23520dec9b1106e)))) (q (q (q (w 0x15c44b88b5d1236 0x10b2143c31d063e 0x1a4623e8481013a 0xd441f858b0792) (w 0x20f44218197050e 0x29da143c3eb0b46 0x1be414386011662 0x1b6c33f873b0e52)) (q (w 0xfc41f684e50d12 0x2d8c42288331076 0x6f42df89b1106e 0x1d0c4ab88d112d2) (w 0x334464428795d6 0x25045b240cf819e 0x41c0a848c9922a 0x1bf248dc13b0fda))) (q (q (w 0x120404e842d16d2 0x2bfc2c54b3188fa 0x106454a852b107e 0x2bac3a1895711a2) (w 0x2a5619288431072 0x2bfe01a857111a9 0x23225b3cac31631 0x20fa143c9b1050e)) (q (w 0xc941e48aff0b16 0x1ca437c81970d22 0x20ec1f886db0cfe 0x210c2d1883d1066) (w 0xfc41938b309193 0x189431e830a95ff 0x17542ec85590446 0x191c36583eb0a26)))))) (q (q (q (q (q (w 0x2cca5b5c95711a2 0x246a599c95711a2 0x246e05f815300ba 0x20fc1c080cf0cad) (w 0x246c1ea837716c2 0x2ccc31d8a9508fe 0x1f641988b6b0a3a 0x1be427681970d22)) (q (w 0x1b6433f873b0e52 0x136441d86890db6 0x210c4a0883d0b7e 0x24543798aff1072) (w 0x20cc403895712d2 0x1cec59940cf89d2 0x246c1eb43318d12 0xfc4193851d0902))) (q (q (w 0x13a430087d90662 0x20cc41d80cf09da 0x20dc5b18839108a 0x25a40de85bf1362) (w 0x24544a086f312ae 0x1352067c4e5050e 0x1a420dec10f073a 0xd4c18d42878f02)) (q (w 0x1a4420c86fb00fa 0x210c419883b08fa 0xc8c21a807c9237 0x2cce08384d2952b) (w 0x2cbe3128b2f0c51 0x7ba5b5c6890e76 0x14842cd820105ee 0x135420c839d0bd2)))) (q (q (q (w 0x2b0c3f6810709a6 0x17542eb83eb0a3a 0x17340fc864096db 0x17ac131818b0b5e) (w 0x159436d87290a4a 0x180453b8b410c4a 0x25e44ab88d10ebe 0x16be55289ad15d6)) (q (w 0x2d062e4863b0c49 0x210c48d832511a9 0x20cc41d85850b5e 0x20f44ab8969100e) (w 0xc161828a7696df 0x7cc0c5892f03bd 0x65c4bd858d0702 0x20fc2d285cd060a))) (q (q (w 0x1d0c403883b16de 0x2a944d68aeb12f2 0x1a642ad87291082 0x159c2b281cd0db6) (w 0x13a42728b410ab2 0x255c46888331076 0x250428e8aa5135a 0x159642083f3122a)) (q (w 0x15922b3c10b1329 0x211441b89b1019e 0x10642fb40cf96c6 0x17a429085508acb) (w 0x17a40518428925f 0x2d4c03e4b418bd6 0xe442cc4b6f8876 0x28dc2aa4b718b66))))) (q (q (q (q (w 0xe7408589950696 0x272a5b9c4cf09a6 0x2db65b68b730b66 0x135421e810f1329) (w 0x15441a58b73899e 0xf441bb8b6d0a5a 0xd4c1f8855906b2 0x177c30083310c4a)) (q (w 0x23443af88331076 0x24544a086f312ae 0x2b6a5b6c53b0b7e 0xc7419083930976) (w 0x2dbc54484cf09a6 0xf1c5b688430876 0x20e406784d9108a 0x1f6427284e916c6))) (q (q (w 0x7f41854b6d89da 0xacc0c582ed0c82 0x2dbe403883b0a26 0xf5c1e8803f0711) (w 0x2d0429e85230713 0x19fc37386f916de 0x158c2b081cd0db6 0x20ec53b86010c4a)) (q (w 0x1d7c32386cb1066 0x2bac4bc895711a2 0x139427489150de6 0x2dbe1dd808a8a7b) (w 0x19c32b80c10f75 0x144c36c8141027e 0x201c419883b07e2 0x144e00984e509d2)))) (q (q (q (w 0x144c5bacac30a39 0x15408587ed132a 0x133c26980ef020e 0x13b43ec84d90876) (w 0xfcc29e83308a27 0x13a4419883b07e2 0x20f2198c60109ca 0x11cc4228b6d0a7a)) (q (w 0x24544a085131086 0x20e406786471226 0xc142e6453d96c6 0x210446f85af0b4a) (w 0x1804198851d0a7a 0x13a427285131086 0x211440388331076 0x33c2398b631072))) (q (q (w 0x255c46886471226 0x2a944d689151282 0xc1621e8994819f 0xcc61d883a90b15) (w 0x33e4228af5019d 0x1cfa29ec43b15bd 0xe4454a45af8cb2 0x33e067897691bf)) (q (w 0x2b7e516810f09f1 0x190c5b1c93f0a31 0xc244a1851896db 0x23541b9848c96ef) (w 0x2d025bcc07d067e 0xc7c56f4b7b8f02 0x10ec03e839d063a 0x2df60878a2c95bf)))))))) (q (q (q (q (q (q (q (w 0x33e4228af5019d 0xd4103831d0b79 0x2dfe2958b610b42 0x2e062ab836b0aa5) (w 0x257258bc2e1162d 0x45c3ec87ed09da 0x19c4ec495d8222 0x2d841db837e9707)) (q (w 0xd2c2494b858a56 0x2cee18e8b3a970f 0xc32356c6ad027d 0x2d42234b898d82) (w 0xb8c3204b8b89aa 0x2e3e1b98970971b 0x134c2fd80ef12c9 0x2e4e17188c49723))) (q (q (w 0x2c2224b958446 0xcbc23e4b97873e 0x2e6e20c847c9733 0x20f25cec6210c85) (w 0x16b42e44b9f91aa 0x15c44b843ef87de 0x2fc5854ba1863a 0xc225d2c4c51747)) (q (w 0x18d458c8ba78546 0x2eae5538a789753 0x91c2cd81d90595 0x2b5c418882f0b46) (w 0x1fb458c82f705f6 0xc8a56bcaeb0d6e 0x2eaa5d6c4f109de 0xf0455b4bab960a)))) (q (q (q (w 0x210255bc5990b42 0x12dc19146dd8dba 0xa8c2ff8632975f 0x1b2c4bc83090c86) (w 0xfac28d87250e36 0x1a640f0471b93e2 0x1b2c0da46998d0a 0x1fb458c82fb0c8e)) (q (w 0x15bc38d41b5960a 0x27c6478851a8e37 0x2ec61c486e30cfd 0x1bb424e832f0752) (w 0x175a376c45307e6 0x7244d183b50b76 0x2bdc0d784d50322 0x15442a982fb0066))) (q (q (w 0x2b242b54bb38ade 0xd8427284e91593 0x173428d851d038a 0x24544d689410b92) (w 0x2ede2d28bb5954a 0x17a45dcc63b0b15 0x134c26a841906ee 0x2eee27687d9020e)) (q (w 0x19125dec48509a1 0x13b4174851b127e 0x2efe01981ae927f 0x154259ac2f71669) (w 0x21025dfc553177e 0x2f061f583f314b6 0x1b2c53c84971751 0x2c6432185ff0c8e))))) (q (q (q (q (w 0x2c1458ccaeb12f2 0xcfc25b84929753 0x2f1624b86349787 0x10f421b8a611495) (w 0x15442a98033132a 0x48c2318a4a978f 0x175449d8bc98ade 0x13541ce8bc70b26)) (q (w 0x2efa49dc56f09a6 0x154c0e58639052e 0x133c1c88322978f 0x29841b48485096a) (w 0x15442a98033178e 0x74459e841494c3 0x164c5e5c5d70baa 0xc7c1908617099e))) (q (q (w 0x48c52586391792 0x18ca5e6c56f14c2 0x242c234830d0546 0x164c2eb85d50446) (w 0x16cc20785d4979f 0x14744a18bce97a3 0x111a5e7c4971586 0x133c05a845f175e)) (q (w 0x164c0988bce888f 0x1cd43d08bd1088e 0x2f3453080ef092e 0x33c1e3856f1276) (w 0x6b4124882e8263 0x25421289950bde 0x19fc34586490a4a 0x2b842ab8837064e)))) (q (q (q (w 0xc9400e80670896 0xe7445c83d50646 0x168c2cc83770722 0x15642ba85c907de) (w 0x201c419883b178e 0x111e1f9853b0b0a 0x17bc3c1824b1061 0x19fc3248425019a)) (q (w 0xc9c00e80670896 0x20dc45c83d50646 0x134c24683770722 0x201c419883b099e) (w 0x18ec150432787e6 0xfbc19384190bd2 0x15642ba85490b92 0x25144ab875f019e))) (q (q (w 0x250432f8aa5135a 0x1a2e29083f3122a 0x11d419384e90249 0x133c1bb88b9064a) (w 0x17fc23188370bd2 0x292c318831f15c2 0x33c22385210d16 0x25144ab875f1086)) (q (w 0x245432f8aa5135a 0x111e24b8b74864f 0x4c442083f3064e 0x120a098c9151282) (w 0x2d12193c425019a 0x1d2433f84e50c0e 0x1a419386550c92 0xf641f883ed00ce)))))) (q (q (q (q (q (w 0x2b6c41b832f07a2 0x133c2698377073a 0x161440388331076 0x1d26553847c8d17) (w 0x106441e8837065e 0x24ee2d985988f07 0x292c530c5790645 0x210c345878315c2)) (q (w 0x14bc5b885bf107a 0xfc41f68b828d17 0x11f41e883d9083a 0x2b6e1978b5f064e) (w 0x2d1625b84b50645 0xcbc56d8b0108f9 0x1a2c24b8b45106e 0x201c419883b16e2))) (q (q (w 0x1a2e297883d1086 0x4ec28e86ed0a35 0x16141978b0307ae 0x24544a08aa5128a) (w 0x924324413b87e6 0x18ec417867f0bda 0x147428d80e10952 0x106421e862f132a)) (q (w 0x19c24684930f76 0xf5419283330652 0x16641bb839d1172 0x15642e483ef0b46) (w 0x20cc41d8ae11496 0x111c1f98843100e 0x21041f9813b106e 0x4c441e852f0d16)))) (q (q (q (w 0x25e44a289ad1282 0x2a9448a89690ebe 0x20cc41d895715d6 0x4c641c81b5019e) (w 0x16dc09dc05303dd 0x1542223c5990b42 0x15d45a7468b8aea 0x139424c85169603)) (q (w 0x15441b486ee9607 0x12640338b24969f 0xcbc1938adb07b2 0x29e256dc3ed07e2) (w 0x264c2778a4b092e 0x15bc26c8ac30e36 0x11b452544ef819e 0x2c962b781231327))) (q (q (w 0x22ee23383bd1175 0x135c2da82d70275 0x2b6c1bb85990b42 0x20cc41d88370f06) (w 0x14bc41e8843100e 0xc7c2bc8a4a8277 0x1e0c524829e8f07 0x14bc5b883c70276)) (q (w 0x25144ab8969019e 0x136415084ef154a 0x146209dc9151282 0x250409d84971586) (w 0xc2209dc4d9122a 0x13be17186431622 0x4ec42083f3057d 0x20e40da813109b2))))) (q (q (q (q (w 0x4ee0e88a248263 0x2d5a15fcb8b099d 0xa6a524c2a316b2 0x18e42a98bbf085e) (w 0x1e0c0e58a4b0dde 0x2b0c5da429b8ade 0x14ec30e88331076 0xc16182848c96af)) (q (w 0x2b225acc2e30611 0xfcc5ab4ac9838a 0x33c1e3829b1082 0x2dd608584d296bf) (w 0x2dcc1c98995087a 0x21042d28b5e9707 0x2d7e06783c70536 0x13b45c5cb830fb1))) (q (q (w 0x15bc2a8834b14f2 0xc2a5d7c0cf0a5a 0x5745d74bcd85c6 0x15bc5a78b450f76) (w 0x2d7c24b80cf078e 0x2ed25afc83f0a5a 0x14ec30e88331076 0x169456183f3019e)) (q (w 0x2d7e41f8b5f1082 0x18c419084631511 0x19c3244baf9496 0x2f3e4d38b15013e) (w 0x18bc0ac80051715 0xe94303867f179e 0xc8c05f85e90bde 0x123457084930832)))) (q (q (q (w 0xcbc1998329106e 0x2ebc2ac8541064a 0x201c419883b0f06 0x28c429180cf078e) (w 0x2d7c41e89570ebe 0x17aa5c5c83f1086 0x19640ef86090486 0x2ebe403883b0d3a)) (q (w 0x1b6427286070c7d 0x17340f9855f175e 0xdec55e858d0b92 0x25ec1f985a50702) (w 0x148c419883b1082 0x1d7c473877f0e9a 0x20fc575874312ae 0xf245dc8b40975f))) (q (q (w 0x1cf437c89af065e 0xfb427286db0cfe 0x148c28e8a7907e2 0x1d7c51888e70e32) (w 0x2b0c575874312ae 0x2ebc2df8b8b092e 0x20cc41d8b5f107a 0x20e442180cf0c3a)) (q (w 0x2b0e098883f036a 0xf425afc56f178d 0xcbc38386f315b6 0x67c32a869295b7) (w 0x12041c081bf003e 0x15042a383270ed6 0x20cc41d832f15b6 0x67e3838523100e))))))) (q (q (q (q (w 0xa6c42085a516ad 0x14b406783c71782 0x1cf44d741bf907e 0xdec24e84990db6) (w 0x20ec1978adb033e 0x67e29188071066 0xccc24980bf179d 0xfc42a0867f064a)) (q (w 0x146c3038559074a 0x17a42f78a4b0646 0x1f6420c846102b2 0x20dc3c18bad053e) (w 0x1c64518875f033e 0x239c48a89570b7e 0x6fc41e8523175e 0xf1c40388331076))) (q (q (w 0x20fc42180cf0c3a 0x125c355419f89b2 0x4c456184d9033e 0x292a098c1b51072) (w 0x77a0cfc31f06e2 0x17a20dac6510d2e 0x2c8a0dfc9570ebe 0x4c426f8843154e)) (q (w 0x4c426f8ba88537 0x2a845e5437b819e 0x18e42ff86170642 0x1a5e2b781231496) (w 0x1a5c42083f30541 0x1c641bd83c7169a 0xa6c41b88e70efe 0x33c09884bd09be)))) (q (q (q (w 0x4c1f887308543 0x10cc0b189950be6 0x7b431f83230c0e 0x168441885a30b66) (w 0xddc07f80f90b32 0xa7c20c8a7f098a 0xf1c403883b0f06 0x239c3bf80cf09be)) (q (w 0x210c09889150d52 0xfcc28a46078a5e 0xdec15086071082 0xa6e098829b106e) (w 0x146a150cba5027d 0x239c38c837b960a 0x181e1f9837a8a2b 0x80411d46978e32))) (w 0x1d5e3ab85ce8d57 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(26,1094505017351143598),(28,508965588073840688),(59,508966138500857936),(60,113810124980367),(62,1094503916161794222),(67,423386749323591750),(71,10551929453568162258970),(73,1040450275608510671),(83,66498742345067554189582476),(94,968389378673074311),(103,136351119556687),(111,1121528814205984976),(116,13097638698481107927106),(132,707150362641645626),(134,3984920108318981578781),(145,1121530463808970968),(146,508958441114107983),(152,1089966773644247119),(157,833264898989736108),(188,80273610948643),(193,91819019944070),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(203,194621209362531),(207,1121529362619441353),(208,1324114368224616454),(215,819750800968704134),(216,3468402265405383770141),(217,1035927981128999046),(218,247605539200120032794440384522),(222,1058466873409249419),(223,522480785271013458),(229,1121523315976634537),(230,14647165200672710262850),(234,136905573990569),(235,4280153591239116816464),(239,1342104577746755594),(240,1342130966025822218),(244,1062978718233223343),(247,837765199746654346),(248,1053944578930204810),(294,11289668611578937106450),(295,11289920813158069854226),(296,11289920815357093109778),(303,837769598330101906),(309,16617053857906804222971012032785301525),(323,3813582614325309221811945441273082303073534018),(333,8929282596346788560975),(335,8486475169637500305608),(336,57494912121699336083321736398595416090),(351,8929215044004330766538),(352,120410080493651),(364,15705358563),(386,66196658585723573055340678),(387,175925820325936),(397,14794739153262386675778),(403,103367400751573946060759059),(408,1630361895557636173),(411,12027736546106405347334),(434,12322848430735546228806),(445,1585362732655018064),(447,8707921672962785788108),(450,12175256455500821782538),(451,12175328513094859710474),(452,6775141880085588885621298107613254),(473,9150666051479267770566),(503,1657386792259280973),(532,12470404365078758055954),(533,12470512451469814947858),(534,12470512453668838203410),(547,71032730754029767500349595),(568,73752592532275843088703636),(583,972895731106103367),(624,936862535235461255),(631,114859759901112006355673120),(634,14832844956),(635,12987016786332369551377),(649,58491833185387998499711103828050509903),(650,95663820603472),(655,12987052814029340016665),(658,194620672491619),(659,194621209395299),(660,14362468447),(662,16242262243),(663,16242229475),(664,837771247731761298),(670,8966108532151884112046),(671,238048025772061),(679,133056142303399),(690,134156727894099),(691,8080457616942011859078),(692,13282160193960348811304),(693,13282196222757367775272),(694,13282196226605859799080),(704,614091106010991057466671333576),(718,8670987641972487217325),(727,13318999609771288756258),(728,14610325769466728251436),(744,12323366345242449625158),(761,50033148035103),(769,13872496542212319518776),(771,12987291516355402760271),(775,13724918087124272185396),(791,968369587530842145),(803,3539038),(804,14351864145614343323654),(805,8486466158039661658246),(806,14499438098204019736582),(807,14647012050793696149510),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,3449143),(814,3023169),(815,3514655),(816,3547451),(817,986403780672577675),(823,3514649),(824,3547417),(826,3318043),(827,3514653),(828,3383583),(831,14315123807345938333762),(832,423388948615282714),(833,14499591230488700059682),(834,14647165183078376472610),(835,14794739135668052885538),(836,14499591248083033849922),(837,1121523315976511686),(838,990912324880752787),(839,3186983),(840,6937420966373282454330931436748870),(842,423371354281492506),(843,15200900805200548954191),(844,262473513392650549699564290058),(846,3350827),(848,3186995),(851,3350835),(852,3514715),(853,797232803033186448),(854,28413151322158912619364374),(856,3547447),(858,1288059732078305294),(859,3416379),(860,27808651491856696322809878),(862,11437373169657520209951),(863,80273610948675),(867,13825720415),(869,3547457),(870,3187015),(871,826976288808761382545797021775),(872,3219787),(873,12987291505909908037712),(874,3285329),(875,113811131588641),(876,15052993570294320398402),(877,14942313105852063088706),(878,8855220833398968475727),(879,2068998919981883390543564107759622),(880,711649014735487006),(881,3187019),(882,1035908187906162790),(885,70126220951341723301773511),(886,3724378273398822608777682880220715022304272450),(887,8560329705974331457736),(888,10551947470165694996502),(889,3514703),(891,1089951383434608754),(892,3187027),(895,190221619118106),(897,1288079525166702606),(899,3514711),(902,282280554095039643588122443794),(903,208923651702844),(904,71032878368518053767520456),(906,262466865186225991416331452422),(907,1080944184179867760),(909,75264524642037391272935456),(911,1121523315976364201),(912,3247018814125625311254),(913,702641815480746012),(915,1116972981198831736),(918,34156139369264188121284678),(920,2028466290842674116885172300431366),(921,3246987288378746650656),(922,396360199998488593),(928,3383659),(929,3416427),(930,3481963),(931,1085494518957547718),(932,12618356624435381420102),(933,1053922586415644778),(936,36574175489444981777236024),(937,1612413468148555846),(938,6107627552),(939,4169432579004030124064),(941,3383667),(942,3416435),(943,3449203),(949,396364600662482975),(951,3246987262537337356310),(952,3394610785512663023642),(953,9150548933140145455136),(954,1121529913046130869),(957,62871780481830026556358790),(958,114363102478407),(960,12507342888122402275394),(961,1121529364297220297),(965,529890930916863476570406436878),(966,71637378225854510466957447),(967,232760233658150531925342208031),(968,69822329082286605218234503),(969,69823509818040105039192202),(970,2809950),(971,1657386792460812368),(975,1414180314733232157),(988,80273610948632),(1003,837771247530205330),(1013,810746350761476242),(1028,1441184320109936669),(1030,819735405792378934),(1032,837749804301860922),(1034,73753441132045579415355603),(1037,2028448957264014187371642338213922),(1039,1085489020191482032),(1041,1117026313418981581),(1043,16617155289764583561958767352223170594),(1044,20106703344301110340738612848971055138),(1046,51681073496096),(1088,117661569892447),(1114,1094495120471548102),(1115,1504246261309063238),(1116,1504264403250921542),(1117,14832836817),(1118,113813011112078),(1119,3383655),(1120,2629919),(1121,11843233051280771596310),(1122,51681073430560),(1123,136355548889177),(1124,2219309479973021544785697662579515550937730798641958477900),(1125,932357836364718222),(1126,932357836364963985),(1127,28411823012470417455759374),(1128,3449209),(1129,3088705),(1130,1094503917638443206),(1131,1544786355409322016),(1132,3088737),(1133,1697908742471417888),(1134,193519952723999),(1135,8966176086145422131374),(1136,8486484160886587252763),(1137,134156726853715),(1138,13023824671998182866958),(1139,3383390),(1140,95663350292503),(1141,232760535631337505000222089233),(1142,544999332895195192),(1143,11326598117525976858630),(1144,2891870),(1145,51682952740896),(1146,36574286196931022469922886),(1147,3383611),(1148,3481959),(1149,1914086473058533414),(1150,1117026313418997970),(1151,544992735825428536),(1152,4464634545523806421080),(1153,3088695),(1154,1058466873409683663),(1155,1589837196700745816),(1156,936862535235330183),(1157,119311240405195),(1158,977397681265098894),(1159,8892366588004559020166),(1160,116562259992721),(1161,3547423),(1162,3506270),(1163,8855491093357210075196),(1164,113813010628679),(1165,465545327549641549699088304010208299548742),(1166,86441664500191847218667534),(1167,299616551824215101230518034457),(1168,14631026783),(1169,69521315265630145689002184),(1170,111225640025567413313937456),(1171,124523824041331083014701088),(1172,1094477525801844870),(1173,1950089428668399638),(1174,1396182408629731366),(1175,111834198644043773251575890),(1176,995413729243439254),(1177,133605831188693),(1178,133605831123122),(1179,2629947),(1180,265743167696224287),(1181,1085496717980836042),(1182,1044962122311065775),(1183,3984920102270660771869),(1184,3514721),(1185,2892097),(1186,3481935),(1187,176478864769084),(1188,119861130018911),(1189,86444616281004057234194446),(1190,3383643),(1191,2892123),(1192,2842939),(1193,2580767),(1194,1040449725382910154),(1195,3440734),(1196,3468402265405652336672),(1197,1053962173263995023),(1198,106393552642260450390294616),(1199,3383607),(1200,4464634531777025081376),(1201,2213861520664204410902),(1202,1414228693312036890),(1203,1292563883072208918),(1204,3449175),(1205,2810143),(1206,8634058125577939419334),(1207,3383639),(1208,1085496168627699916),(1209,2547999),(1210,1117010367546597430),(1211,95663820603480),(1212,3416445),(1213,8855491093357478527050),(1214,1040455772629418119),(1215,1715922041469272096),(1216,119308689326172),(1217,1094504467595583658),(1218,123615875086320927760375818),(1219,3383631),(1220,2892111),(1221,3416411),(1222,968388282987126926),(1223,67962582286409492337299852447543574538),(1224,990912328639307915),(1225,9187582063672540504280),(1226,95667310641286),(1227,14362591327),(1228,126454441230431),(1229,8633787858466026315806),(1230,8929278060856559296542),(1231,8929278060856559296607),(1232,711649014735487071),(1233,132505111175335),(1234,15089887045795744907298),(1235,423355959239426062),(1236,132505715417264),(1237,8855414550312466382990),(1238,3481969),(1239,7302553858654636807934968194465862),(1240,136353804566617),(1241,131957301846188),(1242,131955691233424),(1243,36574249303445074409619530),(1244,1040445877024571527),(1245,1053962173599539338),(1246,8634058125027579117706),(1247,8634062630277010899082),(1248,833263249520951440),(1249,209460992081952),(1250,522468138336845856),(1251,3984978658963636174908),(1252,3039601),(1253,986406530055766216),(1254,3039543),(1255,36574286102342783025283097),(1256,9187573055923462799573),(1257,113812742193233),(1258,34758794281953104350126106),(1259,14362001441),(1260,2028448957264014187361744988487686),(1261,2028404384168011861222355525255174),(1262,1693419988129865753),(1263,1116979576859156510),(1264,35063091961344752762634262),(1265,11806880024777397297184),(1266,1697955469567909910),(1267,51680804995104),(1268,936862532081139847),(1269,1666398390298755122),(1270,36573843362457421347078166),(1271,16643465271),(1272,51683221176352),(1273,711635265403674654),(1274,1085484072456282316),(1275,12282347581),(1276,208914994389021),(1277,129758144315491),(1278,423369154989801494),(1279,1715904447336824858),(1280,129207784136843),(1281,1058466322848465038),(1282,129207784038539),(1283,129206240657503),(1284,10603978776),(1285,100066162106422),(1286,13651108582383788974135),(1287,11678236767),(1288,990912328639144083),(1289,128653464518751),(1290,11585073225236054728730),(1291,1103514963975757970),(1292,1085481323140268174),(1293,13355960682153647882282),(1294,1950091627960090666),(1295,132506722107501),(1296,12507189738243388162054),(1297,2028463814962558657141726528421898),(1298,98967724851368),(1299,1058466323049865370),(1300,1711429987989159996),(1301,134156727500883),(1302,1094495120404332698),(1303,1657386792460615728),(1304,3449191),(1305,1040449725315760270),(1306,114363102093451),(1307,118211594215559),(1308,121510599164104),(1309,968388282987135177),(1310,118211594494102),(1311,120410617782426),(1312,7933050326129072193686),(1313,9150670557827942711496),(1314,968389382498336903),(1315,8080651300866335768730),(1316,11807001704440171798560),(1317,1121529363693240532),(1318,542282724681472225721445466262),(1319,136904768684149),(1320,101717040849064),(1321,9187577558973267247304),(1322,16616688732438838669006218255830958086),(1323,720663361889615895),(1324,145657470096019569166547312004427082432546),(1325,9187564044875917402320),(1326,12215238713),(1327,13825851487),(1328,1121528814004502732),(1329,3023201),(1330,1094495120471548054),(1331,131953073168491),(1332,1094498968963555482),(1333,1058466322915647686),(1334,12175256455500821782571),(1335,10551929440923711389721),(1336,11806902591160421122080),(1337,2842911),(1338,28411933701941508876410894),(1339,544998783139381304),(1340,51683221241888),(1341,986402681496641678),(1342,3948026620722459328591),(1343,6107578442),(1344,120960977158227),(1345,127007620407462),(1346,1099011915513651410),(1347,1292566082363932698),(1348,8634067138824709456076),(1349,232749654376493142173167042574),(1350,175925618802717),(1351,1085496168627806416),(1352,7505387856700126030729720984199195),(1353,32644465531862044113453116),(1354,8966176086145489240238),(1355,1630365194696540234),(1356,1121528813870252208),(1357,12282347578),(1358,19109680905699008494701080303833989126),(1359,63777983397948),(1361,15680155844453767626766),(1362,3473502),(1363,11677671511),(1364,132505111232617),(1365,932356186828890247),(1366,157783945576480),(1367,14020043460559512240179),(1368,86441664356061815668711446),(1369,64987548258139110620332170),(1370,1040449725517127830),(1371,1080993118353596618),(1372,8855504637700056121546),(1373,8855495625552529318092),(1374,1657386792527913033),(1375,4908937406334923089315875564150988),(1376,118761685827607),(1378,103366625961301253300871193),(1379,1292563883072307222),(1380,2434149150677748508063339809095729),(1381,2271899778577775247328590166507564),(1382,2271899778577775247328590166507581),(1383,1657386792527921231),(1384,2271889873848535090615370251567138),(1385,8486466158589753508040),(1386,12986931214640310984736),(1387,71032730614370344121368606),(1388,914326391666892934),(1390,11678122017),(1391,73450914506719294454612107),(1392,8117553799512282800302),(1393,66196474086762586370695314),(1394,4464630028177397710880),(1395,968389382498762887),(1396,3468397745861227175958),(1397,3407966),(1398,51682952347677),(1399,8966176068551625236614),(1400,95663350341655),(1401,2292182186367447838471540521107490),(1402,11677933657),(1403,986383986577334406),(1404,3121246),(1405,63778922938460),(1406,1950108670390321181),(1407,3813882065134348640283395988509286263924736034),(1408,1121523315976626377),(1409,1585318751720087632),(1410,1425441),(1411,226507180834876),(1412,75264524642109967228846280),(1413,118761685434451),(1414,136903694680181),(1415,9187577559523492823249),(1416,136903694131257),(1417,9039413562256181133392),(1418,423355959239458838),(1419,3468402265405585227805),(1420,9187262226725739954206),(1421,2312442308819152052944432278290450),(1422,486439341250773017),(1423,1585381974108504096),(1424,423370803921633306),(1426,9187568552323835470040),(1427,118761685926023),(1428,14362722393),(1429,51683221241881),(1430,114363102478471),(1431,931039717331005828323848421448),(1432,31243321877580584061201579937868077580969868541986),(1433,990912328638914717),(1434,95668182868019),(1435,856725842479827993193997885522),(1436,57494040027610030316928122996459798619),(1437,16644776141),(1438,8892141388779387945105),(1439,175925887434777),(1440,916177787583101432530488442964),(1441,8929206035155875692742),(1442,136903762043084),(1443,1085494518957662409),(1444,16644423769),(1445,132505110683753),(1446,8929264583050610270409),(1447,8560329705974532849870),(1448,1711498156703391827),(1449,8966203116541158547657),(1450,132506990485703),(1451,616563961450178025523356762143),(1452,175925820325920),(1453,136351119556700),(1454,9150679564477508780242),(1455,9187564043226314375342),(1456,1094504467595583690),(1457,1715923141249400864),(1458,1585362732654985296),(1459,11677442081),(1460,67963555842068352477073370509482319890),(1461,511804786775564539325184919369362346410050),(1462,4280068014049029750816),(1463,62871706699349633019265160),(1464,1085496717980950733),(1465,66499000721093871629738118),(1466,990912328638898323),(1467,3468402265405652402208),(1468,8966176092743297286318),(1469,503637179181652529255754080857739783372866),(1470,8966104026352293486731),(1471,8966198612941531070638),(1472,127008761258150),(1473,66499000721095520897179782),(1474,73450951463264434129682638),(1475,1040450275608019079),(1476,226503153811488),(1478,208914994790459),(1479,8892384605151780503753),(1480,777500098112323837167787278395),(1481,51681006321696),(1482,97313087774752),(1483,65894353330339971014951115),(1484,103366958029716727928602703),(1485,12618523257621661278278),(1486,14020070482157679116345),(1487,8966176093291911954534),(1488,1085496168560591049),(1489,118761684885527),(1491,175934276075552),(1493,95663820603479),(1494,121510733349021),(1496,3724368744495445259213762556098501381221564482),(1497,5050916749138885350007704244306079),(1498,2434168959531839662613466974797856),(1499,2434168959229608207709809681121312),(1501,61484137582088693420868840566637215837),(1502,66499000730108219589451930),(1503,8560329705972183711912),(1504,75264266387690183830675535),(1505,1121523315238314134),(1506,136905573728345),(1507,9187523510829668040878),(1508,9187568552323835429075),(1509,4888645092303893786712187977760942),(1510,175925820260384),(1511,64635618037158752941802229663168380934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a862bf81930c31 0xfcc2d285e103ad 0x29f41be884112f6 0x20fc421813109be) (w 0x1042d489d883af 0x16442c583330652 0x15bc41e85230a82 0x28c43a186ff03ae)) (q (w 0x2bac20f84270d52 0x20ec53e891512ae 0x210c06788071066 0x4c426f883f06fa) (w 0x2f2c42041d78ab2 0x185c31f85a30b4a 0x18e418f83210bfe 0x239c3bf8a4b0c62))) (q (q (w 0x137c41f80cf078e 0x75e14d81d70262 0x1d5214dc41f1539 0xca624b87bb02de) (w 0x2e62098c13103ae 0x5bc28e41d78842 0x75e3ca81d68667 0xda45a7848500f9)) (q (w 0x176220fc8d50a56 0xdac2464a9d87d6 0x8dc3d04ac380fa 0x2b6e1f583f50bb2) (w 0x1eec0b789f71389 0x72c5df49f78546 0x2b0e21d8ac29647 0x237e2ba88df16fd)))) (q (q (q (w 0x2f1a5bfc4410bf9 0xb8c38d4b8b8a56 0x2e661b78ba08e37 0x2cc14882d504bd) (w 0x31409f427384e6 0xf041dc84ce9743 0xc7419084b8974b 0x17dc2d28b129753)) (q (w 0x2f042b785491082 0xf1c2ac836b053e 0x2c4e24684d9107e 0x296c5d7c3bd0645) (w 0x13642674bb9867e 0x1eec25083329783 0x197c2898b2a8667 0x1eec47389150e32))) (q (q (w 0x4c41948839092e 0x23e44fd85408a27 0x20f4197847d0e0a 0x2a5420c839116c2) (w 0x1c1641c807d006a 0x17da4fdc3f30f2d 0x20f416c832f1736 0x1c1c4fd88410ade)) (q (w 0x20fc47389150e9a 0x15641b9862d0e0a 0x4c41948497019e 0x2cc2382c513106e) (w 0x494379870709ca 0x2cae1f9832f122a 0x125c24088e90f75 0x107c41e832f0f2a))))) (q (q (q (q (w 0x144c41b8131078e 0x2bfc564441f8e0a 0x49458185cd09d2 0xfcc2d289fb1656) (w 0x1bcc473874d0e32 0x2d923cac9150e0e 0x2d4423e48e9892e 0x23242c584e50792)) (q (w 0xfac1f685d50b46 0x20f45a7852111d2 0x20dc24b85df078e 0x2c0c59848e9907e) (w 0x1dfc50f863e9593 0xa1a57fc3eb11ce 0xfc41f68aff09ca 0x10642fb85ff1592))) (q (q (w 0x14ec19782d908fa 0x1d0c3ca884111d2 0x1c643bf86f30e0e 0x20fc473891515d6) (w 0x144c41b8705083e 0x201c419883b0652 0x33c09885df0c3a 0x23e42a04329892e)) (q (w 0x18fc1f58a1e883f 0x137c38c877f0a2e 0x48c2ff88e70a27 0x33c09288410ade) (w 0x2ce2382c4df0652 0x27ec2e4883f0b46 0x21043a686a907e6 0x15642b788e7122a)))) (q (q (q (w 0x137c09880cf078e 0xfc41ab83d091d3 0x1bfc22680a11636 0x20fc1be8a7d0b52) (w 0x17fc31f85a31672 0x1dfc37986a90c62 0x20cc41d88e7122a 0x33c09885df078e)) (q (w 0x23a438284df0652 0xb642b28a7c8e0b 0x27f44174565907e 0x181c4204295852a) (w 0x181e473871909be 0x14842a083c906f5 0x106426183770b32 0x15e42b2807d006a))) (q (q (w 0x137c06781310c0e 0x245435488e70e32 0x1c1441e89571462 0xc0c28d43c98ab2) (w 0x2cda181c3f30b9e 0x159603e84190be2 0x20fc53e8419053d 0xc0c42085790aca)) (q (w 0x17fc31f86430b46 0x33c09883c70792 0x1c6441b84df0652 0x1aa4473877f0e9a) (w 0xf262ac8705122a 0x181e47384df0d2d 0x137c2b28b671491 0xd5c58d46978262)))))) (q (q (q (q (q (w 0x1c1628b83d1089a 0x17743d081d11679 0x1c142eec3eb07ea 0x29f42d486ff0142) (w 0x210434b883f06fa 0x18fc32185a30c0e 0x18c431c85ff0c26 0x1dfc37986a90792)) (q (w 0x239c48a86c10e32 0x4c42ef88331076 0xf2626f8329019e 0x127424c83790db5) (w 0x1ca420c847d0986 0x177c2c285270bee 0x6c4ec43798a42 0x108c1f883ed0076))) (q (q (w 0x1b3c37f83d90836 0x1bcc26f837d14fa 0x106e19789150d52 0x21022b2c5790ac9) (w 0x190c2d185650606 0x20fc1bc85ff0c7e 0xcbc2a085450836 0x1dfc38386a91462)) (q (w 0x255c41e87190e9a 0x156447488e7122a 0x4c440388331076 0x33a181c4df019e) (w 0x1b721bcc3290c62 0xca406786390d2e 0x18fc2d186430d82 0x1dfc18183790bfe)))) (q (q (q (w 0x245435484df11ce 0x175423a85d08837 0x1dfc31f85a30a26 0x29f42d2884109be) (w 0x18fc20d883f06fa 0x1dfc37983790bfe 0xc0c26f88e7122a 0x2b0c58943038792)) (q (w 0x19fa1bcc43b0a7a 0x1fb4254819d179e 0x1eec145828d07da 0x20bc28c851b01b2) (w 0x18bc4ca8353107a 0x2b7c03e8b7913ee 0x196c40388331076 0x2fc593853d12ae))) (q (q (w 0x18c42ff843b0922 0x20e41bc86390546 0x239c38c83290606 0xa521e4c0cf0262) (w 0x2ee416c85fd047e 0xf2441f85a51082 0x17fc30882a30c7e 0x2fc1bc86310c72)) (q (w 0x14f421d848d0922 0xc0c41c8329019e 0xa56473877f0262 0x2a54197875316e1) (w 0x15642b78579107a 0xcbc46f883c86f3 0x12740e686e70712 0xfcc09283ef1606))))) (q (q (q (q (w 0x20ec2c283791082 0xc0c41c80cf1066 0x239c3a687190262 0x255c51889150de6) (w 0xde62ac8295106e 0x4c42fb84190e91 0x2b6c1e843c9865e 0x18fc51285a30b0e)) (q (w 0x15041e485ff0c26 0x15ec41e82d9065e 0x20fc4fd88410ade 0x4c4067855906f2) (w 0x1bcc473877f0e9a 0x255c51889150e0e 0x2e7a1bcc295106e 0x2ec21e4c325065e))) (q (q (w 0x18c42ff863f0b5a 0xfcc0928b03093a 0xca406788331076 0x239c3bf87190606) (w 0xf242c289150de6 0x4c414a883706f2 0xfbe1f5837a87a3 0x17fc31f85a30baa)) (q (w 0x33c1e888410c62 0x239c3bf87190652 0x293c31f43d186f2 0x1dfc19480cf0b4a) (w 0xf4441f837911ce 0x168c2ee86d287a3 0x18e42ff86130c7e 0xde41e888410c62)))) (q (q (q (w 0x1c643bf8295106e 0xca4067813111ce 0x20f43768b2a852b 0x16fc4fd883f11be) (w 0x177c40388331076 0x245437988e70e9a 0xa5426c853d106e 0x4c41818839019e)) (q (w 0x2cc21bcc5590652 0x177c4038833154e 0x15bc41e832f09ca 0xa5426c853d106e) (w 0x20e448a86f30e0e 0x210409883290606 0xa1a1e8c0cf06f2 0xcbc1e883f10a22))) (q (q (w 0xde4420856f107a 0x1c1c2ef88331076 0x20dc27484e5122a 0x33c14a84d90a7a) (w 0xca409883031072 0x1b9c24e81cc850f 0x16141e483891236 0xde62ef88331076)) (q (w 0xde441f8aa70f29 0x201c419883b07e6 0x1c1c37985df0c3a 0x20dc27484e5122a) (w 0x33c14a84d90a7a 0xca409883031072 0x1c6419940cf850e 0x136429e883711ce))))))) (q (q (q (q (q (q (w 0xc0c1948839052a 0x23242ea43338262 0xc6c37d8691065e 0xccc1f583f10a22) (w 0x20dc14380cf1082 0x136427284e90a7a 0x2bac14a87070e86 0x177c419883b122a)) (q (w 0x4c419483031072 0x176c2da813a819f 0x20542fb41318baa 0xa1e2958b008277) (w 0x1df214ac00501c5 0xc8415f430386ee 0xc8a194cabb156e 0xd142a843338b66))) (q (q (w 0xf260228a2286f3 0xf821e8c45f1209 0xfac181441b86ee 0x1aa428b847d0986) (w 0x239c48a87190e0e 0xc0e21080cf106a 0x144e02e80791295 0x135c0778af71295)) (q (w 0xc9402e847d0832 0x145e1f083e5165a 0xf922b2c20703dd 0x18bc58545ad8dae) (w 0x16b41bb839b14fe 0x20f429185408b5b 0xf844aa85d1864a 0x24c2e8848c8bbb)))) (q (q (q (w 0x17741bb8a7f0832 0x17435a87ba8ba3 0x179c4fe460787ca 0xc9405f854114ba) (w 0x24c2468491107a 0x181c1bb8a7f0832 0x3fc41882f3105e 0x20fc2d68b190542)) (q (w 0x156406788350ba2 0x28c448a86a90cbe 0x1a7a150c84312ae 0x124a117c22f0d06) (w 0x15022e8c3471212 0x170453f89fd0bce 0xa642f98377105e 0x20fc56b85990b5a))) (q (q (w 0xa8c2ea88410b4a 0x24c297883d0c72 0x123419280cf106a 0x292c2318491017e) (w 0x18fc2d189571462 0x17fc42188e70efe 0x145214cc2a10c62 0xa664c0829907d6)) (q (w 0xa86038806d1329 0x145633f86e3070d 0x20dc4218aa70605 0x239428d42998532) (w 0x53c3d087ed02c2 0xfa41f5805d0542 0x33c41a839707c2 0x2c7c2ee4303817e))))) (q (q (q (q (w 0x1c64518816f0716 0x255c3dd83230ab2 0x14b4580837911ce 0x10bc2498303107e) (w 0x20dc0498345087a 0xc0e06788351086 0x16b623684631209 0xc0a2e0c4a11589)) (q (w 0xa6441c89811756 0x10f416b84d68607 0xf94027899503de 0x11b457042d78ba2) (w 0x26cc0cf8b0f0646 0x168410382d7077e 0x299a16bc3970b32 0x17fc190863f12e2))) (q (q (w 0x17ce41f86311496 0x15041cc83250609 0xc162e885230bba 0x20fc18285590be5) (w 0x28c41bd83eb1086 0x239c4ab87190efe 0x33c41a883705ae 0x16b458742d79072)) (q (w 0x14bc5d582d6860b 0x260414c8303107a 0x174456c83e68533 0x145216bc34512aa) (w 0xa8c31b43038086 0x1fb22eec5ff06f7 0xe5c19445f38286 0x181e07785128653)))) (q (q (q (w 0xcda34bcbad09a9 0x8623f847d0042 0xd1416b80b10925 0x53c2f942d78126) (w 0x2d0a2f9c05d017e 0xf9234fc31f0672 0xe6c2d086cf809e 0xf4623383d08da7)) (q (w 0x181a36bc38d1275 0xe5c48284d5087a 0x1b7605a8ae28c0f 0x1bb61cb890509aa) (w 0x2d423e85131231 0x241426a841901de 0x36c55a4705872e 0xc8c4ca81af085e))) (q (q (w 0xdcc1c583990056 0xd1416b895507ce 0x18043214749839e 0x1df61ed84ce8ea7) (w 0x12523cac8d90a31 0x144261862f0832 0x18be1f083e706ee 0x2d6a40acaf512ed)) (q (w 0x8ac32c42998532 0x66c2a148c9844e 0x179414548d98ac6 0x239606a814291bf) (w 0x23a623e8325125d 0xa8447cc37707c9 0x1f420c843f14fe 0x1f2317c62f0672)))))) (q (q (q (q (q (w 0x10e419149098672 0x246e01581ae9233 0x1d9e36d87670c1d 0x28e2497c01d066d) (w 0x159c27c493b876e 0x135c18e831f15be 0xe5c03e890515ce 0x2cc269407d8876)) (q (w 0xfbc16b494b8bf6 0x33c41a88f11652 0x11543b343ef892e 0xe6c1f2498184e2) (w 0x12424fbc2a1132a 0x1e8250fc43f01b6 0xfac20085d113ee 0x288e30885f693ef))) (q (q (w 0x260431f4a258862 0x242424649818c8a 0x2b74488862e9213 0x10fc21889f70a36) (w 0x20e448a86a91212 0x33c41a883700fa 0x25dc24b88410532 0x18be53f883880fb)) (q (w 0x25dc4788aa700f9 0x157c0fc868680fb 0x183c2e485cd0eca 0x260422a827107f2) (w 0x1d343bf8abd0c7e 0x20fc2d288e7122e 0x20ec1f7883d00fa 0xa642ef88071066)))) (q (q (q (w 0x232a03ec9771082 0x2bd403e43ef871a 0xee42ea407d92ee 0x232e202856f12aa) (w 0xde2478c40513e9 0x15bc09180930be2 0x10242bc8970922f 0x17443bd49f58646)) (q (w 0xd4191859f080a 0xd6484843f0862 0x2e2a3bdc4091475 0xc7438849f78ade) (w 0x18e430981308e23 0xe6c01a41318c62 0x174409889950af2 0x10c44788909087e))) (q (q (w 0x10ec31740359212 0x150424885870832 0xf841f283250be6 0x2542268b1a8263) (w 0xe3c41c89950986 0x156409883770716 0xd6c4c085a30baa 0x177c419883b0a36)) (q (w 0x1dfc38c85d108e6 0x2454354865f11ce 0x245c41e89571462 0x211424b8035107e) (w 0x2c141d280cf106a 0x161e51289f48263 0x245c01a82d90262 0x33c41a8845092e))))) (q (q (q (q (w 0x4c420285868263 0x20d448b803505b2 0xd624b8845019e 0x2ca2098c09f0c91) (w 0x1f414c8977006a 0x1f60e885da806b 0xd144aa895b07cd 0x161e06a86f08533)) (q (w 0x160652183b90b01 0x93201ac8150069 0x10144fa45f38d46 0x1724531851c8c5f) (w 0x155c2ac874907d6 0xf2240ac34506f2 0x1d0c4d6858d157a 0x148c5758aa512f6))) (q (q (w 0x169406788331076 0x269a1e4c83f1082 0x255c4b48481125e 0x163c01f81409213) (w 0x24222c7c1dd01f6 0x1b6433f86cd130a 0x13a4272851107fa 0x245e2b783789213)) (q (w 0xe2c2a0855912e1 0x24be1f383e5064a 0x236e31283eb11b5 0xfac02e8a7b12e1) (w 0x2bc423987210f16 0x181a3c5c551064a 0xd1c39283e91226 0xe5c1f58b730a3a)))) (q (q (q (w 0x13b43ec84d90dda 0x20d401a84df1072 0x205441e4607819e 0x20fc29683c90b4a) (w 0x139406788350c0e 0xd426f883909d2 0x2aea303c8411086 0xa45c3852f088e)) (q (w 0x2dcc088834707d2 0xc8a223c39709aa 0x155c1b8802f1706 0xde457082d70926) (w 0x14b41e4883d068a 0x13643038497088e 0x13b43ec84e909ca 0x20d401a84df1072))) (q (q (w 0xfa216bc843019e 0x265415084478692 0x14bc05a810f136a 0xe5c19484d5057e) (w 0x2a02150c6ed120a 0xcdc418847d12ba 0x19fc000858f0d9a 0x20ec28e83fd1212)) (q (w 0x139426c88071066 0xd426f883909d2 0x239c38c85a5019e 0x1d0c48a87070cbe) (w 0x2d5c4d8400195d6 0x169441e80010a22 0x20dc150883f0792 0x33c41a884105ae)))))))) (q (q (q (q (q (q (q (w 0x20e427484e509b2 0xd427687d909be 0x25bc38240019086 0x147439287191226) (w 0xd426c86ed07d6 0x7ba150c0cf106a 0x14bc2cc85a10b6a 0x20dc15089b10246)) (q (w 0x43c21785ad07a2 0x102426a83230222 0x1bb44828397080a 0x20e427687d909b2) (w 0x33c41a803509be 0x1d2430088da8653 0x245c2ab8559108a 0x27d219bc34506f2))) (q (q (w 0x1354269838b085e 0x24bc02e814101de 0x2d041ae87808b1f 0x163c42286010c4a) (w 0x1d74518851d07d6 0x255c38c876d0cbe 0x148c473891515d6 0x20cc41d8337107a)) (q (w 0x20e427484e509b2 0x20dc41f803509be 0x2d2219bc0cf106a 0x2b843174607922e) (w 0x12ac5bd458f8b1e 0x28c42c788450c02 0x2bac4ab865f0eba 0x181c41e8523122a)))) (q (q (q (w 0x20ec41b8337092e 0x13a427284d91066 0x20d401a84df1072 0x1e2a19bc83f019e) (w 0x163e29681370ade 0x1474312835d16d5 0x134a303c7190eda 0xd2420c89910ace)) (q (w 0x18942ac855111d2 0x3bc21b84d28acf 0xac1918141132a 0xf9c2ab857100ba) (w 0x10645ba44378aa2 0xc941a4847d132a 0x145c1cc838b086e 0x1ddc4a0851d07d6))) (q (q (w 0x13b43ec84d90ace 0x33c41a84df1072 0x181c3ad896f0cf2 0x13a42df853b0c02) (w 0x20ec419803509ca 0x137c41c858f108a 0xcdc0678835006a 0x210c00083290a5a)) (q (w 0x19241ae867e886f 0x34c23d803d0a82 0x134c0778b150282 0x17ac2f480a30832) (w 0xddc2c8858b0c76 0x28c428e83eb0a2e 0x197c38387430eba 0x245457589570e32))))) (q (q (q (q (w 0x10dc41e852311ce 0x136440388331076 0x137c41c84e909ca 0x20fc0678835006a) (w 0x4194852d066e 0xec09844379086 0xcd42f789a7162a 0x28c44d7847508f2)) (q (w 0x148c57589570eba 0x1b6c39e8b5f107a 0x127c4d8849d0cfe 0xcdc2398437092e) (w 0x16fc194883f0a5a 0x201c419883b0002 0x210c01a84e909ca 0x4c612389628003))) (q (q (w 0x100427b849f1769 0xf242d288e70e32 0x20fc419883b1082 0xcde0ee85908653) (w 0xc8c03c84091319 0x134c16b842f087a 0x1fb408384d50716 0x136427687d90002)) (q (w 0x137c41c80cf106a 0x295c23f42d7806a 0x1e84383807302e6 0x33c41a8329122a) (w 0x17b20b9c839020e 0x1804303875b166a 0x20ec29d8bb3108a 0x5cc2df852d1066)))) (q (q (q (w 0x134c20c82d7106e 0x136408384d5072e 0x1fb406788351072 0x13b43ec88430002) (w 0xd426f84e509d2 0x1d0c3ae8bba82e7 0xe5c41f852315d6 0x13b43ec810709aa)) (q (w 0xd426f883909b2 0x2102194c0cf106a 0x127c4d88bb3176e 0xca441e81730a22) (w 0x20fc29682d7106e 0x1fb408384d5072e 0x20cc41d88430002 0x20e427687d909b2))) (q (q (w 0x33c41a803509be 0x2fc4e9876e8003 0x26541a38a450052 0x3bc083810b0fda) (w 0x10ec24b899109a6 0x13b43ec84d90a7a 0x20e400080cf106a 0x25ea0b9c03509be)) (q (w 0x14ec0cb851706ee 0x1c1c32f80cf106a 0x11045ba4197922a 0xca61a4855485af) (w 0xfac1fe80e9032d 0x210447387190a3a 0x1552074c8331076 0xd24204857109c2)))))) (q (q (q (q (q (w 0xe2c21a89950646 0x65e26a84d30732 0x181c2ff863d1721 0x155435b856f108a) (w 0x144c015867b0cf2 0x20cc41d83e70dba 0x20c407785bf0a76 0x43c4ca83490222)) (q (w 0x20dc15080e9032e 0x139427485df02e6 0x13b43ec800105ae 0xd426c84df1072) (w 0x93a1e4c0cf106a 0x29c435182cd04c6 0x50402f800305c6 0x33436589130cc2))) (q (q (w 0x1dbc3d0872501aa 0xf241f5840d0a3a 0x20c44ca87ed0026 0x3bc088810f020e) (w 0x20cc15080e9032e 0x177c27484e5100e 0x416b8173106e 0x13b43ec80cf106a)) (q (w 0xd426c84df1072 0x20bc07d8a9a81d3 0x144c3f680d5131e 0xf9c36c805d00f2) (w 0x11fc23e8325065a 0x65e40388331076 0xc11f803d1641 0x1a4419186fb126a)))) (q (q (q (w 0x504192833d013a 0x20c43f683e7027e 0x3bc08881070a26 0x4c0cb841909a6) (w 0x145c1cc838b132a 0x197c383851d07d6 0xb6447389150e32 0x20cc074883d0542)) (q (w 0x177c27484e5100e 0x416b8173106e 0x13b43ec80cf106a 0xd426c84df1072) (w 0x60b98837154e 0xd1424980b10125 0x2d40568ab4806b 0x15441b983b2819f))) (q (q (w 0x5ce483851c81d3 0xc320cbc33b0d15 0x1b0428e862b0b8e 0x255c473894111a2) (w 0x2c1400042a1922a 0xf26210847e8003 0x265221bc42108f9 0x10fc24644758732)) (q (w 0x2544167447b8672 0x14462ef878289c3 0x144e21d83390919 0xb3a28bc0c51515) (w 0x1ac4146453d8cc2 0xc8c1e085d48acf 0x17b623486188b1f 0x16f2303c52b0765))))) (q (q (q (q (w 0x60a317c61b032a 0x167a31dc02f0162 0x12bc3de463d83d6 0x115c135468b90b6) (w 0x49c0e081fb075e 0x13b40d841278252 0x12541ef84d68253 0xadc42d41b1887a)) (q (w 0x9ae29585a083f7 0xebe1f484070745 0xfa222bc2e90c89 0x1a465228347099a) (w 0xd1c249845f1219 0x251c5e646dd948a 0x1c161cb884e8ddb 0x2dda32ec65d145d))) (q (q (w 0x195a3a4c4af056e 0xc223c0c0f701f6 0x190a3c1c2b305d6 0x1e2e175830904da) (w 0x1e8607c80fd0ca9 0x20323ecc38d1199 0x252a403c00f001a 0x25b4233846908be)) (q (w 0x12ee25d88158642 0x201a418c21b0bb1 0x117c2fb48078012 0xbf43f7483b88d2) (w 0x31e06387bc907b 0xfa241fc52b1075 0x117c222484180f6 0x153e2ef854e91b7)))) (q (q (q (w 0x23a626a80b5099d 0x2a72483c2e315c9 0x253c26149098b46 0x73c0d949178a32) (w 0x2d842958ab8928f 0x256e1b983229297 0x2576406892916fd 0x25b612a86130bf1)) (q (w 0x162471c8e3152d 0x25de096812f041e 0x25ee0568a351019 0x27524c2c33b0645) (w 0x27824c7c0ef02ca 0x268452280bf13be 0x91c4c787d50216 0x201415784cd0732))) (q (q (w 0x1b1c1c58a09168a 0x148c28089971242 0x273a4c7ca071426 0x20144ef84ed13a6) (w 0xd1c522802902ca 0x44450887d51342 0x132c1cc898f0fe2 0xe2c5048b45099a)) (q (w 0x14044cb89210d8e 0x1de405f892a931f 0x17fc4d089dd148a 0x17f42fb823f0166) (w 0x14ec16c898f1006 0xabc2668399140e 0xe2c5048b45100a 0x14044cb89210d8e))))))) (q (q (q (q (q (q (w 0x18ac4f285fa9257 0x2434296855908d2 0x28dc01485570aaa 0x33c1a280bf1342) (w 0xabc49587fd156a 0x13345a288051412 0x265c503838b0732 0x125c28089210d8e)) (q (w 0x24ae03f8a0e899b 0xd141f4804d1342 0x33e3638997019e 0x265c1a3892b07d1) (w 0x24c43be492b8d8e 0x8fc4ff477d892a 0x168c4c7c5fb0c8a 0x8824d7c59f157e))) (q (q (w 0x28bc50781990446 0x267c45f89ad0a8e 0x28a4499877f0f0a 0xba44d78a1305b2) (w 0xf7408d80530fe2 0x1f544cc89a1064a 0x33c056848d164e 0x119c2368bad01de)) (q (w 0xfac26784d709b2 0xc8c217877d1002 0xf764cb86c71242 0x13344d080e11415) (w 0x123445d84d3015a 0x1df41ee839907b6 0x265c191842f0d8e 0x101c205840d1242)))) (q (q (q (w 0x2b44d043dd8d8e 0x143c396440789a2 0x156c29189df11ea 0xba43ea440b900a) (w 0x1cb626789208a1f 0x27e23c2c4d71241 0xb3c2ff88f70efe 0x167c29781d90bf6)) (q (w 0xf9403a8a0e917f 0xf9a47ac3dd0d8e 0x16024d7c34700e2 0x2b424889b1968a) (w 0xce45038345087a 0x26bc4d0838b07ce 0x23d41cc899707ba 0x14fa4dac6c71242))) (q (q (w 0x24bc31a87370546 0x1f540b2853f8b02 0x134c5d6846708da 0xc8c534899f1412) (w 0x266450382d90716 0xf9c19c89b5068a 0xf744d789a1087a 0x265c36388f50732)) (q (w 0xe2c52349b59242 0x17ec0c9861a939f 0x15442aa852d035e 0x27963b689dc93c3) (w 0x2b45038b8f139d 0xf7c24a838b091a 0x26bc4d0843d136a 0x23d41cc899707ba))))) (q (q (q (q (w 0x200a4dac6c71242 0x3844d049cf8bfa 0x201206dc99701b6 0x15642ad8375168a) (w 0x27fe06d8a0a81c3 0x27fa508c9af1341 0x265c2468495099a 0x133636389210732)) (q (w 0x17f45a2840b1005 0x169405680b30922 0xbbc3ea440b887a 0x134c26c8bad138e) (w 0x10f42058a69133e 0x266416c89a10646 0xc941a283470672 0xe641c58377132e))) (q (q (w 0x20042d286c71242 0x23d45038a13136a 0x20144db89ce938f 0x125424b8b45015e) (w 0x23f24e7c43d091a 0x26dc401843b14d2 0x28424dbc805095e 0x265c29d82d9139e)) (q (w 0xe641c5837707ba 0x281c50986c71242 0x271c4da880111ea 0x12ec1b989e0939f) (w 0x2bc074852d102a 0xd424a8b4501b6 0xf9c4d08075087a 0x24843638997135e)))) (q (q (q (w 0xd44e78998806b 0xe2c1cc89b5138e 0x1b1c1ee88f5140e 0x10043a840359242) (w 0x12ee5c7858087bb 0xf844cb848d168a 0x2b9c20345818d8e 0x101e49086c7132e)) (q (w 0x22ec20384cd09a5 0xabc1ee88010b02 0x1e6c49080db1416 0x125c29d8a13006a) (w 0x28245a28805092a 0x13421eec997091a 0xf841f488bb009a 0x1b1c1ee85818732))) (q (q (w 0xf764cb848d1242 0xf842c088bb080d 0x123424a83dd0716 0xf7649086c7132e) (w 0x101e200897f1451 0xba420388311001 0x136450981190fe2 0x2eb43ea81671262)) (q (w 0x265c36383dd0672 0x135c01a879b1242 0xf9419180830782 0x1224396893108ce) (w 0xce401a8921092e 0x265c1ee83471342 0x2b426b40838d8e 0x24844d080830922)))))) (q (q (q (q (q (w 0x265c36383dd068e 0x277c5d386348107 0x1b2c4bc89f90bfe 0x1cb617487370e5e) (w 0x2822397c9930c61 0x2a3c4a083eb0a3e 0x156c4fc88010f0e 0x1564397880513be)) (q (w 0xc94244872d0a82 0x2eb43ea816709b2 0x24844cb86c70672 0x267c40180350f36) (w 0x24c43f883231266 0x1e1451a811b077a 0xce429d82d91242 0x20c4cb86c707ba))) (q (q (w 0x248436380831322 0x200452989b68107 0x1f544cf853f0a76 0x2eb4233893308da) (w 0x14ec16c8a130996 0x5b41ef83db06ee 0xce41c583231412 0x265c1ee89210106)) (q (w 0x59e01a879b0d8e 0x102c24889b11001 0x284c0b384d3015a 0xf6c192853b05b2) (w 0xe644d083390716 0xf741a389210106 0x17aa041c6c7132e 0x2a845294167848e)))) (q (q (q (w 0x27242e443dd9496 0x20144ef855b0bd2 0x102e20483e087bf 0xf94244c07b141d) (w 0x26844878323071e 0x10f429d83470672 0x265c4908083085e 0x12ec2e8438f8d8e)) (q (w 0xe2c1cc89f51342 0x1b1c490899707c2 0x14ec363838f11e2 0x2484041842f087a) (w 0x2d140cf438f932e 0x13b420344bb8646 0x43c3f887d505d2 0x28244d0816d0236))) (q (q (w 0x13541ee84971256 0x12ec18e838b077a 0x10f401a879b0d8e 0x265c490843b085e) (w 0xe2c1f0416d9002 0x2a5a203c9210d8e 0x17243a687410836 0xd43cd84010d8e)) (q (w 0xe644d0441b8b4a 0x106c070802307c2 0x101c1918b450926 0x10f429d86c702da) (w 0x1e6c20083df085e 0x200450985a5006a 0x10ec401899f071e 0x20c20c89971242))))) (q (q (q (q (w 0xce424283dc81c3 0x10042d283df01c2 0x200c4cf838f1002 0x20c20c843b085e) (w 0x248436389971426 0xd629d80350f36 0xc8c041c3bf0da5 0x265c1a383391342)) (q (w 0x38650386c70b32 0xefc4d9877b0645 0x168410380e114d6 0x10ec217852f0b32) (w 0x24843638997087a 0x22ec24640e1940e 0x263a0b6c90514d6 0x1fc429785a305d2))) (q (q (w 0x14c08d85a10b3e 0x2b419189a10b5a 0x1364573877d077a 0x1f5450384d701de) (w 0x265c0b68339175a 0xe3e49086c7120a 0xc8c5d288bf0b31 0x12443f8846705d2)) (q (w 0x268405681190166 0x2eb43ea838f146a 0x135c077816d0672 0x281c070890515ce) (w 0x24843638997006a 0x1a1437340358a76 0x17a44e6828c81c3 0x18c431c85ff0546)))) (q (q (q (w 0xc8c5a380e88233 0x281c1c5852d168a 0x1b1c01a87fd068a 0x24844cb842f0876) (w 0x123431d8492871f 0x1de4157856687bf 0x2fc06d86251416 0x2ad440289df1412)) (q (w 0xf7c24b838f168a 0x15442ab85590332 0x1ff41a288030a5a 0xe2c5038997006a) (w 0xe3e36389210732 0x17ec4af85ff13c9 0x26840cc80af051a 0xabc1b980290aaa))) (q (q (w 0x119c5058323121a 0x2fc06d88051412 0x2ad42668b4509a6 0xe641c7843b116a) (w 0x1ff41a289210716 0x36e4cb86c7006a 0x22ec4d0843d09a1 0x255449083df0056)) (q (w 0x1b1c4cb834507d2 0xd43fe80db019e 0x24ac21e89a0871f 0xe3c2ab852d02da) (w 0x33c51686c7068a 0x248406d80350ffa 0x36c1f48489132e 0xd43fe8997068a))))))))) (q (q (q (q (q (q (q (q (w 0x6644f640358d8e 0x33e2a885570ab2 0x105201ac5010069 0xaa44b140db876a) (w 0x61e057818682db 0x135c26a8461175d 0x101e13a825e871f 0xf9a20dc5fd0bee)) (q (w 0x29041f344899376 0x13362d586408977 0x17f228fc43b0bf9 0x9d621d85f704ea) (w 0x10ec13a825f0bf9 0x159e51f8a468a7f 0x16b6116865d1799 0xd21d0c3a109a1))) (q (q (w 0x73c0d7465d85fa 0x20e2363c5510aae 0xaa43e3472d8cba 0x291422f84928e6f) (w 0x13ec3964741868e 0x124451e85668e5b 0x16842b285988ea3 0x13fc32e88348acb)) (q (w 0x1df61a285568ef3 0xd203cc0790069 0x6c4294414f829e 0xd43bc872d0226) (w 0x1e63bc8079029e 0x27520a7c2a90f71 0x14fc37b814f02d2 0x203440887230312)))) (q (q (q (w 0x53c3488834829f 0xbdc17d84ff0cba 0x54408a810701de 0x53e01a80790e5a) (w 0x20da0d8c3250a8d 0x53e27e865d029e 0x14a627e865d106d 0xfa41f28367071d)) (q (w 0x26541cc81150d23 0x1cb403c8a5f01ba 0x53c01a85290cba 0x5b6171816c829f) (w 0x5b237bc33f0645 0x36441b416d848e 0x1e40a7811302a2 0x13f4396865d006a))) (q (q (w 0x53e1a286c680f3 0x51e03c81470069 0x52603c81490069 0x5461f28a4d07d1) (w 0xa2220bc3bd082d 0x10f423a4723848e 0x1b7441c875102a2 0x51c32e814909f6)) (q (w 0xabc31c88ac828f 0x12ec55a41498546 0x24320a8c3451466 0x297a23ac45f090a) (w 0x155a0a3c65d028e 0x159a015c02b005a 0xb624a8491067e 0x51a25dc33f0925))))) (q (q (q (q (w 0x14a403c80350296 0x1e61f588f8806b 0x154a0a3c33d1431 0xfac554414b8ade) (w 0x90417282ca867b 0xcce4d4833285cb 0x1752294c5230bd5 0x256c319465d8af2)) (q (w 0x176c2de472d8a62 0x18cc15e819103a2 0x1684191890b06e6 0x1cb4169896d0b36) (w 0x20ec2fc85f7016e 0x166c1dc85a083a3 0x155c1a584b88e5b 0x6540c281ef0356))) (q (q (w 0x12e605b82d304be 0x1b4c36384850699 0x15fc25c800503d6 0x64c18e83bf0b66) (w 0x2dc39682d304be 0x17642ab857e8973 0x7bc2428215043a 0xe441ca83b50276)) (q (w 0x65431984b90b32 0xb4c12f85310326 0x2dc0e8831d0e5a 0x74641d85f90bee) (w 0x18d225cc5b50b35 0x17e40e881d514a2 0x16f4190813a83a3 0x14c55b859909aa)))) (q (q (q (w 0x287432341d580ae 0x195434d453185c6 0x2440841df83be 0x1b822bfc00f001a) (w 0x1de60078009001a 0x176c2ddc3bf0b75 0x1e5431447858bae 0x1ee629585568f2b)) (q (w 0x1f1a40ac52b0aa5 0x1c4a418c89f095e 0x1c4e26183251546 0x20d626f84ed0fc5) (w 0xf22446c6011119 0x148c42948bf91ae 0x23d62ff8a2a91af 0x1ed247cc5a50ffd))) (q (q (w 0x81c3bc416b82d6 0x24860f184b8921f 0x70413483ab104d 0x190431f85c903f2) (w 0x12bc3da48278b96 0x24c619084149257 0x256e03680710dc1 0x268a4afc3f30a35)) (q (w 0x15f42a9855106ce 0x258e2b785d68afb 0x1f24bfc0550239 0x5bc3da407d8af6) (w 0x2bac3a1858c931f 0x26561be84c69327 0x134a4cbc4110645 0x1c1a749998222)))))) (q (q (q (q (q (w 0x1da4cfc4491686 0x2d1446d40778b4a 0x17e405b82910c6a 0x236e2c983b903a2) (w 0x1fb20b5c16b0f35 0x137c3fc49a185f2 0x25044cc85191363 0xbbc3bb87f10faa)) (q (w 0xadc4b0862905c6 0x5943da49b582de 0xda446a49b78faa 0x2c2b2437386e6) (w 0x6960d281a304be 0x17f43098aef0ef2 0x1b824ddc52b0bee 0x75605b85f503aa))) (q (q (w 0x26ec20c8035010d 0x1fdc295872d092e 0xc8c1c68b610b6e 0x7542fc4087907e) (w 0x21c2a941d58bee 0xc8c36b81d50c5a 0xd14192852b107e 0x1de2043c33b0692)) (q (w 0x14ac30981d58396 0x2d842958082938f 0x1b841cd894b0736 0x271c2fc8123016e) (w 0x20e1a4852b010e 0x2d84370838d1231 0xd24041820703ce 0x10e437040838676)))) (q (q (q (w 0x1684396839b0646 0xcec1a4852b0106 0x21e2bb85528107 0x2d842db89bb0ef2) (w 0x184c191872d071a 0x14ac04185f70c22 0xc0a041c33b0692 0x130c262849b0946)) (q (w 0x1dfc4b7894d08fa 0x4cc3ea84e30c7e 0x110405a87f91292 0x10643fb87fb0fe6) (w 0x1b4e36986e08607 0x17fc30d827d0605 0x1b4c22080ab0276 0xf041e283bf11fa))) (q (q (w 0xe941c68b610b46 0xf1c29585850642 0x54c09640ab900a 0x1c643cf85190faa) (w 0x11f4384896f0cc2 0x4ca181c4df093e 0x1fc2369c7d505b6 0x2bbc02980490606)) (q (w 0x2524370839b0b42 0x10d423284390ff2 0x8fc49987f70832 0x154a024c52b126a) (w 0x2bbc3bc8573034a 0x2d842d0894b040e 0x4cc3ea41a58a56 0x16f408682130422))))) (q (q (q (q (w 0x12bc4da410d8b46 0x24142ff89490f6a 0xc8c49980490bee 0xcec04188050156) (w 0xc9429583450692 0x1db44f986268093 0x1243fa850511ce 0x201429585f70bfe)) (q (w 0x20c01687f88107 0x154c5c08559069a 0x14ac3bc81ef0346 0xe7a041c0570092) (w 0xdac1a6802d1046 0x20c0c881e3177e 0x96c05980af0fde 0x14ac00380b704ae))) (q (q (w 0x7ba041c0570092 0x23f2055c19105f2 0x15c1cf83210f26 0x143a181c52b0092) (w 0x3bc165850f8266 0x80c5758b210d6e 0x97c0558779040a 0x10d42fb861508de)) (q (w 0xc0c1c883231266 0x1b841a583431102 0x12429587f10106 0xb4c11f805703b2) (w 0xd3400384448107 0xd2c21f86e08157 0xc8c1c880aa85a7 0xdfc22086e08607)))) (q (q (q (w 0xb4c181831d0686 0x15c04185fd126a 0x20e024852b0b2a 0x1e4e220839d0dc1) (w 0xd0c47e879f972e 0x1cb4024831f067e 0xd32411c52b0106 0x1c05980af005a)) (q (w 0x64425c8582805b 0x1b841a5878d0dde 0x10d42fb8615005a 0x24d42cd8049073a) (w 0x20c39688230646 0x138c369402d8a56 0x239c3bf863f0c82 0x10c42fb85ff08de))) (q (q (w 0x140258055069a 0xb43fc839f0a0a 0x168c41183231266 0x14ac041859b0e5a) (w 0x692016c0490fea 0x24d421885f70c2a 0x1fb2041c52b0642 0xb42d081a583d6)) (q (w 0x20c47e439f8a56 0xb4295834b05a6 0x14ac05588fc8107 0xabc26f8b1c8157) (w 0x94c3f887ef0f6a 0x81c2d1878d04aa 0x24d419085a116c2 0x20c1a680ab0a56))))))) (q (q (q (q (q (q (w 0x201402487f9073e 0x18543c640ab805a 0x1b4e19084350bee 0x1b9c24d84a30399) (w 0x261c4b7838908fa 0x1e6c1fb85c90e9a 0x23f40e98419011a 0xf141df88010b06)) (q (w 0x1b4c19183a516e2 0xd342ac802b004e 0x1fcc3fb88810dde 0x1fd419285850ff6) (w 0x81c2d188050092 0x14ac01685a116c2 0x20a0e6c0ab097a 0x2ac0e68a2d00a6))) (q (q (w 0x20e295802d0b42 0x247a055c44111f9 0x15920e6c7b5094a 0x247c3f781a905e6) (w 0x23f420c87b5094a 0x1b84055813b0bfe 0x2e043fb8881073e 0x20c18f833f0686)) (q (w 0x1242958805005a 0x168410381d4805b 0xda41a1879f16c2 0x1844024852b063a) (w 0x243a041c02d0c26 0x1bbc3968b610aee 0xb4c04183230606 0x184c30880490a56)))) (q (q (q (w 0xcc4dd4083805a 0x81c3bc85770aa6 0x2ae016852b16c2 0xcc0d18aef03dd) (w 0x14ac3bc85770aa6 0x96c370439f805a 0xfde2a98bbf0066 0x22e43ea8afd0de9)) (q (w 0x1b8405980a90266 0x126e11f87f5064a 0x126c00389a104bd 0xe7c10181e50fe2) (w 0xeec3fc80df1002 0xe441da83b70772 0xc8c39680ab06ee 0xb430986110092))) (q (q (w 0x143a055c52b0bfa 0x1dfc31f864109b2 0x239c2d182130422 0x6441fb81e30b36) (w 0x2a43f881d50a56 0x220437089290166 0xda42ba833f0686 0x184c04185fd0156)) (q (w 0xb4024852b0bfe 0x17e412981d08107 0xc0a0eac52b0157 0xbe431a8565107e) (w 0x17e405b825f0522 0x742109c52b0bee 0xd0c0ea821304b2 0x17e416980b70dc2))))) (q (q (q (q (w 0x12429580830bee 0x236c2fb4083805a 0x79c2cd85a1073a 0x756295802d0106) (w 0x15d45c082930c71 0x754308832306d2 0x1c7c3bc81e70e5a 0x14ac016808304a6)) (q (w 0x15d417a8b2283ab 0x2bbc396832306d2 0x14ac308861304be 0xb4041800b000a) (w 0x14ac0ea81d103aa 0xcfc3cf402d805a 0x1242d0872d0646 0x24d42fe8083000a))) (q (q (w 0x20c0d2852b005a 0x16cc2b88322805b 0x160c18e894a8093 0x24d430980838092) (w 0x1b1c3bc82530bf2 0x15c0f581e716c2 0x14ac2ab81cf000a 0x1b820d2c02d11aa)) (q (w 0x17e40f780b70356 0x756309896d0bee 0x95437081ab03dd 0x84e2fb85f9016e) (w 0x75410986150105 0x73c10385950ef2 0xb446a852b0aae 0xbcc0f74083834a)))) (q (q (q (w 0x25240e642558352 0x1b843c9843f0fee 0x9543f787ed0356 0x17fc30a88fd0832) (w 0x6540ea8213100a 0x694016852b0aae 0x1b1a0e6c08316c2 0x118c22280071342)) (q (w 0x73c0e6877903c6 0x14ac016855711aa 0x84e3c886e083ab 0xf7c0ea4255816e) (w 0x15d431683230722 0x9542fc89350c36 0x7940418b61034a 0x155c0e781cd0ef2))) (q (q (w 0x20e01688d50a56 0x84c003825b0d8d 0x20c2fe41d58aae 0x1de40f181e503aa) (w 0x155c0e781a5039a 0x20e01688d50a56 0x6540d482f504bd 0x186c2fc87ed034b)) (q (w 0x155c0e78583063e 0x16f40ca802d11aa 0x14ac041859b0e5a 0xc8c30881d08353) (w 0x1cb401688d50aea 0x4320e6c52b0106 0x9643f881d500aa 0x119401a87f9039a)))))) (q (q (q (q (q (w 0x24d42fb81a5086a 0x15d419186111266 0x23542de81950352 0x1cb42cd802d0aae) (w 0x14ac04185a106ee 0xabc06480ce821b 0x1fdc3f787b5093e 0x185412985f70862)) (q (w 0x1244028779126a 0x73c086856f0972 0x166c01688d50aae 0x24d2067c52b0106) (w 0x12e4024877904ae 0xb446a8557039e 0x33c29580830b36 0xc7c3088606821b))) (q (q (w 0x6a62ba8322834b 0x2dc2fb81a511fa 0x20c396802d11aa 0x2de08680cf0a56) (w 0x24d419185750c5d 0x1cb408680b70bf2 0xb446a80830b36 0xe5c1f2402d8a56)) (q (w 0x148c47d8aa48107 0x21bc25287be816f 0x4361b88582819f 0x69624f84a10fa5) (w 0x736246836b053d 0x17dc057829d080d 0x24d441d84310922 0x796016880283ab)))) (q (q (q (w 0x1e1431984690665 0x3243da42138c72 0x5560aa8ba084a7 0x5aa12ac69d0dd1) (w 0xfcc425416b82c6 0x31c426425990ae 0x1ce039895a818f 0x1972148c00f0fd5)) (q (w 0x140c1e442938812 0xb4e283891c853b 0x2392181c50b064d 0x140448a43278a16) (w 0xd0e1898b1a8667 0x14521b5c5390ecd 0x14140eb439f8622 0x77e0be81de83af))) (q (q (w 0x2bca1ddc31d1245 0x14d441443c98a6e 0x101e286878e87ef 0x396072800701cd) (w 0x10da073c4fd0b81 0x12dc34f44378a06 0x128e27f895e8937 0x29f2092c4ff0249)) (q (w 0x5bc3a444a58a0a 0x193c332806a8973 0x24d430d85f880d7 0x2f601480bc89fb) (w 0x140e00280070239 0x211c285c0c50f7d 0x143e26c84d28a1b 0x145646a852b0dd5))))) (q (q (q (q (w 0x1a422bbc5230a85 0x15344a345c1872e 0x2e042c1454d8066 0x15c0f745538aa6) (w 0x15aa2c1c59b0b32 0x9f431945af8b5e 0x166c39685bc84fb 0x17541e289708b93)) (q (w 0x186e21085e8878b 0x24006800f0311 0x197600781828c5f 0x6d2231c4630c31) (w 0x180442d461983ea 0x1a7623683dc8ccb 0x17da223c07f088d 0x10ec593469f8876))) (q (q (w 0x198e1ce86628da7 0x1b62373c70f0c69 0xda451c46eb9192 0x17aa387c491092a) (w 0x106428747498eba 0x1d9e57c87528a1f 0x1de626288f50c85 0x245447386a90efe)) (q (w 0x1e4619787f48f1f 0x1ffa3c9c39715a5 0x18e2016c803005a 0x91c145479f8bda) (w 0x14c02b8a2c8fd7 0x1eee17e87ba8fdb 0x208e00780090309 0x2efa414c0f10fc5)))) (q (q (q (w 0x3fc41448818ade 0x35406287c49053 0x1efc2578a788f8b 0x11c02c48db806a) (w 0x1f52023c135025e 0x1f723eac0f501fe 0x1f1406348e581e6 0x1f1620685da818f)) (q (w 0x22d23a8c43b0ea1 0xa3247ac36706de 0x61c24848fb81aa 0xaa40ad8308921f) (w 0x6ec136818a9233 0x1a9c3b4491d8a72 0x93e133824f0c1e 0x97a48fc5ff1789))) (q (q (w 0xaac4f349238016 0x251e19783d69253 0x2f324a4c4e1098d 0x1b6a4a5c7250d96) (w 0xbac4d2495b89ca 0x25b6464876892bf 0x268627484e50db1 0x25b6136896d0c1d)) (q (w 0x2b524d2c39d0b41 0x13a44ad49b58956 0x25f60d5897c92b7 0x1fda00fc01f0341) (w 0x26c12847f7818e 0x271e02e83e69377 0x1632038c0711371 0x137c28d49b98e8a)))))))) (q (q (q (q (q (q (w 0x273e1cb88e89393 0x275625384ab0791 0x2cb24f0c3990c75 0x113421549e5872e) (w 0x279e07d86488857 0x20b24f6c56f0c65 0x27e60b1850105c6 0x14ac043c1a3010d)) (q (w 0x16c634285b08347 0x1a164b182070f09 0x191a3c2c5a51325 0xeec4fa453d8a7a) (w 0x14040b1882c8777 0x16cc1c6859e9327 0x16cc1c8859e93ff 0x17f449a8444940f))) (q (q (w 0x25e44c58778888b 0x272620089c88ef3 0x882504c0d10c91 0xb8c4f14a0b83b2) (w 0x1ab24f1c6470d96 0x283e28080ff09be 0x1942375c3f90dd5 0x23dc50a468f8d1e)) (q (w 0x105c1f24a118d82 0x275c4f14417917a 0x151c1ac856c93af 0xd44eb456d8a86) (w 0xc8a426c84d10c2 0x26a62ec89a90782 0x19444ebc0f713cd 0x279e0658a0893c7)))) (q (q (q (w 0x62c29286050bd5 0x119c4d44a098e52 0x137c07f87789353 0x281402986908ef3) (w 0xe5c2b28a058b42 0x3fc4b287788acb 0x1a2438584b28ef3 0x284e01a8b9492cb)) (q (w 0x2866100820d0b3d 0x17642ed85b914c1 0x103e20789968b73 0xbe441b45b98b72) (w 0xd45c94997909a 0x15c420885da943b 0x28961b485548823 0x175a515c73f0ad9))) (q (q (w 0xaac3ed42138426 0x23be4778250946f 0x41251cc4df113d 0x215a082c64f0ce6) (w 0x120a403c8070af6 0x23ba51dc30f0626 0xc32477c17f013e 0x29061538a3d8452)) (q (w 0x291e06a8ac7011d 0x167a524c4df0c85 0xa9432845b78b6e 0x19c0348104949b) (w 0x8441048962949f 0x214c2b788568413 0x294626f8a9e8423 0x7ee4f781fb0f79))))) (q (q (q (q (w 0x94e23980c704a5 0x1312411c00d1045 0xa4223bc6a908ee 0x2c5252bc2370472) (w 0x11de53c891508ee 0x1b6252ec4df0f51 0x11da273c4eb09ce 0x1acc15c447781fe)) (q (w 0x297e11f869489d7 0x298629c85350c49 0x20143f782ab1059 0x299e2b7863894c7) (w 0x224644880d5109d 0x18fc32183ad1599 0x262c1d384c694e3 0x29ee26e8aeb13e2))) (q (q (w 0x211a53ec95f1341 0x15cc2ed4a8181fe 0x35e33580d69517 0x1a52335c35d06d5) (w 0x19cc0804a95848e 0x1312080c0a10c9e 0x18aa14dc4c70536 0x151a327c2ab093e)) (q (w 0x28dc3f34547865e 0x212c155888e8ce7 0x229443e881a946f 0x83c096481b904a) (w 0x36c06f412d85e2 0x83e20e89d881b7 0xe0e07e83830991 0x74e0e982011045)))) (q (q (q (w 0x3e148800f0889 0x1f3a100c1591561 0x58c4c7441d82de 0x5740ac87b2888b) (w 0x12bc44747b3936e 0xfcc479498f8f86 0x1efc257886e936f 0x263c1f988c69537)) (q (w 0x1762463c5190a36 0x3a42494a9d8772 0x2a861de84f2953f 0x2a7a551c10f09a1) (w 0x27844aa4a9f868a 0xecc0868093169a 0x154c1a2837901d2 0xece1a28492821b))) (q (q (w 0x2600680090cb9 0x28ba2a9c3451219 0x1bc43f1465d8802 0x169457d47e39562) (w 0x28be0c285a093c3 0xc841c88ab7057d 0x1f3c2508894954f 0x1efc25088609553)) (q (w 0x236e46d886e9573 0x247255fc1150ea1 0xa04129491d82f6 0x1426284894684a7) (w 0xe0a100c5010401 0x13fc4da43838a0e 0x141e27d89c889ff 0x6d22d7c5350b5d)))))) (q (q (q (q (q (w 0x5f430c41b582fa 0x251e29b8aca8c33 0x1ab22d8c5370b61 0x5fc52a45018a02) (w 0x22fe27d88be8d5b 0x1de2497c083125d 0x14144ca477989f6 0x67e1b7819e932b)) (q (w 0x294211bc2370b71 0x5a409444fb89f6 0x5a65b88aa68253 0x24c214dc5050535) (w 0x81c4114505863e 0x1e463c887fc8b73 0x21ca067c0cf10c1 0xc2f948619476))) (q (q (w 0x24c61928ac08be7 0x85e2cf821707c9 0x209a4dac431053d 0x73c08648278792) (w 0x4361bc877d153e 0xb320e7c43b099d 0x22524e4c2e901e2 0x13da528c8b3093e)) (q (w 0x6142e44a5582c2 0x14261f98508953f 0x17ea553c16f0f7d 0xbe40004ac188da) (w 0x2b163c188c89587 0x2b1e26f8b631491 0x1b824d2c1eb1349 0xb7c32c4ac982c6)))) (q (q (q (w 0x5fc0c085ee9597 0x15e02b86ce959b 0xf82367c2b51479 0x7cc3864a3d91e2) (w 0x2b4e17e80008e1b 0x17f2023c177008d 0x1e6205ac0b3016a 0x13ca56ac17102de)) (q (w 0x10941074ad79266 0x1d042248a44841f 0x10fc2fe4007800e 0xe4c267444984b6) (w 0xc841dc82be8e83 0x1d063a08a8895b3 0x2a26544839d099d 0x38c00580ad0741))) (q (q (w 0x270c32043a18922 0x94e12987f69387 0x268c10c8025035d 0x15c42ed855506ea) (w 0x1a7634e8a5286eb 0x1fde0c4818f153d 0x22c048820b00b5 0x24637b88b480b7)) (q (w 0x4c2105c56f169d 0x16b4423413185c6 0x211a2d6c8550f46 0x16623abc8570eae) (w 0xd45314a53877e 0xd407f84c494c7 0x1ed417184b8953f 0x298a25cc035100a))))) (q (q (q (w 0x58c3fc4a6385c6 0x2b760ae87ce95b7 0xd407a82e91291 0x252601a8a7881eb) (w 0x1e3e01a8a5f0f1d 0x223c52fc2b70f85 0x246406288c295bf 0xc7c27948c3806a)) (q (w 0xd45694ae1863a 0x2b8e309812295a7 0x2e723c7c0ff0f1d 0x2bac53c899312f2) (w 0xf0456b4ae7806a 0xdaa56bcb850a56 0x11541f683f10f16 0x1d544f886cb12f2))) (q (w 0xd43238aeb09f6 0x1fcc3fa84b90c3a 0x1e3c17185df09b2 0x11141718ad309b2) (w 0xa8c37344b995a6 0xd4575899312f2 0x1e3e1de881e8dcf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(1,14794586003383372562438),(3,8929206034605582499975),(4,98967590600871),(6,98967590600843),(7,73450582451812417672675496),(8,657604719695413264),(15,1324114368224616471),(16,6937391252185562137352696987500616),(21,127008760782983),(22,1040418382992457758),(26,95),(28,508965588073840688),(35,544755279439118144766179704976),(36,8892398125847945208020),(43,114363102224523),(45,515044717463179285298995609736),(53,193138594659002634868287946758),(56,1040445877024596103),(57,932325396946477086),(59,508965588745044048),(60,113808983597131),(62,1121528812326559913),(65,1058466322915647630),(67,1121523315976298665),(71,10551929453568162258970),(72,73450766923757856256327884),(73,1040450275608510671),(83,66498742345067554189582476),(85,9187577560622870315189),(90,133605830647955),(91,4243233078744483151910),(94,118211594018951),(99,117659958239255),(103,1117010367815032890),(107,118477903405421912725274630),(109,616566986052654805875693256848),(111,1121528814205984976),(112,12212194965348715659298),(114,117659959279767),(115,1540278906819895321),(116,9150666051479267909830),(122,3394610777814538207261),(128,1683603422718953213516427619811334),(130,1825580289944514897476308764278790),(132,707150362641645626),(134,74962330121229603585056975),(140,5050894460773731803735194545209366),(145,1121530463808970968),(146,62128581705807),(147,212523165492200682788326650029407069528578917757329434),(148,51682952544285),(150,544750745893543643508466991252),(152,4243016880121228558358),(157,9003105606939157643476),(163,1085481323139809415),(164,70126184012755996957401113),(165,1121528813870399654),(167,69823804979453883109982342),(168,1040449725315334286),(170,86441664338046867269173273),(179,13651113095330338922551),(180,8929282601847367581901),(181,10604380193),(182,4243016879569929183254),(185,36574286156393677350109216),(188,80273610948643),(193,91819019944070),(194,94018043199622),(195,98416425255046),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(203,1121523315976560841),(207,136905439715529),(208,1324114368224616454),(209,9187573052624927580329),(210,16643727447),(212,1121524415823773900),(215,819750800968704134),(216,1612398074918617126),(217,1035927981128999046),(218,30225285546889652440727562),(222,1058466873409249419),(223,522480785271013458),(229,1121523315976634537),(230,8597218685024632193230),(231,1094495670428688586),(232,9187577560622870315190),(233,128105185681579),(234,1094498968695120058),(235,4243215057748501389391),(239,19949416044135956002979846),(240,1342130966025822218),(242,1058472916629209118),(244,1062978718233223343),(247,837765199746654346),(248,1053944578930204810),(253,16644489273),(256,1288061931101593622),(260,1121528813870096557),(261,75264524642109967430238414),(263,19109680895795185690677187267669344262),(264,9187527987483609186358),(265,9187564043773251289260),(267,71335294263840300300902575),(279,277328793864097631546246447120),(283,1121528812594897041),(294,11289668611578937106450),(295,36272091640008663909163026),(296,11289920815357093109778),(297,963870386419064855),(298,2711851),(300,1080977172481056822),(303,837769598330101906),(309,1094503917571096746),(313,12416606363),(314,1094498968963571893),(318,1121523863249158325),(323,9187573052624927908041),(328,98968060395688),(329,1121528814205788361),(330,819742003734659211),(332,70730683825120790760251596),(333,57491443542417847953778846112267059206),(334,12618090910408166268950),(335,8486475169637500305608),(336,4464621024278556901408),(351,8929215044004330766538),(352,120410080493651),(361,10551947470165694996494),(363,1094495670428213395),(364,15705358563),(370,1414162722278776874),(385,12618090908207934595091),(386,5050916750045727257143868984533199),(387,175925820325936),(397,14794739153262386675778),(403,10551929453568162258958),(404,1044962121035858055),(408,1630361895557636173),(409,3506207),(411,13355924648406880313355),(414,132502963167313),(417,282280555275775397087943393298),(434,12322848430735546228806),(437,297140974714950986839901093940),(441,1094503917571219657),(442,72846304000435343800713398),(444,1044962122311327951),(445,1121530463204868153),(447,8707921672962785788108),(449,12765628834200420605963),(450,12175256455500821782538),(451,12175328513094859710474),(452,6775141880085588885621298107613254),(455,986403230916870298),(463,262473514573395310948597170186),(464,318540853650265045272421959024459000299654),(471,579421832554398342737652990090),(473,1040450275608486038),(477,5050916749138848424991060429242575),(482,1085496168627699853),(484,279807395206457740615961870370),(488,1058466323519676623),(494,75264561576132710451806408),(495,972895730300936330),(503,1058459725644046478),(507,2454431560583041301546289728946210),(515,27506272499040244306853919),(517,1085481323207401670),(519,132505379938449),(520,1085494517279621265),(523,8855432564711244300430),(525,8966135548799832473746),(526,16107044897),(527,1914087023150121030),(532,12470404365078758055954),(533,12470512453119216607250),(534,12470512453668838203410),(539,12618090910408166268998),(546,1294369),(547,1040445326933483655),(548,1094498968694874259),(555,1711427238203187229),(561,134706416476340),(568,73752592532275843088703636),(570,977399330801049742),(571,28413151371728746969301023),(573,8966090515553747280019),(580,70730204160228680669446282),(583,972895731106103367),(589,9187568539678377894089),(593,1585329197416046624),(594,481935743771099215),(604,1094496219311071291),(605,1040450275608436886),(614,1711431637256339501),(624,1562782060006162458),(627,15052993575241854238749),(629,118479157797546218477649944),(631,114859759901112006355673120),(634,14832844956),(635,12987016786332369551377),(637,7785373756),(638,1117026313418735794),(639,1585333594590093344),(640,3394561215127013769238),(641,837756402579759239),(642,117112015798416),(643,1585329197348552721),(644,12322934004626561294350),(645,837701420219359255),(646,837769590141607959),(647,120406858768467),(648,1121528812863561843),(649,8966104026902922125513),(650,73450914556265487358607560),(651,232749654376493142173167067150),(655,1094498968963571890),(658,194620672491619),(659,194621209395299),(660,13651113095330943262770),(662,16242262243),(663,16242229475),(664,51681006338090),(670,423371354281426970),(671,73450582456316567458594962),(675,13208332681419566997542),(678,128106460790951),(679,124807925784691),(681,8523373161384681005198),(690,8670987648569691291822),(691,986407629500252314),(692,13282160193960348811304),(693,13282196222757367775272),(694,891425031574052344718489354278),(699,13208386729564038815782),(702,1085494518957547689),(703,837768498281513018),(704,8080651300866537078923),(705,8707921672960638042284),(707,86441553801713007995387935),(711,8892375600151817486536),(718,8670987641972487217325),(726,579412160151433472213808234528),(727,297137347494716228791800496162),(728,277331515939561726010775109666),(731,1058458625931321514),(732,130304208887976),(733,130307833077932),(736,1058466322848104590),(740,1080993118353195178),(744,972895730972352647),(750,1121523865060548665),(758,134706416525492),(761,1338782651207984607975840436797446),(769,13872496542212319518776),(771,74962367014719950362837190),(775,13724918087124272185396),(780,30225396254380090508771338),(781,13651113095330339184727),(791,124806650757288),(797,116009685147786),(798,1062978718233125003),(803,3539038),(804,14351864145614343323654),(805,8486466158039661658246),(806,14499438098204019736582),(807,1693419987324821559),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,3449143),(814,1657386792460353553),(815,3514655),(816,3547451),(817,1058466323049701515),(818,1116992770998689846),(821,2434178864865653283477311055216692),(823,3514649),(824,3547417),(825,1116992773615460380),(826,3318043),(827,3514653),(828,3383583),(831,14315123807345938333762),(832,423388948615282714),(833,14499591230488700059682),(834,75264524655624065786445995),(835,14794739135668052885538),(836,14499591248083033849922),(837,136351656386614),(838,990912324880752787),(839,10884029392041627942946),(840,986402131404865678),(842,423371354281492506),(843,986399382491603098),(844,262473513392650549699564290058),(846,75264561576132710787383496),(847,1099011914909573335),(848,3186995),(851,3350835),(852,3514715),(853,797232803033186448),(854,2028404386284037923462673126735878),(856,3547447),(858,1288059732078305294),(859,3416379),(860,27808651491856696322809878),(862,11437373169657520209951),(863,80273610948675),(867,8523413684433464967302),(869,3547457),(870,3187015),(871,1441218403963764753),(872,3219787),(873,1094495120471548039),(874,3285329),(875,1085496717980852429),(876,15052993570294320398402),(877,14942313105852063088706),(878,968387729405624455),(879,2068998919981883390543564107759622),(880,711649014735487006),(881,3187019),(882,1035908187906162790),(883,1121515060645560351),(885,2292159898610926742703633380810786),(886,3984911084076289884192),(887,8560329705974331457736),(888,10551947470165694996502),(889,3514703),(891,1040449725651321031),(892,3187027),(895,190221619118106),(897,1288079525166702606),(898,8670902071378999722038),(899,3514711),(902,2312442299146564760276648040136722),(903,995413729243398294),(904,8671005660219488985293),(905,492728548786953075409384194062),(906,262466865186225991416331452422),(907,1080944184179867760),(909,75264524642037391272927264),(911,1121523315976364201),(912,3247018814125625311254),(913,11437499272096421175334),(915,1116972981198831736),(918,129207784546474),(919,1121529363693281496),(920,2028466290842674116885172300431366),(921,3246987288378746650656),(922,396360199998488593),(923,119852807692343),(928,8634067138824709456011),(929,3416427),(930,3481963),(931,1085494518957547718),(932,1878064824006230066),(933,1053922586415644778),(936,1094495120403939478),(937,1711434386572542012),(938,6107627552),(939,594267440622677873383816167456),(941,3383667),(942,3416435),(943,3449203),(947,544998783139414076),(949,396364600662482975),(951,3246987262537337356310),(952,3394610785512663023642),(953,9150548933140145455136),(954,1121529913046130869),(956,126042102344528122318643231),(957,1085485721589465289),(958,1040455773166624934),(960,123615100291544634567647238),(961,175929981050912),(962,508965588342390826),(965,1711543786435682336),(966,71637378225854510466957447),(967,132505983885488),(968,8486430102296889712670),(969,71032878391039350506381512),(970,36574286111356581564579872),(971,1657386792460812368),(975,9187582063672540201140),(976,122407096840658888262115334),(985,10604478497),(988,1094503917571063974),(989,1302552),(994,1085495067438088337),(1002,711654509138894875),(1003,837771247530205330),(1004,1058459725644292241),(1009,708167594684214036332414230550),(1013,11437499272096421175318),(1014,1094495120404078731),(1019,1080993112984207494),(1027,75264229273503114548084790),(1028,1441184320109936669),(1030,819735405792378934),(1032,837749804301860922),(1034,1094503917638443174),(1037,594245071879327059109264850984),(1041,98967590625448),(1043,284383374390356128959444418741978210379772631227629602),(1044,981870484633411611),(1046,51681073496096),(1048,136354072313945),(1050,14631010397),(1053,133605831155925),(1054,100067302621214),(1055,1094503917571219669),(1056,932356186829086859),(1062,117660227911766),(1072,1540348726613663766),(1088,75264524642109965081100456),(1094,1089984367642452046),(1096,8043744286519219970071),(1114,1094495120471548102),(1115,1504246261309063238),(1116,1504264403250921542),(1117,14832836817),(1118,113813011112078),(1119,34760011924706101771370518),(1120,2629919),(1121,2213857004418918203417),(1122,51681073430560),(1123,106394622792125093887311904),(1124,15089945614031377539106),(1125,9187564043225576104141),(1126,932357836364963985),(1127,28411823012470417455759374),(1128,3449209),(1129,3088705),(1130,1094503917638443206),(1131,8486321992267675230262),(1132,13208413748962376736809),(1133,1116994968343756832),(1134,193519952723999),(1135,93696068076206599713513494),(1136,8486484160886587252763),(1137,109416789780668749611425866),(1138,6862891406993494630427),(1139,3383390),(1140,120960977551507),(1141,232760535631337505000222089233),(1142,544999332895195192),(1143,282270278373146871828672757766),(1144,132505379938511),(1145,51682952740896),(1146,1094495120404390089),(1147,3383611),(1148,1053929181807484958),(1149,11437373169657520111647),(1150,1117026313418997970),(1151,544992735825428536),(1152,4464634545523806421080),(1153,3088695),(1154,1058466873409683663),(1155,4464630028177330602016),(1156,132502963200081),(1157,119311240405195),(1158,977397681265098894),(1159,7969961829223145488518),(1160,116562259992721),(1161,3547423),(1162,3506270),(1163,28413151371729298268962848),(1164,1441184869798633497),(1165,819750800968704143),(1166,1819518574713471015),(1167,136901546647641),(1168,1085496717980590253),(1169,837769598330101899),(1170,111225640025567413313937456),(1171,124523824041331083014701088),(1172,544987235649716256),(1173,86869539495966),(1174,1396182408629731366),(1175,886437913989574825051809439842),(1176,118761684787223),(1177,133605831188693),(1178,133605831123122),(1179,2629947),(1180,265743167696224287),(1181,121510599155912),(1182,1044962122311065775),(1183,3984920102270660771869),(1184,3514721),(1185,2892097),(1186,3481935),(1187,277331515939597768003812868140),(1188,6174736416),(1189,194067762118688),(1190,3383643),(1191,2892123),(1192,2842939),(1193,2580767),(1194,1040449725382910154),(1195,3440734),(1196,3468402265405652336672),(1197,1824012830908153922),(1198,601707171482019217629267410998),(1199,1842027227269890082),(1200,4464634531777025081376),(1201,1121528814205984944),(1202,2434136767347830231678982132613144),(1203,1292563883072208918),(1204,3449175),(1205,2810143),(1206,2434178864865948503441732438204450),(1207,3383639),(1208,1085496168627699916),(1209,2547999),(1210,1117010367546597430),(1211,544755278406032920444406988938),(1212,3416445),(1213,62871780391747587306209334),(1214,1040455772629491847),(1215,7490215850328657715346),(1216,63140763971218915807341201539184787522),(1217,1094504467595583658),(1218,1040448076048335047),(1219,3383631),(1220,2892111),(1221,3416411),(1222,968388282987126926),(1223,136353266999374),(1224,990912328639307915),(1225,4026990623),(1226,12765628834750780792858),(1227,14362820694),(1228,990912328639144093),(1229,8633787858466026315806),(1230,8929278060856559296542),(1231,4908912642396202648349303235002568),(1232,1837523629790265410),(1233,132505111175335),(1234,1058470171944280203),(1235,423355959239426062),(1236,1085489020795486384),(1237,8855414550312466382990),(1238,3481969),(1239,968388282986668167),(1240,119857371389982),(1241,131957301846188),(1242,73450730016758360065032392),(1243,508958440845598752),(1244,1914089222441812010),(1245,11289920815357093109783),(1246,8634058125027579117706),(1247,8634062630277010899082),(1248,833263249520951440),(1249,522476934429868064),(1250,522468138336845856),(1251,114363102445583),(1252,1414162721943052317),(1253,986406530055766216),(1254,3039543),(1255,1058466873409659027),(1256,9187573055923462799573),(1257,113812742193233),(1258,299615645683257204522665443362),(1259,117570471193471488694116358),(1260,2028448957264014187361744988487686),(1261,2028404384168011861222355525255174),(1262,1693419988129865753),(1263,1116979576859156510),(1264,522479686363365468),(1265,16616688732437931716369072554770653190),(1266,1058466322915647623),(1267,117570471175457090184601610),(1268,936862532081139847),(1269,1666398390298755122),(1270,1121530463808970936),(1271,16643465271),(1272,51683221176352),(1273,711635265403674654),(1274,9187564044874642219212),(1275,75264598474127207284015278),(1276,3959881759),(1277,1657386792460812367),(1278,423369154989801494),(1279,1085496716705767594),(1280,129207784136843),(1281,1058466322848465038),(1282,8670987648569691422859),(1283,1085496717511073962),(1284,549957784193497929607120731413282958934050),(1285,792729752825872427),(1286,13651108582383788974135),(1287,3357667741823068790806),(1288,11843327642267988451354),(1289,11878752288),(1290,11585073225236054728730),(1291,1103514963975757970),(1292,129206173704365),(1293,13355960682153647882282),(1294,3959816224),(1295,1094493471136735379),(1296,12507189738243388162054),(1297,1121529913046376658),(1298,1044962121707233446),(1299,1058466323049865370),(1300,1711429987989159996),(1301,1010267275345448851108805279782),(1302,1094495120404332698),(1303,8670987639219748421766),(1304,3449191),(1305,1040449725315760270),(1306,114363102093451),(1307,1117005969499996217),(1308,136354072559709),(1309,1540282755446235158),(1310,1085484072322023622),(1311,120410617782426),(1312,1441182120080048145),(1313,9150670557827942711496),(1314,968389382498336903),(1315,26296202859679909463449626),(1316,208914994651196),(1317,1121529363693240532),(1318,117269494108169190139822114),(1319,14955417426364607916704153666395979791),(1320,1117024663345430617),(1321,1058470171273437386),(1322,12987016786332369543185),(1323,1085466478256726161),(1324,145657470096019569166547312004427082432546),(1325,9187564044875917402320),(1326,119856431865872),(1327,113257818472505),(1328,206716307021912),(1329,9150404802557497311262),(1330,1094495120471548054),(1331,1121528813870317752),(1332,1094498968963555482),(1333,1058466322915647686),(1334,12175256455500821782571),(1335,10551929440923711389721),(1336,63140682836628136580608174587552268354),(1337,2842911),(1338,28411933701941508876410894),(1339,544998783139381304),(1340,51683221241888),(1341,423388397919535130),(1342,30226576909058900492615714),(1343,6107578442),(1344,6863008500583537827867),(1345,127007620407462),(1346,1099011915513651410),(1347,1292566082363932698),(1348,8117553796213143863435),(1349,1085494517749383337),(1350,175925618802717),(1351,1085496168627806416),(1352,7505387856700126030729720984199195),(1353,32644465531862044113453116),(1354,4243174508307478405146),(1355,1630365194696540234),(1356,1121528813870252208),(1357,136351924822074),(1358,1085481873164558512),(1359,12765561280206010277919),(1360,121510666338513),(1361,8117553796212875042955),(1362,3473502),(1363,12482723873),(1364,131955757547609),(1365,932356186828890247),(1366,157783945576480),(1367,14020043460559512240179),(1368,86441664356061815668711446),(1369,64987548258139110620332170),(1370,1040449725517127830),(1371,1080993118353596618),(1372,117660227149882),(1373,8855495625552529318092),(1374,1657386792527913033),(1375,8966104026349407748235),(1376,1094496219781808306),(1377,1499230),(1378,1012731670665631262775934468128),(1379,4280068013499273936928),(1380,711649014735487009),(1381,123616354679162591376637986),(1382,203417369329699),(1383,1657386792527921231),(1384,2271889873848535090615370251567138),(1385,159),(1386,1179681),(1387,8966176092743700005070),(1388,8929291605748087439565),(1389,119857371365409),(1390,131948911796255),(1391,136353266909241),(1392,14832845001),(1393,9187573055923462799541),(1394,4464630028177397710880),(1395,544986136473501727),(1396,3468397745861227175958),(1397,3407966),(1398,51682952347677),(1405,63778922938460),(1408,1121523315976626377),(1411,226507180834876),(1412,75264524642109967228846280),(1414,136903694680181),(1416,136903694131257),(1418,423355959239458838),(1419,3468402265405585227805),(1424,423370803921633306),(1426,9187568552323835470040),(1427,118761685926023),(1431,931039717331005828323848421448),(1433,990912328638914717),(1437,16644776141),(1439,175925887434777),(1440,916177787583101432530488442964),(1441,8929206035155875692742),(1442,136903762043084),(1443,1085494518957662409),(1445,132505110683753),(1449,8966203116541158547657),(1450,132506990485703),(1452,175925820325920),(1454,9150679564477508780242),(1456,1094504467595583690),(1460,67963555842068352477073370509482319890),(1462,4280068014049029750816),(1463,62871706699349633019265160),(1464,1085496717980950733),(1466,990912328638898323),(1470,8966104026352293486731),(1472,127008761258150),(1475,1040450275608019079),(1476,226503153811488),(1478,208914994790459),(1484,1085496168560664777),(1489,118761684885527),(1490,130306826453197),(1492,14564376781),(1494,121510733349021),(1502,66499000730108219589451930),(1503,8560329705972183711912),(1504,120410617757789),(1505,1121523315238314134),(1508,9187568552323835429075),(1510,175925820260384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8c57386e7113d 0x136425c87f915b6 0x138454f44b995a6 0x274455044e181fe) (w 0x187c03b46e794b6 0xd41f9812513c2 0xab40cd828c8c3f 0x1f5e05787d6855b)) (q (w 0x1de633d86b70ef1 0x207e31885490bed 0x27c247cc8f91001 0x106453f4aa1806a) (w 0x2b4c2228a7895df 0xd425c849709b2 0x220c1f9889c8973 0x2bc60ae880094f3))) (q (q (w 0x231a579c03511cd 0x2bc2fe48c7806a 0x4fa57ac4910836 0x10424b3c03512ce) (w 0xfcc4004411846a 0xacc3284af78fea 0x2bf60fd830c95f3 0x88c462c0351189)) (q (w 0x20b601a882c95ff 0x12943a185ff11c5 0xd41be8aeb13c2 0x2bae01a8aea91c7) (w 0xfd44754b039316 0x2c1617a886291d7 0x402560c4611581 0x130c4ca803b00c6)))) (q (q (q (w 0x1c644c3894d07aa 0xd41be83f50a36 0x40601a88ea80c7 0xfb41a180f91329) (w 0x129425384ab0d52 0xd43aa833313e2 0x1b9c3c78b44894b 0x1e9411a84a510de)) (q (w 0x11cc17e87f10202 0xdf443285df09b2 0x12e442f8aa710d2 0x129625c8b0505ea) (w 0x1c4a247c419091d 0xd424884930832 0xd425280008dcf 0x1c4e01a8000894b))) (q (q (w 0x1e940b8810100c5 0xdf4279878f046a 0x203c42f886910ba 0x13d409084b909b2) (w 0xbd425282d91266 0x20e2031c0350002 0x12e4031886305ea 0xd2c0d5855680c7)) (q (w 0x4060b08100894b 0x217c43484d911c5 0x18c25c82f510d6 0x12e458280638e26) (w 0x7a2031c0631072 0xa7a0f4c3c1076e 0x21aa27ac46108ce 0x8540b1878f0946))))) (q (q (q (q (w 0x136417e859f0fe2 0x217c00083b70782 0x12e44738719006a 0x18c56b84f509e6) (w 0x1c4a000c03515c2 0x13d4279800103d2 0x60318ae115ae 0x24a2031c0351585)) (q (w 0xbd441741e9806a 0x12e60b18804876f 0x223a279c0350d01 0x6641104681911a) (w 0x50c146822300ba 0x1b2c48986b1061a 0xd43ca478f806a 0x4fe01a813e8f2b))) (q (q (w 0x11f20a1c0350285 0xd428e447d806a 0x146601a85188a3b 0x5120a0c0350281) (w 0xd42634145806a 0x131601a84c4898f 0x146a261c0350985 0xd4240451b806a)) (q (w 0x120e01a84828903 0x132223fc03508fd 0xd449344c9806a 0xf5601a83d49073) (w 0xf4a1ebc03507ad 0xd41ec43d3806a 0x223601a89a687b3 0x2a4a467c035119d)))) (q (q (q (w 0xd44ac48e3806a 0x23ae01a8a7491cf 0x29da27bc03509ed 0xd45584927806a) (w 0x253601a89fc9253 0x191a476c03511d9 0xd44ab4647806a 0x245601a891492af)) (q (w 0xe224acc0351549 0xd45b44389806a 0x269e01a8b20932b 0xd924f8c0351629) (w 0xd438d4365806a 0x24fe01a893e8e37 0x23ca010c0350041 0xd429848f3806a))) (q (q (w 0x1de01a80768a63 0x6fa05bc035016d 0xd40b941bf806a 0x27f601a8b1682e7) (w 0x552480c0351201 0xd457d4155806a 0x1d9e01a876694eb 0x1e1234ac0350d29)) (q (w 0xd401c4785806a 0x11de01a84768073 0x29ea094c0350251 0xd429e4a77806a) (w 0x28ee01a8a3a8a7b 0x2a5228bc0350a2d 0xd44f04a7b806a 0x1f8e01a87e293c3)))))) (q (q (q (q (q (w 0x2bb247fc03511fd 0xd44304a93806a 0x2a5601a8ac690c3 0x26da552c03516d9) (w 0xd415049b7806a 0x2ac601a8ae88543 0x245a52ac03514a9 0x15bc3cf4035806a)) (q (w 0x1c1c240479f93da 0x31c12987ee922f 0x3d627180f484a7 0x3e09d8613001d) (w 0x4ee2da8a190bb1 0x1312271c96b0905 0x23924b5c67b1316 0x50a472c13f0de2))) (q (q (w 0xe2c4aa4ac380ca 0x24c649883d6958f 0x2b5e25484ad0db1 0x2b5a574c27b0579) (w 0x137428d4aed8f02 0x3c40a04afb87da 0x2c2e0b787d0960b 0x113e22780a113b1)) (q (w 0x116e22d809713b1 0x176a4ecc43d1569 0x262428d4b0f8af2 0x37c1068a989313) (w 0x2c4e0e385ae841b 0x3040758097027d 0x2c564898646812f 0x29aa58bc97915d5)))) (q (q (q (w 0x13221b7c36f06d2 0x29cc2644b198842 0x1bd4489814094e7 0xc8c06f87108deb) (w 0x21aa149c29311e2 0x1f431c4711848e 0x2c6e17c885680fb 0x18c258ec247051d)) (q (w 0x2c7e09181cd839a 0xf52221c99f0885 0x2bcc5c446f58dea 0x131621084c4933f) (w 0x1c62590c4210905 0x23944314b2395e6 0xed41bf47e38fc6 0x136428d48e58b32))) (q (q (w 0x230e0ad88c29653 0x1bbe37783670aa1 0x2492595c9ad12b1 0x24964ac899f135a) (w 0xea41c3825503c1 0x2a7c26481f5008a 0x198435482d1059a 0x3fc2f787630ec2)) (q (w 0x9560ad8a6e808b 0x120a1c3c7070905 0x5162648145079e 0x1c4a1e7c40d0bb1) (w 0x137c28c448385ea 0x4061be8100965b 0x18c213ec27704f9 0x2ba431c4b318a92))))) (q (q (q (q (w 0x1d144ac4ae98c62 0x2c1e5798b06966b 0xe2c4c24b378b4a 0x261648883e507ce) (w 0x194a59cc4010a35 0xa2414682650136 0x89c36586b10612 0x2cf64cf86470456)) (q (w 0x14725a4c2650ca5 0x8b432e4b4d87e6 0x2b460e28ad08cbb 0x23ca5a7c2ab1059) (w 0x125c4794b5187d6 0x2d6e518895696af 0xb562fa82d509a5 0x17d642682f5106d))) (q (q (w 0x2154210837d0991 0x191241bc84f1096 0x50c3f7484d962e 0x640ed89da96bf) (w 0x27c40a082cf007a 0x2bac35b89150cbe 0x126424e86d896c7 0x2d9e2768aa096cb)) (q (w 0xcbc48bc9171229 0x7e413789da96d3 0x25c07581c3002a 0x25e0a180ed061a) (w 0x29d20e1c2e31099 0x8a457c426f8c02 0x21361858309044a 0x276e1fd83ff0cfd)))) (q (q (q (w 0xf941f383691275 0x133c4bf84d294eb 0x55e0ab880892ff 0x164204bc0970611) (w 0xaac4374809966a 0x227407f886a95f3 0xec61d885b0966b 0x27224d3c247134d)) (q (w 0x162c43d495392a6 0x7c25b5c311062a 0x88402b82070b2a 0x81e48c87d083e3) (w 0x1b2c5ac82a90fa1 0x2c2c17d88590c8e 0x2bcc36082068b2b 0x210c17c885905c6))) (q (q (w 0xa4a103c5951006 0x116430742938b66 0xb8c0e185958c82 0x7c23e8caf30efe) (w 0xf3c1f283e70a9a 0xbe411a80750f8a 0x2c5416941f1881a 0xb7c4f18140879f)) (q (w 0x244c06882a5054e 0x191c446899f118a 0xb3416e865090b3 0x29324f1c13d13ce) (w 0x278c4f8894d13ae 0x1ab632386610d5a 0x278e1cd81eb0b41 0xa9c03380690d59))))))) (q (q (q (q (q (q (w 0xc2c186885905be 0x2a7242ccaf30d82 0xb0c1844a4d876a 0xb0e0dc81c10512) (w 0x102a103c20710d9 0xe5c502440b8676 0x28161da8b6e90db 0x2ac2346c0ad0d19)) (q (w 0xe5c45e4a9d818a 0xaa406288ce9617 0xaa40ad8516919f 0x354271832696db) (w 0x26a645d89a896df 0x1ffc3fa89fb1001 0x2524287847e96e7 0x2c82287c95712d2))) (q (q (w 0x14a444d4b21865e 0x26743a48aea8a53 0x4023a4c8030ffa 0x137c23b410189be) (w 0x184415e89ec9007 0xaf60c88195046e 0xaee15d861313d9 0xf9a4cec2f910b5)) (q (w 0x29221dac3e9076a 0x25e41668a9f0bca 0x3fc33d86b71316 0xfa2169c4df05a6) (w 0x2a7e03f83470716 0x176a5bbc49f0a31 0x15ec2ed4b79846a 0xf061e08ad896f7)))) (q (q (q (w 0x2a223a0c9910e81 0x56c46749919322 0x13d618f84f4919f 0x2b4234cc17d0d31) (w 0xc4c2274a898a6a 0x83e189820e889f 0x16ea3cfc1950f3d 0xaf64b18a99057a)) (q (w 0x1fba2ddc49f0f29 0x250c5bb49f393e6 0x44c1a5818895a3 0x10ec55f8751092a) (w 0x2b6648889ae957f 0x13322f8c5f10919 0x2c5c32142e785ce 0x24fe2d2893e899b))) (q (q (w 0x13b426a81090fb9 0xe3a5bfc4bd09b2 0x2a82026c04d00a2 0x1f5c2fd4b839362) (w 0x128426f87c68faf 0x207a250c51d0a36 0x1de4381481f8c22 0x74c2ea470385c6)) (q (w 0x1cb42d988e50bb2 0x1f1c062884e83a7 0x4b6096812e8ef3 0x4be3df82b710dd) (w 0x1fd444180ff10bd 0x248e49181ee970b 0x2e2621f825d0bf9 0x2e2e0b083f51541))))) (q (q (q (q (w 0x211a5c7c9f31009 0xaac4594af995f2 0x26dc4594b9190ae 0x231e59188c69727) (w 0x2d62591c2a51191 0x2a743e14b958556 0x2004116879a953b 0x2e5e11688c48f37)) (q (w 0x1f725cdc05d0d69 0x220a177c2e305de 0xcbc23e4b9d89be 0x1bb617186ec973f) (w 0x16821cfc3a7073d 0x1f2a2dcc5990b72 0x22ec2c74ba18192 0x2e84429458f88ce))) (q (q (w 0x2df25d0cb9f08fe 0xfcc4354b7d873a 0x27f611189fc974f 0x2eae29581cb0b71) (w 0x2aa5bdc23316f5 0x6242fe40ab8c26 0x12442698187015a 0x73c21d8b27073a)) (q (w 0x16e605585b8975f 0x146428e83f11341 0x1040f986989763 0x49a34cc2cd0596) (w 0x1e6c462412786b6 0x15bc2c78b249767 0x13362ff84cc976b 0x1c4a20fc41f12b1)))) (q (q (q (w 0x1f543ee421b8436 0x3ce414886301e6 0x213a3eac96b027d 0x2e4c44748299502) (w 0x237424e84e692d7 0x28b40004a818a36 0x28fc5a28b1e8003 0xe9c1d6858a9727)) (q (w 0x71c0dd8542875b 0x258c1df8a98838f 0xa4e19082928a87 0x2c3e19188f1161d) (w 0xf442fd82730c69 0x23c41c78611086a 0x2d2139c3970812 0xf7c5c0438f8a56))) (q (q (w 0xf7e295833f06e6 0x10c449a883b121d 0x1f4c4f78b3e9077 0x74e5b881d28fa7) (w 0x243e1868307154d 0x24d6434852310cd 0x23ca46bc8d710a9 0xdbc1914b3f893e)) (q (w 0xd7c22d436f87a2 0x2ee637983d8976f 0x220205ec43b0179 0x7260a589630392) (w 0x2102440c1fb124d 0xdcc1914bbb8736 0x2eb44824373907e 0xc7c2e084350a06)))))) (q (q (q (q (q (w 0x2f1607f84c88a07 0x224a02dc17500b5 0x14cc44b88a70c36 0x275c537461b8a72) (w 0x2d6446086f09127 0x230601489e8914f 0x167a31ec39b0c79 0x289a02bc39b00ae)) (q (w 0x70a1cdc0b1015a 0x27a650e8aa10b8a 0x20b44a4862109f5 0xc9402e8b6e94df) (w 0xad43118826978f 0x21245b146238566 0x26c142882790a2 0x27c4114826302fa))) (q (q (w 0x2874416853d0d2a 0x45c29f426385c6 0x2afe3a88abf0226 0x2e4c5a286110121) (w 0x10ec55f814d147e 0xd9c2f88b46829b 0xc8c14389710646 0x150c5a289d10246)) (q (w 0x18bc0a542878ade 0xbc36e45f18012 0xbe3be814f1236 0x18d20a7c3b50645) (w 0x10c430884910fae 0x7ba48dc3230c5f 0x16cc09d85d9042e 0x4ee20289ff071a)))) (q (q (q (w 0x26d203ec57b00f9 0x22da0f7c31f096a 0x6222bdc719130e 0x28fc06e80d9022a) (w 0x53a4dac43b157e 0x253c261414f868a 0x2746598848c929f 0x25fa31bc7d70c6d)) (q (w 0x1f5e21d853f136a 0x2d14191881f0919 0x12342a48af492ff 0x15240578494936b) (w 0x2e222fbc5f70bf6 0x18b424689b50a92 0xfac5a545f78bee 0x1f463b487d0936b))) (q (q (w 0x163429888c90bc6 0x25643a285a505ca 0xb8c59b86470cc2 0x1f4646487d093ff) (w 0x2d6434a81390515 0x1ac436582a50482 0x1b6209cc2e30c8e 0x70c1d588c907fa)) (q (w 0x19ac2e54abf8272 0x163429889ff0bc6 0x25643a289ad05ca 0x2cdc22c86470cc2) (w 0x16940e183ab05c6 0xb941ae8a5885cb 0xe42e582a70756 0x1b2c4ac89ad060e))))) (q (q (q (q (w 0xb8c59b84590c8e 0x265a01cc5a50386 0x22dc23e888f021a 0x1c1c37985890bc2) (w 0x6424042e58bbe 0xe14214865507ae 0x17bc54b84bf0142 0xd842ae88ad05ca)) (q (w 0x21fc41586d906b2 0x245438386f31152 0x2bac3ae89590e8a 0xb8c59b84590b7e) (w 0x21bc0ee85a50386 0x16ba172c6fd0dd2 0xb9418c83310a46 0x70c4ac87450b8e))) (q (q (w 0x21bc2d287d11192 0x8ac41582270316 0xbf440242e59152 0xb9403b8abf060f) (w 0x177c1238a150a5a 0xe44ff87d10e26 0x1984454887f1056 0xb8c59b84590c8e)) (q (w 0x21bc45885a50386 0x4e418388448073 0x275a01cc86f0072 0x4e60a1813f00c2) (w 0xb960be81810b19 0x170c2e289d502e5 0x81e17a820682e7 0x23cc26d83f10db1)))) (q (q (q (w 0x250457d8ad71292 0x2742644307922a 0x245435480f913e2 0x13644c483d48633) (w 0xd6626b84d306ee 0xddc38c8b29099d 0x3bc0a086f50cf2 0x81c421435986b2)) (q (w 0xf5e1f98b66840f 0x51621180cd0289 0x108e106856f0ddd 0x257c59b826d1059) (w 0x15bc342426d9192 0x12fe4af8b4e88fb 0x25222c4c35d1511 0x62c4ad86db094e))) (q (q (w 0x1b3c11283ff07f6 0x16be57986c10f06 0xe5c1a3807f07d1 0x20b4162894c8b8b) (w 0x82417845c793e2 0xbc60fd882c8413 0x28722e5c601166d 0x2b0a2f0c22d02be)) (q (w 0x1f122f1c0651262 0x1ee4103466b846a 0x136c26e867e8d0b 0x1ba63dd84448db7) (w 0x81a37acb451235 0xdcc5d7451f8a3e 0x1e8c032884a8f73 0x1ec4032888e8f77)))))))) (q (q (q (q (q (q (q (w 0x1f3c06488568f8b 0x1ce639c856c9087 0x28922fec5fd040d 0x1dfc55748458aea) (w 0x246e579869509e6 0x24c61068ae30be1 0x16c24c4cb7b0e25 0x3e40a249ad83fa)) (q (w 0x2d7430a8a84828b 0x91c15286988c2b 0x56449f49d58382 0xe645d68aa2927f) (w 0x260e4c1820693ff 0x492512c52b0155 0x212c42b87db09da 0x24ae4958804824b))) (q (q (w 0x81a21dc43b040d 0x184c103425784ae 0x17e62fc82068c27 0x81a2fdc5fb040d) (w 0x177c296452b8a56 0x10c621882068a5b 0x81a21ac435040d 0x110410344398872)) (q (w 0x10fe21f82068883 0x81a308c611040d 0x96c103425d84ba 0x28b6516820684b7) (w 0x14ba50bc5df142d 0x177c525452f8bbe 0x296653482069497 0x81a47ec8fd040d)))) (q (q (q (w 0x177c5a14a6996ba 0x2abe5a982069547 0x81a46ac8d5040d 0x177c59249339266) (w 0x27de4fb8206957f 0x81a571cb61040d 0x177c15f48b5916a 0x67e2ef819e857f)) (q (w 0x81a50fca1f040d 0x11ec10346078c0e 0x144e289820688f7 0x81a24dc5df0935) (w 0xb5c103483f907e 0x14fe29f820685af 0x81a13ac275040d 0x177c1ee41d183a2))) (q (q (w 0x25764ae820687bb 0x81a397c5df0e5d 0x145410344fd89fa 0x1b4e36982068a2b) (w 0x81a34fc69f040d 0x106c10341d583aa 0x1fb63f682068837 0x81a47ac8f5040d)) (q (w 0x177c2f647518ea2 0x1dd63ba82068bdb 0x81a135c26b040d 0x177c08641a38346) (w 0x2a165428206821b 0x81a0b4c5df02d1 0x177c1e044498892 0x1e2ef80068783))))) (q (q (q (q (w 0x81a05ac0b5040d 0x24410341cf839e 0x1a762ef869c8123 0x2f22340c5df0d01) (w 0x177c3cf4af58bbe 0x110e2ef84428f3f 0x118a007c00f040d 0x205410344638bbe)) (q (w 0xb5616a8206902b 0x81a15dc2bb040d 0x177c3a442bd857a 0x207e40f82068e93) (w 0x81a511ca23040d 0x41034b25975e 0x2ca65d582068003 0x81a055c0ab040d))) (q (q (w 0x9cc1034b3196fa 0x2d0e5c4820684e7 0x81a381c703040d 0x1f5c10345b98b72) (w 0xf7e1ef82068faf 0x81a5a5c5df1769 0xdcc103438f871e 0x5360a6820686e7)) (q (w 0x186a4bfc97f040d 0x18dc10345df8bbe 0x18be31782068c37 0x81a31bc83b040d) (w 0xa1c103483b94ca 0x7be0f78206850f 0x81a281c503040d 0x2f410345f78bee)))) (q (q (q (w 0x29965608206817b 0x81a37ac6f5040d 0x24c410347b98f72 0x185630a82069263) (w 0x20b2103ca25040d 0xaa43df4a258552 0x256429189b89583 0x2d3e4bc86449373)) (q (w 0x2d4e43480b710cd 0x1baa4e9c05d13a5 0x26dc42f46eb87fa 0x5945494b5d90d6) (w 0x59624b87db0f7a 0x220642d84971101 0xafa5b0c9b710ad 0x255a15fc4cf08be))) (q (q (w 0x2c6214ec29d12d2 0x8fc2fd4b7d807e 0x2e4e0b787bc9713 0x20b25d5c05d1119) (w 0x211c5c98baf85c6 0x20f641e882e976b 0x178a5e4c2a3133d 0x2ba25e5c679130e)) (q (w 0x2a82574c07d0af2 0x127c4a44bcf89be 0x2f4e0778a7a97a3 0x1ba25eac5ff0c4d) (w 0x2d543a3416f82de 0x217c170882c8dd3 0x234c18447478fc2 0x2a823f0c2ab0c4e)))))) (q (q (q (q (q (w 0x1c6428d48d387d6 0xa2c00f828896ab 0x460b08010803f 0x147c05a80af0ea1) (w 0x7ec3ca40b58a7e 0x2e4c24b8b4510b6 0x28fc16c869f0bfe 0x58621d84d309b2)) (q (w 0x215c3d18a570119 0x146a046c3f307ea 0x12c5c9808d0af6 0xc941b6884b00a2) (w 0x1b4c45a8513101a 0x13641bb88f502c2 0x134c5168a3f0646 0x97413a843b14b2))) (q (q (w 0x12e16c80b50a3e 0x2d428f82d50d3d 0x2034331804a80a3 0x28fc5a286d30122) (w 0x2d428f825d0876 0x1eec0ba808a8097 0x17424a8a45004e 0x2e4c09f8141017e)) (q (w 0x1c6408b86790fde 0xf0c36984970a32 0x46c27c895d077a 0x23f402580ef0222) (w 0x136405a843b1726 0x215a013c0511266 0x1ccc1f583f31486 0xb641c88593168a)))) (q (q (q (w 0xc941a0834b1096 0x10ec5c98495148a 0x125c0e78377004e 0x27c43f7404b8da6) (w 0x12c05f8b9301ba 0x12e21d84d301de 0xd3c2a485d50249 0x242c1918ba50716)) (q (w 0x17ec1b4849708d2 0xb5c05984951076 0x154025880d015a 0x9c21d81cf09a6) (w 0x1462ff8b888097 0x211c1748aa5059a 0x3bc1db80559726 0x2eb449d87db0002))) (q (q (w 0x1c9433084d90876 0x125c425804b169a 0x2e4c46340019726 0x12c00084b709b2) (w 0x27f44d4400190ae 0x125c26c81070fb6 0x1543ed408b8096 0x4fc05f870f09e2)) (q (w 0x10ec077808b0fde 0x146439286611226 0x12c26c84971726 0x88c57e4055908e) (w 0x15451f8b451352 0x146439286cb0876 0x12c26c84971726 0x2d7a000c3b70002))))) (q (q (q (q (w 0x1d440c480bf01b2 0x244c01384cb0732 0x125c5c985190e4a 0x174000804b09b2) (w 0x44c3f74055817a 0x3bc51a81410312 0x17405e8055145a 0x244c45d802714ea)) (q (w 0x125c5c985190e4a 0x6000804b09b2 0x4541f585010fdd 0xe6c077880d12f6) (w 0x2e4c04982d9144e 0x12c26c80270876 0x441d80bf0da6 0x19ec4bc845680ab))) (q (q (w 0x1f6c2cf89290b46 0x2cc43f688470fde 0x2b44068663022a 0x12c26c8b930996) (w 0x441d80bf0da6 0x12a4538408b8876 0x1dfc28d85190946 0x2144046caf30e32)) (q (w 0x12c26c8b931092 0xd3c1a9884b0b0a 0x1ef402a88b50a56 0x61c2fd85ff004e) (w 0x20ec0458a2d073a 0x22e21d80010da6 0x1fbc42b814d0d15 0x244c4a089290946)))) (q (q (q (w 0x190c55287890f0e 0x20ec05f84d91726 0x1f6c17480551096 0x9c16c833f175a) (w 0x1560258001116a 0x17fc30d868b1291 0x10ec5c9884700aa 0xb642a4883b09b2)) (q (w 0x12c00088b5004e 0x31c000c3b70116 0x12e570858e804f 0x2d4202ac73d165d) (w 0x2032045c4971726 0x1e8c045807116ea 0x117c4ff88f30802 0x252426c81650646))) (q (q (w 0xe1205ecb93092e 0x235c4dc858b03ba 0x266442380bd10a6 0x12f40b2832308be) (w 0x13641b788550b4a 0x19fc3718aeb0e86 0x25241d584e507fa 0xf1c24b8b9311e6)) (q (w 0x162a05ec84910a2 0x214c46b89b914da 0x215c37185a510aa 0xd4c0cb89f50cfe) (w 0x212c4248851063e 0x19fa063c52d10aa 0xcb419a87ef1126 0x235c49785410102))))))) (q (q (q (q (q (q (w 0x25c42ac856f0422 0x215c4cc882f108e 0x31c19180bd08be 0x202c428884b06de) (w 0x136404581651092 0x255c51888f30756 0x245432f8aeb0e86 0x13943de8b450bea)) (q (w 0x125c3aa884f1292 0x41c2b340819726 0x5944298b6904a6 0x2f2205ec4970bea) (w 0x2a644f680c78446 0xc8c234845f017a 0x1d544278b450116 0x23cc04083f310ae))) (q (q (w 0x20ba045c4971726 0x2ccc12940bd8822 0x214c5d08b690832 0x215c3d1808b017a) (w 0x213c04083f307ea 0x252426c81650eaa 0x25a424b8b9311e6 0x2065a285f512ae)) (q (w 0x152045c4210041 0x2124428895b0cca 0x204440405590b6 0x150a05ecba90103) (w 0x43c40640dd846a 0x202442a41118216 0xb4426483ef0bce 0xf401f87a31096)))) (q (q (q (w 0x1adc07f805f00ce 0xf3c02e8aeb1316 0x276c03541179726 0x45c32b8649060e) (w 0x2ac426d80c30182 0x21444a488f3079e 0x125c5c988491016 0xedc42387ef0102)) (q (w 0x195c5d840c38f7a 0x2a7c060884b00ce 0x4440a0813f0026 0x2124405885101de) (w 0x1fbc417808102ca 0x30c42780bd0f7a 0x2bcc38c84971726 0x1a5a060c9150cbe))) (q (q (w 0xc7411a85d90772 0x212c1c588cc8223 0x2e4c0888857136e 0xe2c5de83e08223) (w 0x4443d183f51096 0x13c447983eb0182 0x125c05e80c3109e 0x20bc04081651726)) (q (w 0x212a040c82f05fa 0x1cc205ecb9316c2 0x1d7c4ab40c1893a 0x48c13d85f08187) (w 0x446119823114ce 0x144208bc2ab0611 0x28a2092cb090416 0x2b4408b414d962e))))) (q (q (q (q (w 0x5962d289b882c3 0xc320bac5630c4d 0x127c15042119286 0x1b456442318556) (w 0x253c28d406d82d6 0x1bc407f8a728467 0x9d64e3888c84bb 0x8ca168c3871229)) (q (w 0x23041f483eb06ee 0x392018c0290062 0x2b6407140e580c6 0x39421880630162) (w 0xb5626f80308467 0x19fa183c4d91541 0x206444b88630272 0x197c26f84e910ea))) (q (q (w 0x2454479845314ba 0x2fc5c1832d9542 0xd4c1f5823302d6 0x122c01483b50646) (w 0x39424385d10862 0x18c071871305ea 0x3cc28042338162 0x1ed40b687f0866b)) (q (w 0x25dc41a83350fde 0x2fc17a811f02ee 0x2c4071800502d6 0x1fe44d88030823f) (w 0xfac08f87128063 0x2c403180e30ba2 0x2a8c23084650642 0x394243848b0466)))) (q (q (q (w 0x1f1c5768862823f 0x13a443a8819112e 0x27c455088f305aa 0xfac2418013017e) (w 0x38c018811f135e 0x106407280b100c6 0x6444d94031888a 0x14bc2cf8a83035e)) (q (w 0x21b45dd804f009a 0x1365358a03072e 0x1340c281890b41 0x280c1cb8029147a) (w 0x2c4018843b085e 0xc6072848b00c6 0xa43708ac90285 0x13605880bf00ba))) (q (q (w 0x122c48a865f07d2 0x2104389404f81ca 0x13e072848b009e 0xec133809f0be5) (w 0x27c40df85ef1522 0x215446b8013111a 0x202c424880d1726 0x2bac3a189570ebe)) (q (w 0x5b617a885c823f 0x16442c581f703be 0x195c2738b3883bf 0x21ec3d788af020a) (w 0x5fc124824703be 0x1c640df85ef0a72 0x1d0c4ab875f15e6 0xa8c2e3410595d6)))))) (q (q (q (q (q (w 0x22c417a863910d2 0x1faa0efc7cd095e 0x1f2c17a89350292 0x41428e81df0a46) (w 0x5ac44689f10076 0x2bcc38c80bf0026 0x14b43be86470d62 0x63c11e8220820b)) (q (w 0x47c0828185031a 0x1c4c1f383eb06e2 0x2fc48a865f009a 0x122c24380b10832) (w 0xc8c1a98377097a 0x18ec3be842f0716 0xc4296804f0732 0x416072843b00c6))) (q (q (w 0x23041f380111755 0x2c405f810511e2 0x13c1cc842f0916 0x1341f3401181ca) (w 0x4448889150cbe 0x13c1cc842f0916 0x23e42c5401181ca 0xa44cd8743028e)) (q (w 0x1ffc37087fd15d6 0xc8c31d877d0022 0x13c1bb838b0732 0x2c421d842f0a5a) (w 0x26f2008c03101ca 0x122c05886e10052 0xa5401880e50022 0xa52026c0b100c6)))) (q (q (q (w 0x38a027c0630162 0xc8405883a31556 0x44243848b1546 0xa54031803101ca) (w 0x26f2082c0630162 0x2fc0b5888d00ba 0x13401880110916 0x9d208fc0e5009e)) (q (w 0x2444026848b017e 0x3940828431023e 0x281401180e2809b 0x18c05883e30746) (w 0xc402780110916 0x414218811f1222 0x46026815301ca 0x2c4008802900d9))) (q (q (w 0x74a008cad3009a 0xef454740238dae 0x284510842c8053 0xcbc5b482d1089a) (w 0x22344f8803b00d2 0x231422c896c8063 0x13659b814d105a 0xeac0758bb701d9)) (q (w 0x1b63cd830a809f 0x24e04980110765 0x1d0c45b890916d5 0xc3c48a8aeb0de6) (w 0x2ee2072c5850622 0xbf43f9891500ca 0x8d43d38311061e 0xbdc3f940e581ca))))) (q (q (q (q (w 0x21c40728712820b 0x47e5a2809281cb 0x3243e041479196 0x53643988610293) (w 0x1d8438381491475 0xc4c18a82470bde 0x95416286bc82d7 0x1ac43e082a91232)) (q (w 0x28ec38486cb1226 0x2b4c3f9818d81aa 0x21fa0c7c48310ba 0xa1c54488d10c56) (w 0x91c11182250cfa 0x233c35a87a70482 0x204c02e807516da 0x1c4c29d85bf062e))) (q (q (w 0x1f041548093092e 0x120c42e818f10e6 0x25dc3ef41d381ca 0x1dbc0bb80ef01e2) (w 0x119c23583eb081a 0x24341da83e70b02 0x125c1a281d308ea 0x97443a81370126)) (q (w 0x56c1898311018a 0x21740c788730f82 0x1fca072c0e50906 0x1c4c072818f85fa) (w 0x74e0ae87c081cb 0x1cb426f81d909c1 0x2d4191887505c6 0xc4c2958aaf03aa)))) (q (q (q (w 0x2f320efc2f510ba 0x8ce1718b5913aa 0x17bc3b186cb0cc2 0x21dc18a81df048e) (w 0xbd442e82810626 0x28320efc0e510f6 0x217411ec313062a 0x2e5454c887e8483)) (q (w 0x9042958a59081e 0xbd442e858710ea 0x1e9c047823501de 0x19436589130eba) (w 0x28ec5b787090e02 0x74c0ef887301aa 0x39443d8313061e 0x24c0c6887283a7))) (q (q (w 0x14ac36b8372831b 0x9061e88a3c83bf 0x21cc43a8345072e 0x77c123816b008a) (w 0x21ec1898315031a 0x5b40e9887101ca 0xc4c1888bc4808b 0x30e061823c82d7)) (q (w 0x1a7c191846d0f71 0x6362958aaf16e2 0xe5c04983450481 0xd626f803483a7) (w 0x414022c0451065 0x8c0ca8582820b 0xbf40ea83230b66 0x14ac02287f3155e))))))))) (q (q (q (q (q (q (q (q (w 0x75608280e510f6 0x4cc43a80f50fbd 0x2a4059893314b2 0x8c27e832304be) (w 0x7640ca8203040a 0x260c37481c90b06 0x217429582810622 0x39443d82fd020a)) (q (w 0x268a054c0450fe6 0x15f41a6881507b6 0xa44363826b0ae6 0x14ac27e878d1246) (w 0x238a059c5b50b66 0x12421a887509be 0x2cc0c98615177e 0x16cc1b982e313ee))) (q (q (w 0xc4417e80a90b46 0x1143f982810626 0x2174072887b0a56 0x12606181d5020a) (w 0x1fcc02482f710b9 0x1dec5d64045808a 0x12621d8397120a 0xb42054cb790f4d)) (q (w 0x5244398313061e 0xfac05440b390e6 0x21c41ec88b700ca 0x55c43a87df0092) (w 0x191c35486cb02d6 0xc3c4ac8945122a 0x217417e87f30622 0x107c2ac80b305ea)))) (q (q (q (w 0x11443c8315061e 0x1960b5818e8093 0x1260b680c30091 0x2f52054c0c310b9) (w 0x12441940b38ab2 0x30e15487c08093 0x122072c6110645 0x26d42c540498186)) (q (w 0x25143a28541116e 0xc3c4ab89591462 0x11443c83150622 0xc3207ac04910f6) (w 0x191c36580c302e2 0x10343d385d70446 0x28c42a085590baa 0x162c2d1830f12ae))) (q (q (w 0x21ec18a89590e8a 0xc4402288790092 0x22e2022c0f510e2 0xc441878959128a) (w 0x30e0a482d08093 0x28d40ac83eb16cd 0xe6c5d6811d0fbe 0x20ec2898b25144e)) (q (w 0x5aa07ac1370876 0x47643a81059606 0x20cc17a885d01ea 0x52617a883281eb) (w 0x47642e80b50239 0xa0407a82d90292 0xb6417a811c81eb 0x1b7208ec8330502))))) (q (q (q (q (w 0x1c6452a415980fe 0xc8c3ec87a715e6 0x20cc05684950672 0x47424b804510fa) (w 0x10fc513843f01ea 0x2174082887507a2 0x5ae07a811d0292 0x2e9431e85c50d7d)) (q (w 0x21d41b7816b0876 0x4740a4885d020a 0x20cc0c7883301ea 0x3d4061887281eb) (w 0x2a2061c313061e 0x30e06180a98292 0x21f4061804910e1 0x11045134049808a))) (q (q (w 0x2d40a640c3871e 0x1aa4383806510ea 0xbd442e852b122a 0xa0441980490152) (w 0x25643a28a968093 0xc54188804910f6 0x2d2022c04510fa 0x2122024c52b05ea)) (q (w 0x2b9a022c04505f2 0x125c277406589be 0xe4455984d28153 0x24c45d895481eb) (w 0x1160228832820b 0x50208ec4391445 0x17620a4c06701fa 0x2ab409f414d881e)))) (q (q (q (w 0x8b40af899e82d7 0x150424785ee82bf 0xe5c52989e482db 0x13d4269418f9576) (w 0xe5c51641c9885e 0x80e543813e83ab 0x816479849d0659 0x2ce211ec44f08fd)) (q (w 0x17d20b8c1710422 0x84619283450ed6 0x12ea059c0b30bf1 0x23fa120c32306e6) (w 0xd444f884f0556 0x281435585d8806b 0x23941bb803502a6 0x1cb430385b315c6))) (q (q (w 0xd646a85590a56 0x10ec01a862d03a1 0x6b401281a70832 0x154c46a8685092a) (w 0xf7c24b883f06e6 0x2e1c1a5802b094a 0x29a2012c52b000a 0x14ac005843f0c6e)) (q (w 0x90421884908057 0x7ac389403586e6 0x1cb4012802b030a 0x32015c52b006a) (w 0x36295871f0eea 0x106c24280ab1651 0x79c0f6800d0d8e 0x94005839503d6)))))) (q (q (q (q (q (w 0xac29580350e5a 0x6bc0c88922801b 0x17f440a8257043a 0x10fc5a184490bee) (w 0x94015800d030a 0x3629580350e5a 0x1b7a012c0bf02a1 0x127401d80f9003a)) (q (w 0xa7444689f105a2 0x1892015c0450842 0xd62b0854106ae 0x5ec0c085471039) (w 0x54e24f851c8157 0xfc40a489e70db5 0x245447989490cbe 0x25cc09f4191808a))) (q (q (w 0x122451941a78516 0x6be22684c2835b 0x1f3a074c34501d1 0x3bc48a865f02aa) (w 0x42c3f281131002 0x1e52089c06310ae 0x12dc45982af02ba 0x2320aac4d9092e)) (q (w 0x222c4df858515e2 0xc8c1a9815508f6 0x1f3c2fd85ff08da 0x1d4406c80af1002) (w 0x136451f88a50016 0x114220811309a6 0x210c554850e811b 0x215c04688950226)))) (q (q (q (w 0xb8c266408d883a 0x21ac220825b0bf6 0x23408984d309b2 0x23ca046c4830882) (w 0x1952057c917079a 0x1af4147891d033a 0x21aa06cc04501aa 0x2f1c535411385e6)) (q (w 0x56c09841558b82 0x1f3c0adc2a9018a 0x2b4c400886b011a 0x1c4c17a87131636) (w 0x79e4a98200811b 0x69a089c2e30225 0x7ae4358b35048e 0x1144330824f0599))) (q (q (w 0x2cb454a87710e4a 0xbcc435811309be 0x23444e80950c3a 0x2b4c40081630502) (w 0x1920f6ca1f092e 0x22740f688b30226 0x2b4c4008163011a 0x19e438c8b2c80cb)) (q (w 0x225455482550227 0x22740b187cf00ca 0x1965698801011a 0x14620f6c4df1139) (w 0x19e438c81ed1552 0x23456e8895011e 0x2b4c400806510ae 0x806089808e83db))))) (q (q (q (q (w 0x4fa120c85702c6 0xe9c26341138226 0x140433d83431316 0x12b426f813f0faa) (w 0x2fc3e7815d0952 0x229404a84970922 0x11cc5698801113a 0x7b604681ed087e)) (q (w 0x1f3c0ae80c50225 0x2274032885703da 0x1965698801011a 0x1952001c0450005) (w 0x11432b41ed808a 0x956022831a849f 0x1b6212bc0450cfd 0x114344425b808a))) (q (q (w 0x9d6022864884bb 0x2652148c0450c99 0x1144c04295808a 0xb56022836a858b) (w 0x1e82179c0450791 0x1143c042f7808a 0xc3e02283f685fb 0x256a188c045128d)) (q (w 0x1144d04313808a 0xc5e02289e6862b 0x29c218dc04513ad 0x114477432d808a) (w 0xce60228a4e866b 0x116a1a0c04515ad 0x1145b1434b808a 0xda602286ac869b)))) (q (q (q (w 0x216204bc045012d 0x1144b2436b808a 0xdc60228b6486db 0x1baa035c04500d5) (w 0x1140934387808a 0xe2e0228bb0824f 0x188a1c7c0451501 0x1140b94395808a)) (q (w 0x4e6022813882e7 0x29f21cec0450b5d 0x11436d43a3808a 0xc60228030874f) (w 0xa32022c045009d 0x2c071404f9376 0x1c5c03d871281c7 0xece0a88ab5087e))) (q (q (w 0x14647680511299 0x3ca0f8c2f503e1 0x2e4c41340f3826e 0x90c12587ef10aa) (w 0x6dc34a8a7b02fe 0x140cc81b316a6 0x2bfc11041b7864a 0x14bc43681b70497)) (q (w 0xbd417780ef1082 0x28cc03180530f66 0x43c08a807b0732 0x16f42e98220836f) (w 0x97c0c981950366 0xb6427c859f14ca 0x6dc0e780b5077a 0x2c0028053021e))))))) (q (q (q (q (q (q (w 0xe6451982f507ca 0xe64348806300f6 0x1534125419380f6 0x285c22f8631032b) (w 0x22ec0ca872e8367 0x14c00581b30e82 0x2e08d810f05de 0x10d43a088bb103d)) (q (w 0x215a005c00b032b 0x138c04741b38b5a 0x10645d981b301aa 0xc8c48883bd099e) (w 0x210419288bd0016 0x18c2fa83e507d6 0x1403d81930c96 0x4543d980ef0732))) (q (q (w 0x2e08d810f05de 0x2d2c26782bf15e9 0x210400588f1032a 0x64c32583e5117a) (w 0x2e1cc800500f6 0xc9412981a50e41 0x1ec1f283eb1082 0x2c08a87b30732)) (q (w 0x43c03181930bea 0x211c49f87da8017 0x28642de411590aa 0x153c1df82210ba6) (w 0x2c436859f04d6 0x1ec32583e51082 0x64c00280530732 0x2e1cc807b0d22)))) (q (q (q (w 0x14e42b8b390f45 0x21544348b951161 0x2e005871280f7 0xc9c1f5867916a9) (w 0x273c517411b82aa 0x23a400581890016 0x9c40fc8a8882ab 0x23fc4c9899f07e2)) (q (w 0x64e0b18b3f11da 0x95a0cac43b09a5 0x180c12481a584ea 0x2d6c2bb41b38516) (w 0x16cc02b813a836f 0xd941b84057880a 0xd541d5844e8277 0xaac46f86288443))) (q (q (w 0x97e057888c8497 0x267c17682b50ca1 0x2bcc3608783118a 0xcbc181833885eb) (w 0xe0419b43999642 0xb2c02082cc866f 0x1a5414289f0876b 0xee6508830a876f)) (q (w 0x7ae15480c503d5 0x1f3a1dec151132d 0x13741a541eb83d6 0x146428e835f002a) (w 0x19bc4a080ed01d6 0xa2c0d3803b0d5e 0xa2e062815d0a2e 0x147400a80fd0089))))) (q (q (q (q (w 0x3b409f86b50a32 0x574337865f1282 0x17943b84015818a 0x95412880fd09ba) (w 0x199c33486a104ea 0x5c04c845d0172 0x57407680eb06c6 0x6cc19a401784ce)) (q (w 0x3f400d84dd06ba 0x4fc35a85190a3a 0x19b433886790e4a 0x18ac1468267002e) (w 0x543bb86af13ba 0x12bc0ae80c50516 0x5e13a8650802b 0x22fa022c1630fe1))) (q (q (w 0x2544262409989be 0xfcc1ac40b9859e 0x127424c873081d7 0x75c2108145080e) (w 0x1aa4383865f065e 0x2ee448a40ed922a 0x1c4442b413f865e 0x6ce1b08b1282bb)) (q (w 0xc2c1868b4d04d2 0x48a0ebc6c10e32 0x84a128c543168a 0x299a109c56f0f3e) (w 0x69a133c543168a 0x9ec12841a7818a 0xabc0d3426784ce 0x223c42582470f86)))) (q (q (q (w 0x285449b8116834f 0xa2e544862684d3 0x264c4628677024d 0x49e19989491542) (w 0x1c52157ca9d1095 0x1bfc279803f084e 0x24543548817173a 0xf541d48aa0807f)) (q (w 0xb3e48a86f307da 0xa6a11cc2391515 0x95a14dc14100d2 0x7fc0eb434b8d9a) (w 0x1c4a0ffc5cf0b9a 0x9d41d34359846a 0x22dc1ea801d06ae 0xd7e0a480f90982))) (q (q (w 0x95a06bc29101ad 0x52418b8191094e 0x289a148c9150cbe 0x18ba1b1c43d0216) (w 0xe4c34b43a9896a 0xefe189818a8727 0x1d9a1e1c4970125 0x1d438943c985c6)) (q (w 0xf463008b8c879b 0x2eba1eac65904b5 0x115416a43d982de 0x246c537878b07e2) (w 0x137c5e787551492 0x2bac4bc8a7705c6 0xeba16acaf30d82 0x1600280710692)))))) (q (q (q (q (q (w 0x1c64f88ba309e5 0x1c645588afb0521 0xd5428e434995e6 0x13a418a83710902) (w 0xf7e1278370875f 0x23fa1f0c06905f9 0x2da19ec8f3067a 0x202205bc01b003a)) (q (w 0xa52020c0410086 0x226214ac0cd08f2 0x28921f1c8190062 0xec04b43e785c6) (w 0xc2e16f830a812f 0x11fa089c0ff0225 0x234432d89690496 0x10602081408497))) (q (q (w 0x7401d83ab0479 0x22344a4870706aa 0x23cc48a891713e2 0x8f614e8819112e) (w 0x23cc44288170441 0xec00e825f1292 0x1c1c23f89f1111a 0xa7648b8221922a)) (q (w 0x19bc32f86c1012d 0x2bcc4f8888d0e6e 0x206444b884f122a 0x26604c8862812f) (w 0x2892072c38d01c9 0x1b341d343e98746 0x1c1c21b83550116 0x22e48a894911e6)))) (q (q (q (w 0xd561f582231531 0x245a12bc6f904ad 0x4fa1f7c29d0f22 0x83c03381410086) (w 0x25141b283f1173e 0x23cc069891312d2 0x191c4ab89591292 0x1a4a021c32f16d2)) (q (w 0x275209fc1a103da 0xb7c42641a18602 0x34c0f682750316 0x1b2c48986cf0286) (w 0x147407b80fb0e4a 0x1eec3d183f50e6a 0xc06425880b10a2 0x156431589030e45))) (q (q (w 0xfde2b7866a86cb 0x2002203c0d51639 0x10364028b8f0542 0x9d403583a71671) (w 0x334069824e84eb 0x22c0158a7706e2 0x202c021884a8117 0x10e06a885101aa)) (q (w 0xe9e44389b71155 0x4ee14a813b0945 0xe9a20ec04307dd 0x8ca021c3ef0086) (w 0x2bac35b8af30d82 0x22c5be83ce8467 0x245435488471052 0x1084575875d159a))))) (q (q (q (q (w 0x22c06a802a8117 0x2bac3ae85df159a 0x20da045c5f50842 0xb8c02643a7811e) (w 0x107e4d889e887df 0x211c4ba830110b5 0x8843b54301932e 0x35419387c5093e)) (q (w 0x265c48a865f0602 0x201447587b08443 0x1f14193442790de 0x197c110878310b6) (w 0x265c32386cb122a 0x88453187f08443 0x21541f788568443 0x10b6428880b108e))) (q (q (w 0x7a013c0d5004d 0xa541b844358d1e 0xb3c47986f3052b 0x1e8c3dd83f50666) (w 0xb3e06a880b10a2 0x10de293824f0e55 0x131a21cca611151 0x69221fcaa10796)) (q (w 0xcf444684a700d2 0x267c27f82230522 0x21944078af910de 0x3fc07c882915f6) (w 0x245432f81491282 0xa2e176828a834b 0x197c0a084df087d 0x125c2f14291922a)))) (q (q (q (w 0xa4417c81a4867b 0x58c3898aeb1316 0x45c031884e834b 0x227c32382e30d96) (w 0x69456d843f90c6 0x12c454441a5826e 0x267c493862705da 0x203c3df812f105a)) (q (w 0x21bc3008af30eda 0x21bc32386cb0f06 0x2852097c5bf0a76 0x9a2220c85b05c6) (w 0x543df426985c6 0x3540068996802b 0x1740124449817e 0xf0e1e18996804b))) (q (q (w 0x217c4478b951095 0x21bc57c8926889b 0x2ac401283ce88af 0x24c24b8457004b) (w 0x191c365844d0116 0x11660d2853b00c6 0x17c03082650669 0x20b444689f1129a)) (q (w 0x212c46187c280c3 0x217c5c282e300c6 0x2cb20d2c1a5026e 0x4a400a4265819e) (w 0x2be44078865092e 0xa6200ac86f108e 0x229a094c0931676 0x10c40fd8ab5017e)))))))) (q (q (q (q (q (q (q (w 0x24c0ef812911e2 0x69422c8093002a 0x714329401580c6 0xbb418686bd0c9e) (w 0x183436586b111a2 0x1c9438e816101f2 0x99426f82010b76 0x203c4328997019e)) (q (w 0x11644238af910de 0x200c4cb412980c6 0x5600a812902c3 0xd92094c0d51561) (w 0x1df41bc84970332 0x5421f41a58126 0x20c44db401582c6 0x2f3a0efc883113a))) (q (q (w 0x217c435820187e6 0xd24255819084cb 0x540f588568323 0x2454354829083d7) (w 0x3fc0d3829181fe 0x77c00a806304ca 0x100441c41a7802a 0x24c06741df845a)) (q (w 0x18c0f54265892e 0x21bc57c82a083d7 0x24c24b80250533 0x69c1e3853b0116) (w 0xa62012c1eb00c6 0xf0c15041eb84ca 0x227442782310556 0x69c00a8025113e)))) (q (q (q (w 0x2ac2012c16f00c6 0x222c03188570322 0x2274452882510d6 0x173a0c8c0151166) (w 0x6420d3c3f303ae 0xe0c03541d78402 0x32c1a186a91112 0x24540af80190892)) (q (w 0x22141e78ab114ee 0x12ac253885f102e 0x212c51b82310542 0x4dc0eb8b85111e) (w 0x646012819100c6 0x213c1558baf10c5 0x6460318191113e 0x6b2074c0e90125))) (q (q (w 0x1d4002815101c6 0x38e0f5886a800b 0x6b60318191002a 0x44089800d14a1) (w 0x19442b841b0892 0x14ac0318191002a 0x1960d680ff004a 0x2ac20ebc06303f5)) (q (w 0x94031885b0892 0x25d415041eb835a 0x205446880b28403 0x291c0cc867d047e) (w 0x80422489670b0e 0x75c4cb80ff0a56 0x6b403281eb01d2 0x64401280150a56))))) (q (q (q (q (w 0x1fc1d9406580c6 0x1408989ab017e 0x4dc0498345092e 0x294412040058e26) (w 0x9400a8005132e 0x3fc03280630322 0x3541de4005835a 0xf3c558805d017e)) (q (w 0x7ec150402590b6 0xd3203fc093092e 0xff4066825b1596 0x2cfc5588a7709b6) (w 0x2144405885508ee 0x3fc15582b3056a 0x2cc09482008167 0x14012807f132e))) (q (q (w 0x6b403280630322 0x961188996800b 0x22443d4807502a1 0x171c0af8713017e) (w 0x227c44e884f0556 0x644031800510c6 0x146a002c163002a 0xe2a00ac3ed09d2)) (q (w 0x5415886590682 0xbbc276876680cb 0x14945a040758fba 0x190c3c183b080ff) (w 0x19e44bc86c10c82 0x8a41d140b38cf6 0x7a44c98b8b0956 0x21bc407886508ae)))) (q (q (q (w 0x1cf2074caf9108e 0x217a089c5690626 0x3a603187a501d2 0x197c094c3170271) (w 0x68415286bb0ca2 0x1a6a09cc229044a 0x24e406881e103da 0x3ec07b81390262)) (q (w 0x1f141238225084e 0x22a4415885b0f62 0x1bcc19e4139826e 0x191c48a88f31226) (w 0x28244e6801e82a3 0x544110401f8d26 0x20320c8c3f5026e 0xcfc21e8bad037a))) (q (q (w 0x6862498b870922 0xc044ba82b315c9 0x2c1405f87db0342 0x89411480b31586) (w 0x1440580810f46 0xb8c03185bf0b0a 0x7a059c60101d2 0xd840be81f30626)) (q (w 0x2b944e28535038a 0x91c15587e11272 0x14ec17186010166 0x18c0748a1d0272) (w 0x4f4098401f8b0a 0x7c3dd82ab04d2 0x18c0748a1d0272 0x8cc425401f8b0a)))))) (q (q (q (q (q (w 0x18c2c2801f110a 0xbac145401f81d2 0x115c416876d0956 0x180457c880f15e6) (w 0x71408940b390de 0x2b944e287e10956 0xcac1e940e98c02 0x7b4189806907e2)) (q (w 0xddc2f785250e52 0x136426984d50832 0xfc418841138b0a 0x1bb428d845503ee) (w 0x5408988e70c86 0x1d6c4bc89410596 0x3ec07b88f7130e 0x1b0436186c901de))) (q (q (w 0x91c2c28bcd0772 0x1614119411385c6 0x1fa09cc85b1152 0x95424f87290df6) (w 0x13fc27280550626 0x23444a08753002a 0x1b14364875b12f2 0x180442886c10d86)) (q (w 0x8bc0fe8b0680ff 0x1e0c5e68b590382 0x202c171860100fe 0x161425e853b10a2) (w 0x6f407a869680ff 0x14d4127831481eb 0x3dc0be80d10956 0x2b943f089c501f6)))) (q (q (q (w 0x180413489390262 0x1fc12382ab05c6 0x7c042812f0272 0x7e00285bf00c6) (w 0x27ac25584e9089d 0x2b944e280fb01a2 0xb8c13481310eb6 0x28dc34086c1048e)) (q (w 0x221440b844d1096 0x18c0978139003e 0x1b045628314803f 0x2bcc55084ab124a) (w 0x21bc43583f3136e 0x1fe432880f10be 0x1d340d3412f803e 0x263c52f82a08273))) (q (q (w 0x216a0d0c88f1116 0x3a20d3c8a90466 0x215c5c8811305c6 0x16140d38825114a) (w 0x2144405839481d3 0x1dfc5ac82ab0c42 0x12ac25386c10e9a 0x3a4089c9b715e6)) (q (w 0x161429d8063034e 0x684097801f000a 0x8ac21a401f803e 0x64a074c2df05ba) (w 0x265c067806315f2 0x1429d85bf031a 0x4be437880f003e 0x1c4c17c80490ee5))))) (q (q (q (q (w 0x14097886b07e6 0x541b84049803e 0x27c4034871905fa 0x4be446825f15e6) (w 0x97a0d0c8a91056 0x9c0d081ad893e 0x140c6899700c6 0xda20d0c049003e)) (q (w 0x89c115806700d2 0x4e20dec36b111a 0x22ca09cc6c10616 0x22a4415885b037a) (w 0x2d44cb8027035a 0x14ac00281a100c6 0x82024c049003e 0x10641ae83ab0696))) (q (q (w 0x2a14315815316ee 0x182c4b788d11282 0x1b0436286c90bfe 0xb8c29d8b5912c2) (w 0x6344cb8adf093e 0x223c42f8885000a 0x212c05a80248043 0x223c010888b00c6)) (q (w 0x1400f852b0092 0x17420c811a803f 0x2eb40858b0b09ae 0x265c06a81e70fce) (w 0x1c9c0aa84d9020a 0x216c1238713088e 0x86005839710de 0x265a012c0d50495)))) (q (q (q (w 0xe5c26c810517a2 0x41622387128093 0x841cb804902aa 0x86002801f00c6) (w 0x15944be80c30309 0x2c010852b04d6 0x1114002801f072e 0x1d4437401f826e)) (q (w 0x3c43b384408043 0x191c41686610ce6 0x18c26c802105de 0x15c449e87128043) (w 0x33c22b40498a5a 0x216c06a812e80eb 0x11345bb88a91056 0x30e57986c10e32))) (q (q (w 0x2d1c024899700ea 0x2eb4463801f0a5a 0x8626c80050042 0x8402283c90971) (w 0x272a010c13709b2 0x12608784d30726 0xdc41c5410b8e4e 0x1f9c12389c8821f)) (q (w 0x64208dc86f10b6 0xa940ed822f010a 0xdac5ac85310382 0x20ac437885b048e) (w 0x1ec22685bf1152 0x18c00f8af30d82 0x211c05981e8810b 0x5461fa81508167))))))) (q (q (q (q (q (w 0x214440582b5045d 0x2e545ac878305ce 0x1b040a881538c02 0x2cc50e8af30efe) (w 0x14ec226807b010a 0x18c57986c10b7e 0xfd40a940b3803e 0x2bcc3bf86c1167e)) (q (w 0x1ec0428075143a 0x1b040598997089a 0x7c2df806315e6 0x10f419f810a80eb) (w 0x265c25284910926 0x6f424b80bf01aa 0x22cc389896b0236 0x20ac447886f10b6))) (q (q (w 0x191c330852d1152 0xb740dc8434810b 0x7a408b872305be 0x229442b8b9102ba) (w 0x196c57986c1104a 0x14dc56740b392ae 0x44c059410b8a6a 0x91c07441138a76)) (q (w 0x28dc4258993061a 0x1b040898885102e 0x2cc4ab865b15e6 0x3a408b40b38a76) (w 0x214059807e81d3 0x7c002807500c6 0x8609b84450042 0x13fc12d84a70715)))) (q (q (q (w 0x27643934075802a 0xbc147897d017e 0xde43be85730332 0xb2a017c85b0016) (w 0xa9c1b482df03b6 0xc9c35e80fb0036 0xbc4cb8407011e 0x91c32f865b0cc2)) (q (w 0x216c48a89570c8e 0x20ac43788b100c6 0x7c29680051152 0x1fe0bf8530805f) (w 0x23fc0fc86050b11 0x23cc0f4811711da 0x203c132884715f2 0xaac0d240858a76))) (q (q (w 0x1892059c0930102 0x94300805506ba 0x14ec59f8b77093e 0x1db438c89570b7e) (w 0x14b4059899715e6 0x191c3658063010a 0x8400f85bf005e 0x22cc01c885a805f)) (q (w 0x112c1c38bcc80ab 0x127c21c86c1130a 0xf3459f8af30eda 0x8040ef82b30f46) (w 0x127c012880b10ae 0x38c02a8af312ae 0xbc086899700c6 0x8400f852d000a))))) (q (q (q (w 0x55a010c137088a 0x1b0407882e1076e 0xb8c3e9402595e6 0x216c4378af30d82) (w 0x13c496402f80c6 0x8bc03a81b90d4e 0xbac0fc89410cb6 0x264c199895702a2)) (q (w 0x203c43285bf03d2 0x64a027c84710be 0x2be40278997019e 0xbc29d880f10be) (w 0x13e2df802100c6 0x15600082ab13f1 0xd32042c0d10285 0xc5440582b505fa))) (q (w 0x34c1718b590f06 0x97c1f880d5019a 0x1db4226807b0872 0x30c59f8af30d82) (w 0xbc4cb849f00c6 0x13c02ac055003e 0x18c0178021000a 0x9f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,986406528108871734),(1,1805962143481282566),(2,1117019715812147231),(3,8043748803866770071667),(4,98967590600871),(5,14698537099),(6,1058472920454709362),(7,616562451916671906465533198450),(8,14161666199),(10,193519348719648),(11,247603725516224686323537100806),(15,1117021915707818015),(16,1117019713664081951),(17,1085496717980836020),(18,265742616732360733),(19,8080493622094966546455),(20,1085496168627806413),(21,2332729671694228797331117286088726),(22,1040418382992457758),(23,16644522104),(24,2312449737668424247267662166745110),(26,113652235457531251960594505),(28,9150639005135377670199),(31,36225641346275558708252070395592695814),(32,86442144147048117584379915),(33,39881505337842624211369948195810705439),(34,102265185058849),(35,544755279439118144766179704976),(36,8117553798961519894667),(37,1085495068377956569),(38,297140067983796383705364447264),(39,74962293187195312938418207),(40,63473070155292609173970966),(41,106394327382977051152007200),(42,337598493886307035919164879440204066455583),(43,1085496716705767610),(45,515044717389392309004157403272),(48,282267860447734166629275320337),(49,183),(50,7139655792371633129678117485674521),(53,23575307942155871548686342),(54,96722920717973624549802014),(56,65289926773522866186215450),(57,932325396946477086),(58,15054128497742993547296),(59,62129588469840),(60,113808983597131),(62,1121528812863619241),(63,3959767075),(64,119309226369078),(65,1058466322915647630),(66,10551785325735635435527),(67,1121523315976298665),(69,36225803781362843976263949142540419103),(70,131956093378672),(71,10551929453568162258970),(72,69823546729544850863652978),(73,127008090284239),(75,539796866574028533112661811222),(76,539798076422185381665695858710),(83,66498742345067554189582476),(84,114859759901043836433424416),(85,1612415116274950179),(87,3247018813573319278607),(90,8338914727845095194738),(91,517972787932028935),(92,284754017687187867269845041178),(94,1080977172481114166),(96,16617195866965004942089304557700136966),(99,12416589856),(107,212942008510136900825406062598),(108,421969577030705656456758333513648002187274),(109,616566986052654805875693256848),(110,9187564043224904753297),(111,1121528814205984976),(112,12212194965348715659298),(114,75264672234066509316030578),(115,1540278906819895321),(116,29233489526839273614888698357685578835960189435936),(117,66196436765362096076742670),(118,2332732150294538076734308196016134),(121,981886983817388059),(122,581898317464849825274986209434),(128,481935193209561105),(130,127007486197895),(132,707150362641645626),(133,202317723639887),(135,123323420558927864139448352),(136,9187564043225642967215),(138,579412160151487515409336680479),(139,1441218405239021600),(140,5050894460773731803735194545209366),(142,1121520566324584562),(143,1121523315238363340),(145,1121530463808970968),(146,75264524642109967228846195),(147,247615815364689620277586534426),(148,7890565455356656166736593024065546),(150,66497783078335928956305556),(151,247614304908503967882344128534),(152,4243016880121228558358),(156,8356649896469834601653363630424096),(157,32156760399552265818107080191831995882249927254039),(159,30829084315358019092299782),(160,1288047087694594062),(162,856757880895007686586643243027),(163,1121528813870309583),(164,10551947481160811274251),(165,1121528813870399654),(166,1085497266796888209),(167,8523364152535823220878),(168,968317352741691409),(170,8670960626971927199878),(172,968387731083411591),(173,517946396431867929),(175,62126165319697),(176,7896044183110117752863),(178,517976086736068650),(179,13651113095330338922551),(180,8670987648570161209459),(181,2213861508018545573910),(182,61484056442545548688442607980019204146),(183,33),(184,508957339186233361),(185,2454458798287142358056858212909088),(186,13872496542763081728041),(188,80273610948643),(193,91819019944070),(194,94018043199622),(195,98416425255046),(196,124804368777350),(197,14905419600110310195234),(199,8855495625552529318023),(202,990912328974418034),(203,1121523315976560841),(207,136903225057395),(209,9187537021625127215218),(211,74960115971445023425650720),(212,1121524415823773900),(215,12765561280206480253002),(216,1612398074918617126),(217,297137347494792792734781767714),(218,30225285546889652440727562),(219,517972787999858726),(222,2292159897098957734867316498489366),(223,63779392733266),(225,7248511035),(227,1612345298024603689),(228,8486488680436583743642),(229,1121523315976634537),(230,75264635318065312367788238),(231,990912328974811250),(232,9187577556224219463794),(233,8892389116448727556303),(234,8670956121173276180594),(242,1058472916629209118),(243,265739867886166038),(244,66524144861216),(246,1823976541990764550),(247,9187514494833447780466),(248,132505044115601),(255,560846487607681651635434110030870636412960),(257,18136064199188913963876374),(258,539798077492092030491186946070),(259,1121525515335147634),(260,9187564043223831101620),(261,75264524642109967430238414),(262,1121528813870252205),(263,2332724718724998253256490438705158),(264,69823103931107737904537631),(265,9187564043223495475315),(267,71335294263840300300902575),(269,1450127),(279,277328793864097631546246447120),(281,4243228573493239406624),(283,1121528812594897041),(284,1085494517749325969),(286,65890700316498841330507798),(294,11289668611578937106450),(295,1841990940500246534),(296,9187577559523090161840),(297,117659959279639),(299,1526775254897754184),(300,1080977172481056822),(302,1769969634775760968),(305,55010072661427373574668305),(307,9187564043225575891120),(310,1012669108237898796818969673760),(311,66528171884636),(313,75264524660120517112094834),(314,3925084979188433776821560622409946544000286726),(318,136904768463029),(323,9187564043225575850098),(328,409871000759697439),(329,9187564045424532250829),(330,55497297285360226941985524556241297431),(332,74960263824619689279438880),(333,3858418221483236265264885407569734608315736090),(334,7600454922966447415318),(335,8486475169637500305608),(336,544997683224838176),(342,11437526317883373985814),(343,62266394734866683778039839),(349,9187564043223428407410),(350,616566985978867816384903127154),(351,8117553800061971415155),(352,120410080493651),(353,792375319070627035314632597536),(354,7707612789455434058513330266013768),(359,510086307623423288714677444631),(360,47834259308566),(361,34759974891590419294183438),(362,409871000759697434),(363,990912325082046578),(364,15705358563),(370,199018853261347),(371,1711431637256331309),(375,12483526717),(376,136351656149024),(377,34156176172663297475412002),(378,14315218391732326776864),(379,14942272545964605792262),(382,15089702383366206349318),(385,12618090908207934595091),(386,5050916750045727257143868984533199),(387,14831714336),(391,299613227610234533879222730786),(393,222657816272968),(394,224307083714632),(395,14351814606019314769930),(396,409868250168680467),(397,14351832620417824284678),(403,10551929453568162258958),(404,1044962121035858055),(406,7707602885330583078687521311957064),(408,1630361895557636173),(410,34456525915544701768908806),(411,13355924648407215857675),(412,1825612476385536330874805383479311),(416,1837523629521862681),(422,145657469609199642671983077534381105168402),(426,1121528813869211697),(428,16174686353),(431,3724613747799608054975243769990684050920300571),(433,8670956121173276205203),(436,136122750940485778154724214206602305159174),(437,247611886318976968973818789919),(438,297135835857889432578000748568),(439,1058466323519627468),(440,1837523629521952844),(441,1058472920589369458),(442,72846304000435343800713398),(445,1121530463204868153),(447,8707921672962785788108),(450,12175256455500821782538),(451,34155844131274918505881634),(452,827043686533867342118183862342),(455,1010265461218737063577163915293),(458,517290344662091368881293461737021832110114),(460,3813583975953095399874167421898407295639011343),(461,1058466322848080019),(462,36573695756975784579039249),(463,262473514573408822846990909450),(464,318540853650265045272421959024459000299654),(465,3689767689093768347682),(467,470998320466051795553780915749505871372314),(468,1121514519010951282),(470,1630361895557537869),(471,1010265470147019749198259290134),(474,1414163272303001611),(475,18136064266755552825303066),(477,5050916749138848424991060429242575),(479,30226576909051202770370594),(480,1067473522573025395),(482,1085496168627699853),(486,13892722831),(487,409860003831472142),(488,1711434386572673083),(490,247613398103517349159771635746),(491,62127708831773),(492,483384),(494,75264487744112722489966707),(495,247614909666638241569009909766),(496,123615579906890551015989263),(497,4665493985154719288114523450630166),(499,32439284269081),(500,247616118038960961694332092441),(503,297140067983796383705297338400),(507,9187564043225038971025),(515,93695994163116321102151711),(517,1085494517682487497),(518,74962256073004388922425374),(519,132505379938449),(520,1085494517279613073),(523,8855432564711244300430),(526,38219483505852614703060040131673325599),(527,8043492047004855697438),(529,75264524642109967228846253),(532,12470404365078758055954),(533,12470512453119216607250),(534,594281947880438504288783089696),(538,51509653890049997393332488773183012898),(539,34458297014635613919461382),(541,120410953375858),(544,94909827244530060749135898),(545,569518312498392242719450267763),(546,1294369),(550,96723216082074683948253216),(555,9150422830153904881722),(561,134704335847539),(568,73752592532275843088703636),(574,9187564044875917033643),(576,1540279456911376406),(577,187),(589,9187460451637516640371),(592,1585386921440968736),(593,1585329197416046624),(594,1040455773166362759),(607,123617129618051872816644128),(629,118479157797546218477649944),(631,114859759901112006355673120),(635,1585329197147226129),(637,7785373756),(640,3394561215127013769238),(641,4766908538978287230469930816168050),(642,117112015798416),(643,1585329197348552721),(644,12322934004626561294350),(645,837701420219359255),(646,837769590141607959),(647,8080367507011749019670),(648,1121528812863561843),(650,71032952232058840738758770),(652,193520221224992),(660,916146359274931756155043266610),(661,129208120270962),(662,15705333875),(663,15436898419),(664,3959832618),(670,32989308600346),(673,1121528813870227632),(690,8670987648569691291822),(693,13282196222757367775272),(694,891425031574052344718489354278),(703,837768498281513018),(711,1085495068377948360),(714,940946864385845216864264224820),(718,8670987641972487217325),(728,277331515939561726010775109666),(731,1058458625931321514),(732,9187537018878160076914),(736,1058466322848104590),(738,8670956121173276352647),(739,2176968032515577339926),(740,1080993118353195178),(741,544998784414605372),(750,1121523865060548665),(751,1666451723256750181),(752,62126366646289),(758,134704738500723),(760,9187564043223227007144),(762,14362787926),(766,124258908258418),(775,13724918087124272185396),(776,136905641074802),(777,136905640812658),(780,30225396254380090508771338),(781,616567892599378012461369319538),(783,544997684500201551),(803,432),(805,8486466158039661658246),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(813,3449143),(814,202317723688977),(815,3514655),(816,3547451),(826,3318043),(833,14499591230488700059682),(835,14794739135668052885538),(838,120960977133715),(840,986402131404865678),(842,32989308665882),(843,986399382491603098),(844,6368939089060312379133258705018920),(846,75264487744115471537471603),(848,3186995),(851,3350835),(852,3514715),(856,3547447),(860,27808651491856696322809878),(862,11437373169657520209951),(869,3547457),(872,3219787),(873,986407080079450226),(874,3285329),(875,1085496717980852429),(882,1035908187906162790),(883,534855082268526168386226962446),(887,8560329705974331482318),(889,3514703),(890,9187446934790850691186),(891,1040449725651321031),(897,513460389258977294),(898,8670902071378999722038),(899,3514711),(902,2312442299146564760276648040136722),(905,174),(907,1080944184179867760),(909,9187564043217320501280),(913,11437499272096421175334),(918,129207784546474),(920,2028466290842674116885172300431366),(923,119852807692343),(924,960749673774033640112840310822),(929,3416427),(931,7600896313666168094752),(932,70730646661362233630933022),(933,1053922586415644778),(936,986406526230118514),(938,6107627552),(939,594267440622677873383816167456),(943,3449203),(949,396364600662482975),(951,3246987262537337356310),(956,981884780364947479),(961,175929981050912),(962,62129588420650),(965,1711543786435682336),(967,1072108970797892674968132771862),(969,71032878391039350506381512),(971,1657386792460812368),(989,7600878292668978028559),(1000,2434171436923296868801944423374882),(1003,38385921050684973731394383802470121586),(1004,1058459725644292241),(1009,86446239720617418101612566),(1013,11437499272096421175318),(1019,1080993112984207494),(1025,409875398806208543),(1027,75264229273503114548084790),(1028,58830449360938),(1030,819735405792378934),(1032,837749804301860922),(1034,1058473471284396146),(1037,594245071879327059109264850984),(1041,98967590625448),(1044,8043618185727237677083),(1046,4026990624),(1050,14631010397),(1053,986407080079573106),(1054,12214255646),(1058,1121523315372531878),(1094,17594266599438),(1096,8043744286519219970071),(1114,986407080079966322),(1116,1504264403250921542),(1117,14832836817),(1118,113813011112078),(1122,4026925088),(1124,15089945614031377539106),(1126,932357836364963985),(1129,14026506272),(1130,1058473471284658290),(1131,8634112154473641828406),(1132,13208413748962376736809),(1133,1116994968343756832),(1134,193519952723999),(1136,8486484160886587252763),(1137,3984911101120263831612),(1139,414379548256632864),(1140,120960977551507),(1144,132505379938511),(1145,5906235424),(1148,1080992564033462302),(1149,11437373169657520111647),(1152,544999334170386520),(1154,1058466873409683663),(1155,4464630028177330602016),(1159,175934343151664),(1160,116562259992721),(1161,3547423),(1162,428),(1165,4243165518150721036314),(1167,136901546647641),(1168,1085496717980590253),(1173,136350045773854),(1176,75264524642104469267742834),(1178,8634112156672665083962),(1184,3514721),(1188,6174736416),(1189,194067762118688),(1190,30790016974870),(1195,420),(1199,1842027227269890082),(1201,1121528814205984944),(1208,1085496168627699916),(1212,3416445),(1214,1040455772629491847),(1215,75264155635162102235725938),(1220,136905372598441),(1222,968388282987126926),(1224,990912328639283339),(1225,4026990623),(1227,14362820694),(1229,8633787858466026315806),(1230,136351186878518),(1231,3758489632),(1233,132505111175335),(1234,1058470171944280203),(1235,517946396431958042),(1238,277331515939561726011110653986),(1241,131957301846188),(1243,62128313196576),(1244,517973337956999210),(1248,833263249520951440),(1249,522476934429868064),(1255,1058466873409659027),(1256,75264635322574959376261330),(1257,113812741693455),(1263,1116979576859156510),(1264,63779258589276),(1265,1058470171138973835),(1268,62128581468192),(1270,1121530463808970936),(1271,16643465271),(1272,17594266632214),(1273,819742001720664094),(1277,1657386792460812367),(1280,129207784136843),(1281,1058466322848465038),(1283,1085496717511073962),(1285,792729752825872427),(1287,3357667741823068790806),(1289,11878752288),(1293,13355960682153647882282),(1294,3959816224),(1300,1711429987989159996),(1301,1010267275345448851108805279782),(1304,3449191),(1308,136354072559709),(1311,120410617782426),(1312,1441182120080048145),(1317,1121523865061326963),(1318,132504910127280),(1324,1017933926604423282),(1325,9187564044875917402320),(1329,9150404802557497311262),(1331,1121528813870317752),(1333,1058466322915647686),(1339,50032946708506),(1340,1080983771161509969),(1341,517946946456313882),(1343,6107578442),(1345,127007620407462),(1350,175925618802717),(1353,5905842205),(1355,1630365194696540234),(1356,1121528813870252208),(1357,136351924822074),(1359,8080642292017880490119),(1360,6174670880),(1363,12482723873),(1368,409860003831472150),(1370,1040449725517127830),(1371,1080993118353596618),(1372,117660227149882),(1374,1657386792527913033),(1375,9187564043225978830963),(1376,102258474164279),(1379,8523382168583667310797),(1382,203417369329699),(1385,159),(1386,1179681),(1395,544986136473501727),(1396,9187564034978769084598),(1397,416),(1399,14160715850),(1401,413),(1402,9187564043225643245683),(1403,1080977170870444062),(1404,1116994974383554617),(1405,1585317101915709472),(1408,1121523315976626377),(1413,1058466322848489614),(1414,136903694680181),(1415,9187564032779678744752),(1416,136903694131257),(1418,287),(1420,12765664862997775466522),(1423,75264635367604908268863694),(1424,103367400792108542871592982),(1425,123616834470147793982201890),(1426,8670960626972531286130),(1427,118761685926023),(1429,369),(1434,8855419042361449373723),(1435,63779258589244),(1438,2312474499490454489182211777249312),(1442,136903762043084),(1444,2312442301262406305528384630046738),(1445,9187564043225978699891),(1446,1585329197147611168),(1447,229255422902332),(1451,14563278880),(1452,175925820325920),(1454,8855364999164310536224),(1459,5368971293),(1464,1085496717980950733),(1465,111230030895656837764153374),(1469,1121528812326477993),(1471,8080583733673087180858),(1472,127008761258150),(1473,981871585554333726),(1475,1040450275608019079),(1479,1116992773749678110),(1480,1117024661197946937),(1481,12214255649),(1482,1441218405171912736),(1483,62126433763345),(1484,1085496168560664777),(1485,1288108112200589337),(1486,119860592615502),(1490,130306826453197),(1491,1080966170586767418),(1494,121510733349021),(1495,3959881760),(1498,102266795655222),(1504,120410617757789),(1505,1121523315238314134),(1509,1022603762376443580140264611857),(1510,175925820260384),(1511,6107562016),(1513,698121168188039223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6203dc751132d 0x12ac1d140b39536 0x264c30f82a10372 0x2be44358b3d03d2) (w 0x203c42f8869108e 0x84002805510ca 0x7c0278063005e 0x3bc287404f82c6)) (q (w 0x2fc028405593e2 0x10ec24b82ab156a 0x152028c0930002 0x1444cb849f04a6) (w 0xbc0028021026e 0xdd2002c063009e 0x12010c33b0812 0xf844f8400582c6))) (q (q (w 0x32c127402f911a 0x265a027c02f01a2 0xaac01c4051832a 0x282c38940399722) (w 0x33e031885a8187 0x5c2071c0670281 0xbe42b2410d845a 0xaac07441138a5e)) (q (w 0x2074429824703d2 0x2bcc36088ab1142 0x12fa074c9570cb6 0x18c4238af902ea) (w 0x219c42f860100ea 0x1c64432880f10de 0x46e0028af30eda 0x26b20a1c9ad0c81)))) (q (q (q (w 0x1e0c320880b056a 0x2e5400a82e316b2 0x11340d38a1d0c02 0x1b042df811b00c6) (w 0x1614579877f0e32 0x28e407f891a8237 0x8cc4ce4153913e 0x21bc17181530aca)) (q (w 0xcb20a9c5851152 0x2f3c3aa84a70956 0x55e579877f09be 0x189c13785630745) (w 0x2be42d184ab022e 0x44c2cc8457108e 0x18040ab8863072e 0x14bc432880f10ce))) (q (q (w 0x2bcc3b686c10b0a 0x7f440c85b08227 0x190427d82b509d2 0x28745ac878315ce) (w 0x1dfc360860105c6 0xc6c328415795e6 0x16642d183d082bb 0x54c0898157072e)) (q (w 0x2bcc3bf85850a5e 0x44e08d85bf000a 0x2c1b185c51021 0x12ac1ca86268237) (w 0x1d343b6877f094e 0x156c3008af31202 0x203c437886b10ce 0x8cc067415390ca))))) (q (q (q (q (w 0x8cc42740cf9152 0x12ac1ca4157912e 0xaac48088511016 0x1d343bf84e51722) (w 0x2bcc573882d01d2 0x33c031860105c6 0x44c2c2800502a6 0x16a41ce8402819f)) (q (w 0x1d417a826f1542 0x1a9c35086d50626 0x2a8203ac6a30d4a 0xe8c253830f075a) (w 0x236422b862705da 0x93414082ab022e 0xd42f580a300ea 0x28c43af87430f06))) (q (q (w 0x16fc36589410eda 0x6fc579895715d6 0x54c3238601122a 0x21bc4348867126a) (w 0x163203ac865101e 0x8ba051c1db0b56 0xa9407d86510252 0x1c4c17c885b0882)) (q (w 0x19843a181c10146 0x2bac50e882d0cbe 0x22c448a85230c8e 0x16fc454882b115a) (w 0x14067807505c6 0xacc15a814281d3 0x2b9c416877f09d2 0x20841718af3143a)))) (q (q (q (w 0x202c01a83d48227 0xb9c46b885310a2 0x139415582b3056a 0x1db43bf8a3109d2) (w 0x255c573882d0226 0x18c30082e315e6 0x33c03a85bf01d2 0x2af418a40e9800a)) (q (w 0x45e13685a50227 0x22b445888b31452 0x1dfc3a688a91056 0x20840b9414395e6) (w 0x148c01a4153915e 0x54c2e588ab1036 0x190427484e503fa 0x50c300878315ce))) (q (q (w 0xb8c50e8b590382 0x1b043b6877f1462 0x1d40748af312ae 0x163201ac0cf000a) (w 0x270a03ac1db03fa 0x90c1a640cf8b46 0x3a64f886950136 0x128a061c2230185)) (q (w 0x1ea0a1c3f306be 0xc8a03dc0bf01aa 0xda20a9c911131a 0xdac033822b044e) (w 0x5660ac871282e3 0x128c24b84d91649 0xedc4164173969a 0x227c07f806310b6)))))) (q (q (q (q (q (w 0x236a0bac86f05c6 0x20a45ca886309be 0x35a0c6caf30d82 0xadc405809b007a) (w 0x2d645ca86950a7a 0x50400c850d05c6 0x1b0432f818d13e2 0x11cc0318af3122a)) (q (w 0x67419a403d82ea 0x23c47d86bd01fa 0x219c431884715f2 0x1c3204dc035000a) (w 0x27c434a853d019a 0x2e5415a882910a2 0x26c1718a1d16b2 0x197c32d878300c6))) (q (q (w 0x2bcc48a89570d82 0xd40ba803d132e 0x1d5424b8070807b 0x14dc320407189be) (w 0x27c19c409b8a72 0x48406bc94d111a 0x2fc423880f09f2 0xb640ea81c910be)) (q (w 0x2d43a88195147e 0xf425e80050876 0x3bc0318af9006a 0x27c1568b48807b) (w 0x20b44a6865b05da 0xf44cb80d512ae 0x21bc4078865006a 0x2be4423800510ce)))) (q (q (q (w 0x211c28589f100c6 0xb8c178400580c6 0x1702002c063000a 0xc9c01ac0ef00ba) (w 0x1e435c403d811e 0x9a04fc4df141e 0x48625e803100c6 0x1c4a002c1630009)) (q (w 0x2d5c525414183e2 0x58e2b783eb0a0a 0x12c2f6827f008d 0xb6c177863913da) (w 0x16cc4cf88c50546 0x83454c80df0446 0x142b7813702c6 0x12e1ac8a98808f))) (q (q (w 0x3bc09680890265 0x11bc4f887e30412 0x299c09180bf04f6 0x197c25a8af50922) (w 0x67c5a5840f122a 0xb8c4314089800a 0x17fc41685e90842 0x1d7c53381230546)) (q (w 0x1bbc2908b5712ae 0x12c1f58089132e 0x11e002856f008e 0x2a6453381111381) (w 0x15bc37784230416 0x268c10c823a825b 0x58c099c20d1532 0x14023852d0296))))) (q (q (q (q (w 0x20d417788e682c7 0x14025816282eb 0x14b40b181250112 0x22023c005008e) (w 0xdcc1bf81cb0b6a 0x81c29588150046 0x1f449840098ade 0x20d41778b4e8097)) (q (w 0x9e448781350d86 0x184c13e86330546 0x824053817480fb 0xf1452d817700fa) (w 0x37c2d18a990446 0x15bc00489710642 0x1409b804b092e 0x226088871280fb))) (q (q (w 0x250425040a7850e 0xa8c111830d0d92 0x354102413594ce 0x10545418297176a) (w 0x29c4cb81350a86 0x1f41f58a670546 0x21a2053c005008e 0x1e94431885f0202)) (q (w 0x150c3658223179a 0x2e6446e83230e4a 0xfac28280a7092e 0x14023800900fa) (w 0x17c415d82fe80fb 0x83454c8239046a 0x1f40028047026e 0x31c03182bc814f)))) (q (q (q (w 0x29c20786110c66 0x15bc023800900fa 0x2cac0854009800a 0x1f6115830c808f) (w 0x21ac42b82e314f5 0x2f3c43140a7966a 0x4065d3885e818f 0xd5c1b087970711)) (q (w 0x27a209ac6d104ba 0x404148888b173a 0xa9c03e416394f2 0x216034808480fb) (w 0x6f20b1c163179d 0x218c44e88971032 0x58c441884f0ef2 0x26031800902c7))) (q (q (w 0x265c1e58aef053d 0x1c1c5e78b21111a 0x5d63aa8497122a 0xd3c22580130e61) (w 0xa7c24986e70886 0x265c06980ec831b 0x5d405f813d031a 0x125c14d851101f2)) (q (w 0x1d5432f86a907e2 0x217c26f8915179e 0x3b6432880f10ce 0x176c2d985790de9) (w 0x15642ee413d8bb2 0xb8c03b8b3716b2 0x4f6207813c82eb 0x1c2076c0ed10c5))))))) (q (q (q (q (q (q (w 0xb5401f418d81fe 0xf3c07f801914ee 0x161407681571562 0x64608080c6807f) (w 0x33456680c11095 0x35458c80430932 0x644cb85df0842 0x2ac41e780ff031a)) (q (w 0x1d7c01f819102ae 0x4dc48a89570d52 0x16140318009000a 0xfe11a813c8033) (w 0x217c0f781510f4a 0x5141ef829c8087 0x214021899701aa 0x1c1c3548afb0292))) (q (q (w 0x2bcc48a87190cbe 0x203c431885f108e 0x5443d440c190ca 0xfe0f7803f0522) (w 0x265c401889107c5 0xabc441403f807e 0x4dc17f80c1007e 0x6400280630012)) (q (w 0x1200cc06302c6 0x1c44cb403f81da 0x1aa432f80ff074e 0x33601f80c1922a) (w 0x125c06580970f8d 0x213c2398b1f0852 0x109406c40978832 0x114437e8097132e)))) (q (q (q (w 0x14a42f7804f0bfe 0x91c291833700ea 0x220c427889b06d6 0x33444c8819112e) (w 0x255c3af865b007e 0xfe0028aeb0e86 0x3541b6855d02d9 0x114c19880bf1122)) (q (w 0x6f40628523092e 0x55c4798aa1048e 0x29e4441884f113a 0x30444c8819112e) (w 0x1d7c3a1803f0322 0x18744ab8aeb1462 0x640318009000a 0x1d542158a7e807f))) (q (q (w 0xdc4240404f88e6 0x13c4cb832f01aa 0x214001824f0df6 0x1c1c18c8afb0292) (w 0x24541be87190cbe 0x217c423886915e6 0xe432880f10ce 0x13e0018161031a)) (q (w 0x218c42783e70f8d 0x2400c803f009e 0x12dc55f400980c6 0xe445a240199696) (w 0x6426984d515ea 0x2d142318490807f 0x1342027c54304a2 0xa8c109407589b2))))) (q (q (q (q (w 0x1b045e68b590446 0x306002809795e6 0x43a066cab709a9 0x4bc00a80d305fa) (w 0xe1a076c825114a 0x242087c4e50c12 0x4f618e831f096e 0x51621784b5053d)) (q (w 0x26da0a4c4b70a21 0x40419780310276 0x1c64432886710d6 0x2ac48a86f315e6) (w 0x27c209dc9571462 0x2fc5b380d781ae 0x99c02783eb0546 0x1e941ac8a990426))) (q (q (w 0x211c42f880f02a2 0x2afc57a84d2809f 0xc9c07780af092e 0x13c4cb808f01aa) (w 0x217c42389150cbe 0x258a027c005097a 0xb8c15185ff019e 0x20453381230222)) (q (w 0x13e060804e815f 0x93c10783ed071d 0xc0c16880670732 0xc9c0478085093a) (w 0x211c20e832f01aa 0x2194407886710be 0x197c5798719026e 0x2312033c9150e0e)))) (q (q (q (w 0x66c30c81b503e6 0x26e42c581b70702 0x15fc2d1855904c2 0x2dec0a682370bb6) (w 0x1c4c2078865046a 0x2dc43d28869126a 0x217c423832302a2 0x3060a2852f10ce)) (q (w 0x8dc4038261045d 0x292c50e80a3038e 0x21545da87a311ae 0x214c428880b0102) (w 0x33e4ab8a310b7e 0x7040abc2a5045d 0x28745ac85230146 0x1eb43d5879d0f5e))) (q (q (w 0x8ca0b0caf30d82 0x7cc0ab41639146 0x2d64298809b0382 0x58c17282e3143a) (w 0x58411a814d0b46 0xc8c5b880cf048e 0x2bcc3bf86c10b7e 0x3040a887130a5e)) (q (w 0x1f0a067c149028a 0x33c425814d82b6 0x4ba060c1490182 0x1dfc06a82e30136) (w 0x38c12740cf95e6 0xdc418180d305fa 0x10741978015025e 0x2ac067885310a2)))))) (q (q (q (q (q (w 0x197c5798719026e 0x255c51889150e0e 0x1740cc80c28157 0xc9c2038a1d0a62) (w 0x19c055884b048e 0x196c3a180c1132e 0x24544ab8aeb0cbe 0x18c0048005009e)) (q (w 0x1d340ff88c4809f 0x106408c40c195e6 0x155424680bf0332 0x30e2ba833f1786) (w 0x34e1168bcb0271 0x2324341834109d5 0x79c0b5876f0486 0x2292071c22b01e2))) (q (q (w 0x3c6579836b0272 0x11b434689910311 0x10bc4e88491164e 0x4640d48a4a8233) (w 0x1bc50582028233 0x12434b818901de 0x2c407187db175a 0x12341118227017e)) (q (w 0x152c2a487570926 0xe941c88a4b0ab2 0x187408c831d0642 0x215c040880b10a2) (w 0x1e8c296884705c6 0x20442b825901a6 0x14ec423884b1016 0x104c02d40498c3a)))) (q (q (q (w 0x134c51f8037175a 0x3ac248805d015a 0x4dc4d287f7087a 0xc8c21783a0806f) (w 0x2c44320405b975a 0x1d3c365897916b2 0x292c2ac89fb0eb2 0x16c19085a505c6)) (q (w 0x129401b8855022a 0x1c4c0248b01010e 0x215c12c80d30f46 0x212c423880b0102) (w 0x14ec02780090c3a 0x12609b800500c6 0x4244f880bf170d 0x136406180f501de))) (q (q (w 0xf5c24b84a30fba 0x1c6425e8b5d10d6 0x16e296852115e6 0x2fc2a4837b0b8d) (w 0x2f02037c491091a 0x125c5a285190722 0x17bc2ff841900de 0x2bcc38c82470bd6)) (q (w 0x14b429089570ebe 0x1bc02d885e80df 0x1dc1b0856a80b7 0x2c0439d803710d2) (w 0x139404384a5026a 0x125c03e84a30e26 0x21ac08087a5002a 0x12f430e886516ba))))) (q (q (q (q (w 0x1d3438c86c10a76 0x16c48a86f315e6 0x140a88009009e 0xb8c5e940378092) (w 0x1be3f28bad01ea 0x2c0403780470465 0x5a012c0250b0a 0xa9c15281f301ee)) (q (w 0x2d642988a7b076a 0x209445280f105c6 0x191c3308af30d82 0x91c48a865f010a) (w 0x1b040ba816280df 0x2082058c3f315e6 0x30e0be81810f0a 0x1bc4db84970161))) (q (q (w 0x14ec30e8037004a 0x24027804900b6 0x53442f4025800a 0xa52012c049004a) (w 0x2f412c812f002a 0x212c42888471016 0x24543798af30e32 0x35c5918370806f)) (q (w 0x4041eb80150182 0x1c64432880f10d6 0x33a024c0d515e6 0x196c024840702f6) (w 0x16e06a829d12ae 0xb8c5cb801b00d5 0x205c445840701ee 0x23c01d805b10be)))) (q (q (q (w 0x197c32d8037064e 0x944cb891512ae 0x12f4002861d0a76 0x9602780630012) (w 0xd4c34a80ef01e9 0x215415c84b30486 0x89c359870b00ca 0x7040ba87db09b2)) (q (w 0x287400a84e5026a 0x96417183d713d2 0x20405e8bb510ae 0x212c42888471016) (w 0x1c6436084bd0c3a 0x24543798af30e9a 0xfa41b6406588e6 0x5141ee406f88a6))) (q (q (w 0x1f4251806f06a6 0x2d744358015092e 0x1b0430e8865101e 0x1942398af30e32) (w 0xa940f9815c802b 0x2d642988a7b054e 0x2094452836b05c6 0x197c0428af30d82)) (q (w 0x8ca037c247122a 0x125c57986c102ea 0xfcc02380b1936e 0x56032801500de) (w 0x45a023c26d0225 0x1be4f48a1d00fa 0x217c40b888b0466 0x19400a8887110a)))))))) (q (q (q (q (q (q (q (w 0x56579874d0d82 0x3dc1718b9700d5 0x205c445801b0076 0x2ac2038327011e) (w 0x544cb8067006e 0x24544ab865f0cb6 0x24002804f004a 0x37406d401580c6)) (q (w 0xa417f8ba5039e 0x4f421d856f12fe 0x1f5a012c0b50a56 0x424056850109b2) (w 0x18440488a3f01de 0x22d405f85490c36 0x10ec25e883b0da6 0x3bc3b74029816a))) (q (q (w 0x2d143df8a3f018a 0x10ec0808029092e 0xf9c3e740298002 0x30c085817080cb) (w 0x197c042806501d6 0x10ec57989150e9a 0xfbc44440658a56 0x19444288171116)) (q (w 0x2d429580250052 0x2430e81370002 0x96002801500c6 0x8d420885150579) (w 0x1eec44640298ade 0x1e3a032c84b059e 0x299c08882a308fa 0x35402a8647092e)))) (q (q (q (w 0xa409680650a56 0x24031813705fe 0x944cb8005002a 0xde01b89968053) (w 0x42c0b8817d00fd 0x2234034804901da 0x1d3438c80d513e2 0x2c8c1d7404995e6)) (q (w 0x222c2e38a1d13d2 0x124442885f102e 0x2bcc48a87190e0e 0xa401b80d500aa) (w 0x187429d8025132e 0x140318009097a 0x265c0138030804b 0x214c425880b0002))) (q (q (w 0x5ec09f4027897a 0x1d543bc40298376 0x10bc37b4031892e 0xa3a01bc4910926) (w 0x91c3f580f70052 0x22344e988f28053 0x53a02ac2110093 0x17f2032c093096a)) (q (w 0x2412033c011030e 0xa4c5a5836f15ea 0x1a61cb81d30816 0x17bc514841900e9) (w 0x2a5c16482c706ee 0x3bc42988d702ca 0x9c42af801680eb 0x17bc2f5816d013a))))) (q (q (q (q (w 0x255c3af8a31059a 0x5e05f86470cc2 0x28a421484e904ad 0x28c163845101b2) (w 0x148c0b285290bde 0x1d7c32d877f048e 0x3ec575874312ae 0x3fc44b881901ee)) (q (w 0x2bcc3a685a5157a 0x14e4018801680ff 0x148c0fa81dd0bd6 0x1d7c53d8247134e) (w 0x5e4f880d112ae 0x10da018c0711131 0x140c1a840918302 0x2765858a030646))) (q (q (w 0x1364431813b00a1 0x217c4db84a30286 0x2bcc38c880f10ca 0x21ac48a86f30cbe) (w 0xc431405181de 0x211c06a8997016a 0xc1c4e7400385b2 0x280c535807307d6)) (q (w 0x1e94283886a80e7 0x2bdc5c140ab90c6 0x10f43468490815b 0x127405b820e817b) (w 0x10640e689970a12 0xcc42f585ef0bfe 0x128c4cd8497066e 0x1ff44008247136e)))) (q (q (q (w 0x1fec3f487f10fea 0x1d7c48a89410de6 0x2de575874312ae 0xba4549891f0c85) (w 0x306579877f09da 0x91c3f580bf02d9 0x28c432386b11336 0x59a062c9570ebe)) (q (w 0x1fc43fe899b13be 0x34e0f18712819f 0x1c4a06bc1ab0e25 0x87c38940d9843a) (w 0x37610a871281b7 0x1c4a071c59d0e25 0x1f6438940eb919a 0x3c6490871281db))) (q (q (w 0x1c4a07ac1a30e25 0x26943894101842e 0x4463c787128217 0x1c4a043c0870e25) (w 0x10443894113894a 0x45e4f18712822b 0x1c4a096ca9f0e25 0x25f4389412f8b8a)) (q (w 0x4de1fb8712826b 0x1c4a021c0430e25 0x46c38940af815e 0x865cc80208237) (w 0x218c21080e70f7d 0x1fc45c783d881cf 0x4e656980050502 0x1084168801d04e9)))))) (q (q (q (q (q (w 0x8f4431849d01f2 0x3bc01d805d0b82 0x21ac047832701aa 0x1c6440788650fe2) (w 0xf1c323891315e6 0x12207cc2810bea 0x1ed406a876b064a 0x14cc2f54049892e)) (q (w 0x2b4c3f8413b8a72 0x54c2258386827b 0x46c07683cd018e 0x57c3ee82eb0f4a) (w 0x203c5468993133e 0x2b0457986c110ca 0x21ac3f8801501f2 0x4ec11940f995a6))) (q (q (w 0x16144ab875f027f 0x3e607c8143848e 0xe5c0c78ab702a9 0x3e60b780f8828b) (w 0x1f740778b7f024d 0x46c0ea812f05de 0x49e1cb8865101e 0x49e093803d0be9)) (q (w 0x245432f80f90502 0xbcc1bb81ae8293 0xfe43c583e5058a 0x1d5426f83eb07fa) (w 0x2ac43183cd179e 0x203c07c861d0292 0x24544a086a910ca 0x2bcc360807d0efe)))) (q (q (q (w 0x17d20a4c86b0272 0x1440c8808f02e6 0x197c4a0814910be 0xa0443587f1122a) (w 0xd4446405181f2 0x6c40394035876e 0xa1401a87fd00da 0x70415286990506)) (q (w 0xb8c50e8b590136 0x1b042c281450a42 0x191c3308af30efe 0x151201ac9571462) (w 0x1ac2e1806d803a 0x2cd44708b970fa2 0x28c444683b70076 0xb8c04d8a1d12ae))) (q (q (w 0x1b045ac82a50efe 0x107c400407395e6 0xa1412280730293 0xa9434c817f0506) (w 0x28745ac809b0382 0x16141e3803505c6 0x1b0402880f90c3a 0x191c3308af30efe)) (q (w 0x1b444340358272 0x1f440de806b0b86 0x28744ab8a310bc2 0x2234152877f0136) (w 0x1b045ac83b701f6 0x28aa036c2e315e6 0x222c042802f0122 0xedc07d806d1156))))) (q (q (q (q (w 0x5fc4ab8a311226 0x1a6412282850506 0x7043238661054a 0x26c3608b59143a) (w 0xbe1718af30efe 0x27a40b983af0be9 0xbc40087f51192 0xa9434c817f050a)) (q (w 0x28745ac809b0382 0x1b042c2828105c6 0x1984579877f0e32 0xbe48a87070c8e) (w 0xd401780090159 0x14407c81390c3a 0xd61f387b4805f 0xbe0b78ad3005d))) (q (q (w 0x4bc1778b7f0c89 0x168c01e85f50236 0x1dfc14083970b32 0x146323891315e6) (w 0x16431a82770255 0x50430b80bb02ee 0x3c408b83230afe 0x1c407780f30dae)) (q (w 0x218c3aa84970936 0x14406383eb1312 0xbc09c852f0fe2 0x29fc07e839e80b3) (w 0x17d4210808f0932 0x31c3aa835b00b2 0x21943f8805110c6 0x244c1e385850502)))) (q (q (q (w 0x2b4c0a1852f0c8e 0x137c054875480a3 0x166579877f0d82 0xa043238913024d) (w 0x7f4462406d8fe2 0xfec16285b105da 0x2f3c3aa878b06b6 0x2904036886309be)) (q (w 0x18742c281410f4a 0x2bcc3bf86c10b7e 0xbc09c8865101e 0x18d2036c05115a6) (w 0xea430885f50092 0x2d6411182a3161e 0x2bcc36083e7143a 0xa0409c802f00ae))) (q (q (w 0x2ba2024c06d00a2 0xea45a286f511e2 0x126569804880a3 0x10141c681010bb1) (w 0xc143c9406d8b66 0xdbc2cc85110646 0x1242039c52f072e 0x10bc2d081850736)) (q (w 0x2a60058397025e 0x166c1bb85a311c5 0x262056c1d90b42 0x17d43df8ab90192) (w 0xc7c58740998502 0x9cc04e87930436 0x27a02bcad300ae 0x12205dc70300ba))))))) (q (q (q (q (q (q (w 0x13c3f8404982de 0xbc0248143009f 0x32409840f1888a 0x2b4c07840c98552) (w 0x10c09085f481e3 0x203c433885f0fe2 0xf9c3e1404395a6 0xa0c39c40f38092)) (q (w 0x3ec07b831b0122 0xa941db80850d32 0x1edc3e487b5054e 0xf9c1718b590f96) (w 0x16fc30e8585143a 0x19844898af30d82 0x3cc4ab8a310c8e 0x2b4c14080490086))) (q (q (w 0xbe0788139005e 0x243f880590ff1 0x4e45698049005e 0x4fa017cad3088a) (w 0x127c2064043848e 0x5ec21a4049900a 0x1c8c16f82dd0372 0x191c358882d133e)) (q (w 0x91c4ab875f0276 0x27cc4958906810b 0x1fc40b78281100a 0x246569802f003e) (w 0x792078c1070d2d 0xbc048801f15a6 0x1fc402d885e803f 0x7c30e802f0a76)))) (q (q (q (w 0x255c3af85850086 0x2eb445c87468087 0x29423882a3011a 0x44c01b86350fee) (w 0xa0402185f5168a 0xc940858145097a 0x2454379802f0646 0xc8c30b8445003e)) (q (w 0xddc41185571702 0x1664569808701b2 0xbc00f85c90b7a 0x2f4500818280b7) (w 0xcc00c8b45007e 0x52c0348551024a 0xbc00f805b0ade 0x280408981848033))) (q (q (w 0x5a40668ab711d2 0x645b883910e5a 0x3bc1604019805e 0x1d7c12389a70bde) (w 0x543f8403392ae 0x1fc4022803c807f 0x7640198ad3007b 0x191c48983970b3e)) (q (w 0x7642cb803280b7 0x2d1408c40338a42 0x2b4c2228042810f 0x16f429084bd00b6) (w 0xbc00c80870bea 0x1052021c01f0502 0x37c4b1819f06b2 0x116022803e80b7))))) (q (q (q (q (w 0x24657a8abf099d 0x22ec08a81331089 0x164c04882bf0b1e 0x21c034856f00b6) (w 0x64017801f0086 0x55406d84168087 0xe442cf80ed020a 0x1f7202dc02f0086)) (q (w 0x217c01f83d701e2 0x16c0b7803310d6 0xe4418e80190b3e 0x2b4c01f40338086) (w 0x1d7c2f7824700b7 0x5bc563841912ae 0xcc1e089b3174a 0x10c00c8521005e))) (q (q (w 0x281c06e85428033 0xbc00f80430032 0x39c0b781428033 0x17d400c89150e0e) (w 0xa0400f802f023e 0x10e0a181908067 0xce0b780330032 0x1e9426f8ac10219)) (q (w 0x50c043c86b10c6 0x2b5400c803301da 0x10a019c03301da 0xce00c803302de) (w 0xcc0a380190131 0x2b540a1802f003e 0x7c019802f026e 0x22454c4019808a)))) (q (q (q (w 0x31c3aa83eb092e 0x2b4c00c403390c6 0x137c38d40198286 0x660b780188087) (w 0x13640e18b150079 0x47c56981550bea 0x167c2db81050b46 0x7c0178281072e)) (q (w 0x1fc200cc01901a6 0x3b4569811f0116 0x14ec1408863010e 0x641e3801f005e) (w 0x1a404c40198286 0xbc00f8019028e 0x32402187c6807b 0x1a40a385f5007a))) (q (q (w 0xbc00f82810032 0x640a1805a8033 0x3942dc401982de 0x38c191403d83a2) (w 0x19c006811d001e 0x3d409a81170fee 0x362958197028a 0x940178019003e)) (q (w 0xbc00c8585005a 0x12a007c16f15a6 0x18441b9832306ce 0x81c0e888d50046) (w 0x64295800f0ade 0x3e140802f003e 0x17d424b855b0189 0x2e3c024840d1002)))))) (q (q (q (q (q (w 0x1440287fd0fe2 0x1ffa00cc00f0502 0x7e00c800f016e 0x4b40088b450919) (w 0x2f2008c159068e 0x3ac45e8b450d3a 0x19741bb87a5079a 0x21a44358811152e)) (q (w 0x1d0c579874d126a 0x44005800f15d6 0x5e4037874a8047 0x1d3436086e50e2e) (w 0x11c3e5402d95e6 0x16941f38a1d0386 0x1d34360816300fa 0x1d7c123813b15e6))) (q (q (w 0xb404680c312ae 0x4401182470276 0x6400789570ebe 0xa940da40118016) (w 0x162c0ec85a70222 0xec34883771012 0xc9c047805d01de 0x21ac3f8807d01aa)) (q (w 0x1b04432893510d2 0x1d0c323891315e6 0x442fa800f15d6 0x76c50d40238502) (w 0x192c1b4802906ee 0x101c02e80fb0036 0x244c06a8327011e 0x2bac3a186470d62)))) (q (q (q (w 0x91c09d82810bea 0xefa017c9570ebe 0x27a430480a3157a 0x1ff44cd874911f2) (w 0x58c03e802f008f 0x1b04016808d0186 0x2bac3a18af30e9a 0x1d7c123813b0016)) (q (w 0x148c051402d92ae 0x23c07d802906d2 0x1ac448980d5064e 0x4ec57587430c8e) (w 0x1264ab875f048e 0x1b04061807d008e 0x2bac3a18af30e9a 0x255c3af82470276))) (q (q (w 0xb0c024404782c6 0x20944008a1d0a62 0x2bcc3608163008e 0x12612386470d62) (w 0x8c02480130059 0x3c14080110bea 0x1fd457b80b08023 0x91c09d80151002)) (q (w 0x255c3af8011008a 0xf3403c40118032 0x21ac05580c7152e 0x2bcc38c893510d2) (w 0x440078aeb0e86 0xa0403f80168033 0xc200bc00f0186 0x11a00bc01711c2))))) (q (q (q (q (w 0x5c2fa802f0026 0x58c05380c300fa 0x3c57986c10502 0x640a480190022) (w 0x2400f40138022 0x4622280110026 0x42009c2270365 0x6c014401195a6)) (q (w 0x354193808f01f6 0x2e6c3df4017880e 0x443f8803f00ca 0x21200cc6471226) (w 0x1e6200fc53b13de 0x125c3e783cd09ee 0x8e580809300ca 0x5e2fa80170f69))) (q (q (w 0x17944f083a3166d 0x6c00e828f05a2 0x2c408809500d6 0x15401d8863093a) (w 0x354193808f0056 0x65c09a80190bea 0xa04022865d078e 0x244c3a6853b0a5a)) (q (w 0x219440786470d62 0x1b04435807d10d2 0x1fc4002800f15e6 0x9400840198022) (w 0x2dcc0098b4c8037 0x1fa440087f5143a 0x1c64008853b0036 0xaac0078af30e9a)))) (q (q (q (w 0x8c00b4013854a 0x1c6429682810026 0x191c358891315e6 0x14ec04282a9001e) (w 0x2b4c0088019003e 0x183a008cad3088a 0x4e4f0894908aa 0xff4479836100ed)) (q (w 0x257c3b480130746 0x2cc30e804d05d6 0x1b0403e8865101e 0x21ac008828115e6) (w 0x4e553800f10d2 0x2bcc360803916b1 0x5bc00780130502 0x30c1f787cc802f))) (q (q (w 0x2bcc3bf809b0c3a 0x441f387cf05c6 0x5bc0098017001e 0x23cc1aa899e8023) (w 0x5e05081028027 0x1d7c0028ad3019d 0x10200cc00f12ae 0x6e323891300be)) (q (w 0x7b418b82491299 0x194439f856d033a 0xbac176895f0316 0x28c457986c10612) (w 0x290400d8ac112ae 0x1fc402781410f4a 0x187457986c10b7e 0x219440780110032))))))))) (q (q (q (q (q (q (w 0x219c007893510d2 0x5c2f7401d95a6 0x1ff44cd80590182 0x194411786750252) (w 0xed40be81f30316 0xb8c50e853114f6 0x2ebc15182a5054e 0x191c33089130b7e)) (q (w 0x255c3af82470276 0x3c008801d15a6 0x1c200bc16f0032 0x2d40c5886305ee) (w 0xa2406885f50372 0xb64140894d0d7a 0x219440786470d62 0xbb4175899f002e))) (q (q (w 0x3c57986c10612 0x18406586528033 0x7657986c11482 0x5040cd80030519) (w 0x6400e87a5045e 0xc244cf82eb05da 0x1b0400b85bf0502 0x3c32386b115e6)) (q (w 0x444338865101e 0x1d942ca86448007 0x8942ec86870b46 0x2bcc3bf88c50446) (w 0x2b0400140198c3a 0x145314003827a 0x23c400c401d8502 0x1edc3cc873714b2)))) (q (q (q (w 0x2bcc3bf809b0282 0xc8a00cc2a7054a 0x13642bc84d5149a 0xa7424b84ef0c72) (w 0x2d452c807b0bea 0xb6414080190012 0xf9c00b80110efe 0x3bc1518a1d0446)) (q (w 0x2d6417183b701fe 0xc0078af30d82 0xc01a8003003a 0x23c41dd400395a6) (w 0xe0b78002802f 0xdc26883db0ddd 0x2afc0848a990a86 0xbbc11180bf15ea))) (q (q (w 0x20b44cf828d092e 0x1ac42b785510026 0x14b40a581990c8e 0x4e40018011001e) (w 0xffc1d14019897a 0x23cc4a488c50f4a 0x84c24b822306b2 0x6415182a714ce)) (q (w 0x35c40788650066 0x44007852d0296 0x4404b80030272 0x660b781390006) (w 0x18fc24e8a410745 0x17fc2fa87a50b46 0x48c14382bd12c6 0x20b44cf84970446))))) (q (q (q (q (w 0xc00882810026 0x2bcc3bf86c10272 0x2b04432880f001e 0x765d780138032) (w 0x18441918a130a85 0xa8c53389ed1732 0x4e40078013003a 0x5bc00c80030022)) (q (w 0x3e06b83288007 0xb5c0c481830295 0x3c0058021175a 0x18c3f7400b8ade) (w 0x3e56980050006 0x215c42784df13d1 0x514008c003108e 0x3a2009c0630a5e))) (q (q (w 0x2ed41718075038e 0x214440587ef0022 0x1dfc46b885510ae 0xc423885315e6) (w 0x1d0c4ab875f1462 0x18c569801315d6 0x1e8c075809c8027 0x442f08001072e)) (q (w 0x1fbc42b88470026 0x3c30e842d0006 0x1e8a008c0030026 0x1fbc00883cd0bc2) (w 0x18c001884710ae 0x234c041401195a6 0x4e1cb815509b2 0x1e8c029822d1295)))) (q (q (q (w 0x55426c8013079a 0x4e42b8397020a 0x27a40ba810f166d 0x2bcc36082e3143a) (w 0x2144405801310aa 0x213a009c08110ae 0x1fbc04980130116 0xf1c00188470102)) (q (w 0x18c008853b001e 0x1874216401395a6 0x3c0088013001a 0x2e4a006c0630006) (w 0xc006800f80c6 0x460368072801b 0x1c24884331019 0x2a4427809f017e))) (q (q (w 0x2b405c40078102 0x213c414842109be 0xb8c00389970022 0xc8c2978117108e) (w 0x1b400180810a22 0x1682003c00d000a 0x17406d82d30e0a 0x1fbc171852f000e)) (q (w 0x2ea003c003108e 0x14402b884f04a6 0x140368847000e 0x2b4c001800d0fde) (w 0x3d40cb803c800f 0x211c00680af0a56 0x20f2003c0070006 0xc0038011800a)))))) (q (q (q (w 0xe1412180e0800f 0x26e42c882cb0b52 0x2c342f540138146 0x70407f80130592) (w 0x2f3417182630546 0x2ed4330875f0e86 0x255c575801b0d82 0x20446b8af30c8e)) (q (w 0x2154428880b108e 0x4e002800310a6 0x20a452c8001002d 0x1e8c009826301de) (w 0x341e380050282 0xc16c8855108e 0x6001883d000e 0x211c00680af0021))) (q (q (w 0x1f6a008c0010006 0x1c6c42784ed0016 0x1c423800d0086 0x1fbc00280110002) (w 0x3c0318ad30006 0x543f740018006 0x1603180010006 0x1fbc0048025004d)) (q (w 0x1403180010006 0xbec222800195a6 0x120c00180011726 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h32 h48 h55 h59 h61 h62 h76 h95 h96 h97 h112 h114 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3977,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1103 82),(R u48 Z2031 48),(R u62 Z2966 62)⟩,⟨⟨Z346,Z4103,Z346,Z346⟩,Z1341,(R Z2195 u59 59),Z3467⟩,⟨Z639,(R u32 Z1617 32),(R u63 (R u48 Z2392 48) 63),Z3718⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,(R Z2697 u114 114),Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1178 u119 119),Z2076,Z3087⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1391 u123 123),(R u48 Z2230 48),Z3553⟩,⟨Z671,(R u98 Z1739 98),Z2488,Z3762⟩,⟨(R Z940 u23 23),(R Z1901 u97 97),(R (R Z2752 u119 119) u125 125),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4030 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2109,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z513,(R (R Z1445 u76 76) u96 96),Z2285,Z3614⟩,⟨(R Z748 u31 31),Z1781,(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z2871,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z305,Z4054,Z305,Z305⟩,Z1288,(R u98 Z2148 98),Z3339⟩,⟨Z558,(R u32 Z1503 32),(R u48 Z2333 48),Z3654⟩,⟨(R u48 Z786 48),(R u34 Z1813 34),Z2655,Z3840⟩,⟨(R Z1046 u23 23),(R (R Z2005 u111 111) u119 119),Z2920,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3982 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1113 82),Z2043,(R u62 Z2972 62)⟩,⟨⟨Z394,Z4109,Z394,Z394⟩,(R (R Z1363 u31 31) u59 59),Z2205,Z3493⟩,⟨Z650,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u63 Z2399 63),Z3724⟩,⟨(R u82 (R u65 Z866 65) 82),Z1877,Z2719,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1199 32),Z2086,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1400 32),(R u48 Z2236 48),Z3572⟩,⟨Z695,Z1752,Z2513,Z3773⟩,⟨Z961,(R u34 Z1910 34),(R u62 Z2761 62),Z3908⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1251,(R Z2115 u97 97),Z3317⟩,⟨Z522,Z1464,(R Z2302 u61 61),Z3618⟩,⟨(R u95 Z756 95),Z1791,Z2623,Z3816⟩,⟨(R u82 Z997 82),Z1959,(R (R Z2880 u55 55) u64 64),(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z318,Z4060,Z318,Z318⟩,(R u18 Z1299 18),(R u98 Z2157 98),Z3417⟩,⟨Z571,(R u62 Z1510 62),(R u62 (R u48 Z2343 48) 62),Z3670⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1827 98),Z2670,Z3849⟩,⟨Z1064,(R (R Z2010 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3986,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1120 82),Z2056,Z2994⟩,⟨⟨Z404,Z4114,Z404,Z404⟩,(R u95 Z1368 95),(R (R Z2219 u111 111) u123 123),Z3503⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),(R u48 Z2446 48),Z3737⟩,⟨(R u82 Z906 82),Z1886,(R (R Z2726 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4018 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1212,Z2093,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1406 32),Z2243,Z3579⟩,⟨Z721,Z1764,(R (R Z2539 u97 97) u114 114),Z3787⟩,⟨Z966,(R u34 Z1922 34),Z2776,Z3916⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4042,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1260,(R u34 Z2125 34),Z3323⟩,⟨Z529,(R (R Z1473 u31 31) u61 61),(R Z2324 u111 111),Z3633⟩,⟨(R Z772 u111 111),(R Z1796 u97 97),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨(R u82 Z1007 82),(R Z1979 u55 55),Z2897,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z333,Z4079,Z333,Z333⟩,(R u18 Z1306 18),Z2166,Z3439⟩,⟨Z621,(R (R Z1548 u96 96) u126 126),Z2364,Z3684⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1837 98),Z2679,Z3860⟩,⟨Z1074,(R u48 Z2016 48),Z2946,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3997,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u95 Z1160 95),Z2064,(R (R Z3016 u114 114) u126 126)⟩,⟨⟨(R u1 Z414 1),Z4127,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u95 Z1373 95),(R u48 Z2224 48),Z3521⟩,⟨Z663,(R u34 Z1719 34),(R (R u48 Z2458 48) u64 64),Z3758⟩,⟨Z917,Z1893,(R (R Z2747 u119 119) u125 125),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4024 u23 23),Z194,Z194⟩,Z1227,Z2100,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z484 u2 2),Z1418,(R (R Z2271 u76 76) u112 112),Z3593⟩,⟨Z725,Z1777,(R u34 (R u18 Z2561 18) 34),Z3793⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2795,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4047,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1274,(R u34 Z2134 34),Z3328⟩,⟨Z551,Z1490,Z2329,Z3641⟩,⟨(R u48 Z781 48),(R u34 Z1802 34),Z2647,Z3832⟩,⟨Z1023,(R Z1984 u55 55),(R (R Z2909 u119 119) u128 128),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z341,Z4091,Z341,Z341⟩,(R u82 Z1328 82),Z2179,Z3460⟩,⟨Z631,(R u127 (R u95 Z1597 95) 127),(R (R Z2381 u112 112) u126 126),Z3697⟩,⟨Z830,Z1854,Z2690,Z3864⟩,⟨(R u18 Z1087 18),(R u48 Z2025 48),(R (R Z2960 u123 123) u125 125),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3978,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),Z2034,Z2968⟩,⟨⟨Z347,Z4104,Z347,Z347⟩,Z1343,(R Z2196 u59 59),Z3488⟩,⟨Z640,(R u32 Z1620 32),(R u63 Z2394 63),Z3719⟩,⟨(R u82 (R u65 Z859 65) 82),Z1872,(R Z2699 u114 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4008,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,Z2077,Z3091⟩,⟨⟨(R u1 Z426 1),Z4143,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1394,Z2231,Z3559⟩,⟨Z674,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2499,Z3763⟩,⟨Z950,(R Z1903 u97 97),Z2753,Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4031 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1242,(R Z2111 u97 97),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z517,Z1452,(R Z2297 u61 61),Z3615⟩,⟨(R Z749 u31 31),Z1782,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u18 Z982 18),(R u98 Z1949 98),Z2872,(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z307,Z4055,Z307,Z307⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3341⟩,⟨(R Z559 u76 76),(R u62 (R u32 Z1504 32) 62),(R u62 Z2339 62),Z3661⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1815 34),Z2656,Z3841⟩,⟨Z1053,(R Z2006 u111 111),Z2921,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),Z2044,(R u62 Z2977 62)⟩,⟨⟨Z401,Z4110,Z401,Z401⟩,(R (R Z1364 u31 31) u59 59),Z2211,Z3495⟩,⟨Z651,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2401 63),Z3726⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,(R (R Z2721 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1200 32),Z2088,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4154,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1401 32),(R u48 Z2240 48),Z3574⟩,⟨Z718,Z1753,Z2525,Z3774⟩,⟨Z962,(R u34 Z1916 34),(R u62 Z2762 62),Z3910⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1254,Z2117,Z3318⟩,⟨Z524,(R (R Z1469 u31 31) u61 61),Z2311,Z3619⟩,⟨(R u95 Z758 95),Z1792,Z2624,Z3823⟩,⟨(R u82 Z998 82),Z1962,(R (R Z2881 u55 55) u64 64),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4061,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1302 18),(R u98 Z2158 98),Z3424⟩,⟨Z588,(R u62 (R u32 Z1513 32) 62),(R u48 Z2344 48),Z3671⟩,⟨(R u32 Z794 32),(R u98 Z1828 98),Z2671,Z3854⟩,⟨Z1065,Z2011,(R (R Z2934 u59 59) u61 61),Z3962⟩⟩⟩,⟨⟨⟨⟨Z88,Z3989,Z88,Z88⟩,(R u82 Z1121 82),(R Z2058 u112 112),Z2995⟩,⟨⟨Z405,Z4116,Z405,Z405⟩,Z1369,(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨Z657,(R u34 (R u1 Z1668 1) 34),(R u48 Z2450 48),Z3738⟩,⟨(R u82 Z907 82),Z1887,Z2732,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4020 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,Z2094,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1407 32),Z2247,Z3582⟩,⟨Z722,Z1765,(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨Z967,Z1929,Z2782,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,(R u34 Z2128 34),Z3324⟩,⟨Z530,(R u95 Z1484 95),(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨Z777,Z1799,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R u82 Z1009 82),Z1980,Z2901,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z335,Z4081,Z335,Z335⟩,(R u82 Z1316 82),Z2170,Z3445⟩,⟨Z622,(R u127 (R u95 Z1592 95) 127),(R (R Z2376 u112 112) u126 126),Z3686⟩,⟨Z805,(R u98 Z1839 98),Z2680,Z3861⟩,⟨(R u18 Z1077 18),(R u48 Z2019 48),Z2947,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u95 Z1163 95),Z2065,(R (R Z3017 u114 114) u126 126)⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1375,Z2226,Z3524⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),(R (R u48 Z2459 48) u64 64),Z3759⟩,⟨Z926,Z1894,(R (R Z2748 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4026 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1229 u96 96),Z2102,(R u62 Z3194 62)⟩,⟨Z504,Z1424,(R (R Z2275 u76 76) u112 112),Z3595⟩,⟨Z729,Z1778,Z2594,Z3794⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),(R (R Z2804 u114 114) u126 126),(R (R Z3922 u23 23) u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1277,(R u34 Z2135 34),Z3333⟩,⟨Z554,Z1500,(R u48 Z2330 48),Z3642⟩,⟨(R u32 Z783 32),(R u34 Z1810 34),Z2652,Z3833⟩,⟨Z1032,Z1985,(R (R Z2910 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨Z342,Z4093,Z342,Z342⟩,(R u82 Z1329 82),Z2185,Z3462⟩,⟨Z632,(R u127 (R u95 Z1598 95) 127),(R u63 (R u48 Z2385 48) 63),Z3703⟩,⟨(R u18 (R u1 Z833 1) 18),Z1855,Z2691,Z3866⟩,⟨(R u18 Z1088 18),(R u48 Z2026 48),(R (R Z2961 u123 123) u125 125),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3979,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),Z2040,Z2969⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,Z1344,Z2198,Z3489⟩,⟨Z643,(R u32 Z1623 32),(R u63 Z2396 63),Z3721⟩,⟨(R u82 (R u65 Z862 65) 82),Z1874,Z2700,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4009,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1196 32),Z2080,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4145,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1395 32),Z2233,Z3560⟩,⟨Z685,Z1746,Z2511,Z3764⟩,⟨Z952,Z1905,(R u62 Z2755 62),Z3902⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4032 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1247,(R Z2112 u97 97),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z518,Z1453,(R Z2299 u61 61),Z3616⟩,⟨(R Z750 u31 31),Z1789,(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),Z2875,(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z309,Z4057,Z309,Z309⟩,(R u18 Z1293 18),(R u98 Z2152 98),Z3385⟩,⟨(R Z561 u76 76),(R u62 Z1507 62),(R u62 (R u48 Z2341 48) 62),Z3663⟩,⟨(R u48 Z790 48),Z1824,Z2664,Z3847⟩,⟨Z1058,(R (R Z2008 u111 111) u119 119),Z2922,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),Z2047,(R u62 Z2978 62)⟩,⟨⟨Z402,Z4111,Z402,Z402⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨Z652,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z2402 63),Z3733⟩,⟨(R u82 Z901 82),Z1881,(R (R Z2722 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1202 32),Z2089,Z3111⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1403,(R u48 Z2241 48),Z3575⟩,⟨Z719,Z1754,(R (R Z2537 u97 97) u114 114),Z3784⟩,⟨Z963,(R u34 Z1917 34),(R u62 Z2767 62),Z3912⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4039,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1256,(R u34 Z2119 34),Z3319⟩,⟨Z525,(R (R Z1470 u31 31) u61 61),Z2320,Z3620⟩,⟨(R u95 Z762 95),(R Z1794 u97 97),Z2630,Z3826⟩,⟨(R u82 Z999 82),Z1965,(R (R Z2883 u55 55) u64 64),(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z330,Z4062,Z330,Z330⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3432⟩,⟨Z590,(R u62 (R u32 Z1515 32) 62),(R u62 (R u48 Z2345 48) 62),Z3680⟩,⟨(R u48 Z795 48),(R u98 Z1829 98),Z2673,Z3858⟩,⟨Z1069,(R u48 Z2013 48),(R (R Z2935 u59 59) u61 61),(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3991,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u95 Z1157 95),(R Z2059 u112 112),Z3001⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,Z1370,(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨Z659,(R u34 (R u1 Z1669 1) 34),(R u48 Z2453 48),Z3739⟩,⟨(R u82 Z910 82),Z1888,Z2736,Z3885⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z4022 u23 23),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1218,Z2096,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z450 65),(R u32 Z1412 32),Z2252,Z3589⟩,⟨Z723,Z1766,(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨Z969,(R u98 Z1932 98),Z2783,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4045,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1268,(R u34 Z2131 34),Z3325⟩,⟨Z531,(R u95 Z1485 95),(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨Z778,(R u34 Z1800 34),(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R u82 Z1011 82),(R Z1982 u55 55),(R (R Z2906 u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨Z336,Z4083,Z336,Z336⟩,(R u82 Z1323 82),Z2172,Z3447⟩,⟨Z628,(R u127 (R u95 Z1594 95) 127),(R (R Z2378 u112 112) u126 126),Z3688⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),Z1850,Z2681,Z3862⟩,⟨(R u18 Z1081 18),(R u48 Z2020 48),Z2948,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4005,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u95 Z1166 95),Z2067,Z3071⟩,⟨⟨(R u1 Z421 1),Z4129,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1379 95),(R u48 Z2228 48),Z3525⟩,⟨Z665,(R u98 Z1735 98),(R (R u48 Z2460 48) u64 64),Z3760⟩,⟨Z937,Z1898,(R Z2749 u119 119),Z3898⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4028 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1234 u96 96),Z2103,(R u62 Z3196 62)⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1441 u76 76) u96 96),Z2276,Z3596⟩,⟨Z735,Z1779,Z2597,Z3799⟩,⟨(R u18 Z973 18),(R u98 Z1942 98),(R (R Z2805 u114 114) u126 126),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z300,Z4051,Z300,Z300⟩,Z1280,(R u34 Z2137 34),Z3335⟩,⟨Z556,(R u32 Z1501 32),(R u48 Z2331 48),Z3649⟩,⟨(R u48 Z784 48),(R u34 Z1811 34),Z2653,Z3835⟩,⟨Z1043,Z1991,(R Z2911 u128 128),Z3945⟩⟩,⟨⟨⟨Z344,Z4095,Z344,Z344⟩,(R u82 Z1332 82),(R Z2191 u59 59),Z3463⟩,⟨Z633,(R u127 (R u95 Z1599 95) 127),(R u63 (R u48 Z2388 48) 63),Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z2692,Z3868⟩,⟨(R u18 Z1089 18),(R u48 Z2028 48),(R (R Z2964 u123 123) u125 125),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3981 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2041,(R u62 Z2971 62)⟩,⟨⟨Z361,Z4108,Z361,Z361⟩,Z1349,Z2200,Z3491⟩,⟨Z648,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u63 Z2398 63),Z3722⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,Z2706,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),Z2083,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1399 32),(R u48 Z2235 48),Z3561⟩,⟨Z694,Z1751,Z2512,Z3765⟩,⟨Z953,(R u34 Z1906 34),Z2757,Z3904⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,(R Z2114 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z519,Z1455,(R Z2300 u61 61),Z3617⟩,⟨(R u95 Z753 95),Z1790,(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨(R u18 Z985 18),Z1958,Z2878,(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z315,Z4059,Z315,Z315⟩,(R u18 Z1297 18),(R u98 Z2154 98),Z3412⟩,⟨(R Z563 u76 76),(R u62 Z1509 62),(R u48 Z2342 48),Z3665⟩,⟨(R u48 Z792 48),(R u98 Z1826 98),Z2665,Z3848⟩,⟨Z1059,(R (R Z2009 u111 111) u119 119),Z2932,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1119 82),Z2053,Z2989⟩,⟨⟨Z403,Z4112,Z403,Z403⟩,(R (R Z1367 u31 31) u59 59),(R Z2218 u111 111),Z3498⟩,⟨Z653,(R u34 (R u1 Z1663 1) 34),(R u48 Z2440 48),Z3735⟩,⟨(R u82 Z902 82),Z1882,(R (R Z2724 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4017 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1205 u23 23),Z2091,Z3113⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1404,(R u48 Z2242 48),Z3578⟩,⟨Z720,Z1763,(R (R Z2538 u97 97) u114 114),Z3786⟩,⟨Z964,(R u34 Z1918 34),(R u62 Z2768 62),Z3913⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1259,(R u34 Z2122 34),Z3321⟩,⟨Z528,(R (R Z1471 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R u95 Z767 95),(R Z1795 u97 97),Z2636,Z3827⟩,⟨(R u82 Z1000 82),Z1971,(R (R Z2884 u55 55) u64 64),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z332,Z4063,Z332,Z332⟩,(R u18 Z1305 18),(R u98 Z2163 98),Z3437⟩,⟨Z618,(R u62 (R u32 Z1516 32) 62),Z2362,Z3683⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1836 98),Z2678,Z3859⟩,⟨Z1070,Z2014,(R (R Z2938 u59 59) u61 61),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3993,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1158,(R Z2063 u112 112),Z3007⟩,⟨⟨(R u1 Z411 1),Z4125,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 Z1372 95),Z2223,Z3517⟩,⟨Z660,(R u34 Z1714 34),(R (R u48 Z2456 48) u64 64),Z3756⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1892,Z2745,Z3886⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4023 u23 23),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1224,Z2097,(R Z3121 u123 123)⟩,⟨(R u65 Z452 65),(R u32 Z1413 32),Z2257,Z3591⟩,⟨Z724,Z1769,(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨Z970,(R u98 Z1936 98),Z2789,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1271,(R u34 Z2132 34),Z3327⟩,⟨Z536,(R u95 Z1487 95),(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨(R u32 Z780 32),(R u34 Z1801 34),(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨Z1021,(R Z1983 u55 55),(R (R Z2907 u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨Z340,Z4087,Z340,Z340⟩,(R u82 Z1325 82),Z2174,Z3456⟩,⟨Z630,(R u127 (R u95 Z1595 95) 127),(R (R Z2379 u112 112) u126 126),Z3692⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),Z1852,Z2682,Z3863⟩,⟨(R u18 Z1083 18),Z2021,(R (R Z2959 u123 123) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u95 Z1169 95),Z2070,Z3085⟩,⟨⟨(R u1 Z423 1),Z4131,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1381,(R u48 Z2229 48),Z3546⟩,⟨Z670,(R u98 Z1736 98),(R (R u48 Z2461 48) u64 64),Z3761⟩,⟨(R Z938 u23 23),(R Z1900 u97 97),(R (R Z2750 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4029 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2106,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z512,(R (R Z1443 u76 76) u96 96),Z2281,Z3613⟩,⟨(R Z747 u31 31),Z1780,Z2604,Z3800⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),Z2859,(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z302,Z4053,Z302,Z302⟩,Z1282,(R u98 Z2145 98),Z3337⟩,⟨Z557,(R u32 Z1502 32),(R u62 (R u48 Z2332 48) 62),Z3651⟩,⟨(R u32 Z785 32),(R u34 Z1812 34),Z2654,Z3837⟩,⟨(R Z1044 u23 23),Z1997,Z2912,Z3947⟩⟩,⟨⟨⟨Z345,Z4099,Z345,Z345⟩,(R u82 Z1334 82),(R Z2193 u59 59),Z3465⟩,⟨Z634,(R (R u95 Z1600 95) u96 96),(R u63 (R u48 Z2390 48) 63),Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,(R Z2696 u114 114),Z3873⟩,⟨(R u18 Z1094 18),(R u48 Z2029 48),Z2965,Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
