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
private def s2537134 : Store4 := (node (node (node (node (node (lf 548871) (lf 1466419) (lf 119311441649815) (lf 3473729)) (node (lf 113810124955787) (lf 1414163272303001626) (lf 5973352481) (lf 3391859)) (node (lf 102814874558603) (lf 14027399367) (lf 62129722712141) (lf 113260167282716)) (node (lf 1482925) (lf 113813011087502) (lf 7852499005) (lf 13825065027))) (node (node (lf 10134560903) (lf 8929061900174174208146) (lf 8120901705) (lf 3359055)) (node (lf 5570453523) (lf 4094009373) (lf 893029) (lf 3473789)) (node (lf 18144022421519) (lf 99740291179273090748661770) (lf 202317723664464) (lf 10604027934)) (node (lf 3825541159) (lf 132505178595473) (lf 3482023) (lf 14362124374))) (node (node (lf 5033287691) (lf 1396146674501828646) (lf 121510733439131) (lf 3408225)) (node (lf 47832446984211) (lf 11953940565911115726914) (lf 66527500755017) (lf 102264245534736)) (node (lf 2214846493) (lf 5436448843) (lf 133605898215603) (lf 14631067738)) (node (lf 7181017131) (lf 120410819158163) (lf 3473695) (lf 128658296356966))) (node (node (lf 112710479126669) (lf 3825655849) (lf 121510733455517) (lf 3342697)) (node (lf 48932092846089) (lf 127007083520135) (lf 1117024664621220008) (lf 548888)) (node (lf 1335331) (lf 8707854109071898132620) (lf 2039929) (lf 12214640694)) (node (lf 11879686315) (lf 16443416787) (lf 3522863) (lf 11879686315)))) (node (node (node (lf 1335431) (lf 63225878470707) (lf 118761685827734) (lf 3178821)) (node (lf 10035389081661512728584) (lf 12550824091) (lf 1585318751787155488) (lf 3342709)) (node (lf 120407194820747) (lf 14564335817) (lf 7584194605) (lf 126454307012636)) (node (lf 6912548903) (lf 7583965263) (lf 208914994659388) (lf 15704342595))) (node (node (lf 11208351879) (lf 4094107701) (lf 136903762043081) (lf 3244369)) (node (lf 12013723795) (lf 12483739806) (lf 1612345848116297766) (lf 3383707)) (node (lf 10551960966121102950414) (lf 113813212455051) (lf 132506722107568) (lf 133051511095326)) (node (lf 7046766601) (lf 1728595) (lf 3211529) (lf 133055269191766))) (node (node (lf 11476770955) (lf 12416639155) (lf 990912328639266970) (lf 3539297)) (node (lf 118209782145171) (lf 14228750536) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 2214846481) (lf 7315628109) (lf 133605831098546) (lf 15704342563)) (node (lf 58827831861259) (lf 133605092909203) (lf 3227941) (lf 131957099724906))) (node (node (lf 5301739535) (lf 66524279136281) (lf 778327) (lf 3539307)) (node (lf 50031738724379) (lf 127008023044231) (lf 1630362445917470762) (lf 827416)) (node (lf 811043) (lf 44535523106831) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 12685025453) (lf 14564368533) (lf 3408183) (lf 12685025453)))) (node (node (node (lf 89070240874630) (lf 92487031319405306755432466) (lf 66526426882133) (lf 3293509)) (node (lf 7674638247921714299016) (lf 4094124085) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 8043618172539877081226) (lf 15638012041) (lf 130307900154029) (lf 10603487262)) (node (lf 6912532487) (lf 5436448785) (lf 3187075) (lf 119860592590926))) (node (node (lf 13356032135) (lf 16443187381) (lf 51133398278219) (lf 3424599)) (node (lf 14161436819) (lf 21475295264) (lf 127558852821190) (lf 3506559)) (node (lf 10805829775) (lf 129207314800843) (lf 64329148424243) (lf 12482723875)) (node (lf 15637749927) (lf 50033618214931) (lf 3211535) (lf 128657491050586))) (node (node (lf 13624270987) (lf 12416639127) (lf 1810525) (lf 3408231)) (node (lf 118209782145159) (lf 56630687883271) (lf 132506789404841) (lf 131951059927056)) (node (lf 2214830097) (lf 15906480331) (lf 8121131093) (lf 16241680498)) (node (lf 129205167022219) (lf 1089990970819895442) (lf 3162411) (lf 136355683172466))) (node (node (lf 5301723143) (lf 8120639529) (lf 6376087631) (lf 3375473)) (node (lf 50029859659787) (lf 1646665) (lf 130307900137643) (lf 16241279000)) (node (lf 1859747) (lf 12322848423038629232654) (lf 136904835801273) (lf 117660227125306)) (node (lf 2886000655) (lf 48934106587159) (lf 3391803) (lf 2886000655)))) (node (node (node (lf 2617368583) (lf 133602945163411) (lf 66526426882121) (lf 3342663)) (node (lf 3422740499) (lf 4094124061) (lf 133056343859362) (lf 3219847)) (node (lf 8117414157133615939732) (lf 58829979623499) (lf 1974385) (lf 10603749406)) (node (lf 127005875298439) (lf 132505178595533) (lf 3293443) (lf 131955220676686))) (node (node (lf 1138699) (lf 1499191) (lf 12765570287955625000986) (lf 3391835)) (node (lf 47830836387863) (lf 811075) (lf 1908841) (lf 86871082516496)) (node (lf 720663361889681550) (lf 981897982156300426) (lf 1666395641519685682) (lf 13825761358)) (node (lf 15637881001) (lf 120410953392339) (lf 3391773) (lf 15435874405))) (node (node (lf 7453250302387237781643) (lf 828762948696850582) (lf 6241869853) (lf 3539303)) (node (lf 963870385950048390) (lf 127007486189767) (lf 136905372803241) (lf 286744)) (node (lf 270361) (lf 14027432077) (lf 136905641320629) (lf 12214362166)) (node (lf 4094009387) (lf 6241853525) (lf 3359023) (lf 4094009387))) (node (node (lf 113809185431691) (lf 101717040857256) (lf 6375989279) (lf 3482023)) (node (lf 87421711769739) (lf 5973352521) (lf 129758144315562) (lf 10940022812)) (node (lf 1417379) (lf 114363102478534) (lf 1121530463204868280) (lf 128655343566906)) (node (lf 166029074677774) (lf 12617996333166656798742) (lf 3350935) (lf 166029074677774))))) (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 118211661586583) (lf 3506497)) (node (lf 113810124955783) (lf 1414163272302936090) (lf 1585318752055656528) (lf 3424627)) (node (lf 120407060603019) (lf 14564270279) (lf 62129722712109) (lf 117658213859356)) (node (lf 98967590600866) (lf 1712209) (lf 7315628093) (lf 14362001475))) (node (node (lf 11208302727) (lf 1482805) (lf 5973286937) (lf 3457359)) (node (lf 12013707411) (lf 1532087) (lf 958565) (lf 3506557)) (node (lf 17044242358287) (lf 99740291233316286277107722) (lf 132506990739664) (lf 126454441230366)) (node (lf 2751782921) (lf 132505178579089) (lf 3514795) (lf 126458199326806))) (node (node (lf 2885902347) (lf 1396146674501828630) (lf 121510733373595) (lf 3440993)) (node (lf 30238650327047) (lf 1679561) (lf 66527500754985) (lf 9664225296)) (node (lf 18144022437905) (lf 7315497035) (lf 134156727894226) (lf 1335397)) (node (lf 3959775243) (lf 133604958691475) (lf 3490079) (lf 131956831289446))) (node (node (lf 1171471) (lf 3825655833) (lf 121510733389981) (lf 3359083)) (node (lf 1269787) (lf 127008023109831) (lf 1925227) (lf 13825064984)) (node (lf 319523) (lf 1695823) (lf 66528306077785) (lf 126456051843126)) (node (lf 12684992683) (lf 14295916693) (lf 3277107) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 63225610002451) (lf 118211594469526) (lf 3195205)) (node (lf 10035389081661512712200) (lf 12550758555) (lf 1585317652275527712) (lf 3252619)) (node (lf 120409073868947) (lf 15638077641) (lf 110016382146554406048989228) (lf 128653330300956)) (node (lf 56628540153895) (lf 5436465169) (lf 208914457788476) (lf 16107044931))) (node (node (lf 13355835527) (lf 7852236853) (lf 119311374647496) (lf 3277139)) (node (lf 14161207443) (lf 21475328056) (lf 1612345848116068390) (lf 3408255)) (node (lf 10551960965571011592206) (lf 129207314784459) (lf 1085497268139327664) (lf 136350046027806)) (node (lf 11879653543) (lf 50033618231379) (lf 3227913) (lf 136353804124246))) (node (node (lf 13624254603) (lf 101717107957927) (lf 120960977617050) (lf 3162467)) (node (lf 100615985488007) (lf 1630279) (lf 108807751488355205353373736) (lf 9664503824)) (node (lf 2214846481) (lf 6241755149) (lf 2007157) (lf 15704809578)) (node (lf 90068884532266470469812234) (lf 133605361344659) (lf 3309861) (lf 136355146301546))) (node (node (lf 2080497675) (lf 3825639449) (lf 778319) (lf 3244397)) (node (lf 32437673615379) (lf 963883583378350214) (lf 1630362445917274154) (lf 15435874328)) (node (lf 1368227) (lf 43435743043599) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 15906250925) (lf 16443482325) (lf 3424567) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 133602945179827) (lf 5973401673) (lf 3342661)) (node (lf 7674638256168252850316) (lf 4094124077) (lf 106994141370980030466244642) (lf 3506553)) (node (lf 51129237069837) (lf 8560262142083443769480) (lf 132507057627309) (lf 10940039198)) (node (lf 88859811120682653817520134) (lf 7583965257) (lf 3195139) (lf 13825253454))) (node (node (lf 7305658333200028598407) (lf 12685058197) (lf 51133398278171) (lf 3490135)) (node (lf 116560313360530) (lf 581699) (lf 127558852821158) (lf 3539327)) (node (lf 10671579287) (lf 120410416439435) (lf 63228563054643) (lf 12483584058)) (node (lf 12416589993) (lf 63227757748243) (lf 3490065) (lf 131956025983066))) (node (node (lf 11476885643) (lf 101717107859607) (lf 6241869901) (lf 3424615)) (node (lf 819742003734659206) (lf 98530627489893313900199942) (lf 136904835915977) (lf 136349106503696)) (node (lf 270365) (lf 13758980237) (lf 8121131061) (lf 16643981347)) (node (lf 837764100167843978) (lf 1089990970954113170) (lf 3244331) (lf 837764100167843978))) (node (node (lf 5301854223) (lf 8120639513) (lf 6376087583) (lf 3408241)) (node (lf 50031738740763) (lf 5436416071) (lf 129207851638955) (lf 16643981336)) (node (lf 368681) (lf 114912858300615) (lf 136905574121688) (lf 119859250413626)) (node (lf 20267221030) (lf 47834326425623) (lf 3473723) (lf 20267221030)))) (node (node (node (lf 4764852231) (lf 133603213598867) (lf 66526426882073) (lf 3162443)) (node (lf 5570224147) (lf 499765) (lf 133056612294818) (lf 3375485)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 1657386792527921232) (lf 113260301500446)) (node (lf 819747502366670982) (lf 114912858316945) (lf 3326211) (lf 133054732320846))) (node (node (lf 1812045835) (lf 31339772796967) (lf 12765570287955624935450) (lf 3490139)) (node (lf 47832447000599) (lf 598083) (lf 66528037642343) (lf 9663963152)) (node (lf 1318945) (lf 1053955576194228362) (lf 1666395090623021106) (lf 14362001443)) (node (lf 15637749897) (lf 133605092925651) (lf 3359007) (lf 15704342629))) (node (node (lf 9887797121271134789642) (lf 1515577) (lf 761941) (lf 3178857)) (node (lf 963870386419851398) (lf 113812943986823) (lf 132506789159081) (lf 1335320)) (node (lf 270353) (lf 15906611405) (lf 134706483601589) (lf 113261912113206)) (node (lf 7315234859) (lf 7852466261) (lf 3440943) (lf 7315234859))) (node (node (lf 87420906365063) (lf 1531963) (lf 6376071249) (lf 3506545)) (node (lf 120407194837147) (lf 7047094345) (lf 129207784521898) (lf 100066027552796)) (node (lf 1482915) (lf 936862535504150670) (lf 136904768684216) (lf 131953878499386)) (node (lf 132503030833297) (lf 12617996332616565440534) (lf 3375425) (lf 132503030833297))))) (node (node (node (node (lf 1138823) (lf 63225610018867) (lf 118761685926086) (lf 3522881)) (node (lf 711647915559436422) (lf 1414162721943142426) (lf 1585318752055656480) (lf 3539315)) (node (lf 120409073885339) (lf 15638012103) (lf 7315742765) (lf 119857237147676)) (node (lf 1368103) (lf 5436465229) (lf 208914994790492) (lf 14630469699))) (node (node (lf 13355786375) (lf 3825639475) (lf 8120901657) (lf 3490127)) (node (lf 14161191059) (lf 1532063) (lf 1892455) (lf 3539325)) (node (lf 10551960966121102983190) (lf 120410416455883) (lf 132506990739632) (lf 128653464518686)) (node (lf 7046766631) (lf 132505178546321) (lf 3547567) (lf 128657222615126))) (node (node (lf 5033385995) (lf 1396146674501730326) (lf 120410684874907) (lf 3490145)) (node (lf 47832447049751) (lf 1745097) (lf 66528037642281) (lf 113259361976336)) (node (lf 2214846489) (lf 6241787981) (lf 134156727894194) (lf 15435874339)) (node (lf 7181131819) (lf 133605361377491) (lf 3522847) (lf 133056342933606))) (node (node (lf 1140973575) (lf 8120639543) (lf 121510263619740) (lf 3391851)) (node (lf 32437673631771) (lf 118211393151111) (lf 59930565173323) (lf 14362001432)) (node (lf 352291) (lf 44535523139655) (lf 66528305946681) (lf 128655075131446)) (node (lf 11611234445) (lf 14832836821) (lf 3309875) (lf 11611234445)))) (node (node (node (lf 1335435) (lf 92484965266054652776169490) (lf 1777753) (lf 3227973)) (node (lf 6493974569610265067656) (lf 846779546229620890) (lf 1859683) (lf 3375481)) (node (lf 120409073868939) (lf 15638143177) (lf 132507057873101) (lf 131951865233436)) (node (lf 3691307015) (lf 62127843434513) (lf 3129438) (lf 16643981379))) (node (node (lf 11208417415) (lf 12416622771) (lf 136354006204616) (lf 3359063)) (node (lf 12013756563) (lf 175925887434784) (lf 1612345298024710182) (lf 3441023)) (node (lf 10805829787) (lf 120410282221707) (lf 1990771) (lf 12214255651)) (node (lf 12416524455) (lf 63228026200147) (lf 3244301) (lf 14630559834))) (node (node (lf 10403045515) (lf 101717107957911) (lf 120960977551514) (lf 3342691)) (node (lf 118208171532423) (lf 56630687948871) (lf 136905372803303) (lf 126453501706256)) (node (lf 270367) (lf 14027432139) (lf 8121131123) (lf 16107044899)) (node (lf 129205167038635) (lf 981902380739747986) (lf 3326245) (lf 133057014022256))) (node (node (lf 5301723147) (lf 8120639541) (lf 778271) (lf 3309933)) (node (lf 50029859659795) (lf 1035941177416278150) (lf 1630361895557480490) (lf 15704342552)) (node (lf 1400995) (lf 12322848423588720623686) (lf 1693419987324829752) (lf 12482797626)) (node (lf 15906349229) (lf 16443416725) (lf 3522871) (lf 15906349229)))) (node (node (node (lf 2617319431) (lf 133603213615283) (lf 8120901719) (lf 3211591)) (node (lf 1204243) (lf 4094124061) (lf 133606435250403) (lf 3539321)) (node (lf 85837127663781805736280076) (lf 1663051) (lf 130307833036972) (lf 100066161770526)) (node (lf 127005875314855) (lf 7583965201) (lf 3227907) (lf 126457662455886))) (node (node (lf 9740205152083657170950) (lf 16443220149) (lf 50033349713947) (lf 3539287)) (node (lf 1237015) (lf 614467) (lf 127558852591782) (lf 9663873040)) (node (lf 10671579279) (lf 129206509461643) (lf 1666395641519816786) (lf 1335363)) (node (lf 11879653513) (lf 63228026183699) (lf 3522833) (lf 133055537627226))) (node (node (lf 13624369291) (lf 12282388631) (lf 761947) (lf 3457383)) (node (lf 963857191810515078) (lf 98531217785703672605851654) (lf 136904835915945) (lf 10469212184)) (node (lf 2214797329) (lf 14832771277) (lf 112434528969722038816768052) (lf 16644333688)) (node (lf 1053944578930204834) (lf 5973385299) (lf 3309867) (lf 1053944578930204834))) (node (node (lf 81605370651179753903570950) (lf 136901614297269) (lf 6376054863) (lf 3441009)) (node (lf 85232590957988797898440714) (lf 5973286983) (lf 129758144512202) (lf 86871887822876)) (node (lf 10773348927599370633250) (lf 114912858267791) (lf 136905574121656) (lf 12483076154)) (node (lf 20267221006) (lf 12617996333166656897094) (lf 3506491) (lf 20267221006)))) (node (node (node (lf 2617434119) (lf 6863008549520194945170) (lf 8120901717) (lf 3244363)) (node (lf 3422773267) (lf 499757) (lf 827491) (lf 3391869)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 202317723697256) (lf 117658348077086)) (node (lf 1035920284480454790) (lf 132505178595529) (lf 3350935) (lf 136353267253326))) (node (node (lf 1812062219) (lf 31339772698647) (lf 12765570287405265141786) (lf 3318163)) (node (lf 30238650327059) (lf 630851) (lf 62129454243913) (lf 10939924496)) (node (lf 18144022470681) (lf 1053962173263995018) (lf 134706483716307) (lf 14362632278)) (node (lf 1400875) (lf 118211795902611) (lf 3408159) (lf 16107044965))) (node (node (lf 86321394720907) (lf 3825655861) (lf 761933) (lf 3211625)) (node (lf 48929945346057) (lf 127008023060679) (lf 1080992019110232232) (lf 12214255640)) (node (lf 88521357631633) (lf 14832738445) (lf 134706416484532) (lf 117659958689846)) (node (lf 7315365933) (lf 14564368595) (lf 3457327) (lf 7315365933))) (node (node (lf 113809185431687) (lf 33539064422427) (lf 6241853473) (lf 3539313)) (node (lf 102814874558611) (lf 7047159881) (lf 1941613) (lf 102265050841116)) (node (lf 1417385) (lf 114363102478478) (lf 7852630109) (lf 133053390143546)) (node (lf 132503030800529) (lf 119311441748167) (lf 3408193) (lf 132503030800529))))) (node (node (node (node (lf 1204359) (lf 32439284424723) (lf 118761685926038) (lf 3547567)) (node (lf 10035389081661512728588) (lf 12550824107) (lf 1585318752055590944) (lf 3309941)) (node (lf 120407194820755) (lf 13490512009) (lf 7584194637) (lf 10469810204)) (node (lf 3691323431) (lf 5436465225) (lf 208914994790460) (lf 15435874371))) (node (node (lf 10134610055) (lf 4094074931) (lf 136903762043093) (lf 3539279)) (node (lf 10403111059) (lf 1499295) (lf 1612345848116297798) (lf 3359103)) (node (lf 10551960966121102983182) (lf 129206509478091) (lf 132506990543024) (lf 131951999451166)) (node (lf 7046897705) (lf 1080978823225868432) (lf 3383707) (lf 131955757547606))) (node (node (lf 5033517067) (lf 1396146124410372118) (lf 120960977617098) (lf 3514795)) (node (lf 118208171532435) (lf 1745101) (lf 108807456308923179341512744) (lf 117657408552976)) (node (lf 2214846489) (lf 7315529805) (lf 134156727763122) (lf 15436374118)) (node (lf 7181000715) (lf 120410953375891) (lf 3178789) (lf 136354877866086))) (node (node (lf 2080514063) (lf 66524279136297) (lf 778331) (lf 3457387)) (node (lf 50029859676187) (lf 127007486173319) (lf 1630362445917470794) (lf 14630469656)) (node (lf 417827) (lf 44535523139599) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 15906218155) (lf 16443449557) (lf 3359031) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 92487031301390908245950482) (lf 5973401685) (lf 3260741)) (node (lf 7674566190327676371080) (lf 1548349) (lf 63229100089443) (lf 3424633)) (node (lf 6862900449933387776138) (lf 14564270217) (lf 132507057873069) (lf 136349911810076)) (node (lf 6912663591) (lf 7583965261) (lf 3162371) (lf 117661569302606))) (node (node (lf 13355901063) (lf 16443154611) (lf 1794139) (lf 3408215)) (node (lf 14161240211) (lf 21475328032) (lf 128108608643271) (lf 3473791)) (node (lf 10805829783) (lf 129206375243915) (lf 64329148555315) (lf 12215148598)) (node (lf 11342766217) (lf 63228026216531) (lf 3326221) (lf 126458467762266))) (node (node (lf 11476787339) (lf 12416639143) (lf 120410617757850) (lf 3359079)) (node (lf 118209782210711) (lf 47834057990151) (lf 132506789404873) (lf 128652524994576)) (node (lf 2214830105) (lf 14832738507) (lf 7852679253) (lf 16107462768)) (node (lf 129204227498123) (lf 1089988771796639890) (lf 3162407) (lf 136355548954736))) (node (node (lf 2080497671) (lf 3825541145) (lf 6376087639) (lf 3285391)) (node (lf 32437673615371) (lf 1035945575462789254) (lf 130307900334283) (lf 16107044888)) (node (lf 1466531) (lf 12322848423588720590862) (lf 136905641238745) (lf 113262180548666)) (node (lf 15906218125) (lf 1761367) (lf 3359035) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 133603213631667) (lf 5973401625) (lf 3293511)) (node (lf 1812127763) (lf 499771) (lf 128658297348258) (lf 3187075)) (node (lf 8117288054694580748428) (lf 50033081294923) (lf 131957301805228) (lf 102265185058846)) (node (lf 127004935774343) (lf 101553901283135817486237712) (lf 3260675) (lf 128656685744206))) (node (node (lf 109962438189190) (lf 16443154581) (lf 12765570287955625001034) (lf 3359067)) (node (lf 30238650343447) (lf 680003) (lf 127008761233574) (lf 85771570872336)) (node (lf 10671546511) (lf 129207314768011) (lf 1666395641519816754) (lf 13825064995)) (node (lf 15637815465) (lf 102157552558725185994768402) (lf 3244315) (lf 136354072559706))) (node (node (lf 13624500363) (lf 12282290327) (lf 6241869853) (lf 3506535)) (node (lf 963870386419851410) (lf 118211393167559) (lf 136905372803273) (lf 10603446296)) (node (lf 2214797329) (lf 15906513101) (lf 136905641320661) (lf 102266795671606)) (node (lf 1417261) (lf 6241820755) (lf 3326251) (lf 1417261))) (node (node (lf 87420906365067) (lf 136901614297257) (lf 6376054815) (lf 3457393)) (node (lf 87421711769747) (lf 7047028807) (lf 129758144512170) (lf 10469269532)) (node (lf 1384611) (lf 113813078204559) (lf 136905573990584) (lf 126456320278586)) (node (lf 20267188238) (lf 12617996333166656897046) (lf 3522875) (lf 20267188238)))) (node (node (node (lf 4764917767) (lf 8929043885775664726162) (lf 5973385241) (lf 3342667)) (node (lf 5570256915) (lf 499741) (lf 860261) (lf 3416479)) (node (lf 1302559) (lf 99739700883462732043010058) (lf 202317723697232) (lf 119857371365406)) (node (lf 1384489) (lf 114912858284177) (lf 3449251) (lf 119861129461846))) (node (node (lf 2885804043) (lf 30239992635415) (lf 121510733439179) (lf 3375457)) (node (lf 47830836371475) (lf 630857) (lf 62129454243881) (lf 100065222246416)) (node (lf 2214846493) (lf 1679437) (lf 134706483585203) (lf 14630469667)) (node (lf 3959791659) (lf 133605361361107) (lf 3440927) (lf 16643981413))) (node (node (lf 95118293082253) (lf 66524279136309) (lf 761885) (lf 3309929)) (node (lf 48932092846103) (lf 118210990497927) (lf 1117020816129196200) (lf 12482723864)) (node (lf 10805821584) (lf 15906480269) (lf 136355885252788) (lf 119858981978166)) (node (lf 7315234829) (lf 14832804051) (lf 3506479) (lf 7315234829))) (node (node (lf 113810124972175) (lf 1414163272303001642) (lf 6241787937) (lf 3359091)) (node (lf 120407060603027) (lf 5973286921) (lf 7584194667) (lf 10469531676)) (node (lf 1482921) (lf 114363102445710) (lf 7852630077) (lf 136351925076026)) (node (lf 97318323159184) (lf 119311441748119) (lf 3440961) (lf 97318323159184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb23e9c3c50809 0x1f5e1c487d588d6 0xdf23ecc3090591 0x7d23edc3810602) (w 0x1aa432747dd80ce 0x16ee35485ba8fbf 0x1a442ed47e18bf6 0x1f8e21286ea8bb7)) (q (w 0x1bba3f2c6a90bf5 0x4923f3c7cf084a 0xe6c1be47e981e6 0x18162d286048fd7) (w 0x180a3f1c7e30f8d 0x1fb62e182b10b46 0x17fc3f7c6910d1d 0x1a3c34886748bff))) (q (q (w 0x1fc624a84b08ceb 0x190a3f9c6a90bb1 0x1a3e34787f58d22 0x18fa3fbc4bb0acd) (w 0x1a9c2c647f98b76 0x1aa434647fb8b4e 0x1ffe35486a68ffb 0x200e2c688018c7e)) (q (w 0x1f7c34648058912 0x201e25d87f7094e 0x1ae22f7c6a90bdd 0x1952404c727072a) (w 0x202e25686558b42 0x16343ffc7ff0d19 0x1762407c7f7101b 0x1ff42f345d98fca)))) (q (q (q (w 0x204621286e48ffb 0x1382409c331088d 0x9c1bf48158362 0x20661a687d8902f) (w 0x1aa4338481b86fe 0xe6c1cf82c8903b 0x208619482c8903f 0x13da411c5a50b89)) (q (w 0x191c2d94825837a 0x7ca413c67b0b67 0x1fcc3384829831e 0x20b6358858c9057) (w 0x17142c685a50d65 0x177433c85c08b8b 0x20be14a870c8b83 0x1222418c2cb06fd))) (q (q (w 0x1e7a419c39502ae 0x49a41ac46708d2 0x20e60a6883781e6 0x1c7a40dc81b0701) (w 0x7d241dc46708da 0x20fe38b883d838a 0x21060b7821b0021 0xaaa421c2650481)) (q (w 0x8c42af4845852e 0xc041848408908f 0x146c40e864e9093 0xbb41cc82c88c9f) (w 0x1704093481d8602 0x2136116821c9097 0x2062427c5ef0bf5 0x1a7c320485187ba))))) (q (q (q (q (w 0x1cf400848538d3a 0x215e323864490ab 0x216624386038c06 0x19e4311485b855e) (w 0x189632386248c47 0x167c2f5485d8bbe 0x217e3fc84868b3f 0x218634e869f0bf9)) (q (w 0x42431c46f0e3d 0x18da432c0ff0206 0x21a631f88678d52 0x17c22fac5a30be9) (w 0x17d431d45f18d3e 0x1ccc43287728beb 0x1d063a0801090cb 0x219408280fd0202))) (q (q (w 0x21ae433869a90cb 0x184a399c7330021 0x21b62e682c10b3a 0x1632437c2e306f1) (w 0x2043c846ad8d5a 0x16842ee48718e82 0x21d630081f710e7 0x1cf43c780810021)) (q (w 0x91239ec46b08d2 0x11dc3c7487784b6 0x11d438e48798e36 0x179a43cc87908f2) (w 0x17fc2b5487b8d52 0x21fe43d85fa90fb 0x8041404881848a 0x221634886309107)))) (q (q (q (w 0x221e1fc85bf8b7e 0x19f2316c6a90c59 0x42444c5210b4a 0x19e4357472f8e5e) (w 0x7dc2eec58d0bba 0x22362d285e09117 0x223e3ae84150ed5 0x1a72448c62d0c7d)) (q (w 0x168c2e148938d3e 0x170e30482c08b47 0x16760ba859d0b99 0x17360fb87f30c7d) (w 0x101a44ac4690ee1 0x214c2454897878e 0x226e23586e29133 0x188244ec49509ed))) (q (q (w 0x1a7c31c46218d52 0xdfa317c62f113f 0x176c2f548a185ae 0x17ae44381288bb7) (w 0x1e7a431c8630e39 0x1e7e431847708e6 0x1eba431c333088d 0x1f943534887875e)) (q (w 0xa7c353c58d055e 0x1fb63f681288fcb 0x1c7239cc7390021 0x1c8a451c46908da) (w 0x123c39248a588da 0x22a62368729114f 0x4a2455c46d0e25 0x101a2e0c1f70b82)))))) (q (q (q (q (q (w 0x5ac0ce43bd877a 0x6ac0d88528833b 0x1ac632386b0915b 0x14a2457c5c50251) (w 0xe9a458c309061a 0xdfc1c08309069a 0x22d62d086769167 0x22de02a84f90935)) (q (w 0x198a45cc3570a2d 0x22ee34686638d52 0x19d628d86750ad9 0xa0a45ec2e706fd) (w 0xac245fc299038a 0x20ac28e487590ea 0x1a0e34886829183 0xe04461c34d0679))) (q (q (w 0x13c04648c586fe 0x1aa433f408d8092 0x113c1a7833a8cff 0x63c43a433b8896) (w 0x162443082ac8d53 0x1eba463c45f053e 0x231a464c75f031e 0x198c34d48c782a6)) (q (w 0x19fc33848cb89ce 0x1a0434f85e8919b 0x2346347848a919f 0x19d2469c38306fd) (w 0xa0233ac4ff0976 0x1b9246ac2ad109e 0x56c43a48d782b2 0x236634b858e90eb)))) (q (q (q (w 0x236e0ba80030b8e 0x15aa46ec1c1038e 0x153439548df884a 0x1a0634f868091c3) (w 0x238e29b88cf0485 0x1f2a472c1c503f1 0x98c37248e784ca 0x7d42ec82ae91d3)) (q (w 0xa475c2970bb3 0xbba2c7c5910b1e 0x109424545918602 0x169c2f382428917) (w 0x19ca2f3c68d0402 0xbc1bf46739126 0x9143fe856c91db 0xe042c8837c8ffb))) (q (q (w 0x23be47482ac8b23 0x23c613182650de5 0x231a427c84f0505 0x1534235870104ca) (w 0x1e6e235879a918f 0x1e72479c46b0eb5 0x11ac3c848f588d6 0x9a436b48f788ce)) (q (w 0x23ee1ce82c891f3 0x16222d2c5a50bed 0x237a2fbc45f0532 0x109446888df84d2) (w 0x23f60c784ac91a3 0x1a6a24cc1710931 0x13ea47fc2810bde 0xe02480c05300aa))))) (q (q (q (q (w 0x14427d49038662 0x11a43c74905809e 0x11ac41a8331120f 0x242e1ca85209213) (w 0x1c6a2d0c5a10c01 0xcc4486c46b08da 0xa5446a490f9076 0x16862d0867691ab)) (q (w 0x1b5a488c20911a9 0x11b438a491388da 0x245e104853a922b 0x7d2483c46b120d) (w 0x22ac00849199182 0xab443f82429157 0x246e085844a90ff 0x199a48ec46d0e49))) (q (q (w 0x1a7c33246678cf2 0x17a627685e90ccb 0xf3a48fc46b0e71 0xe741bf492187c2) (w 0x24962d2827e9247 0x20ae485882b03e9 0xd8c041846710e1 0x119c3d7487191ee)) (q (w 0x24a62358794924f 0x226e47a82691135 0x113a30dc6970c35 0x13fc2c5492b8662) (w 0x101c18182ec925b 0xf14227492f8816 0x24ce27f851e9263 0x7da329c6910ca5)))) (q (q (q (w 0xb8c1c046919182 0x24d6026837c9183 0x24de01680310815 0x101c49cc3e50591) (w 0xde249dc3551092 0xc0c203493d85ae 0x25061a7844a927f 0x137a428c8510811)) (q (w 0x250e2918527036e 0x112a4a2c2e50815 0x7ca4a3c2c907ca 0xb222edc2450bb6) (w 0x8c42ae494987be 0x24ea4a5c5730af6 0xb5c22683551292 0x253e1168278929b))) (q (q (w 0x15cc2bb81b909b9 0x232e465858a92a3 0x422f0c8890bc1 0x1a6c2c546db8db6) (w 0x236430445a78b4e 0x236a304c2c10006 0x42444c203040e 0x21b40ba417782ee)) (q (w 0x23660c786ea90db 0x3624a9c46b0f2d 0xe5424449558156 0x19ee323867a92af) (w 0x112c4acc3eb0a85 0xcc41bc495b877e 0x15cc0dc857692bb 0x24fe49f840a92bf))))))) (q (q (q (q (q (q (w 0x2424b0c0670d7d 0x113a4b1c35506ba 0x85c2a449419282 0x259e34f85bc92cb) (w 0x1ffe2c687ff0ad5 0x200c24249698a9a 0x25b644f86aa92d7 0x11544b7c58d086e)) (q (w 0xc74304497188ce 0xc0425a4973862e 0x12542a149758616 0x25e614f82ac92ef) (w 0x145243ec87d0559 0x169c31b497b86b6 0x13fc27345a7886e 0x9418380368c6f))) (q (q (w 0x25fe266852892fb 0x182231cc9670c71 0x16324b3c3b10756 0x19e633c86af8d5e) (w 0x14a429181eb12f5 0x1fe63fc848892f7 0x3940924981824e 0xb241dc83389307)) (q (w 0x261e171840a930b 0x24d24c4c4550875 0x17e430f493580aa 0x262e00183210b36) (w 0x19124c6c07f06fd 0xe4c28d46458cf6 0x1fd4242467b897a 0x1fe409246318c62)))) (q (q (q (w 0x263e26884b28feb 0x18ca4c8c45512d5 0x1632358c58d0d62 0x117c4b549938d56) (w 0x1a7434f86aa932b 0x1aae2c2869d8b1a 0x263a309c6130581 0x65e0c18517032e)) (q (w 0x162a2e2c5c50249 0x564156898f90c2 0x193c2534997852e 0x19de33c86768c9f) (w 0x2102319c6470c65 0x1694359467983a2 0x25e2142c58d050a 0x181c2f649998c0a))) (q (q (w 0x163412186b30bdb 0x101401784069337 0xdf40158378933b 0x26864018482933f) (w 0xb944d1c0270701 0xa6414049a5928a 0x26a62f68246934f 0xbb64ce82ed0809)) (q (w 0x26ae1bc899f05dd 0x147a13bc2770af5 0x31409249ad8712 0x1ac635883f4935f) (w 0x135425981ad0af5 0x13540ca84b29363 0x156410985449367 0x183630682c0936b))))) (q (q (q (q (w 0xbaa4d0c3891341 0x26de25884b30062 0x12da4dcc2e7096d 0x15ca40ac4b1102a) (w 0xc9c4d549bb899a 0x26fe0d884dc937b 0xb024e0c0f30875 0x11cc2c646118c22)) (q (w 0x1524117855e9387 0x20342b649c58a86 0x271e2d082ae901b 0x129c25681a50995) (w 0x18ee323863a834b 0xce2323c10d089d 0x272627b84f500ae 0x11544e18801090d))) (q (q (w 0x16344b684389003 0x270e171840492db 0xac24e5c4cd0a45 0x5c424b49cd84c6) (w 0x8860b78220892f 0x126a0cdc16b0335 0x5bc10f449b82e2 0x74e0b681d2843f)) (q (w 0x8720eac16d03a9 0x5bc426421d82de 0x21c6438883a909b 0xc8a263c49f098d) (w 0xad41904323856a 0xc7e15a831e8643 0x13220e5c1650395 0x127c26544c9893e)))) (q (q (q (w 0x155625185548997 0x83a108c1670421 0x59c106420f82ce 0x142e250850a841b) (w 0x64a1dbc2b7076d 0xacc16a419382c6 0xb4e15982d285ab 0x124a248c1690921)) (q (w 0x1cf4451449382d2 0x1fa623987e88e7b 0x20e24c4c4671311 0xad44c5483988da) (w 0x22de0b888b69317 0x25ca46ec16511b9 0x119c4c84973856a 0x259e15b89669323))) (q (q (w 0x20023fac46d0fe9 0x240cb480188da 0x16662cc8002832f 0xa2cdc59b0005) (w 0x165400145938b26 0xe2cb80028b2b 0x5d22cbc5c702e9 0x172c0ba45c78b92)) (q (w 0x172630582c082eb 0x1632160c60f0581 0x1a7c2dc458d8d66 0x16d630385b48b73) (w 0x173a2e5c6970c95 0x1a5c2e845cf8d2e 0x164e34c85928ba3 0x16aa2e4c6990b91)))))) (q (q (q (q (q (w 0x1a2c2ca45ab8d16 0x171e34585c68b2b 0xa303c68b0c19 0x19bc16040038cde) (w 0x182e31e86168583 0x18422ccc63d0b31 0x17e42d7460d8c7a 0x175e2fc85d68b5f)) (q (w 0x422cdc5f90b35 0x5ec008416b82d6 0x5c60b8801082f7 0x420b0c1610021) (w 0x5bc008416d82da 0x5e60bc801082df 0x422fcc7350021 0x1c4c008460f8e86))) (q (q (w 0x185e3a380108c23 0x4231ec7510021 0x1be4008464b8e9e 0x1a2e3aa80108cdf) (w 0x4234bc74b0021 0x240c140118d7a 0x3600681828013 0x1242007c00f0305)) (q (w 0xae424941838572 0x60e24e81828923 0x26ba248c49d0921 0x14c45b449388ee) (w 0x1a7e0cc821c8d33 0x2c40b782e90799 0x5f426f85288d67 0x250c26fc51503d6)))) (q (q (q (w 0x1be607489a68d7b 0x1c4e006800902dd 0x1cd61e680b10a89 0x27123a1c35b0a4d) (w 0x1fec2fd4747858e 0x19de33b851e8e97 0x26aa3a7c5990bc9 0x17b41214751864a)) (q (w 0x1d561ef89588487 0x22de2a283e10a91 0xdfc1bc80510679 0x14a40f5851492b3) (w 0xa742ce49a78a46 0x162c435843a935f 0x21ae14c845901d2 0xac24e3c297138d))) (q (q (w 0x263c15749cf8e96 0x19362cd864c931f 0x17fe15885ff0ad9 0x25ea4e8c3a90a8d) (w 0x13f44c749d3899a 0x19da4c7c4cd0a46 0x11c18f467789fe 0x38c1d4844a808f)) (q (w 0xed44b949d587ee 0x1d2e3a582ac876b 0x10dc29a84e50b09 0x79c28b44e59126) (w 0x13d44ecc4fb13af 0x270c1b9849913b7 0x2ec1fb49dd880a 0x2786014816a93bf))))) (q (q (q (q (w 0x774285860d0cd9 0x60e326818293c7 0x18da4f2c3310899 0x153424787f71176) (w 0x22ee03188308fef 0x21b6284850710d9 0xb524f3c5a50df1 0x276a4f4c59b0c32)) (q (w 0x13344db49eb8662 0x27be1d4840693db 0x27c615885a10a41 0x27ce07384590871) (w 0x25ba4fac02b0815 0x69c263496f8636 0x27e60ac82ac93ef 0x102420280ab07a1))) (q (q (w 0x19ae335850a93f7 0xb744fec4cf0961 0xb1416e89fa93ff 0x280e24a89fe9403) (w 0x281618283010a45 0x13d2503c4951389 0x27dc2b54a09892a 0x172432e89f78ace)) (q (w 0x14d405083b68b93 0xcac27a43b78a6e 0x104191465d8a1a 0x23a191c36f06da) (w 0xc0c216436d86a6 0x3242a3840b07ce 0x283616584089417 0x1212507c59d0cc1)))) (q (q (q (w 0x24c2508c58910a6 0xc142594a138206 0xba42044a15896e 0x217e42f8124942f) (w 0x286622680af079d 0x1a9a50dc30d134d 0x2c1e64a1d852e 0xea41fa4a1f8672)) (q (w 0x21b413882aa9443 0x162c2c485530aa2 0xb0c26789a68aa3 0x288e05a89ee8aa7) (w 0x9fa512c25b0559 0x11841644a27837a 0xd6c4eb4a2988c6 0x121a4ebc4f509f6))) (q (q (w 0x15f42734a2b9006 0x121c429858a945b 0x66a429c45f0532 0x28be25984b10062) (w 0x13344dd83e11295 0x15ec1278a2e9463 0x148a127c4b31362 0xfea519c50d0746)) (q (w 0x13d251ac3b3017e 0x135c1644a378a1a 0x10a421382c89473 0x144402981d29477) (w 0x12c251ec4f509f6 0xc0c4db4a3f89a6 0x2e43fa4a418962 0x290e1f5894a8feb)))))))) (q (q (q (q (q (q (q (w 0x1f62522c4cd1376 0x252a3ecc3e506aa 0x111a523c2c509ae 0x3740944a199432) (w 0x3fc2254a498112 0x293614b82ae9497 0xb341b28a2d076d 0xc2c4a543b7834a)) (q (w 0x1a0c29a4a2d858a 0x12e42554a4f8d5a 0x15da529c57314a3 0x126427a4a5584ea) (w 0x271e4e3852094af 0x296626e817f0ab9 0xed252dc48d09ed 0x156452a43b5875a))) (q (q (w 0x29764d88a2e94ab 0x93a52fc3cb0a91 0xc242a9424f892a 0x924144821c8aa7) (w 0x492116c22d015a 0xd442234a61816e 0xd541644a6386b6 0x299e228844694cb)) (q (w 0x34a39ac7350a85 0x14341644a69800a 0x29b617184b094d7 0x29be1bc83031355) (w 0xde2538c3dd1025 0xc9450c4a73862a 0x186415f82d494eb 0x11404b859b1316)))) (q (q (q (w 0xfd421b8439003e 0x79c0e94a7787ee 0xb9440b840894f3 0x29ee03c8380902f) (w 0xc8253ec3e10591 0x204a190c5c30c36 0x277a53fc3eb07c2 0xb1c53a49df882e)) (q (w 0x2a06022832094eb 0x1132541c6450a3d 0xebc53b4a859452 0xb1416b89fa94ef) (w 0x2a26027837c950f 0x29c2545c33509f6 0xc9c51b4a7187ca 0x2a362a68588946f))) (q (q (w 0x1212547c373088d 0x62c254468f8d1e 0x314094418b8986 0x2a461e182c88987) (w 0x66a549c2cb094d 0x1a1c2aa4a958052 0x2b422546878c1a 0xf6c3434a978a8e)) (q (w 0xcd41be422b8456 0xf2406484068d0f 0x2a6e2ab85429533 0x8ac2c24a9d8776) (w 0x42c227422b8b16 0xc9c3f54a9f8796 0x2a861a885228fd7 0x2a8e1cc84cd10de))))) (q (q (q (q (w 0x23ea552c32706f1 0x135c4d348fb8732 0x24f2553c2c9073a 0x1334127493d873a) (w 0x26f616189bc849f 0x137a554c1b30a51 0x2a844d344df86a2 0x137e26f89429543)) (q (w 0x29da4a4c34f1291 0x121431f862d10ce 0x8362f1820c94ef 0x29b22f1c6450911) (w 0x12e44d34aab899a 0xb2c19284a7134f 0x1722556c37f06fa 0x112a2e4c56705f6))) (q (q (w 0x6644dc4aaf8782 0x66417384b49373 0x2ace1ee83d09563 0xb8c20480ab1385) (w 0x2ade0d584b4956b 0x2ae605780a7130d 0x2052129c2530aed 0x28fa55dc4b1061a)) (q (w 0xd5c1644a3f85b2 0x2afe1a88378957b 0x1482560c1d90b39 0x19161ca89570c8a) (w 0x4e2561c3af07ed 0xf242024ac581ee 0x17d41414ac785ae 0x291e2968a468beb)))) (q (q (q (w 0x912564c5a50505 0xd6c2914acb8bda 0x2ac0b54acd8592 0xb942044acf805a) (w 0x102c1bb844e95a3 0x9cc3b54ad3878e 0x115442c8a4c95ab 0x2b5e24a84fa90b3)) (q (w 0x2b661c0839b0679 0x251417284450701 0x2b761ee881a95b7 0x25141728adf8812) (w 0x16862d0893295c3 0x9b6136829b0559 0x213e14b884f1499 0x2b8e07680f10b31))) (q (q (w 0x2b96007800d0e5d 0xf941f383dd152d 0x10b454bc2c712b2 0x2b960048ae4885b) (w 0x2b9e1f383dd0a85 0x2b9a574c0b90db9 0xf741e64aeb892a 0x2bbe1ab84f895db)) (q (w 0x111a4c5c0411315 0x17aa578c44d015e 0x21a421b45eb8172 0x6d44be4af3890a) (w 0x17fa0dac08f0126 0x12544ec45ff8976 0xc34164497d9412 0x8542ac854493b3)))))) (q (q (q (q (q (w 0x2bde00580d895eb 0x39e0738473024d 0x244257cc2d90591 0x238a57dc0e3029e) (w 0x22ac4a280b511c2 0x82457d86f501fe 0x1cac13484450666 0x243419289131476)) (q (w 0x123c23688a31076 0x2342471c90f123a 0x1cac470845f11a6 0xb944a28027029e) (w 0x41448d86f51156 0x110c19988e30e2e 0xc944898a3b088a 0x11b4451883b121a))) (q (q (w 0x1a5405a824291a3 0x152c45588df128a 0x15242a18201015a 0x129424b88d10e52) (w 0x9a42228333121e 0xc944898a3b0e56 0x11b4451883b121a 0x15b42f385468487)) (q (w 0x206c24d84b907ce 0x24dc01384b7096a 0x2ae417180b51156 0x9a41218723130e) (w 0x111451d872b1226 0x228c48783250666 0x1034236883b121a 0x1c9c0de882a8487)))) (q (q (q (w 0x12e41cc835709f2 0x12d435c82c90936 0xf141dc8849096e 0x2694013802900fa) (w 0xe04031804d1156 0x228c55c886f05c6 0x179e236883b121a 0x257427a88491579)) (q (w 0x63c15189149057 0x18c468c83f03ee 0x20ac48e88a50702 0xee42f383c50932) (w 0x20ec23682e5128a 0x24ca471c8a3121a 0x54437a49378cfa 0x20ac49b891c9573))) (q (q (w 0x238c3938499111a 0xb2422683990bce 0x267c1c188490fb2 0x251420483c50772) (w 0x20ec48688a305ca 0x102c49d8a8e9057 0x162c10088fe91c7 0x277427e88ff8a8e)) (q (w 0x17bc45f493789f2 0x24dc48e892d0d36 0x43402987170532 0x29c4ce86f51156) (w 0xf941f58a2901c6 0x1c9c223844f08a2 0x20ec16483b911c6 0x245249bc8a3121a))))) (q (q (q (q (w 0x29c12188ab01a2 0xdcc20287d90896 0x243447189370666 0x20ec45182c90772) (w 0x24341cd839f0742 0x112405388aa926f 0x201c23d864e93bb 0x1cac25d848f11c2)) (q (w 0x193e14c86f488f7 0xdf2403c4471075 0x2a3e49b890d00f2 0x2bee172807d06f5) (w 0x7d257ec44f1075 0x22fc2f98aff90e6 0x1a6c2fb45f3838a 0x151c141854b0bde))) (q (q (w 0x2c0627c8499037a 0xd6c2f9891d147a 0xa6422383e50592 0x3fc20387170dea) (w 0x38c053810b015a 0xdf416b806315fa 0x21bc41d83c706f2 0x17ce4518937121a)) (q (w 0x2bec2f98a8f1155 0x17ce49b890d1146 0x28f6172807d06fd 0x101c547ca3b09bd) (w 0x243c17183c7014e 0x22ac192837f05ae 0xccc4518937147a 0x2bee486883b0be6)))) (q (q (q (w 0x15dc32c825b1331 0x53c4ccc4df155a 0x28a41f283eb0dea 0x256c45489130896) (w 0x243c24b83250592 0xb5c57d82e3114a 0x28f445583c706fe 0x24342f98333126e)) (q (w 0x251a57dc83b1146 0x5fc2af4b03864a 0x12d424d819b0a8e 0x1a3446f4b058962) (w 0x243c50d8b0291bf 0x102c1928405014e 0x22ac1e38afb06ee 0xccc4518937147a))) (q (q (w 0x2bee486883b0be6 0x22aa581c5490e51 0x2c1e45180c901a2 0x12ec1898a3b0e55) (w 0x2c1c48a4b098972 0x2c3651e88aa9617 0x101420582431615 0x243441d83331146)) (q (w 0x28ec23d87288487 0x29c05684070a92 0x1bd223dc3c709fe 0x114451488cb053e) (w 0x11ec4ad88a90896 0x125c45582c9078e 0xb8c17282d7114a 0xc9418a88a30596))))))) (q (q (q (q (q (q (w 0x13fc486883b0666 0x243c48e8afb0e4e 0x1fdc58148cb8be6 0x103451d80a90e56) (w 0x2c0e1e384050816 0x1ca41e2895b1389 0x1fde39584250fee 0x129424b8b031619)) (q (w 0xc9418a89371146 0x2474486883b0666 0x2bec39385f3121e 0xc345824b039196) (w 0x2aec24d8a97085a 0x102c51d8b070152 0x28f445583c7156a 0x10b641d890d1146))) (q (q (w 0x232c2168b031149 0x243c192833315f6 0x20ec48689370be6 0x17ce1ca8674885b) (w 0x28ec26fca1b09bd 0x24341bc88a3080a 0x228c4d289dc8ceb 0x112a452c83b121a)) (q (w 0x19d43ec88a50486 0x245413485f30e4e 0x10b435c883b160e 0x102c20684a5123a) (w 0x10144898a3b0e56 0x13422445f39146 0xccc1bc83810fb2 0x20ec48685f30ceb)))) (q (q (q (w 0x22922f9c8a3080a 0xc941bc86750fb2 0x228c202840b0be6 0x24b22f9c83b121a) (w 0xdf244cc3951132 0x1004403893b010a 0x228c2f982e5085a 0x29c2274807921a)) (q (w 0x20ec4558807080e 0x228c48685f305ca 0x23845128576900f 0x181444985f70a96) (w 0x194614c86590ca2 0x244a452ca430ae5 0x25ec42b83830916 0x12ec2fb87270d46))) (q (q (w 0x12e4452872b11c2 0xb2c2008651094e 0x28a437a815108a2 0x20ec451890d05ae) (w 0x22a4394842d0d72 0x24ec38b82c90eaa 0x2bf449a810d06aa 0xb5c25284971076)) (q (w 0x201c451890d0be6 0x20ec486880710c6 0x1c9c4a887f682a3 0x1bd44548999094a) (w 0x28a41f2875507d6 0x129424b891d0886 0x55c1bb8373062a 0xb5c19282c91226))))) (q (q (q (q (w 0x228c2f9883b02a2 0x100621686b9121a 0x11ec2038a8f0e4d 0x2474200844b014e) (w 0xdcc16584a5092e 0xccc45582d7064a 0x17cc172883b02a2 0x25420a8c90d1146)) (q (w 0x146a200c94b14b2 0x238425d8535119a 0xe741bc44438e56 0x196444688d088f7) (w 0x18c4bd84b9094e 0xca449a837d089a 0xb5c455881d0592 0x247425282cb05ca))) (q (q (w 0xf1445483b9078e 0x2434451883b02a2 0x22ac26f88168917 0xde41928333154e) (w 0x23ec486883b1146 0xf1c252890d0916 0x228c41d81510772 0x137e2a585788917)) (q (w 0x17ce1648a3b1459 0x22622fbc0271055 0x1c5c37a829908be 0x22ac0ab810d0206) (w 0x10341ff882b1226 0xc941aa844d0802 0x1ae448685f30586 0xf141dc83c7085a)))) (q (q (q (w 0x17ce39388a31076 0x20ec486832506f1 0x198c53986368ca3 0xe54486851b0ce2) (w 0x1fde27f842d0d72 0x841bc83331155 0x28ec20487f71612 0x24342f986510592)) (q (w 0x110c1dc83c7094a 0x13fc21686b9072a 0x22a42458727123a 0x228c41d83c50e52) (w 0x10022f9c1510752 0x110c2f982d707fa 0x122c393839509fe 0xf141dc87291152))) (q (q (w 0x228c48e81510752 0x10b435c883b121a 0xd5c5454151894a 0xb5c45582c90803) (w 0x243427a88a305ca 0x24f4164442d921e 0x10b44ae83571172 0x126427a84fb03ce)) (q (w 0x228c1e383c50772 0x10b6487883b121a 0x204c4ae87d90809 0x13f414c88fe8887) (w 0x13ec27c87170932 0x22ac53f8053021a 0x238c1aa80a70592 0x113c0718451134a)))))) (q (q (q (q (q (w 0xb5c51486f5121e 0x243440988a30886 0x2c0427a448b9076 0xf9414c82c914c6) (w 0x42c05684070e2e 0x122c49a88ab014e 0x110c16b8a290dea 0x204c4d2844f01c6)) (q (w 0x228c0a8890f085a 0x546252883b121a 0x912216c4fd0a3d 0x152c12d8535119e) (w 0x2aea245c5730af6 0x126c51d82c913fe 0x1c8c171890f064a 0xee41e2890d02a2))) (q (q (w 0x10b22f9c83b1146 0x126c3f984f90ce2 0x10b63938a6d03ee 0x19462028acf0811) (w 0x245434a82691595 0x244c05a8b070ace 0x28ec4c3872b11c2 0x614328840d0be6)) (q (w 0x126c25884b70972 0x54439182e30e52 0xccc192890f1146 0x237a2f9c90d1076) (w 0x9142a3887b0a96 0x12d445581850152 0x206c134830d004e 0x244c1f289150592)))) (q (q (q (w 0x112c05a8b070e56 0x1f4c4c382431476 0xc9419985f3078a 0x54439182e31076) (w 0x1122121c8a3121a 0xa43ec88ab078e 0xe04437883b0ca2 0x179c48688a305c6)) (q (w 0x17ce0a887230486 0x110c2fb83c71155 0xe042f984b70936 0x179c498890d05c6) (w 0x20ec12181510e46 0x28a423245f39146 0x13e422683b906b6 0x25d425b849b0886))) (q (q (w 0x20ec2f3893110de 0x90c1c085f3009e 0x54439188a305c6 0xc2c2164443921a) (w 0x11341aa82c9127a 0xe04031886f0706 0x20ec2f3893105c6 0x90c1c085f3009e)) (q (w 0x54439188a305c6 0x90e2218185121a 0x90c1dc86751385 0x54439182e30be6) (w 0x54641d890d1146 0x12dc25c81850ff9 0x11b40a842438962 0x10b644681f482a3))))) (q (q (q (q (w 0x21fa221c5e103ed 0x220415845e184c6 0x17ce054816e8bcf 0x113c22683df14c9) (w 0x1f4e117821c8bef 0xdfa3fbc5490a86 0x21441bf47fd9186 0x98c44082ac900f)) (q (w 0xf142a4482b852a 0x150c11785489077 0x76446d4863878a 0x218c10e854890ff) (w 0x98c3714863878a 0x424083891e9103 0x251a44cc8f702a2 0x168452648a39282))) (q (q (w 0x179e13185e68b43 0x22a606680c70e81 0x12c425b81b10335 0x70c0c688da9157) (w 0x7dc11482610526 0x223415882af03ea 0x123429d86850c0a 0x1ed40ad82091156)) (q (w 0x20c04a83c90d92 0x206c031887100fe 0x261c20483a907ba 0x1e1439f87ad02a2) (w 0x1d7c41a88f705c6 0x19a430282b08f5b 0xcd43d881c509da 0x12340ac8263062a)))) (q (q (q (w 0x4dc45586e70702 0x1dcc3d680cd1152 0xb8c15382a50ebe 0x1eb641a88f702a2) (w 0x91405a8adf0815 0x98c15885fb10f6 0x1b9a3d8c6e702b2 0x56c354881b84c6)) (q (w 0x1ec4031807f0d92 0x1ec6153875f031e 0x264104864d0921 0x12b40e281c3002e) (w 0x7cc0fb82450482 0x17ec3f9887b0fbe 0x1cfc326c18f0562 0x1d7a438c2cb0f0a))) (q (q (w 0x22a60a882a71036 0x21c2461c1590dcd 0x1dcc3d888c31152 0x54415382a50ebe) (w 0x1eb4493883511ee 0x21c60e281f28f5b 0xb944a283dd0811 0x1eb623387ac9153)) (q (w 0x1782461c48d09d9 0x24fc45148cb8412 0x233e1e388cd880e 0x12b432c86050555) (w 0x29e427a4659831e 0x4d40a848d189f6 0xb2418684b4826b 0x13e427d835b0932))))))))) (q (q (q (q (q (q (q (q (w 0x1aa449448df889a 0x28ec18688f1096a 0x254c46f832b130a 0xee41e281bd038a) (w 0x102c204815b11d6 0x1ec014802b0d8a 0x1e3c03187ad000a 0x1dbc15388f308d2)) (q (w 0x11ac0a88135054a 0xb7446f840891c7 0x13ec1ad84990592 0x23ac0e2895309f2) (w 0x13c362844d02b6 0xf1c39c807700a2 0x1e3c03187ad0772 0x4d4152876f08d2))) (q (q (w 0x237e471846b02a2 0x11ac0c2888110e9 0xf1446f48ff91e6 0x1ce403b86c511fe) (w 0xa9c47188cd078e 0x1e3c03187ad02a2 0x4dc09a846908d6 0x31c36d413582a2)) (q (w 0xb8c25b478f8dca 0x5ac354861711bf 0x204031873d02e2 0x54239ec1510106) (w 0x20436d48e3826e 0x23fe0a881350106 0xb0c19285f706f1 0x1e940e288ea921b)))) (q (q (q (w 0x1b92487c44f0662 0x1eb447f810715a6 0x238c0a8813508d2 0x7140e1818291ff) (w 0x19fc10481f50a76 0x6342fd87a90fe6 0x1aa415883a90796 0x55c474890f10ea)) (q (w 0x1e0c363875d112a 0xa9c56982a50e76 0x11a43d68095020e 0x54409a807f00c6) (w 0x1cf20c1c8ff11c6 0x204153872f04c6 0x440ab81510106 0x1fc04188ff0306))) (q (q (w 0x4d60a881350102 0x24420abc2630db5 0x218c31e815702a6 0x1cbc399866f02e2) (w 0xba432c89288307 0x218c205848d0596 0x23cc488879b078a 0x1c040a98881052a)) (q (w 0x60c56d88f30ede 0x38c15282a708d6 0x1eb409c810901f6 0x1d720c1c151026a) (w 0x544153846911d2 0x61c16584ac8cb3 0x5d41c0848d0f46 0x166419884fb092a))))) (q (q (q (q (w 0x7140df81c30f4a 0x17bc3ef8283037a 0x1ea410182070bf6 0x196448888d5055a) (w 0x1c0c0098153052a 0x1e8442a875d112a 0x60c483873b0f06 0xa9407180fb0212)) (q (w 0x1eb40a88139054e 0x230a009c13508d2 0x1e8c2fd84b70cc6 0x20ac14a818f055a) (w 0x5441528895038a 0xcc43d28315029e 0x11a448387ad0702 0x11a44744183826a))) (q (q (w 0x1e8c0c785da8cb3 0xa3c46546a992ea 0xf8c1df81190f52 0x1aa451482c90896) (w 0xcc40ac87a5038a 0xdfc1c0890d112a 0x60c38180fb054a 0xb401786e50cb2)) (q (w 0x2d409a87ad02a2 0x17da08cc469120e 0x60e1c0837d0602 0x1d7232cc3330212) (w 0x196442a80cb0232 0x11a43d68151120e 0x17a2065c013026a 0x71431e8245091e)))) (q (q (q (w 0xa94399886304c6 0x1a5c397818f02e2 0x12dc18a83310c2e 0x19640b581710702) (w 0x20ac514866e8233 0x4cc399844b02b2 0x100c30b818f054a 0x2d408c82e305ae)) (q (w 0x33c39784690f1e 0x91a08cc0cd0cb2 0x12d449441338b3e 0xc342ed8185031e) (w 0xf944a982c9038a 0x113c2258941066e 0x226439c80b5080a 0x98c152876f019a))) (q (q (w 0x464479846b0dc6 0x32c06787ad026a 0x17822edc01302a2 0xb7416445e1852e) (w 0x176c19b849707d6 0x218c2a3844b1282 0x8243cd83c51262 0x1dbc0ac85e10402)) (q (w 0x226447986e3054a 0x33c06681190e72 0x54400980b50196 0x4e09a846b0f5a) (w 0xdfc122818512e9 0xb2433482d90bda 0x123424b83eb09da 0x1782065c5490a8e)))))) (q (q (q (q (q (w 0x71406587a90412 0x98c18a83310f4a 0x113c225894102b2 0x2254483875d0dca) (w 0x2d406380a90156 0x41c1538139054a 0x1eb40a881350026 0xb8c455401388d2)) (q (w 0x46619884fa8197 0x4d60c8818911b5 0x626009812d02a1 0x5422edc4fd09f1) (w 0x19322f0c013025e 0x25341c045e98596 0x19a6199865986fa 0x23341e38ae10db6))) (q (q (w 0x19cc29046a98dce 0x1cf62e885968ce7 0x1cba3d0c12f0025 0x2b8432c83c70666) (w 0x1d7c09782a7119a 0x624153801308ce 0x1a0429c47a382a2 0x1eb644681f28a73)) (q (w 0x1cca3efc4670dcd 0x20ae57088cd078e 0x2b8446683c50c79 0x21ec1208209119e) (w 0x4ec13182b10bf6 0x10bc35486691056 0x17a43d84669854a 0x59415287850ee6)))) (q (q (q (w 0xac42fd87f303e6 0x63c0a880130276 0x19a43ef826308ce 0x17843d18013031e) (w 0x28522f4c1510312 0x126c164861702d6 0xf1c19883250666 0x233432c83c50772)) (q (w 0x624009812f15c2 0x261a097c5e902a2 0x23041bf85e110a2 0x17a4097892705c6) (w 0x23044038986825f 0x127446d418985c6 0x21242fb45e18572 0x7544c78a568bd3))) (q (q (w 0x149c02c88f503c2 0xa5c1ad835d118e 0x23dc09d8a290592 0xa9c4798013025a) (w 0x11ac3b784510f36 0x10221aec151054a 0x19662918a05061a 0x19a618683050811)) (q (w 0x28ec37188f1132d 0x114415388f30812 0xb0c152846b0ede 0xee41ae865909fa) (w 0x17a4498844d089e 0x23dc0a88013025a 0x15ec44d4659825e 0xc0c494864d04b6))))) (q (q (q (q (w 0x19a432c82cb05ba 0xa9c479813b06ba 0x113c1dc844d1262 0x23dc009812d0bd2) (w 0x11ac3b787370f02 0xd760978151054a 0x6142fd887b0481 0xc3c13180330562)) (q (w 0xce16f84090dc6 0x19743f9887112a5 0x24a424c85fb031e 0x231c47a898f149a) (w 0xcc51482c9052e 0x1e64104835d123e 0xa9409d846b0ede 0x24c43cd82a711e6))) (q (q (w 0x113c1dc844d08a2 0x544009812d0bd2 0x1ce2019c12f11ee 0x27fc17482c9065a) (w 0x6140c78929096e 0x220412042df91ee 0x19fc29d848d05be 0x220415842df90f6)) (q (w 0x82416f85fb06bb 0xcc235876f0f32 0xa9c47982a50276 0xf143cd83b90752) (w 0x544009812d119a 0xd72019c12f11ee 0x13fc4a942df8276 0x1ce419684fd09ea)))) (q (q (q (w 0x12e417482c90a3a 0x24a425984b7142a 0x98c1208185031e 0x22d429d848d0dc6) (w 0x17ec300887b0cfe 0x11ac3b7820905be 0xea415388f3054a 0x23341e2879b0772)) (q (w 0xcc47b8013025a 0x233a019c12f02a2 0x23dc0a88033020e 0xce0a887a1025e) (w 0xae014802b096d 0x228a097c54d0ad1 0xb7e205840705ba 0x4c0a881310065))) (q (q (w 0x24242ed851e8067 0x18040de87a5116a 0x4ec52688eb0b42 0xe5423480330026) (w 0x2bda196c033112a 0xa94196435d800a 0xe0c28f432d82a2 0x13e41be85db89fa)) (q (w 0x71445a87a51212 0xabc2ec8601037a 0x241c009813b052a 0xa943b845e98066) (w 0x1fc0ae87030bd2 0x4c0a8832d0d8e 0xcb62348033120e 0x191c1e783df0899))))))) (q (q (q (q (q (q (w 0x191e15281508bd3 0x242427c85db133d 0xa0c0de81c50f4a 0x17ec30085ef116a) (w 0x1c0c42a8295055e 0x38c07d8109020e 0x225441a89070276 0x54400984690c8e)) (q (w 0x24240c145db8066 0x18060198835120e 0x27410185030bc1 0x13b400c8187007a) (w 0x7cc141827f09d6 0x17ec3f985ef0cc6 0xa9c3ae8297055e 0x241c09d8183062a))) (q (q (w 0x1e940e2873b106a 0xcb403185db0c02 0x4c2348647112a 0xf3a101c03302a2) (w 0x11a43d3428387be 0xaba101c2030066 0x4ec13f85ef0bf6 0xcb63d482970412)) (q (w 0x1d74009813b11dd 0x176e0198151054e 0x215416dc2db1245 0x15244ad83cb0592) (w 0x9fc2768201091a 0x176c2fd85ef0cc6 0x18043d281c5065a 0x60c18a83250666)))) (q (q (q (w 0x2254153875d0262 0x80c483812d054a 0x5440098033106a 0x5441528895052e) (w 0x12ca009c4690066 0x6140f94033899a 0x4c64588a6a825b 0xbba0a8c30505dd)) (q (w 0x135c29142038606 0x21344ec8574865b 0x6cc29485168bb7 0xc342ba827902fa) (w 0x13dc27d82c91032 0x2c42ed828715ea 0x6ce57385450a86 0x9e627b835109f5))) (q (q (w 0xa1c10e818103a5 0xff417545db8162 0x176c0028a8b1156 0xb0c1ab850d09ba) (w 0x9e4143821d02fe 0xcbc0e945db8162 0x6042ba85db09ea 0x9e4143821d109a)) (q (w 0x15142a180b10366 0x1a403986b88367 0x1c6c03386c480d3 0x1cc457432f80d2) (w 0x17be06283f68bb7 0x1dbc38d80e50e01 0x1c9c072870c8c03 0x143c27b46478ef6))))) (q (q (q (q (w 0x257c4a785768c9b 0x1cd20d9c5450366 0x13d42268517058e 0x196602b805313ae) (w 0x15e6184830b0af1 0xa5c331c9250b19 0x3400487328cd3 0x3430846a9801e)) (q (w 0x1452362c00f0012 0x1456292852906ae 0x12da347c68f0ad5 0x125425946c7892a) (w 0x1c3c21286d48e07 0x1edc21286e68e73 0x115422f87048e77 0x18c63188ac28f37))) (q (q (w 0x259a3d0c48f0ec5 0x274218bc31d062e 0x13fc392431d8a96 0x101c4ce80d28f47) (w 0x1ec60aa86d68f53 0x26fa3efc1e70d89 0x201e2ba8577061a 0x5617f80150069)) (q (w 0x206603c807d0c21 0x22b2415c389090d 0x136c25984b10602 0x7ec0fe86c489b7) (w 0x21362668524906b 0x1c54428c2630dad 0x21c602a810e90ab 0x1b5a43ac4d91551)))) (q (q (q (w 0xe94164487b82b2 0x2256082844a9103 0x9242bb8a3b15d9 0xd440d985450162) (w 0xc3427044ef89de 0x13a20dcc5710372 0x268438d4899838a 0x11340c1801308a2)) (q (w 0x13e40e98053009e 0xffc05583cd0656 0x201c164817d04b2 0x151c24a83dd09ba) (w 0x10342b785710a8a 0x2542403c7270546 0x1ae244dc545092a 0x12140ad804f12c6))) (q (q (w 0x1a8c00981d310ae 0x11441a7858909f2 0x1a8e1518717052e 0x234451c7b10d71) (w 0xd841c189c70276 0x6ec0db81d30092 0x282427c84dd02fa 0x12e439382a30e2e)) (q (w 0xe243398588811b 0xcac38d871f08aa 0x12e4393808d064e 0x2361518717052e) (w 0x148435184811499 0x22d40be81bb036e 0x1a9435084dd0c0a 0x11441a785891412)))))) (q (q (q (q (q (w 0x155c1648297011a 0x12e4403889b0a96 0x137639382a30e2e 0x1214339c4550e3d) (w 0x1c5c37a8857112a 0x15ac14b829f0d26 0x1a4e0ac827310fa 0x1a8637a814f0dad)) (q (w 0xc3618683030fe1 0x65410e800b11a1 0x156433c86c50d47 0x1a9624a85430a92) (w 0x2c429f86590c21 0xea400986b08cb3 0x125413c840d0d4a 0xc9c50485110e3a))) (q (q (w 0x1512358caeb0592 0x12ca32cc5430cb2 0x28dc32c856f0d62 0xb2c24a8aeb0592) (w 0x196616c82e705c6 0x1564358c9b10d89 0x12542004807892a 0xcd44be83351412)) (q (w 0x15144dd80b10c22 0xb9c24a8659100e 0x18441938a908803 0x10040f381cf1412) (w 0x1842200c2d905ce 0x9e419a82c90786 0xb9c24a840109f6 0x1354259440185b2)))) (q (q (q (w 0x282428886a50d8a 0x15641648279064e 0x125420085430aae 0x2a02200c2d905ce) (w 0x10dc21c84110832 0x1a6c316886707ea 0x47437a84590b0a 0xf2c057871f0f3e)) (q (w 0xea438e87210e32 0x196654586108a23 0x152c2af82350a21 0x19641e580a50e6a) (w 0xd6c1af8357138a 0xcfc1938a0909fa 0xd8c24a84e3058e 0x4ec08b40a58e56))) (q (q (w 0x18fc37c84850dea 0xfd431a862d0b4a 0x472288c455082a 0x1c5a31ac6f5051e) (w 0x19e402980490a22 0x1e7c308833509f6 0xefc1f183c30e3e 0x8043aa871d0752)) (q (w 0x12ca288c495116e 0x19e436284d10d46 0x282427d897d03ce 0x47437a4659892a) (w 0x145c43581ef03da 0x109434946a389fa 0x204c2a5879f0dae 0xb243aa85110a86))))) (q (q (q (q (w 0xb64200872b014a 0xb2c24a82e305ce 0x100602b81d2814b 0xbac16f87470671) (w 0x10040be8a2f060a 0x2c410c80ad0152 0x15c0528495000e 0x1a4e0be81d28a23)) (q (w 0xce416386b31389 0x1ace24a80a500ae 0x38c13f811d0c9d 0x78c4c982850be2) (w 0xfb434986c503ca 0x1d541df85430ab6 0x21e4359832b0592 0x144430882e905c2))) (q (q (w 0x6f405284950e2e 0xa1e143820100ae 0x144617580070799 0x193e17483c90c21) (w 0x1a4e164832b0a21 0xb844e483cb0c21 0x22dc32786930586 0x13c402b82870a92)) (q (w 0x1842143c0a5092a 0x1ace50f83cb066e 0xb1416e82e1138a 0x12541438279014a) (w 0x2a416f82ea8df3 0x138216fc007015a 0x65c4db817d0c9a 0x156c16f861105d2)))) (q (q (q (w 0x29419b83bf0a86 0x1be416488b709ee 0xb7e24a828704f2 0x16142c384590c69) (w 0x152c1f687fb0d36 0x15417583bb0a86 0xce423880050096 0xb243aa82df0e3e)) (q (w 0x13dc13c84fd0df2 0x29438d8495050e 0x150c2ad8658850f 0x125416388b70776) (w 0xe240a9885a85bf 0x47437a879b0532 0x84c2a28235046e 0x11c40bf84e1145e))) (q (q (w 0x8d6393835b0e3e 0x6ec04880691231 0x65425984b9036e 0x157c3628545043a) (w 0x14341ab8727046a 0xbac38b82df0592 0x241402981d10092 0x29438d80050016)) (q (w 0x6f450481e709fa 0x65624a828709f6 0xba432782df1389 0x27120e8c287092a) (w 0x265a11ac4950a22 0x1c5436b826908aa 0x65c10a82130e2e 0x13ec50481e709fa)))))))) (q (q (q (q (q (q (q (w 0x8d424a88b7058e 0x1c7c0ca81d105d6 0x656143872b014a 0xefc2a1855b032d) (w 0x10643034235858e 0xc8c1fa861d0822 0x146c33886210c5a 0xea404886b9071a)) (q (w 0x1c9c27089c5036e 0xcfc32e835f06ae 0xac01282350592 0x21e44db82eb0972) (w 0x138c39087190e3a 0x1cac052871b0596 0x13ec50481e709fa 0x6542178495050e))) (q (q (w 0x24c402981d0804b 0xa1c27d8195004a 0x14a43934025892a 0x1ae4034836f071a) (w 0x17740f940698122 0xa1c27d81bd032b 0x61416e80a510f2 0x9624a8025142a)) (q (w 0x282427d81e70d61 0xb0c18182e10d66 0x15642ab80a5092a 0x13543ef41d1804a) (w 0x1a4c4db82791412 0x125432781d10592 0x942ac8557014a 0x12cc01886a483a3)))) (q (q (q (w 0x28240f386c509aa 0x74a11ac025092a 0x135425980310cf2 0x8de01284950d8a) (w 0x28bc01882190c21 0x279c31340318966 0x28c08e87d70dea 0x1c6c1658611015a)) (q (w 0x23410e42878402 0x1c5c0188287000e 0x8dc0be81e3039a 0xd4c38f89cb0e4e) (w 0xcac1a6834f06a2 0xb2413c8235062a 0x15642ab854b014a 0x23624a8549004a))) (q (q (w 0x1ac424a817d0061 0x1524046830309a6 0x9424a855903a2 0x151410981b28063) (w 0x2bac349408d892a 0x874124857711a2 0x12542a185450162 0x74410b81b283a3)) (q (w 0x2c430882e1011a 0xc42a185450c9e 0xc601280a5092a 0x13ec19b84ef0a85) (w 0x9401881cf09ee 0x92c2bd408d892a 0xb2418184d3142a 0x73c13c808d0aae))))) (q (q (q (q (w 0xc410989b30d8a 0x2972046c495004a 0x9e4164830309a6 0x155c2ac821d0cf2) (w 0xc40058005092a 0x2340d9808d004a 0x7ca046c025092a 0x6ac0d7806910ba)) (q (w 0x79c02486c51172 0x1260c2871b037a 0x9e416482dd0d65 0xc400280a509f6) (w 0x125404688b70a92 0xb2c009804880d3 0x15c5048905014a 0x73c36284d50966))) (q (q (w 0x15142ac803100d2 0x12624a8025011a 0x143416488b11361 0x135425981ab0092) (w 0x15c0e78a090d8a 0x151445b855900d2 0x12540128031011a 0x143426782c8804b)) (q (w 0x1384161897c8063 0x22dc2ac80498062 0x22ac36282130a8a 0x1402b81cf1412) (w 0x1fc424a84b70362 0x2bd40e94069804a 0x151410a81d2811b 0x2942ad8048814b)))) (q (q (q (w 0x79c27886c5011a 0x1fc424a84b70362 0x74a024c069004a 0x1eb434a41af8546) (w 0x1fc425c82650ad2 0x1cac2a581bd030a 0x23405281af0e2a 0x9425b80690302)) (q (w 0x1374455408d892a 0x157c00384d3099a 0x1241f0853f079a 0x125401287f1011a) (w 0x6be34f8610814b 0x194405241cf8162 0x134c2b782c90656 0x73c2a288b70abe))) (q (q (w 0x7340248a0900d2 0x12dc0d8808d0d8a 0x12601287f1092a 0x6bc00382191155) (w 0x1242a440a5896e 0x23436281cd014a 0x125425b81b100d2 0x1a42024c0250fe2)) (q (w 0x241419a8091065e 0x6143f884b9014a 0x13f427d8025096e 0x1a624a804909ee) (w 0x72c12f82670e79 0x7cc0fb8241007e 0x147433e888d0bda 0x1a413d82170e2a)))))) (q (q (q (q (q (w 0xc442af85450402 0x1cac27082c50616 0x12e427187210e22 0x1fc425b81b1030a) (w 0x60439384fd004a 0x145c0f781eb03ae 0x125402484f704f2 0xb242ab81b280d3)) (q (w 0x9e401287f109a6 0x1a8a046c4950092 0x85c38b80a500aa 0xf8c009871f011a) (w 0x1d5445b8543077e 0x1a426982c90aae 0x943f885170302 0x13ec18a827909ee))) (q (q (w 0x90a034c4950092 0x1b5c20a82690176 0x150c1dd871d0e2a 0x1b1445b855b0426) (w 0x133432680310e56 0x1fc425b81b100d2 0x125402484f7004a 0x12612b8408804b)) (q (w 0x273a034c33106f9 0x1aba046c15904c6 0x1382052c48f1016 0x105c37941af8616) (w 0x2c411041b3882a 0x1eaa0e7c22f0a7e 0x1bb20d9c1b31022 0x9543e941d1882e)))) (q (q (q (w 0xeec20385430152 0x1ca20ebc8b715ce 0xf9c0984213804a 0x4c62bd85150aea) (w 0x145210ac0bb0dad 0x4f4530421789b2 0x1014182857a845f 0x10342bd81b2846b)) (q (w 0xa8c1538716846f 0x92e0a688a28487 0x1d72143c0730eb5 0x68c00a42dd95d2) (w 0x68e03f8818802b 0x1c4a16fc4731381 0xe7419642e1801e 0xd7e23b85ee8647))) (q (q (w 0x27ca1c6c46f1585 0x11cc41b43e788e6 0x104623b8a3487db 0x20b220cc4770985) (w 0x5a42f0446f88da 0x8d6214823488e7 0x85a190c2b50641 0xb0c3a8421782fa)) (q (w 0x1356250886c8987 0x4d226ec46710b1 0x11dc2f5413582c6 0x13be2338a7688ef) (w 0x35e06b800701b5 0x2a1a06dc46913bd 0x11ac41544698852 0x13c6238896e88d7))))) (q (q (q (q (w 0x151214ac2950d4d 0x27d2288c8b70abe 0x1c0874515804e 0x1144225410f800a) (w 0x150e24784a88a7f 0x13822a2c3310305 0x13d2270c4b3142a 0x1322200c4f70802)) (q (w 0x9e428b456f941e 0x12ec3e845e189ee 0x12ec3e545eb8f8a 0x3c34545ef8f82) (w 0x164230ec009001a 0xda310c005066a 0x106c36b43118622 0x18d601780d48c4f))) (q (q (w 0x5c2327c8270111 0x1966004800d001e 0x157233cc00f02d5 0x15343b5455d87c2) (w 0x102c18189388d17 0xea429f4691880e 0x1a4e34e8a8c8a7f 0xc7621c831d0b11)) (q (w 0x1c9234ac2cd0e35 0x1bb2012c729004a 0x3343c7469d89fe 0x240b6469f87de) (w 0x63c3ad46a3801e 0x39438246a58f2a 0x1ace09383ed0d63 0x1ac237cc4cd145d)))) (q (q (q (w 0x2dc37246b181e6 0x7143b24713818a 0x2e43b847298eae 0xb7239ac6df0e2e) (w 0x2dc37542dd8e26 0x185a3a3c18f0e27 0x3e006800f0012 0x9123a8c3c51199)) (q (w 0xfc43f478f818a 0x8ba3cfc1f703e6 0x514156422f81ca 0x81c12347ab84c6) (w 0x1eb631c83e6840f 0x20f43b2818f0f81 0x13fc44c47c583ee 0x1f4e005821c8fa3))) (q (q (w 0x101a3efc265139d 0xb341b747f18152 0x17d62fa843a900f 0x202e0f781eb0125) (w 0x1832285c66d0a15 0x9cc4fc466d88b6 0x206623e85889023 0x72a413c29b135d)) (q (w 0x116c309482b807e 0x20ac0fb483788ba 0x1174336482b83e6 0x7d400c819288bb) (w 0xb7438e419383e6 0x99c12f859c8cdb 0x99e08289e484bf 0x64e2cb85cf0325))))))) (q (q (q (q (q (q (w 0xdfa2e7c3a90a69 0x1f445e485980c6 0x13a633384e890b7 0x2bc242ec455090d) (w 0xccc567486b8662 0x21e6198899e90db 0x21f603c833306f9 0x19aa44dc4cd0ae9)) (q (w 0x2b242c645c78b8e 0x228e2618aa68cd7 0x1d2e236814d0e95 0x22c6286832709f1) (w 0x230e2a488b70799 0xc76449889f0639 0x163a42ec39510b9 0xa5c47748c78186))) (q (q (w 0x163a465c58d0c0a 0x235c46548d58386 0x12b417b84ca9197 0x4c46544cb8952) (w 0x231a465c75d0ee2 0x71433148c7817a 0x111622284fa8cc7 0x236e037806b0b31)) (q (w 0x1322471c1bf03e5 0x77428f851d05f6 0x1154079831c83bb 0x24140298182863b) (w 0xcc446884c989f6 0x3cc441831c91d7 0x220e0098a1c863b 0x1dc438e88ef829a)))) (q (q (q (w 0x7840f584f891e7 0x1d2e12d874a91eb 0x149c29485131471 0x144c1d188808a27) (w 0x9fe0e2827e8a27 0x220646582a711e5 0xdea465c05f0125 0x199427648f3862a)) (q (w 0x132a47bc48f1326 0xfb22cec59d0cc2 0x86452f43ed80e6 0x4c6098852491ff) (w 0x3d2108c74f0421 0xfea07ac5950b6e 0x842292c2b3056e 0xdea108c167013a))) (q (q (w 0x98415845b78596 0x241616688fc8e9f 0xe8426c81fd0a51 0xa1e1438714920f) (w 0x24264788ad50db9 0x85239fc73f01e9 0x193210ac3ef05ba 0x1cc09441cd839a)) (q (w 0x1a8a486c0b90c9b 0x63c44546a3801a 0x18cc21983f69117 0x10ce416896b0b8a) (w 0x1c32487c4550d91 0x9c44134911853e 0x10dc04f858e9227 0x1c403683670876))))) (q (q (q (q (w 0x128c24f856686cf 0x16ae2d585ac8947 0x15ea13ec27d03e9 0xd1c4f145ad899a) (w 0x232a48ac5850b12 0xbd416a48cb83f6 0x227c1a0843a85ab 0x114e22989931456)) (q (w 0x44248cc827106d 0x232a48ec005000e 0x134429448cb8742 0x1d42c985b08a53) (w 0x10ec1da843880eb 0x99420a856c876b 0x1e5c27f87988adb 0x8241d7853a8b63))) (q (q (w 0xe141c38966923f 0x2496031837a9247 0x249e0db81e10d45 0x1ada494c18f0a85) (w 0x1f2249bc1410296 0x1ae249cc77b038a 0x260a49bc9371572 0x564377493b8282)) (q (w 0x21ee0a6887a927f 0x1b9c36f83ed0dad 0x2e421943ed8dc6 0x50436a4433882e) (w 0x1712350c6a1028e 0xe243fc46018c02 0x2e430087f9921a 0xe2407289808c03)))) (q (q (q (w 0x1bbc37186df00e6 0xb343e149478daa 0x11de03987f908ee 0x2012300c6010f31) (w 0x1c6c39387f98712 0x2536212877e9297 0x253e41185b51491 0x1c024a6c94d0dbd)) (q (w 0x22144ea495388be 0x257e05c86ad0b8a 0x257a4b1c33111a1 0x105c0a3896b08a2) (w 0x105c0a3847692bf 0x113c2a089d688ef 0x29fc4234967889a 0x157e53f855e908f))) (q (q (w 0x24ee4a6893b0e71 0x10224b7c067121d 0x3cc360497b9576 0x4a409280670d92) (w 0x32406881709303 0x11260818448930b 0x254a3e6c9690f99 0x263e24284890712)) (q (w 0x29ea4bdc2e312f5 0x21b44374997866a 0x20540d789c31402 0x13841718a6d1576) (w 0x13863e687ce835f 0xb8c4e183e113f5 0x205617184088f9b 0x2600680090cf1)))))) (q (q (q (q (q (w 0x242a006c3890dc5 0x13fc35546798976 0x242e0b684fa90db 0x1e9a425c84b03e9) (w 0x1dc24ccc6ef082e 0x203a3b8c6df082e 0x6ec188480f8a9a 0x85611c82148377)) (q (w 0x2172188c475100d 0x127c2b7480788ce 0x171e25085c68adf 0x1cfa23ac4751219) (w 0x11b442f473f8f0a 0x5ce0b981dc88db 0x176a0eec1671111 0x119c318447988f2))) (q (q (w 0x50e0a1894e8bb7 0x2ab21b3c47106cd 0x119c18e463180d2 0x119e0fd8512863b) (w 0x1a8a1dac4710769 0x1a0427241e783ce 0x1a543914471913e 0x111c10c887089cb)) (q (w 0x1c32289c5490896 0x1e0a34ac727027a 0xc10645258a4a 0x20344b485ea8007) (w 0x2ac06a420d89c2 0x17ae4ca86fc89c3 0xb4a34ac6950ddd 0x6c40d746a38c32)))) (q (q (q (w 0x6be53688df12f6 0x27ba42ec3c5088d 0x19c073485f881a 0x39e3b986fd0d82) (w 0xf1428987551389 0x20fe41f87248a27 0x1e9a438c0631205 0x129a444c7cf082a)) (q (w 0x260c24780b5141a 0x1ce436b86f10dda 0x39c38b4739881a 0x1bc425d812e81cf) (w 0x10943f187e70d1a 0x1782486c20d0ff6 0x864505494f82da 0x225a4bdc3c91532))) (q (q (w 0x9cc2ff48978192 0x17fe30b864b0db6 0x1bbc375880f0de1 0x6cc106c20d04e6) (w 0x260e0ac86de901f 0x26444ceca1d0ee5 0x26be50e877a9343 0xccc4a5895f0dc5)) (q (w 0x25ac3fc8451089a 0x268444082a70366 0x257e0d982a3135e 0x252c4a384770c01) (w 0x15408481030b22 0x2684440895f009a 0x25aa23bc1b30546 0x18061e5844b08a2))))) (q (w 0x157c12c817f0339 0x200c4c7455f908e 0x180405380ff0abe 0xf2c2a38549092e) (w 0x268423b85ff0432 0x6cc40782a3135e 0x8ef 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,98967590600871),(6,113257281626136),(7,1035926881885814886),(8,657604719695413264),(9,95),(10,1188999232510689289),(18,1040418382992457758),(21,127008760782983),(24,8892398125847945208020),(25,1121528813870399654),(35,12175256455500821782571),(36,972895730301067431),(52,1058466322915647630),(58,1582191367446992315706533235212294),(70,6308683801),(82,4243233078744483151910),(101,8523413693780991590534),(107,117659959279767),(109,1540278906819895321),(115,708167595791306964464969400352),(122,1825580289944514897476308764278790),(135,837756402579759239),(140,1058470171944542378),(150,20268245034),(151,1693419988063158328),(152,9187564043773251289260),(153,1896045683048497174),(154,255045873673483131460744527882),(161,1072084487061781011982845091854),(168,1049465171377447046),(171,657601420891463735),(176,80273610948643),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,111234457600773039487164461),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,99515601338502),(193,986402131404865678),(196,1040449725315334286),(197,13208413748962376736809),(201,6125540270295956658545212006924322),(202,6308577318),(203,71637378225854510466957447),(205,100066833784966),(206,126455112851590),(209,932325396946477086),(210,7302553858654636807934968194465862),(215,74962330121229603585056975),(217,16644751449),(218,7674741838959682371724),(220,131957033476281),(221,15637487750),(229,10994736881380184383498),(230,1085496717980688557),(231,134704335896755),(232,128649974718551),(233,102266125508746),(234,128655344107691),(235,1094498968695120058),(238,2028404386284037923462673126735878),(243,130304208887976),(257,1035947225669755014),(259,11437247068317056942099),(262,74962330121229046781821016),(263,11289920813158069854226),(264,282270278373146871828672757766),(265,1058472916629209118),(266,86867257516055),(267,1121528814071316649),(270,837769598330101906),(271,1089971177462849682),(272,1089973376486105234),(277,63140763971218915807341201539184787522),(278,12416606363),(279,86441664356074460052430873),(282,1121514518809747640),(283,127557711626329),(289,12281397278),(293,10604380193),(295,9187573055923731357912),(297,9187577545775973195927),(303,123617129618052973334986786),(307,8670960626971927077021),(310,175929981050912),(315,1121523865061089449),(316,129207784546474),(318,1360120626530181134),(319,1414189110893436978),(321,1089992620221554834),(322,423370803921633306),(323,927841589400092687),(330,51681006190621),(352,14794739153262386675778),(361,12027664488512367419398),(362,12027736552154121953286),(365,1085481323139809415),(366,117659958239255),(367,12765561280205473407007),(368,98968060395688),(374,8486475169637500305608),(390,1094503917571219657),(392,12322888959833724805134),(395,2028466291749516073564784185065478),(398,126042102344528122318643231),(399,12175256455500821782538),(400,262473514573395310948597170186),(401,1121528814205788361),(406,1121528814205796553),(407,113260302041103),(413,8634062630277010899082),(430,117659959222411),(431,12617969311018801094687),(435,7890714018136336801458602056630287),(438,62871706699349633019265160),(454,12618090910408166268950),(474,57491443542417847953778846112267059206),(475,1247046469598402444110914919839952431605977935049799202810015844524104),(478,972895731307430035),(499,1558295504352436253),(502,86446239810705911779164184),(512,1062978719843827884),(520,12618090908207934595091),(524,10551929453568162258958),(534,29058482190),(537,3468397761254389964825),(545,508963937866530830),(546,8670987648569959596187),(548,8117553796212875042955),(553,423388397919535130),(558,1824012830908153922),(563,1121528812594897041),(564,9187568539678377894089),(565,1585329197416046624),(566,3394561215127013769238),(567,3506207),(568,1032477055856009047308482863186),(569,29922832695026112912244742),(570,10551929466762301792281),(571,5030631862445601906208002341060640),(572,43432857034774),(573,1085481323207401670),(581,5050894460773731803735194545209366),(584,194621209395299),(585,10551929453568162258970),(587,15705358563),(588,16242229475),(589,16242262243),(593,206716307021912),(609,8486488679886492393677),(611,13282160193960348811304),(612,8670987648569691422859),(613,891425031574052344718489354278),(618,279807395206457740615961870370),(621,1085494518957547689),(622,50033148256288),(623,1121523865061097589),(624,963886329338454150),(626,8486430102296889712670),(628,1914089222441812010),(631,156547503123609431374476603121202731696160),(632,481935743771099215),(645,14905473674646081077292),(648,1117026313418735794),(649,5030639288877096410459539196067996),(650,118211594018951),(658,1540348726613663766),(660,1085494517749383337),(668,1878064824006098994),(671,120406858768467),(673,13208386729564038815782),(674,1058466322848104590),(680,63144820470472317848695823777978089506),(681,1085496168560664777),(682,13724918087124272185396),(686,134706416476340),(694,1693419987324821559),(695,297137347494716228791800496162),(700,1121530461661241528),(710,3539038),(711,14351864145614343323654),(712,8486466158039661658246),(713,14499438098204019736582),(714,14647012050793696149510),(715,14315123789751604543522),(716,14942159955973048975366),(717,15089733908562725388294),(718,487304290122605574901487157182466651111458),(719,3449143),(720,508965587134144544),(721,3514655),(722,3547451),(723,32644465531862044113453116),(725,2203913),(726,1121528813870317752),(727,3350797),(728,1080992567254687822),(729,3514641),(730,3547409),(731,936862535503691847),(732,3416349),(733,3383583),(735,2810143),(736,3468159040237502382094),(737,14315123807345938333762),(738,423355959239458838),(739,277331515939561726010775109666),(740,511804786775564539325184919369362681987138),(741,3187043),(742,23689740302),(743,1666447868389384290),(744,3186987),(747,3350827),(748,32988167667726),(749,34760011924706101771370518),(750,2482270),(752,1080993118353195178),(753,1661879945452453920),(755,247718872373993494),(756,599229175598864247485581377675),(757,6862891408644775559200),(758,3547447),(759,9150639029324163661929),(760,3416379),(761,98416425255046),(762,232760536037143348928926007322),(763,986403230916870298),(764,80273610948675),(767,594280737478681213076291387424),(769,2892097),(770,3547457),(771,14647165200672710262850),(772,2028448957264014187361744988487686),(773,3318087),(774,14942313105852063088706),(775,80273610948709),(776,711649014735487006),(777,15052993570294320398402),(779,1035908187906162790),(781,3187019),(782,1116991675178483832),(784,8671005660219421343883),(785,3481935),(786,3514703),(787,711635267551420446),(790,3383639),(791,2842967),(792,886437913989574825051809439842),(793,3514711),(794,963879732268687506),(795,1630365194696540234),(796,2842911),(797,3514715),(798,1089951383434608754),(802,4169432586702557544465),(803,8855274911783164182555),(805,1080944184179867760),(806,10551960991959693385750),(807,13614057431961165742088),(808,972895730300936330),(809,3449191),(810,3481959),(812,124806650757288),(814,1085496717980950733),(817,481936841202163762),(818,3416427),(819,3481963),(820,51681006338090),(821,423371354281426970),(822,963870386419318807),(823,702641815480746012),(825,119857371389982),(826,8080651300866537078923),(827,62129588387920),(828,1657391190909968401),(829,1657386792527913033),(831,3383667),(832,3416435),(833,3449203),(835,1058460275534053515),(837,1116992770998689846),(839,36574286111356581564579872),(840,995413729243398294),(841,544998783139414076),(842,1080950782457413665),(843,1053922586415644778),(844,1090000867430719627),(846,128650444644376),(847,968361341193633816),(848,10604478497),(849,15052930516600733884422),(850,1035941176207327271),(851,6308724768),(852,837768498281513018),(853,63778922938460),(854,3440734),(855,3473502),(856,981870484633411611),(857,708167594684214036332414230542),(862,74962293200719307437867208),(866,810742502202261534),(867,1094503917571063974),(877,80273610948632),(892,9187564043226314096808),(897,1094503917638443174),(905,1035883993079472151),(916,1053944579600334891),(919,819735405792378934),(921,837749804301860922),(922,963872585442344983),(924,2194747647783684571283310427806015311606196584044449497112),(925,136354072313945),(926,11031603344631304355874),(927,539769060099315557196938428422),(928,981864992377716826),(929,1085489020191482032),(931,1035858153482477591),(933,12415631391),(935,175925551767584),(936,1094495120403939478),(938,133605831188693),(952,117660227149882),(967,11437373169657520111647),(973,14631010397),(975,50180385245267462592221979176201240582),(976,8486321992267675230262),(977,1053929181807484958),(980,7969961829223346978962),(981,1441184869798633497),(982,1292583126337576989),(984,86863633432593),(994,11142887389289425362958),(998,74055635715979087561023695),(1000,1630365194696540219),(1001,837769598330101899),(1002,1504246261309063238),(1003,1504264403250921542),(1004,14832836817),(1005,113813011112078),(1006,166029074620433),(1007,66526762164256),(1008,2629919),(1009,136354877718617),(1010,6308495389),(1011,136355548889177),(1012,10551947470165694996502),(1013,1058459725644046478),(1014,3468240105030795051022),(1015,3449209),(1016,972895731106341011),(1017,3383599),(1018,26599578125296231761788953),(1019,8966135548799832473746),(1020,508958440845598752),(1021,3383390),(1022,70730204160228680669446282),(1023,544999332895195192),(1024,50033148035103),(1026,51682952740896),(1027,1585329197348552721),(1028,1080950781651853342),(1029,8744693534779314937998),(1030,544992735825428536),(1032,175929981108249),(1033,1058466873409683663),(1034,1040450275608486038),(1035,972895730972352647),(1036,1711431636048379937),(1037,119852807692343),(1038,8892366588004559020166),(1039,116562259992721),(1040,954876934080757899),(1041,3547423),(1042,129758144512043),(1043,1842027227269890082),(1044,166033168457770),(1045,11143175551487534530598),(1046,3506270),(1047,1080949679992578107),(1048,114363101986887),(1049,12987016786332369494033),(1050,8892141388778314014750),(1051,1837523629790265410),(1052,1288079525166702606),(1053,1094498968963571890),(1054,166033436925966),(1055,11142887365098558701582),(1056,1094477525801844870),(1057,1396182408629731366),(1058,21475319864),(1060,118211527385238),(1061,3468177054636011896846),(1062,1121528814205984944),(1063,32438411853850),(1064,86865244250142),(1065,3984920102270660771869),(1066,100066161795102),(1067,3514721),(1068,114363102445583),(1069,1040445877024596103),(1070,1094495670428688586),(1071,118207567044691),(1072,3121473),(1073,73450582456316567458594962),(1074,707150362641645626),(1075,3383643),(1076,2892123),(1077,1058466873409659027),(1078,522479686363365468),(1079,1040449725382910154),(1080,1058466322848464911),(1081,3481903),(1082,1121528812326559913),(1083,1396217593001721878),(1084,1058466322915647623),(1085,1294369),(1086,986402681496150155),(1087,16616688737389691836617105506075492358),(1088,14362820694),(1089,483360),(1090,3449175),(1091,8486484121853924925523),(1092,1117024663345430617),(1093,56631157514254),(1094,3547439),(1095,1117010367546597430),(1096,2892119),(1097,3416445),(1098,990912328639144093),(1099,986407080079843475),(1100,1630362445917470779),(1101,1121530463808970936),(1102,1094504467595583658),(1103,3416411),(1104,968388282987126926),(1105,5050916749138848424991060429242575),(1106,1121529363693281496),(1107,8633787858466026315806),(1108,968391031765778567),(1109,1040455772025569414),(1110,132505111175335),(1111,423355959239426062),(1112,1085496716705767594),(1113,8855414550312466382990),(1114,3481969),(1115,133605831123122),(1116,131957301846188),(1117,114363101405199),(1118,1040445877024571527),(1119,1414189110826082330),(1120,1040449725315760270),(1121,8966135553199758000274),(1122,8634058125027579117706),(1123,117570471175457090184601610),(1124,1035947773277192231),(1125,72845418363038630533013646),(1126,986406529988247702),(1127,986406526230118547),(1128,1058470170803519626),(1129,113812742193233),(1130,117570471193476436697694214),(1131,14362001441),(1132,126447528501272),(1133,14942159955973921456143),(1134,264949393987766173110248816646),(1135,1040455773166624934),(1136,1116979576859156510),(1137,166030215585830),(1138,1360145915297710094),(1139,1117021357562339383),(1140,117653516001335),(1141,1058470171944542394),(1142,936862532081139847),(1143,483359),(1144,16643465271),(1145,936862535235256395),(1146,129206173704365),(1147,4243233078744483184682),(1148,711635265403674654),(1149,132505379938511),(1150,1612345298024710199),(1151,1094498968963309715),(1152,129207784136843),(1153,1058466322848465038),(1154,13208332681419566997559),(1155,1121528812259319953),(1156,16644489273),(1157,8670987639219748421766),(1158,74962330121229046781820984),(1159,119856431865872),(1160,131951865233469),(1161,15089981642829000548386),(1162,63140682836628136580608174587552268354),(1163,13651108582383788974135),(1164,30226576909058900492615714),(1165,990912328639144083),(1166,981886983952621703),(1167,111829881506892948957519927),(1168,1103514963975757970),(1169,2028466291749516082574179912728582),(1170,936862535504150543),(1171,128105185681579),(1172,13208386729564038815799),(1173,1058466323049865370),(1174,1711429987989159996),(1175,8486470663288824971398),(1176,1094495120404332698),(1177,202317723689040),(1178,114363102093451),(1179,86871888756769),(1180,1080992565912535083),(1181,708176662734945032895973285910),(1182,1085485721589465289),(1183,16107044897),(1184,120410617782426),(1185,9150670557827942711496),(1186,968389382498336903),(1188,121510196502728),(1190,136351924822074),(1191,72544220164500477556375686),(1192,9187577558973267247304),(1193,113260167405646),(1194,963886330949066886),(1195,12987016786332369551377),(1196,8634058125577939419334),(1197,1094498968963555482),(1198,1058466322915647686),(1200,819734300642762767),(1201,8670987648569691291786),(1202,1094498968359362743),(1203,73451099037210425460940954),(1204,544998783139381304),(1205,51683221241888),(1206,423388948615282714),(1207,981863889845346319),(1208,6107578442),(1209,2028466290842674116885172300431366),(1210,127007620407462),(1211,1099011915513651410),(1212,175925618802717),(1213,1117026312680562835),(1214,8966198612941531087050),(1215,1121528813870252208),(1216,708167595791243879977809338390),(1217,12482723873),(1218,1022435325195247754),(1219,1040449725517127830),(1220,190221619118106),(1221,262466865186225991416331493382),(1222,936862535235395729),(1224,6107627552),(1225,3407966),(1226,51682952347677),(1227,1058459725174284427),(1228,131955757547609),(1229,423369154989801494),(1230,981886979657121824),(1231,114363102478471),(1232,981886979657105440),(1233,932356186828890247),(1234,968389382498762887),(1235,1085496167017054313),(1236,1950088878576943126),(1237,8486466158589753508040),(1238,202317723697231),(1241,1121523315976364201),(1242,1121529913046130869),(1244,1040455772629557383),(1245,1121530463808970968),(1246,8671005660219488985293),(1249,1040450275608510671),(1250,1117026313418997970),(1252,8707921672962785788108),(1253,1121528814205984976),(1254,175925551693849),(1255,6308692000),(1257,9187564044875917402320),(1259,1080993118353596618),(1261,1080993118353457354),(1264,91819019985034),(1268,2068998919981883390543564107759622),(1269,8855495625552529318092),(1270,75264524642109967228846280),(1272,508963937866678304),(1275,931039717331005828323848421448),(1277,8929206035155875692742),(1278,1085494518957547718),(1281,8966203116541158547657),(1282,132506990485703),(1283,9150679564477508780242),(1288,4280068014049029750816),(1289,8966104026352293486731),(1290,127008761258150),(1291,1040450275608019079),(1292,8929215044004330766538),(1294,6308716576),(1296,12618523257621661278278),(1297,118761684885527),(1299,1414224295265525810),(1300,121510733349021),(1301,51683221176352),(1303,1044962122311057576),(1304,9187568552323835429075),(1305,1085496718383489169),(1307,1085496717980852429),(1309,136903762043084),(1310,968388282986668167),(1311,1121523315976560841),(1312,8560329705974532849870),(1314,9187568552323835470040),(1315,1121528812863561843),(1317,990912328638898323),(1318,21475319840),(1319,522480785271013458),(1320,1612416766616059942),(1321,108208048433055081739894822),(1322,1121529912375042229),(1325,129758144053347),(1331,120410617757789),(1332,819742003734659211),(1334,1044962122311327951),(1335,8486479672687237652682),(1336,1058466323519676623),(1338,8929215044004330725581),(1342,134704336044232),(1343,1103511116020621519),(1345,194071386488912),(1346,986399382491603098),(1348,936862535503929483),(1353,1612398074985767010),(1354,100066833784975),(1357,1121529913046376658),(1358,1121529913046393045),(1359,1094495119531794579),(1360,1085496168627699915),(1361,9187564043225576104141),(1362,1058460275534569670),(1363,9187564044874642219212),(1365,9187564043226314367183),(1367,990912328840200339),(1368,1044962121035997319),(1369,1089990971155439762),(1370,1040450275608486035),(1371,1044962120431968425),(1374,130306356682952),(1375,1067467474789310662),(1376,123616354679158742481960994),(1378,5903674262249538740366),(1379,8966090515553747280019),(1382,8892375600151817486536),(1383,116009685147786),(1384,972895730904776839),(1387,1094503917571096746),(1388,579421832554398342737652990090),(1390,977397131509285006),(1392,968387729405624455),(1393,122407096840658888262115334),(1394,819754099772031030),(1397,1094503917571219669),(1399,1058460825156141226),(1400,120960977551507),(1401,28413151371729298268962848),(1402,1121529913046163637),(1404,1040448076048335047),(1407,28521611278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ea2afc3830b6d 0x11de23b8601854e 0x159450e82971031 0x1fec486894d0d36) (w 0x1542ff420d841a 0xf144bd844b088e 0x8344b589a108a2 0x151a106c2a308ee)) (q (w 0x119412a847787d6 0x21ec10644658d22 0x11f450e420d854e 0x1fec2fd869b0aa2) (w 0x1ba436c86e1052e 0x1094210894d0fce 0x1a9a106c2a3041a 0x15464b58837104e))) (q (q (w 0x153415682970ef9 0x40c54245ff8aca 0x178e2f185208d23 0x2202343c0790d0d) (w 0x1f9e2068415080e 0x1b5a401c0a70db5 0x1cea407c0b51276 0x2d436b894d0fd2)) (q (w 0x2d42e286d68e77 0x54c0ac86d49033 0x24360a68610908f 0x24ee1518a1d0efd) (w 0x217c21c4947841a 0x217e416863b12d6 0x251c0a682a70e55 0x15c544420d841a)))) (q (q (q (w 0x9c4260855080af 0x1fbc2a689690ace 0x10544c845518d5a 0x33c39d49479102) (w 0xe0c22a8a2a8e77 0x1af616282c70d7a 0x5940b382850e61 0x1a9c48982b09297)) (q (w 0x17ec4b883190c26 0x1cc43bc83198ff6 0xc62489c7750eda 0xad407987210e22) (w 0xc6622a897110be 0xc6442f80f30e49 0x1f9c1d4891308aa 0x109420e84210e76))) (q (q (w 0x20b42d182a71322 0xac218cc2a3128e 0x115451589150aca 0x10743fd869b0bf6) (w 0x1db44c8841d8842 0x83427185190eea 0xa9c390841c8843 0xea40798971056a)) (q (w 0x168c39d87e710be 0x8342718519105a 0x1054440842508aa 0xa8c18c84211322) (w 0x5ec0b785108633 0xc644ce441d82e2 0x153450843198546 0x20442c087fe8843))))) (q (q (q (q (w 0x1fec2fd896b04e6 0x160450e86de8b03 0x29343bb45818546 0x123c50e87789023) (w 0x28743be485f8a6a 0x244c42f88109227 0x1a0c3fd85fb0bfe 0xa5c4a6485f8d5a)) (q (w 0xea422584510d26 0x1b6a42fc91310be 0x225c212844f066e 0x244e20684151102) (w 0x1a6c2fd85ff0b09 0x13d422684fd08a2 0x287439945ff8ff6 0x251c19b85fe928f))) (q (q (w 0x1054440889710be 0xa8c24c8581081a 0x22b40ce45818632 0x123c2b18a4e8bff) (w 0x1f8c37886ed0e72 0x194c41685a3129a 0x20422b1c4250d5a 0x1dba39cc881059a)) (q (w 0xccc4a347e3943a 0x18cc1fa87390fc6 0x10543fd882d0bf6 0xf2c1e282a31102) (w 0x1604225844d0752 0x11844e247e38632 0x244c067880f092e 0x168c44083c5080e)))) (q (q (q (w 0x20b42068415084a 0xc642c082a312d6 0xde22c0c7e308a2 0x1cec44047e391f6) (w 0x203e20a84250fce 0x1e143d785510f69 0x1fec34689910946 0xf4435e899c8947)) (q (w 0x168c251880f015e 0x834151894b105a 0x1a4a251c58101c6 0x19bc31e829f08be) (w 0x1546082810b021a 0x19ac0e289950e15 0x40c31ec5eb052e 0x3fc31e466f81c6))) (q (q (w 0x1544071866f128e 0x1f9c1d485628c7b 0x220421280e31032 0x158e0848103082a) (w 0x184412c82970e95 0x200c0b7816b0e66 0x220444b8563054e 0x18f42068415084a)) (q (w 0x5ae2c084a30aa2 0x251c07f8a1d0bd5 0x1112251c4991202 0x200c44b87e702da) (w 0x103420a84251102 0xa8c18c89010946 0x5ae24c858102d6 0x111612d85ff04b1)))))) (q (q (q (q (q (w 0x128e02a804d0b21 0x154644084151341 0x158e05680af0a91 0x26822a8c2a30aa1) (w 0x24d41f645eb8546 0x10241538111103a 0x208c407873b0776 0x15442c0820d0b1a)) (q (w 0x109420682a302d6 0x5ac2c085630bd6 0x19bc4a34111892e 0x4441518881082a) (w 0x40c28943ed8b02 0x20ec153896502de 0x4442b183ed078a 0x4462c0816b092e))) (q (q (w 0x20143ff83830889 0x111c39c8a2087db 0x2214302845112a6 0x1054356858d12d6) (w 0x111a222c6211102 0x143422283c508ca 0x134029810309f2 0x1604151841d00aa)) (q (w 0xc640b58111041a 0x1f9c2a583ec8223 0x29c057810b0a8e 0x16041068111015a) (w 0x1ad2053c31902d6 0x29a088c15b02b2 0xe8434340a78c02 0x8361d0837e82d7)))) (q (q (q (w 0xa9c395814d1275 0xe8443e4319814e 0xcc42fb895c87db 0x22a41e88944883b) (w 0x6e412c4445800e 0x119646f8541096a 0xdfa13fc29704fd 0x4342f4451380a2)) (q (w 0x41c55745518016 0xb1c1a88a188b03 0x19440b888de8bd3 0x12d22f5c2e3156a) (w 0x1542024c30b0092 0x854336430b8666 0x22b4011819a8aa3 0x8e26784b50626))) (q (q (w 0x253a189c2051085 0x1d5a0bcc17102f2 0x133e3b286fb117e 0x85a2ffc4cd1481) (w 0x1be426684b30356 0xc061808404842f 0x1bb21abc35709e9 0x51c377463d838a)) (q (w 0xa642fa46518e4e 0x25aa074c01301d2 0x17740fc45f58026 0x1d0a2eec013031e) (w 0x136413b466d86aa 0x16f42f8831c84ef 0x19be3d18726863b 0x1c9a35ac0131455))))) (q (q (q (q (w 0x4c3fd46bd828e 0x1ce602e81b48e17 0x24fa39dc9090561 0x4c35343898712) (w 0x1634302873a8d4f 0x1c5c3d680e68e87 0xaba073c7730dfa 0x4c4c9474b90c2)) (q (w 0x1b340c786be8f47 0x1ed63f887a88f5b 0x1aa223bc3df08ed 0x222a3f3c1fb03fa) (w 0x1d2c49647f18026 0x1d0e00987428e97 0x1fee3e1818f0ecd 0x25b23efc0130fbd))) (q (q (w 0x4c34748038026 0x49600981248d1f 0xfd2094c0130251 0x4c24443f58026) (w 0x121600984848913 0x4aa093c013024d 0x4c419412b8026 0x10ee009843a901f)) (q (w 0x10da21cc0130871 0x4c24344378026 0x120e0098482890f 0xfea1fcc01307f1) (w 0x4c1fb43fb8026 0x10f6009843c87ef 0xdc21b7c01306dd 0x4c45743718026)))) (q (q (q (w 0x170600985c09023 0x1f923f6c0130fd9 0x4c2d347e58026 0x206600989568b4f) (w 0x266a40ec01312d1 0x4c3ff48338026 0x1636009858c8fff 0x20b2356c0130d59)) (q (w 0x4c357482d8026 0xa1600982848d5f 0x214a2e2c0130b89 0x4c40248438026) (w 0x19a60098668900b 0x293a052c0130149 0x4c04648538026 0xa560098294811b))) (q (q (w 0x1aca355c0130d55 0x4c34946b38026 0x8be009822e8d27 0x19da331c0130cc5) (w 0x4c47b46778026 0x656009819490bf 0x19aa229c01308a5 0x4c0a1466b8026)) (q (w 0x10ce00984328287 0x1912425c0131095 0x4c43646458026 0x21b6009898090c3) (w 0x2652406c0131019 0x4c292487d8026 0x11c600984708a4b 0x10822f1c0130bc5))))))) (q (q (q (q (q (q (w 0x4c05344218026 0x222e00989ce814f 0x19323fcc0130ff1 0x4c579464d8026) (w 0x4e0098318912f 0x1c5218cc63307f1 0x3a216ec2dd0aa2 0x23d429340e988b2)) (q (w 0x16fc1fd45518a1e 0x22be192886e8b7f 0x1e445fca3b0bd5 0x23d6460886f0736) (w 0x108e20f84230c25 0x49a47bc6030911 0x1e41bf49138fc2 0xef606483bc925b))) (q (q (w 0x19c424383490a3d 0x2b4249dc38f0c7e 0xa8c3b4494781a2 0x15dc26b8a7c8ed3) (w 0x39409344d78af6 0x1400580d481cb 0x25360ac86f09297 0x18224a7c63f0911)) (q (w 0x7ca1ebc3d7013e 0x68443f46098342 0x7d404b8043003a 0x2234094812703ee) (w 0x261a43fc2291046 0x7ac4bf4953878e 0x23dc15841eb9396 0x15be0d3856e91ef)))) (q (q (q (w 0xaba0c9c6090325 0x182630282b110fe 0x5d412e82910555 0x6340df81c30b32) (w 0x22340fb81f5030e 0x215c241418d8c0a 0x16320dfc415105a 0x224c3d142ab9046)) (q (w 0x17407c811690ff 0xde187803692af 0xaba187c1c50509 0xc0c4ae495f853e) (w 0x19fc29d43038612 0xebc401467f8c7e 0x25a62df812a92cb 0x1f2a4b5c3af0879))) (q (q (w 0x18e421e496d891e 0xb244e589bc8c73 0x15ea191c32311f6 0x51423a487590ea) (w 0x25fe033812692f7 0x1f143bb87f10ead 0xd3e1a7899e8f8b 0x222a4c0c70b0c7d)) (q (w 0xd344e4498f82aa 0x22d4357499389ea 0x265631983fa916b 0x149a29cc5390f45) (w 0x1154242499b8742 0x26863f08124933b 0x1aba057c0af02f5 0x23a444549af8cce))))) (q (q (q (q (w 0x2be23aec75d11ae 0x207c1be837f064a 0x23a61ca848691af 0x20124d8c6251059) (w 0x28a413349b78706 0x26f643f858a84cf 0x113c4ba83cb13c1 0xfac40f49bf8bee)) (q (w 0x41c05680850a8e 0x26fc22088ab02e2 0x151a4e0c3790702 0xb2408783eb0512) (w 0x20c01489751452 0xe044df84411382 0x1aba144c37906aa 0x25d40c281f710e6))) (q (q (w 0xde4144804d0bee 0x184a144c38100c6 0x87a220c40f0826 0x1ad24dfc3c7078a) (w 0xc6441649c188be 0x26f24e2c2cd0633 0x64425649bd852e 0x123c3e144918922)) (q (w 0x324068864a938f 0x4fe09f87e49393 0x1bf2276c9af09d9 0xb7e37a870505be) (w 0xa12382c9a90b19 0xc241d349a98412 0xae42738788874f 0x143419149af856a)))) (q (q (q (w 0x1634446883c8647 0x25364a68882907b 0x11ea4e7c2ab024d 0x244c157447b85b2) (w 0x132619884c89227 0x1f6a1b6c34d06d9 0x2dc3f649d18662 0xe0c45e49d584c6)) (q (w 0x2776039837093b3 0x10624efc0670b81 0xfda4f0c0c50b7e 0x1ab444285f50a7e) (w 0x278e1a68aee8a7f 0xf42006c1590019 0x244415743d187c2 0x2acc1e885769223))) (q (q (w 0x2796039872287a3 0x237c46083350935 0x15be17d856e93cf 0x9d613a85591135) (w 0xdfa251c0050945 0xb7a1a6c381069a 0x17c444f82810532 0xa0635886b30b7a)) (q (w 0xb8c1e480c90815 0x156620a848485bf 0x17a22dec15d12ad 0x5144ea45e986b6) (w 0x10ce0a384328d63 0x261a1ebc2b707ad 0x1584053446588ca 0x11961718464814f)))))) (q (q (q (q (q (w 0x1062359c0671225 0x1c5207ac0f5007a 0x207c51e489f91f2 0x1f6c55e837c91f3) (w 0x21fe43f85889227 0x255e02680510bed 0x1ad24eac3dd09ad 0xc7441c49ef8ce6)) (q (w 0x249c291431d852e 0x9e428689930a4e 0x1b9c05b875e9073 0x1b7c139877e924f) (w 0x1ffe13487fe8eff 0x137638f84dd0e2d 0xc763d9831d0ef5 0x15223e9c7d303a5))) (q (q (w 0x1caa10dc3c90436 0x1cc3cc489f913e 0xa7c37e49938e4e 0xb341fa49f3852e) (w 0x1134141844e93eb 0x1ab432984ac8507 0x13d40f384fa93f3 0x1a46199869093ff)) (q (w 0xfda500c2a70495 0x1f645664a098366 0xe242414a0b87ca 0xcdc5094389890a) (w 0x224644883f4941b 0x283e36b82730e55 0x24f2067c0cf0dad 0x144e16b88fb0a26)))) (q (q (q (w 0xf2416f84970a91 0x1ec42ec42df8432 0x18c0d186b9038a 0xa8c16f871713e6) (w 0x282c52242df8e4a 0x152c43f43c9899a 0x21fe0e2866a8f63 0x88405680a3022d)) (q (w 0x1b440a486088443 0x282e3a687bd0f16 0x1caa4bdc97b0ddd 0x1442f546278c4e) (w 0x205e40b886f06fe 0x97413088e30b2d 0x70c03685dc91c7 0x30606082069423))) (q (q (w 0x81e1a0834709cd 0x6860d381a10951 0x15da191c2c70645 0xefc5388547045a) (w 0xe7447d85f70aae 0xaac072422d8662 0xbfc327852081cb 0x197441c42ff85fa)) (q (w 0xac442289828683 0x17ec11d8844868f 0x7143858663032a 0x8ec0ca464f852e) (w 0x1c2c2fd88450cd2 0x54e0a986d49073 0x284e3bc848f0eed 0x20123d0c7a10ec9))))) (q (q (q (q (w 0x7144144a19882a 0x29c418182c89437 0x14561e285148607 0x1be2095c2ab0255) (w 0x6ae019884d0356 0x1c9a155c9091039 0xb2237cc6d10292 0x46a186caeb061a)) (q (w 0x2c02e80b30466 0x43c51488128237 0x8ce1628545077e 0x1482426c4b91525) (w 0x19c30448b5916a 0x287e14f8708943b 0x288636880670e4d 0x1632512c32711a1))) (q (q (w 0xd541a74a2b943a 0xfe405c8242869f 0x1f4516c37f0596 0x201440783830d82) (w 0x22043bd86df0ee2 0xa8c41688570c66 0x1334558480f9106 0x28e612d888a946b)) (q (w 0x28b2520c63307ed 0x201423783830c66 0x178e4ec85e288df 0x1c5c094806308dd) (w 0x220436f87710e6a 0x12e42f1446f8546 0x155c2a345e39562 0x9541a682c9077e)))) (q (q (q (w 0x2ac426982e7004e 0x1c9c3fa86ee84ab 0x112c07185e30feb 0x15dc20687d910f6) (w 0xefc2ab85470492 0xd3444083830592 0xa9c2698189117a 0x28d415182e71562)) (q (w 0x220c36045e384aa 0x24e442746458c8a 0x112c07186450ef6 0x15dc20683e510f6) (w 0xefc2ab85470492 0x1fd2124c2a30592 0x96412d89f11332 0xe0c071854110f6))) (q (q (w 0xc944cf844d088e 0x14544408249069e 0x26e412a85e300fa 0x1b1c25c8a3509a6) (w 0xa8c15382e70332 0x2e43f642499562 0x1c9c37786f904b6 0x248418188b50aee)) (q (w 0x12e4003888114ea 0x28d44ae838300c6 0x43c514881300fa 0xb9c4818083083a) (w 0x126c55884d30546 0x88212ac9b90492 0xd6412c81d30302 0xb240dc815f13c6)))))))) (q (q (q (q (q (q (q (w 0x204c12a83b9142e 0x20c013810f1452 0x1074151895d00fa 0x14124849b1206) (w 0x134c4dc82e70332 0x1112087cab1146a 0x144c28a1708ca 0x11ba0ccc9b90332)) (q (w 0x16342d18605149a 0x6e6153887b105a 0x43e51a810f0332 0xb7a0ccc02711d9) (w 0x8043cd80e70502 0x24740598259022e 0x148c15189b50ae2 0xd4c3008ab3092e))) (q (q (w 0xc541928aa506a2 0x18c041802902be 0x28ec21483a91292 0x22a45708a3d133e) (w 0x251c06882e5128a 0xa608780070372 0xa41cc8a3b128d 0x201444187708167)) (q (w 0xe0c05982a30c02 0x191418e40298052 0x73c03185750972 0xf1420682591166) (w 0x6144b781f68167 0x16342fa80b3111a 0xa8c15383c51012 0x1034068894505ca)))) (q (q (q (w 0x2ce014880f128e 0x2cc22283250591 0x3444548383133e 0xa440789470852) (w 0x203c4a3840d100a 0x203a059ca390052 0x34457040298052 0x1804059807d0052)) (q (w 0x1f606889448053 0x15e19a805709f1 0x13420e83090091 0xcc446082e310de) (w 0xf8419487e28093 0x2782059c40509ae 0x1c9a068c2cb00c6 0x1dc09c40e78b42))) (q (q (w 0x1964019410f81f2 0xb457040098012 0xce46f80cb152a 0x74a0dcc34d0591) (w 0xe6445883270aa2 0x88626c8874839f 0x43a124c30105d9 0xb8c0dc410f82ba)) (q (w 0x6e6434843682bb 0x9564e183bb02b9 0x16a2140c5cd11d1 0x2dc32642df8b26) (w 0x1df404687688603 0x222a046c6f1129a 0xd2c045426f84de 0x1ad440280e10846))))) (q (q (q (q (w 0x23da045c82d0b66 0x3860ac8273084a 0x3b42e2809b0879 0x2622139c82d0c76) (w 0x10c43ea4309862a 0x6de0db8ab6863b 0x144a07ac0f50249 0x13d43764329858a)) (q (w 0xd3e17188168697 0x1f521a8c6c70119 0xd4e2098481062e 0x189416689c507f6) (w 0x14821acc82d0c66 0x1bcc26686ef001a 0xf9625a84b90ada 0x107623e83f10871))) (q (q (w 0x25cc03882cf06dd 0x1204207847d086e 0x25c20e44238826 0xb344fa842307f6) (w 0xc440388358883b 0x18ec20e848107e2 0xc4641686250c66 0xc5a18ec31d0905)) (q (w 0xd9c1b8831b0922 0xe1423f85c30b96 0x215c32a831d070e 0xebc41686af0c76) (w 0x20b431282cd0756 0xc5e37486e10db2 0x11fc3fb83b50119 0x12b418e848d070e)))) (q (q (q (w 0x38c205818f0596 0xa9c15281390dba 0x1b6400380cd00f6 0xd661d4813b0dd2) (w 0x91c47180a10b1d 0x2d40c78a11048a 0xa9c49789830dba 0x1ba437086d9054a)) (q (w 0x223425283630752 0xd6443d858d0bda 0x18ec31283170dca 0x1abc32a882d10ae) (w 0x7da18bc11110f6 0x223418b80710322 0x4dc39c43178b1a 0x101c20282490d3e))) (q (q (w 0xc5c20683110dca 0x54c37486d9094a 0xea409d811110f6 0xa4c0ee424986c6) (w 0x6543358285030e 0x10d40388059037a 0x18943ea836f062a 0x6d41c18039105a)) (q (w 0x260c37486e10596 0x4ec15386dd054a 0x17443d807701f2 0x46a0c3c1530222) (w 0x3e607c85bd07d2 0x23c04981b7006d 0x61c20280f90fb2 0xea4002807700ba)))))) (q (q (q (q (q (w 0x4440a982490dd6 0x163201bc87b0276 0x1254468408f831a 0xdc418a831b0dda) (w 0x23a049c82d0c4a 0x25407b813900c6 0x1a7c20582e90db6 0xa9c4c186dd006e)) (q (w 0x1ba437086d9054a 0xea409d887b02a6 0x43a01bc2490dd6 0x248c18e408f86ba) (w 0x24c038806d06a6 0xebc04686e90db2 0x20b4312870b0c7e 0x238c46a819480db))) (q (q (w 0xfcc1f28185048a 0x260c03682cb059e 0x1ba437086d9054a 0x92437583b106c6) (w 0x19c42c685ed111a 0x1b9436e870b0d1a 0x21ec0a98037011e 0x82429c40378222)) (q (w 0x13e40de883880db 0x26f418a86ed09fa 0x260c22a897109e2 0xa9c36e8037054a) (w 0x1840da403790f6 0x1baa038c39b069a 0x24e16582e311fa 0x101434f87d901f1)))) (q (q (q (w 0x1234049840b131a 0xa9c36e83bb03ae 0xb5c4c640f9854a 0x1b6a087c81f0592) (w 0x6d402e869f158a 0x46e03f898d147a 0x1bac24c848f0695 0x234171809306e6)) (q (w 0x20a441286ec8127 0x61e53686eb1436 0x126419a869f0311 0x24c1c081870936) (w 0x22d428f84b909fa 0x46c1c183a10dde 0x223436e810f01f2 0x195438586710b1a))) (q (q (w 0x1fc03882a70d5e 0xe843e886ee8127 0x1254376833d06fa 0x70c03a40f9891a) (w 0x12b416881f30fe2 0x3e4375818f0182 0x1b64246891f011a 0x1b8c03f842f0dc2)) (q (w 0x19542c685ed111a 0x1ab434186af0cce 0xe0c405851680eb 0x1bb427b84fd0a3e) (w 0x14640f98a1b037a 0x63c43d807f0276 0x11544de40c18dba 0x74c19e84f709fa))))) (q (q (q (q (w 0x10bc1d088cb06fa 0x12041fc40f980e2 0x13f409c851f016a 0x1b6c02f840101ee) (w 0x216c16581b5067a 0x1fc038898d06fa 0x18f202fc13b10f6 0x6141b981f309ea)) (q (w 0x12e427e84b30962 0x17c1c188b50a3e 0x3e437780c10dd6 0x24c372808f00ea) (w 0x534152898300e2 0x223403f86dd02b6 0x18cc38586710b1a 0xa9c01b86e3105a))) (q (q (w 0x4ec088887b02a6 0x151434e4037885e 0xb24514858080bf 0x26340cc83050db6) (w 0x17c37783a10a46 0x1abc33384eb09fa 0x1c44c181c5062a 0x4e415286ed0306)) (q (w 0x1b9c07d807f0a8a 0x54c153808f006e 0x17e09d811110f6 0xb2c16683e50dd5) (w 0x1b8c1d48acf07f6 0x23c44224071816a 0x26f41d284fd065a 0x1c422584511452)))) (q (q (q (w 0x1814338868d0c66 0x3ec2c6870b105a 0x1c643d82a70dba 0x1ec36d80950319) (w 0x1634038813900c6 0x3ec37486e10db2 0x4ec43d82a70dba 0x1354178842a80e3)) (q (w 0x1b8436c855708b6 0xea4036808c80eb 0x152c228844b00ea 0x8dc2bd85750712) (w 0x96c484826104ba 0x19c425c89ad068e 0x1c2c45a86050c7e 0x3437786dd0b1a))) (q (q (w 0xa944c180710dde 0x23c01b86e701f6 0x21ec0a982a70dca 0x3602f86e30222) (w 0x4e41e3807b0db5 0x19a202fc69f119a 0x2340de806d8412 0x1c6506833700b2)) (q (w 0x174038864f0dd9 0xa944c1805f00ee 0xdc37380fb001a 0x21ec0a982a70dba) (w 0x232006c13b0222 0x2ec3b340379076 0xb2c479405f8dde 0x1d62a4808c80e3))))))) (q (q (q (q (q (q (w 0x1d203bc13d0dbd 0x1ee1d4848d0a66 0x1dec41786950d4d 0x24e03989ce811f) (w 0x39a060c15b0021 0x1b5c35c871702aa 0x3de2f787c881cf 0x3e6503855b12ed)) (q (w 0x3ee1998a290891 0x26a410481f10e09 0x4e644e808c8237 0x23209ec3c50119) (w 0x125404641538a8e 0x61e420808c82ab 0x2320c6c52d0935 0x14b410f41b58a7a))) (q (q (w 0x70e1dd808c836f 0x2320e9c3bf0119 0x14b41e741dd8786 0x8de29683d2843f) (w 0x232124c3cb0119 0x86404642858aae 0xb3629686988433 0x2482167c9310119)) (q (w 0x14b424c42d18a5a 0xc164ad808c85d3 0x232188c52d13f5 0x1d5404643179406) (w 0xc7645b808c8637 0x2912196ca9d0119 0x93c04643378a5a 0xd1e52a808c849f)))) (q (q (q (w 0x2321a5ca9f0119 0x14b42344353958e 0xd9e431808c86b3 0x2321b7c97d0119) (w 0x14b4452437195ea 0xe26288808c870b 0x2320ebc1d70119 0x26d4046439b8ea2)) (q (w 0xeae461808c874b 0x6ba1d8cad70119 0x14b43e641af8a5a 0xeee4b3808c876b) (w 0x17a21dfc8ff0119 0x14b418543c38a5a 0xf162b1808c8617 0x28c21e5c85d0119))) (q (q (w 0x14b42ae43cf8a5a 0xf96381808c87a7 0x232144c2890119 0x14b41e8427584ea) (w 0xfa629689e687a3 0xa0a1f8ca9b0119 0x8b404642838a5a 0x86e10d808c845b)) (q (w 0x2321e4c52d0791 0x954046430d861a 0x8ce119808c84ab 0x2321f9c5150119) (w 0x3e4046440b88ee 0x2c00388be811b 0x107613186de81f3 0x108e357848f09d1))))) (q (q (q (q (w 0x9d613a84970749 0x1472212c4bb0a85 0x234a218c51f0ade 0x24a43ab443580c6) (w 0x20ca21cc7790eee 0x1bbc3b382630412 0x111e104830e888b 0x1bec36e814f10f9)) (q (w 0x1034155414f881a 0x1fe43ad42ab8ed6 0x119644286ac8893 0x56436e438d871a) (w 0x11be031881088d3 0x1ad223bc0e3139d 0x15f435a447d88aa 0xe4c2b2822a88ff))) (q (q (w 0x1a6c35a86ab0bea 0x69c48c44818e16 0x1474240851f05f6 0x19c4353888b1276) (w 0x56400644818e16 0x120e50289fc82b3 0x121a248c0670fe1 0x52c00844958c7e)) (q (w 0x46e08d812a8933 0xe6a24dc2a708d1 0xd9c01b83c50152 0x11ac20f891486cf) (w 0x18fc34d8487090a 0x2bc439743c58e16 0xb0c20fc99f0d22 0x11ae192814f08c6)))) (q (q (q (w 0x118c1928399083d 0x159a20fc14f0586 0x28ec3b5868b134e 0x118e35687ef081a) (w 0x1ca42be85cf1129 0x29bc18a885f09ce 0x1144341866508c6 0x1e842fa86ad0f46)) (q (w 0x53c20684690ec6 0x118e20f83030eca 0x1722258c65f13ed 0x20141a2845b0fde) (w 0x1dac34585f50d5a 0x1d643b084a5042e 0x6343b3840d08d2 0x12cc4db84628967))) (q (q (w 0x11a43b3841f0606 0x11a44db441f881a 0x292c3974463881a 0xe5435f846310b6) (w 0xb241ee80fb100a 0x10342fa8451029e 0x72418f446388d2 0x1d8c3d0842309ce)) (q (w 0xf7444a875708c6 0x13fc217814f0592 0x199422883030eca 0xe4c2e1861b0f46) (w 0x20142fa834508b6 0x1d841b1840d08d2 0x11c27341c98eb2 0x1d943b187a10846)))))) (q (q (q (q (q (w 0x170c3b3861b09fe 0xb141788a3f154e 0x1d943ad87590ec2 0x72420f4047831a) (w 0xd143ad8303008e 0x116c3d18665100a 0x10344c8875f0bea 0x9bc48c404788d2)) (q (w 0x1d643968761055e 0xe1c38585fb08d2 0x11a440285f5008e 0x12c2023c6dd081a) (w 0x1d643b0845d0d16 0x11c15541c98ed6 0x11c2358448808f 0x20141c189910ebe))) (q (q (w 0x1e82224c40d08d2 0x11c246865d0966 0x11a420689910ebe 0x1d8a231c4490ece) (w 0x15843b284b3076e 0x1ab434186530556 0x197c23187a30cca 0xe1c160862b08ba)) (q (w 0x1d7c224841f0eb6 0x116c3b088051322 0xcfc234840d0bea 0xd82155c759008e) (w 0x184155832b0a1a 0x107c3ad838b0d7e 0x11441c184490ece 0x26442fa88050ebe)))) (q (q (q (w 0x11c0a78469081a 0x18634186ac808f 0x14e20a7c2650559 0x206c12242ab875e) (w 0x17fc52342ad8ebe 0x13fc21142c193da 0xcfe0ed81ca8657 0xd8612580791219)) (q (w 0x9ac0458ac10859 0x1634353826f1012 0x18c1dc87e3131e 0x14438887190e42) (w 0xf42045c6b902b6 0xe1e35c898f04b6 0x70c3f1880909b9 0x33c04583870546))) (q (q (w 0x56c30880510806 0x2ac053872b0d72 0x2ac01380d5004e 0x29e01384e08117) (w 0x12412883b50aed 0xe0c06780e10e56 0xffc308805110de 0x2ac0458027014e)) (q (w 0x1c9c25c84428093 0x237c5558a6d030a 0xe1c024818c870f 0xe0c06780e10e56) (w 0x29c308805110de 0x18c055808b004e 0x4f415184dc8093 0x29c43783830092))))) (q (q (q (q (w 0x14435c815b0116 0x12605580270c22 0x14630880290c4d 0x252c028846507ed) (w 0x1c7405583a9016a 0x254412983e880a3 0x222a053c0790117 0x12404540cf941e)) (q (w 0xf8443d80cf014e 0x251c30882c50386 0x22e02883ff0156 0x115c053c1b9090d) (w 0x1541c181170dea 0xe041bf83150096 0x100c1d4804902be 0x2ac1ff89470c22))) (q (q (w 0x1c7c1ef83e310f6 0x24b2067c0510772 0x184420180cf0742 0x2ac02883ff128e) (w 0x207c496408b8116 0xca441087e2819f 0x33c40480e681c3 0x38419a87250546)) (q (w 0xffc4a386110116 0x33e02884030156 0x100c06780490701 0x207c1bd404980a2) (w 0x33c02480e780f2 0x251c20186110116 0x126055805107fe 0x12405a887b08dd)))) (q (q (q (w 0x3cc31c40518702 0x1b24360886d0117 0xc5400883330546 0x33e03388108023) (w 0x952008c3a90022 0x420afc3e912ea 0xffc4a380510496 0x4605a80ab0092)) (q (w 0x4a045c08b0fd1 0x70c12b83d102be 0x251c055837f103e 0x4403c825107fe) (w 0x2042009c0510666 0xee440f81b990b2 0xa8c399808b0e82 0x4400986db028a))) (q (q (w 0xffc4a38051062a 0x12405583a9016a 0x1ab44428a088023 0x35401482a31102) (w 0x4405583a9016a 0x25d40e982c88023 0x240c0cc834d031a 0x45a009c027096e)) (q (w 0x20b2024c04b00aa 0x100c31a404b932a 0x1b3a008c0ab0022 0x14635f86cd1252) (w 0x1c44393866f0901 0x1ad202ac7210e32 0x1ef4353874f1232 0x163430286770ece))))))))) (q (q (q (q (q (q (q (q (w 0x35651088108117 0x29a08bc90f090d 0x6641c08383062a 0x35a053c027005e) (w 0x23e406940d78022 0x35c0e180110156 0x23240a589de84a3 0x29a129c71f0d92)) (q (w 0x2d4129825788aa 0xd4412883a90496 0x440698403005a 0x1ad2128c0d70156) (w 0x19cc053425388a2 0x19c3f640a78e3e 0x95c3af86c91036 0x2d4069824b014e))) (q (q (w 0x95e05580110752 0x16342f688c90559 0x28f41c180b51002 0x4406980a704ae) (w 0xca61d480d70156 0x146a1c3c3831001 0x1c2c429867108fe 0x123425c83870f66)) (q (w 0x29c19488df096a 0xe0c56782510752 0x34c12b8a3d0742 0x35c20180ab0022) (w 0x100c12b899710f6 0x5f445c40a781ae 0xba427c89750336 0xcc4264804f12ae)))) (q (q (q (w 0x13ea128c95d1206 0x1f8c128816d02e2 0xee44818331004e 0x4405580a7027a) (w 0x4a2053c0d70806 0x18c0138611121a 0xe040b6c0ab016a 0x35c201882d0b46)) (q (w 0x1cac25c848a84a3 0x19e445a848f031e 0x1ae439388090e46 0x1b4a12bc7150e4a) (w 0x109425c885309be 0x12443678051091e 0x1460c786ad0ca6 0x1b44510814b0251))) (q (q (w 0x63c43b80508653 0x33a028c58d0bda 0x2042067c6cd0296 0x33c028846912c2) (w 0x168c12b80518652 0x32c385882d0ce2 0x1f8c128800501ce 0xffc00883a9016a)) (q (w 0x4f40c683b90806 0x142067c0a701ae 0x168c1ff83a9016a 0xccc56788df105a) (w 0x44053818d019e 0x11ba028c0d7027a 0x23ec0cc837f0932 0x100c05580b500a2))))) (q (q (q (q (w 0x35c06783330772 0x168c0b6837e80a3 0x100c028881f105a 0x35c06783330772) (w 0xb6c33784e680a3 0x1e8c01388a70cca 0x14439286110e46 0xccc1648acf11be)) (q (w 0x6340678315064a 0x35c055813d0772 0x9c4624051814e 0x14420180ab0c22) (w 0x4453480a701ae 0x2ac53440cf8156 0x268c069416d8022 0xc4416380ab067a))) (q (q (w 0x35c02883ff0806 0x2ac5348011014e 0x18c46242518022 0x23ec0cc42579022) (w 0x2d4125825685b7 0x33c05380510806 0x6e212bc0d702da 0x207c0678403016a)) (q (w 0x35c12881c304ae 0xdb401080d2819f 0x44055837b067a 0x29c0b680510806) (w 0x9440e18257103e 0x86067813b01ae 0x2ac010802706c1 0x227c4454021819e)))) (q (q (q (w 0x146316894e804f 0x142053c2a70041 0x6cc0cc83f70706 0xea405a875d01b2) (w 0x2752028c0a70156 0x20c01782db069a 0x29c01080ab01b2 0x2cc0ab872e819f)) (q (w 0x3341ff84030aee 0x222c12d8909019e 0x2ce05380210156 0x185c067c18f0bcd) (w 0x2d42f5869f0e5e 0x8406680a70156 0x25c415640d387fe 0x1baa06bc3a9016a))) (q (q (w 0x35e06b818f139a 0xea406b89710ebd 0x1c2c2fd86ad0b3e 0x15e439d40d7814e) (w 0x66c38581ad0bf6 0x32c0c681b504aa 0x29c06b834f02be 0x34c04083ff019a)) (q (w 0x34c19983350042 0x4c3fe40d3862a 0xbc0108083005a 0x2ac05380d906ba) (w 0x98c445401381a6 0x19dc3b286ed01af 0x1d3404587c882af 0xb2417881570f16)))))) (q (q (q (q (q (w 0x2542045c38303a6 0x22c10f82d1058a 0x20c1bf805115ba 0x2ac06c802f0042) (w 0xd7419e80b30026 0xf32009c0a701a6 0x142045c2c7064a 0xd4416283e112a2)) (q (w 0xcc456e8237079a 0x20c017808b0026 0x2cc06980d9005a 0x4e05380210156) (w 0xb6017840312a9 0x4dc1c0402f814e 0x4e0108013005e 0x1ccc35682090265))) (q (q (w 0x11a40c780b5054a 0x8405580a70026 0xc7440f80c0805f 0x2ac0b885f30026) (w 0xb41bf402f805e 0xbc01080a7026e 0xbe165804a805b 0x185c065875d1156)) (q (w 0x29c1d480b5005a 0x36a016c0ab02e2 0x1d74006882d0c66 0x841d4802d019a) (w 0x36053801308d2 0x43c4a483e30091 0xd340888847073e 0xd74201838106fe)))) (q (q (q (w 0x204009813b014e 0xd02006c021001a 0xff41014013946e 0x23a450e86488043) (w 0x1d243c4844d08a2 0x16a016c14b0f76 0x168c04381270226 0x16bc41680498b66)) (q (w 0x128428185010c26 0x14617f83d90a3e 0x7404b82df0029 0x4a4093808902c6) (w 0x208c2da814303ee 0x121c028867d111a 0x21a00ec9811032 0x1f7401d85df0b66))) (q (q (w 0xd201dc1c71096 0x6a406e80490b56 0x121c28f852103be 0x21c04481291032) (w 0x16cc2d188570ce2 0x12201ac5df0fe6 0x121c06e80150b56 0x168c42b81291032)) (q (w 0x70441685b30112 0xaec01a81f70fba 0xec00e82bd0002 0x8f4445400180c6) (w 0x761518758802b 0x277201ac6b10dc1 0x1263c0803b9362 0x1463c180c50a49))))) (q (q (q (q (w 0xae415a81c509d9 0x3440a405b8eda 0xa9438c40839386 0x16c31289dd010f) (w 0x1e0415a82b3105a 0x1b0c03380348113 0xd638c85230742 0x2a8c045ca3b0105)) (q (w 0x13f42668034812f 0x2243d18665135e 0x20c02840a789c6 0xd425c880d081a) (w 0x1c64053878d04ca 0x26bc27e882d0c66 0x138c04487a30cca 0x1b8201ac05b054a))) (q (q (w 0xae448b4051828e 0x28dc1864089856e 0x29c43f140a782aa 0x10f431785248167) (w 0x1e143c180f3018a 0xad405388eb0106 0x1e240aa827b056e 0xad41598049006a)) (q (w 0x18603080888093 0x50437f40498092 0xb643c18a2913c2 0xf7c47d87e310de) (w 0x1514495844d00c6 0x1e2415b82b30662 0xacc01d4089806a 0xb8c059403b856a)))) (q (q (q (w 0x25a2059c3310106 0x17e406282e710e2 0x434059810b0f06 0xec3c0808901c6) (w 0xd43c482b70566 0x12a024c0490eda 0x22615b82b3018a 0xad443d8455112d)) (q (w 0x1e0c041840d056e 0x1243c2811f0112 0x12401d87808093 0x1002024c0870077) (w 0xb2428680130302 0x1e240aa831703ae 0x1bfa043c049006a 0xc1408e878501d2))) (q (q (w 0x87405180ad0636 0x79400983890592 0x10040de818103c6 0xad409c84830356) (w 0x1243b681550472 0x22b2044c0350f12 0x136c17583e506e6 0xb8445583b109a2)) (q (w 0x5541c481970fa6 0x169a051c50f0a1a 0xc40e9878508aa 0x28c0bf808d145e) (w 0x14341868297049e 0xadc15a808909fa 0xd43c481550472 0x18404380490eda))))))) (q (q (q (q (q (q (w 0xc4152876c8063 0x1db2018c03b0e32 0x63c4fc403580c2 0xc43c382b90566) (w 0xae415988fc8063 0x1444e686e08077 0xa9438c870b0bf6 0x1abc31187d68093)) (q (w 0xc43c582b50566 0xd602480348063 0x1e12028c15511d5 0x1e1c0aa88eb12e2) (w 0xad435686530076 0xd40188781056e 0xc6024805b0f12 0x23bc38c401d803a))) (q (q (w 0x1db40188759054e 0x74c1f8401d803a 0x9dc1a386588063 0x28e412c40358aa2) (w 0x20c3ec886e8077 0x16e0ee83f08093 0x27ac198835710f1 0x21e301848480c3)) (q (w 0x51418087e10f55 0x2364f286a48113 0xb3a051ca3b0af5 0xe8451e40ad8662) (w 0x336142842a8183 0x1c06580c912a5 0x543b086088193 0x11e403981f702c6)))) (q (q (q (w 0x7435788730b1a 0x366152872681a7 0x36e3b387df0f9d 0x3763ae80b50311) (w 0x366377814501b1 0xf4076801b13d1 0x20442e2804b0826 0x3a600e83af071a)) (q (w 0x130425382f50acd 0x43e20a848881e7 0x1bba089c81f0d0d 0x1e41d340898112) (w 0x4761c08379080a 0x16ec08fc5fb1221 0x142a099c727024e 0xd0c02081df0b32))) (q (q (w 0x4542c5809b002e 0x224c09283e70876 0x17f42dd88670b72 0x45600e84590bf6) (w 0x3fc083810b011d 0x3fe06285c4811f 0x1a3a083c9c91199 0x10a43e78269028e)) (q (w 0xf12085c451081a 0x1e6419d84e30d7a 0xb24178810b06a6 0x1bbc0a9854b07d6) (w 0xe6c06380a90e4e 0x11444a087bd0016 0x74124808f0896 0x17c4cc853e8153))))) (q (q (q (q (w 0x1d9c05487a7011e 0xa5c3d840a9927e 0x1dec124821902a6 0x2a4047844b08a2) (w 0xa3c04440a98492 0x13cc3cc8727051a 0xa8c3b3892b054a 0x2a4003818700ea)) (q (w 0x2c0478249089e 0x204403188d68113 0x314393849701aa 0xa8c3b380f90f4e) (w 0x2504225815307d6 0x1d404484970676 0x2c05481870492 0x36c393808f000e))) (q (q (w 0x2a415280a90546 0x19842634075927e 0xc641b488048113 0x2e440889990153) (w 0x2e60a687a70dde 0x2042063c5f31199 0x194420c40d5818a 0x23c393818300c6)) (q (w 0x10d420c40f98b46 0x215c2d18651090e 0x47a085c4510e4e 0x246c51486950e16) (w 0x4de51f8888823f 0x31431983f9023e 0x6343d387670e4e 0x42a08fc0750662)))) (q (q (q (w 0x1e9c48d811f0596 0x4dc164411f8ece 0x47c1d483c106be 0x1d41928331031a) (w 0x1e9c3b387270c66 0x3e63b387a701f2 0x3e208fc383090d 0x56c36840f9854a)) (q (w 0xb644ae839f023e 0xa642d28a26823f 0x1c341e1868509f2 0x123454282c90a76) (w 0x1dec0058963023e 0xf041d4845100ea 0x13aa08fc08f087e 0x20f43e441378afe))) (q (q (w 0x60c031811f0273 0x1dec104808f087e 0x1c455413b80ea 0xddc03a892b031a) (w 0x1dea0a0c08f089e 0x12dc0c288e50546 0x113c03183770282 0x1abc439818d0f92)) (q (w 0x50603a808f1256 0x27cc13f852f0b11 0x50e3bd845108c2 0x50c164812d1429) (w 0x13b434d88730be2 0x24e438586af0f46 0x113c18a844b1282 0xa8c03a818d0f92)))))) (q (q (q (q (q (w 0x13b2096c08f1256 0x1f243e1848f1272 0x4b403a808f1256 0x23c22783150546) (w 0x50e514882e825b 0xdfc3e78383037d 0x5040a182d9147e 0x1dec047844b08a2)) (q (w 0x4da0a0c0c90f4e 0x4ec29c844d062a 0x18fc33381410752 0x198c064870b0d5e) (w 0x23c3e4818d1272 0x32603a877b0412 0xea408f848d0cfd 0xcc449589630092))) (q (q (w 0x23c00580c910d6 0x32603a877b0412 0x1c9c5108a0b0b19 0x3444ae411f854a) (w 0x22ec02540d18a8a 0x3641d480c51022 0xf0440f82a50e4e 0xa8c3b383c70f4e)) (q (w 0x24e40ca40d9823e 0x32417487fb12c6 0x36400582a70ece 0x4de510811f80ea) (w 0x4e42a2811f0109 0x1dec047800b000e 0xea08fc13701b2 0x1c9c0a68195030a)))) (q (q (q (w 0x24e405880ab054e 0x271c29d40ab81b2 0x2ac3b382090192 0xea43e487a30d02) (w 0x2ae03a80d90ef6 0x2a1434a86470265 0x18c03f82e905b2 0xcc42a2896312ba)) (q (w 0x36408f881f0156 0x1d4047800b0782 0x1d9a055c12d00ff 0x1d449c80ab00da) (w 0x1dec047807f1256 0xb2c152810a80db 0x3e43e187fb014a 0x1d9c48d87c90f4e))) (q (q (w 0x24ac416806d0546 0x2ae03a808f00fe 0xa3c15287ab0e4d 0x1bbc38585fb0ece) (w 0xa32058c06d0546 0x13b40de80b1018e 0x2ac06587c3091e 0x1b4151844f062a)) (q (w 0x1fc49587c9031a 0x1d4047800b000e 0x1fe04788cc80db 0x1fc3d384750ddd) (w 0x168c3938479016a 0xa940368799105a 0x25ec393407f927e 0x168c03f83c70f4e))))) (q (q (q (q (w 0xa940368799105a 0x2ae24787c880ff 0x1b439380b90f31 0x23c005810680db) (w 0x112a058c06d078e 0x9a43e782351452 0x8bc419870d04b6 0x168c39386ef016e)) (q (w 0x2c43b38209105a 0x1d403f877b011e 0x1b6153806d078e 0x2d402f88cf0f4d) (w 0x1dec047806d088a 0x28aa02fc07500fe 0x7446e406d803a 0x1fe00e859480eb))) (q (q (w 0x181a047c01d0b35 0x7430640b1803a 0x31e00e85c28173 0x164a064c01d0b1d) (w 0x7411540d9803a 0x41e00e8ae281f3 0x4d2085c01d09dd 0x7422e411f803a)) (q (w 0x4ce00e879e825b 0x236a09ac01d106d 0x744634137803a 0x4ee00e82108273) (w 0x11020a0c01d0c11 0x740014143803a 0x3d600e80f48007 0x1b200ec01d1231)))) (q (q (q (w 0x1a9a0a2c7bd0e9a 0x40c350814793e6 0x1b20a5c2a3054e 0x55e35b87070dee) (w 0x1b043ba873100d9 0x3960ab80e502b7 0x39438b82950de9 0x220c38b40e58d42)) (q (w 0x49c13e82ae82af 0x16342d18605111a 0x55c0ad815f905a 0x60c03183610546) (w 0xa9c005800507da 0x7840ea415b8666 0x17418380590122 0x1e440f811301ce))) (q (q (w 0xccc0c140598666 0x57c1ca86c080bb 0x163402a86b51416 0x67401d40558546) (w 0xdbc1dd851702fa 0x18c027805509f2 0xa8c002805900ba 0x21ec0ad84510022)) (q (w 0xccc226844f03a6 0x392008c2c3054e 0x17403c82a300c6 0x1b3a008c2a70022) (w 0x1fcc3a5883f005a 0xabc2ec85fb1272 0x1134228806300f2 0xd6c02b81830666)))))))) (q (q (q (q (q (q (q (w 0x17dc34882c913e6 0x21ec0ad82a30022 0xccc226844f03a6 0x90a008c14b054e) (w 0x1b4121402d8292 0x1b0401687310eea 0x2804441402d87da 0x19d2016c02d07da)) (q (w 0xb8c04180e107ba 0xec185802c8077 0x128c141402d8022 0x44199800b07de) (w 0x534348814680ab 0x2042c6888d107e 0x154440893d00c6 0x1ad202cc333005a))) (q (q (w 0x23ec08883b914ce 0x22041f6837d0706 0x164199802d00aa 0x210c35b402d8546) (w 0x210c37a40558d82 0x13f402a86b30e2e 0xb344f989370706 0xa0c0718103126a)) (q (w 0xa9c174803b0616 0x2c1f6802d0992 0x1a82016c0110666 0x47201dc147054e) (w 0xccc07d82c305ae 0xb5c424837880ab 0xccc02a800d0d22 0x44199800b0506)))) (q (q (q (w 0x46016803b0206 0x42016c1450e4d 0x16fc24940118546 0x257c37a403b818a) (w 0x1d9c47486be80ab 0x20b442b88e880b3 0x314395402d805a 0xfec2b9888f082a)) (q (w 0x1d74165815107ea 0x20403c824a81c3 0x21244ab40e580ba 0x174199800d06f2) (w 0xb43d681f6801b 0x1e4031858d111a 0x44072805d0102 0x163444687c4805b))) (q (q (w 0x7a44df828c81cf 0x19b411081ff0302 0xd6c01680e71286 0xdd416b80210592) (w 0x12417484c9001a 0x44002844d08a2 0x174027807900c6 0x113c1dc8333059e)) (q (w 0xe54000400d8666 0x635f87670eca 0x1ae4391818f0501 0x352010c7150e4e) (w 0x17d2000c00100c6 0xb2c55389e1111e 0x447d87e30986 0x39402e807900c6))))) (q (q (q (q (w 0x11441d4800d0eba 0xccc227844d07be 0x272c02c40018022 0x1c2c2fa863f111e) (w 0xb644f082c906b6 0x414482cb06ea 0x39402e807900c6 0x2c14180110eba)) (q (w 0xf7c22883a9001a 0x6199844f089a 0x13f44e98a0505dd 0xe4407c872b0fc6) (w 0x104c20a83831012 0x1c2c2fa86b50d36 0x1400087210d72 0x39402e808100f2))) (q (q (w 0x2c14180110eba 0x11341ef8451001a 0x382000c333089e 0xb2c25686570c66) (w 0x1c8c010818f0fc6 0x22442ac40218e2a 0x5442b9876b111e 0x23ec3f180d10596)) (q (w 0xd6c18180210eba 0xec4264848d036a 0xf7c000804f09f2 0x113c1d4844d08a2) (w 0x394006800b0506 0x17403180790102 0xb600283330022 0x10641c185bb0929)))) (q (q (q (w 0xe54541404981a2 0x12435f876700b2 0x8427e875d005a 0x12340da835b0606) (w 0x13c27c83b10992 0x113422883df0002 0x2c141844f0752 0x1e404080e5001a)) (q (w 0xccc008805d00c6 0x24dc35a4001800a 0x8740c088b907da 0xe0c1e5840b08a2) (w 0x1a431082e91226 0xccc00584c909f2 0x13408180530022 0x360008109021a))) (q (q (w 0x1b32010c9c10de9 0x25fc36787ad014a 0xd9c41685a30042 0xdf42c882cb0706) (w 0x141f68381126e 0x40c07180110666 0x4084810d009a 0x128a016c00d092e)) (q (w 0x434006849706ce 0xc7a024c0110002 0x2264276861f0a02 0x1d9c3948757011e) (w 0x2fc39687a10eca 0x13e3d18665018a 0x169408180e3099d 0x44000810d0b1a)))))) (q (q (q (q (q (w 0x1a8c0524059801a 0x10e40c7808f097a 0x111c3bd87770e62 0x2f405b86ed00bb) (w 0x49c00b804f00b2 0x1ab42e285a30ca6 0x10bc1b18049105a 0x3401680e30072)) (q (w 0x13e0088001021a 0x71402cc18f0329 0x1c5439287230e2e 0x46c03b86fc8103) (w 0x13c234875d018a 0x42400880e30102 0x43400680490206 0x82c12340778002))) (q (q (w 0x1bc0c7805d01a3 0x46c09587770ef2 0x1ab4329858d0bda 0x17409087c480bb) (w 0x1634446807707de 0x20402784690092 0xe41b1800d005a 0x42408680e30022)) (q (w 0x40c350400d8002 0x210a016c0010212 0x111c39284f909fa 0xdf41c1805301c6) (w 0xccc0088715005a 0x1c5c08186f5009a 0xe6000810d0212 0xe4012829910fd)))) (q (q (q (w 0x40c07186f50e2e 0x40068109021a 0x1d5c14c866a804b 0x38c07f87290df6) (w 0x94016810d0206 0xccc00688c10eba 0xe60088001009a 0xea4409845108d9)) (q (w 0xb2c07180c50076 0xb41be83830702 0x44460875d004a 0x402683330072) (w 0x15cc3b54025801a 0xc0c53f80251432 0x13e44f184af1226 0xe0c01680390992))) (q (q (w 0x23041c0837d0eba 0x4029804d001a 0x242a000c3330022 0x40b8800110d6) (w 0x324063400d95e2 0x143402b81ce8023 0x14c452040258732 0x2ec3ff8833105a)) (q (w 0xd141eb402d84d2 0x2a4408403985e6 0xa7413885968093 0x17ec13686a71116) (w 0x3242cb404d8e16 0x21e4198800c809f 0x15e32c89fe80a7 0x14a202ec4550bb5))))) (q (q (q (q (w 0x504324407783fa 0x2a606c86148103 0x54a05dc50f1335 0xa3206ac1c3050a) (w 0x5042c640d9836e 0x216c1738ad881c3 0x288c4014005800a 0x3c419040e58b8a)) (q (w 0x3b607685c481cf 0x6600c801b0149 0x10e021804509d9 0x1162d682311375) (w 0x2414123820100f5 0x1cdc01c407b831e 0x1242fa88050f26 0x1714408803d0036))) (q (q (w 0xc64416863307ee 0x12602e87728073 0x114c4b5898b024d 0x176416863b0b46) (w 0x7e2078c05f0c95 0x222a07dc16502c6 0x4dc2f240ff8efe 0x220c07f4103841e)) (q (w 0x11e409180e081ff 0x1cc43b781098126 0x56407f410d8eea 0x127c250851c81ff) (w 0x436441810c8223 0x44e0e482fb0acd 0x46e2e280e30a7d 0x8a08ec16303e5)))) (q (q (q (w 0x172011c2d9073a 0xeb4063405d817e 0xdfa05fc2730192 0x2284164412191f6) (w 0x5bc01b412b903e 0xefc000813d00fa 0x11441c1805280fb 0x1a9a029c559021e)) (q (w 0x1034072410f853a 0x132072c4551322 0x112026c06b0192 0x1dc28680091476) (w 0x502004c1eb1396 0x1aa2022c88d01f6 0x47a03bc277068e 0xbb2075c0ef01d6))) (q (q (w 0x291a077c3b9084e 0x220c3ab40fb8852 0x20c213815c828b 0xc0c1e78812828f) (w 0x2cc23d83230792 0x2afc4ac41498662 0x3e20a5c3a11336 0x8cc17740f9871e)) (q (w 0x5364e889030592 0x2641138103024d 0xc3c43f85c50b46 0x2a41694103905a) (w 0x2a606280c3017a 0x1bc105820500e9 0x1ab42cf8811048e 0x914112813a8187))))))) (q (q (q (w 0xf40c7806f048e 0x4ee09187f0807b 0x17b4092803d0251 0x94c435403d9046) (w 0x240c4ae81a30706 0x54e1d789708253 0x1dcc36088070ef5 0xc941aa83ca82b7)) (q (w 0xd640a3415d915e 0xb620d802c828f 0x1d72011c5530045 0x57e20684170106) (w 0x12ac29c84b909bd 0x102420382cb0752 0x16342f68247016a 0x320b1c6ad0ca6))) (w 0x186198806113ae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14698537099),(1,143617366974359995321851920390),(2,70730683825116388485349511),(4,75264524660127114584522897),(6,8670960626971927199878),(7,1035926881885814886),(8,247613398103517339262421909510),(9,1085496717980836020),(10,30239187271703),(12,517972787932028935),(14,3689767689093768347682),(16,711654508400476190),(17,8892384612848294764726),(18,1085496716705767610),(19,1116992773749473310),(20,136903090692231),(21,127008760782983),(22,544998782669348889),(23,109407246106646),(24,1121520566727778418),(25,8523413693780991590568),(26,5050916749440969185916177377321074),(27,1017933926738837618),(28,7600454922966447415318),(29,26297162157928485549760538),(30,1072090532207288853195393327126),(33,58830448975883),(34,1950113616380551182),(35,119309226369078),(36,539798076422185381665695858710),(37,47834259308566),(38,299611713907075121498919395334),(39,247603725516224686323537100806),(40,8671010166567828144242),(41,106394143082204136831901728),(42,1441238752646397982),(43,1058456975187476648),(44,6912663594),(45,1121520566324584562),(46,156547502900490542402913964823707813863430),(47,131956093378672),(48,1080993118353580239),(52,1058466322915647630),(54,450378656582459409),(56,936862531476611143),(58,32342455257716895141478406),(59,616566985314582368297614721082),(61,886458763679773548575596142614),(62,8338914727846504489074),(63,1787947744971800582),(64,13023851694695525900302),(65,127008090284239),(67,176477790994464),(68,15053047625036465766440),(69,1121523315238363340),(70,69520835506141546326319119),(71,1841990940500246534),(73,43432857034778),(75,1121528813870309583),(81,1121523864994152632),(82,517972787932479526),(83,8892389116448593272946),(84,193140409412957761349448032266),(85,8855491060922825105507),(86,8670956121173276180594),(87,950359037580492934),(88,1787984033285242952),(89,8892389116448727556303),(92,1824012830304206920),(93,8892389103251701997713),(95,1282428976983931286263464048971205446595592198),(96,1085485721588998279),(97,19109822904840388575423500195379535894),(99,1747451636638908488),(100,1751918947952836614),(101,8523413693780991590534),(102,9187582049927437025394),(103,463901000336613398),(104,11437499269896189689875),(105,100060859990047),(106,1121514519010885746),(107,3691249689),(108,465521978768795551508016021619),(109,1117024661197946912),(110,8523328107241766830103),(112,450378656582459406),(114,968323949811458074),(115,17614299410440977953203345825040949275),(116,2332729671694228797331117286088726),(117,255045873415228714428810911771),(118,409845160357314579),(119,75264118759691102709203144),(120,1080984316354281584),(121,113652235457531251960594505),(122,3189129079498501617188107814150684140422447110),(123,9150666053128802877545),(124,63140763971220427259799655452164890696),(125,1121528812796452979),(127,2031802),(129,282282669899700407778874220570),(131,14942272545964605792262),(132,450403395728310303),(133,19109802627393729415829663466943430688),(134,113262180171807),(135,368672),(136,24696987749),(137,4192877687674134084470198527603607687471439926),(138,436941170468586717118562470338356907819023),(139,12987489691780497276944),(140,1058470171944542378),(141,8080070268882895757334),(142,20267221027),(143,31133529438102815655477258),(144,1085484072321990798),(146,1288047087694594070),(147,1288047087694594062),(148,71032472508617733045485598),(149,7933054828629254611086),(150,222657816272968),(151,1693419988063158328),(152,9187564043773251289260),(153,6125535306748698934758688518455302),(154,224307083714632),(155,1823976542863245327),(156,14351814606019314769930),(157,463901000269520919),(158,120410953375858),(159,253981),(160,15975330746489054158862),(161,1837523629521952844),(162,102266795638816),(163,75264155648675650097758323),(164,75264524660127114852950131),(165,72846414689906435355443345),(166,39050737872673166026963666435117793394),(167,1441218405239021600),(168,1049465171377447046),(169,63228026216522),(170,129208120270962),(171,102265184845854),(172,33),(173,106394327545129730971222048),(174,8523382168583600185458),(175,1040445325590601753),(176,80273610948643),(177,5050854846392788943917650935169062),(181,1085496716705276043),(183,98416089710726),(185,111234457600773039487164461),(186,14905419600110310195234),(187,92918531571846),(188,1080993112984207494),(189,99515601338502),(195,842271545871089778),(196,1040449725315334286),(197,13208413748962376736809),(198,15705333875),(201,6125540270296067348021251699720226),(202,344102),(208,1612345298024603689),(210,7302553858654636807934968194465862),(215,74962256293718162583183475),(221,15637487750),(225,118211795902578),(229,10994736881380184383498),(230,1085496717980688557),(232,128649974718551),(243,130304208887976),(259,1630361895557537869),(262,1085481322938507406),(265,1058472916629209118),(266,86867257516055),(267,9187564044875917443254),(269,1017931725836279922),(278,75264524660120517112094834),(295,9187564045425673175154),(303,123617129618052973334986786),(307,8670956116774760177821),(311,2751725593),(313,409868250168680467),(314,9187564044872695849074),(316,129207784546474),(322,136905641074802),(323,927841589400092687),(341,522480784801194034),(352,75264524642109967228846195),(361,12027664488512367419398),(362,12027736552154121953286),(366,117659959279639),(372,15436898419),(385,1058466323519627468),(388,190229135450138),(393,11437526324480443850790),(405,517976086736068650),(406,1121520566459342962),(407,113260302041103),(411,9187564043225978830963),(415,10994750418568285085706),(419,1121515066753458290),(421,986399381619105906),(422,113813212414094),(431,12617969311018801094687),(440,1121520564580032626),(450,1121523865396904051),(466,1121520564311597170),(469,8338910223695174844530),(478,972895731307700371),(479,1017933924591100018),(485,990912328974811250),(487,9187564043225643245683),(489,134704335847539),(491,2028471242300489109506482273075206),(505,986406525491798130),(509,1540278906820018198),(520,12618090908207934595091),(526,102258474164279),(528,4464630030378300047392),(529,517973337956999210),(536,7464223873909382567510261274869794),(537,50033617788953),(539,1558296054712647754),(541,1558296054712582170),(563,1121528812594897041),(564,12214255649),(568,126034796857422979273547858),(569,29922832695026112912244742),(571,85214298890254),(573,1085494517682487497),(574,6107562016),(575,64328745746464),(585,10551929453568162258970),(587,15705358563),(589,10670751777),(613,891425031574052344718489354278),(626,8486430102296889712670),(630,58830449360938),(668,63779392602162),(674,1058466322848104590),(680,1085496716772851885),(682,13724918087124272185396),(684,1585333595462623264),(687,932356183070220359),(710,432),(715,14315123789751604543522),(718,487304290122605574901487157182466651111458),(719,3449143),(721,3514655),(726,1121528813870317752),(728,1080992567254687822),(731,936862535503691847),(733,3383583),(736,171154380106678286),(738,17594266632214),(739,277331515939561726010775109666),(744,3186987),(747,3350827),(750,56628540162062),(752,1080993118353195178),(758,3547447),(762,6174736416),(763,986403230916870298),(770,3547457),(773,3318087),(775,80273610948709),(779,1035908187906162790),(782,1116991675178483832),(792,886437913989574825051809439842),(793,3514711),(795,1630365194696540234),(797,3514715),(805,1080944184179867760),(809,3449191),(810,3481959),(818,3416427),(819,3481963),(823,1080992564033462302),(825,119857371389982),(829,1657386792527913033),(833,3449203),(835,1058460275534078091),(837,1116992770998689846),(839,4464634533977927385120),(841,66528171753532),(843,1053922586415644778),(851,491552),(852,837768498281513018),(853,7785513052),(854,420),(855,424),(856,30238650343438),(858,6174670880),(866,810742502202261534),(901,413),(905,1035883993079472151),(921,837749804301860922),(922,963872585442344983),(926,11031603344631304355874),(927,539769060099315557196938428422),(929,16644489248),(931,1035858153482477591),(935,175925551767584),(942,14362787926),(952,117660227149882),(967,11437373169657520111647),(976,8634112154473641828406),(977,416),(980,7969961829223346978962),(986,7969961829223347151006),(1004,14832836817),(1005,113813011112078),(1007,8120623136),(1010,262173),(1011,8892168412026620747834),(1013,1058459725644046478),(1015,3449209),(1016,6912663566),(1021,1080990366620844071),(1026,5906235424),(1028,1080950781651853342),(1032,17594266599438),(1038,66528171720760),(1041,3547423),(1043,1842027227269890082),(1044,166033168457770),(1045,11143175551487534530598),(1046,428),(1048,114363101986887),(1050,8892141388778314014750),(1062,1612416773058781282),(1064,86865244250142),(1065,63779392733266),(1066,100066161795102),(1067,3514721),(1069,1040445877024596103),(1072,63779258589276),(1074,707150362641645626),(1081,3481903),(1084,1058466322915647623),(1085,1294369),(1088,14362820694),(1089,483360),(1091,8486484121853924925523),(1093,458784),(1094,3547439),(1095,1117010367546597430),(1097,3416445),(1098,990912328639144093),(1101,1121530463808970936),(1103,1116992773749678110),(1105,5050916749138848424991060429242575),(1107,8633787858466026315806),(1109,1040455772025569414),(1132,126447528501272),(1135,1040455773166624934),(1136,1116979576859156510),(1139,1117021357562339383),(1141,1058470171944542394),(1146,75264155635160452833616006),(1149,132505379938511),(1150,1612345298024710199),(1152,129207784136843),(1155,1121528812259319953),(1170,936862535504150543),(1171,981884780364947479),(1172,13208386729564038815799),(1177,202317723689040),(1181,226506979254304),(1198,1058466322915647686),(1199,21475098653),(1200,819734300642762767),(1202,517964540790104090),(1206,9150638968851158327395),(1208,6107578442),(1212,175925618802717),(1215,1288047087694594065),(1219,1040449725517127830),(1224,6107627552),(1225,1080977170870697999),(1228,131955757547609),(1230,193520154116128),(1232,1445673074652561430),(1234,968389382498762887),(1237,8486466158589753508040),(1241,1121523315976364201),(1245,1121530463808970968),(1248,5368971293),(1254,175925551693849),(1256,1058466322848489614),(1261,1080993118353457354),(1271,981871585554333726),(1273,12483526717),(1275,931039717331005828323848421448),(1279,1058470170803470504),(1289,8634112156672665083962),(1292,66526292607008),(1295,126454307012669),(1296,1080950781652107279),(1298,8670987641972487307402),(1305,1085496718383489169),(1307,1085496717980852429),(1308,1515552),(1309,136903762043084),(1311,1121523315976560841),(1315,1121528812863561843),(1320,1612416766616059942),(1321,108208048433055081739894822),(1325,129758144053347),(1334,1044962122311327951),(1360,1085496168627699915),(1392,968387729405624455),(1394,819754099772031030),(1407,28521611278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb220a9c1530ee5 0x3be51d8a4701de 0xe120b6c1591105 0x10744454171895e) (w 0xb220bec1591106 0x2e005805b144a 0x47202dc0ab0f85 0xa7421840ab82ca)) (q (w 0xf6c2aa411d89fe 0x22a0bfc8610bea 0x10c20c1c2e3069a 0x1c2c12e829d0ce2) (w 0x65e3ef888b0d4e 0x16720ccc1c11051 0x2944550419b84c2 0x23ec090837d0596))) (q (q (w 0x67647d88a28243 0x209c04441a38062 0x264433d80f88113 0x1dcc27f845508fa) (w 0x1dd43bc877b0eee 0x3e6385869b0ce2 0x1154085815f0db9 0x28ec1de82c88353)) (q (w 0xe0c03840fb81f6 0x6ae0c6821680e3 0x25c406483d5018d 0xdf43998315012a) (w 0x11f417c83830d0e 0x31e3ba87311322 0x1b04031806f00d6 0x1c2c03680e11276)))) (q (q (q (w 0x1dd43bd87170ee6 0x3fc15480290e62 0x32644182e911d6 0x1dcc43280ad0299) (w 0x1bc03587eb018e 0x24ec36089f300c6 0x1c2c03686a701c2 0x1cc407f82a90052)) (q (w 0x2b63bd87170eea 0x1e4022864902b5 0x2b203cc77500c6 0x172056c8830192) (w 0x384074806f0246 0x1cc43ba87170ee6 0x5c44ae405d86c6 0x17d435a840d0706))) (q (q (w 0x23ac198800d08a2 0x2b407f82a90052 0x1e447a8084801b 0x22040458147064e) (w 0xaa4014871700ba 0x2b425284e301fe 0xeaa006c883001a 0xc9c19a808b02de)) (q (w 0x28fc1d2800b13fe 0x340aa80511366 0x3fc1548029015a 0x1bc03a400b90f6) (w 0x3840d0832b012a 0x1de43bb8a130e66 0x8a435686530eea 0x2ac441888b0d4e))))) (q (q (q (q (w 0x2c0ab858d111a 0xaa407f802901e2 0x153c05c400d8002 0x1aac33d838f02ea) (w 0x8a40d084550382 0xcac27f89330d4e 0x1ddc509888b0ee6 0x2ac3ba87790ef6)) (q (w 0x19c444686531106 0x2c385858d0d5a 0xa4c075400d801a 0x71408181950522) (w 0x185c0b0860f0d4e 0x41df86970e66 0x125c07f802902fa 0x3fc2b080f880a3))) (q (q (w 0x2c15480511106 0x472006c157001a 0xabc44580518452 0x12942b087790ef6) (w 0x2ac38586710bf6 0x220c07f858d111a 0x2e43d800b001a 0x361748a3701f5)) (q (w 0x22044d5831502a5 0x291c0b58733001a 0x1b41c1840d0d82 0x1dd43b9847d1322) (w 0x23ac15480290e62 0x220c07f82e90016 0x1760318044801b 0x1b436083a10c62)))) (q (q (q (w 0x1cc43ba87771426 0x1ab4329858d0016 0x11c203cc883001a 0x18a405883d50a9e) (w 0x115417c8207072e 0x1dcc036847d1322 0x1cc43ba87791426 0x1e8c441866506c6)) (q (w 0x3403c800b0a32 0x2a8402e837c801b 0x163403686c10742 0x220c02ec7310eea) (w 0x52407f8079899a 0x21607f800b001a 0x220439a87710091 0x3404b80851106))) (q (q (w 0xd2006c0ff0016 0x8b418188eb0662 0xd600582a901fe 0xd1c03b87e70175) (w 0x17d4036840d0d82 0x1cc407f800b0552 0xd43b984550eea 0x220c006800b004a)) (q (w 0x125c03e81a2804b 0x70c1268406806b 0xa140a8857701aa 0x1aa43f384670296) (w 0x264426c86c1081a 0x9d4014805d00da 0xd43b987750e62 0x3407f82a90016)))))) (q (q (q (q (q (w 0x93a012c883004a 0x9403c8029814e 0x2e00680ff0016 0x55a006caa106f9) (w 0xa9c005c87b0016 0xd60be8144804b 0x33444d4025804a 0x126c01240498b5a)) (q (w 0x55c086817d0016 0x2c15380348017 0x11a4153887b0017 0x1f1a005c17d0016) (w 0x239c09740258656 0x1a343b287cb01ee 0x943e740358e16 0x1760c3800a804b))) (q (q (w 0x2a03bc1050015 0x3f400540798202 0x216146800a80fb 0x2a053c16d0395) (w 0xa9400540ad8546 0x2e6145800a8163 0x2a05dc34b0015 0x225400540c786e2)) (q (w 0x3360b6882a8193 0x2a075c16d0e7d 0x73400540f184ce 0x3e610d800a81ef) (w 0x3d2001c16d0005 0x5b419f40f582da 0x2e06c800a81f7 0x14ea01ec16d0079)))) (q (q (q (w 0x2f404c809b0f42 0x1e8434585348133 0x3f64b687c681b3 0x69207fc32b0ec5) (w 0x40609c80a90cb6 0x1e603c807d02f5 0x1f6006884d06fd 0x3fc3b34103891e)) (q (w 0xebc42940ff8eca 0x49c00b85c4820b 0x1082086c82d0b46 0x1dac37d888f08be) (w 0x7d4414808c823b 0x5643a1408d83e6 0x943ef80fe825f 0x4ec0934025806a))) (q (q (w 0x25409941399022 0x5160de81f10016 0x7640a3c73d0199 0x76c39e80fa8297) (w 0x54609986a6829b 0xa743d7810702e9 0x23400a80610b8a 0x1d3c35381951052)) (q (w 0x1bc445825d0bf6 0x1c2c338811101c2 0x23635788730156 0x974070806f028a) (w 0x2ac3a78111051e 0x17ec17486a71116 0x1abc439870b0ce2 0xc5405f8436828b))))) (q (q (q (q (w 0x11f422a8393071e 0x1843f5875f13b6 0x18c037806b050e 0x1d8403680e10d7e) (w 0x18ec17481450e5a 0x174405340bf905a 0xa6c2cb803f028b 0x1d3c0f981f7053a)) (q (w 0x1c8c38a818f0d4e 0x21cc05f87110e42 0x138c38586af0bf6 0x54e02887c0817f) (w 0x4cc0de80950015 0x54c0c78829012b 0x504147825d00de 0x222c055874f0222))) (q (q (w 0x19c42fd858d0d4e 0x55e35788730e16 0x2940318071050d 0x384499863703e2) (w 0x1d8c3d080ff0eca 0x19940ab872d0ec2 0x1c638586710f46 0x7dc18a89250e35)) (q (w 0x18dc165838306ca 0x63c45380a51266 0x1c439187150e4a 0x1abc332867110e6) (w 0x158405f87a30e16 0x81412e824080e3 0x1a9c14e80cc817f 0xc54139807f0ba6)))) (q (q (q (w 0x1843f587b313b6 0x18c4c9806f00d6 0x1b436884e30272 0x21cc3de87270e9a) (w 0x66c44541578d5e 0x56e02d87c90332 0x19542cf80bf02ae 0x1abc35685a310e6)) (q (w 0x1d9c3e187fb105a 0xba4038874d0f7a 0x1c60ac812f0ac2 0x112097c7131021) (w 0x168c09c415983e2 0x43c2394139905a 0xc541658273095a 0xe843db837d06fe))) (q (q (w 0x1b4c05f819f0a8a 0x19c3ef861d0f3a 0x18c037807300d6 0xba407b818f0272) (w 0x167c357865500e2 0xbf4044410f8d5a 0x67c40e85690113 0x3c2a68265029e)) (q (w 0x43c3a287b90f8e 0x146438585fb0d1a 0x43e174807101ee 0x53c2b480890ad5) (w 0x22613285fb0d1a 0x112087c10f004d 0x9ca0a7c58d0ec2 0xe843af837d062a))))))) (q (q (q (q (q (q (w 0x1bc143804d0a8a 0x1b435f814f00c6 0x1cb43b087150ed6 0x15a2087c071021e) (w 0x264132804d093e 0x1ab4341870b0d1a 0x58609c806f0a9a 0x5820b5c3a11061)) (q (w 0x994122824102ce 0x5860c786ad0b3e 0x18c039820d0f39 0x23f43f886d30596) (w 0x1efc3a980fd00da 0x3f6357865502c2 0x58607e87df0f8d 0x642828041009d))) (q (q (w 0x1062ee842309da 0x10403a801b0fe1 0x23f429b83130416 0x1c94453818f0316) (w 0x1c8439188e10e56 0x1abc32a81610e22 0x6e35686830b3e 0x1a4c2c3834907ad)) (q (w 0x13e0508003044e 0x13c0c8801f0149 0x168c40881270086 0x1a0c29b869b105a) (w 0x1abc32a80f30d5a 0x1a4a00fc70b0d1a 0xc0478227026a 0x28400f806f00d6)))) (q (q (q (w 0x1a2c3b2853701e6 0x1c5406c87a10ed6 0x6c39687610ec6 0x1ab434686550d06) (w 0x1c4087870b0d5e 0x1d7451d81628007 0x904123825b018a 0x7e356859f031e)) (q (w 0xbdc16981a70f1d 0x63c47e84a90996 0xf4c1658a528087 0x1d7451d84070812) (w 0x13e0c780b5018a 0x2861c183a1022d 0x12c25c80a30eb9 0x12e35786550956))) (q (q (w 0x18c2a280a106fd 0x127413081508143 0x23c32f86190086 0x1bc2b08519026e) (w 0x4e4039887300d6 0x91400f82050416 0x167c3578655009e 0x7c0b3818f0d5a)) (q (w 0x1e5448386cc8147 0x4bc06cc07300ce 0x4c07b80a3001e 0x4e17480710006) (w 0x252051c7f10e45 0x2fc1578195051e 0x1abc439870b0bf6 0x1c8438886ad0b3e))))) (q (q (q (q (w 0x1b1400b8095833e 0x1c8c051818f01ee 0x5e17480710026 0x241c04a80650d71) (w 0xcbc41a813080cb 0x5c122825b00ca 0x1364356859f0146 0x4c39186c5031e)) (q (w 0x1c400182e901ee 0x1b3c0b5804a8027 0x1864021848f0a66 0x96c09b808f0cbe) (w 0x7c12281670416 0x146409082c7009e 0x167c35786550ac2 0x1bc031818f0d5a))) (q (q (w 0x5e033806b00e6 0x8940d080750081 0x17141228247013a 0x24a405282f70202) (w 0x1e5c3c98737091e 0x1bc039806b002e 0x158428c818f0272 0x1ab42cf86af0caa)) (q (w 0x6ea020c12f002f 0x7bc0058091000e 0x3429381ed03ce 0x1b3400783a103f6) (w 0x1cc03380d90f2a 0x1e00b804100c6 0x11fc22583a910a5 0x27bc01084e708c2)))) (q (q (q (w 0x40c1c08383062a 0x1abc33386550242 0x18c39188a70e4a 0xe8c07789ee8017) (w 0x1d7427384fd0a56 0x139441a836b06d2 0x1fc4005832f0e36 0x24a447e84b90596)) (q (w 0x1c8c39288a7031e 0x1abc32a8667000e 0x1e03880030026 0x1afc4838287029d) (w 0x1cb407b8ae500da 0x40a005c7150ec2 0x18c14389610742 0x2c3b2814f001b))) (q (q (w 0x1d8c38a86af0caa 0x1c41748003000e 0x6042f0400390f6 0x2e174808c800f) (w 0x20b42d1818f02ad 0x1c0de800b0f86 0x165a005c00305d2 0x52c0f94013828a)) (q (w 0x5e35382b104c2 0x1c443908723031e 0x17ec00182230016 0x138c35788730e16) (w 0x7cc139811e8017 0x276c14e81bd062a 0x15143f5875f000e 0x18c035828712c2)))))) (q (q (q (q (q (w 0x1d8c38a86a701c2 0xba4005872d0ec2 0x1abc43980030446 0x2e17b80a8800f) (w 0x12fc08480a90185 0xbdc24f81c702ca 0x29435786551252 0x9406d8021831e)) (q (w 0x1ac0094025806a 0x1fc408881d90042 0xac4055826103e6 0x1c2c33885fb0d4e) (w 0x4e0c786af10e6 0x4c3a687bd02b5 0x88c0c780250ac2 0x86357865510e6))) (q (q (w 0x1a9c158826502a5 0x17ec01087450f86 0x14ea010c70b0ce2 0x1d410582470136) (w 0x12fc0f987f10032 0x1c94453818f1252 0x8439087230e4e 0x1abc32a88730446)) (q (w 0x6635686830b3e 0xe0c18a85b70149 0x3fc499863702b2 0x1d940708063050e) (w 0x1d8c38a87670f42 0x1c00c872d0ec2 0x1abc2c686710cce 0x1aba003c0030e16)))) (q (q (q (w 0x35c375401995fe 0x21414782ae8043 0x6f413c801f0402 0x1c2c2fd82e900b2) (w 0x1efc0a3401f8042 0x1a9c3ef8261053a 0x63c02c81651116 0x9627186af10e6)) (q (w 0x9201ac0bd01a1 0x840018223003e 0x96428888a803f 0x1754066401f803e) (w 0x9cc083811f0083 0xdf422a83150876 0xa742a283a10ebe 0x18c037806b050e))) (q (q (w 0x1b402286a70d7e 0x1d8439684e30446 0x20b431d858d0e2a 0x1c00186af10e6) (w 0xaba00fc01f0ec6 0x10c24780a703b2 0x23c2e986190cc2 0xd4037807300fe)) (q (w 0x5942b0818f0a32 0x1fc4012803f807e 0x195438585fb00b2 0x84356859f0d5e) (w 0x6e003801f0036 0x71c0e08099023d 0x21cc00c81f71022 0x8635686830d5e))))) (q (q (q (q (w 0x1c5435786550019 0x1d8411180210eca 0x6c3b287150ec6 0xe0018007003e) (w 0x1e0318545050d 0x492001c87b0005 0x11dc001400d8e26 0x7e443803a8037)) (q (w 0x1c2450f8115055d 0x7c3ae80c100f2 0x1a41bf87af0596 0x18c03386cd0742) (w 0x1d1428c84e30036 0xc07180930f2a 0x7e2a680888037 0x1f1c00f85bb0019))) (q (q (w 0x3c0cf847701b2 0x14643a287b90036 0xc07182e901ee 0x2b840578406801b) (w 0x134369400f9476 0x6e03386bb0d96 0x1274026813f0e1d 0x1e416588fd02d2)) (q (w 0x6c1d080c106fe 0x4344808a37001e 0x1abc32a813900c6 0x38c2e280bd016a) (w 0x171405b80930dc6 0x134379400f81c6 0xb2c47e8169093a 0x13c00d83a106fe)))) (q (q (q (w 0x4e4031810d146e 0x2f405b86af0caa 0x1d7400786e30b8a 0x342e280c5016e) (w 0xba400180e30126 0x1c7c339843a801b 0x38c27d8119062a 0x162007c2e90006)) (q (w 0x3e391800f037a 0x139410a807b07f5 0xce200dc71b0e46 0x2e413c84fb01de) (w 0x1d7401382e91202 0x19542cf800f0036 0x1abc35686330c76 0x36001800d105a))) (q (q (w 0x1a41be83090ebd 0x18ec1d0812700c6 0x20b43ad86bf0b46 0x1d8438a809300da) (w 0xc071800d0e5a 0x1d3c14d814c801b 0x1f0c3538197011a 0x17ec27187450f72)) (q (w 0xa74020400f8e16 0x138c05586a7026e 0x171405e86af10e6 0x38c41685a3024e) (w 0x49c035800f031e 0x168c00180e305d2 0x5a007c00d105a 0x1c84391818f017e)))))))) (q (q (q (q (q (q (q (w 0x17ec271800f0e22 0x167c35788730e16 0xc244ed400f8d5a 0x258403087eb0ebe) (w 0x1c540708063050e 0x18ec007872d0ec2 0x38c174800d105a 0x8f4099400d8006)) (q (w 0x1712007c74f04ba 0x12a200dc0e30e26 0x1d3402d88fd0016 0x2e0c786af0caa) (w 0x17ec07e803f00b1 0x167c35786550e16 0x20b42d1801b024e 0xc00686ad01c6))) (q (q (w 0x2c05f8012803f 0x1ac00d818f003e 0x38c04985c5024e 0x167c41685a30006) (w 0x2e012800d0d5a 0x147c18a855f0959 0x3fc27f863703e2 0x194c38586710ece)) (q (w 0x1e843d186650d5a 0x4e03187650ec6 0x18c00983a100f9 0x24c09386bf0eb6) (w 0x1e8438a876312fe 0x1ab441186530016 0xc00680e30b1a 0xac400786a68007)))) (q (q (q (w 0x2f43ae81890f26 0x18c2e28493016a 0x1c2c2fd807300de 0x163444680ab1046) (w 0x360c181ae8017 0x3e32f817302e9 0x208c2e2849301b9 0x1f7c3ce40138b1a)) (q (w 0xac065401b80e6 0x540fb400d801a 0x562c68811111a 0xecc20882d506bd) (w 0x444007860b026e 0x18cc44686710156 0x1634385826104ba 0x1bc44586a7105a))) (q (q (w 0x296c29b400f8fbe 0x640fb823b037a 0x222c35384fd0afe 0x1a0c2c6888d032e) (w 0x25e438040198d5a 0xf3c2d680c904b6 0x54012401f866e 0xae01686d68043)) (q (w 0x4dc11d809f0a71 0x9742bf8175002e 0x1814446850904c2 0x2c0cb888b0d4e) (w 0x1e4c25289930b1a 0x1e42016c0730e6e 0x28ec1c1801f08fa 0xc2668a330012))))) (q (q (q (q (w 0x262c68605065e 0x1e4201cc40d0071 0x26ec00f854b020a 0xb04062848d0072) (w 0x163430280090eba 0x138c0108073005a 0x94010801b0006 0x1cdc2d881968013)) (q (w 0x129400a80731326 0x5200fc0090006 0xc00f82170036 0x65a00dc009031a) (w 0xc25287270cde 0x6c004801f8e22 0x8410b80268043 0x6c004818d0006))) (q (q (w 0x14ec11f81f68013 0x344c3848d0752 0x1a0c05a80c50eba 0x16343568811111a) (w 0x240c187428037 0x3a010c0630006 0x3a43d9400f86c6 0x1514010875d001e)) (q (w 0x223407181230156 0xd8c252858d0016 0xc004801b00c6 0x270401a80f4804b) (w 0x216c25b8383030a 0x402f864b05ce 0x17b441685a3085e 0xebc01740278b1a)))) (q (q (q (w 0x9c00287b31156 0x48c055800f1442 0x1634005875d111a 0x1bc012818d001a) (w 0x24252801b00c6 0x1f9407540058006 0x1d7420883fb075e 0x2842a280210596)) (q (w 0x18cc42b80e30246 0x24002882d0026 0x1bc03580630006 0xca005c01500ce) (w 0x3646f8a6d0362 0x63400282170e85 0x2022002c0030016 0x2644402871f0252))) (q (q (w 0x2e1718083081a 0x6407880630fb5 0x181438884a500aa 0xcc400280030b1a) (w 0x3e00287270012 0x15fc00b823b0555 0x65c157888b0536 0x1c7c2c6888d0c0a)) (q (w 0x1c9c005871d001e 0x1c843888009094a 0x2e27180050006 0x171c33082bf13ed) (w 0x8a415081a704be 0x108434785850ace 0x190c22f88930fde 0x105402986f50c82)))))) (q (q (q (q (q (w 0x1c74470872b01e2 0xcc4059814908f6 0x1c843888009094a 0x146427180050006) (w 0x227c347400f8016 0x19cc20688e10e56 0x240018083012e 0x2e007800b000a)) (q (w 0x19cc085815f0dad 0x1c440048363094a 0x2c38e84e30006 0x2e002800f0e3e) (w 0x7a007c02b0e55 0x3a009c0050016 0x3438e8013042e 0x24002800b031a))) (q (q (w 0x34c38a40058006 0x1bea004c0050eb6 0x3844af800700ee 0x18143b0872d0e2a) (w 0x39c21b40078b1a 0xbe41c78965081e 0x11f422a8991075e 0x1d8438a80070ebe)) (q (w 0x1d74416863b06c6 0x11c00180090106 0x1562003c4e3000a 0xe4c02884c5003a) (w 0x24cc15886a70a3a 0x1634302882d10ae 0x129427f870b0ce2 0x1d743b387610e5a)))) (q (q (q (w 0x1c3b280470106 0x1400180090ece 0x1bec14f811c800f 0xcc40a4847b01e2) (w 0x1d7a005c0470106 0x1cb4252800b0352 0x11c041875d06c6 0x44c2ac400b89c6)) (q (w 0x1dac3ae888f1432 0x1c2c31f868d0d16 0x1c28c800b0356 0x1402380090106) (w 0xe0568003094a 0x222c353867100a1 0x14743de40058e16 0x50a003c49f0942))) (q (q (w 0x160c07d85f50bae 0x1e9421881930a0e 0x1a9c1148051053a 0x163444685611116) (w 0x263858671000e 0x1b52001c87b0005 0x2e158826312be 0x1d6a001c0b10005)) (q (w 0x222a006c6e304c6 0x34c006400f90f6 0x3643d800f10aa 0x1c8a007c03d0b19) (w 0x4e36b8715019e 0x3605880ad0019 0x11200ac4171009 0x1c2c2c68671000e))))) (q (q (q (q (w 0x66040899c802f 0x1ac437486d90dce 0x18c001808b02ba 0x6e041840d0306) (w 0x1cb43b080190ebd 0x22c0ae80ad0036 0x10340c180630006 0x21c4e640198106)) (q (w 0x6436b87150ce6 0x22c041815d081a 0x66001800d015a 0x1200dc15500c1) (w 0x7444cc815f0db2 0x1d7408d875d094a 0x1584001801b015a 0x1b5c06b8714800b))) (q (q (w 0x6416e80050037 0x65a002c00d015a 0x1b6437686ef09fe 0x1ac008401d81ae) (w 0xbe4207850700de 0x65c408847d01da 0x1b6437786e71322 0x1d7a008c0d70dd2)) (q (w 0x84c00886dd0866 0x1416e875d094a 0x1600180ad0032 0x7403580090ecd) (w 0x2234055801b1022 0x6416e80050b1a 0x122002c4a5015a 0x8c00180971472)))) (q (q (q (w 0x140018029015a 0x4f44d24005801a 0x2c07189a08013 0x5e443c80f10bee) (w 0x400183310176 0x170435888d88017 0x3400589d100c6 0x1b741c180148017)) (q (w 0xb743ae88790016 0x405d81790012 0x1400180ad0662 0x2416e8013001a) (w 0x2b419880bb02f2 0x1400680010006 0xdec3ec83ca8013 0x28ec17283f3064a))) (q (q (w 0x3e401b87a900ba 0x400180ad027a 0xc007801c8017 0x12f4096817e8023) (w 0x209c28e81750d12 0x1a9c338826b053a 0x13fc385888b04de 0x1b743b387630eca)) (q (w 0x6c008872d0ec2 0x2424b800b05ba 0x1584001800d015a 0x5dc02b4009800a) (w 0x154405d887902f6 0xc0008331045a 0xc4005819c8003 0xc0048001092e))))))) (q (q (q (w 0x1baa000c005001a 0x2600180d7001e 0x9ac14e811f0265 0x3b4446806f00d6) (w 0x2044137888b0d4e 0x1b743b1875f0b1a 0x2e004872d0ec2 0x4ac0e187b501a9)) (q (w 0x18c4b087eb1476 0x392007c003015a 0x4605b86eb0276 0x4e16e800b0025) (w 0x1d1c05e82610265 0x37c4c840158452 0x1c05580150dba 0x249c338888d00de))) (q (q (w 0x163444586a7002e 0x6c056800b0e16 0x1e0008005015a 0x2b40048011124d) (w 0xcb42338ae48013 0x502001c003018e 0x241c0018497001e 0x1d842c6806d0d7e)) (q (w 0x405680090e5a 0x6c0068005000e 0x140008013015a 0x21ec0568743015a) (w 0x162 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h24 h32 h48 h55 h59 h61 h62 h76 h95 h96 h97 h112 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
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
  have u87 := (R u23 Z1129 23)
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
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1235,Z2205,Z3617⟩,⟨Z341,(R (R Z1470 u31 31) u61 61),(R u48 Z2453 48),Z3835⟩,⟨Z652,(R u98 Z1826 98),Z2756,Z3949⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),(R u62 Z3196 62),Z4079⟩⟩,⟨⟨(R u65 Z116 65),Z1286,(R u48 Z2240 48),Z3680⟩,⟨(R u1 Z426 1),(R u62 Z1520 62),(R u34 (R u18 Z2560 18) 34),Z3877⟩,⟨Z729,Z1875,(R (R (R Z2884 u24 24) u55 55) u64 64),Z3973⟩,⟨(R u18 Z972 18),Z2047,Z3335,Z4116⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),Z2309,Z3759⟩,⟨Z528,(R u34 (R Z1729 u2 2) 34),Z2655,Z3902⟩,⟨(R u48 Z781 48),(R u34 Z1906 34),Z2958,Z3998⟩,⟨(R u23 Z1027 23),Z2097,Z3464,Z4153⟩⟩,⟨⟨Z288,(R u32 Z1399 32),Z2362,Z3800⟩,⟨Z585,Z1782,(R Z2699 u114 114),(R Z3926 u76 76)⟩,⟨Z830,Z1955,Z3071,Z4042⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3543,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1248,(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨(R Z378 u24 24),(R u95 Z1485 95),(R (R u48 Z2460 48) u64 64),Z3849⟩,⟨Z659,(R u98 Z1836 98),(R u62 Z2768 62),Z3955⟩,⟨(R u23 Z924 23),(R u48 Z2019 48),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4093⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1299 18),Z2257,Z3691⟩,⟨(R u65 Z446 65),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R Z749 u31 31),Z1882,(R (R Z2910 u119 119) u128 128),Z3978⟩,⟨(R u18 Z986 18),Z2064,Z3352,Z4121⟩⟩,⟨⟨(R u65 Z226 65),(R u95 Z1368 95),(R Z2324 u111 111),Z3764⟩,⟨Z554,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2671,Z3908⟩,⟨(R u32 Z785 32),(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨Z1043,Z2106,Z3491,Z4158⟩⟩,⟨⟨(R u23 Z310 23),Z1404,(R u63 (R u48 Z2388 48) 63),Z3809⟩,⟨Z628,Z1792,(R (R Z2722 u55 55) u61 61),(R Z3932 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1965,(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨(R u82 Z1113 82),(R u98 Z2158 98),Z3574,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1260,Z2226,Z3639⟩,⟨Z402,(R u32 Z1501 32),Z2511,Z3861⟩,⟨Z670,(R u98 Z1841 98),Z2789,Z3961⟩,⟨(R u23 Z936 23),(R u48 Z2026 48),Z3318,Z4104⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),Z2281,Z3719⟩,⟨(R u65 Z452 65),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨(R u95 Z758 95),Z1892,Z2922,Z3985⟩,⟨(R u82 Z1000 82),Z2077,Z3384,Z4128⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1373 95),Z2329,Z3786⟩,⟨Z558,Z1766,Z2680,Z3914⟩,⟨(R u48 Z792 48),(R u98 Z1937 98),(R u62 Z2977 62),Z4012⟩,⟨Z1069,(R Z2115 u97 97),Z3517,Z4165⟩⟩,⟨⟨(R u23 Z319 23),(R u32 Z1412 32),(R u63 Z2396 63),Z3826⟩,⟨Z633,Z1799,Z2736,(R Z3937 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1984 u55 55),Z3117,Z4054⟩,⟨(R u23 Z1141 23),Z2174,Z3591,(R u23 Z1141 23)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1277,Z2231,Z3651⟩,⟨(R u1 Z420 1),(R u62 Z1510 62),(R (R Z2538 u97 97) u114 114),Z3868⟩,⟨Z720,Z1860,Z2859,Z3967⟩,⟨Z963,Z2040,Z3325,Z4110⟩⟩,⟨⟨Z194,Z1341,(R Z2299 u61 61),Z3735⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),Z2647,Z3897⟩,⟨(R Z772 u111 111),(R Z1900 u97 97),(R (R Z2935 u59 59) u61 61),Z3994⟩,⟨(R u82 Z1011 82),Z2091,Z3452,Z4141⟩⟩,⟨⟨Z244,(R Z1391 u123 123),(R u62 Z2339 62),Z3792⟩,⟨(R Z562 u76 76),Z1778,Z2691,(R Z3920 u76 76)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1944 98),Z2995,Z4036⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3536,(R u18 Z1081 18)⟩⟩,⟨⟨Z330,(R (R Z1441 u76 76) u96 96),(R u63 Z2402 63),Z3830⟩,⟨Z646,(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨(R u82 Z902 82),(R (R Z2005 u111 111) u119 119),(R Z3121 u123 123),Z4060⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2195 u59 59),Z3613,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,Z2211,Z3618⟩,⟨Z344,(R (R Z1471 u31 31) u61 61),(R (R u48 Z2456 48) u64 64),Z3837⟩,⟨Z653,(R u98 Z1827 98),Z2757,Z3950⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2011,(R u62 Z3197 62),Z4081⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R u48 Z2241 48),Z3684⟩,⟨(R u65 Z440 65),(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨Z735,Z1877,(R (R Z2906 u119 119) u128 128),Z3975⟩,⟨(R u18 Z973 18),Z2053,Z3337,Z4118⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1364 u31 31) u59 59),Z2311,Z3760⟩,⟨Z529,(R u98 Z1735 98),Z2656,Z3904⟩,⟨Z782,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z4003⟩,⟨(R u23 Z1037 23),Z2100,Z3465,Z4154⟩⟩,⟨⟨Z300,(R u32 Z1400 32),Z2364,Z3801⟩,⟨Z618,Z1789,Z2700,(R Z3928 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,Z3085,Z4044⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3559,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1251,(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨(R Z379 u24 24),(R u95 Z1487 95),(R (R u48 Z2461 48) u64 64),Z3854⟩,⟨Z663,(R u98 Z1837 98),Z2776,Z3956⟩,⟨Z926,(R u48 Z2020 48),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4095⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1306 18),(R (R Z2271 u76 76) u112 112),Z3703⟩,⟨(R u65 Z447 65),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨(R Z750 u31 31),Z1886,(R Z2911 u128 128),Z3979⟩,⟨(R u82 Z997 82),Z2065,Z3353,Z4122⟩⟩,⟨⟨(R u65 Z227 65),Z1369,(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z555,Z1746,Z2673,Z3910⟩,⟨(R u48 Z786 48),(R u34 Z1923 34),Z2965,Z4008⟩,⟨Z1048,Z2109,Z3495,Z4160⟩⟩,⟨⟨(R u23 Z314 23),(R u32 Z1406 32),(R u63 (R u48 Z2390 48) 63),Z3813⟩,⟨Z630,(R Z1794 u97 97),(R (R Z2724 u55 55) u61 61),(R Z3934 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1971,(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3575,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,Z1265,(R u48 Z2228 48),Z3641⟩,⟨Z403,(R u32 Z1502 32),Z2513,Z3863⟩,⟨Z680,Z1850,Z2795,Z3962⟩,⟨Z941,(R u48 Z2028 48),Z3319,Z4106⟩⟩,⟨⟨Z139,(R u82 Z1331 82),Z2283,Z3722⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨(R u95 Z762 95),Z1893,Z2932,Z3986⟩,⟨(R u82 Z1007 82),Z2080,Z3397,Z4129⟩⟩,⟨⟨(R u65 Z237 65),Z1375,(R u48 Z2331 48),Z3787⟩,⟨(R Z559 u76 76),Z1768,Z2681,Z3916⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1938 98),(R u62 Z2978 62),Z4013⟩,⟨(R Z1070 u87 87),(R Z2116 u97 97),Z3521,(R Z1070 u87 87)⟩⟩,⟨⟨(R u23 Z320 23),(R u32 Z1413 32),(R u63 Z2398 63),Z3827⟩,⟨Z634,(R u34 Z1800 34),Z2745,(R Z3938 u76 76)⟩,⟨(R u18 Z890 18),Z1985,(R (R Z3118 u123 123) u128 128),Z4055⟩,⟨(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2185,Z3594,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1280,Z2233,Z3661⟩,⟨(R u1 Z421 1),(R u62 (R u32 Z1513 32) 62),(R (R Z2539 u97 97) u114 114),Z3873⟩,⟨Z721,Z1866,(R (R Z2880 u55 55) u64 64),Z3969⟩,⟨(R Z964 u87 87),Z2041,Z3327,Z4111⟩⟩,⟨⟨(R u1 Z199 1),Z1343,(R Z2300 u61 61),Z3739⟩,⟨Z522,(R u34 Z1714 34),Z2652,Z3898⟩,⟨Z777,(R Z1901 u97 97),(R (R Z2938 u59 59) u61 61),Z3995⟩,⟨(R u82 Z1012 82),Z2093,Z3460,Z4143⟩⟩,⟨⟨(R Z272 u2 2),Z1394,(R u62 (R u48 Z2341 48) 62),Z3793⟩,⟨(R Z563 u76 76),Z1779,Z2692,(R Z3921 u76 76)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1948 98),Z3001,Z4038⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3539,(R u18 Z1083 18)⟩⟩,⟨⟨Z331,Z1447,(R u48 Z2440 48),Z3831⟩,⟨Z648,(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),(R (R Z3122 u123 123) u128 128),Z4061⟩,⟨Z1224,(R Z2196 u59 59),Z3614,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1239,(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨(R Z347 u87 87),(R (R Z1473 u31 31) u61 61),(R (R u48 Z2458 48) u64 64),Z3841⟩,⟨Z654,(R u98 Z1828 98),(R u62 Z2762 62),Z3951⟩,⟨Z917,(R u48 Z2013 48),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1290 18),(R u48 Z2242 48),Z3686⟩,⟨(R u65 Z441 65),(R u127 (R u95 Z1595 95) 127),Z2594,Z3879⟩,⟨(R Z747 u31 31),Z1880,(R (R Z2907 u119 119) u128 128),Z3976⟩,⟨(R u18 Z974 18),Z2056,Z3339,Z4119⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1366 u31 31) u59 59),Z2320,Z3762⟩,⟨Z531,(R u98 Z1736 98),Z2665,Z3906⟩,⟨(R u32 Z783 32),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨(R u23 Z1038 23),Z2102,Z3467,Z4155⟩⟩,⟨⟨(R u23 Z306 23),(R u32 Z1401 32),(R (R Z2381 u112 112) u126 126),Z3803⟩,⟨Z621,Z1790,Z2706,(R Z3929 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1959,Z3087,Z4045⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),Z3560,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1256,Z2223,Z3635⟩,⟨Z400,(R Z1498 u125 125),Z2488,Z3858⟩,⟨Z664,(R u98 Z1839 98),Z2782,Z3957⟩,⟨(R u23 Z934 23),Z2021,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4099⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1316 82),(R (R Z2275 u76 76) u112 112),Z3716⟩,⟨(R u65 Z449 65),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨(R u95 Z753 95),Z1887,Z2912,Z3983⟩,⟨(R u82 Z998 82),Z2070,Z3375,Z4125⟩⟩,⟨⟨(R u65 Z231 65),Z1370,(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨Z556,Z1763,Z2678,Z3912⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1932 98),(R u62 Z2966 62),Z4009⟩,⟨Z1058,(R Z2112 u97 97),Z3496,Z4162⟩⟩,⟨⟨(R u23 Z316 23),(R u32 Z1407 32),(R u63 (R u48 Z2392 48) 63),Z3816⟩,⟨Z631,(R Z1795 u97 97),(R (R Z2726 u55 55) u61 61),(R Z3935 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1979 u55 55),(R (R Z3096 u59 59) u64 64),Z4051⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3579,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1268,(R u48 Z2229 48),Z3644⟩,⟨Z406,(R u32 Z1503 32),Z2525,Z3864⟩,⟨Z695,Z1852,(R (R Z2804 u114 114) u126 126),Z3964⟩,⟨Z952,(R u48 Z2031 48),Z3321,Z4108⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1332 82),Z2294,Z3724⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),(R Z3895 u76 76)⟩,⟨(R u95 Z764 95),Z1894,(R (R Z2933 u59 59) u61 61),Z3991⟩,⟨(R u82 Z1008 82),Z2083,Z3399,Z4130⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1379 95),(R u62 (R u48 Z2332 48) 62),Z3789⟩,⟨(R Z560 u76 76),Z1769,Z2682,(R Z3918 u76 76)⟩,⟨(R u32 Z794 32),(R u98 Z1942 98),Z2989,Z4014⟩,⟨(R Z1071 u87 87),(R u34 Z2119 34),Z3524,(R Z1071 u87 87)⟩⟩,⟨⟨Z322,Z1424,(R u63 Z2399 63),Z3828⟩,⟨Z643,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3940⟩,⟨(R u18 (R Z900 u2 2) 18),Z1991,(R (R Z3119 u123 123) u128 128),Z4057⟩,⟨(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R Z2191 u59 59),Z3595,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1282,(R u48 Z2235 48),Z3665⟩,⟨(R u1 Z423 1),(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z722,Z1867,(R (R (R Z2881 u24 24) u55 55) u64 64),Z3970⟩,⟨(R Z966 u87 87),Z2043,Z3328,Z4112⟩⟩,⟨⟨(R u1 Z205 1),Z1349,(R Z2302 u61 61),Z3756⟩,⟨Z524,(R u34 Z1715 34),Z2653,Z3899⟩,⟨Z778,(R Z1903 u97 97),Z2946,Z3996⟩,⟨Z1023,Z2094,Z3462,Z4145⟩⟩,⟨⟨Z275,(R u32 Z1395 32),(R u62 (R u48 Z2343 48) 62),Z3794⟩,⟨Z574,Z1780,(R Z2696 u114 114),(R Z3923 u76 76)⟩,⟨Z805,(R u98 Z1949 98),(R (R Z3016 u114 114) u126 126),Z4039⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3540,(R u18 Z1094 18)⟩⟩,⟨⟨Z333,Z1455,(R u48 Z2448 48),Z3832⟩,⟨Z650,(R u34 Z1813 34),Z2753,Z3945⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R u62 Z3194 62),Z4062⟩,⟨Z1227,Z2198,Z3615,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1247,(R (R Z2219 u111 111) u123 123),Z3620⟩,⟨(R Z377 u24 24),(R u95 Z1484 95),(R (R u48 Z2459 48) u64 64),Z3848⟩,⟨Z657,(R u98 Z1829 98),(R u62 Z2767 62),Z3953⟩,⟨(R u23 Z922 23),(R u48 Z2016 48),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4091⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1293 18),Z2252,Z3688⟩,⟨(R u65 Z443 65),(R u127 (R u95 Z1598 95) 127),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R Z748 u31 31),Z1881,(R (R Z2909 u119 119) u128 128),Z3977⟩,⟨(R u18 Z985 18),(R Z2063 u112 112),Z3341,Z4120⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3763⟩,⟨Z551,(R u98 Z1739 98),Z2670,Z3907⟩,⟨(R u48 Z784 48),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),Z4006⟩,⟨(R u23 Z1039 23),Z2103,Z3488,Z4156⟩⟩,⟨⟨(R u23 Z308 23),Z1403,(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨Z622,Z1791,(R (R Z2721 u55 55) u61 61),(R Z3930 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1962,(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3572,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1259,(R u48 Z2224 48),Z3637⟩,⟨Z401,Z1500,Z2499,Z3860⟩,⟨Z665,(R u98 Z1840 98),Z2783,Z3959⟩,⟨(R u23 Z935 23),(R u48 Z2025 48),Z3317,Z4103⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1323 82),Z2276,Z3718⟩,⟨(R u65 Z450 65),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),Z2623,Z3884⟩,⟨(R u95 Z756 95),Z1888,Z2921,Z3984⟩,⟨(R u82 Z999 82),Z2076,Z3380,Z4127⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1372 95),(R (R Z2328 u111 111) u125 125),Z3784⟩,⟨Z557,Z1764,Z2679,Z3913⟩,⟨(R u48 Z790 48),(R u98 Z1936 98),(R u62 Z2971 62),Z4010⟩,⟨Z1059,(R Z2114 u97 97),Z3498,Z4163⟩⟩,⟨⟨(R u23 Z317 23),(R u32 Z1411 32),(R u63 Z2394 63),Z3823⟩,⟨Z632,(R Z1796 u97 97),Z2732,(R Z3936 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1983 u55 55),Z3111,Z4053⟩,⟨(R u82 Z1121 82),Z2170,Z3589,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1274,(R u48 Z2230 48),Z3649⟩,⟨(R u1 Z417 1),(R u62 (R u32 Z1504 32) 62),(R (R Z2537 u97 97) u114 114),Z3866⟩,⟨Z719,Z1854,(R (R Z2805 u114 114) u126 126),Z3965⟩,⟨Z953,Z2034,Z3323,Z4109⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1334 82),(R Z2297 u61 61),Z3733⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u95 Z767 95),Z1898,(R (R Z2934 u59 59) u61 61),Z3993⟩,⟨(R u82 Z1009 82),Z2086,Z3445,Z4131⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1384 95),(R u48 Z2333 48),Z3791⟩,⟨(R Z561 u76 76),Z1777,Z2690,(R Z3919 u76 76)⟩,⟨(R u48 Z795 48),(R u98 Z1943 98),Z2994,Z4034⟩,⟨Z1076,(R u34 Z2122 34),Z3525,Z1076⟩⟩,⟨⟨Z328,Z1429,(R u63 Z2401 63),Z3829⟩,⟨Z645,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R u82 Z901 82),Z1997,(R (R Z3120 u123 123) u128 128),Z4059⟩,⟨(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R Z2193 u59 59),Z3596,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1285,(R u48 Z2236 48),Z3670⟩,⟨(R u1 Z424 1),(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z724,Z1874,(R (R (R Z2883 u24 24) u55 55) u64 64),Z3971⟩,⟨Z970,Z2044,Z3333,Z4114⟩⟩,⟨⟨(R u1 Z206 1),Z1355,Z2307,Z3758⟩,⟨Z525,(R u34 Z1719 34),Z2654,Z3901⟩,⟨(R u32 Z780 32),Z1905,Z2948,Z3997⟩,⟨(R u23 Z1025 23),Z2096,Z3463,Z4149⟩⟩,⟨⟨Z287,Z1398,(R u62 (R u48 Z2345 48) 62),Z3799⟩,⟨Z575,Z1781,(R Z2697 u114 114),(R Z3924 u76 76)⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R u98 Z1950 98),(R (R Z3017 u114 114) u126 126),Z4040⟩,⟨(R u18 Z1095 18),(R u98 Z2148 98),Z3542,(R u18 Z1095 18)⟩⟩,⟨⟨Z335,(R (R Z1469 u31 31) u61 61),(R u48 Z2450 48),Z3833⟩,⟨Z651,(R u34 Z1814 34),(R u62 Z2755 62),Z3947⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R u62 Z3195 62),Z4063⟩,⟨(R (R Z1229 u87 87) u96 96),Z2200,Z3616,(R (R Z1229 u87 87) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
