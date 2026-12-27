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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136355146301546) (lf 90119) (lf 90119)) (lf 92484965266054652776169490) (lf 14564368533) (lf 3309863)) (node (lf 927828394254614662) (lf 33539064487963) (lf 761933) (lf 3375457)) (node (lf 32437673631771) (lf 1646665) (lf 132506789159081) (lf 1966224)) (node (lf 10805821596) (lf 12322848423588720623630) (lf 2039929) (lf 16241680498))) (node (node (lf 2617434119) (lf 7852171315) (lf 118761685926086) (lf 3359035)) (node (lf 3422773267) (lf 4094124085) (lf 6376054863) (lf 3342697)) (node (lf 102814874558611) (lf 15638143177) (lf 129758144315562) (lf 1966104)) (node (lf 1482921) (lf 132505178595529) (lf 7852630077) (lf 117660227125306))) (node (node (lf 5033287691) (lf 31339772796951) (lf 5973286937) (lf 3293509)) (node (lf 1237015) (lf 614467) (lf 133606435250403) (lf 3375481)) (node (lf 121506840682651) (lf 120410416439435) (lf 132506990739664) (lf 10940039198)) (node (lf 12416524425) (lf 102158438002440724053245970) (lf 3449251) (lf 117661569302606))) (node (node (lf 1171471) (lf 828762948696850582) (lf 121510733439179) (lf 3277139)) (node (lf 100615985488019) (lf 56630151012359) (lf 128108608643239) (lf 3506559)) (node (lf 10805829775) (lf 14832738507) (lf 1099011914909499570) (lf 12483584058)) (node (lf 15906218155) (lf 1089990970954113170) (lf 3391773) (lf 126458467762266)))) (node (node (node (lf 1204359) (lf 133603213615283) (lf 1761367) (lf 3522863)) (node (lf 7674566190327676371080) (lf 1414163272303001626) (lf 121510733389981) (lf 3514795)) (node (lf 50029859659795) (lf 5973352521) (lf 1925227) (lf 10603446296)) (node (lf 352291) (lf 113813078204559) (lf 1693419988130267224) (lf 12214362166))) (node (node (lf 13355786375) (lf 4094074901) (lf 118211594469526) (lf 3522875)) (node (lf 14161191059) (lf 103916399665309) (lf 6241853473) (lf 3539307)) (node (lf 120409073885339) (lf 50033081294923) (lf 1639370194860933196) (lf 10940022812)) (node (lf 3691307015) (lf 132505178546321) (lf 208914994659388) (lf 128655343566906))) (node (node (lf 13624254603) (lf 1396146674501828630) (lf 136903762043093) (lf 3342663)) (node (lf 30238650343447) (lf 827477) (lf 827491) (lf 3539321)) (node (lf 8117288054694580748428) (lf 981897982156300426) (lf 63228563054643) (lf 113260301500446)) (node (lf 3959775243) (lf 118211795902611) (lf 3383707) (lf 128656685744206))) (node (node (lf 2080497671) (lf 3825655833) (lf 990912328639266970) (lf 3408215)) (node (lf 118208171532423) (lf 127007486189767) (lf 127008761233574) (lf 10604380190)) (node (lf 720663361889681550) (lf 15906513101) (lf 66528306159701) (lf 14362001443)) (node (lf 352295) (lf 7852433491) (lf 3440927) (lf 136354072559706)))) (node (node (node (lf 1335443) (lf 133603213598867) (lf 47834326425623) (lf 3326259)) (node (lf 936836693155217544) (lf 12550824107) (lf 121510263619740) (lf 3342691)) (node (lf 50031738707987) (lf 7047028745) (lf 1630362445917274154) (lf 12482723864)) (node (lf 1400995) (lf 114363102445710) (lf 136905641238745) (lf 12214640694))) (node (node (lf 11208417415) (lf 16443154611) (lf 5973401673) (lf 3440961)) (node (lf 12013756563) (lf 1532063) (lf 1585318752055656480) (lf 3482023)) (node (lf 120409073868947) (lf 99740291233316286277107722) (lf 132507057627309) (lf 113260167282716)) (node (lf 127005875314855) (lf 50033618231379) (lf 3187075) (lf 13825065027))) (node (node (lf 11476885643) (lf 101717107957927) (lf 1794139) (lf 3342667)) (node (lf 47830836371475) (lf 1745101) (lf 1892455) (lf 3391869)) (node (lf 1302559) (lf 5436448843) (lf 1666395090623021106) (lf 126454441230366)) (node (lf 102815948431499) (lf 133605361377491) (lf 3293463) (lf 119861129461846))) (node (node (lf 87420906365067) (lf 8120639541) (lf 1810525) (lf 3211609)) (node (lf 963857191810515078) (lf 127007083520135) (lf 1621361843598295112) (lf 12483428410)) (node (lf 2214846489) (lf 15906480269) (lf 8121131093) (lf 1335397)) (node (lf 1466419) (lf 6241820693) (lf 3178789) (lf 16241279077)))) (node (node (node (lf 2617319431) (lf 8929061900174174208146) (lf 12617996332616565440534) (lf 3473719)) (node (lf 3422724115) (lf 1548349) (lf 778271) (lf 3539303)) (node (lf 87421711769747) (lf 13490512009) (lf 130307900137643) (lf 14630469656)) (node (lf 1384611) (lf 5436465225) (lf 136905573990584) (lf 133053121708086))) (node (node (lf 1138699) (lf 16443220149) (lf 66526426882073) (lf 3178821)) (node (lf 10182981059645553156114) (lf 499745) (lf 63229100089443) (lf 3539315)) (node (lf 1286173) (lf 129207314784459) (lf 16175169768) (lf 16107405340)) (node (lf 1035920284480454790) (lf 50033618214931) (lf 3285391) (lf 15704342595))) (node (node (lf 86321394720907) (lf 101717107859607) (lf 12765570287955625001034) (lf 3539279)) (node (lf 47832447049751) (lf 56630151028807) (lf 1612345848116297766) (lf 3383707)) (node (lf 10551960966121102950414) (lf 5436448781) (lf 133605898215603) (lf 136350046027806)) (node (lf 837764100167843978) (lf 1089990970954121427) (lf 3522841) (lf 16107880534))) (node (node (lf 113810124972175) (lf 136901614297257) (lf 6241869853) (lf 3473755)) (node (lf 84628054252200188107210772) (lf 127008023044231) (lf 136904835915977) (lf 14630912090)) (node (lf 2214830105) (lf 44535523139599) (lf 136905641320629) (lf 15704809578)) (node (lf 32439284424723) (lf 16443416787) (lf 3309861) (lf 133056342933606))))) (node (node (node (node (node (lf 155659) (lf 16242311282) (lf 155659) (lf 155659)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3162411)) (node (lf 114908697059469) (lf 33539064422427) (lf 6241755165) (lf 3408225)) (node (lf 50029859676187) (lf 5436416071) (lf 1080992019110232232) (lf 16241524850)) (node (lf 10805821584) (lf 12322848423588720590862) (lf 66528306077785) (lf 16643981347))) (node (node (lf 4764917767) (lf 4094107701) (lf 972895731106496662) (lf 3391803)) (node (lf 5570256915) (lf 4094124061) (lf 6376054815) (lf 3359083)) (node (lf 120407060603027) (lf 14564270217) (lf 129207784521898) (lf 16241279000)) (node (lf 1482925) (lf 114912858284177) (lf 7852499005) (lf 119859250413626))) (node (node (lf 2885902347) (lf 31339772698647) (lf 8120901657) (lf 3342661)) (node (lf 17044108140563) (lf 680003) (lf 128658297348258) (lf 3424633)) (node (lf 121508719763613) (lf 129206509461643) (lf 1990771) (lf 100066161770526)) (node (lf 15637881001) (lf 102158438020455122562727954) (lf 3482023) (lf 119860592590926))) (node (node (lf 2080497675) (lf 1515577) (lf 121510733373595) (lf 3293523)) (node (lf 118208171532435) (lf 98530627489893313900199942) (lf 127558852821190) (lf 3539327)) (node (lf 10671579287) (lf 15906480331) (lf 133605831098546) (lf 1335363)) (node (lf 12684992653) (lf 1744981) (lf 3490077) (lf 128657491050586)))) (node (node (node (lf 1335431) (lf 133602810945683) (lf 48934106587207) (lf 3162419)) (node (lf 936828446616682632) (lf 1414163272302936090) (lf 121510666338508) (lf 3539297)) (node (lf 32437673615371) (lf 7047094345) (lf 59930565173323) (lf 286744)) (node (lf 417827) (lf 114363102478534) (lf 1693419988130267192) (lf 113261912113206))) (node (node (lf 10134610055) (lf 7852236853) (lf 1777753) (lf 3350935)) (node (lf 10403111059) (lf 103916399599773) (lf 6241787937) (lf 3244397)) (node (lf 120407194820755) (lf 58829979639883) (lf 132507057873101) (lf 100066027552796)) (node (lf 6912663591) (lf 941365585509941392) (lf 208914457788476) (lf 16107651130))) (node (node (lf 10403045515) (lf 1396146674501730326) (lf 136903762043081) (lf 3162443)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 860261) (lf 3187075)) (node (lf 8117414157133615939732) (lf 1053955576194228362) (lf 1666395641519816786) (lf 117658348077086)) (node (lf 7181131819) (lf 133605361361107) (lf 3178773) (lf 16107814990))) (node (node (lf 43432789794823) (lf 8120639543) (lf 120960977617050) (lf 3424599)) (node (lf 118209782210711) (lf 113812943986823) (lf 1908841) (lf 1179683)) (node (lf 1318945) (lf 14027432077) (lf 66528306159669) (lf 14362632278)) (node (lf 352271) (lf 7852466261) (lf 3473695) (lf 15435874405)))) (node (node (node (lf 89070240874630) (lf 6863008549520194945170) (lf 12617996333166656897094) (lf 3359031)) (node (lf 1204243) (lf 12550824091) (lf 778331) (lf 3359079)) (node (lf 50031738707979) (lf 14027399367) (lf 1630361895557480490) (lf 548888)) (node (lf 1466531) (lf 113813011087502) (lf 136904835801273) (lf 126456051843126))) (node (node (lf 13355901063) (lf 12685090997) (lf 8120901719) (lf 3506497)) (node (lf 14161240211) (lf 1499295) (lf 1585318752055590944) (lf 3359091)) (node (lf 120409073868939) (lf 120410416455883) (lf 130307833036972) (lf 117658213859356)) (node (lf 127004935774343) (lf 63227757764691) (lf 3195139) (lf 14362001475))) (node (node (lf 13624369291) (lf 101717107957911) (lf 51133398278219) (lf 3359055)) (node (lf 47832446984211) (lf 14228750536) (lf 57731273482279) (lf 3416479)) (node (lf 17044242358287) (lf 6241755211) (lf 134706483716307) (lf 128653464518686)) (node (lf 129205167038635) (lf 120410953375891) (lf 3375385) (lf 14362124374))) (node (node (lf 113809185431691) (lf 8120639513) (lf 6241869909) (lf 3359067)) (node (lf 963870386419851410) (lf 127008023109831) (lf 136905372803303) (lf 1179715)) (node (lf 2214846489) (lf 8707854109071898132620) (lf 8121131061) (lf 15435874339)) (node (lf 32439284441139) (lf 7852433429) (lf 3195173) (lf 16643981413)))) (node (node (node (lf 1543626759) (lf 1482805) (lf 119311441748167) (lf 3506487)) (node (lf 1812127763) (lf 4094124085) (lf 6376087639) (lf 3178857)) (node (lf 87421711769739) (lf 14564335817) (lf 129207851638955) (lf 827416)) (node (lf 1417379) (lf 1513254010252525640) (lf 1121530463204868280) (lf 136351656640566))) (node (node (lf 1006739467) (lf 16443154581) (lf 8120901717) (lf 3195205)) (node (lf 117108525670547) (lf 466977) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 51131384569877) (lf 120410282221707) (lf 132506990739664) (lf 133051376877596)) (node (lf 12416524455) (lf 63227757748243) (lf 3293443) (lf 1966147))) (node (node (lf 95117487743115) (lf 12282388631) (lf 12765570287955625000986) (lf 3244369)) (node (lf 47832446984199) (lf 56630687899719) (lf 1612345848116068390) (lf 3408255)) (node (lf 10551960965571011592206) (lf 7315628109) (lf 134156727894226) (lf 12214255651)) (node (lf 1053936882281627786) (lf 981902380739747986) (lf 3162395) (lf 133055269191766))) (node (node (lf 113810124955787) (lf 101717040857256) (lf 6241869853) (lf 3490139)) (node (lf 84628054252200188107210760) (lf 963883583378350214) (lf 136904835915945) (lf 1179749)) (node (lf 270365) (lf 44535523106831) (lf 134706483601589) (lf 1966115)) (node (lf 63225878470707) (lf 14295916693) (lf 3326245) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644964472) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 92487031319405306755432466) (lf 14832803989) (lf 3309867)) (node (lf 114909770817677) (lf 32439015923739) (lf 761885) (lf 3440993)) (node (lf 50031738724379) (lf 5973286983) (lf 1117020816129196200) (lf 16644178040)) (node (lf 1335331) (lf 12322848423038629232654) (lf 66528305946681) (lf 16644333688))) (node (node (lf 4765048839) (lf 3825639445) (lf 118761685926038) (lf 3473723)) (node (lf 5570453523) (lf 499765) (lf 6375989279) (lf 3391851)) (node (lf 102814874558603) (lf 15638012041) (lf 1941613) (lf 16643981336)) (node (lf 98967590600866) (lf 132505178595473) (lf 208914994790492) (lf 12483076154))) (node (node (lf 5033385995) (lf 30239992635415) (lf 66526426767385) (lf 3162439)) (node (lf 30238247673875) (lf 811075) (lf 133056343859362) (lf 3449251)) (node (lf 121508719730829) (lf 129207314768011) (lf 64329148555315) (lf 102265185058846)) (node (lf 15637749897) (lf 120410953392339) (lf 3514795) (lf 13825253454))) (node (node (lf 43432789794827) (lf 3825655861) (lf 120410684874907) (lf 3342675)) (node (lf 118209782145171) (lf 98531217785703672605851654) (lf 127558852821158) (lf 1179672)) (node (lf 10671579279) (lf 13758980237) (lf 2007157) (lf 13825064995)) (node (lf 15906349229) (lf 5973385299) (lf 3359007) (lf 16107913306)))) (node (node (node (lf 1204363) (lf 133603213631667) (lf 48934106587159) (lf 3277107)) (node (lf 936836693155233932) (lf 1414162721943142426) (lf 121510666338460) (lf 3162467)) (node (lf 50029859659787) (lf 5436416009) (lf 1630362445917470794) (lf 1335320)) (node (lf 811043) (lf 936862535504150670) (lf 1693419988130136120) (lf 117659958689846))) (node (node (lf 11208351879) (lf 12416622771) (lf 5973401685) (lf 3375425)) (node (lf 12013723795) (lf 103916332548268) (lf 5973352481) (lf 3309933)) (node (lf 120407194820747) (lf 50033081278475) (lf 132507057873069) (lf 102265050841116)) (node (lf 6912532487) (lf 1080978823225868432) (lf 3129438) (lf 133053390143546))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 119311374647496) (lf 3244363)) (node (lf 47832447000599) (lf 1679561) (lf 893029) (lf 3219847)) (node (lf 8117414157133615939724) (lf 1053962173263995018) (lf 1666395641519816754) (lf 119857371365406)) (node (lf 7181000715) (lf 120410819158163) (lf 3277077) (lf 133054732320846))) (node (node (lf 5301723143) (lf 66524279136281) (lf 120960977551514) (lf 3490135)) (node (lf 118209782145159) (lf 127008023060679) (lf 66527500755017) (lf 1335440)) (node (lf 18144022470681) (lf 15906611405) (lf 7852679253) (lf 14630469667)) (node (lf 319503) (lf 5973385237) (lf 3490079) (lf 15704342629)))) (node (node (node (lf 1105927) (lf 8929061901273753084066) (lf 12617996333166656897046) (lf 3408183)) (node (lf 1543675923) (lf 12550758555) (lf 778327) (lf 3424615)) (node (lf 85232590831888008332066826) (lf 14564270279) (lf 130307900334283) (lf 13825064984)) (node (lf 1859747) (lf 1712209) (lf 136905574121688) (lf 128655075131446))) (node (node (lf 13356032135) (lf 16443187381) (lf 5973401625) (lf 3522881)) (node (lf 14161436819) (lf 12483739806) (lf 1585318751787155488) (lf 3391859)) (node (lf 6862900449933387776138) (lf 129206509478091) (lf 131957301805228) (lf 119857237147676)) (node (lf 127005875298439) (lf 63228026200147) (lf 3227907) (lf 14630469699))) (node (node (lf 13624500363) (lf 12416639143) (lf 51133398278171) (lf 3457359)) (node (lf 30238650327047) (lf 1630279) (lf 56631493189671) (lf 3539325)) (node (lf 10551960966121102983190) (lf 6241787981) (lf 134706483716275) (lf 16107421726)) (node (lf 129204227498123) (lf 133605092909203) (lf 3424537) (lf 126458199326806))) (node (node (lf 87420906365063) (lf 11511308765289750364184) (lf 6241869901) (lf 3391835)) (node (lf 963870385950048390) (lf 118211393151111) (lf 132506789404873) (lf 13825605710)) (node (lf 270367) (lf 1695823) (lf 112434528969722038816768052) (lf 15436374118)) (node (lf 63225610018867) (lf 14564368595) (lf 3227941) (lf 128658296356966)))) (node (node (node (lf 2617368583) (lf 3825639475) (lf 119311441748119) (lf 3522871)) (node (lf 3422740499) (lf 4094124061) (lf 6376087631) (lf 3211625)) (node (lf 102815008792731) (lf 15638077641) (lf 129758144512202) (lf 15435874328)) (node (lf 1482915) (lf 132505178595533) (lf 136904768684216) (lf 12482797626))) (node (node (lf 1812062219) (lf 1499191) (lf 5973385241) (lf 3227973)) (node (lf 117110136348821) (lf 175925887434784) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 85837127663781805736280084) (lf 129206375243915) (lf 16175169744) (lf 136349911810076)) (node (lf 11342766217) (lf 63228026183699) (lf 3326211) (lf 16241279043))) (node (node (lf 95118293082253) (lf 100617327796375) (lf 12765570287955624935450) (lf 3260753)) (node (lf 84022336846697872777953286) (lf 56630687948871) (lf 1612345298024710182) (lf 3441023)) (node (lf 10805829787) (lf 7315496973) (lf 134156727894194) (lf 12215148598)) (node (lf 12684992683) (lf 1089988771796639890) (lf 3244315) (lf 136353804124246))) (node (node (lf 113810124955783) (lf 1531963) (lf 761941) (lf 3539291)) (node (lf 1269787) (lf 1035941177416278150) (lf 136905372803273) (lf 15436218470)) (node (lf 270361) (lf 43435743043599) (lf 134706416484532) (lf 1966243)) (node (lf 63225610002451) (lf 14832836821) (lf 3162407) (lf 16108044394))))) (node (node (node (node (node (lf 1138823) (lf 136355683172466) (lf 1138823) (lf 1138823)) (lf 133602945179827) (lf 16443416725) (lf 3457327)) (node (lf 720655664502898824) (lf 1414163272303001642) (lf 121510733455517) (lf 3490145)) (node (lf 32437673615379) (lf 7047028807) (lf 1117024664621220008) (lf 10469212184)) (node (lf 319523) (lf 114912858300615) (lf 66527500640313) (lf 102266795671606))) (node (node (lf 10134560903) (lf 7852204085) (lf 118761685827734) (lf 3506491)) (node (lf 12013707411) (lf 499741) (lf 6241853521) (lf 3457387)) (node (lf 120407060603019) (lf 1663051) (lf 7315742797) (lf 86871887822876)) (node (lf 1368103) (lf 132505178579089) (lf 208914994790460) (lf 126456320278586))) (node (node (lf 11476770955) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 17044108140551) (lf 630857) (lf 133056612294818) (lf 3506553)) (node (lf 6936696433977169445004) (lf 1053962173398221003) (lf 64329148424243) (lf 10603749406)) (node (lf 1400875) (lf 133605092925651) (lf 3547567) (lf 126457662455886))) (node (node (lf 5301723147) (lf 66524279136309) (lf 120960977617098) (lf 3359063)) (node (lf 100615985488007) (lf 118211393167559) (lf 127558852591782) (lf 10470162460)) (node (lf 10671546511) (lf 14832771277) (lf 8121131123) (lf 13825761358)) (node (lf 15906218125) (lf 6241820755) (lf 3408159) (lf 133055537627226)))) (node (node (node (lf 1335435) (lf 133602945163411) (lf 48934106488855) (lf 3309875)) (node (lf 936836693155233928) (lf 12685107379) (lf 121510666272924) (lf 3309923)) (node (lf 50031738740763) (lf 7047159881) (lf 1630362445917470762) (lf 12214255640)) (node (lf 1368227) (lf 114363102478478) (lf 1693419987324829752) (lf 119858981978166))) (node (node (lf 13355835527) (lf 12685058227) (lf 66526426882133) (lf 3408193)) (node (lf 14161207443) (lf 1532087) (lf 1585318752055656528) (lf 3285391)) (node (lf 120409073901723) (lf 99740291179273090748661770) (lf 130307900154029) (lf 10469531676)) (node (lf 10847144912192639614982) (lf 1728595) (lf 3162371) (lf 136351925076026))) (node (node (lf 13624270987) (lf 12416639155) (lf 136354006204616) (lf 3293515)) (node (lf 30238650327059) (lf 1745097) (lf 958565) (lf 3375485)) (node (lf 8117414155484147122316) (lf 1679437) (lf 1666395641519685682) (lf 10604027934)) (node (lf 10994736881380117200906) (lf 133604958691475) (lf 3211543) (lf 136353267253326))) (node (node (lf 5301854223) (lf 3825639449) (lf 120410617757850) (lf 3539287)) (node (lf 819742003734659206) (lf 118210990497927) (lf 1621353597059760200) (lf 12214992950)) (node (lf 2214846493) (lf 14832738445) (lf 7852679221) (lf 14631067738)) (node (lf 166029074677774) (lf 7852499029) (lf 3522847) (lf 1966181)))) (node (node (node (lf 1006706695) (lf 8929043885775664726162) (lf 12617996333166656798742) (lf 3424567)) (node (lf 1812111379) (lf 846779546229620890) (lf 778319) (lf 3457383)) (node (lf 85232590957988797898440714) (lf 15638012103) (lf 130307900334251) (lf 14362001432)) (node (lf 160535408967714) (lf 5436465229) (lf 136905574121656) (lf 16107618358))) (node (node (lf 109962438189190) (lf 12685058197) (lf 66526426882121) (lf 3547567)) (node (lf 7748434236364146507923) (lf 499769) (lf 1859683) (lf 3424627)) (node (lf 8043618172539877081226) (lf 113813212455051) (lf 132506990739664) (lf 128653330300956)) (node (lf 819747502366670982) (lf 63228026216531) (lf 3260675) (lf 15435874371))) (node (node (lf 7453250302387237781643) (lf 12416639127) (lf 50033349713947) (lf 3490127)) (node (lf 47830836371463) (lf 47834058006599) (lf 1612345848116297798) (lf 3359103)) (node (lf 10551960966121102983182) (lf 7315529805) (lf 134706483585203) (lf 133051511095326)) (node (lf 129205167022219) (lf 133605361344659) (lf 3490073) (lf 128657222615126))) (node (node (lf 113809185431687) (lf 136901614297269) (lf 761947) (lf 3440987)) (node (lf 963870386419851398) (lf 127007486173319) (lf 132506789404841) (lf 14362476630)) (node (lf 2214830105) (lf 44535523139655) (lf 136905641320661) (lf 15704342563)) (node (lf 63225878454323) (lf 14832804051) (lf 3260709) (lf 16108011622)))) (node (node (node (lf 4764852231) (lf 4094074931) (lf 118211661586583) (lf 3211577)) (node (lf 5570224147) (lf 499771) (lf 6376087583) (lf 3309929)) (node (lf 120407194837147) (lf 14027399305) (lf 129758144512170) (lf 15704342552)) (node (lf 1417385) (lf 114912858316945) (lf 7852630109) (lf 113262180548666))) (node (node (lf 2885804043) (lf 31339772796967) (lf 8120901705) (lf 3260741)) (node (lf 116560313360530) (lf 581699) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 85837127663781805736280076) (lf 129207314800843) (lf 16175136976) (lf 10603487262)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3350935) (lf 16643981379))) (node (node (lf 112710479126669) (lf 12282290327) (lf 12765570287405265141786) (lf 3162451)) (node (lf 84023517546404981246148614) (lf 47834057990151) (lf 128108608643271) (lf 3473791)) (node (lf 10805829783) (lf 14027432139) (lf 134156727763122) (lf 12482723875)) (node (lf 11611234445) (lf 1089990970819895442) (lf 3293467) (lf 14630559834))) (node (node (lf 711647915559436422) (lf 33539064487979) (lf 6241820701) (lf 3318163)) (node (lf 17044376608779) (lf 1035945575462789254) (lf 136905372803241) (lf 15704653930)) (node (lf 88521357631633) (lf 12322848423588720623686) (lf 136355885252788) (lf 16241279011)) (node (lf 63225878437907) (lf 16443449557) (lf 3211559) (lf 133056611369066))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdfa404c3d10841 0xb1426b480b892e 0x63426c480d857e 0xc6c169480f830e) (w 0xe4c189838e9023 0x1a4e36c86929027 0x18b440ac6d90bc9 0x1c7240cc155102f)) (q (w 0x110c390481b8886 0x43c0aa481d900a 0x20861cf838e903f 0x1fea31ac5c70c69) (w 0x1b14361481b9036 0x138a412c6311047 0x1b1434248278982 0x12d4361c6c31053))) (q (q (w 0x126425a482b8b1a 0x2054340482d82ea 0x172436b85ac905f 0x20ce36c86c09063) (w 0x1a0436bc6d90dad 0x12d441bc5ad106b 0x188636c86209073 0x170c34b483b8d02)) (q (w 0x1b0241fc4dd107b 0x21062d686d78dae 0x184a421c6c10b15 0x110c38b48339066) (w 0x211e19f8466908b 0x2042424c1bf0a0d 0x21361c8884b86be 0x213e1cf83a305a5)))) (q (q (q (w 0x17ba428c33705a5 0x1b842d648538b8e 0x16b42e386e290ab 0x1ac42f545ef8bde) (w 0xa7439c48578c0e 0x216e065871890b3 0x1f4242ec2d50721 0x55a42fc493092a)) (q (w 0x218e0ba8861821e 0x1d32426c84d0725 0x4a432c4930932 0x182a433c1930422) (w 0x80c2f8860b8d96 0x9ac1234869832e 0xc4c18d842690d7 0xbf41ce82d290db))) (q (q (w 0x3240ac486f8626 0x8b4109487182e6 0x21d6310862c90e7 0x5d414f82bd050e) (w 0x21e61fa884a90ef 0x21ee36886d30d05 0x1b3a43ec76b0025 0x1a24343487f8b92)) (q (w 0x1952440c6330d0f 0x220e36f86558d62 0x185a32bc6890cad 0x21fc2f245c18b82) (w 0x185e41784b28bcb 0x21fe36886d30c5d 0x4a442c49b0e99 0x19ca443c123024e))))) (q (q (q (q (w 0x222e34088898db2 0x188a446c5c50c4d 0x223433d46238da6 0x1d8444387a2911b) (w 0x1dbe3b78012910f 0x221c0948121024a 0x1d863b08012910f 0x17ec16585bf0c85)) (q (w 0x2246179838a911f 0x181a36ec6dd0b59 0x128c3e048938b86 0x12843a548958e92) (w 0x184a44ac895094a 0x20942c646138db2 0x2266309862c912f 0x7c4144489b8496))) (q (q (w 0x92c2e2861a913b 0x1b14335489f8bda 0x105c451c5e91143 0x199e36c8666914b) (w 0x17042f448a78d82 0x1d763ae80129153 0x16b430386b10dbd 0x18262e386088c0f)) (q (w 0x1e34455c26b0fb9 0x1e34219879a915b 0x22c636986d0915f 0x17ca2e2c5c50bd9) (w 0x17b60cb861f0d9a 0x17dc10285b90c19 0x17de3b581a48b73 0x17ea30fc6390595)))) (q (q (q (w 0x190c2dfc1970b7e 0x11aa112c2cb044a 0x12543d045fb815e 0x22ce1e984248ed7) (w 0x194a45ac4c10a3d 0x22de34086538db2 0x19a445cc6d30ce9 0x22ee32a85ea8cd3)) (q (w 0x22f63ec84f30fa9 0x1d2a452c8a502b1 0x127c3e84885910a 0x119a442c8850946) (w 0xedc3f048bf8682 0x1fcc2f682749183 0x17b63b3801284eb 0x1d9e24a84990e95))) (q (q (w 0x1d4a461c4990ea1 0x12643ab88c58972 0x232624c8740918f 0x6e2465c3c90849) (w 0x6fc29f41b9831e 0x1b8634486e0919b 0x14fa467c5ef02b1 0x234e18d88d18642)) (q (w 0x23560298521098d 0x1a8a46bc3690a69 0xbdc1c846a38db2 0xa8c0e5828a91b3) (w 0x23761d7846e91b7 0xd3235bc6c50d6d 0xe441c988df86be 0x1ace36c86b291c3)))))) (q (q (q (q (q (w 0x11ac23783610695 0x238e03c86f88db3 0x239624b84930f86 0x239e2d4887f0579) (w 0xb4a474c6a30d9d 0xe541c848eb878a 0xaf443a828891db 0x23c60be871691df)) (q (w 0x17c4479c6cb0b5d 0x73447ac197000a 0x23e62b4858c91ef 0x1e7c3a280790de1) (w 0x23f6221858c91f7 0x1ad247fc5670eb1 0x72c0f746b58da6 0x240e193850c9203))) (q (q (w 0x12482c2690e2d 0xbfa2d7c5b10b5e 0xcc1c845b18626 0x24262b3854e920f) (w 0x242e12588330b1d 0x16c61c985b1071d 0xaf2486c2730e2d 0xfdc248490f920a)) (q (w 0x9a413587249223 0x24560e587ae9227 0x1e2a48bc4970f99 0x125c3e14919892e) (w 0xb54211491b8926 0x247613687088847 0x18a248fc3a105a5 0x14942d545c78b8e)))) (q (q (q (w 0x16a2490c51d0c53 0x23f2491c4850546 0x6ac26e48fd84da 0x13160ca84c4924b) (w 0x148a2e1c5c30c31 0xe4a30cc05100a6 0x13c2914927867e 0x12543e04929809a)) (q (w 0x125c42f833f1257 0x125c24c8748925b 0x24c6432833f125f 0x7ec477c29d11dd) (w 0x24d624c87089267 0x24aa49bc1fb0aa1 0xf4c237492b892e 0x232400949398262))) (q (q (w 0xaf444c82489193 0x24ee098846a9133 0x1a9a49ec4990ea5 0x170c34b493f8d62) (w 0x1a5e26e82470b87 0x14424a0c1fb0511 0x1b4c35249438396 0x185628986150d4b)) (q (w 0xf724a2c4970bd9 0xe841c8494787f2 0x252e2e382869293 0x1e8a4a6c1ab048d) (w 0x124c3f0494f8926 0x254e24b87c692a3 0x18e432fc6cb0cbd 0x192e365864a92ab))))) (q (q (q (q (w 0x16aa4abc33f08dd 0xc5417e48e991d2 0x109a4acc429084a 0xf44237495b85ce) (w 0x1a56362869492bb 0xe3a4afc2f30725 0xff416949618096 0xd9c436842512c7)) (q (w 0x259e173838a92cb 0x11aa4b4c3150849 0x21e4213496b86c2 0x25b617a842890f3) (w 0x25be16983fd08d5 0x15f24b8c3f705a5 0x25ce2ca859d046a 0x25924bac4390b19))) (q (q (w 0xb9c236836712e2 0x25e60cf827a92ef 0x170e26d85c30495 0x140a4bdc22d04f5) (w 0x25f62ca85990386 0x16aa386c70d0025 0x18e22e4c5c90d9e 0x18e6165800511e6)) (q (w 0x23ce0f981f911e9 0x4a4bfc2390afd 0x223c0cb41998332 0x260605780f4911f) (w 0x123624682d1091d 0x156a247c3d10849 0xf2c23589838806 0x261e19f838a930b)))) (q (q (q (w 0x26262ca81c30b31 0x65a4b4c9690851 0xdbc04545b98b72 0x25ac237498b86ce) (w 0x128c065815492d7 0x263e1068562931b 0x16324c8c6d30bcd 0x159c36bc5ad0dae)) (q (w 0x265641b84b09327 0x11644cbc8b90db5 0x124c23b89998b5a 0xca419686389337) (w 0xc7418984e6933b 0x2686260855a933f 0x11ac23380530695 0x92445481589347))) (q (q (w 0x269e15382bc934b 0x19ca44bc8970579 0xda2e4c4590b92 0x704339c0290632) (w 0x26ae279853e9353 0x18e233ac9910ce9 0x16b24c8c3b90762 0x13ac29f46df8dbe)) (q (w 0x26be139858f135b 0x116435386b10cf1 0xb4a353c32b0a26 0x1ac646985390a62) (w 0x552417c82f0969 0xf141a449b18202 0xbcc21449b385a6 0x26de23b845c936b))))))) (q (q (q (q (q (q (w 0x12c24b0c05312c1 0x19424dcc45b1116 0x1419785bd0c56 0x26f603c83909377) (w 0x26fe25a88b706fd 0x19ae33588290961 0x1392414c82f02a9 0x27060d8882f89ee)) (q (w 0x26524e1c3990969 0x1b8433649c588ee 0x17bc40f46e18b5a 0x272636d85ac938f) (w 0x1b6a4e5c4851329 0x1b462d686d10da6 0x190c16546db8b4a 0x20ba4e6c3970c87))) (q (q (w 0x6ce0d285350366 0x16aa2f7c5ef02a9 0xa7c0be82bd10fe 0x19b6344866c905f) (w 0x1b8a43fc1d710cd 0x16b414689cf8b8e 0x274e31a89a693a3 0x18dc30e49d58d16)) (q (w 0x16b412486e30c3b 0x1084019842493af 0x276e0be899493b3 0x27761c7802f0715) (w 0xbd44efc02b0725 0xa8c14449e192da 0x276417e842093c7 0xe2c4ee82fe93cb)))) (q (q (q (w 0x9e613c859c93cf 0x104a4f4c0d902a9 0x228420a49eb8dc2 0x6ec2ce49ed8d0a) (w 0x13924f7c4fb09ca 0x15724f8c4fb0362 0xb2a4f9c579040e 0xd417d463d8c7a)) (q (w 0x27de27189f589ca 0x13a24fcc2f709d1 0x1652424c4e31092 0xb41c849fb89e6) (w 0xa36087828c93fb 0x16a24ffc33513cd 0x81c2af4a018aca 0x43c22e4a038af2))) (q (q (w 0x190632082ca940b 0x15fa503c49f0b59 0x28262ad85630462 0x1622420c8410b1d) (w 0x13c426b4a0b8d86 0x25564aa82ca941b 0x11ba33dc6890cf5 0x273c2d64a0f8266)) (q (w 0x284627584d6939f 0xa22509c0d90491 0x275425849cf939e 0x147402a834893ab) (w 0x20d42594a158a3e 0x116a41ac477140e 0x10824cbc5ad132e 0x13cc29b4a0785e6))))) (q (q (q (q (w 0x220e44185ac942f 0x862261c1950985 0x63c0db42198326 0x131e0ca84c6836f) (w 0x76210bc193042d 0x6440ed41d98322 0x8560c9821483b7 0x21ca109c1930425)) (q (w 0x132c27748738326 0xcc6160833089df 0x73a197c2c1065d 0x132c27841cf8312) (w 0x15d6267857489e3 0x80a102c18b0409 0x62c10042038316 0x14a626685288403))) (q (q (w 0xefa1e1c2c30785 0xb0c1e043bf8586 0x6be0c381ae8783 0xb8a172c2bf05c9) (w 0x63425e42e3857e 0x12ee0c684ba897b 0x21c225fc18d097d 0x127c40f48718932)) (q (w 0x26de24989b6903f 0x21a2431c49910c5 0x1e0c13a48698316 0x26ee16089ba84eb) (w 0x219246ac19511a9 0x62447b48e591ca 0x2676160899c91ef 0x27124dfc497137d)))) (q (q (q (w 0xb0c4c849c58926 0x20a624c88289323 0x20d24dcc4931371 0x2c0d948358932) (w 0x16ee2dd80048367 0x122dec5bd0009 0x16d400245b38b66 0x162db80048b6b)) (q (w 0x65a2dbc5f1032d 0x17d40cb45f18be6 0x65e2fc81968be7 0xb2a2fac63b0595) (w 0x1b8c2d642cb8c7e 0x178636985e08b5b 0x175a2eac6c50ba9 0x1a242f145d78d12))) (q (q (w 0x176631b85d88bc7 0x19122fcc6cb0d19 0x1b2c2ed46378d96 0x17f636585fc8bb7) (w 0x16ca301c6cb0c05 0x1b342f845b38d9a 0x17d636685f48be3 0x17ca2dac6bf0b69)) (q (w 0x1afc31e45f38d7e 0x18f6357865c8c77 0xb2a002c6af0009 0x19fc2e842cb8d5e) (w 0x177e33f85de8ba3 0x198a31fc67f0c9d 0x19fc2dd46458cfe 0x190633f86408b77)))))) (q (q (q (q (q (w 0x16f2308c62b0c21 0x63c00945bd8c56 0x6760ce8012831f 0x4a0cac1950025) (w 0x6440094185830a 0x64e0c980128323 0x4a0cdc19b0025 0x1dc4009462b8ec6)) (q (w 0x19763a080128c9f 0x4a331c7750025 0x1df4009467f8f02 0x1a3639480128d13) (w 0x4a357c7850025 0x1bb400946bf8ef2 0x2e00581a48027 0x692007c00f0349))) (q (q (w 0xb1425e40118022 0x12ee16284ba834b 0x69225ec2c5097d 0x132425d41a58992) (w 0x12f626484bc8977 0x235225fc4a313d1 0x54c1c246c580a2 0x228432a845f0832)) (q (w 0x272436e86df1172 0x1b360da82128d97 0x2d40c982f907b5 0x67c282853e8da7) (w 0x1bb629e86e38a66 0x21ca394c10513c5 0x2c0c9474184a6 0xa7415e4763801e)))) (q (q (q (w 0xf6c05a855c8ee3 0x1de61b6853c8eeb 0x223a3bec2d11411 0x20c4316478189da) (w 0x23562dd860e8f0b 0x10524f1c29f0511 0x279a453c58d114e 0xfdc4c149e98666)) (q (w 0x15741fc85629307 0xe1445d81569433 0x2876027834c9437 0x16f250fc3910716) (w 0x28860ac80d701a2 0x1a42511c57713f5 0x16f43324a258b7a 0x289e1d7855e8ccb))) (q (q (w 0x2672514c2f90851 0x1b442d443bd877a 0x229e06688a69457 0x14f23c2c7850579) (w 0x142c2d24a2d8a4a 0x28be45884590a96 0xaf2518c6550709 0x151c2d44a33902e)) (q (w 0x28de0f08534946b 0x28ee28e8a398a46 0x229a51ec0cd0829 0x190435648a784da) (w 0x1a7427746ad8a52 0x289425d45f18be2 0x28fe19f846c944b 0x225a520c06110b9))))) (q (q (q (q (w 0x19241724a438ace 0xcfc51d4a458b7a 0x292607e84be948f 0x1092525c4f313ed) (w 0x15942cc4a4d875e 0xbc2144a4f84c6 0xf064aa83c094a3 0x113a4aac32b1331)) (q (w 0x5f415e499985a2 0x108405783de94a7 0x1aac2944a55884e 0x1aae27a84e28a53) (w 0xbb452a4a5785da 0x130452b4a59859e 0xc5c189853694b7 0x14f418e853894bb))) (q (q (w 0xbe40da84e894bf 0x298e2608a0894c3 0xdfa532c4c10a39 0x16f2533c35506a6) (w 0xe0c1bf80410036 0x105c04f83c294d3 0xd142364a6b8826 0x11aa537c12714db)) (q (w 0x13bc2c44a71823e 0x29d6120820094e7 0x1a762fa869d14e5 0x15342a580a5077d) (w 0x14ac19c851c94ef 0x29ee1b2808894f3 0x113a514c0ed1451 0x10a41ff8a7d862a)))) (q (q (q (w 0x109a53fc0e50abe 0x16fc3504a8185aa 0x16a443d84b09507 0xaf444084b0950b) (w 0x25a412f84e6950f 0x2572544c2ed09ea 0x4cc5364a8b824e 0x2a362b2855c94db)) (q (w 0x2a3e274831709c9 0x28524f6c9ed0961 0x2a462608a6506c2 0x2662549c2f9084d) (w 0x185c0aa4999859a 0x11b405983dc8c2f 0x2a5e14f85a6952b 0x11ac2af80fd1139))) (q (q (w 0xd2400683da9533 0x2a7616e84129537 0x16a254fc3af0825 0x13d429f4aa18b0a) (w 0x2a960608a4c9547 0x2a32553c32708d9 0x71c1434a8d896e 0x122424382d29553)) (q (w 0x148c1b68a369557 0x15942cb4a378a3a 0x22c415e85a904c6 0x12cc34586830c6a) (w 0x2a4a556c9ab072a 0x3a42134aaf81d2 0x2ab62798aac9563 0x109a41bc8370965)))))))) (q (q (q (q (q (q (q (w 0x167c2864ab385de 0x12cc43d85aa956b 0x6da43dc4850546 0x2ade27284e3006a) (w 0x2ae6176844b084d 0x98c55dc42b0b31 0x25ca55ec2bd132a 0x2afe27989fb07f2)) (q (w 0x27bc2ce8255156d 0xe9c29b425589ca 0x34420c4ac18a56 0x14ac28e4ac38776) (w 0x2b1e27e82d2958b 0x2b26225844905a5 0x148c297805103b1 0x13e42714acb8a3a))) (q (q (w 0x2b3e0768a92959b 0x2b46271831513ed 0x25ca569c0cb1051 0x2b5627989fb0806) (w 0x20461fe83671021 0x2b5e16784fd12e5 0xa7c2d48a4f0579 0x2a5654a8466949f)) (q (w 0x11aa56cc29f0579 0x2ad453b4adb8246 0xdde50682dd06ee 0x98255ac4f304a9) (w 0xc744b94add83e2 0x1adc2a54adf859e 0x13ac26d4ae18dba 0x1662572c59515c7)))) (q (q (q (w 0xed41de4ae784ee 0x1b841db8a9c876b 0x1b862bc8ae6877b 0x158a54ec9ef156d) (w 0x130412a4ae787ae 0x2ba614f8aac84ab 0x84a551c31b1545 0x8b4058824f0526)) (q (w 0x2bae0648154845b 0x2bb61b6836308cd 0x2bbe16682d10899 0x119a578c36705a5) (w 0x8242af4af388e2 0x1dd42ad4af58af2 0x2bde00380ee8eeb 0x138a57cc52b05a5))) (q (q (w 0xc544f34afb85e6 0xfd44234afd8716 0x2c0619a82d295ff 0x26ec32482c705c9) (w 0x8c022809b0b7a 0x1054209845908b6 0x26ee0f081d88c93 0xcba581c3f905a5)) (q (w 0x211a197c61f0c96 0x28f2325c40307f2 0x1141974a3d886a 0x2c1e555846c960b) (w 0x2c262b781f50a99 0x1054209802305c9 0x19261db864885cb 0x2c2e16782e714a9))))) (q (q (q (q (w 0x148c586c04d071d 0xff457f4b0f8686 0x2b1619a8ac495ff 0x12c2588c5670b51) (w 0x151c12446c38d86 0x2c5606c81589627 0xb4a58bc21d10d1 0xb40db4b19879e)) (q (w 0x190435d85749637 0x2c761b089628d77 0x2c7e11583eb0d75 0x1092590c343071d) (w 0x156a591c3d501ca 0x2c9e1e38b258aee 0x2c7e2d58b1f0b49 0x2ca61eb813108dd))) (q (q (w 0x14da410c3351041 0xe74279889106c6 0x2cb619a838a9657 0x14fa48fc39d123d) (w 0xb4c1d08b2f89fa 0x259e1d089669663 0x952599c3d50849 0xb344ff425589e6)) (q (w 0x2cd61e5855a93ff 0xbcc4488a1d0721 0x2cde1738a1e943b 0x1b8e29e83630dc5) (w 0x192259cc36112e1 0x12c434086671112 0x2cee30682008c93 0xe4416a89ad09ad)))) (q (q (q (w 0x10a41c48468967b 0x1624185869c967f 0x2d061e6846a8d3b 0x27e25a1c1fb1131) (w 0x6d427349f9836a 0x2b6e1eb8ada968b 0x2d1e0da82f709cd 0x281a5a4c3f507bd)) (q (w 0x2d2e1798427015e 0x2d3605980ab1369 0x2d3e27183211091 0x2b32505ca0b0969) (w 0xda41694acd85d2 0x2d4e1b1838a96a3 0x5a25aac3b70829 0xedc2094b578232))) (q (q (w 0xb9c1ea842096b3 0x2236446828a96b7 0x269256bc54315ad 0x171c14549a58192) (w 0x2d7e30e824a96bb 0x2d86169836d0a6d 0x15f25b1c5910a6d 0x13044244b6587fe)) (q (w 0xc4057818e96cf 0x2dae17a842696d3 0x2db63cd84430e1d 0x4f41ac83ed0449) (w 0x12144ea4225827e 0x10a41c4846e87db 0x9cc3cd49d587a6 0x2dc622189c496df)))))) (q (q (q (q (q (w 0xd325b9c4c10a45 0x16aa5bac393073e 0x11941c94b778546 0x21325bcc96d05ea) (w 0x2df62138b7b87ea 0x1e6a5bfc96d05ea 0x9cc5434b818886 0x42c2de4a878886)) (q (w 0xa9415e4b83820e 0x89c2d44b8584e2 0x16ea5c3c2a5057a 0xaf25c4c109021a) (w 0x16725c5c29b04de 0x26a633989a9038a 0x2c008800f0eb9 0xffc1fa855a971b))) (q (q (w 0x2e46065870e971f 0xf6a5c9c4c1171d 0xda42904b9587ea 0x2e6626f8536972f) (w 0x2e6e23680b308cd 0x1162452c0cb1149 0x28e25cec4b11116 0xb4a51cca650982)) (q (w 0x2e4c5688b9f8642 0x219c5734ba18982 0x15e42ae4ba38eba 0x3407a4ba58412) (w 0x2ac4b0875c974f 0x2eae17482d29753 0x1d525d6c0770dd1 0x1c9a5d7c92f074a)))) (q (q (q (w 0x1cc1c74bb18546 0xe325d9cbaf125e 0x21925dac2f500ee 0x13ac29d4bb788de) (w 0x158c41e88c709ae 0x142446d84c30c4a 0x1b3c4914bb99186 0x157c14585650c42)) (q (w 0x2b2c29084c5038e 0xb4c1b68bb9127a 0x1c9c151846707fa 0x2c409184250e8a) (w 0x2edc07e80ab0262 0x1d541c582d505ce 0x24bc448886507a6 0x2322491c767175e))) (q (q (w 0x1d9c5da89231766 0xe42491cbaf125e 0x1b8a49ec2f500ee 0xf4c05584251592) (w 0xe44173893105e6 0x2ebc49e88c90666 0x219449183410ece 0x98c4e94bb3925e)) (q (w 0x1b8c59e85990d32 0xff4201872702f2 0x231c49a846b1556 0x130c19982d3130a) (w 0x2ecc17988c31262 0x23241e9839105ce 0x248c1a08baf127a 0x1b8e4328767125e))))) (q (q (q (q (w 0x2ac468833312dd 0x1b8c1c484290842 0x2ebc49e88c907a6 0x219449183410ece) (w 0x11a2371c755125e 0xe2c1c988110096 0x7ec2a647678682 0x230e1d0838a90cb)) (q (w 0x1ba2463c5650b35 0xda458746e38dc6 0x10845b484269193 0x13ac0d3890a91a3) (w 0x1b8a485c4e309d2 0x7a428746e38932 0x226613488989247 0x2bc2497c0ad0325))) (q (q (w 0x24c6237846d07ee 0x156c49ac2310425 0x237c1c849d38ac6 0x21e643c839091bf) (w 0xa74134889b0579 0x2bc61e989589137 0x158a5d7c3d10ac5 0x8c61e8855b0462)) (q (w 0xf4411882130ac5 0x2ed613487149767 0x1b8c096812b1289 0x25ac4b749459236) (w 0x3a4071876e92df 0x13a40df81b6976f 0x238c4264bb989c6 0x1b8c4da842707ea)))) (q (q (q (w 0x2eee42f891b05e6 0x65c0fc81a90b75 0x18745c582490496 0x72c28986a90c6a) (w 0x9a419383430fc6 0xe41c984b702fa 0x2edc0b38bb90e32 0x1e8c5dd80c101d2)) (q (w 0xbcc15982b10f1e 0x1f7c42f891b0dc6 0x1be25ddc7b50eda 0x10a25dec7e5074a) (w 0x2ef41c84b7d96fa 0x2f061348718977f 0x23a471c8e3177d 0x14fc37c8505038a))) (q (q (w 0x232282c7e5177a 0x2ef437c838f06ca 0xb9c47285051592 0x26a40474bbf91c6) (w 0x26a64728bbd0df2 0xb9c4d488e50a09 0x246c37188e3177e 0x109a282cbbb10be)) (q (w 0x238e17a896d07ea 0x144a282c4930a09 0x7ec44c48e5896e 0x2eee03e88d89353) (w 0x2ef6212896912dd 0x7242dd4bbf87a6 0x171c5e1c28b032e 0x1a5c34c81f903e6))))))) (q (q (q (q (q (q (w 0x147234bc1ab09ba 0x1b8a34cc5231376 0x1d437a416582ca 0x1bd24ddc4970dc6) (w 0x2ef41e985ed00e2 0x1f0428286e31376 0x59c0b28495092e 0x38c38641658dc6)) (q (w 0xbcc27449bb8e2e 0x2f1e0b386e2978b 0xb3419989310715 0x4ac4ea86f69793) (w 0x59403c84950a0a 0x1f40098bc70dc6 0x1b8c0b2807b00f2 0x2756134870c82cb))) (q (q (w 0x19fc4ea817b1265 0x1d8434681951766 0x1a5c4a94bc78eba 0x10a425b82d505f2) (w 0x24cc48b83d11766 0x2ed414e8919002a 0x24643cf873102f6 0x2de43e287b10eca)) (q (w 0xac41598497178e 0x5a4096811f01fa 0x1a5e37181650a0a 0x1254499c9050f19) (w 0x13724a9c6e30566 0x18845e14b7985aa 0xaf40f981f90c5a 0x5ec14e895311de)))) (q (q (q (w 0x1e343b58733002a 0x1da43d987d310fa 0x3f408f812d0d2e 0x1b8c0b482b30562) (w 0x1a5e0b284950a0a 0x18b427486a311c9 0xa740d582bd0faa 0xac43b581cb1136)) (q (w 0x1f5c19381790dc6 0x24ac2828393067e 0x2412477c165092a 0xe843804953892a) (w 0xa644d44bb58746 0xfec1e5814b0fb6 0x2ed455582d308d6 0xe445e4876b02fa))) (q (q (w 0x23bc399811f0562 0xc4019871712a6 0x3040b285050dc6 0x24c2399c4951256) (w 0x23be1c9838f0626 0x1e324a9c341025a 0x254c43e80e70e66 0x125428286e31256)) (q (w 0x1852073c69702ca 0x72c33f824b0972 0xac43b08bb304d2 0x1afc3ae81ab032a) (w 0x13a4193833f0cc6 0x254c0c781950726 0x226c555868c8c2b 0x58c3b0846b02fa))))) (q (q (q (q (w 0x107c33181ab0562 0x30430a82f305ce 0x3ac3ae84951376 0x93230ac0e912a6) (w 0x22437a47338b82 0x1241fe82d30646 0x11bc235896b1022 0x3a44a285ed0842)) (q (w 0x14140b28615092e 0xc8e34b86e301ce 0xb4a44cc29f1131 0x130c201889b85da) (w 0x11ac4b58323068a 0xf444ae8bb30abe 0x22640f881fb122e 0x1c54158879f02fa))) (q (q (w 0x18542f689451232 0x30407380eb01d2 0x125c28286e30d2e 0x69c4cf40e782ca) (w 0xba430e83910496 0x100c28982d30d52 0x158c2af84b70986 0x1f6c0fd88988647)) (q (w 0xcfc3eb81cb0646 0x25ac0be8269064e 0x1e3438b846f08d6 0x2b4057876b1256) (w 0x5a415880c101c6 0x594073812b0566 0x39e24a85050dc6 0x148a0b2c2f31771)))) (q (q (q (w 0x6b447a4323867e 0x185625c854a8a0b 0x1a5e073815d0dc5 0x1aa6073815f0dc5) (w 0x22661c789770725 0x153a4a2c15f01cd 0x124c38c49538d6a 0x26a60fd824692ef)) (q (w 0x26d25dac4930f1d 0x21e6179895f10f2 0x2f0e1fa841b1099 0x14f25e3c4930fc9) (w 0x21bc1c78bc986c6 0x2dfc5e38bcb85a6 0x2f0c4b4842910f2 0x2f3e24987e6979b))) (q (q (w 0x7c40fd84b70ac2 0x184c349824709ba 0x18b456c45618356 0x11241ff89130ac2) (w 0x2f0c21482d5179a 0xacc5da80e702d6 0x21e44a882b1129e 0xa7c4a745618dc6)) (q (w 0x25da5e6c6e30562 0x39c0b582bd04d2 0x9ac24987e892ef 0x91c0fd8bce97a3) (w 0x136c275859517a2 0x25dc31686130d26 0x253c1e383f9179a 0x2f2c0d586e30562)))))) (q (q (q (q (q (w 0x109421382d505ce 0x2dfc43c89510ac2 0x2f1c37182b3176a 0xb1426488f48ac3) (w 0x253e17984e68d27 0x1b8c073815f0ac1 0x2f0c4ad82d28ac3 0x22624a8cbbd078a)) (q (w 0x158435489510666 0xc5c21345618d2e 0x7a414346978642 0x184c31082470d53) (w 0x9a414e82bd0c5a 0x1bd40bf87150e62 0x125c3cf81fb02d6 0x245c15989190562))) (q (q (w 0x39c0ae8bbd07a2 0x25142b0891b0dc6 0xbc27445618dc6 0xbb44b74899805a) (w 0x109a48bc429084a 0x21b459b491985da 0x5842b0491b859a 0x2e9a2b0c0e70dc6)) (q (w 0xfdc2364945800e 0x23ba4a8ca0f07ba 0x158442f892b125a 0x256e1fb83dc925b) (w 0x25be2b084950fb1 0x149445588bd0a71 0x144c28882bd0972 0x1894310893f0c5a)))) (q (q (q (w 0xa7c0fd816b050e 0x5ac48746258fb6 0x1b8c159878d01ce 0xbac4a448ab8ac2) (w 0x26141eb82d310fa 0x144c0f884b70ac6 0x18b431086a3050e 0x1f5c0e586251156)) (q (w 0xc9c1998341125a 0xacc3c6816111de 0x24ac0ae82b10ed6 0x39c2b0885f12de) (w 0xac43b5829f0dc6 0x39e24a85610dc6 0x26b20aec4f309c9 0xa841434161872a))) (q (q (w 0x234c57c41f383e6 0x1586508859485d7 0x14da17fc31705fd 0x2e7c2cb462589fa) (w 0x14fc29a46e390e6 0xc842cb827b033e 0x147c29182d31096 0x2d43718291174a)) (q (w 0x1b8e5c7855d0ab6 0x1dae28f83630a45 0xa4410981a303b1 0x106c17d485f816a) (w 0x217c0038b0f1772 0xb341b4852b0a06 0x1dac14882130342 0xcf40ec4503816a))))) (q (q (q (q (w 0x68c2cb85030a3a 0x1dac148821310e6 0x15742ad80b50dc6 0x1bd403786e88a07) (w 0x217e03788ce8dc7 0x1cc2439c0d90829 0x21f63cf87490202 0x1eac3aa81010e71)) (q (w 0x24ae296851e9157 0x140c4c4897b0b31 0xb443ba45038aba 0x28dc28e846d0a6a) (w 0x16b2496c05500a2 0x252e14f89499296 0x44007800b0ec1 0x2c007865c92df))) (q (q (w 0xda429949778022 0x284629c853f12f7 0xbea361c6c30b19 0x13042744b37951e) (w 0x2e9e26084e4973f 0x2ed639e84430e0d 0x2f0e3f484430e31 0x2f1e2df86910349)) (q (w 0x19e25e5c3d512b1 0x19e622c82d51462 0x28c623b84850e69 0x2d525e6c5670f99) (w 0x12e43c9466b8cd6 0xcb41948990979f 0x289e2b28a26865b 0x2f4621289d901dd)))) (q (q (q (w 0xeaa5e9c1e112ed 0x1dc32e43ab85a2 0xc4c4664bd580e6 0x140628084e509c6) (w 0x29d610e809d14e9 0x1c225ebc4f30a71 0x4d25ecc74304d2 0x39c4ed4bdb80a6)) (q (w 0x2f7e27f853e97bb 0x11725f0c17d0e11 0xea41694be38656 0x2f9e094846a97cb) (w 0xf7c52a800905f9 0x16645648b9497d3 0x140c2ae80b5049e 0x141a5cac51506c6))) (q (q (w 0x70e2c981c30642 0x1d325f5c1cb0a1d 0x2f9c2588bed88ee 0x1b1c3a287270d0e) (w 0x225c2c6829f054e 0x1c225f7c17d04e6 0x209a5f8c72702f2 0x1a625f9c321062a)) (q (w 0x2fd60d88213001a 0x158c2bc887f12ee 0x19725fbc4c10ab6 0x24b605a8557125a) (w 0xebc4f5c0e713d5 0x13043b5842b17ee 0xcd4532852f0e96 0x15725fccb9305a6))))))))) (q (q (q (q (q (q (q (q (w 0x1392496c55b125a 0x2b14496859117f2 0xb542608b9305a6 0x24b617482f705e6) (w 0x15e45fcc9ef12ed 0x13044644bfb8982 0xd0c51c834314ca 0x15744fd80b50cba)) (q (w 0xbdc260892d17f6 0x197419a8b189193 0x23240f081d514ca 0x1972464c2e905ee) (w 0x1dac1a182d3079e 0xbdc26088c90a46 0x13ec27248c985d2 0x29942978bf712ee))) (q (q (w 0x15e4169876b066a 0x1304464855b0aee 0x2c12297c2e905ee 0x116422d842f086e) (w 0x1b3c33388890826 0x53c393847b0b4a 0xf5c059874d110a 0xebc3a5874f0e8e)) (q (w 0x10de587865c885f 0x15942bf8239085d 0x10dc1eb80a90eea 0xdb41b883691412) (w 0xd3c19a8a650a4a 0xdd4260850905a2 0x5ac0a442398eb2 0x1a0439484b10e4e)))) (q (q (q (w 0x104c33786670b8e 0x53a1b8c4770866 0x1d12217c7270532 0x21fc028804706e2) (w 0x221432e83430a46 0xf2c1fd83cf0e9a 0x7c44c1874b075e 0x13921b8c4c11432)) (q (w 0x21fc4bb84f717ea 0x29942918a3903c2 0x110c5f744378982 0x211c2b288850e12) (w 0xb4c4c183710ab6 0xba429787590472 0xb5426082f305ee 0xdc602a81d88473))) (q (q (w 0xbec48b877d0691 0xdc40cf8ab7062e 0x2d410780b1015a 0x15411c84c10012) (w 0x1ca60cf81d88a5f 0xd2416886d31411 0x1b4e260823900aa 0x3f4143814f1761)) (q (w 0x7744e489d10c46 0x101c394897703be 0x260c1e5855b0af6 0x2254369833905a6) (w 0x14bc32e82f905e2 0x71c11c84c10e8a 0x14be14881f100aa 0x1b4e17d800907b5))))) (q (q (q (q (w 0x1ca617c83d50cb9 0x1df616983390da5 0xbc450a83d70cb9 0x2864394877d059a) (w 0x146402a852f0ac6 0x1972297c2390982 0x221654d83d7068a 0xb3c17682f11412)) (q (w 0x1304297876b0472 0x2b448b82fa9193 0x141a48bc0090162 0x6cc4fb819f1256) (w 0x15ec48b865d05f2 0x8e41a283cb0ab6 0x23241698a190a3e 0x245e260852f0ed6))) (q (q (w 0x16942d3847b085d 0x159420388310d9e 0x14c17d83c70ab6 0xd2424e80070092) (w 0xb4c4c189170e9a 0x147c3b585251192 0x8e43a484c10a5e 0x156c2bd8436885f)) (q (w 0x13041688a19078e 0xb4c2958754886f 0x8e400382fb086e 0x2822297c42f14ca) (w 0x130417c8729086e 0x1b4c5044437885e 0x11dc41746d38982 0x1d143a1870904da)))) (q (q (q (w 0x14940d98209040e 0xb442918a6503c2 0xbec36984c11432 0x8e43a6852f086e) (w 0x6ca297c42f0eb2 0xb441e5855b0af6 0xb4c53c87548da7 0x78411c82fb0da6)) (q (w 0x1304217852314ca 0x14421b46d38a5e 0x148c29786d312ba 0x1b8a21bc4c1085e) (w 0x1ba2297c1ef0116 0x181c29746d38116 0x148c0e38929008e 0x225418c8313085e))) (q (q (w 0x2a3c0d382ed0472 0x2822297c4c1086e 0xabc34c482f87ae 0x1c2421c88a70e86) (w 0x1dd42b28a09075e 0x2254297865d105e 0xb3c17682f10e96 0x13043ac842f086e)) (q (w 0x7845fc442f8472 0xbc44428a650a46 0x8e426082cd062a 0x10de21785790aee) (w 0x1dac53284fb17a5 0x10dc169877d13ee 0x15dc11c84c10e52 0x2fda21bc42f0af2)))))) (q (q (q (q (q (w 0x25dc27d84e5006a 0x10bc2608a6503c2 0xd4107865c8a5f 0x1d523bac4e5156e) (w 0x14bc1af8363142e 0x15e42bb82d30ed6 0x1dd2297c4c1085e 0x13e45fc84c1033e)) (q (w 0x10dc2b1852f062a 0x10de21784c10af2 0x14be2ae82070a05 0x2e4c3be47758982) (w 0x84c12785990d32 0x13042ad855d016a 0x1df410685028efb 0x2d432e82f10eea))) (q (q (w 0x10dc2ad855d0e52 0x83621782390982 0x148c1a28b950ab5 0x10bc10681d50a3e) (w 0x9442ce42f18982 0xb4c18a84f9151e 0x7543b582f10aee 0x83410389f112ee)) (q (w 0x2a72128c4c1085e 0x1dac169831509f2 0x15dc2bc821310fe 0x83400680070982) (w 0x9442818251085e 0x1b4a128c42f0982 0x11c4bb88d7037a 0xbb444241bd83c2)))) (q (q (q (w 0x8e4291876b05a6 0x28642b1820d000e 0x6f211cc4c104a2 0x139402a8a651252) (w 0x8e40ea897709f6 0x9442ae8579041a 0x27ba0dec4c1085e 0x6f429582d311a6)) (q (w 0x1540ea8a6512ee 0x157450c85790472 0x1304217820d04a2 0x14ac27a82d2837b) (w 0x141c1668a38841b 0x157450c8579041a 0x29945dc8977040e 0x6fc003805503aa))) (q (q (w 0x6f441384c109d2 0x9465d281d88473 0x8262ae820903b1 0x16e2178c2af03b1) (w 0x92c123842f813a 0x9ac2c586c90c3a 0x76413e874f0e7e 0x69c41384eb0a86)) (q (w 0x1d0c3ac85650436 0x68c128820905e2 0x13040de84e90472 0x15fc27987548413) (w 0x6f4413820907f2 0xbc6366865c84a3 0x9442ae4437816a 0x25dc0e98239086e))))) (q (q (q (q (w 0x130427481bf0412 0x2ee2128c1bd104e 0x13a41788009041e 0xbc4128856285e3) (w 0x8e4104897703a6 0x209c26084e9037e 0x3344854209837a 0x1d0c384843304da)) (q (w 0x81c2ad83c70e96 0x1d644bb8a190af6 0x1d54279892b041a 0x6f441384e9037e) (w 0x6f626082090a3e 0xe3a104c4f905a5 0x20fc36f4239867e 0x10e438842518972))) (q (q (w 0xc7428342f18f5e 0x10cc21a8724863b 0x1b261d78562886f 0x10de21b88450fb9) (w 0x1b3638a84350f81 0x1b4e210831713c9 0x24d2394c4350e45 0x10942ad80ad04b6)) (q (w 0x1dd650c8b8f078e 0xbaa3bec1bd0ead 0x1674508859707fe 0x20be066870885d7) (w 0x20fe166834d1025 0x2baa43fc4ff1421 0xc5c2ce488582da 0x5d437448958842)))) (q (q (q (w 0x2326037878a914f 0x2112485cb910f19 0x1e45ea48458866 0x24b624f8a04922f) (w 0x18923b1c0110ec5 0x128c43946258742 0x24d624d8b5490e7 0x2b0a24fc49f10c1)) (q (w 0x128c58a48618946 0x28e624c8854940b 0x2252349c18d0d25 0xb0c1e048958896) (w 0x1aee26786ba8783 0xef2197c2c1065d 0x67c43f43bd893a 0x1a9e24e86a690ff))) (q (q (w 0x14124f4c2cd13d1 0x132c3c04505830e 0x229625188a48f03 0x1b2a251c4a31441) (w 0x124c32446cb894a 0x3cc00480f68c93 0x3de24a8a3c81e7 0x2c2a24ac49b16b1)) (q (w 0x12744aa449b8896 0x28860be8a8692ab 0x28f602984630699 0x2a1e50c857f0ab9) (w 0x4d2528c02b14a1 0x1c4254dc0070012 0x2b0e3c38a9d8192 0x27d2575c47108d5))))))) (q (q (q (q (q (q (w 0x13624fac8270982 0xcfc4774b058972 0x2c5616e84da9617 0x13962728a8f0a0d) (w 0xdc628f83710a39 0x2c6628f876b0a69 0x16c259bcb3709d1 0x1f6a5aac0070686)) (q (w 0xc9401b4b598ace 0x2e461db854a864b 0x3c25cac4390e11 0x440ca4bb18066) (w 0x63a5e9c00b001e 0xfe42be4bd58022 0x2fbe2b3879a8afb 0x27625fac3d10ab5))) (q (q (w 0x31c2de4bf787a2 0x2fee1a28a0e97f3 0x258a5feca010b31 0x258e2128429062a) (w 0x2c42575c3af15d5 0x289c2d446d18da2 0x19ec3678a2788b6 0x153a5ffc8551062)) (q (w 0xb743a44c0195d6 0x301619f89e69807 0x6f63ab81bd0ea5 0x25725b2cb650b39) (w 0x26ea603c05100aa 0x6424ddc40901d2 0x1e2a604c0110016 0x1cd2605c7c70356)))) (q (q (q (w 0x55c24f8c0d8202 0x30462798ab6981f 0x2762606c10f1819 0x32438b497192e2) (w 0x6ac2e14c1381b2 0x1e1c0e587948b87 0x305e2218994982b 0x1c8a60cc0e70e22)) (q (w 0x1c9a60bc0e7182e 0x1cb260dc105021e 0x32c3d04c1d8206 0x242a60fc7110e8a) (w 0x32438e490b9826 0x198a610c1ab1827 0x308e00780110016 0x2ef2612c3a50a7d))) (q (q (w 0xc844044c2787a2 0xc6c4044321862e 0xd043694c298626 0x157c26f80ad0326) (w 0x100c4c18bf71012 0x257419082d3163a 0xf44235896b184e 0x286e2528a1a8643)) (q (w 0x2c7616e806f0709 0x2212615c0d90495 0x24bc2124c2d8202 0x14ee1d2853a985f) (w 0x30c613481710579 0x1af2619c1f90499 0x88410185750c22 0x2aee2b28aba8407))))) (q (q (q (q (w 0xe0a61ac00d0425 0x223422e4c3785ba 0x30e60f3808c911b 0x294a61dc47d0c81) (w 0xa942df4c3d84e6 0x120423e8642987f 0x270e21f89c29883 0x2f1a61dc4811875)) (q (w 0x1d2a5e3c5670ae6 0x99c2df4c439216 0x311623387d084cf 0x51a623c0a30781) (w 0x4a451f4c4980b2 0x312e1d7854a947f 0x2362626c0610721 0x24fc2874c4f80ee))) (q (q (w 0x314619f8b9a8a1f 0x2da2339c6730115 0xcfc4ee4c538682 0x1cc1a0838e98ab) (w 0x316608585ae98af 0x1e1262dc4f30b2d 0x31760ba8499053e 0xe3a294c5f30a51)) (q (w 0x2d742d645198a32 0x2d764f48b308be7 0x317e24c81750f09 0xcfc3e8810f136d) (w 0xcd42904c61864e 0x11dc6224c638a56 0xce42904c4588e2 0x10ac5114c658a56)))) (q (q (q (w 0x26ac1ca891f105a 0x15d635e857498cf 0x1af62b18a1907b5 0x289e45888b9144d) (w 0x243a634c0d50b5d 0x243e2d68635053e 0x25400d83090c71 0x16a41ac803b07e6)) (q (w 0x55c0aa84b10966 0x1a1c367813f027a 0x189c31085e30b8a 0xa8c08084850512) (w 0x11b43e8403b8932 0x285a04ac0fd021e 0x10ac4fd413d872a 0xffc35843598aca))) (q (q (w 0x2f5c62d82eb0b3a 0x178e3ea87d9117a 0x2af2487c8f1121d 0x2b8a55ec5ad0c6a) (w 0xc1c2784c6b85aa 0x9ea636c4d909ba 0x39c4874c6f8346 0xb4a487c78d0f42)) (q (w 0x31c629e88d306da 0x2a365f58a8d0b4d 0x16dc62cc10718b1 0x31a60678c6898e7) (w 0x1a4435084bd18d9 0x31de21f84ae98eb 0x252263cc2210b51 0x15ac2a649498396)))))) (q (q (q (q (q (w 0x31ee34781970976 0x16ea63ec4650a45 0x31c263fc06900c6 0x43c5134c7187fa) (w 0x31743d04a2788ee 0x3206159890e98bb 0x2cda62ecc5d0e96 0x1444774b378982)) (q (w 0x1a64641c5231252 0x30ec0cb4c85867e 0x1f744868c5c990f 0x43c44e8a26921b) (w 0x17dc1e58a02913b 0x14ac27f84fd05a6 0x280e29e853f0a5a 0x289e2bb8b8f0b31))) (q (q (w 0x111e2fa8671088d 0xc9c36788891259 0x13f429289e70b56 0x1bdc1d28c250a7a) (w 0xa7c073847715d2 0x13f42ce45f582ea 0x1bda338cc0515fa 0x30164878a03074a)) (q (w 0x130c29e8985123d 0xa2c633852501fa 0x1a8c4588687151a 0x18bc31981f10c42) (w 0xa7c15e88770c5a 0x72c2fa87d102ea 0x15dc59a462f8fae 0x27a427e82d30d47)))) (q (q (q (w 0x130c37b83a5184a 0x18bc13185e309a2 0x1e842fa87d1180a 0x17d63ec874b121a) (w 0x16a41f480a50405 0x22e4458828908b6 0x43c24f85e70c46 0x20ec54c420388ee)) (q (w 0x166421583fd096a 0x15dc1e5855f049e 0xe541d383a905a6 0x80c3e88a030dee) (w 0x5d42fa87c100de 0x24342c085430e96 0x243c11e80e7053e 0x98c62f42038f42))) (q (q (w 0x1e8414f874b0beb 0x14fc2988ac68c5f 0xe9c5f245318a7a 0x289c298c531074f) (w 0x134426189f30bee 0x243443f862f0bc6 0x1f6410186f7121e 0x18be0e582868407)) (q (w 0xa2c14380a1162d 0x243c15982029077 0x21de5008abc8407 0xcc416c839906fd) (w 0x2321bfc6510c86 0x98c3c2405d80ba 0x19463d0829f01ce 0x1e841d28c610ce1))))) (q (q (q (q (w 0x2e0c17083848ce3 0x42c04a837f064e 0x19c43e0806f02ae 0x11dc240847d0fa2) (w 0x19ec43b86f708e2 0x215436788530cae 0x178c26888310b5a 0x1f4c3d987d90ca2)) (q (w 0x1e8414f80e70ed2 0x19c6284874b121a 0x144c23883270129 0x171c35288770516) (w 0x20c42d689c90d9e 0x39c32885e30972 0x80c3ed890d053e 0x19c43d087d70396))) (q (q (w 0x2564788c810e96 0x144a101c83b0579 0x178e25c89c90d4a 0x55c467802118b1) (w 0x21542e2806f03de 0x31b2328c6df1126 0x21de2df86718d42 0x127a486caf90a79)) (q (w 0x31fc0cb4a0180de 0x289e1078ae69407 0x14e24a1c32b1285 0x159c39d42eb85d6) (w 0x235646a8204951b 0xcba54cc4770fd1 0x177408b4abd808a 0xd5c2d541178b6a)))) (q (q (q (w 0x177613281970c82 0x2b1e5c684ff0f2d 0x2b9e15f82c30831 0x23560c580a111a9) (w 0x16a259ac047029d 0xb744924be588ee 0x317613285b6980b 0x3186032806b022d)) (q (w 0xe0a633c1e517ad 0x20e44678657081e 0x11dc5154c8190aa 0x32261d28bde9457) (w 0x1c3a464c8c90e85 0x45a5b7c91316de 0x242c4174c8b8eda 0x74c495482f8812))) (q (q (w 0x323e0378158991b 0x3c6044c918196 0x19ec206845a9813 0x2c06580851c9927) (w 0x265442a8c930bdd 0x19b422a84149927 0x115642a89950bde 0xaf4382826b0ddd)) (q (w 0x325e23b86f8992b 0x73a64cc2a70e71 0x11fc3214c9b8086 0x25543dc447f8906) (w 0x16ba241c2c30f6a 0xde422e84590146 0x324a64ec06d00ce 0x7c44e74c93821e)))))))) (q (q (q (q (q (q (q (w 0x32861818a6a993f 0x17cc2e281eb093d 0x328e087829f10aa 0x329626784cb0b11) (w 0x1d643a1826b0f09 0x32a6279859c994f 0x32ae2d283570d59 0x20dc45c835108b9)) (q (w 0xaf2656c4751392 0x30fc6204caf9932 0x1c00481369963 0x1761d2805c9967) (w 0x17b265ac10f0f0d 0x200265bc1270246 0x28463f4915922a 0x2af61a88abc9973))) (q (q (w 0x37a65dc4f70a7d 0xa0c32840df8b9e 0x28e42e285b702ae 0xa0e14d806f02ea) (w 0x173e2db85fd035d 0x273a2fec2270b4d 0x5ec373465183f6 0x32fe25b84dc997b)) (q (w 0x116a63bc39918ed 0x2c521dac45d076a 0x10cc2c74b158356 0xb7426e4cc184d6) (w 0x331640881489987 0x331e3c5826b0f9d 0x332621883991071 0x3c00580110d11)))) (q (q (q (w 0x7ec1db85508023 0x1db43da888e9997 0x7945084ccd8fbe 0x11dc3f145398a72) (w 0xab40f18148999f 0x44408985ba83c7 0xe5c1cc89908223 0x26461d986388227)) (q (w 0x2c12146c1cb0519 0x5bc3734cd18356 0x33560db84e499a7 0x1cf43ac810111b5) (w 0x72c3fe4cd78f5e 0x334c3744cd98f56 0x1e7c037874499a7 0x33760b789b099b7))) (q (q (w 0x2f8266fc17d0e41 0x28043844be182ea 0x338638a87190e22 0x115621a80cb08a9) (w 0x2fc40b9816f0e0d 0x1c5422187ce97e3 0x339622187ae99c7 0x339e5b981e114c9)) (q (w 0x1cf2672cce50e21 0x12143984ce9890a 0x33b6242873899d7 0x51c0a68405017d) (w 0x33be19f8698828f 0x2292678c9610d5d 0x2822679c06f05ba 0x33745da4cf5971e))))) (q (q (q (q (w 0x2d3c2134cdd99ca 0x33e61b3848a99ef 0x55437c810f0de1 0x394076819499f7) (w 0x335e66b880099fb 0x1cf2234c12708d1 0x1efc3c187f30076 0xbcc67b403b8f5e)) (q (w 0x33a453787e899ef 0x2242674c47108ee 0xc745038a5918a6 0xbcc57d8b4f1092) (w 0xbcc213431d89ca 0x29660eb85229093 0x2d3e007800b17a9 0x1bc66d810f0f85))) (q (q (w 0x10a25eac15902aa 0x213253ec42514fa 0x40c3d1484d85e6 0xd40dc41038e5a) (w 0x1ebc4a4880098a7 0x26c440f873499ff 0x340e0c885229a03 0x341639084350fb1)) (q (w 0x341e38884350f41 0x309a684cc190f5d 0xc7c01b4d0b825a 0x28f218fc087011a) (w 0x7141924a3d86c2 0x20be11e882e864b 0x2c7261bc4a1186d 0x125c4e14b1d8942)))) (q (q (q (w 0x1ab626686ac9387 0x14a25e3c18d178d 0x12846484529899a 0x322e3da8c8a8943) (w 0x23ca24cc4990c2d 0x129442f46178316 0x19ae249866a894b 0x227242fc49d1939)) (q (w 0x125c63b489d8926 0x2f8e24e8be291e7 0x2f1a56fc31b15bd 0x124c5154bc7899e) (w 0xfb60bd83ec8927 0xdfa1dac49d0769 0xb3c1d5437f892e 0x7860f08c088757))) (q (q (w 0x125e45c86b5145d 0x1b9224ecc030ea1 0x83c5ed4a2b8872 0x28be2b1846b08ce) (w 0x1ce2178c2f10f41 0x1eca0b6c75502da 0x1459d47a195ce 0x169c2428a8c9677)) (q (w 0x272c3964a8d8b56 0x5b60b687209807 0xc72604c3c713c9 0x2bec5e28cf7037e) (w 0x31de1e88466863b 0x2822526c42b1499 0x28be1e88a2f1306 0x1f62648c061124d)))))) (q (q (q (q (q (w 0x135a64ec8050866 0x26c425c80c11502 0x2ed438487230e3e 0x30343a64a818856) (w 0x64458c4c1b9836 0x2c8c1078a7e9633 0x3944594a7f87aa 0x33de0be87109167)) (q (w 0xd5423e85730f01 0x276c36b88411072 0x1eec3fb872104e6 0xa7c61e4d0d8ef6) (w 0x2f82687c7ab0e42 0x100c2af4d118566 0x258c248825b1a27 0xacc5f08d0c9a2b))) (q (q (w 0x321c4ca481d903a 0xaf414f87ac9a1b 0x2c1a68bc5850ace 0xac45f04d19824e) (w 0xebc23889ec9a37 0x2c824f6c46f08da 0x109404a4d1d80e6 0x1c3268fc42b0866)) (q (w 0x33743844d218156 0x207c5e14cdd8182 0x348e060870919ca 0x349606085ef0e11) (w 0x349e0bd817d0e0d 0x2012694c1750cb9 0x17f415e481d903a 0x34ae22a87248bfb)))) (q (q (q (w 0x19ec4ca8a4d08b5 0x34ac3ee4a4d90aa 0x62c0c685509a57 0x2c3602a8b0c9a5b) (w 0x3432697c2730e31 0x159c5c2858909da 0x20c431686dd1046 0x348e0758d229a63)) (q (w 0x1bb41ca8477106d 0x1d7a376c2cf05a2 0x34ce0c4818b13a2 0x266c41b8351111d) (w 0x20c43168477170a 0xebc447c43f0876 0x110c1788d231a3e 0x1d7c42a85c5138a))) (q (q (w 0x223a69ac7a50f3a 0xb04159874f0e7e 0x29341d7810f1336 0x21542e28d231a3e) (w 0x10cc04a844308ee 0x29361578d35138a 0x6540ce8193150d 0x2e143c085889a6b)) (q (w 0x1b04316847d0ace 0x20e44ca83551062 0x1b4421f8c869a6f 0x18b414f8d31170a) (w 0x1f7c3da8d399062 0x1f9c3d187e10eda 0x34f61578a4d1a77 0x65c68686451941))))) (q (q (q (q (w 0x20e44ca847d170a 0x19b4418862d0866 0x1f7c3da8ca190aa 0x136a686c5430eda) (w 0x1ed43c08ccd0606 0x343404a4d3f8eda 0x20ec0f48d3e9a1b 0xa7c5c2847d057a)) (q (w 0x1a54418862d0fbe 0xd542d685c70dba 0x150c11e89951072 0x30ec2d44d3f8fc2) (w 0x2e1415e81970b0a 0x20c4367862d053e 0x2f0c69f4d41887e 0x293469e8d3f8f46))) (q (q (w 0x159c5424a4d855e 0x30f42d186d69a87 0x20c4316899504e6 0x1c4c3858d38987b) (w 0x30f4388871d0e46 0xabc41886c1194a 0x1dcc5c28c86987b 0x1eb430a87a8990f)) (q (w 0x345c2d4829f0f4e 0x12e469c87a88c2b 0x152c0c582c50992 0x1dfc6a04d459212) (w 0x35063d687f10f7a 0x351416284c9190d 0x345c30a8d410a96 0x20c4367862d087e)))) (q (q (q (w 0x339230ac6dd0d6e 0x11ac23886d1053e 0x18566a08615075e 0x110c23783450e19) (w 0x10ac21980951166 0x18b468b85a49a83 0x11b429284710d9e 0x19fa68bc8310a3a)) (q (w 0x193c0c2862b1a72 0x345a69cc6630ec2 0x22cc30a8d39068a 0x30f42158433012a) (w 0x185652682af098a 0x2b8261ec8cd0371 0x1c7c54084b90b06 0x1714672881b0e46))) (q (q (w 0x110c36e869510aa 0x25416e8c868b07 0x1d94650481b857e 0x6146504a81857e) (w 0xc0c40d8a810682 0x19b46528413057e 0x265441c862d0d82 0x10cc228883110aa)) (q (w 0xf5c1e882af012a 0x150c235846d075e 0x2822540ca4d0c2a 0x3ac66e84c3090e) (w 0x2541e884251a82 0x10ac21984430b8a 0x1854157899510aa 0x18565408471149a))))))) (q (q (q (q (q (q (w 0x252540c91f0715 0x10cc2218d1f1a46 0x1f8469887e6990f 0x1b044e28ca50f6a) (w 0x1bb469d4cdd9062 0x337464380b307be 0xabc69988550b8a 0x1bb630a80fd103a)) (q (w 0x19fc15384850da1 0x4a409881330d1a 0x72c4e587368d1b 0x3376601829f0be6) (w 0x34da68bc0fd024e 0x19fc3158663030a 0x6140918cdc830b 0x337634680fd1a2e))) (q (q (w 0x349468f83af0b05 0x10cc04a844301fa 0x17d22c1c12d024e 0x1d8432e8261053e) (w 0xacc6908193031e 0x110c04a88b30b06 0x1a3466e842b0866 0x2a322c1c6150dda)) (q (w 0x273c15e821d0a52 0x18b43678355053e 0x20c44ca88391806 0x61409185091a66) (w 0x616262861901fa 0x22cc68f819118f9 0x10cc22180951a42 0x34f430c81850856)))) (q (q (q (w 0x131430a8583055e 0x98c61e8260830b 0x14c02585b08b07 0x10cc4e28d0c8beb) (w 0x2cc2b1468d812a 0x1a340c246ed8162 0x271469f468d855e 0x3382546c185055e)) (q (w 0xacc09b886f12c2 0x321c69183c7084e 0x185440e85ad10a6 0x10ac15781850d1a) (w 0x18543768a8d0886 0x328209bc4c3030a 0x345c699864f0c56 0x254219845101fa))) (q (q (w 0x6142a18137055e 0x49c517464f8c2a 0x2ebc159898f0326 0x4dc376864f07a2) (w 0x4de30a81850986 0x20e436b83950b05 0x332440d8a9e8b07 0x11c46758ca508ce)) (q (w 0x265441188a10c6a 0x25421986dd0b5a 0x3454233464f96aa 0x1484295864f07a2) (w 0x14c0258051024e 0x207430a82af1a6a 0x4de5268185026e 0x157c68f85650b05))))) (q (q (q (q (w 0x2c405580b30262 0x61430a881d026e 0x5f43724137949a 0x1d4c5f18748830b) (w 0x4da2c1c74d17da 0xe9468e41379a22 0x193e4c1848a8c2b 0x2642346c3a50721)) (q (w 0x328c3d7481b8776 0x1d640ba87e9055e 0x315a437c1370566 0xecc2a7498f874a) (w 0xd44321822703ee 0x320466484a304ea 0x1efc3c180cb163a 0x1b7435b86570fe6))) (q (q (w 0x21542e28c8f00de 0x7bc0fb85048a9f 0x1fcc3df891519fe 0x26463d785ad0c12) (w 0x26441a28ce91241 0x1bc1418157020e 0x1ebc382898f0f9e 0x20c42e286cf055e)) (q (w 0x1efc3c1881d10aa 0xacc3ac81750fe6 0x13143fd86af0072 0x24864378137100e) (w 0xa3422f81f10d91 0xe3c2618801064e 0x1c143e783a50c2a 0x43c4318a0100c2)))) (q (q (q (w 0x19ec2e382af0f5e 0x207442a85ad0b8a 0x2484159875902ea 0xa3609b86af0fd2) (w 0x148a364c98f0e09 0x7a416e8345197e 0x20ec3ee81c7122a 0x323c62f80c1184e)) (q (w 0x171c36487cf0506 0x1b742d685c50d2a 0x1fcc3df878310aa 0xabc3d7854302ea) (w 0x207411e8921051a 0x1abc15987590ff6 0xbfc29d428d826e 0x2fac19385250716))) (q (q (w 0x200448a84b90bc6 0xe943d788070ff6 0x14ec0728bbe8a77 0x1a94262800d19de) (w 0x2bc404a453b9392 0x317c060810b0a9e 0x1bc14184a502ae 0x1ebc382853b0f9e)) (q (w 0x8f442a85c5055e 0x1fcc3df8783103a 0xa34159875902ea 0x21bc09b88070ff6) (w 0x1fa40ba8d2a8507 0x1d64146828314fe 0x2c7229dc1370566 0x1fec3ee88550cae)))))) (q (q (q (q (q (w 0x1b260728c268a9f 0xc9c19f87cf0a9e 0xf5c2b1846f0986 0x1d64141820f0a76) (w 0xa0e14681370566 0x249c34c82f70989 0x25b2146c007067e 0x14ee00488e307be)) (q (w 0x156427381c304c1 0xa7c31741c3978a 0x207602783908a9f 0x21be10783d50ac5) (w 0x2486006813312a1 0x2d024a8c33b08cd 0xd8c54a49918256 0x3945784a2f85a2))) (q (q (w 0x29fe18b82fc949b 0x2f12546c07b1641 0xbcc5a588d1032a 0x2bc61e9893a953f) (w 0x119a4a8c9511345 0x13a258ec9a3068a 0x2c8654982f90062 0x310a490c3411241)) (q (w 0x70413d4b41905e 0x2d2e2ce8595046a 0x21aa2e1c2d50b85 0x7d44354c038356) (w 0xb441e589a2987b 0x1e5c60187f69887 0x2cce0718b329807 0x2c660ca819b1631)))) (q (q (q (w 0x2ac262bc89b1011 0x236c3c34ab185ea 0x2b4246dc7950e56 0x21fc6084ad189e6) (w 0x3046189842090ff 0x1eaa5a1c29f1685 0x13044e94c7d8562 0xda428e4c8193ca)) (q (w 0x28961628a24990f 0x329a1a3c361068d 0xac2134ca181ce 0x25543a94ca7805e) (w 0x116a65fc74d0e92 0x2882664c0e7021e 0xeac67c4a21853e 0x1d64510870899bb))) (q (q (w 0xa7c6504a2181ce 0x33a60ba874c99c3 0x33ae3aa81730e41 0x39c08282a31119) (w 0x22360be8714820b 0x265267fc17d0e3d 0x327c5ff4d0d81ce 0x9cc38a4bff81ce)) (q (w 0x206268ac7cf193f 0x20660738c310192 0x66a68bc17f0de9 0x14cc4b88c3900e2) (w 0x20da0cdc53d06da 0x2ccc37a819b072a 0x39c238848d1a2e 0xb34167848a9873))))) (q (q (q (q (w 0x22364468c391a2f 0x10941fb87790915 0x12340bf8cdd02be 0x149447489429873) (w 0x1be414f853d0dfe 0x3122474c47119ba 0x6540b18213045e 0x100c4c184250abe)) (q (w 0x122c4b883f7080a 0x345c246819b06ce 0x223447482b31666 0x32020cdcc3904fa) (w 0xd9c3bc44059666 0xfdc446c48b0ef3 0x345c13e82b3080a 0x19d45f1419b8336))) (q (q (w 0x23a60878bfe880b 0x265462f88b11541 0x7ba4a1c0e71392 0x181e07381ab0c0e) (w 0x2a44260836d0c9d 0xe645c386ba8c9f 0x18d445883eb072e 0x272424989c5106e)) (q (w 0x25da4b8c0e70b5a 0x14fc29e84ff0a5a 0x28842c089709523 0x150c23887470e92) (w 0x66c23888e9053e 0x23a60cd8be1053e 0x317c458826317f9 0x250c3f480e71392)))) (q (q (q (w 0x23a43a68ce9053e 0x33e20cdc19b08e2 0x9e2474c9ab1446 0x343c402427989fe) (w 0x39c13e85ad0c6a 0x337c4b84a218336 0x1f2c241829f0a86 0x28842c0819b08e2)) (q (w 0x15944be49718c9e 0x39c4e488b10b52 0x25c468b8471053e 0x1d024b8c19b1442) (w 0x188c44e4741815a 0x156a510c5e7113b 0x1084550c59509be 0x2ff6073883697c7))) (q (q (w 0x66e0cd89710fc9 0x337a4b8c3af1335 0xd9c21589c518e2 0x2ffe0cd83fd0916) (w 0xd9c5ff8c710fc9 0x66e0cd83fd0916 0x26525ffc1730ea9 0x20c261cc0e719d6)) (q (w 0x2b42b14c4981ce 0x16da640c42513a6 0x3b45594cdd84e2 0x33e602c808c9567) (w 0x1e12687cbdd0e29 0x39c4e4478581ce 0x1bba68fc8b91a3b 0x344a690c6fd0356)))))))))) (q (q (q (q (q (w 0x338c6874d1387ee 0x160c21d8c469a1f 0x160e3ac874f197e 0x39c0ab84050dfd) (w 0x66c2388d08880b 0x26ac40888e8988f 0x160a623cc4711d3 0xe644ca89c91172)) (q (w 0x160e0738bfd072e 0x25541c283af0845 0xf02211c0e70656 0x200444783c18876) (w 0x42421187770fda 0x19542e280c102ae 0x120c2158309072e 0x20dc36f8855094a))) (q (q (w 0x1bc2a18409132a 0xebc33c448381ce 0x19e60738425084e 0x102468784830b05) (w 0x11c462382b10a86 0x2e1c666448391d2 0x10fc1cb88b10c5a 0x20dc4e488310876)) (q (w 0x23a407387e9132a 0x120e23884830f86 0x120c0cd8d1b19ed 0x130c4c1888c8907) (w 0x4840ca44838906 0x102425285829063 0x108c3fe48378a86 0x1b7c060806f0caa)))) (q (q (q (w 0x343c5f088370b06 0x150c23884090562 0x39c0cd84830f56 0x108c1fe844e8847) (w 0x101437444239a2e 0x158c4ec8866880b 0x4840ed82968b07 0x15544bc8bd1001a)) (q (w 0x137c1588be30b3a 0x1eac57a8421055e 0x108c0cd8483091a 0x20c609288308aab) (w 0x39c1c2832b0ff9 0x20dc0378754906f 0xb5425886810ca6 0x3bc0a3842902d6))) (q (q (w 0x194e073842b0f96 0x67c01b898b0e01 0x844040829703b6 0xac44188653001a) (w 0xdbc57a8471055e 0x1b8c20240379592 0x3f40a08089114e 0x323c3aa408188e2)) (q (w 0x5ac258868b10a6 0x9c3e58081028e 0x294421480c101d2 0xdbc01b800905f2) (w 0x15542158ac91022 0x108c3d58d1715ea 0x11c40cd8483091a 0x1a9c3fe403781ce))))) (q (q (q (w 0xa5c0e387cb0103 0x1ba2202c4b71062 0x229c371885302ae 0x50422d80890cfa) (w 0x506073847101fa 0x76c4c48c6f0b31 0x329c0138141052e 0x5060038aaf1526)) (q (w 0x22243408be10961 0x39c07e811d08b6 0xa5c0e38080823b 0x50421587cb023a) (w 0xd9c1b78405055e 0xfdc2ac85530916 0x12dc3d58037075e 0x66c241848d0846))) (w 0x244380403788e2 0x100c0e0848b06ce 0x20627d89890b3a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,131953476337832),(9,80274013634694),(27,40380047027810986974883943831590895707),(29,74960263707529944708153375),(46,72845418363038630533013646),(64,5050914272351743443623708976218252),(74,14362820694),(111,118477903405421912725274630),(115,95),(121,117659959279767),(123,1540278906819895321),(129,8043618171433854951451),(130,3394610777814538207261),(136,122407096840672632358789126),(137,2028466291749516082574179912728582),(139,1825580289944514897476308764278790),(155,9150620989088540336222),(158,1121528814205984849),(163,56826155070416369027793036),(174,1121528813870399654),(176,16174096465),(178,8523413693780991590534),(182,131951999811617),(194,1179681),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,222108060123170),(204,92918531571846),(205,8966113035201688485947),(206,99515601338502),(210,194621209362531),(215,1324114369164140550),(217,71637378225854510466957447),(219,100066833784966),(220,126455112851590),(222,1040418382992457758),(225,330794342172799683370721218246018749218966),(231,1342130966965346314),(236,102266125508746),(240,130304208887976),(241,544750745893543643508466991252),(249,1414162722278776874),(256,11289668611578937106450),(257,6491148533971281232555847310458912),(258,11289920815357093109778),(260,1121524415823773900),(262,8892398125847945208020),(265,837769598330101906),(266,1089973376620331187),(267,1089971177462849682),(268,1089973376486105234),(274,25942769225122153660684405521167855158816384720922),(278,12416606363),(280,1094498968963571893),(284,1058466322915647630),(296,4243233078744483151910),(298,9187573055923731357912),(307,15089981642828732096546),(314,9150125523854927757336),(316,1121528812863414441),(321,9150620989089882619998),(326,73148683042801838890008711),(357,14794739153262386675778),(369,12027664488512367419398),(370,6937391252185562137352696987500616),(373,1121528813937164460),(376,1117010367815032890),(383,1049465171377447046),(398,74962330121229603585056975),(399,6198826664430912241798),(400,1094502817254269082),(401,1058470171944542378),(402,15637487750),(406,2028466291749516073564784185065478),(407,262473514573395310948597170186),(408,12175328519691929477130),(419,1053963823470985419),(428,1121528813869506649),(440,1062978719843827884),(443,152227352245898735853383168924944594676844371489284072748893200456),(447,555396320233986056471557229193251877568522),(467,132505379938449),(469,117112015798416),(474,57491443542417847953778846112267059206),(478,4243215057748501389391),(479,12470404365078758055954),(480,2454453842597238586166346861051922),(481,12470512453668838203410),(502,51682952544285),(529,614091710363161846947245572187),(535,34458075469069042502090775),(539,16644751449),(547,2434136767347830231678982132613144),(554,3468397761254389964825),(564,8117553796212875042955),(575,15052993575241854238749),(577,73451135926196073838338254),(582,14832844956),(583,1094495120471548054),(585,7785373756),(586,12618090910408166268998),(587,1032477055856009047308482863186),(588,3394561215127013769238),(589,9187568539678377894089),(590,8486430102296889712670),(591,10551947470165694996494),(592,10551929466762301792281),(593,8296213655892576140887563882840074),(594,43432857034774),(605,194620672491619),(606,194621209395299),(607,10551929453568162258970),(609,15705358563),(610,16242229475),(611,16242262243),(626,9150666051479267508390),(631,197919140266056),(632,197920146923592),(640,1085494518957547689),(641,9187577560622870315190),(642,31133529501157608485175306),(647,1914089222441812010),(652,8744815151213861757070),(660,490950638600355874),(663,9187577560622870315189),(664,1121528812594897041),(668,132506856521917),(669,8929206034605582499975),(679,172630506692658),(688,108208048433055081740124230),(698,15053083660431359901748),(702,134706416476340),(705,73450582442805770187137162),(726,3539038),(727,14351864145614343323654),(728,8486466158039661658246),(729,14499438098204019736582),(730,14647012050793696149510),(731,213311967100962),(732,34458075469069042502090770),(733,14942159955973048975366),(734,15089733908562725388294),(735,224856839192610),(736,3449143),(737,7342272572326255452182),(738,3514655),(739,3547451),(740,32644465531862044113453116),(743,30831297992210755663183878),(744,3318039),(746,3449113),(747,3514649),(748,3547417),(749,3186971),(750,517245814935963457858698799387290901078050),(751,3318043),(752,3416349),(753,4243233078744483184682),(754,3121439),(758,927821796849270862),(759,423355959239458838),(760,3874275677621411282978),(761,423371354281426970),(762,8486466158036507517062),(763,963869287847886934),(764,3187043),(765,990912324880752787),(766,14020966707277672652832),(769,3186987),(771,56628540162062),(772,3547439),(773,3186995),(776,3350835),(777,3383607),(778,1085496716705276043),(779,30225580726326077035724806),(780,129207784136843),(782,3547447),(783,14315123807345938333762),(784,3383611),(785,3416379),(786,1121528814205788361),(788,208923114831932),(789,80273610948675),(791,1414189110893436978),(794,3547457),(795,3187015),(796,2028448957264014187361744988487686),(797,14647165200672710262850),(798,3285329),(799,3318091),(800,14942313105852063088706),(801,15052993570294320398402),(802,3318099),(804,156547503123609431374476603121202731696160),(805,1103511116020621519),(807,8966176092743700005070),(808,4243174508307478405146),(810,3481935),(811,3514703),(814,711649014735487006),(815,3187027),(817,1035908187906162790),(818,12507189738243388162054),(819,3383639),(820,2842967),(821,34760011924706101771370518),(822,3514711),(824,15054155518791203438630),(825,7674741843357728882828),(826,2842911),(828,534855082268526168386226962446),(829,3514715),(831,1089951383434608754),(835,3514721),(836,131951194357894),(838,1085481322938507406),(841,445884951620042758),(842,3449191),(843,128107534688406),(844,1058470170803519626),(846,62476170260686008290953803965177364546),(849,1121529913046425813),(850,3416427),(852,1414163272303001639),(853,1085494518957547718),(854,4021867635813772755010),(855,1116972981198831736),(856,1085495068109471917),(857,3383667),(858,3416435),(859,3449203),(861,297140974714950986839901093940),(862,8966135553199758000274),(863,1053922586415644778),(865,36574286111356581564579872),(866,1090000867430719627),(868,8966104026351018393747),(869,27506272499040244306853919),(870,117661569327182),(872,544998783139414076),(873,8597218685024632193230),(875,544999332895195192),(876,8634062630277010899082),(877,63778922938460),(878,3440734),(879,3473502),(880,1121529912375042229),(881,113260302041103),(886,133605830647955),(902,80273610948632),(916,133048558100567),(921,1896045683048497174),(928,102266997989527),(942,819735405792378934),(944,837749804301860922),(945,98968060395688),(947,8080651300866537078923),(949,129207784546474),(951,981864992377716826),(952,1441184320109936669),(954,1094498968695120058),(956,16175046861),(958,1058472916629209118),(960,299613227610234533880162320418),(962,4026990624),(976,1540348726613663766),(1028,1094495120471548102),(1029,1504246261309063238),(1030,196819561537603),(1031,196819561537571),(1032,14832836817),(1033,113813011112078),(1034,3383583),(1035,2629919),(1036,2213857004418918203417),(1037,19109680895795185690677187267669344262),(1038,936862535571259531),(1039,10551947470165694996502),(1040,1058459725644046478),(1041,3449209),(1042,3088705),(1043,1094503917638443206),(1044,3246987262537337356310),(1045,36574286111354382004453408),(1046,193519952723999),(1047,86867257516055),(1049,3088695),(1050,50033148035103),(1051,100954161428869262558674958),(1052,51682952740896),(1053,777460802746696892727100358698),(1054,3481959),(1055,8634058125027780444298),(1056,544992735825428536),(1057,1855549574715605048),(1058,14362288217),(1059,1058466873409683663),(1060,1040450275608486038),(1061,119311240405195),(1062,8523373161384681005198),(1063,116562259992721),(1064,954876934080757899),(1065,3547423),(1066,3506270),(1067,2482463),(1068,131951864815675),(1069,981834202628743191),(1070,114363101986887),(1071,7890714018136336801458602056630287),(1072,12618090908207934595091),(1073,1288079525166702606),(1074,13651113095330338922551),(1075,1094477525801844870),(1076,4206308038458818846738),(1077,1396182408629731366),(1078,118211527385238),(1079,1094498968694874259),(1080,1288059732078305294),(1081,12617969311018801094687),(1082,2629947),(1083,886401339703400408729478545442),(1084,1040449725315334286),(1085,3984920102270660771869),(1086,7600896314770914394139),(1087,9187564044875917443254),(1088,2892097),(1089,2744414),(1090,86441664338046867269173273),(1091,707150362641645626),(1093,2892123),(1094,132505983992020),(1096,1040449725382910154),(1097,3481903),(1098,1121514518809747640),(1099,4464634531777025081376),(1100,127008760782983),(1101,1040449725651321031),(1102,15385678982215023157279),(1103,1292563883072208918),(1104,3449175),(1105,2810143),(1106,26599578080260235488075790),(1107,10604380193),(1108,2547999),(1109,1080966175754780699),(1110,1117010367546572857),(1111,1117010367546597430),(1112,3416445),(1113,986407080079843475),(1114,1094504467595583658),(1115,2892111),(1116,3416411),(1117,2744607),(1118,1121524414682021974),(1119,990912328639307915),(1120,8486484121853924925523),(1121,1085481323207401670),(1122,8633787858466026315806),(1123,1121523865061097589),(1124,927841589400092687),(1125,972895731307430035),(1126,132505111175335),(1127,423355959239426062),(1128,972895730300936330),(1129,16175014089),(1130,282270278373146871828672757766),(1131,131957301846188),(1132,1040445877024571527),(1133,94909310753744483003056154),(1134,120410080493651),(1135,70730204160228680669446282),(1136,8634058125027579117706),(1137,968391031765778567),(1138,1630427866859126826),(1139,522468138336845856),(1141,986406530055766216),(1142,113812742193233),(1143,986402131404865678),(1144,14362001441),(1145,1585333595462557769),(1146,30225580694789332557447174),(1147,32342455320772237928316934),(1148,13872496542212319518776),(1149,837748151007264798),(1150,1693419988129865753),(1151,1116979576859156510),(1152,1360145915297710094),(1153,1630414672786972770),(1154,117653516001335),(1155,936862532081139847),(1156,1666398390298755122),(1157,117659958239255),(1158,1085496717041336520),(1159,117660227911766),(1160,121510196510876),(1161,16643465271),(1162,1117021362931564587),(1163,932325396946477086),(1164,1040450275608436886),(1165,8634058129426230091926),(1166,711635265403674654),(1167,132505379938511),(1168,8929210537655454359691),(1169,1630362445917470759),(1170,1612345298024710199),(1171,1058466322848465038),(1172,129207784038539),(1173,1085496717980573866),(1174,12765561280205473407007),(1175,98416425255046),(1176,986403230916870298),(1177,117659958689849),(1178,12618090910408166268950),(1179,13651108582383788974135),(1180,986406529451647123),(1181,990912328639144083),(1182,968388282986668167),(1183,3481963),(1184,11585073225236054728730),(1185,544986136473501727),(1186,117659959222411),(1187,1103514963975757970),(1188,481936841202163762),(1189,51681006338090),(1190,1396172513092231218),(1191,1044962121573064870),(1192,8634067138824709456011),(1193,1878064824006098994),(1194,481935743771099215),(1195,1058466323049865370),(1196,8486470663288824971398),(1197,1089992620221554834),(1198,1094495120404332698),(1199,1040449725315760270),(1200,114363102093451),(1201,995413729243398294),(1202,995413729243439254),(1203,1085485721589465289),(1204,118211594494102),(1205,120410617782426),(1206,968389382498336903),(1207,837768498281513018),(1208,14160715850),(1209,1121529363693240532),(1210,13872496542762007986201),(1211,810742502202261534),(1213,130307833077932),(1214,9187577558973267247304),(1215,136355885252797),(1216,963886330949066886),(1217,133605831188693),(1218,1094498968963555482),(1219,1058466322915647686),(1220,136905573990569),(1222,10551929440923711389721),(1223,1085487920612253835),(1224,990912328840241299),(1225,544998783139381304),(1227,423388948615282714),(1228,16644776141),(1229,6107578442),(1230,2028466290842674116885172300431366),(1231,127007620407462),(1232,1099011915513651410),(1233,8634067138824709456076),(1234,232749654376493142173167067150),(1235,175925618802717),(1236,11437499272096421175334),(1237,136905372786896),(1238,16174940265),(1239,13873037025297109286937),(1240,86441664356061815668711446),(1241,64987548258139110620332170),(1242,1040449725517127830),(1243,190221619118106),(1244,3394610785512663023642),(1245,968361341193633816),(1246,936862535235395729),(1247,3246987288378746650656),(1248,1085494518957400233),(1249,1585333594590093344),(1250,6107627552),(1251,3468397745861227175958),(1252,3407966),(1253,51682952347677),(1254,123314123327853821952589890),(1255,423371354281492506),(1256,423370803921633306),(1257,8966135548799832473746),(1258,657601420891463735),(1259,423369154989801494),(1260,118761685926023),(1261,51683221241881),(1262,114363102478471),(1263,932356186828890247),(1264,968389382498762887),(1265,172627285393434),(1266,8486475169637500305608),(1267,8486466158589753508040),(1268,8486488679886492393677),(1269,48384350765126),(1270,542278793642907660631004151830),(1271,1121523315976634537),(1272,1121523315976364201),(1273,1121529913046130869),(1274,73450914556265487358607560),(1275,8560329705974331457736),(1276,1040455772629557383),(1277,1121530463808970968),(1278,936862535235461255),(1279,8671005660219488985293),(1280,10551947481162623221791),(1281,30225580694789333429927951),(1282,10551929453568162258958),(1283,1040450275608510671),(1284,1117026313418997970),(1285,36574286156393677350109216),(1286,891425031574011810672575840326),(1287,986403780672577675),(1288,132506856521900),(1289,11437373169657520209951),(1290,8707921672962785788108),(1291,1121528814205984976),(1292,133605831123122),(1293,23879015370781403396653070),(1294,70730683825120790760251596),(1295,8634058125577939419334),(1296,10589525523050539737119),(1297,9187573055923462799573),(1298,32040297801453765893636102),(1299,1094498968963309715),(1300,1040449725516931207),(1301,79172958101591),(1302,16174940269),(1303,8929291605748087439565),(1304,14631010397),(1305,157783945576480),(1306,14020043460559512240179),(1307,1080993118353596618),(1308,3506207),(1309,1080993118353457354),(1310,128657693171867),(1311,8670960626971927077021),(1312,114363101405199),(1313,4464630028177397710880),(1314,2068998919981883390543564107759622),(1315,8855495625552529318092),(1316,10552235715936553009183),(1317,75264524642109967228846280),(1318,69521315270132644193656966),(1319,114859759901112006355673120),(1320,118211594018951),(1321,175925887434777),(1322,8929206035155875692742),(1323,1085494518957662409),(1324,1058470170803527819),(1325,8966203116541158547657),(1326,132506990485703),(1327,16175169737),(1328,1040455773166428295),(1329,9150679564477508780242),(1330,1094504467595583690),(1331,12322848430735546228806),(1332,67963555842068352477073370509482319890),(1333,6937420966373282454330931436748870),(1334,1058466873409495179),(1335,1058466873409249419),(1336,990912328638914717),(1337,113652309244507546731610184),(1338,1378133375638200343),(1339,916177787583101432530488442964),(1340,1085496717980950733),(1341,62871706699349633019265160),(1342,1117010919316668566),(1343,1049465170840576134),(1344,1085484072322023622),(1345,198468560125986),(1346,4280068014049029750816),(1347,1117026313418735794),(1348,8892371093253520957623),(1349,8966104026352293486731),(1350,1058460275534192779),(1351,127008761258150),(1352,75264524660114467851583518),(1353,1040450275608019079),(1354,8929215044004330766538),(1355,208914994790459),(1356,136354072559709),(1357,837756402579759239),(1358,837701420219359255),(1359,8523368657784717525126),(1360,75264635376620353927921863),(1361,132506655072457),(1362,118761684885527),(1363,120960977158219),(1364,1414224295265525810),(1365,121510733349021),(1366,75264524642037391272935456),(1368,972895730904850567),(1369,972895730502393991),(1370,1121528813870399704),(1371,1044962122311057576),(1372,1121523315238314134),(1373,136901546647641),(1374,262473514573408822846990909467),(1375,9187568552323835429075),(1376,1085496718383489169),(1377,837769590141607959),(1378,1085496717980852429),(1379,9187527987488173162550),(1380,136903762043084),(1381,8670987640872774353051),(1382,1121523315976560841),(1383,1040450275608289415),(1384,75264524642109967430238414),(1385,26599578125296231761788953),(1386,9187568552323835470040),(1387,1121528812863561843),(1388,175925820325920),(1389,1094495670428213395),(1390,828762947891413043),(1391,136905439715529),(1392,522480785271013458),(1393,1612416766616059942),(1394,108208048433055081739894822),(1395,1540282755446235158),(1396,75264524642037391272927264),(1397,120406858768467),(1398,130306826453197),(1399,14564376781),(1400,990912328974688403),(1401,120410617757789),(1403,819742003734659211),(1404,1085497818096500936),(1405,1044962122311327951),(1406,8486479672687237652682),(1407,1058466323519676623),(1408,8707921672962383143112),(1409,134704336044232),(1410,13208386729564038815782),(1411,986399382491603098),(1412,1666395090622799925),(1413,1058466322848104590),(1414,114363102224523),(1415,1058470171206344843),(1416,1711434386572542012),(1417,93696068076206599713513494),(1418,13208337187767973437495),(1419,4206308040108220506130),(1420,1080993112984207494),(1421,100066833784975),(1422,8117553796213143863435),(1423,63140763971218915807341201539184787522),(1424,1040455773233799303),(1425,1094493471136735379),(1426,1121529913046376658),(1427,1121529913046393045),(1428,1094495119531794579),(1429,9187564043225576104141),(1430,1058460275534569670),(1431,136905372598473),(1432,1121528812595175628),(1433,1094493471136538771),(1434,66497856824778177679360139),(1435,73450914551752541345202310),(1436,121510196502728),(1437,1338782651207984607975840436797446),(1438,108207753123015370616922210),(1439,544759813907237043329574289551),(1440,963870386419064855),(1441,4243016880121228558358),(1442,1044962120432017543),(1443,1044962121035997319),(1444,1089990971155439762),(1445,1121523865061081225),(1446,1040449725315375251),(1447,98967590600871),(1448,130306356682952),(1449,1067467474789310662),(1450,8671005660219421343883),(1451,5903674262249538740366),(1452,1089988765688963158),(1453,8966090515553747280019),(1454,616566985831239838194300747983),(1455,1950089428668301334),(1456,8892375600151817486536),(1457,9187582063123053093072),(1458,9187582063672540201140),(1459,74962367014719950362837190),(1460,116009685147786),(1461,972895730904776839),(1462,136351656386614),(1463,16644489273),(1464,66526560649241),(1465,1094503917571096746),(1466,579421832554398342737652990090),(1467,1711427238203187229),(1468,1612398074918617126),(1469,977397131509285006),(1470,968387732626915470),(1471,968387729405624455),(1472,1116992769119141913),(1473,123615100291544634567647238),(1474,175929981050912),(1475,1711543786435682336),(1476,122407096840658888262115334),(1477,1441184319908610073),(1478,819754099772031030),(1479,133605831155925),(1480,13651113095330339184727),(1481,1094503917571219669),(1482,711635267551420446),(1483,1058460825156141226),(1484,8892393620048891740359),(1485,120960977551507),(1486,28413151371729298268962848),(1487,1094503917571063974),(1488,73450914551754191149842636),(1489,601707171482019217629267410998),(1490,1121529913046163637),(1491,1094503917638443174),(1492,62871780391747587306209334),(1493,1040448076048335047),(1494,932331993881960478),(1495,1094498968963571890),(1496,963879732268687506),(1497,73450582456316567458594962),(1498,136349911556124),(1499,8043748777478558138458),(1500,1040455772025569414),(1501,1040445877024710791),(1502,986406529988247702),(1503,986406526230118547),(1504,119852807692343),(1505,136354072313945),(1506,1040455773166624934),(1507,66528306053219),(1508,132505111470283),(1509,73450730012249808406995078),(1510,1089984367642452046),(1511,8486321992267675230262),(1512,7969961829223346978962),(1513,124806650757288),(1514,5801308950768048777618012655312918),(1515,136905372827879),(1516,100066161795102),(1517,7490215850328657715346),(1518,6174736409),(1519,136905372598441),(1520,1294369),(1522,208914994651196),(1523,990912328639144093),(1524,4908912642396202648349303235002568),(1525,1630362445917470779),(1526,119857371389982),(1527,1116992770998689846),(1528,10604478497),(1529,1094503917571219657),(1530,1099011914909573335),(1531,1094495120471548039),(1532,1012654900665982928595003260938),(1533,1058466323049701515),(1534,6174670880),(1535,131951998803993),(1536,111833718681875605451677746),(1537,11438062316066542919730),(1538,13208332681419566997559),(1539,1094495120404078731),(1540,73450730016758360065032392),(1541,1035941176207327271),(1542,981870484633411611),(1543,708167594684214036332414230542),(1544,972895731106586825),(1545,1035883993079472151),(1546,1053944579600334891),(1547,1089937637928304672),(1548,837736057318883360),(1549,981871590654828571),(1550,6862891406993494630427),(1551,963872585442344983),(1552,1035858153482477591),(1553,1035926881885814886),(1554,132506722099345),(1555,1094495120403939478),(1556,1094495120404390089),(1557,11437373169657520111647),(1558,86441664356074460052430873),(1559,7969961829223145488518),(1560,1441184869798633497),(1561,11437247068317056942099),(1562,837769598330101899),(1563,12322888959833724805134),(1564,131951999287384),(1565,1824012830908153922),(1566,11437526324480443850790),(1567,224856839266338),(1568,1837523629790265410),(1569,8966171583096624423118),(1570,963885782534955094),(1572,413),(1573,1666447868389384290),(1574,114363102445583),(1575,1040445877024596103),(1576,1058466873409659027),(1577,126457193234599),(1578,1058466322915647623),(1579,73450766923757856256327884),(1580,117570471193471488694116358),(1581,1121530463808970936),(1582,1747451634826797090),(1583,4026990623),(1584,14955417426364607916704153666395979791),(1585,1085496716705767594),(1586,1085496717511073962),(1587,1121528813870096557),(1588,117570471175457090184601610),(1589,1612416773058781222),(1590,13283268087715086483494),(1592,132505983983824),(1593,247607957310049702933336121350),(1594,123323642009943586420613158),(1595,1094495670428688586),(1596,1711418439962632243),(1597,8195009592078595304595242908794914),(1598,16107429946),(1599,14942159955973921456143),(1600,73450582442805770187129014),(1601,8670987648569691422859),(1602,1058470171944542394),(1603,1058470171273437386),(1604,1121528812259319953),(1605,539769060099315557196938428422),(1606,1085496717980688557),(1607,10551960991959693385750),(1608,1058466322848464911),(1609,28413151371728746969301023),(1610,11807033199946923212832),(1611,14630912093),(1612,16107405373),(1613,1342130966965346331),(1614,136355549724761),(1615,113257818472505),(1616,9150404802557564420126),(1617,423388396711575583),(1618,206716307021912),(1620,1121528813870317752),(1621,7707602883516972952303497768403010),(1622,423388397919535130),(1623,1441283832623333408),(1624,3689767689094104064034),(1625,981886983952621703),(1626,6863008500583537827867),(1627,8080601732130087682126),(1628,122406174435901208373977103),(1629,132506654998697),(1630,10470162465),(1632,1693419987324821559),(1633,13208332681419566997542),(1634,65591937173778705698422924),(1635,1117005969499996217),(1636,12765561280206010277919),(1637,111829881506892948957519927),(1639,128657491050589),(1640,13208386729564038815799),(1641,86871888756769),(1642,74962256293718160368271494),(1643,94909827478753528142594168),(1644,131957100331051),(1645,927843788423381007),(1646,1747463182584586274),(1647,1966113),(1648,9150404802557497311262),(1649,136353266999374),(1650,136351924822074),(1651,1094503917571096749),(1652,119857371365409),(1653,16107421729),(1654,16107405405),(1655,8670987648569691291786),(1656,74961075593972016821092472),(1657,31133086873890274568036377),(1658,1117026313419038930),(1659,12482723873),(1660,7674566196924947480715),(1661,708167595791243879977809338390),(1662,1022435325195247754),(1663,15704342561),(1664,708167594684214036332414230550),(1665,8670987639219748421766),(1666,16107880537),(1667,117660227149882),(1668,1116994968343756832),(1669,8966104026349407748235),(1670,6174736416),(1672,1499169),(1673,133605495578802),(1674,136353266909241),(1675,14832845001),(1676,986399382491603083),(1678,416),(1679,347),(1680,126456052187175),(1683,1277985),(1684,711649014735487009),(1686,203417369329699),(1687,119854888337465),(1690,1117026308049682566),(1697,36574249217868434145509408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c20d81bb09cd 0x2f8454285650abe 0x13ec14c82b1051e 0x51404080e70856) (w 0xaac1548bd30286 0x120c24687ab006e 0xde21184710336 0x20609281210d11)) (q (w 0x219c1ea8191052d 0x220c41b40918b06 0x3c0e8805700c2 0x27bc16a80810122) (w 0x1f2c5d2836f1772 0xabc59080e70f56 0x27bc00840818f56 0x1eac04082ab174a))) (q (q (w 0x1c840648c8e8023 0x20607387970eaa 0x2f84258868b10a6 0x39c3e5842b0562) (w 0x122c3d58011055e 0x11c421180371306 0x120c1a3848d0336 0x30e2008c4830fca)) (q (w 0xebc4f280378856 0x1f2c15887fd12aa 0x345c0cd87ab08e2 0x120c3f284830022) (w 0x11c467b8c188023 0x1c82048c19b0f5e 0xff44f2411d8192 0x345c446812187ee)))) (q (q (q (w 0x1d42092c0110c9e 0x275c12381ab1842 0x50607386dd0b82 0x5043878b8113b5) (w 0x1fda0a1c0e716de 0xa9463c4145929a 0x2724458814311aa 0xb04022801501ce)) (q (w 0xf5422c845b1632 0x22e42a189e5075e 0x23520a1c0e71392 0x2c641608045002a) (w 0xebc1ea845908b6 0x150c2b282210abe 0x9ac36b814501ce 0xa440a1842b100a))) (q (q (w 0x11c43cb852103ae 0x17044e488b90562 0xdb41b080e70dba 0x2440cd81210916) (w 0x494008864f1a2e 0x1eaa048c091055e 0x484245819b0ef2 0x49668b80110c9e)) (q (w 0x50e3fb81ab0f2d 0xdc4f2855312f9 0x223423882b10a3a 0x4941b0836d0122) (w 0x345c32781210916 0x1de43f240378022 0x244090848a8123 0xdc0088d170c9e))))) (q (q (q (q (w 0x39c44f8c8e8023 0x2460ba8758806f 0x1f3a092c0e7132d 0x39c3614145979a) (w 0xee01d87588337 0x5620aac0e702a9 0x39c209415981ce 0x70607384b48377)) (q (w 0x55a0e8c0e70961 0x39c0ad415781ce 0x76e073845c82b7 0x1162147c0e708b5) (w 0x39c259429181ce 0xaae07384ae8553 0x10621a3c0e7082d 0x39c20a436181ce))) (q (q (w 0x104e073845e880b 0xe0a1c0c0e70701 0x39c1c2438381ce 0x105607388ce870b) (w 0x264a20bc0e70b91 0x39c4d8441981ce 0x116607389d68847 0x16b222dc0e70dad)) (q (w 0x39c36e445d81ce 0x120e073885488bf 0x29a2245c0e70dbd 0x39c4e8448d81ce) (w 0x12c60738a6a895f 0x299a259c0e70bdd 0x39c57444b581ce 0x1556073887a89f7)))) (q (q (q (w 0xb922acc0e71559 0x39c41c42e581ce 0x16b6073894a8b07 0x2b82128c0e704a1) (w 0x39c50545c981ce 0x193e073882a8bdf 0x1b6a329c0e71109 0x39c607467d81ce)) (q (w 0x1b0e07386d08d4f 0x30b2368c0e7139d 0x39c4a446d781ce 0x178e07385e28db7) (w 0xfb236ec0e71925 0x39c65643ed81ce 0x17ce07385f28dbf 0x328a415c0e715cd))) (q (q (w 0x39c22a483181ce 0x20e607389a488ab 0x3402328c0e70ca1 0x39c67d485581ce) (w 0x2106073884090f7 0x272a441c0e717a9 0x39c3d0488581ce 0x125e07384968f43)) (q (w 0x4da444c0e71a85 0x39c542413781ce 0x223e07389c6911b 0x27b244fc0e7191d) (w 0x39c5ce48cf81ce 0x39e073828291d3 0xa0e62d84f316c9 0x1d0a4a4c66d068d)))))) (q (q (q (q (q (w 0x4124a5c90b1682 0x14b429e410588f6 0x2536451836088f7 0x25e60aa881f1839) (w 0x190a4c5cac9153d 0x9ea4c9c43d0882 0x1cc1c84995846a 0x232e07288ca932f)) (q (w 0x2c0a4d2c0ed16d5 0x26c62ce859909fa 0xaa24e3c06f0705 0x55a4e4c39708ea) (w 0x30c2de49cb8202 0x310402285bc939f 0x3c24e8c2a90702 0x1c8a4ebc007001a))) (q (q (w 0x1a040e049db82fa 0x18e2505c81513db 0x18e21f3c3e70146 0x26d21f8c3f1012e) (w 0x30fc2fe463987a6 0xaa22fecc410b7e 0x14b45eb48b7916e 0x3e404b815494cf)) (q (w 0x1a1c15540978186 0x1172534c4330906 0x22c468e4a6b90a6 0x16408d8148950b) (w 0x2ab64298158953f 0x12ba283c1a10a0d 0x1bc50d4aaf8396 0x17a42e08c2a9437)))) (q (q (q (w 0xc6c18a898695c3 0x2ba6097846c95cf 0x1b6257ac6670809 0x492581c131015e) (w 0x25340ad4b21876e 0x2d9625c88009683 0x229233ac6750825 0x55a452c2d500c2)) (q (w 0x27fa32cc65910a6 0x189448f82d3142e 0x27fe0fd87aa8c4b 0x1e5a451c8a30809) (w 0x5c42504b6b8566 0x2e760fd824c9703 0x1b4e4fd86d30b29 0xe021eccbe907b1))) (q (q (w 0x19d424f46598cb2 0xedc1b04bcd821e 0x2f8e624868097ab 0x215642a89790f45) (w 0x25e628e835f1429 0x20625f4c4710551 0xc4c271481982e2 0x32c38a4c0f93ee)) (q (w 0x307633683609833 0xd824a9c9531a39 0x56e209815b06fa 0x742616c3a50a79) (w 0x205c0aa4c3988ee 0x20e0418cc4988f 0x1652637c0b30339 0x26542ce4c7989be))))) (q (q (q (q (w 0x24fc24549958b2a 0x324e0f6824a991f 0xe3c1c883331755 0x87c2dc4bab909e) (w 0x22b462488429947 0x195c24148438b02 0x32b61358784994f 0x9ac47888450c9d)) (q (w 0x193e1ca8b590f1a 0x14f42968cbb0bed 0x1f6426384c50c9e 0x19f41d78c44908b) (w 0x2f5c29285150b92 0x131c26284b70fb6 0x311642287dd0fb2 0x26ac65dc3950b05))) (q (q (w 0x15944fd842b11e2 0x1f6442287dd188a 0x13ac4214845898a 0x1f745ac864f0a7e) (w 0x10ac2c1464f8fb2 0xe5411a89fb188b 0x193c279853f05d6 0x23c426288450346)) (q (w 0x30fc529464f8fb2 0x120438b82691326 0x1e343d987690fa6 0x160c5fe8c490c5a) (w 0x28fa422c39511e2 0x2d644214a3f9556 0x7f448282469087 0x1364033806d0d26)))) (q (q (q (w 0x17dc0d586070436 0x210c3ee84ff117a 0x1f6c3ec878d09d6 0x122c41e845d0c3a) (w 0x74c482c53f0f82 0x21143ec890f038e 0x24ac422890483a7 0x241632781d30fb2)) (q (w 0x16ac2a282b7048d 0xe0432083550cfa 0x312436781eb032e 0x120c32b845d0c3a) (w 0x136c26c83e305b2 0x17dc0d582d30436 0x1f7427f88bd09fa 0x1da43e984eb1086))) (q (q (w 0x1f6c3ec878d0f66 0x241429f848b107a 0x1f6449588450f82 0x149429183270ed6) (w 0x74e32781d30a3e 0x210c66888bd0fb9 0x20f43ed878d09d6 0x74c3eb853f0916)) (q (w 0x1f620e9c8450fb2 0x252a327c8450a7e 0x210a3e0c24b0562 0x193c27987dd09d6) (w 0x1a5422f49058fb2 0x1f6c3eb8cd11257 0x181c64d81568faf 0x2e24067815496b3))))))) (q (q (q (q (q (q (w 0x1d2c5ac806918fe 0x65c2db8603137a 0x1bdc29685f70436 0x210c3ee84ff0a7a) (w 0x23c43d987690fa6 0x214c284890f04fa 0x136c16a89870fa2 0x11740e9848b107a)) (q (w 0x6ac32784eb0fae 0x211448287d50f1a 0xa4c23541d38fb2 0x32e422c42938aae) (w 0x2e140cb84b3082a 0x742b988d48aaf 0x924125858b007a 0x184c411815502b2))) (q (q (w 0x155c3168631102a 0x1f4c158874b1296 0x1e3447887b30ed2 0x243c0e9854304fa) (w 0x74e45687dd09d6 0x117430e89330f81 0x22f4487878d0356 0x16aa0e9c64f03a6)) (q (w 0x10c43214557950a 0x1b044d745f7885a 0x1bde2428bfc8c9f 0xb743b4c9490905) (w 0x5c11488f48f1b 0x56407d809701f2 0x8a614f8556812f 0x13722abc5670cf9)))) (q (q (q (w 0x1fda3e0c4bd035a 0x2f6c23547d18972 0x25c15e47d588ce 0x3940768688812f) (w 0x1f7664785128faf 0x1cb2421c26b0f5d 0x1cd63938735125a 0x12ba422c35b0a51)) (q (w 0xc6c1d644af83f6 0xb1428687b88637 0xe9c48643ad8582 0x2b641348722915b) (w 0xacc3cc845d0c6a 0x14ac31248bd93b6 0xac445e87ac8c4b 0x1d5c41887ac917b))) (q (q (w 0x127a478c9db117a 0x137c61248f594d6 0xe946778987098a 0xa6c1014905931e) (w 0x55c0108c590b6e 0x18b40e5841503de 0x171c42986091892 0x1494616490d88ba)) (q (w 0xe3c1938511121f 0x3474352890d00c2 0x1f9c48287ff0396 0xe9415a823d11e2) (w 0x276c3bf87f10f7a 0x200c3d688bd0eae 0x241611e890c91e3 0x31a4144829b0b6d))))) (q (q (q (q (w 0x316462e490d82a6 0x185c48684b308b2 0x55a486c45d0b8e 0x23c4381492d94d6) (w 0x14942fe822891e3 0x1fc43de830114be 0x1b3c31689db0efe 0x128c4e645fd9892)) (q (w 0xe041c287db05ae 0x29bc23583271366 0x2aac58382d107c6 0x1c0c39d85fd115a) (w 0x1f9c07e81010216 0x214c32b8a0102ae 0x1ef4037845d0906 0x1d5c4ed877f0fe2))) (q (q (w 0xb5e3e68803117a 0x17f603789050569 0x22b6236835f1791 0x1f3416b85fd0ffd) (w 0x1dfc3f887bd11e2 0x1eb445e875713b6 0x17f617488c285af 0x29ea3ffc33f1905)) (q (w 0x2ac2fd48c386be 0x23c645e87568bf7 0x92a482c06f0709 0x2534502493384d2) (w 0x2444237494981b2 0x2044638491188da 0x27360be8582935f 0x1012372c4350dc9)))) (q (q (q (w 0x117c4508d0d15d6 0x29ee16e8bd493b7 0x3c2575c35f172d 0xfe41ef4b599592) (w 0x14821efcb490b32 0x22ec4824b97867a 0xd0c26348bb913e 0xc7a5e4cbc512be)) (q (w 0x1b7202dc00700b6 0x9ec62d46dd88ee 0x67c0d185310aee 0x9dc2bc8c5a97ab) (w 0xffc469844c84ef 0x1052226cc5b1952 0x1fbc469c19718fe 0x98c0c58409089a))) (q (q (w 0x32c41580cb043a 0x11343f988d2889b 0x32c415821d0316 0x2c40c8444d84e6) (w 0x17d600385f49057 0x234e1c9835f0721 0x27f60dc8c5313f9 0x22e414482a30e69)) (q (w 0x303435385e70c46 0x33242a38be48e6b 0x188c45c88b10512 0x11dc24f810f0bce) (w 0xf54072842897b7 0x4cc33f4c0d85e6 0x10cc0e84c538262 0xb4c5648ab298e3)))))) (q (q (q (q (q (w 0x29360048a4c9567 0x28ba54fc17f153d 0x22fc4a84a2f86da 0x2c7645f8b1c92a3) (w 0x16a581c00d1605 0x544441405b833e 0x48616781209107 0x11522f8c4cb0be1)) (q (w 0xb0c1f3445582e6 0x206e161881a87cf 0x17720e1c1c31369 0x160409b45dd856e) (w 0xa0e0d18282826f 0x28120e1c2f30385 0x25ea08bc117007a 0x25ee5eb89ab17aa))) (q (q (w 0x1d0a5eac4330335 0xbe40ca491d923a 0x342c61384290256 0x213c49e4c8387a2) (w 0x1c42688d0991f 0x5945e2889905e6 0x204c5a8838e9937 0x32e62a9842096a3)) (q (w 0x24c2542ca850b51 0x26c265fc04b009e 0x2fb45fe4cc587ea 0x33363a0855e9993) (w 0x218a550c5771541 0x14f2431c29f1442 0x1e3a4bcc52b12f2 0x52a510c7190192)))) (q (q (q (w 0x9cc3d741e383c6 0x9b422d4cfb8e22 0x1f0c087879e9a03 0x30d40ec4d0f8e92) (w 0x1a9c0818156986b 0xf5410885628207 0x345e10e88d48d4f 0x346e0b5814d17e1)) (q (w 0x1e1a691c91d0eb1 0x9ac40248439086 0x9ac56c4d258f2e 0x282e50581569a57) (w 0x34c63aa806f0f95 0x34ce14f82a70e59 0x17c269bc4770f85 0xb740dd4d398f02))) (q (q (w 0x11b44ad846e9a77 0xcbe1a8832e92b7 0x34f622f869509b9 0x1843034d3f896e) (w 0x14742918b51038e 0x148a6a0c33505a2 0x34626a1c51d03c2 0x33438e4d458682)) (q (w 0x352621b84049a8f 0x2d861fe881116c1 0x34ec2028d470f25 0x2a2e1a28a8a9a8f) (w 0x352e26089ef1a85 0x33ca297c5790a5d 0x6542b1457982e6 0x1094235892f0156))))) (q (q (q (q (w 0x31dc1e889d9068a 0x7041cc8c4099e7 0x2e1c2db4d4d83a2 0x1c2413987589a9f) (w 0x89618482249aa3 0xb9c48f881d12cd 0xc00080dc903b 0x303426185628003)) (q (w 0x1ba2001c20f07aa 0x2b5206ec003122e 0x2a1248bc4f316c2 0xa743984a858aca) (w 0x354e21c864e96c3 0x1e3a6aac1cb0be5 0x2e043904cb5996a 0x2e565ca87589703))) (q (q (w 0x7426abc42b1871 0x1a0415e82a9044a 0x179c40a85e10c5a 0x10c423f4225853a) (w 0x4223fc2a9105a 0x245e5401192ba 0x2f2e1398706905b 0x1b4e4b58ac90da5)) (q (w 0x35660e480670c0d 0x1432619c0d31865 0x26aa6adc35106ae 0x18926aecbd706d2) (w 0x8b42cc462585a2 0x15dc1e58aff0abe 0xcfc1d0891f1262 0x2fcc4688a8e845b)))) (q (q (q (w 0x30ba1d0c4c105da 0x23461e38a19171e 0x294e392891314a5 0x1c1a617ca7912f1) (w 0x12e43d3417b82f6 0x2f3c3ca47078f52 0x357e2198582979f 0x2b9e57f8ae705a5)) (q (w 0x13c26b0c30d07e1 0x195c1c24d638d42 0x359e30281ce9acb 0x1062528c3d114a1) (w 0x2fcc1694d6996de 0x8dc0a64bf39726 0x8de0068059017e 0x1f4a6b5c10f0825))) (q (q (w 0x13243ef87f11722 0xabc3d547d3899e 0x2e2c639898c9723 0x1eec3f7877b0eaa) (w 0xacc22e86350e42 0x171404a80151722 0x2d1a4c6c2af0906 0x18c04b4d6d89e6)) (q (w 0x341c60f8745082a 0x1e94388879d0ebe 0x98c56c845d0c6a 0x18d424185c50bae) (w 0x10126b7c2af08ba 0x15dc2af4d718cda 0x96c46982d30796 0x2d1c27c82f70056)))))))) (q (q (q (q (q (q (q (w 0x1d5456987209ae7 0x20445f0846b01fa 0x157c12785990856 0xe5416983cb0aee) (w 0x21e446c88d3012a 0xbdc5a382b309f2 0x93e6b98d6d055e 0x35b412780770e01)) (q (w 0x1dc6b68700849f 0x93c26382f7124e 0x70c29d424f93f2 0x6d40038cfd1526) (w 0x34144e641c393f2 0x35b412781c30e42 0xe545dd875491b3 0x1c843f288d908aa))) (q (q (w 0x93c0e182af012a 0x205c40f41c39ada 0x70c5ae424f95b2 0x241e015890691b3) (w 0x8640d185330a79 0xcfc4f482af0012 0x98435181c313ba 0x27f446c89070986)) (q (w 0x277419f853f09fe 0xacc6888d6f0386 0x1d4441887e08433 0xacc6888d6e8a67) (w 0x1d1422a87a28d47 0x316436848d98e22 0x133c11381f10b6e 0x8a42d3826117da)))) (q (q (q (w 0x1494406880f13fa 0x14fc29e84eb09fe 0x122c3c286cf107a 0x236414f85331892) (w 0x86415986a3120e 0x5415780951a22 0x1cd406e42198386 0x5240f88a310de2)) (q (w 0x164c65980bf04c2 0x130c29b82af13e6 0xd8c1b28d111692 0x60c1938333165a) (w 0x2ce4030807d005a 0x24f44ee8ac90896 0xbd44b688e316fe 0x2410c89a501da))) (q (q (w 0x2b244d2402d8386 0x25205fc02d073a 0x34442c183a50dca 0xb41ca80bf055e) (w 0x263205fc701005b 0x3b45bf402d805a 0x2fc03b802d01bb 0x3b44b6402d9a22)) (q (w 0xd0c586852080ef 0x2bc0558956817f 0xfe419b8a808307 0x124a0e1c4211362) (w 0x8663c28d0d0b0a 0x2422113ccf513b1 0x4bc5d94585875e 0x1a8e6138c830256))))) (q (q (q (q (w 0x1cd608d807102d1 0x20365dc841f13a5 0x315a407c88115b1 0x25ac3698ac90aee) (w 0x1a8e1e886a302c6 0xb4c1898cb914ad 0x2b2451189fb0a7e 0x2dfa369c4f31aba)) (q (w 0x2f140b28b1b0062 0x236646982d29103 0x1662471c0c90e49 0xf1c2bb8425199a) (w 0x7624e6c2d3131b 0x27f61ce8c6308f6 0x295e16784491811 0x1cd2569cc1113c9))) (q (q (w 0xbcc46c473582fe 0x222e445829091b3 0x236650383c711b1 0x166a58dcc790841) (w 0x137c6404b2d999a 0x2b42144bbb8842 0x156e2ad855f09be 0x10845dd84df0d4d)) (q (w 0x1af25ddc55b0b22 0x9bc3c246bd840e 0x1fc43bf85bf187e 0x30465c58c729813) (w 0x8ac1f7830b1a71 0xd543c2845b1082 0x1dfc5f181d10382 0x110c139817d0f7a)))) (q (q (q (w 0xc2c1cb8d3897c7 0x21042c1822b07de 0x1dfc3c28c1708b6 0x110c139817d0f7a) (w 0x2f8c39143ef8e46 0x318e064889e97c7 0x108427585c30ff1 0x324564853f1356)) (q (w 0xf4c134875712d6 0x19fc6298799117a 0xe944c7893d055e 0x1dfc5c381968b87) (w 0x18b41cb86410fe2 0x2ff421e84411162 0x1f346868d1d1892 0x5f43f887bd0b86))) (q (q (w 0x2f8c40188070e46 0x1f6c21a8bdc8cff 0x19fe16b87230cfe 0x2ba406084a50ead) (w 0xe0416a8327084e 0x1d5e24186570706 0x1f343ab806f11e1 0x2e2c0cb47578b86)) (q (w 0x120432087570f5a 0x1ca422084a70fb6 0x1ef43bf842b087a 0x201c391817d0fe2) (w 0x18d433f847117c6 0x9f416b44a788ba 0x1ef46048d4c8e53 0x1e623abc17d0fe2)))))) (q (q (q (q (q (w 0x170c15787db01ee 0x2f9c1d787570f9a 0x201c23888850e76 0x5f424186870cda) (w 0x19fc25387290f5a 0xb5a253cbe30e46 0x200a16bc799055e 0x87c12344a7894e)) (q (w 0x190c3fc85bf0356 0x17041ca83971356 0x1e14403843d0882 0xfbc686845f17fa) (w 0x200c3f887bd0efe 0xfbe391817d04d2 0x30fc33e82a50ae9 0x1e1421e8c2d0a4a))) (q (q (w 0x1fc43bf8c171a1a 0x1f340be82691006 0x1c8c3f3847707de 0x190a16bc2d7094e) (w 0x34342c184730732 0x120c34389c91326 0xb5e16b870287df 0x424259809f0825)) (q (w 0xe02220c4830cf6 0x11ac1938471116e 0x2fa423344a788de 0x196440a83270d02) (w 0x129e25380fd02ae 0x202a2bac327136d 0x3440ad45c388a6 0x273c4c9415b8772)))) (q (q (q (w 0x196661f8cac8773 0x1da233ec30b0be1 0x319c156467f8872 0x45e08b81548e07) (w 0x2072391cb6f0f09 0x1d042ce4729859e 0x130453c8ba08e77 0x1d5e5cf82d68e83)) (q (w 0x10c4256832d1015 0xb743c683610eff 0x1e66241866d0cae 0x330439284f30e41) (w 0xa3a3d6c4e709d6 0x17ca3dec4a9081a 0xb7c1c147cd8572 0x12a4148899d00da))) (q (q (w 0xa4621884ad085a 0xb7e23984750c3d 0xa441b0809b0f79 0x1e62148c2dd1a76) (w 0x12b42068c3700da 0x195c336867b0522 0x170c15542918906 0xcac3e0832c8557)) (q (w 0x187c2fc885f070a 0xaac1cc83970956 0x122c33d8687107a 0xb741d883b70906) (w 0x1c4c38584830cae 0xed416b432d8e36 0x12dc1cc84ab13a6 0x6ac16a84dd0556))))) (q (q (q (q (w 0x5a438780fd0852 0x3a403a82b30562 0x5ac38d870b0012 0x2942d74383875e) (w 0x3564125824d18ba 0x33dc38780c10356 0x1c2c15882b312b2 0xdd41d7871b0e26)) (q (w 0x2f8422e861d09a2 0x195c19687170706 0x20f424186870cf6 0xcb60c28be10916) (w 0x71c38f86290a41 0xc9c19584530572 0x6b4170838503de 0x1824367832d00da))) (q (q (w 0x120c22e8c490cae 0x26ec0b38cf8865b 0xa4438b842515a6 0x1c2c268832d0856) (w 0x6145f0817b0e36 0xa461ba83af02d6 0x115c02b81c70f99 0x120c32b880b064e)) (q (w 0x33dc16a808d072a 0x1c408d816b0562 0x5ec0c2805917c2 0x2a7c2008236865b) (w 0x204404642378236 0xcb42108237846e 0x5ec1d7807100b2 0xcb65f0816b030a)))) (q (q (q (w 0xe1415c84570da1 0xe0e0fd84830cae 0xcac38f84c10d31 0x120c32b8385064e) (w 0x1841c182d70763 0xbe4386811902d2 0xcb44dd842905aa 0xac41598cf70e1e)) (q (w 0xebc0b58be102f6 0x1cd2196c2910e3a 0x44c1554383928a 0xec403680670efe) (w 0xedc16b871b0e16 0x120c32b8c490d02 0x69c15d824a8227 0x44c16a84110f5a))) (q (q (w 0x1874148871d0562 0x1c3c62486c108ba 0x5ec19683830e2e 0x14a2089c18517c2) (w 0x149429081c703e6 0x171c19383290e3e 0x11744cd89550452 0xac467b84770e16)) (q (w 0x2f84159870f0226 0xa4656489cc8227 0xaae1cf805f0119 0x213c16982e71379) (w 0x26ec5ab870c8653 0x1e449e808d00b2 0xe7e1d28720865b 0xe7c1c7432d865a))))))) (q (q (q (q (q (q (w 0x26f21d8c4c1069a 0x6ac26e82d5073e 0x332c16b83b10e3a 0x1c5403c8451096e) (w 0x117c35b848b107a 0x149423b8228873f 0xe3c0ec834d0a3e 0xaac22883a500ba)) (q (w 0x1c5c1c1839f0e42 0xac467b82ab065a 0x44c38a80790e1e 0x6145f0817b0566) (w 0x2aac4c8405d82d6 0x241c18b870d05a6 0x1c841d28537137a 0x122c49f85110a4a))) (q (q (w 0xaac67b81cb064e 0x5a4158871f11de 0x1c6408f80791616 0x5ec159838300ba) (w 0x44e0b5818517c2 0xb5416e87ad0e39 0x1c541d78b6906c2 0xea451641d98182)) (q (w 0x11ac2388aab0452 0x120c360866d03b2 0xacc387811f1892 0x1aa44d441d997c2) (w 0x1494114431783f6 0x2b6c2388aab14be 0xae415d831705ae 0x171c0b480750e1a)))) (q (q (q (w 0x47c22e81d90c3a 0x5ac5f082b30e1e 0x1c641588cf70e42 0xacc38b838300ba) (w 0x44c0c28be102f6 0xf4c03a870c8227 0x7664dd8bbd02d2 0x71c15cc1fb0b59)) (q (w 0x2a2c1a2805705ae 0x1c841928a1080af 0x15c003805b010e 0x33dc0ec807100b2) (w 0x1c6408f81130562 0x5ec159870f00ba 0x15e0b5818517c2 0x12242438ac918ad))) (q (q (w 0x44e5d782d680bb 0xb5a0bdcbf319e5 0x3343cb41d9913a 0x2d423542bb8e42) (w 0xcb634d8c6c816b 0x15241c1c56305ad 0xb5a1cfc3af096e 0x1b3c51a43b1905a)) (q (w 0x103662486d1024a 0x1e7a208c06f1259 0x115e3e184539062 0x43c4f144738822) (w 0x56e084815a8953 0x12ae531857b1341 0x11a61a08aab08d1 0x14ba256c8b505ad))))) (q (q (q (q (w 0x2b8c2ce451f8982 0xf461e882d68ac7 0xb5a103c20705ad 0x157416b420b8416) (w 0x157e2af82d68abb 0xb5a260c4c105ad 0x150c263457b90ce 0x154e2a982d6898f)) (q (w 0xb5a10bc543042d 0xf2c16b43c7878e 0xf3e1e782d68797 0xf821eec54307b9) (w 0xf5c16b43e18a86 0xf561ea82d687af 0xb5a10ac5430429 0x84416b45778aee))) (q (q (w 0x83e10782d68423 0xb5a2e1c5430d89 0x150c4a3462992ba 0x13162a184c48d53) (w 0xb5a362c54312e5 0x282416b4717930a 0x1dfe53182d68e6b 0xb5a3ccc54314a9)) (q (w 0x296c16b47ad9446 0x1f0641382d68f7b 0xb5a3e6c98305ad 0x2c9c16b47db9432) (w 0x1fc62a18ad48fcf 0xb5a12ac25505ad 0x202416b47f994ca 0x201e2a18a949007)))) (q (q (q (w 0xb5a404c54315bd 0x1b8416b481d9646 0x209e59482d68dc3 0xb5a416cb6705ad) (w 0x2d6c16b485f971e 0x126e2a1849a90cf 0xb5a44ecb9305ad 0x2ecc16b48b595b6)) (q (w 0x8c611882d6916f 0xb5a281c50305ad 0x2e8c16b48bd974a 0x251e54382d691e3) (w 0xb5a4aec9f505ad 0x2fd416b497397ee 0x1dd63ba82d69307 0xb5a4c2c9d305ad))) (q (q (w 0xc8416b4991980e 0x26de61482d68643 0xb5a4ddcc2705ad 0x2dcc16b49cd93e6) (w 0x274e67382d6939f 0xb5a18ec5430639 0x342c16b49a19342 0x21be43782d693e7)) (q (w 0x28ba4faca2705ad 0x34d416b4a098a86 0x14ee2a1853a9433 0xb5a146c5430519) (w 0x150c49046c98d92 0x1bb637682d69243 0xb5a511cc4305ad 0x315c16b4a2798ee)))))) (q (q (q (q (q (w 0x28d659982d6945f 0x2afa0a2c5430289 0x150c1414a558a86 0xf662a183d88507) (w 0xb5a2bec5430af9 0xa4c16b4a5b974e 0x9de13b82d68527 0xf7a4bdc97b05ad)) (q (w 0x150c5a443df8a86 0x298e2a18bc894bf 0xb5a532cc0d05ad 0x2c9416b4a879542) (w 0x256e2a1895a952b 0xb5a550ccf305ad 0x352c16b40118022 0x14be29782d6957f))) (q (q (w 0xb5a545ca8b05ad 0xc16b422d845a 0x1a9e35382d68007 0xb5a431c86305ad) (w 0x150c48b43a18742 0x1af635e82d6922f 0xb5a2adc55b05ad 0x1a8c16b4ad397e6)) (q (w 0x150e2a187d28d47 0xb5a3e9c80d05ad 0x236416b480d965a 0x26364c682d691b3) (w 0xb5a468c8d105ad 0x1b4c16b448f891e 0x89e11382d68da7 0xb5a52bca5705ad)))) (q (q (q (w 0x294416b4ad59776 0x2b6e59b82d694a3 0xb5a56fcd1305ad 0xa4416b47418e82) (w 0x17602e82d68523 0xb5a0bdc17b05ad 0x147c16b44ab8956 0x147e42c87aa85af)) (q (w 0x262e00680091315 0x1c42574c2690f09 0x14459a4b2384d2 0x122c25c850e964b) (w 0x9dc26189cc8a1f 0x1ea412887a684ef 0x18bc1158952964f 0x18be22e85c703ee))) (q (q (w 0x1162476c06111d9 0x1c843cb826903f6 0x2abe0fd8aae9653 0x1cac38781791109) (w 0x11c468641798856 0x10ac6b44b2d8856 0x193c3874b338f36 0x119c1fa88068c9f)) (q (w 0x2cd6450845e900f 0x2c42af4b37926a 0x2d6e0f8855e9693 0x10525b3c17d0e1d) (w 0xa7c3c24b6980c2 0x24b607e892c96e7 0x26565ef84fd1329 0xa1a5c7c47717f9))))) (q (q (q (q (w 0xea42a04b93922a 0x5f402b43a989fa 0x1aae52e86aa8a83 0xaf252ec92b09b1) (w 0x2096135858b104a 0x5625cfc2b316cd 0x2b44dd48a39146 0x1bb645b81130dda)) (q (w 0x2b243cd8b6f0335 0x260c2b28b670856 0x11ac238896b0986 0x22c37748b787a2) (w 0x1d7418c804f0092 0x26dc45b89731006 0x1c5c314896b05a6 0x1bb4089821107a2))) (q (q (w 0xa4c4c143198986 0xc62149c6ed0226 0x25cc517875d17f6 0x8441e8896b1592) (w 0x222108c6ed0226 0x10a401486ef0302 0x5540ab80c100c2 0x4bc40a874316ce)) (q (w 0x25cc21581d10d02 0x1244478836706de 0x84407e81290266 0x1bb41e88b670e6a) (w 0x22614987cd08e2 0x26fc1ca853d0f2d 0xbe43c584c30a2a 0x2d9c214896d05aa)))) (q (q (q (w 0x289c193808907a2 0x1d0a097c9730856 0x3045b380e90966 0xf4423580fd025e) (w 0x137c29b8796825f 0xb4c576833305fa 0x157c18a83ff1096 0x2ac0588429091e)) (q (w 0x11ac029812f0eba 0x4be04483d1144e 0x4ba0c0c56516b5 0x1d0a108c797135e) (w 0x2ea409683950932 0x255c0c180fd0eba 0xf445b38a070986 0x25cc09784710112))) (q (q (w 0x60e108848f0182 0x14942f388b116ed 0x1d0c39585210846 0x4b454589910f0e) (w 0x118c055875d17f6 0x25cc097847116ce 0xf44108848f0182 0x74421e8caa8527)) (q (w 0xc5634086cf0552 0x1e243c883199892 0x1424097847116ce 0x200c26082fd0602) (w 0x1594044870f0306 0x18a41a2892f0abe 0x8444b9848f0526 0x1a8c5b6429387a2))))))))) (q (q (q (q (q (q (q (q (w 0x214c21187430f2e 0x2d9c2d4888d0daa 0x60c24780c108e2 0xbb4555872b0546) (w 0x84440180890986 0x2db4686436f825e 0x1e1c1b78565101a 0x123c23883d116ce)) (q (w 0x200c04484c309be 0x226149812f0422 0x1d7450783271175 0x2241588b030e86) (w 0x25cc1e88b670526 0x123c060880305aa 0x2260c1878b0422 0x242a097c4b70ac1))) (q (q (w 0x2e6c3ae41838112 0xccc1ce89dd1a8a 0x8460bc82cd0912 0x1e6c5f789ad0b11) (w 0x117c411842b1592 0x167c6258be68527 0xc9c2f1850d182a 0x1adc352829315fa)) (q (w 0x343422f8d1d08e2 0x10ac5b38793179e 0x844573879502f2 0xdbe34f8a728527) (w 0xd5423e88230d39 0x2fbc686845f0b06 0x1e44268887f0f36 0x1e5c2158b670f12)))) (q (q (q (w 0x32ec1494423898e 0x1e5c1088ae70846 0x32ea108c42b16ce 0x1e2a149c42b16ce) (w 0x10ac4e2878f0422 0x29c44a5443d96ce 0x1e4c6a3878d075e 0x1e3c21e87971356)) (q (w 0x11c41498179138a 0x22842158b671a1a 0xa4e56481d308be 0xdba21ec3b705c9) (w 0x1e243c88c3b17de 0xa4c599436f8f36 0x118e07e8a0a8527 0x12dc53c8423179d))) (q (q (w 0x10ac4e2878f0526 0x1e4a286c79716ce 0x16043ca842306ee 0x117c35b86951666) (w 0x1a7c2868d1d0d4a 0xe6416586611876 0x27143c782110f16 0x343423e87910b06)) (q (w 0xa4c1a78b670856 0x14ac1b942118f12 0x1bbc02f82110672 0x1e3c23883950f2e) (w 0x10ac4e28d0d0b06 0x5e6149817916ce 0x117a108c22f0429 0x9ac15e42158d6e))))) (q (q (q (q (w 0x1e3c5e0824a845f 0x292c5688ad68527 0x229c0398d2886e7 0x19740168b9486ef) (w 0x143659a84048847 0xebc06089d70846 0xaa2211c74b015e 0xe944cb45619116)) (q (w 0x269432e841f0dd2 0x1d540578423083a 0x1ca44288a808847 0x1cc427838c8b3f) (w 0x3045f08b688d3b 0x19d2351c3930846 0x1bc443d8675821e 0x4c1a082af0df2))) (q (q (w 0x236236ac3af064e 0x1b52406ca63133e 0x10744d286a3114e 0x1b5606080af0846) (w 0x39a33ac675103d 0xf1c12f83df101a 0x26940578391109e 0x1b540398257083a)) (q (w 0x95e35180530682 0x213c12fcc4d0829 0x1d8433a876f078a 0x95c3868171055e) (w 0x269435183270daa 0x2bc1d780c1083a 0x22846a442578846 0xb4157809508be)))) (q (q (q (w 0x2bc1d780c101e2 0xf2c16940f184ae 0x241c46984c7133e 0x95e01584e9124e) (w 0xf7e02480530291 0x2ec2211cc1d0905 0x3c605780f1083e 0x1582351cc970551)) (q (w 0x241c1c98395064e 0x3ca2b0c02b0066 0x11dc2b040f381e2 0x2ff236ac8a70df2) (w 0x325c5fe470d88e2 0x1d345f68560901b 0xebc36a80ee8ac3 0x20d236ac0af01e2))) (q (q (w 0xebc2b087e5072a 0x3bc36a893d074a 0x158607980af01e2 0x158236ac67b0825) (w 0x67c46b456197c2 0x1314290899f036e 0xcfc3ff804d197e 0x148a026c987124e)) (q (w 0x2a040268191032a 0xf14493833f0056 0x3c4057856107a2 0x562026c0f3083e) (w 0x184015865d1a52 0xe4c2b0c0af0182 0x3cc20f84830b8a 0x20d434e8700906b)))))) (q (q (q (q (q (w 0x3cc1e2841f1502 0x247c48380128d3b 0xd041e280af0e02 0xe4241ac0f30d3a) (w 0x213c24185c50ac2 0xd041e2841f106a 0x23822b0c0f30d3a 0x107c057865d0056)) (q (w 0x2bdc02680f30ac2 0x2bda34ec0af01e2 0x3ba41ac0f1015e 0xb44057834d13be) (w 0x158420e841f0f32 0x2bdc078804d01e6 0x23823ccc0f1015e 0x241a425c41500c2))) (q (q (w 0x229c4254851923e 0x1342b0841f0182 0x212e07988350d3a 0x1a7420f80c104bd) (w 0x1e641e3884b109e 0x9c077425f81e6 0x2bc1c6834d1186 0x20d42b0841f01e2)) (q (w 0xf1c425884f009a 0x97c0b580f30f32 0x9c0158376804f 0x27b2013c25f015e) (w 0x2bd4340404d8cce 0xe940c286e50382 0x9a078c3af072a 0xe5402640f38566)))) (q (q (q (w 0x3d421b8907080a 0x2bc1d780c103a6 0x53c5da404d81e6 0xaa414c8bc308f2) (w 0x18b434082bd0382 0xd3402980491892 0xe741fd83f7078a 0x4a12fc395123e)) (q (w 0x13e1c889bd009e 0x107c07480af04be 0x2ff212fc027009a 0x124119814f1462) (w 0x26241a6827b00a6 0xfe41fb83c51362 0xe5448f839d07f6 0x3a420e841f009e))) (q (q (w 0x97c0798027015e 0x3d407889068093 0x304024804f83a6 0x3312024c0f3015e) (w 0x1f4019885111a6 0x3cc01380af01ea 0x8ce4ea875c81e3 0x107420f85990386)) (q (w 0x98c5b780f101d2 0x3cc01380af0092 0x2bc060804e8093 0x266c5db404f81e6) (w 0x12419f8343009e 0x1261938027075e 0x9c07480af0d11 0x3044cd8292809f))))) (q (q (q (q (w 0x117c2e08143075e 0xca438040f181e6 0x3c40b284c7078e 0xcdc01380e901e6) (w 0xc9c02783410686 0x95c46f404f8092 0xcc013807d0062 0x2bc07980f5128a)) (q (w 0x213c38040f1809e 0xb3c4be41c38796 0x2dec0e183dd0d52 0x9c03e8391009a) (w 0x3c405780f50066 0x13c4a2834d0092 0xccc1ed40f181e6 0x25f402641c385a2))) (q (q (w 0xf6c3ab82cf07f2 0x3c419f8b7b07c2 0xc403e80330386 0x2bc024804f01ea) (w 0x2602024c0f3004e 0x3cc019c033083e 0x1340b38392809b 0x1cca024c0270092)) (q (w 0xac43b0845f03f6 0x1245b381ab0182 0x13601380af01e6 0x24bc3ed884f0025) (w 0x13602680af032a 0x3cc0b380330721 0x108a019c04d004e 0x74c5dc804d85aa)))) (q (q (q (w 0x304019866302ca 0x2bc0ca80f3075e 0x120c33680f68067 0xcc07481d300ae) (w 0x1245b38027075e 0xfec1ef403381e6 0x349c1d183291672 0xe4c1c888d3030a)) (q (w 0x5ac0798945083e 0x9c019807b0092 0xce5648bd0804f 0xf0a024cac5185d) (w 0x108c1f280a30cca 0xf403582dd0f1a 0x3ea027c4150966 0x15e1aa80f91ac2))) (q (q (w 0x1e22078cc3f0579 0x329c48240f3855e 0x1e8207bc7b101eb 0x1f720b5c7b301b2) (w 0x70e16282c10396 0x10d438942578f3a 0x281c013884884bf 0xa4e158874684f7)) (q (w 0x120c12b8657120a 0xca63d882c1057e 0xcde29b83a50de5 0x2cac1bbcac904f5) (w 0x149427983368787 0xca468e86a5075a 0x9ec0b543db8a12 0xcdc27588410856))))))) (q (q (q (q (q (q (w 0x1d1c1ed87bf04d6 0xeb429284830cda 0x14241948d1d0d4a 0x24da0b5c2570562) (w 0x2b4a194c2c3058a 0x2a0219bc4c1158a 0x19a43d043ad95fe 0x1ecc08780d90826)) (q (w 0xcdc642827b0f6a 0x130413e82c30582 0xafc07b816b0f72 0xb046b540f78582) (w 0x85419443db8586 0x1cba07bc0f7042b 0x1ecc555894902de 0x247c540889105d2))) (q (q (w 0x255c236806107ee 0xb0c15f833f1616 0x5ea0b7c16b0f72 0x29e44c182d30806) (w 0x3d20bdc4c10f7a 0xeb207ac2c1057e 0xca619f827b05e6 0x36417b8c911681)) (q (w 0xca409887b30c56 0x1ec40b780fd0266 0x1ee416182bf01ea 0x3de07b879d02d6) (w 0xb0c15f80d90845 0x2f8423b88e882df 0x9ec21582c30582 0x1ed40a8816f0f66)))) (q (q (q (w 0x3d43d840f781ee 0xa4c07bc0f702df 0x1dd402482d28527 0x5ac3dc84c10f7a) (w 0x41439743ad8526 0x1f3438b814f0f6a 0xb4c10980a70162 0x7740ef8049128e)) (q (w 0x2f5c1b881c70346 0x8f416084ad0d56 0x1ee4149879d0982 0xe1c46640a782d6) (w 0x13dc28082fb14b6 0x30d43b18bb9139e 0x14ac26089470366 0x11dc20b41058a5a))) (q (q (w 0x2adc10683cb0f6a 0x95408281a10956 0x14942958ad3053e 0x8f416182c1014e) (w 0x1e740b587b90982 0x29e10a83ad0526 0x1d1c05382b10f39 0x30424c40a781ee)) (q (w 0x6ac69e40f792ca 0x29c3db82c5057e 0x4162bb82d2814f 0x3212053c0a70f75) (w 0x217c64d416b8982 0xf6a0d9c4c104f6 0xabc3ce41dd9a3e 0xafc4f541c38386))))) (q (q (q (q (w 0x29c07941df8586 0x95c0b587b881e7 0x85612f81ba841b 0x3da12fc3cb1529) (w 0x25843a38471072a 0x18a465e80fd0566 0x263c1a088bf1a8a 0x1eec05387890e52)) (q (w 0x3f450d40f787a2 0x1d1c0ba82c1057e 0x26ec06088ba8527 0xafc3a381750526) (w 0x3de07b87b10582 0x1e2407b80eb13e5 0x145429e40eb814e 0x18ac4df8227072a))) (q (q (w 0x1ec4526842b1592 0xcfc0bd8aa10672 0x3ac1e882c1057e 0x1e243a381750f76) (w 0x1bca07bca27014e 0xa41af83650116 0x3b403b84290696 0x3ac053878914a2)) (q (w 0xa4e07b83d1144e 0x10a4576835f1731 0x3944fa8a4d0696 0x3dc149862b0006) (w 0x1eec0538789144e 0x2072001c0eb07a2 0x1eec0538789135e 0x258c244813481ef)))) (q (q (q (w 0x18ac07689bb055e 0x3ac1e880a70f12 0xacc00180f70006 0x1e22001c0a70f12) (w 0x77a075c0a70566 0x3de00187b30866 0x11ec13c86e117a5 0x83457e8135990a)) (q (w 0x1ee43d8822d067e 0x1d1c001825701ea 0x1e2415787bb01d6 0xe07b87bf014e) (w 0x3de12a83370e81 0x293a0efc42b149d 0x7743a3420d9aae 0x1e7405387890566))) (q (q (w 0xe00187b501e6 0xb0c15f82150f65 0x1ec464287b481e7 0x95c07a83db0f72) (w 0x347445c82af0f3a 0x3ac3a38003098a 0x3ca001c0a70f12 0x19dc03088a110f2)) (q (w 0x19d41ed8bcd0182 0x1d1c0ba82c30582 0x1eea079c00301d6 0x18411c86f3074a) (w 0xba454087ba81eb 0x3f42368b07090e 0x3d44e581570e5e 0x1d1c0ba8a390b8a)))))) (q (q (q (q (q (w 0x1ed419f800301d6 0x11aa001c79d01e6 0x5ba079c3391366 0xabc07587470006) (w 0x2242001c0a70f12 0x1ee2075c27b1022 0xc05387890386 0x6841038ab68007)) (q (w 0x6c410940a78982 0x130452d80a71a86 0x1940868156814f 0xc0618bf881eb) (w 0x6c61d3853c82df 0x31520e1ca3302a9 0x776523833f190e 0x8561e2812108d5))) (q (q (w 0x5c463188171861 0xa4e230896284af 0x2dfa15fcac90b39 0xcfc31442c180fa) (w 0xb161d2893c8587 0xbee21283fd14f9 0x345a1a5c8eb12c5 0x28141268c2b007a)) (q (w 0xc429861d097e 0xd96072863886bf 0x16fa1c3c00902ca 0xfbc22c8785043e) (w 0x5f6001817d04d2 0x24620bbc1770ee1 0x20b21d6c2d315a6 0x140a1edc4c112f2)))) (q (q (q (w 0x6d41e883db0b22 0x21343e087570852 0x22641d0889d15a6 0x13040038a9305f2) (w 0xf54468877e8743 0x1eaa1edc4c1001a 0xf763cb88051a56 0xf7e1098507014d)) (q (w 0xf7c4a381a119a9 0xf1c1d682cd06c6 0xe841ed84c1130a 0xeb41e3842487bf) (w 0x29641ef43ad95a6 0x13042958b1906c6 0xf7e1d083db075a 0x29c0e2808b0e01))) (q (q (w 0x13044948947001e 0x7bc42b8102814f 0x346c59287cb00de 0x15740d3897f0476) (w 0x29c0d0820709ca 0x14ac1ef82b30efa 0xda458780470022 0x1540ea81d70ff2)) (q (w 0xe841ed819100a2 0xeb43b581c705a2 0x273400740118982 0x2afa007c4c113e2) (w 0x2ee44c2841b0a5e 0xcf40ea81d7001e 0xeb43b583a1001a 0x30d2007c0110982))))) (q (q (q (q (w 0x296c10581b7033e 0x1a9c4378ad50706 0x44007819107aa 0x13041d6876b0742) (w 0x26ec4158112801f 0xeb43b5800f1322 0x1e12007c4c10742 0x19c2d740119a4a)) (q (w 0x31a2023c00300da 0x15600184110086 0x154053c2b10ea9 0x11c0f7827f0f56) (w 0x91c04e821f0b6e 0x1e5c0a18d250496 0x17043e587ef0ef6 0x44245889308be))) (q (q (w 0x18b415883dc8207 0x10c0ab41919892 0x1d546348c7f03de 0x87c2db81970322) (w 0x1714601824b013a 0x120c00885c11126 0x1fbc0a1845f0916 0x349440287970ef6)) (q (w 0x47420a41918006 0x16da0cfc797023b 0x92c1238c69043e 0x17040cf81ed00c6) (w 0x1dec3f7845f0022 0x67e0018d250f2e 0x6de0e980c110f1 0xfba0e2c17f16ad)))) (q (q (q (w 0x29a0eac0030b7e 0xd7a103c72102e2 0x105422e806903da 0x7c522420b81b2) (w 0x108c218803d0212 0xedc59b84150966 0xc142c4423b8006 0x1dca13fc4ed09ae)) (q (w 0xc160c3818d1986 0x55219ec4330381 0x1c821b4c2491152 0xbe43ab425784ae) (w 0x1084039831a875b 0x3ba18dc3930716 0xc41d643db8562 0x237c4af40318742))) (q (q (w 0xabc5f080808743 0x3a41d08a6b0f96 0xc417c80070056 0x11dc10388e88057) (w 0x10a41d78a930856 0x1f9419582f90056 0x29a040c0310ffa 0x323c38043a18192)) (q (w 0x10a41e380810f96 0x5f2015c2f90056 0x1fbc3bd87210192 0x1f9415887550f2e) (w 0xeb665389c68103 0x32640ab85e50b55 0x14a21eec75502da 0xf7409f8b8706ba)))))))) (q (q (q (q (q (q (q (w 0x22c42f08c990ef6 0x205431687390bce 0x1a2209fc75502ae 0x286a1aec1310266) (w 0x7ac4e543dd864e 0x120c2f985c507bf 0x147c39c87ab0eaa 0x4c407e83e182da)) (q (w 0x8e2095c1230256 0x130c573884706ce 0x2ac089848f0762 0x12ca055c0b30162) (w 0x1f5c5de40b181b2 0x18d42e382028263 0x9b40b9819a8407 0x11c4215844b100a))) (q (q (w 0x14245ff831887ef 0xc041fb88670db2 0x157c2b2840305a6 0x38c05687550e42) (w 0x25ac3f7800d1376 0xf5c095846b08e2 0x34144ed43198006 0xc643ec812b0576)) (q (w 0x2a1218cccdf0f2e 0xf5c107855f053e 0x4ac23584710f56 0x95a18cc3d70632) (w 0x1f2c3aa82970532 0x1e5c4ab82b10a36 0x242bd8383055e 0x4ac1eb846f0632)))) (q (q (q (w 0x1845d54257801a 0x1d542618701082a 0x1e5c4c587d901b2 0x11ac2af8403055e) (w 0x95c26186d912d6 0xc642bd83d70706 0x1d540958009001a 0x1d5418c82af033e)) (q (w 0x95e66f83190562 0x160a18cc6a109dd 0x34141bdc76906f6 0x1f6439080cb082a) (w 0x24bc5de43f782ea 0xfee06c841487f3 0x23bc0308ceb1409 0x105e2e2812b0eaa))) (q (q (w 0x33ac15488ed1409 0x11c43aa86870b8a 0x1b3c2ee89a6883b 0xaa42188c490c5a) (w 0x1dec555873902da 0x24ec23886870fde 0x19b41b083b3068e 0x1f643cb875501b2)) (q (w 0x32721d9c00304ae 0xd1c1d9841f959a 0x1e5c3aa80d90cda 0x95c19f84c70fb2) (w 0xecc16a841c8767 0xece3cb87d91276 0xf34439841f05a5 0xcfc26383b3075e))))) (q (q (q (q (w 0x1d5433682570666 0x1f6420b87d90f2e 0x1c021d9c2b10f2e 0xba44c383a38746) (w 0xa8c2e38aa8882f 0x1ce450486b90a42 0x12dc58382d30aa2 0x1eac0068cef082e)) (q (w 0x11841e683af04ae 0x168428844178256 0x6a43498045083f 0x24fc35a89010aa2) (w 0x34744a9862f1126 0x336455786db0916 0x23bc03084170ffa 0x4ac04983af08c2))) (q (q (w 0x118612b87ab03f6 0x255c26380091771 0x4ac237838904ae 0x69c4808b9088f3) (w 0x1841c4847909d2 0x224c26387fd08de 0x95c09589570916 0x153c2a285a88713)) (q (w 0x1eac23884871a66 0x11e45d5870088f3 0x34743ee86cf0c46 0x11ac1c48cd91892) (w 0x95c3fe846f064e 0x11e60958957055e 0x1fdc25c8cd90fb9 0x95c09589570ffa)))) (q (q (q (w 0x11bc19382af08f2 0x2aac42c44798256 0x20141ca8a68895b 0x12b41748acd0722) (w 0x4ac23584710712 0xe261c387d90f56 0x254c2368327083d 0x24fc1c483af08c2)) (q (w 0x336436d83870916 0x7ec09587fd098e 0x105a1c3c2570f56 0x314419f895701d6) (w 0x1eac0fd812b070e 0x290421140eb84ae 0x81c1d780d9082a 0xf3442782b10eaa))) (q (q (w 0xabc3cb83d30fb2 0x35c62c42078e02 0x1d540ba815902ae 0x120c2e287ab0ef6) (w 0x280c48043878006 0xe26001848b1126 0xe240f683870b6d 0x1dec04982b30eaa)) (q (w 0x18bc1e987d90fde 0x81c3d583af0ffa 0x1f442a8438784ae 0xe1c3cb81fb01d6) (w 0xebc3fe8d1d0d6a 0x3ae12b82070f56 0x5b41c3c8ab027d 0x131423882e9160e)))))) (q (q (q (q (q (w 0x31444c3806100f2 0x142419f8b0b19de 0x81c380884f01d6 0x95c095800d079a) (w 0x1e5a103c47901d7 0x95c66c82070572 0x1eac09580eb12ae 0x3240b88b42840f)) (q (w 0xac420e417184d2 0x1fdc0a1825105aa 0x24ec3fe87d90766 0x120c10382af0f2e) (w 0x95c09580eb12ae 0xac461887548573 0x312431687970532 0xece10382af0e42))) (q (q (w 0x71c1d983f9052d 0x5943fb84b90fba 0xabc23783270572 0x255c3fe84c7040e) (w 0x4ac006800901d6 0x4ac5de40eb84ae 0xae62508720840f 0x129406082070fb2)) (q (w 0x1f2c24185c50eaa 0x81e66f82b101d6 0xf4c3ec8b810ea9 0x1f2c24185c5040e) (w 0x1ff2103c2b101d6 0xfdc3e543b38972 0x4c2075c0eb0eaa 0x3ac1e9812b001a)))) (q (q (q (w 0x2254555846a8263 0x1ce4131826d100a 0x1c8406486d708b2 0x7ec24185c50eaa) (w 0x1eac09581310f2e 0x3ac1e98257040e 0x2efc3ec40eb8566 0x3ac59480c10576)) (q (w 0x95c10387ab0256 0x4ae03c870081d7 0x1ce2098c0e3001d 0x4ac0bb8701038a) (w 0x1e5c624862d04d2 0x92a095c7210566 0x81e11e82690286 0x20120bbc26902ed))) (q (q (w 0x25d441f82ab020a 0x1ce42b284c10e02 0x9a40bb855f0706 0x57c10381671652) (w 0x117431686c10c3a 0x38c3cb87d91892 0x30407080af015a 0x3ac390800d0256)) (q (w 0x2be5c581d4815b 0x1dec624862d19be 0x3ac3f287210fde 0x2b663e80ad0f96) (w 0x12fc40a86811871 0x41600188f681c3 0x12095c0030b69 0xc2dd40058006))))) (q (q (q (q (w 0x59e00185bc82bf 0x18ea0bbc0030945 0xc16542078006 0xaae001864084af) (w 0x190a15dc0030c3d 0xc2d742cb8006 0xfde00185b2879b 0x2c7a1fcc0030919)) (q (w 0xc35d44178006 0x107e0018b88883b 0x2e0a230c0030c91 0xc28244798006) (w 0x12860018780891b 0x30ea251c0030d59 0xc62044ad8006 0xdfe001837e89af))) (q (q (w 0x31a2272c00318fd 0xc30b44ed8006 0x14160018c588a03 0x32aa283c0030bb9) (w 0xc46a451f8006 0x14de0018c608a5f 0x264a088c0030221 0xc4e845458006)) (q (w 0xfc600183f08a9f 0x25a2aec0031219 0xc22340978006 0x158600185f6888f) (w 0x11fa2cec0031a99 0xc112447f8006 0xfbe00183ee844b 0x2cea2d7c0031821)))) (q (q (q (w 0xc08b45b38006 0x16d60018cb0822f 0xee216fc00305bd 0xc18a43b98006) (w 0x13e001804e862b 0x1172001c00300ad 0x9a43cb814316be 0x1e5c1d0879700af)) (q (w 0xd744dd43a1855e 0x21c401e815486bb 0x18d442985d9012e 0x1c840e889130d16) (w 0x3b423880330f2e 0x26ec235896b0182 0x3ac1e8877b0fde 0x5d40a889730856))) (q (q (w 0x3e409d81d08067 0x17a440a85d50d02 0x9a406488190ca6 0x4a439c872102ea) (w 0x25cc215803301fa 0xce05382af0f2e 0xcc1ae82af07b5 0x142c20b403381d6)) (q (w 0x271418784771336 0x35043fe81910b02 0x50c26e84db096e 0x347422f88b10d2a) (w 0x1fdc1698797069e 0x1fbc13d82e7055e 0xb5466f80330fca 0x20dc1588d30814f))))))) (q (q (q (q (w 0xbf400784830cae 0x1f2c16a80330fca 0x109c1d783c7014e 0xe8439040a7884a) (w 0x109c05382ed0277 0x29c015813a814f 0x10ac4e2402b8066 0xcc3f2802b014f)) (q (w 0x15c390402b99be 0x1e5c01580c100af 0x1644402413b855e 0x69c2b2894f1a02) (w 0x17040f8824b0abe 0x9ec215845f08b2 0x9c060872104d2 0x4ec15787970056))) (q (q (w 0x116c0c084588057 0x1f2c01980808277 0x15e2015c2af0056 0x49c1f04033886a) (w 0xabc1a0846f01fa 0x213c4b040818566 0xe3a0c0c3cb0e02 0xd040258181123e)) (q (w 0x28ac66b41818796 0x347445086230376 0xba46a2809508be 0xacc15789cf1356) (w 0x2c344c783af0c52 0xf2c54082d5123e 0x1c120c8c34108de 0x27a40038b31026e)))) (q (q (q (w 0x18a44c7891f0322 0x6461a0846f0796 0x1c021aec34111dd 0x64447783a180e6) (w 0xd0440941918682 0x25821edc1910096 0xacc00687d506ce 0x64409382af0302)) (q (w 0x2d5412d89628a17 0xb4c3e68adf0986 0x1f541ed804b0a16 0x6440c0800d024e) (w 0x20212dc2b3055e 0xea040c1910302 0x7c404089fb1abe 0xd9c16984030abe))) (q (q (w 0xe3c04a83951022 0x2fc41ed825b12be 0x49c02581810faa 0x3415782b30322) (w 0x263c378403b8682 0x11a41d784228103 0x1b9c0128021012a 0x4040af8bc5151e)) (q (w 0x24043748197034e 0x1bac01c806100f6 0x1174304898f0df6 0x7dc0ff80fd11de) (w 0x1bfc14f86db1aaa 0xd0401d84c7131e 0x258102 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(1,25577393817150391245278141298661327990851740188678),(2,1805962143481282566),(5,98967590600839),(7,1058472920454709362),(8,1117024661197520928),(9,80274013634694),(18,596757829619382912492242395275),(19,14161666199),(21,131955825270898),(22,136903090692231),(24,1058472920454586482),(25,463918595676823577),(27,23878351220444054044270614),(29,986402130129674354),(35,1751943688038268943),(36,132506923581645),(38,109407246106646),(39,2312449737668424247267662166745110),(42,963141228878298764383592112151),(43,1080990366620377110),(45,779210706197266571),(46,75264155662188648540119154),(59,968389382498607239),(65,537329149327595157081480634511),(68,986406528108871734),(72,136350046027809),(74,14362820694),(75,3568508561317665567574710873074544053856681994),(83,14563368992),(85,69521315270104604231188594),(86,16107430035),(87,792311851645796979888382803993),(88,391843406298734618),(90,990912326558498963),(95,1062978718636040331),(110,968387731620216967),(111,118477903405421912725274630),(112,27506309415033192904384538),(115,1117019163707261062),(117,16107921555),(120,15090877859154511544352),(121,4766911016672049768654339180806282),(122,10551947481160811274251),(123,75264524660127114853007474),(129,9150666050928169631776),(130,3948053620326769246214),(136,14942272559708702466054),(137,1017933926738837618),(139,3189129079498501617188107814150684140422447110),(142,1080894149286420494),(144,1035949424760234190),(146,50583642456090),(149,1787947744971800582),(151,108208048433061136637419590),(152,8671010164365583343730),(154,41377110011418001719386098565645787250),(155,126456119214201),(157,63473070155292609173970966),(158,1121528814205984849),(159,594258977182718892941544472590),(160,1035914779472355378),(161,131956831862823),(162,1117005965138223182),(163,56826155070416369027793036),(170,1288047087694594070),(171,1288047087694594062),(172,1288047087694561294),(173,856757880895007686586643243027),(174,1121528813870399654),(175,1823976541990764550),(176,16174096465),(178,8523413693780991590534),(179,1841990940500246534),(181,8671010166567828144242),(182,131951999811617),(183,15089589791725851959306),(184,517946396431867929),(187,1012721393541430119660534218762),(188,119309226369078),(189,8892389116448727556210),(190,30226503153601753919987734),(193,8080493622092751953943),(194,1179681),(199,91819019944070),(201,98416089710726),(202,124804368777350),(203,222108060123170),(204,92918531571846),(205,4464634533977927385120),(206,99515601338502),(207,1117024661197291551),(210,194621209362531),(215,1324114369164140550),(216,132506990575761),(217,8671010164368804855922),(219,8523328107241766830103),(220,126455112851590),(221,1540279456911474758),(222,1040418382992457758),(224,193519952724000),(225,2213861508018545573910),(226,5866771763054372855950),(231,1342130966965346314),(232,193520221224992),(233,14362787926),(234,30226503153600104652603417),(236,15385098017863092363295),(237,1558296054712582170),(238,8855495625552529318023),(239,114859759901043836433424416),(240,130304208887976),(241,66497783078335928956305556),(249,1414162722278776874),(256,11289668611578937106450),(257,1072090532096617398152890499104),(258,11289920815357093109778),(259,1787984033285242952),(260,1121524415823773900),(261,4206249493862887456799),(262,940940827136052750355679109152),(263,100617327632498),(264,851282596369686643),(265,837769598330101906),(266,8486488680436583743642),(267,819754100241612915),(268,544986138554105888),(274,710607809089765284155882709018),(275,9150602992287317287026),(276,7248511035),(278,75264524660120517112094834),(279,1441218405239021600),(280,1017933926738862194),(281,819735405792378937),(283,537314339949411384778466361483),(284,1058466322915647630),(285,2332729671694228797331117286088726),(295,3357573164581626568726),(296,517972787932479526),(298,9187564045425673175154),(299,1805998431794724936),(303,1121520566727778418),(307,15089981642828732096546),(314,9150125523854927757336),(315,9187564044872695849074),(316,1121528812863414441),(317,127008090284239),(319,113652235457531251960594505),(321,9187564043223495450739),(326,71032472508611135775236211),(327,1558296054712647706),(328,9187446934790850691186),(329,8154447287109207810198),(340,193520221159456),(341,1824012830304206920),(348,10552618521906490114079),(349,1747451636638908488),(351,1121523864994152632),(352,968387730009669767),(353,8670956121173276180594),(354,1085485721588998279),(357,1837523629186318408),(363,1121525515335147634),(367,1747451637243011144),(369,12027664488512367419398),(370,846849518089030855946956030024),(373,1121528813937164460),(376,1117010367815032890),(381,1117014218052878486),(383,1049465171377447046),(386,1612415116274950179),(394,1020097655131082324934473809945),(395,94912114339021036592758839),(396,224307419332680),(397,594276206368351686514341101707),(398,74962256293718162583183475),(399,6198826664430912241798),(400,1049459124130234482),(401,1058470171944542378),(402,15637487750),(404,8892389116448727556303),(406,14316285755842821373990),(407,262473514573408822846990909450),(408,12175328519691929477130),(411,8892389116448593272946),(414,1585333595127021600),(419,1540279456911376406),(421,8154447287109207785622),(428,1121528813869506649),(430,986402128183541899),(431,71946777681972486200700469567958466566),(432,1540278906820018198),(434,8523382168583600005267),(436,16926990841650492131721238),(439,7626800084242881631041392283811894),(440,1062978719843827884),(441,75264524642109967228846195),(443,1121523315238363340),(445,3247018813573319278607),(447,67797402372312751034125638329254379530),(448,1504246261309063182),(449,124258908258418),(450,1504245711217672206),(451,594267439737468359322582122510),(452,264949393729511753329133477906),(463,97863179329587),(464,131955288039563),(465,131955422781641),(467,132505379938449),(468,1121528814205739153),(469,117112015798416),(470,43985767284767),(472,8486470661086043594866),(473,1080992561147732067),(474,57491443542417847953778846112267059206),(476,2028461336663004930983957629059078),(478,4243215057748501389391),(479,12470404365078758055954),(480,2454453842597238586166346861051922),(481,1121528813870309583),(483,118211795902578),(485,120410819158130),(486,1751918947952836614),(487,117112149532786),(488,120410953375858),(490,118211661160562),(491,120410684416114),(492,569518312498392242719450267763),(494,7489733916781694935066),(495,10551803346181526118429),(496,1080966175754780698),(499,2028471242300489109506482273075206),(502,5906038813),(503,15052993574142812094489),(504,2028471240184721180087657007497222),(507,1769933346462318598),(508,1012735900393213761052850970642),(509,391843406298734606),(514,1540279456911474710),(518,4243165518150721036314),(520,43432857034778),(521,1558295504352788506),(522,17594266599438),(523,7707612789455434058513330266013768),(524,66528171720760),(526,36272091640008665385730100),(527,14942272545964605792262),(529,47834259308566),(535,34458075469069042502090775),(539,16644751449),(542,6937391256114866212516770131591240),(544,409868250168680467),(547,297135835857889432578000748568),(550,6937156039043260865820726036471826),(553,7600896277932039995423),(554,50033617788953),(555,8043708259920418963487),(556,30790016974870),(557,66528238829624),(558,432),(559,420),(560,19109802627393729415829663466943430688),(561,5718887023599782453262),(564,8080619774019407945867),(569,8043708259917331947546),(572,15089702383366206349318),(573,132506923434157),(575,1010265461218737063577163915293),(577,428),(581,424),(582,3800479667736824397834),(583,986407080079573106),(585,7785373756),(586,12618090910408166268998),(587,126034796857422979273547858),(588,3394561215127013769238),(589,9187460451637516640371),(590,8486430102296889712670),(591,10551947470165694996494),(592,36573880323514957748928546),(593,490950639137423432),(594,43432857034774),(595,66196436616743308373516302),(596,1414180314733232159),(597,9150643533480057020530),(598,222657816272968),(599,517946396431958042),(600,846853145309220565352855535686),(601,17594266632214),(602,1504253408134668358),(605,194620672491619),(606,194621209395299),(607,10551929453568162258970),(608,129208120270962),(609,15705358563),(610,15436898419),(611,15705333875),(619,224307083714632),(626,1823976542863245327),(630,14351814606019314769930),(631,197919140266056),(632,197920146923592),(637,9187564043217320501280),(640,3689614557359917580294),(641,9187577556224219463794),(642,14351832620417824284678),(643,7707563265203885106126945597710370),(646,48384350765078),(647,517973337956999210),(652,8744815151213861757070),(655,940869492616817987341735567432),(660,490950638600355874),(663,34456525915544701768908806),(664,1121528812594897041),(665,8486484145493424693280),(667,1825612476385536330874805383479311),(668,132506856521917),(669,8043748803866770071667),(672,33),(673,1666451723256750181),(674,1837523629521862681),(679,3925385788800568782393502155759018305137000454),(681,134705409843314),(682,486432744180809757),(683,66528171884636),(684,9187564043217320509472),(685,73753072219680453824766066),(686,2028387053913787259697558139781126),(687,134154512908402),(688,1837523629521952844),(689,108208048306936699987476518),(698,190229135450138),(699,136905641074802),(701,842271545871089778),(702,134704335847539),(705,5906235424),(706,1666447868724928562),(718,15054128486197316149280),(719,8892299034010014236811),(726,3959832618),(727,6490618679009301973763125131026438),(728,8486466158039661658246),(729,143617366974359995321851920390),(730,450411094860079138),(731,213311967100962),(732,34458075469069042502090770),(735,224856839192610),(736,3449143),(737,1062974317032202355),(738,3514655),(739,3547451),(740,63779392733266),(743,30831297992210755663183878),(744,3318039),(747,3514649),(748,3547417),(749,3186971),(751,3318043),(753,517972787932512298),(758,927821796849270862),(759,4464634540574997348384),(760,472934040799182882),(761,32989308600346),(762,1035945575932190859),(764,3187043),(765,120960977133715),(766,1085494517682487497),(769,3186987),(771,56628540162062),(772,3547439),(773,3186995),(776,3350835),(777,3383607),(778,1085496716705276043),(780,129207784136843),(782,3547447),(784,3383611),(785,3416379),(786,9187564045424532250829),(788,986406529451376754),(794,3547457),(795,3187015),(798,3285329),(799,3318091),(802,3318099),(805,1103511116020621519),(807,124528251687799119170699318),(808,517946946456313882),(810,3481935),(811,3514703),(812,15089981642828597706784),(814,711649014735487006),(815,3187027),(817,1035908187906162790),(819,3383639),(821,34760011924706101771370518),(822,3514711),(824,15054155518791203438630),(825,7674741843357728882828),(828,534855082268526168386226962446),(829,3514715),(830,472934041403162658),(831,544983388365463574),(835,3514721),(836,131951194357894),(838,1085481322938507406),(841,445884951620042758),(842,3449191),(843,128107534688406),(844,1058470170803519626),(849,1585386925266173984),(850,3416427),(851,1017931725836279922),(855,1116972981198831736),(856,1085495068109471917),(857,3383667),(858,3416435),(859,3449203),(862,68312352552513623454531698),(863,1053922586415644778),(865,66528171753532),(866,1121523865061326963),(868,8080642278820318175346),(869,27506272499040244306853919),(870,117661569327182),(872,32989308665882),(873,1121528813870309490),(874,1932094273424539674),(877,58827899101234),(878,409875398806208543),(879,50032946708506),(880,1121515066753458290),(881,113260302041103),(886,8338914727845095194738),(891,5368971293),(897,9187564043223831101620),(899,8634112156672665083962),(902,14831714336),(907,1017933926604423282),(913,136351656149024),(922,1117016966630621298),(925,9187523502580646174871),(939,1058472919313989746),(942,819735405792378934),(944,837749804301860922),(947,8080651300866537078923),(948,48384350666774),(949,129207784546474),(951,981864992377716826),(954,1017931727581429874),(956,16175046861),(958,1058472916629209118),(959,9150643533480191475826),(962,4026990624),(966,463919145969901590),(982,9187564043225643262066),(992,1058473471284658290),(998,124259646742642),(1001,4685796232327918672635962653196402),(1002,66499000698567076326113426),(1003,1080982120351064202),(1005,124259109585010),(1006,58830449360938),(1011,1121520566459342962),(1016,9187564043225978830963),(1023,1058470171944542347),(1025,986407080079966322),(1027,8117553800061971415155),(1028,136903225057395),(1029,1504246261309063238),(1030,119856431759392),(1031,194067762184224),(1032,14832836817),(1034,3383583),(1037,2332724718724998253256490438705158),(1038,972895729294139506),(1039,10551947470165694996502),(1040,1058459725644046478),(1041,3449209),(1042,4464634540573118095392),(1043,986399381619105906),(1044,3246987262537337356310),(1047,86867257516055),(1048,50031738748959),(1049,3088695),(1052,16926990841650492131713038),(1053,777460802746696892727100358698),(1054,3481959),(1056,66527433523256),(1057,1116994974383554617),(1058,490950639741206562),(1059,1058466873409683663),(1062,8523373161384681005198),(1065,3547423),(1066,86446239720617418101612566),(1069,981834202628743191),(1070,114363101986887),(1072,12618090908207934595091),(1073,513460389258977294),(1074,13651113095330338922551),(1076,4206308038458818846738),(1077,1396182408629731366),(1078,118211527385238),(1080,1288059732078305294),(1082,2629947),(1083,886401339703400408729478545442),(1084,1040449725315334286),(1086,7600896314770914394139),(1087,9187564044875917443254),(1088,8523413693780991590568),(1089,86446239810705903323439126),(1090,5905842205),(1091,707150362641645626),(1092,4464630030378300047392),(1094,522468140215926816),(1095,409860003831472150),(1096,1040449725382910154),(1097,3481903),(1099,4464634531777025081376),(1100,127008760782983),(1101,1040449725651321031),(1103,1288072926284996630),(1104,3449175),(1105,26599578134303431016497166),(1106,60149335690997480485543961),(1107,10604380193),(1109,1080966175754780699),(1110,1085488471173865626),(1111,1117010367546597430),(1112,3416445),(1113,986407080079843475),(1114,990912325082046578),(1117,2914918868503589281814),(1118,1121520564580032626),(1120,8486484121853924925523),(1121,7564079388915934544008),(1122,8633787858466026315806),(1123,1121523865061097589),(1124,927841589400092687),(1125,972895731307700371),(1127,66196141802109452939427862),(1129,113813212414094),(1131,131957301846188),(1133,94909310753744483003056154),(1134,120410080493651),(1137,1116958681976791063),(1138,1630427866859126826),(1139,522468138336845856),(1141,986406530055766216),(1145,1585333595462557769),(1146,409860003831472142),(1148,13872496542212319518776),(1149,837748151007264798),(1150,1693419988129865753),(1151,1116979576859156510),(1152,1360145915297710094),(1153,1630414672786972770),(1154,1504245711217672223),(1155,114363102060679),(1156,1666398390298755122),(1157,117659958239255),(1159,132505043869805),(1160,986400482137440410),(1161,16643465271),(1162,1117021362931564587),(1163,9187564043225978699891),(1165,8634058129426230091926),(1166,819742001720664094),(1167,132505379938511),(1168,8080637788417044865139),(1169,1630362445917470759),(1170,1612345298024710199),(1172,129207784038539),(1173,359),(1174,85214298890254),(1175,98416425255046),(1176,986403230916870298),(1177,1396146123604959254),(1178,12618090910408166268950),(1180,986406529451647123),(1183,3481963),(1184,11585073225236054728730),(1185,544986136473501727),(1187,1117016964482875506),(1189,117659959279639),(1190,1292580927314640918),(1192,1053963273782313099),(1193,63779392602162),(1194,481935743771099215),(1195,1058466323049865370),(1196,8486470663288824971398),(1197,8080637785666051260531),(1198,71032952232058840738758770),(1199,1040449725315760270),(1200,114363102093451),(1203,1085485721589465289),(1204,118211594494102),(1205,120410617782426),(1207,837768498281513018),(1208,14160715850),(1209,986407080079450226),(1211,810742502202261534),(1213,75264524655623512742043762),(1217,1099002568590942322),(1218,8338874179505261527154),(1219,1058466322915647686),(1222,9187451444438664429682),(1223,1085487920612253835),(1224,986406527370879090),(1226,9187564034978769084598),(1227,936862535235281035),(1228,16644776141),(1229,6107578442),(1230,2028466290842674116885172300431366),(1232,1099007517198532722),(1233,8634067138824709456076),(1234,972895730905047175),(1235,175925618802717),(1236,11437499272096421175334),(1237,136905372786896),(1239,16175046873),(1242,1040449725517127830),(1244,3394610785512663023642),(1245,986406526230118514),(1246,936862535235395729),(1248,1085494518957400233),(1249,1585333594590093344),(1250,6107627552),(1252,1585317101915709472),(1253,10551803340134145040398),(1254,1121520564311597170),(1257,1058472919582482546),(1260,118761685926023),(1261,8080367507011749019670),(1262,114363102478471),(1264,968389382498762887),(1265,172627285393434),(1266,8486475169637500305608),(1267,8486466158589753508040),(1271,1121523315976634537),(1272,1121523315976364201),(1274,1017933924591100018),(1275,8560329705974331457736),(1276,1040455772629557383),(1277,1121530463808970968),(1278,8892389103253648261258),(1279,1080966172868272179),(1280,10551947481162623221791),(1282,10551929453568162258958),(1286,891425031574011810672575840326),(1288,132506856521900),(1289,11437373169657520209951),(1290,8707921672962785788108),(1291,1121528814205984976),(1292,1116972981198831730),(1294,70730683825120790760251596),(1295,8634058125577939419334),(1296,981884780364947479),(1297,8634067138824910782578),(1298,32040297801453765893636102),(1299,990912328974811250),(1300,1040449725516931207),(1302,16174940269),(1303,69823546729544850863652978),(1304,14631010397),(1306,972895727683526770),(1307,1080993118353596618),(1308,3506207),(1309,1080993118353457354),(1310,128657693171867),(1311,8670956116774760177821),(1313,4464630028177397710880),(1316,10552235715936553009183),(1320,986406525491798130),(1321,1441288228253958199),(1322,9187564043225643245683),(1323,9187514494833447780466),(1325,1058473471284396146),(1326,57181517660198),(1327,981904029939548275),(1328,1040455773166428295),(1330,8523364149785433104498),(1331,1121528814138876077),(1334,1058466873409495179),(1335,1058466873409249419),(1337,113652309244507546731610184),(1338,1378133375638200343),(1339,916177787583101432530488442964),(1340,1085496717980950733),(1341,103367400792108542871592982),(1342,1117010919316668566),(1343,1049465170840576134),(1345,198468560125986),(1347,75264155639667351533183090),(1348,8892371093253520957623),(1349,8670956121169920614514),(1350,1058460275534192779),(1351,127008761258150),(1352,75264524660114467851583518),(1353,1040450275608019079),(1355,208914994790459),(1356,136354072559709),(1357,837756402579759239),(1358,837701420219359255),(1359,8117283551094550700171),(1361,132506655072457),(1362,118761684885527),(1363,120960977158219),(1365,121510733349021),(1366,1950076232918024206),(1367,517972784979566618),(1368,972895730904850567),(1369,9187446939189165613191),(1370,1121528813870399704),(1372,1121523315238314134),(1373,136901546647641),(1374,262473514573408822846990909467),(1376,1085496718383489169),(1377,837769590141607959),(1378,1085496717980852429),(1379,9187527987488173162550),(1380,136903762043084),(1381,8670987640872774353051),(1383,1040450275608289415),(1384,75264524642109967430238414),(1385,1058472920589369458),(1387,1121528812863561843),(1388,175925820325920),(1389,71032915262005098922950770),(1390,828762947891413043),(1391,121510330515570),(1392,10588822942266880737311),(1393,1612416766616059942),(1394,108208048433055081739894822),(1395,1058466323519627468),(1396,32989040082969),(1397,129206643695786),(1398,130306826453197),(1399,14564376781),(1400,990912328974688403),(1401,120410617757789),(1404,1085497818096500936),(1405,1044962122311327951),(1408,8707921672962383143112),(1410,13208386729564038815782),(1411,986399382491603098),(1412,1666395090622799925),(1413,1058466322848104590),(1416,1711434386572542012),(1417,93696068076206599713513494),(1418,13208337187767973437495),(1419,4206308040108220506130),(1420,1080993112984207494),(1421,75264635322574959376261330),(1422,990912328639283339),(1424,517964540790104090),(1425,102258474164279),(1427,70730646787462470421659686),(1430,14832836640),(1431,136905372598473),(1432,1121528812595175628),(1438,108207753123015370616922210),(1439,544759813907237043329574289551),(1441,4243016880121228558358),(1442,1044962120432017543),(1443,1044962121035997319),(1444,1098993768202395762),(1445,1121523865061081225),(1446,1040449725315375251),(1447,98967590600871),(1448,1067469673812541582),(1449,1067467474789310662),(1450,8671005660219421343883),(1452,75263639076759851607670918),(1454,616566985831239838194300747983),(1456,927827290380279867),(1457,9187582063123053093072),(1458,9150638968851158327395),(1459,12214255649),(1461,16107429942),(1462,136351656386614),(1463,16644489273),(1464,66526560649241),(1465,3959881760),(1466,579421832554398342737652990090),(1467,1711427238203187229),(1468,1612398074918617126),(1470,968387732626915470),(1471,968387729405624455),(1474,175929981050912),(1475,1711543786435682336),(1477,1441184319908610073),(1478,819754099772031030),(1479,6107562016),(1481,777501306705948881646967545906),(1483,1062978718434410635),(1485,120960977551507),(1486,11437499272096353927190),(1487,10670751777),(1494,932331993881960478),(1500,1040455772025569414),(1505,136354072313945),(1506,1040455773166624934),(1507,66528306053219),(1509,85770027606044),(1511,8634112154473641828406),(1512,7969961829223346978962),(1513,124806650757288),(1514,4464634533977860276256),(1515,136905372827879),(1516,100066161795102),(1517,34759974891590419294183438),(1520,1294369),(1522,208914994651196),(1523,990912328639144093),(1525,1630362445917470779),(1526,119857371389982),(1527,1116992770998689846),(1528,10604478497),(1534,6174670880),(1536,111833718681875605451677746),(1538,13208332681419566997559),(1541,1035941176207327271),(1543,8560329705974331482318),(1545,1035883993079472151),(1546,1053944579600334891),(1548,927789357228875799),(1549,981871590654828571),(1551,963872585442344983),(1552,1035858153482477591),(1553,1035926881885814886),(1554,132506722099345),(1557,11437373169657520111647),(1558,132506990534801),(1561,11437373171306787553299),(1563,12322888959833724805134),(1564,193520154116128),(1566,11437526324480443850790),(1567,224856839266338),(1570,14563278880),(1571,1445673074652561430),(1572,413),(1575,1040445877024596103),(1576,1058466873409659027),(1578,1058466322915647623),(1581,1121530463808970936),(1582,1747451634826797090),(1583,4026990623),(1586,1085496717511073962),(1589,1612416773058781222),(1590,13283268087715086483494),(1591,950359037580492934),(1592,1585333595462623264),(1594,123323642009943586420613158),(1597,8195009592078595304595242908794914),(1602,1058470171944542394),(1604,1121528812259319953),(1605,539769060099315557196938428422),(1606,1085496717980688557),(1609,1396146674501599247),(1610,11807033199946923212832),(1614,136355549724761),(1615,113257818472505),(1616,9150404802557564420126),(1617,34458075482583139919085586),(1618,206716307021912),(1620,1121528813870317752),(1623,1441283832623333408),(1626,8043618185727237677083),(1627,8080601732130087682126),(1629,14026473504),(1631,986403230782185611),(1635,1117005969499996217),(1636,981871585554333726),(1637,111829881506892948957519927),(1639,128657491050589),(1640,13208386729564038815799),(1641,86871888756769),(1644,131957100331051),(1645,927843788423381007),(1646,1747463182584586274),(1648,9150404802557497311262),(1649,136353266999374),(1650,136351924822074),(1652,119857371365409),(1654,16107405405),(1656,74961075593972016821092472),(1659,12482723873),(1661,136351924568121),(1662,1022435325195247754),(1663,15704342561),(1664,544999332492271641),(1665,8670987639219748421766),(1667,117660227149882),(1668,1116994968343756832),(1670,6174736416),(1671,8043708259925788049435),(1672,1499169),(1674,136353266909241),(1676,986399382491603083),(1678,416),(1680,126456052187175),(1681,1116992773749678110),(1685,1441218405171912736),(1686,203417369329699),(1687,119854888337465),(1688,131955221053455),(1689,12483526717),(1691,119860592615502),(1693,12618036865563303231567),(1695,124801482539046),(1697,1058470170803470504),(1698,986402131270672523),(1703,117279825469321911719968800),(1704,136350045511710),(1705,15201202598604196995097),(1706,58827899101210),(1708,463914196288331787),(1709,1630361895557537869),(1710,136905372786893),(1711,66526292607008),(1713,224308425990216),(1714,1932087675817869326),(1715,1819512527466618890),(1720,1932092624492707862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec2cf83f50ecd 0x2484012408185e6 0x256a012c03b0102 0xd0400684090bea) (w 0x1de41a541818076 0x5d40ac80c108da 0x1ec24185c50dd2 0x259c4c780610096)) (q (w 0xd040128181012a 0xf145798bfc8323 0xe3c1ca891f030a 0x940c08095131e) (w 0x9615781910682 0x149437885550dcd 0x25842e18cd3072a 0x204490895b024e))) (q (q (w 0x943ff82b3098a 0xec1a0800d131e 0x4b407e83e1004b 0x60601283a08103) (w 0xd720c2c1010be5 0xc6a040c0810302 0xd0423482cd05ce 0xb9c436838a8303)) (q (w 0xd040c080271a8a 0xec1a0800d12b6 0xabc0128081024e 0x3644a684be804b) (w 0x1ea469588008077 0x1cc45340818f2a 0x32fa0c0c35d00f6 0xd04013838b10da)))) (q (q (q (w 0xe841ae419186ba 0x64417382d30ef2 0x11bc1e2834108da 0x1841fd41918682) (w 0x6041ae80730dde 0x1ba4012819103a6 0x1ce1ae807b00e6 0x235c4c78cd317f9)) (q (w 0x2b7c23882130346 0x13145a88395144e 0x1ffc290823916aa 0x1440128341001a) (w 0x4b4099804b024e 0x1bdc393407b80e6 0x348412886fc8303 0x16c416a86ed0dfe))) (q (q (w 0xd04003898f0726 0x1cc099804b004a 0x17d20c8c07b0986 0x4cc03d84c30dda) (w 0x236a109c02500e6 0x11742e3812701fa 0x1ec01280730266 0x1c7c55787aa84b7)) (q (w 0x84c259825b0192 0x4cc03d819101fa 0x7f4126407b80e6 0x1d540b6807a8427) (w 0x1cc09681270322 0x4b40938bf080f7 0x14942aa416d80e6 0x3f455787530a42))))) (q (q (q (q (w 0x5b41c7839500a2 0x12c1a080250e86 0x4b43a281270e4e 0x35520c8c0730266) (w 0x1d140c881bd0546 0x4cc09380fd0e4e 0x646039807b025a 0x1cac3c382a30be5)) (q (w 0x49c07e80b1182a 0x74c0c8816d0266 0x12c1a0807b12be 0x1262058c02500e6) (w 0xec1d7884708e2 0xe4c16a80fd01b2 0x6440b6838f072a 0x2c4012895f03a6))) (q (q (w 0x1ec039804b0682 0x357c2ca879a8267 0x2d44573864b0266 0x1ffc2908aeb09be) (w 0x74c1ca816d0162 0x1ec4af8393071e 0x9403980510096 0x314468140258682)) (q (w 0x2e6c0128195004a 0xe6411585f08097 0x357c22d884118be 0xf44235405182ea) (w 0x7f41e682ba80e7 0x1bb203dc24911f2 0xbe45a240b18d4e 0x5b64958b048267)))) (q (q (q (w 0xe7429580bf13f9 0xfe425a8560817f 0x35c20c8c0d3081e 0x340422c84830a8e) (w 0xf9a115c26d019a 0x163212dc30306aa 0x1052136c26b1626 0x218429b42e786f6)) (q (w 0xa2218dca7b05ba 0x12ca143c2870086 0xfc2120c6d10482 0x704186801708ea) (w 0x1a1c07d80f903a2 0xda401e861b0bae 0x3240b988390492 0x5c08680028493))) (q (q (w 0x55443881d10382 0x175c2e2868701f6 0x26e2001c0c902e6 0x81408684750a8e) (w 0x173430583cd04ae 0x2641f980b90b96 0x3ec07c83110032 0x14ba00bc22102e6)) (q (w 0x7423a830b00f6 0x21c40e881c1021a 0x176440a868b02aa 0x92c11080170ba6) (w 0x1b1c30d88fd0b1e 0x5cc06482490006 0xf342db40038886 0x6619f804a802f)))))) (q (q (q (q (q (w 0x2f4c6a1407b98aa 0x2e623b866a8133 0x10c407cc42d1339 0xef41db815b0d96) (w 0x19ec33685c505ba 0x359424140fb8906 0x2664573415b85ba 0x27fc3cb417384f6)) (q (w 0x357456489fa840b 0x13cc14182ea8443 0x35745648ca88493 0x95c11a822084af) (w 0x250443a822e84af 0xc362f8858a8507 0x12cc035810902cd 0x1e441f7816f082a))) (q (q (w 0x120c2e280f50eb6 0xe041a98bfc81eb 0xc462418657072e 0xd060ab806b0769) (w 0xaf21a5c6370575 0xfdc06f4353843e 0xd76224898c81bf 0x15341e684cf0b6d)) (q (w 0xd9e0c481fb0392 0xa242f981c90a01 0x191a1b4c45d0b8e 0x14b4616438187ee) (w 0xcee19d8b068743 0x251a1dac3d51691 0x10a21dec1950326 0x21a1eac42714be)))) (q (q (q (w 0x1cd21b5c08f06d6 0x10ac13d43db8986 0xfbe4b482d287c3 0x157a1f8cc1b0ca1) (w 0xfd61e383f38aee 0xb2a1fcc567152d 0x85c14b440f8b7e 0x312431680ae842f)) (q (w 0x18b41198ad8815f 0xacc2a087611892 0x15045b942338562 0x132c14f83688887) (w 0x132415b836888d3 0x117c34a846909b2 0x3f400a81ab0886 0x1d40bf80e902d2))) (q (q (w 0xfac20e43698466 0x103410c8b870732 0x11dc5c789c517ca 0x347445886df053e) (w 0x1c3a1f5cc490c5a 0x1e2c3c8875b015e 0xacc1b4878f0a82 0x3a40b4811f16fe)) (q (w 0x2be119807502fe 0x104c667832b1a6d 0x120c33d80fd051e 0x5fc0b4811f16fe) (w 0xbe421483af00ea 0xa7c6aa428f81d2 0x47c07e828f0fc6 0x1d40bf80e902d2))))) (q (q (q (q (w 0x1f1c1f587e0851f 0x47c2a0828f06d3 0x2dfc0bf816901fa 0xda2147c0e900ea) (w 0xf5400743698a82 0x2bc147836905f2 0x5fc0b480fd023e 0x8cc074807516fe)) (q (w 0x120c19586d4815f 0x10a401883af0f52 0x1e8c07482f907aa 0x15040538426851f) (w 0xf1c1b582d28657 0xbbc014807502fe 0xbbc69f898485df 0x6ac3d1832b05aa))) (q (q (w 0x2dfc3cf828f0f4e 0x3a40b480fd023e 0xacc3c3807502fe 0x1a64461834885df) (w 0x131416a8029164e 0x1e9c0d582ef07aa 0x2bc3c3879f051e 0x2dfc0b480fd023e)) (q (w 0x5fc119807501d2 0x52203ac2b10566 0x1a5c169805f06da 0x2be1d381b10a7e) (w 0x2a61e480a9015a 0x4640bf800912b2 0x52607181c500f2 0x38c08c817f0151)))) (q (q (q (w 0xe9c4d540a980ea 0x14fa05dc0bb14fa 0xffc0a582110ab6 0x2dc04180af07fa) (w 0xac4159817f0176 0x38c2128119038a 0x1d40a480a9015a 0x21c1928b4a80eb)) (q (w 0x21e2a0870c8107 0x1c40bf805b0559 0x21c54f814d017a 0x5fc0468395074e) (w 0x16408d80710562 0x5fc11b405b80ea 0x42043c05900e2 0x1642a081470532))) (q (q (w 0xacc0bf800d0236 0x2a60d0831e811b 0x16c05480830119 0x1c0388059010e) (w 0x16e0bf82b300ea 0x1c602984650699 0x1c62782f716e9 0x12cc55281248107)) (q (w 0x4ac3268330810f 0xd1c18181c0811b 0x2a624084d70ac2 0x2b61e980e30849) (w 0x2102057c06b08f1 0x158a05bc58302c2 0x92c210826305aa 0x266a013c0c1004e))))))) (q (q (q (q (q (q (w 0x1a7c27740bb957a 0x42425940bd8556 0x7400f825081c7 0x10c02287dc8233) (w 0x496155868e8237 0xe7a095c29f15d1 0x6ac602824d03e2 0x526429889e828f)) (q (w 0x1e120a5c80f1871 0x9cc686845b0b46 0x22841368404829b 0x96a0b4c8230b82) (w 0x34342c187c50eca 0x105401e801f05ce 0x120c33684050966 0x2e43d1401f8ed2))) (q (q (w 0x171431680968173 0x18dc16f41a18bae 0x19b424a8303087a 0x7062418d0d0b06) (w 0xe64258865f0575 0x228432a84b508fa 0x117c2458d0d0b06 0x7c24e8768838b)) (q (w 0x55c022815a8423 0xe6469d881b00ca 0x214c4508655096a 0x122c686858301ae) (w 0xb743c6845d08be 0x8de0af86008467 0x13ac2c788331351 0x9b606c8b9c84b7)))) (q (q (q (w 0x8ca147c0eb0d11 0xc1464e87f70fde 0x30e2155c45f0d2a 0xbc411942ad8866) (w 0x1d143cf87a50ebe 0x35c0b342bb812a 0x8ec36f856101a2 0x8cc3c541c18382)) (q (w 0x3643c880d90eb6 0x61c0f742118422 0x33843a241878312 0x60e06c818285bf) (w 0x1e0c3fd804f0f9d 0x2812177c01f0866 0x80c22e431f95c2 0x14ba1b4c1cb0657))) (q (q (w 0x1a42140c21f0502 0x16da1b5c4bd02ce 0x32943f9436d970a 0x30fc21d82ca873f) (w 0x270c23b89c50432 0x127c3d287af1392 0x61c24186870b8a 0x150422e860900de)) (q (w 0xa6c41281ae8433 0x16dc2ff84ef0ad2 0xf341fb86a10596 0x241214dc02102ce) (w 0x18fc0af83310046 0x24040f7828518f6 0x220c08581070536 0x1fa44e183110822))))) (q (q (q (q (w 0x8643ef8ce90f46 0x1a1c304806f030e 0x117435a85c50cae 0x13440a88d1d0906) (w 0xf044aa421986ea 0x1ebc3d48c7111e6 0x272423b8c390f4a 0xbc2142c10f0212)) (q (w 0xa1406089c5001e 0x1a1c20884a51402 0x5d410c84830b8a 0xa1625681968433) (w 0x18d44a189c3170a 0x120c22e829f0d0e 0x1f7c67487a30fd2 0x8660a882190eda))) (q (q (w 0x10642c584450be1 0x1b043af871119f6 0x2e143d785671892 0x13443d7845d0c6a) (w 0xf066978ad88663 0x1c42141c29f0505 0x9cc52140038006 0xf563f487191786)) (q (w 0x150c1db8d2d0381 0x1840318879012a 0x223c47a86b50182 0x70608784d11a3a) (w 0x2521f5c21908ad 0x11dc68683e187c2 0x1a1c0e087af055a 0x7061f582190906)))) (q (q (q (w 0x1e7c3e78d2b0f15 0x1ebc4218418855b 0xe946a9871087d7 0x114a1fbcc490de2) (w 0x274c04c43ff8432 0x130400683430d7a 0xba427a87c08687 0x286410787db05a6)) (q (w 0x2b14569827b0686 0xba626089c113f2 0xe9416289970ec1 0xffc1798a650de2) (w 0xbc461c43438382 0xd0c1fb80948827 0xd0e41883ff0f5e 0x1e9421583ed0005))) (q (q (w 0x1ebc3c388430ebe 0x9ec4cc8a1c8007 0x26d4060824e87db 0xfb448f83c716de) (w 0x9ec001827b066e 0xe1a183ff0382 0x15cc30e85b91425 0x3845ea868b0212)) (q (w 0x254178841308ee 0x210c3d7875f0f4a 0x3861a181c10f0e 0xc07086dd0129) (w 0x69c03089008007 0xf52070c4e90722 0x1f8a0e0c7a3053e 0xa7c0e082e906d2)))))) (q (q (q (q (q (w 0x8643e187df047a 0x96a0e0c0030f46 0x2f1457d842b034e 0x9ac5b9421984f6) (w 0x1fa40e0878f049f 0xe0ba80030f46 0xbc20e0c10f0821 0x1eaa12dc42b04f6)) (q (w 0x9ec04a42e98006 0xba21a1c42b0866 0x150400187e51062 0xe5c24082a88007) (w 0xda62a2859c85d3 0xf56174826f0b7e 0x1672137c26f032d 0x18cc34382e90772))) (q (q (w 0x5bc0af826f15b2 0xf5413a416f818e 0x34cc24286c284df 0x12b42ab43b98e5a) (w 0xc445c281970a52 0x1e7c3d789c319b6 0x14240a887a50ebe 0x3124340845d0c6a)) (q (w 0x7dc6008b8687db 0x2b640b782750ade 0x3f40858107094a 0x1fcc3c187cf0822) (w 0x1b3c22e8635047a 0xfde68e86b51892 0xdb21ffc1eb0be5 0x1a43e287650a0a)))) (q (q (q (w 0x21142d3436d80de 0x159c5c286c3087b 0x18d41b68187053e 0x3124367845d0c12) (w 0xffe14f83fe888b 0xfb41fb844502ae 0x1424001845d10a6 0x114e0af860487db)) (q (w 0xc32222c4450821 0x1e14360843f054a 0x210c3af8c4907d6 0x1344186c7af0ace) (w 0x15462e445787da 0xa7c25287850b5a 0x1e0c3e7879b03f6 0x3cc58344658fe6))) (q (q (w 0x142422240f394de 0x11a61f6845708ca 0x242421f848107cd 0x290c473810b01aa) (w 0xa7c1418b430d66 0x331c0a2862d03f6 0x1f143b282ad0f16 0xfb422b846508d2)) (q (w 0xe6413882848507 0x13446af80511a1a 0x1ebc3af87a507db 0xc0bd809505e2) (w 0x19ca22bc7ab0506 0x24a4382891100b2 0x303c0da8a19068a 0xb4c27a8a8f0f82))))) (q (q (q (q (w 0x27044fa8a790e2e 0x104202cc17b0982 0x337202cc05901fa 0xe7c0c380510a0a) (w 0x117406b86c10c12 0x1bc17384111892 0x134402c80518866 0xc0bd809508ae)) (q (w 0xba42b040598506 0x12cc035868108f2 0x119620a82e71892 0xb9a234c7f30f06) (w 0x1640c184690866 0xa0c001817b012a 0x14404a405988ae 0xf443ba877e85cf))) (q (q (w 0x134440282e70982 0x16422b82830006 0x12b418184b080b3 0x11f42db81970cbe) (w 0x28e44a182710cda 0x10cc14f8d5f18be 0xd541a582e485cf 0xcf463883af0616)) (q (w 0x208c34389a10b1e 0x18cc2b285710cce 0x2b6444b862d0c62 0x3454219829f09a2) (w 0x1f14001817b012a 0xc820bdc7cf0f3e 0x9744978a5b0c32 0x130400780310226)))) (q (q (q (w 0x1640bd87ca84bb 0x229439240598506 0xe9411c838b086e 0xca404a833f0e0a) (w 0x2d1c27585ee82f7 0xcfc03d804b072a 0x2aac69988888507 0xa0e2b3828308e2)) (q (w 0x17f419480950866 0x164001817b067e 0x1841ca846285cb 0xd2e17288048607) (w 0x3154146c3030519 0xcfc075828f12b6 0x5cc04a8433004a 0xc02c82e50696))) (q (q (w 0x1640bd800282e7 0x233c2f48a4882f7 0xca404a80d902d2 0xb9619f825b0f0e) (w 0xc0e14f84331111 0x1ec025828d08d9 0x254181843308e2 0xcfc0b982e50652)) (q (w 0x5ee0bd80590006 0x67a0b4c0d902d1 0x1640b5817302f6 0x307c25240598006) (w 0x5ce14f8b1082d7 0x1660a88be100b1 0xfaa0bdcc710f5d 0xcec475428d85e2)))))))) (q (q (q (q (q (q (q (w 0x37a172c12708d6 0xf5456c43038042 0xd2e31686810677 0x1294480816f0605) (w 0x1044085810700de 0x1fcc3c187cf1002 0x102422e8609047a 0x8411b81ae8607)) (q (w 0x24040858107030e 0x1114208806f094a 0x1174304823d09a2 0x8de0108414835f) (w 0x7fc1b685050712 0x2e142d685f30b6e 0x1d943e481cb053e 0x312431681af0f8a))) (q (q (w 0x7fe02c8303035f 0x5dc181c5610b39 0x1194174810b02a6 0x1fcc3c187cf0822) (w 0x120c2e28c490d02 0xcc40ff8095035e 0xa7c36d41af80b2 0x1e6c198c1fb03ff)) (q (w 0x312431680810f5e 0x29da1b6c1af00b2 0x198426784c90592 0x42c08380050536) (w 0x10440c383110042 0x270c03784a51202 0x117c35b8c490d02 0xc34204845d0c12)))) (q (q (q (w 0x1344156808106da 0x3124316800308a2 0xa32010c059035e 0x254156836d00a2) (w 0x6bc624862d0042 0x11f4251402189a2 0x5445f08020835f 0xb2c21d859c8043)) (q (w 0x9d2146c2e91386 0x2b6436d81f7089a 0x120c316866d053e 0x24c1b280951892) (w 0x131c11e89f90d5e 0x20043d78003004a 0x13dc440427580b2 0x742ae429b95f6))) (q (q (w 0x9b425f8a050216 0x17142e0829b012a 0x9d43cd848308be 0x131c3f987830f5e) (w 0xc2c05e401d80b2 0xd542b3847d0b12 0x1e9412d8d0d0b06 0x2f662486c109a2)) (q (w 0x945e28365031d 0xc2c251427593f2 0x159c23e85890b4e 0x312436786c1053e) (w 0x173c1c4429b86aa 0x62c2d642c984e2 0x35c56c82c98592 0x72c16a88610ed2))))) (q (q (q (q (w 0xe7c1ca829b01c2 0x13442198d5f18e2 0x1a0422e86090c6a 0x120c3368c490d82) (w 0x25400e80bd047a 0x164263802104ea 0x15ac33e40bd8006 0x210c2c1845b1082)) (q (w 0x96e268875f04b6 0x9ec0bc826b0431 0xdbc18585888433 0x10cc0b485670537) (w 0x117c2688d5f18e2 0x25462486c10d02 0x2f412d84c70432 0x760108059003a))) (q (q (w 0xc01289f9051d 0x1642638021003a 0x10cc0b48796817b 0x25405e880508be) (w 0x164263801d063a 0x760a88be10042 0x1fcc14f89150655 0x544048823d0f5e)) (q (w 0x26d2010c059003a 0x941e8827519fa 0x18b414f8a528123 0x1e6c05ec7af1892) (w 0x12144a140218042 0x5a6010872d1a66 0x5260e881490d15 0x1cc060847119ca)))) (q (q (q (w 0xf4451488871376 0xfb210cc79f08a2 0x5a410c809505e2 0x1e940108003003a) (w 0x1cd20b4c79f0ebe 0x288c45a8951032a 0x30421581488433 0x121c2448969145e)) (q (w 0x28a410c84711556 0x4045e5414987a2 0x8469984110f0a 0x2d846aa421982d2) (w 0x54410c87c910fa 0x74210cc16900b2 0x1cc340847119c6 0x8640a48cb71892))) (q (q (w 0xc1e88a2900b2 0x1d941734149803a 0x114426880510f8a 0x2540b4801d0006) (w 0x892028c0210292 0x22ac3ea89cb08e2 0x1dec3f780eb0e72 0x1f2c0a4c15100de)) (q (w 0x5445f0805082d3 0x86606a815880a3 0x144112c1510569 0x10cc0a6871080a3) (w 0x276a12dc091012a 0xb9a13ac4b301fa 0x72c16442cb8eee 0x2b6411e84d10596)))))) (q (q (q (q (q (w 0xe7c13a80d101ae 0x1144624862d0d82 0x25402c825b0866 0x8402880030122) (w 0x1660a88be1003a 0x9ac4da80c10275 0x9ec04483d10856 0x10cc4a582748123)) (q (w 0x740a88091012a 0x16402880210006 0x6541ca89068007 0x10ac07e8b4d1052) (w 0xa00ec0c104f6 0x2bc259400382ea 0x33c0b34021882a 0x16da010c02101aa))) (q (q (w 0x55c0c380518a0a 0x336414f820280b3 0x24622e87ab0fde 0x4da057c29d0309) (w 0x1940ab413b81ba 0x96e1558094830b 0x42c0838b8b01bd 0x1294698841100b2)) (q (w 0x54411e8137002a 0x120c2e28c490c5a 0x1dec3e5845d0c12 0x96c08184090fde) (w 0x3212081c0030f96 0x10ec28f425b898a 0x11dc5c789c51386 0x1ebc3d1879f0ace)))) (q (q (q (w 0x312436786810f4a 0x1fa40e087ce84eb 0xaae29485a6853b 0x159c174829f170a) (w 0x1a0431681c10eda 0x5ca164cc490d9e 0x9d414e82c91a6e 0x16120b9cc490d9e)) (q (w 0x3f404d846b0402 0x1a6414984a50822 0x8f409b800701da 0x19643c34007898a) (w 0xa345c28611000e 0x1ebc3d3879f0576 0x18b40a887a50ebe 0x117c35b8c490d02))) (q (q (w 0x6bc2d340078006 0x159c174829f0b52 0x1b3c34085091386 0x10f42d441af9892) (w 0x1d940a2829f170a 0x18b428483f7035e 0x16da0a2cc490d9e 0x9942d684a500aa)) (q (w 0x1e0c3cd8ad903f6 0x6be624862d0fe6 0x2e142d3875b0a51 0x159c69582e9053e) (w 0x1c0a282ad035e 0x312436786810c5a 0x1314284817314f2 0x43c20640078006))))) (q (q (q (q (w 0xa7c64287e91532 0x10fc28f41458f5e 0x11dc5c789c50876 0x1e8a0b9cc490d9e) (w 0x1e942b3817304b6 0x1db429441af8a12 0x250c2d384930902 0x18b42b3829f170a)) (q (w 0xfe212dcc490d9e 0x96c19f851d0a4a 0x14242628145035e 0x1c0018c490d9e) (w 0x51641887e4800f 0x131409b81dd0205 0xc3d58145100a 0xa7c0084103800e))) (q (q (w 0x1c3d581030023 0x2ff4293839a800f 0x18f4256828d0aae 0x40e306860f0c22) (w 0x10ec2508d5b17f9 0x8bc1f5858b0b6a 0x40c100823d04d6 0x2e1413f854d014a)) (q (w 0x1b0434a86b70d4a 0x117c68e86350d0e 0x159c24185c91892 0x1ea43d3870708ba) (w 0x40e3d2875f0f5e 0x16fc04a80cb0151 0x7dc24683888197 0x355436d810b020e)))) (q (q (q (w 0x1fec40087830fe6 0xc0038103053e 0x120413882aa835f 0x31244a187850d9e) (w 0x9d63bb825b853e 0x42c083818b002d 0x133413a8d550db6 0x1e1436782710b4e)) (q (w 0xa7c09b80151892 0x1d6c13f840e84eb 0x9c45e787930f22 0x1a54240847d04d6) (w 0x117c4a187850d82 0x9d42b3829f1892 0x1c08181af0ace 0xf7c05740078006))) (q (q (w 0x147a057c4830b8a 0x40e15481d10612 0xe420d7c9a5026d 0x3b409b4275923e) (w 0x1dc3b042939376 0x2ae01283d10156 0xf4403b81930225 0x64a14ec9f5004a)) (q (w 0x1ea0c9c38312a2 0x31c419e8471072a 0x1fa4037886280f7 0x1e12155c0070f5e) (w 0x179a120c79b0482 0xaee14f881f03b2 0x12a456c809d162d 0x179c40a86230c5a))))))) (q (q (q (q (q (q (w 0xe5440e8cf08593 0x1a0c61c82a90856 0x1fa454c81d901ce 0xb240ab806101ba) (w 0x43c14f87f30576 0x1f3c11e87af0fd2 0x43c12080070556 0xc3d7829f0fd2)) (q (w 0x1e140688b1681bb 0x37404a84b30da2 0xa7c0878241047a 0x1c3f987af0fd2) (w 0xa3400a816681bb 0x4340848681026e 0x1e943af87a31892 0x43c697878481cf))) (q (q (w 0x6ba073c0e7053e 0x343c3d180a7814e 0x37a0d7c15101ce 0x1840ac8137002a) (w 0x9cc11e84090276 0x1db424187850b8a 0xa7c087810b020e 0x5440738d0f035e)) (q (w 0xc06e841101cf 0x1e8c053879e835f 0x8743ef8868814f 0x1b443c28831013a) (w 0xa7c073823d0966 0x37400181af014e 0x11dc68440a7800e 0x18b465a8d2b0f46)))) (q (q (q (w 0xfc06f40e79892 0x17cc139875b013a 0xa7c56c8d2b0da2 0x12cc0ab801b1586) (w 0x120c31685c501ce 0x37420480a71892 0xfe20987a28037 0xf02053cc490d02)) (q (w 0x18b406e80a7021e 0x307a053c01b1892 0x55c1ff84b302a2 0x6c24185c5014e) (w 0x271421580868037 0xa4c3d7408788ee 0x6ec16d8284814f 0x5ec238846b075e))) (q (q (w 0x1e9c3af87a505e2 0x2e14241866d0d02 0x3f43d78c490c5a 0x6c07e80a7012a) (w 0x336a053c003000e 0x2ae03089bb0156 0x2e1406ec4e5032d 0x307a06fcc490c5a)) (q (w 0x12cc0ab80c10156 0x1c24185c5014e 0x29e00181510036 0xe141a880450119) (w 0xd141ed408d986e 0xa4c39e86af090e 0x26ec314807301da 0x2ae07e83d10d92))))) (q (q (q (q (w 0xb740a980d70119 0x120c32b87cf05de 0x1582046c7fb0f06 0x8a46868bfd06ae) (w 0x11b4030847102ee 0x1424046833f1616 0x41c08580fd08a2 0x1e0c3f984830b8a)) (q (w 0x23448a8202811b 0x2ac22e8095047a 0x2363f9829f0202 0x57c0cb84cf04b5) (w 0x1a5418282ef01ae 0xa7c3c2827108be 0x1ec14f8785193e 0x41c08584510a12))) (q (q (w 0x1012073cc490d02 0x5ee241866d0866 0x35c219839f00b1 0x1cd41d7817b02a6) (w 0x3f407384c30e2e 0x171462486c1012a 0x9c422e86090906 0x4040558785011a)) (q (w 0x13342d34059853e 0xc02c408d899e 0x166053801b000e 0x1a04144821d04dd) (w 0x70c2f388150c46 0x1e0c3f9829f02aa 0xb541ee8a268157 0x25a42148a9b1556)))) (q (q (q (w 0x2ac06089bb12b2 0xf440a8823d06ea 0x10ac2b2888c8157 0x211c24783b508e2) (w 0x130c67e86af0586 0x1f3c012829d00ee 0x1de1e8829f0156 0x274055c08d10d1)) (q (w 0x12cc36886cf04e2 0x8f403b8c490f0a 0x8740554077853e 0x12cc36886cf01a2) (w 0x1dc04a8c490f0a 0x8f4053829f00b2 0x16600d80070006 0x116420a80a10a6d))) (q (q (w 0x1d7c248813900ef 0x8543cf80c10f0e 0x1cc4b584c30586 0xc1e886ed1376) (w 0x210c003801b08a2 0x328a001c0fd00b2 0x3643c284590142 0x1e940038003012a)) (q (w 0x16442187870ebe 0x1643c38a9d0966 0xc14f87228007 0x484248400380b2) (w 0x264454587d518ca 0xa003c3d1001a 0x3114362400382ea 0x26ac27983950756)))))) (q (q (q (q (q (w 0x2140a7401b8006 0x215438180fd03c6 0x30411a84070966 0x29542128ca913f6) (w 0xe9c24185c50892 0x1660018809122e 0x152c1db829f0f45 0x27ec13185650f0a)) (q (w 0x311422f86b71952 0x16404a8c0f096e 0x13cc00d89ab072a 0x26ac001401b8006) (w 0x27bc2968b4e80b3 0x296c0248ad3142a 0x21627982d70982 0x29e02c83951019))) (q (q (w 0x1562055cd5d05a5 0x11ca068ca311a66 0x79c068814f01fa 0x10045eb8a110a72) (w 0x1641d387ad07fa 0x13cc00d8085014e 0x2b74144401b8006 0xa7c0378bda80b3)) (q (w 0x2163f287cb0f56 0x1e8a053c5450e21 0x6c04240d1971e 0x5446988862810b) (w 0x6c04287e50f56 0x1ae03582188037 0x2541bc897113c9 0x19b45c78a7b082a)))) (q (q (q (w 0x2164e2842b0906 0xbf41f180151339 0x2794213867907b2 0x25406b80fa802b) (w 0x2140608153002a 0x10ac1a08ad70212 0x27142e2867b0732 0x1e7c23b8483171e)) (q (w 0x563d2875f0f4e 0x43c14f84770819 0x25ba00ac003002a 0x105a042c2790dc2) (w 0xe541cb8399145a 0x31245c789c50d9e 0x16043d2879f08ee 0x39c087847281cf))) (q (q (w 0x56001801b002a 0x1f7c3b683d50e31 0x1e8c56c86810f86 0x5600a8c490c5a) (w 0x14fc29584fd0521 0x41c246401b8a7a 0xe9c37c40e78216 0x3941d840fb8036)) (q (w 0x1f2c0e087aa81cb 0x5600a87e5002a 0x42648b844b0fe1 0x11b452a83391591) (w 0x221a087c10908d6 0x744699842b159e 0x4cc44341218ab2 0x1a0409084850e5a))))) (q (q (q (q (w 0x43c07e8157102a 0x5ac00184f308a2 0x97407b412182a2 0x1e7c0a88cdb0242) (w 0xe5429f40f78006 0x13cc55a841b094e 0x2b242be84248243 0x138a0a7cd5d0442)) (q (w 0xdcc27984c70242 0x1e7c0a884c719b6 0x27ea090c0f70006 0x2044253816b8aa6) (w 0x13cc29f8395181e 0x154c1ca84a682eb 0x1ac40bdc9fb1356 0x288c4d58a11181e))) (q (q (w 0x48466d86d302ea 0xc0a884f301ee 0x3de00a87ab0f3e 0x18b456c82630491) (w 0x6be00181219892 0x2aac1c341bb81ee 0x33b409f41c188e2 0x164c02c413f9156)) (q (w 0x2b3c0ab85e70c46 0x3cc14787d701fa 0x5440e0813f05ca 0x1bc14f84f90a12) (w 0x28dc236405989c2 0x2c641a2861901e7 0xc075805914c2 0x20542b2831480b3)))) (q (q (q (w 0x30412c889f0b36 0x112c1768ab909ce 0xc0428484711556 0x1c8409f8a6f1a32) (w 0x1fbc344834500de 0x4cc284815101d6 0x6ec07b80590006 0x29841474059802a)) (q (w 0x4fe061816e8267 0x4fc44f88150695 0x1fbc09987210072 0x5402c84c70ef6) (w 0xae201cc1bb01ee 0x6ec04a84830b8a 0xe60dd87cb0072 0x1bc576813d094d))) (q (q (w 0x1661e88a890522 0xc1e8805d02d1 0x1744a8828e80bb 0x9741e88a2900b2) (w 0xf2c54340598006 0x6d43ab8a8f05a6 0xd1456982551632 0x27d44e68d430672)) (q (w 0x5ea02ec4c113e2 0x288c4fb82d315de 0x174279806f02ea 0x2a8c0bd8ab48267) (w 0x242099c06f0266 0xc099805d047a 0x5407b803900b2 0x268c0b58ab480b3))))))))) (q (q (q (q (q (q (q (q (w 0x288c05582cd1546 0x1f2c02e84fb08e2 0xc07b803900b2 0x16fc0534039802a) (w 0x1e9423881d1170e 0x2b5c16940598ebe 0x131453c82151592 0x15bc17085b280bb)) (q (w 0xc9c2a58551120a 0x46c235846d075e 0x16402e87a90e0e 0x104425280fd0136) (w 0x1b3c316875f047a 0x117c35b84830cae 0x1e9c624868105d2 0x254683823280b3))) (q (q (w 0x1e943af87a700b2 0x11244f240598006 0x112c56b4091878a 0x3f43bc88ac814f) (w 0x29c04882d30822 0x3de00a80390006 0x1b3c31681df1a19 0x1fac18141339892)) (q (w 0x11c4553815a827b 0x5dc099c133027a 0x104418880fd0216 0x171434a830500de) (w 0x3124241845f0d02 0x5402c80f7012a 0x16ba02cc0390006 0x61c3f78721018e)))) (q (q (q (w 0x18240378411094a 0x1eac624845d0c5a 0x7dc073405980b2 0xa7c3e486db1202) (w 0x1e7c0ab80fd00ba 0x117430484830b8a 0x17600187c50f8e 0x16b42f981f700a1)) (q (w 0x146034829f03d6 0x1d943cf87c500ba 0x14460c841480bb 0x1f1400a805d012a) (w 0x1643e5879f0eca 0x2d6439d40518072 0x26ec190896b01da 0xea44f2405987a2))) (q (q (w 0x7442d2842b0a4a 0x25cc1b18b6280bb 0x11c451381931346 0x2054458868100ba) (w 0x16407e81570bce 0x130c4c183830aca 0x1eac1ca86f10036 0x5441e880e5094e)) (q (w 0x25460f804e80bb 0x5443af87a700ba 0x200a02ec06f08a2 0x3b45ac88bb05aa) (w 0x26ec4b583270182 0x31e1e8815108de 0x278a073c3950035 0x39c261838303e2))))) (q (q (q (q (w 0xc9c48240f787a2 0x10a424482d5144e 0x49c14787d71566 0x188c32a80f70292) (w 0x3f40ab85e70bd6 0x39452b84a7018e 0x31e02e806f07a2 0x4ca07bcb2f1555)) (q (w 0x3f406b830508f2 0x129418886810d2a 0x254624845f0822 0xc037805d018e) (w 0x17600a80510072 0x44c2f680070985 0x3944dd805901da 0x72c00d87c8800f))) (q (q (w 0x1e7c2f386230516 0xa402f808a8037 0x256421483ef1536 0x5540ab80c100c2) (w 0x3f437a83a70036 0x1e7c0a8829f000e 0xc3e583d114ae 0x7a40bb8c74800f)) (q (w 0x80c0e581c903d6 0x1f1411e8581053e 0x171422e87650f3e 0x25422f86950906) (w 0x1f1c00a8051000e 0x1e001803900ba 0x30437b80770965 0x95c0a7839504c6)))) (q (q (q (w 0x1e7c3af89ab0492 0x2954235401b8f0e 0x3f41bd842b0fe2 0x25425f80d9140a) (w 0x1e1c24185c50036 0x6bc00184510f3e 0x348448086fe8037 0x206c1cb847e8073)) (q (w 0x108c032831b02ce 0x12fc035843110c2 0x84416e80d9140a 0x1d7c3d3879f0f0e) (w 0x312434081510f4a 0x146241866d0b8a 0x181c25280550659 0x29e43838cdb0356))) (q (q (w 0x1e9c3cf878705a6 0x1a542c081510ebe 0x15604884c508be 0x13fc53f802f0ce5) (w 0x1cac362842700be 0x11f46a7402f82f2 0x7fc3fa87ed06fe 0xbc0fd802109da)) (q (w 0x3040c38039074e 0x129403781010216 0x1b3c31684510822 0x182424186571892) (w 0x29e41a7805508ba 0x1314053809105a6 0xbe0b887148043 0x29c02a80210f16)))))) (q (q (q (q (q (w 0xa7c04684648043 0xe662486cf01b2 0x35c23c818502cd 0xba4232856110c2) (w 0x1e4c3c8821105ba 0x1a040a883050072 0x120c33685c51892 0x9b201cc45f0d2a)) (q (w 0x14401c878b1816 0x117c2e08021012a 0x1c00a80030036 0x17ec58e81948037) (w 0x2c6c21289d90806 0x8243624021878a 0x6c3cb40218042 0x6c3d54039800e))) (q (q (w 0x994083801680a3 0xa7c56c8651050e 0x3124316877b0fde 0x1714035845d0b8e) (w 0xe402881fb0906 0xbc3cf401b8036 0x1c8200dc0390036 0x1c112402f8256)) (q (w 0x2540c1804e8073 0x1e4c3c5875b0112 0x3d4387404f88a2 0x109c1e2889a80a3) (w 0x1845564055884a 0xff40e8884d0d16 0x9400e807308e2 0x26d4060827b0856)))) (q (q (q (w 0x2954423401d87a2 0x17f4312891715ce 0x287a02cc33f0652 0x1761d28c2d16a6) (w 0x15442a683e9077d 0x1294605824c80bf 0x1ce0c6836a80cb 0x1b6a03bc1ab16f1)) (q (w 0x2be2063c1f70542 0xe0417140d789fa 0x39606c80d5019e 0x934125821d0a5d) (w 0x3b601e81ab00d2 0x181c021815f1acd 0x40606780d502a6 0x18740aa80ed02b1))) (q (q (w 0x29ec3cf40ed90a6 0x332a083c7a70f46 0x11aa085c0db144a 0x31c41f041278796) (w 0x4ce24186871a1a 0x266a09fc56702e5 0x28d43b04149876e 0x36c06980f882d3)) (q (w 0x41c1cc89c51336 0x120c336879f01a2 0x117c35b83b71a5a 0x4b41a2895a81f3) (w 0x17ec212400d801a 0x51c211410787a6 0x3564619807301b6 0x14240d582dd180a))))) (q (q (q (q (w 0x117c34a845d0c3a 0x4b64e281c480e7 0x16a20b5c48516ed 0x121415188851576) (w 0x8aa0b7cc490d9e 0x23fc43241718872 0x5ce3a28751118a 0xa6047802905fd)) (q (w 0x10ac21a827b03a5 0x4460888196811f 0x110a0bac00305bd 0xc11e87451a46) (w 0x8f400887aa82ef 0x36c0af40118a82 0x8e403a803e82f7 0xe9430a86811a66))) (q (q (w 0x1bc447d8c490f0a 0x5dc5b983750006 0xbc2008c26b0022 0x1964146403f80b6) (w 0x1e943cf8c490d02 0x441358b730ebe 0x5d2008c0bd0a82 0x8f415a4075847a)) (q (w 0x133c264854c817b 0x5de0d58a5c82eb 0x136c4a984eb118d 0x109c21282d5075e) (w 0x117430e824d0182 0x111a0c1c45f0d2a 0x28dc025418587c6 0x1eaa025c33f03ba)))) (q (q (q (w 0x64e2a0802f805e 0x140a03bc4b700ed 0x434197412f825e 0xedc25f842d1336) (w 0x208416941af83a6 0x1d8420a83c900c2 0x9c1628101084a 0x1874284849b010e)) (q (w 0x1d7c22f869508ba 0x10ac30a87a70356 0x131464287a3138a 0xc240d780110326) (w 0x1bc43d180d1138a 0x8f43d28745190a 0x117442983750a12 0x15b428341af898a))) (q (q (w 0x33244e284930612 0x176c276811517da 0x9342db809b0272 0x19441f882870312) (w 0xa7c2d681ab04ca 0x5d4642853315b2 0x1b3c31681af03f6 0x11742e3861d1892)) (q (w 0x4e6262845f0d6e 0xf2426d84eb0d89 0x109c212876105aa 0x117430e8ab1004e) (w 0x2ea0d7c45f0d2a 0x74c1db8b21085a 0xc242158a8d035e 0x34423b89c5072a))))))) (q (q (q (q (q (q (w 0x1e9c64281ab0f46 0xdd4284823d0f4a 0x2ee09c8011098a 0x27120b7c16f0229) (w 0x1b3c316847703be 0x5be0b781af9892 0x16dc12685db0136 0xa1c0c481e9036b)) (q (w 0x16b413182650ca2 0x7ec0ba8ad9053e 0x18b409c81510176 0x11742e3861d1892) (w 0x2ee008845f0d6e 0x8b46428077130d 0x440c9845f0d2a 0x9c160816880ef))) (q (q (w 0x117c34a845d0c3a 0x9e3d380110356 0x4bc1a8840b1335 0x10b40818565083a) (w 0x10ac546802703a6 0x27145c383950612 0x1dc3d18477171e 0x14243d287a7017a)) (q (w 0x1b3c340862d0b02 0x8f422f86951892 0x2652013c0110176 0xd745648291123e) (w 0x13ac25b817680ef 0x15dc28185970e3a 0x4ac56c82631662 0x18b405d80bf004e)))) (q (q (q (w 0x440c9823d1892 0x18b4367820c804f 0x2ee31386210d0e 0x1c4468380cd0171) (w 0x1e8a05cc23d03a6 0x150401341038292 0x2b5c04882d2804f 0x3345a140919592)) (q (w 0x6bc3a640cd84d2 0x2c540b0880a825f 0x195c3d3879f05ba 0x4e622f86950906) (w 0x65c619817b0499 0x9940c481c903d2 0x7ec0ba8ad90b5a 0x117430e8c490c5a))) (q (q (w 0xc9c09c845f0d6e 0x2440e9800d0d32 0x9c008823d14f2 0x3605e8193098a) (w 0x34cc1ec8ae90309 0x1bc4053805b13ca 0x27141cc81d30856 0x1e8c06882e901f2)) (q (w 0x160411e87a50f3e 0x1942068cc490d02 0x6240e481e9036a 0x16b414f826304ca) (w 0x3440fd817515b2 0x117430e8c490c5a 0x340a8845f0d6e 0x64c0088027017a))))) (q (q (q (q (w 0x58c4b5400d8a82 0xb5440184291592 0x1bb41e884b7124a 0x8f415a845f0d2a) (w 0x1e9c095871c81a3 0x39c5c740d181a2 0x6bc07d40e78f46 0x64c0688a5701ce)) (q (w 0x3460088027001a 0x12f4187842d0249 0x301458a82e9025a 0x1e943d3879f05ba) (w 0x117c34a8c490d02 0x16fc174813c81cf 0x23438a8073060a 0x4ac56c829f04ca))) (q (q (w 0x1a04316850901ce 0x117c34a8c490d9e 0x3440e9800d004e 0x14fa006c541047a) (w 0x9e1d381b101ae 0xa7c30e85c7062d 0x1884143810a80e7 0x1cc31680d30d72)) (q (w 0xa7c0fd8ad91686 0x34e28382a881a3 0x35e06d81a90499 0xc400781310fa5) (w 0x10b428340db8982 0x2e3c3c286cf0862 0x39e14f8c49138a 0x34e34086cf01a5)))) (q (q (q (w 0x188406b81110511 0x14d41b840f98c26 0x41c30c818e81f7 0xd40848ac9021e) (w 0x57402c84e306e6 0x3400880fb09e6 0xce456580f2806b 0x237201ac03514f2)) (q (w 0x7ec257855101fa 0x71c28d845f0d6e 0xd9c2d640f3896e 0x117430e80d70ade) (w 0x7ec2a883bb0a9a 0x8206bc45f0d6e 0x35c3d540219592 0xd401081d3096e))) (q (q (w 0x35e11e800d0022 0x3ee52a87f108cd 0x340088bd701ad 0x3ec4d78806820f) (w 0x35c01081070a2a 0x8601a800d0022 0xd429080f30f55 0x154206bc0210672)) (q (w 0xebc22f86b7040a 0x12dc11e80d715da 0x846ae8021006a 0x34a010c00d0022) (w 0x344218826501f2 0xa7c0fd8461085a 0x8405c403588ee 0x3400881930786)))))) (q (q (q (q (q (w 0x34623b84fa8173 0x1c6438d870b0069 0xf0c05c81d3019a 0x1344284823d06ea) (w 0x3400881930042 0xa940ea8710806b 0x1e8c3cf84770ab2 0xd4090875f0f4a)) (q (w 0x64c0108011001a 0x299c01740218a82 0x1504010800d0022 0x12c0a287aa8043) (w 0x8428481bd0982 0x14240de8039001a 0x39a017c00d0042 0x2343bd87e508ee))) (q (q (w 0x1eac62486cf053e 0x130402580db03a6 0xbc010823d001a 0x9942df8302806b) (w 0xa7c56c808d0ef6 0x1b3c3d587cb05d2 0x74c624862d0d02 0x84017803501b6)) (q (w 0xbe2a0823d001a 0x15dc16983131355 0x13cc28187c10092 0x4401084c1005e) (w 0x1fda006c23d001a 0x8bc5c940118766 0x11742e38c490c5a 0x26a2010c1fb001a)))) (q (q (q (w 0x7ec36d81ab056e 0xbcc4698376805f 0xe9401489bc806b 0xfc05b4029984a) (w 0x1e4014403f8de2 0x8fc02389008053 0x182436d85b703f2 0x13c205bc26508ba)) (q (w 0xbc38f40b99506 0xbe134845d0c3a 0xbc41dc805b0de1 0xcc411e87af07d6) (w 0x8f4001808102e6 0x117c35b8c490c5a 0xa9443b405b801a 0x1a54624862d057a))) (q (q (w 0x99443b40cd88be 0x1c1c3d381ab019a 0x117c34a875f0f4a 0xbc03940cd801a) (w 0x160406683310fea 0xbe006845d00b6 0xbc67f833119ee 0xa94217402f801a)) (q (w 0x18b415e82470496 0x16e22e861d1892 0x9d416a8ae30a7d 0x2c8c02d4073923e) (w 0x1d7c3d287a70356 0x4ac392402f805e 0xbc624862d1a56 0x34e48f8b5c819b))))) (q (q (q (q (w 0x24042ed803d02dd 0x62c0fc823f0b6e 0x182438f8d550db6 0x1b3c14f808d08ba) (w 0x2b6413282630256 0x1f8a01ecc490c5a 0xf406640d7835e 0x2f40a8802f001a)) (q (w 0x97c069402f8a82 0x8bc01f8d32807b 0x18b411e87af1086 0xfe03a81931892) (w 0x8601f829f0041 0x6941c783270fb9 0xab42fc83a500f2 0x7cc64a80b70b6e))) (q (q (w 0x1fcc3c1829f15b2 0xfc0e58021049e 0x11742e3802f09a2 0x64c624862d0102) (w 0x150403a823d001a 0xfe61f83188043 0x14942c183590b4d 0x1b3c4d58bd7072a)) (q (w 0x25ec37840759892 0x840178193047a 0x15dc0554079801a 0x98c6548c5b1546) (w 0x21fc26380788103 0x8411e802f0326 0x2045b94079801a 0x64c43f84c700f2)))) (q (q (q (w 0x34010823d005e 0x2fac2928bd68103 0x33fc68e86a500f2 0x8f443f84b70102) (w 0x84017800d0326 0x6540c7815c801b 0x22cc5968b3e8043 0x23c387402f87a6)) (q (w 0x216a03cc47708c2 0xb4a040c159093e 0x2ae0538ac91196 0x2de56483c50841) (w 0x1e5a05ec3cf07e5 0xc3aa40cd801a 0x2fb206dc0cd0566 0x4ec04a8c7100f6))) (q (q (w 0x1d0c24186870eb2 0x4dc5d68003001a 0xc00687430eb2 0xc9c516851081cf) (w 0x2546af839513ba 0x4dc68e86a50276 0x343a1875901b6 0x1d1407387530396)) (q (w 0x1d6409b8bad0006 0x39e001800d0e86 0x2db42c183950c9d 0x3406d8c490f36) (w 0x39e07380db8566 0x340738d1116cd 0x3ce0068b9e81cf 0x22243a684710031)))))))) (q (q (q (q (q (w 0x1df41a1829f138a 0xc07387590e8a 0x13d41418bec8033 0xd0c5a3829f1112) (w 0x39c3be87550032 0x343a187450eb2 0xc9c47240198006 0x72c179889101c2)) (q (w 0x2a4000811481c3 0x2842df85d10bbe 0x22145c28d55032e 0xa7c0a685ad1872) (w 0x1a941ca80e1012a 0x19b4343862d0c12 0x117468e81330b06 0x1d3c39f84831892))) (q (q (w 0x1d1400c87530396 0x1d640738343001a 0x36c000cbe10006 0x60068001173e) (w 0xa3a00cc4c710fd 0x2a6000802d004a 0xad405481450ea9 0x2aa054cbe10f56)) (q (w 0x40a06dc4c5158a 0x36c04a89e7064e 0x1bc456b86150ec2 0x2e3c4e283950856) (w 0x321415a802d0f46 0x36e00084c50152 0x2ac38c856f0195 0x149429585ab0b4e)))) (q (q (q (w 0x1be430a8c2d0ede 0x19b4343876d0fbe 0x347424188311162 0x405482b5005a) (w 0x131464280db053e 0x149448189e68197 0x3094616802f09fa 0x10540ab80c101fa)) (q (w 0x1bc41d28b3d00c2 0x1ea43d387070ec2 0x9405482b5005a 0x120c2e28d1d0d4a) (w 0x32c000845f0d2a 0x17ec05a8260805f 0x1cdc0dc80f70246 0x2bc13183a51912))) (q (q (w 0xb435f8ad90dfe 0x18b401280a9056a 0x16c2057c0011892 0xe941ce807f0156) (w 0x178c37e407f805a 0xe94009807f064e 0x143a03fc1cb005a 0x72c3318013121e)) (q (w 0x72c516850e8027 0x139411b85048157 0x65c1c485b71aaa 0x1dcc3f580c7053e) (w 0x1fc00980930156 0xad4016802f015e 0x9406580010152 0xf942b684968027))))) (q (q (q (w 0x356c1cd865b040e 0x2e3c4e284770612 0x1e943d487070f46 0x1be2017c6a506ea) (w 0x14cc418850f121e 0x347401780d70396 0x406580130152 0xbe61286f08027)) (q (w 0x4c00084f30242 0x2b9c09a40138152 0x2a415a8001045a 0x1bc41d080848157) (w 0x2a415a8d0d0856 0x2ac3d184770002 0x21600980a9017e 0xd740f580810129))) (q (q (w 0xa7c0468b310406 0x120c22e88b10b8a 0x4054800d1a3a 0x2a405f80ab010a) (w 0xa7401e40818026 0x94c212403d8986 0xbfc2cc83f5078e 0x25bc298805d0aee)) (w 0x271427f86f10856 0x1e8c13b802d005e 0x415a80a9007a 0x2ec0810026))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644694202),(1,16644522015),(2,1805962143481282566),(3,927843790100889631),(5,98967590600839),(6,1523767),(7,1058472920454709362),(8,1080992568865349731),(9,7637789802915581657119),(10,981897980946939935),(11,3689583020615439302662),(12,9187564044875917082739),(13,927843785537486879),(14,571996912770751109220832378911),(15,7600454922966447415318),(16,9187564043220945027206),(18,14698537099),(19,1121528814138720401),(20,72846267097939444619272337),(21,131955825270898),(22,136903090692231),(23,1085495067438170170),(24,1058472920454586482),(25,463918595676823577),(26,1121523315238363278),(27,23878351220444054044270614),(28,113262180171807),(29,26297162157928485549760538),(30,616566985978863333128321556594),(31,3874275677621411356706),(35,1751943688038268943),(36,132506923581645),(37,1080993118353580239),(38,109407246106646),(39,4665496488843633912734904031117343),(40,6715024713830700941343),(42,8523382169133892862102),(43,1080990366620377110),(44,75264524660127114852950131),(45,282280554242631612774928891936),(46,69520872417644089302056991),(47,916177787546131378791088799762),(50,6288116491816483679071803713773590),(53,10551893424771143294983),(56,1053958324973297819),(57,108207753141029769126404134),(58,1121528813869039648),(59,616566985277783467288182571122),(60,2576017854472367153580498479926272603162165280),(61,106394143082204136831901728),(63,338961285112099460545161207685160345886779),(64,8670902062031539798047),(65,70730683825116388485349511),(67,968323949811458074),(68,986406528108871734),(70,25502195772),(71,1040445325590601753),(72,616566985831239838743653875827),(75,3568508561317665567574710873074544053856681994),(76,1058456975187476648),(83,1121528812796452979),(84,131955288391838),(85,71032472508621034332864626),(86,986407080079646867),(88,8338914727844826472562),(91,9187464955237546688710),(92,4427691510631579942946),(93,11622570213327875039264),(94,1121513417150193778),(95,1085496716705767610),(102,16107651254),(104,9187564043217253392416),(105,75264524637602519310827727),(107,9187532510874042851360),(110,3689583020616311783439),(111,36573695545297256042348559),(113,409845160357314579),(114,193140409412957761349448032266),(117,16107921555),(118,1072090532207288853195393327126),(120,15090877859154511544352),(121,12483551265),(122,55009482455701102111481881),(128,262474420308425724203454652439),(130,3948053620326769246214),(132,9187564043225978822771),(135,616566986015761324875904663667),(137,1017933926738837618),(139,3189129079498501617188107814150684140422447110),(140,517972787932028935),(141,58830448975883),(142,1080894149286420494),(144,9187564043218864005152),(147,990912328840200306),(151,9187460420291501752350),(159,4464630038075687002144),(160,1035914779472355378),(161,131956831862823),(163,886458763679773548575596142614),(165,409875948562219040),(167,75264524642103917632733299),(170,1288047087694594070),(171,1288047087694594062),(172,1288047087694561294),(173,463918595677175822),(175,1823976541990764550),(178,8523413693780991590534),(179,1841990940500246534),(181,208914457518109),(182,517972787999858726),(184,544998782669348889),(188,119309226369078),(190,30226503153601753919987734),(192,711654508400476190),(193,5050854846392788943917650935169062),(195,20267163662),(200,55497297295264351977437296352259489815),(203,222108060123170),(204,92918531571846),(205,4464634533977927385120),(206,99515601338502),(207,1117024661197291551),(208,583992998906572181208902639073678942453770),(215,136895305048096),(217,8671010164368804855922),(219,8523328107241766830103),(222,1040418382992457758),(231,1342130966965346314),(233,14362787926),(237,1558296054712582170),(240,130304208887976),(256,11289668611578937106450),(257,1072090532096617398152890499104),(261,4206249493862887456799),(263,100617327632498),(265,11437499269896189689875),(267,465521978768795551508016021619),(275,9150602992287317287026),(278,75264524660120517112094834),(279,1441218405239021600),(280,1017933926738862194),(284,1058466322915647630),(285,2332729671694228797331117286088726),(296,517972787932479526),(298,9187564045425673175154),(299,1121528813870309557),(303,1121520566727778418),(307,15089981642828732096546),(317,127008090284239),(319,113652235457531251960594505),(320,4206132396422405898246),(326,15054128497742993547296),(333,511825889608658945858178486160667854905398),(351,1121523864994152632),(354,1085485721588998279),(372,193519348719648),(373,1121528813937164460),(381,1117014218052878486),(398,74962256293718162583183475),(399,26296202859673312393682958),(401,1058470171944542378),(402,15637487750),(404,8892389116448727556303),(411,8892389116448593272946),(413,871606505412181515413307523097),(419,1540279456911376406),(425,1441182670641324064),(428,1121528813869506649),(431,71946777681972486200700469567958466566),(432,1540278906820018198),(436,123323420558923465891250201),(441,75264524642109967228846195),(465,131955422781641),(467,132505379938449),(470,43985767284767),(478,9150395788766475239538),(481,1121528813870309583),(483,118211795902578),(486,1751918947952836614),(488,120410953375858),(490,106389161830717818210091033),(491,120410684416114),(499,2028471242300489109506482273075206),(503,968390482211733654),(509,391843406298734606),(514,1540279456911474710),(520,43432857034778),(522,17594266599438),(524,66528171720760),(527,14942272545964605792262),(529,47834259308566),(539,16644751449),(544,409868250168680467),(553,1346594981489491974),(554,50033617788953),(556,30790016974870),(558,432),(559,420),(560,19109802627393729415829663466943430688),(573,132506923434157),(577,428),(581,424),(582,3800479667736824397834),(589,9187460451637516640371),(590,8486430102296889712670),(594,43432857034774),(597,9150643533480057020530),(601,17594266632214),(605,194620672491619),(607,10551929453568162258970),(608,129208120270962),(609,15705358563),(610,15436898419),(611,15705333875),(619,224307083714632),(626,1823976542863245327),(630,14351814606019314769930),(637,9187564043217320501280),(646,48384350765078),(647,517973337956999210),(652,8744815151213861757070),(660,490950638600355874),(664,1121528812594897041),(669,8043748803866770071667),(672,33),(673,1666451723256750181),(679,3925385788800568782393502155759018305137000454),(687,134154512908402),(698,190229135450138),(699,136905641074802),(701,842271545871089778),(702,134704335847539),(705,5906235424),(729,143617366974359995321851920390),(731,213311967100962),(735,224856839192610),(736,3449143),(738,3514655),(740,63779392733266),(748,3547417),(764,3187043),(766,1085494517682487497),(769,3186987),(771,56628540162062),(772,3547439),(773,3186995),(777,3383607),(778,1085496716705276043),(780,129207784136843),(782,3547447),(794,3547457),(802,3318099),(811,3514703),(814,711649014735487006),(817,1035908187906162790),(822,3514711),(824,15054155518791203438630),(829,3514715),(831,544983388365463574),(835,3514721),(836,131951194357894),(838,1085481322938507406),(841,445884951620042758),(842,3449191),(849,1585386925266173984),(850,3416427),(851,1017931725836279922),(859,3449203),(865,66528171753532),(870,117661569327182),(873,1121528813870309490),(881,113260302041103),(891,5368971293),(922,1117016966630621298),(942,819735405792378934),(949,129207784546474),(958,1058472916629209118),(962,4026990624),(982,9187564043225643262066),(998,124259646742642),(1006,58830449360938),(1011,1121520566459342962),(1016,9187564043225978830963),(1032,14832836817),(1034,3383583),(1040,1058459725644046478),(1041,3449209),(1043,986399381619105906),(1047,86867257516055),(1053,777460802746696892727100358698),(1054,3481959),(1056,66527433523256),(1059,1058466873409683663),(1065,3547423),(1070,114363101986887),(1072,12618090908207934595091),(1077,1396182408629731366),(1083,886401339703400408729478545442),(1084,1040449725315334286),(1087,9187564044875917443254),(1088,8523413693780991590568),(1092,4464630030378300047392),(1097,3481903),(1100,127008760782983),(1103,1288072926284996630),(1104,3449175),(1105,26599578134303431016497166),(1111,1117010367546597430),(1112,3416445),(1118,1121520564580032626),(1120,8486484121853924925523),(1122,8633787858466026315806),(1124,927841589400092687),(1129,113813212414094),(1137,1116958681976791063),(1151,1116979576859156510),(1154,1504245711217672223),(1157,117659958239255),(1161,16643465271),(1165,8634058129426230091926),(1166,819742001720664094),(1167,132505379938511),(1169,1630362445917470759),(1170,1612345298024710199),(1174,85214298890254),(1176,986403230916870298),(1177,1396146123604959254),(1178,12618090910408166268950),(1180,986406529451647123),(1183,3481963),(1189,117659959279639),(1192,1053963273782313099),(1193,63779392602162),(1195,1058466323049865370),(1198,71032952232058840738758770),(1205,120410617782426),(1211,810742502202261534),(1213,75264524655623512742043762),(1217,1099002568590942322),(1235,175925618802717),(1237,136905372786896),(1242,1040449725517127830),(1245,986406526230118514),(1264,968389382498762887),(1277,1121530463808970968),(1282,10551929453568162258958),(1286,891425031574011810672575840326),(1288,132506856521900),(1291,1121528814205984976),(1292,1116972981198831730),(1296,981884780364947479),(1297,8634067138824910782578),(1299,990912328974811250),(1306,972895727683526770),(1309,1080993118353457354),(1310,128657693171867),(1311,8670956116774760177821),(1320,986406525491798130),(1322,9187564043225643245683),(1323,9187514494833447780466),(1334,1058466873409495179),(1337,113652309244507546731610184),(1338,1378133375638200343),(1340,1085496717980950733),(1352,75264524660114467851583518),(1353,1040450275608019079),(1376,1085496718383489169),(1378,1085496717980852429),(1379,9187527987488173162550),(1380,136903762043084),(1384,75264524642109967430238414),(1389,71032915262005098922950770),(1394,108208048433055081739894822),(1396,32989040082969),(1398,130306826453197),(1400,990912328974688403),(1405,1044962122311327951),(1408,8707921672962383143112),(1412,1666395090622799925),(1413,1058466322848104590),(1420,1080993112984207494),(1432,1121528812595175628),(1438,108207753123015370616922210),(1448,1067469673812541582),(1458,9150638968851158327395),(1459,12214255649),(1461,16107429942),(1463,16644489273),(1464,66526560649241),(1465,3959881760),(1470,968387732626915470),(1471,968387729405624455),(1474,175929981050912),(1478,819754099772031030),(1479,6107562016),(1483,1062978718434410635),(1487,10670751777),(1500,1040455772025569414),(1506,1040455773166624934),(1507,66528306053219),(1511,8634112154473641828406),(1512,7969961829223346978962),(1515,136905372827879),(1516,100066161795102),(1520,1294369),(1523,990912328639144093),(1526,119857371389982),(1527,1116992770998689846),(1534,6174670880),(1541,1035941176207327271),(1545,1035883993079472151),(1546,1053944579600334891),(1552,1035858153482477591),(1553,1035926881885814886),(1554,132506722099345),(1557,11437373169657520111647),(1558,132506990534801),(1566,11437526324480443850790),(1567,224856839266338),(1571,1445673074652561430),(1572,413),(1575,1040445877024596103),(1578,1058466322915647623),(1586,1085496717511073962),(1589,1612416773058781222),(1590,13283268087715086483494),(1591,950359037580492934),(1592,1585333595462623264),(1602,1058470171944542394),(1604,1121528812259319953),(1605,539769060099315557196938428422),(1606,1085496717980688557),(1609,1396146674501599247),(1616,9150404802557564420126),(1617,34458075482583139919085586),(1620,1121528813870317752),(1623,1441283832623333408),(1629,14026473504),(1635,1117005969499996217),(1636,981871585554333726),(1640,13208386729564038815799),(1678,416),(1681,1116992773749678110),(1688,131955221053455),(1704,136350045511710),(1710,136905372786893),(1711,66526292607008),(1713,224308425990216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x72c14f808d0405 0x347422e80d71162 0x4c040803d001a 0x17400082b50152) (w 0x17619b82548027 0x2cc448f8aed142d 0x83c1eb855f0aee 0x8601680250042)) (q (w 0x13cc017829f00e9 0x4e00080a90026 0x42628c85025d 0x4ba016c0130e8a) (w 0x2a401680bf0156 0xb600987450002 0x4bc012807f0a79 0x2a415a850f0a4a))) (q (q (w 0x1d4c0e587510002 0xbe0098745005a 0xb4017803d025d 0x1d1400080a9056a) (w 0x3443a6402d8026 0xb40908021005f 0xad400080130e8a 0xacc009cbe10152)) (q (w 0x3a45bf4021819a 0x5ac395402d80fa 0x30b4014852502fe 0xa662486cf0dde) (w 0x17406880590f1d 0x1d60d7878e807b 0x1e1c00084c5190a 0x2fc03b407d801a)))) (q (q (q (w 0x4c01e802900fa 0xf600687870002 0x1d203bc02500e9 0x20ea03ac179015a) (w 0x1e3c0a584770176 0x1d451a80890856 0x1e4401680770eba 0x47c093402d853e)) (q (w 0x12143c78b310e56 0x13ec0688d5d08e2 0x305401680290032 0x4c0068787007a) (w 0x4c15980010042 0x60068013173e 0x400680390e85 0x4c00080068027))) (q (q (w 0x345b540138eaa 0xacc5f080138026 0x4e006801316ce 0xc3a28d5116e5) (w 0x6c027400397c2 0x40068007002a 0x1a1c316833a800f 0x1cfc3a284831892)) (q (w 0x1c2400087490e9e 0xba41b44007800e 0x6e0008038802b 0xc00381210025) (w 0xba010c01b0e8a 0xe9c3d683fd1446 0x843be86e91356 0x4003801b0e8a))))) (q (q (q (q (w 0xe5f080030026 0x18b4340833b0e1d 0x1d6c3c380f31892 0x43c580030f22) (w 0x600182b3001a 0x75c000400384fa 0x362bd8000800f 0x2009c1290001)) (q (w 0xc0e7401b852e 0xa600182008043 0x2016c2af0001 0xa54000402f8562) (w 0xf653680008073 0x2027c8270001 0xc53a4075917a 0x1f65f3800080ef))) (q (q (w 0x203fc0031915 0x2bc40004081947e 0x2366468000810b 0x16ca04ac6a70001) (w 0xc08b40a98006 0x2b649c80008157 0x82a057c00306bd 0xac00040b58006)) (q (w 0x610b80008057 0x328a05dc0030201 0xc07640bf8006 0xe001805a818f) (w 0x27404f8bcf0aa1 0x89c1de405b819e 0x2761e880b10462 0x2742bf87cd12a1)))) (q (q (q (w 0x276118898307a2 0x27e5e78bef0a95 0x2832058cb650ff5 0x32e27680e50d36) (w 0x331a066c4b91679 0x187461580af00d6 0x269c393406b81b2 0x30aa057c759123a)) (q (w 0xedc2e440d196de 0x36e0b3828c81af 0x1cac45784851111 0x67c3aa40e18f36) (w 0x105405d815681cf 0xa640f8801a81d3 0x3ce2a080e681db 0x3de0fa8265048d))) (q (q (w 0x28ec193844101b9 0x34c402588210fca 0x1c0428480e900c2 0x3e63f787550ef6) (w 0x3e407dc01110ed 0x171441e85c101ee 0x50c241848b08be 0x1dec3f787970fee)) (q (w 0x15040798581098a 0x406609841481e7 0x120c2e2818701d1 0x37a074c48b1126) (w 0x136c26e84cb031a 0x3040678b7d05aa 0x1840d5848b107a 0x14240748b6f0496)))))) (q (q (q (q (q (w 0x40e22f85c10356 0x3dc2db84ed0495 0x170466387c50eca 0x41e031806f08be) (w 0x41c08180d103a5 0x3a40d5845f0b82 0x1a4c26e40d18a12 0xe4419382d50882)) (q (w 0x2c2c1d287e9071e 0x3443e7870501ee 0x184034806f00c6 0x3cc28481ab01d2) (w 0x117c2e0848b107a 0x40e187803e81a3 0x9ac11784190b16 0x1dcc3f587fb0ace))) (q (q (w 0x312431686c101a2 0x162c081858c81a3 0x9ac31686c1045e 0x309402387488207) (w 0x7f400d81c70c0e 0x162c43584eb03e2 0xa9436085c10b6e 0x312422f86e90532)) (q (w 0x1d6448e81ab0f0a 0x1cfc3a7875111fe 0x331a068c0f301a2 0x162c3c7890512ae) (w 0x134c26a841f008a 0x1e443ad81ad091a 0x10c010410b8f36 0xebc085811183de)))) (q (q (q (w 0x182c01489530a9a 0x26c0cb85b70c06 0x1d6c284841502ae 0x120c32b85c50f22) (w 0x122c4498c490d82 0x1102014c45f0d6e 0xe943c7838f064e 0x18446480df1616)) (q (w 0x18b43778b850052 0x1d0c3cd8bef1892 0x3443ad87910f26 0x132c0cb40d181e6) (w 0x3540e68cd102be 0x61c30380e900b6 0x122c41e8893082a 0x17040d58c3d0d6e))) (q (q (w 0x59c338410b88be 0x181c02d80d5039a 0x6ac22f86b7082a 0x162a08ac48b107a) (w 0x9ac06f81178996 0x1adc62486c100b6 0x42e085856708be 0x42a08fc3a510b9)) (q (w 0x9ac12582470316 0x42e0d5845f0b82 0x184037868d0f9d 0x249408a870505aa) (w 0x42c3c180b11002 0x40a058c48b107a 0x1fac3fd810b8ace 0x48662480b10ee6))))) (q (q (q (q (w 0x1f7408c8041002d 0x32ec29f40178c0e 0x414011824b0b0e 0x30f427581fd002e) (w 0x6ac66889250a9a 0x23fc3ac8753118a 0x48439f874f0ea2 0x1adc2e0848b107a)) (q (w 0xd6c1f3404188be 0x2a410f86c30b4e 0x8c1284119814a 0x55c08d8119035a) (w 0x1b3c24185c5082a 0x9fc22f86b70a9a 0x3124360848b107a 0x87c26b86c28233))) (q (q (w 0x1a403180a902ce 0x153413f80a50232 0x2f3c3cd8bef0f2a 0x1e443c98743013e) (w 0x20f435b80410eb6 0x3124245845f0d82 0x60a052c0f301a2 0x98c06c81d31592)) (q (w 0x17040d58247049a 0x6ac63640a988be 0x15f416a8ae481a3 0x74c5648425084e) (w 0x4860d580c101b2 0x48e1ca83a50d45 0x108c27582bf03a5 0x496245883d09b6)))) (q (q (q (w 0x2c2c091c1230721 0x13242db412780c2 0x13941e6869f01a2 0x3a403180690b02) (w 0x2a40fa81fd0a12 0x2a40c5848b107a 0x1f1c64486fc8253 0x308c080812b80de)) (q (w 0x294024808d0252 0x1ba2094c4c501e6 0x6440e9412d9912 0x33245fe85830122) (w 0x4b43a48a91072a 0x25dc3a7873f0092 0x4a42418657011a 0x12626280f3014a))) (q (q (w 0x124125826305d5 0x6ac27f845f0b82 0x234094875112ee 0x12607980a5098a) (w 0x61c07484b90229 0x49208ac48b1126 0x12e42a486ff023e 0x98c272869f01a2)) (q (w 0x2a4125818b03fa 0x160403982d10242 0x117c2e0848b107a 0x5a068c0610356) (w 0x934050821d020a 0xc1c06584b30496 0x1d9425c8cd104a2 0x18c06887c90f8a))))))) (q (q (q (q (q (q (w 0x6ac08a806900de 0x1704245883d0b02 0x286080801788be 0x404580090649) (w 0x14f40f281e103ce 0x1bf461183a50a7e 0x184037812b0f8e 0x2e2000c0170142)) (q (w 0x334449283071612 0x1d3c3a88753118a 0x20f435b80010e7e 0x1604024848b08be) (w 0x153a000c0f3014a 0xe541d682d90046 0x10540ab809b0a7e 0x120c34386570b8a))) (q (q (w 0x1e2c464875b0f22 0x2e3456386ef1912 0xd4a004c743011a 0x12342b7854d00ee) (w 0x1adc624862d0f22 0x6b4002860d08be 0x59c6b140058eb6 0x9440b68023060e)) (q (w 0x16c08d80050093 0x1d6c2c0841502ae 0x117c35b84830b8a 0x163ca8bcf0f26) (w 0x232437783a50199 0x1e54002807780c2 0x1d0c245883d0012 0x131405280010f26)))) (q (q (q (w 0x3e2000cbe101e6 0x13143fb84830b8a 0x163cb80010436 0x3ea004c30701c9) (w 0x39c2c0877b0fde 0x122c41e821b0356 0x400287970fee 0x91420f805e800b)) (q (w 0x10545028157019e 0x171432281a903da 0x17e22f86b70906 0x18c27284ed0425) (w 0x224c2e0805f03de 0x17e425d848b08be 0x410d81970b6e 0x1d443f587730a12))) (q (q (w 0x3240f5841480bf 0x17e3a8805f0e3a 0x10e02184530041 0x22e6128c6b024d) (w 0xb540fe86931249 0x131456281270152 0x18c03480010436 0x122c41e850901d2)) (q (w 0x1402f84830d0e 0x13b40fe80648143 0x1f140cb85b709ca 0x410d80a10eca) (w 0x18c037845f0b82 0x196284805f01d2 0x41a050c0cf0425 0x1a4c26e82d5024e))))) (q (q (q (q (w 0x1a403180650142 0x14000821b01d2 0x120c34381ab0a12 0x117c2e0848b107a) (w 0x3b40a0406580be 0x296384826915d2 0x2a661683a50a31 0x7f412680c50e11)) (q (w 0x1840548749008e 0x1ba405281c70c0e 0x14000821b0b6e 0x17c22f85c10356) (w 0x11e032874f0e7e 0x17e59882cf0101 0x1e2c048815b03a5 0x1e3c3958a7900be))) (q (q (w 0x123420f80ff008a 0x1e443ad84c5035a 0x55c04d81110f26 0x120c2e28509082a) (w 0x22a022c48b1126 0x180c02288c903da 0x86c0cb85b70dde 0x1e443ad80050002)) (q (w 0x20f424186870e86 0x11602387930916 0x232409f8b0b0f1d 0x142410d802900c2) (w 0x2fbc3cd87430f22 0x11c3c98001008a 0x7b405084e48053 0x410d81970202)))) (q (q (q (w 0x1fac3b9845f0b82 0x13ac50840458ea2 0x1a4031869309b2 0x86c0d180a1022a) (w 0x117c2e0848b107a 0x231443b40478356 0x1604023873f0e9e 0x14000821b0082)) (q (w 0x6ac014848b107a 0x20f403b4041808a 0x122022c7950916 0x1d6c10d8581091a) (w 0x2fbc08c40498f22 0x46c024879b013e 0x11420a815700b6 0x117c35b84830b8a))) (q (q (w 0x1d0c3c987910eb6 0xa40208795179e 0x65f08001000a 0x2002cc1302a9) (w 0x230401d4029925a 0x198c04980dc8077 0xb5401d81d3058a 0x1bf41d282390722)) (q (w 0x186410d802900c2 0x1f1c3f58773098a 0xa600080fd0822 0x1fec08588150009) (w 0xa4611892d0256 0x131404687730fd6 0x1092002c00101fa 0xa65648b7f18de)))))) (q (q (q (q (q (w 0x1bac37d80df0e09 0x132427685b68077 0xe4416a8925031a 0x2b14014803b074a) (w 0x3a403180610c32 0x304245883d0a12 0x86c07e84b3019e 0x12cc06484110e2a)) (q (w 0x37c392402981fa 0xb54492818d0992 0x48401d83a50722 0x14240748061158a) (w 0x33c064848b107a 0x74c01487150966 0x1425980d90192 0x131400080fd0822))) (q (q (w 0x1d345f681da800b 0x3f42918323064e 0x1ba2014c4c50002 0x71c30380610152) (w 0x2ba014c7510052 0x56c00981d30122 0x1dac29183270692 0x430c8607038e)) (q (w 0x1d24624862d098a 0x1d44241867b0052 0x51c1b0403b800a 0x1d4424e882f0083) (w 0x2441a440458e92 0x186401c876b0a46 0x7f40af4049898a 0x1246918197048e)))) (q (q (q (w 0x19c036804503a6 0x3dc01487490076 0x19b433d883d0b82 0x6ac241848b08be) (w 0x1439f874f0ea2 0x15d43c740058002 0x55c0308239071e 0x1bbc2e2867b074a)) (q (w 0x1d0c20884830f16 0x1600080fd000a 0x112419a8b511601 0x2c6405984251592) (w 0x1864025849b0a76 0x18425980c1033e 0x171425f81d302ae 0x55c69880fd0906))) (q (q (w 0x171400080fd098a 0x143aa80050906 0x12ca002c0050f2e 0x1362014c0fd1826) (w 0x1dec00889250012 0x260d5848b107a 0x2c42c08047002d 0x2400080050052)) (q (w 0x12cc0ab80630052 0x171400080fd0822 0x412004c0050906 0x2e42b3854d03fa) (w 0x117c35b8b090c0e 0x33440d58251060e 0x602008c48b107a 0x28f4038834d00fa))))) (q (q (q (q (w 0x92a00bc39500a6 0x2e4008891d0046 0x2c243a7873f0b82 0x944183845f0d6e) (w 0x122c41e8cd10356 0x234c00b83908023 0x7ac28940178726 0x18400b874906fa)) (q (w 0x122c462893f0022 0x6ac3a9825105aa 0x1400080090ea2 0x1e5c1d28b3c8013) (w 0x55c377878b00c2 0x2f3c3a187930822 0x117c42986950012 0x400280fd08ba))) (q (q (w 0x74c43c87ca8003 0x18425984bf0182 0x1622e885300de 0x6da004c0350639) (w 0x117442984b3097e 0x5e0f681068023 0x26004889902c9 0x324a011c3fb03a5)) (q (w 0x244c22e80298c3a 0x1e0038b968077 0x1a3c0cb84bb1611 0x4743aa4045883e) (w 0x30412b814e808f 0x1cc2025c4150093 0x32a403e8263134e 0x152a029c7f114aa)))) (q (q (q (w 0x16e1db893506b2 0x7ba025c04b0045 0x9142a840438086 0x12dc0e383af03de) (w 0x182453c8c6512d6 0x17e22f86b708ba 0x10ac48984190e49 0x17e060805f00aa)) (q (w 0x1163f980450fd1 0x9ac2b381170215 0x17c360804500cb 0x1adc0ab818701fa) (w 0x32406a85c50c12 0x120c22e8c4908be 0x8c28484d1082a 0x11602380010096))) (q (q (w 0x319417c80b705a5 0x21401e80390cba 0xf60538109021e 0x1243a7873f02f9) (w 0x401e874d0e12 0x4c28b801a807b 0xa6439381f117ae 0x9a457489a708b2)) (q (w 0x4e384845d0c6a 0x19b4009805b0e99 0x1d2c22f86b70906 0x1d2c1b9882f096e) (w 0x40238013807a 0x42a00dc0450e92 0x1d64624874f0e7e 0x11e0b88708807b)))))))) (q (q (q (q (q (q (q (w 0x1344022801b0079 0x2e3c3e1401b8002 0x26ac564839500a6 0x1b8c00084f31582) (w 0x7a024c45d0c6a 0x35c3e1401f8856 0x7c4fd80530aca 0x74c1b980d9096e)) (q (w 0x34c422e86350092 0x5c000801b00de 0x4c3a4401f8036 0x6c00f8d310002) (w 0x4268801f007a 0x16dc13289a68027 0x7e698811c8037 0x994121810503dd))) (q (q (w 0x19447184148093 0x61c62486c109a2 0x131c43f845d0c12 0x400f887f002e) (w 0x1d5400bc013098e 0x7c43f803c803f 0x4c263800109a2 0x9140214013802e)) (q (w 0x26d425b83af0aa2 0x55c3bd81d30012 0x30406780d901aa 0x10542e286090d6e) (w 0x1424241845d08be 0x131c0048022802f 0xd401d4017802e 0x7e03080010026)))) (q (q (q (w 0x7c0e9823b0fc9 0x3f40a9877b1616 0x1841ba84d1000a 0x8e0008013002e) (w 0x69c37b80a10155 0xbdc62784e9072a 0x114401280eb0d12 0x117430e84830b8a)) (q (w 0x2ee41db804c806b 0x1c0401a80830fca 0x140e981530ef6 0x1a401184c70012) (w 0x4009801700c2 0x1fc1e6801a800b 0x21841b083b70eda 0x7c16a854303a6))) (q (q (w 0x3f40a981271616 0x19b434386350d6e 0x120c22e845f0022 0x1840008013000a) (w 0x26022806900c6 0x2f1457d81bf1101 0x21fc01d84148023 0x440e980d9000a)) (q (w 0x40098009098e 0x29ca004c755000b 0x99c29486a1058e 0x22240cd85a50446) (w 0x1a1424288b11046 0x10cc03d87270d06 0x1d2c47f87590102 0xcfc19480590bfa))))) (q (q (q (q (w 0x1d3c39f801309a2 0x2428480050002 0x1d64691819a802f 0xf0c5f6842b11fe) (w 0x14009800104f6 0x1c2200dc0170012 0x13445f68461011e 0x439f801306ea)) (q (w 0x1d3400d874b0a12 0x1d6200bc005002e 0x1d2c004887f008e 0x1400b84c70022) (w 0x1d72002c0010026 0x1541e9852b000e 0x242c0bc84251526 0x1e3c584a50182))) (q (q (w 0x1c3c780510f15 0x2e142df40078f2e 0x1d6c146845d0c6a 0x120c343879b0f22) (w 0x1e5c3c584c710fe 0x143a18001000e 0x260028796800f 0x20439582a701c1)) (q (w 0x9ec19f80590bfa 0x1e43c7401382f2 0xdd43ad84d10026 0x14240bc827b03a6) (w 0x357c14d8c708027 0x2fbc3cd81d3115e 0x6462486810d82 0x1c13d80090026)))) (q (q (q (w 0x4268800502f2 0x30fc1b44001805a 0x1a1c17483d50f0a 0xf5407840058906) (w 0x18b43408007802a 0x180c01081ee8013 0x18240c385b7091a 0x65f080008027)) (q (w 0x5665782690e41 0x1c52000c02f0001 0x10200bcc0b1266 0xcfc056401985ba) (w 0x3c04a80ee8037 0x23240ac400f8982 0xd1c337885300d6 0x2b6c5dc81a705aa))) (q (q (w 0x74c00084c10efa 0x3e018800e803f 0x1e5c50288150011 0x1f2c39087ef0ef6) (w 0x1e2a010c1d31a62 0x1df2011c71504d2 0x2f84000800f0042 0xc456882548063)) (q (w 0xc6000800f0982 0x2572010cbe10041 0x12ac167800b09ee 0x2e260808d0e6a) (w 0x1f143b280970e29 0x1bc31a88530bb2 0x1014451866f00c6 0x7c010800b075e)))))) (q (q (q (q (q (w 0x2f840188b6f086e 0x3c4a581d30efa 0x4015400b8002 0x1c743f58006801f) (w 0x1a0431680370356 0x1c3a00fc89f102a 0x7c003c791000e 0x224c3168681030e)) (q (w 0x1bc44f85eb102a 0x86074871c803f 0x3d451040318192 0x4018870f0112) (w 0x1bba018c01f00de 0x14240184027804e 0xd6063845c8063 0x1c543c587c70192))) (q (q (w 0x22018c0010062 0x12004c24b0c26 0x1d24002c74f0e7e 0x3192018c0310e12) (w 0xf444dd83ef0072 0x1441348020806f 0x129406080371442 0x2f6403780010a12)) (q (w 0xc45b7802314ae 0x2c5f08001001e 0xc605a878a8043 0x2200fc001003e) (w 0x1d243a187510356 0x7c39f874f0e12 0x9a400c871c8013 0x6634a88a10b82)))) (q (q (q (w 0x6438780330f25 0x8c5ec889f0bd2 0x840e9894b0012 0x26016800b17c2) (w 0x1c92005c4a50061 0x354086871b01b6 0x26ec0038a210192 0x3f404d80c1030e)) (q (w 0x129434386350c12 0x1bc241845d0822 0x1e000802b0da6 0x32400181ed0829) (w 0x1f143b287150f16 0xac3698b6f000e 0x2a003cbe10002 0x1c0e9894b0002))) (q (q (w 0x124001400797c2 0x1c7c22e86090017 0x354610871b0e16 0x425280cf0192) (w 0x3d43c7401980de 0x400c870f0112 0x302c01180028033 0x643e287650f16)) (q (w 0x1c5f080090002 0x664a584a48013 0x186c30980630341 0x8c3668017063e) (w 0x1d9438a878b1816 0x74c4a580190f8a 0x1e5f080070012 0x1c243a48be10009))))) (q (q (q (q (w 0x16017802d000e 0x42003c4350b05 0x26000802d003a 0x1e3a008c0010169) (w 0x1e5a00bc70f08aa 0x660e987550022 0x1bba007c02d001e 0x401680b5184a)) (q (w 0xb41e181d309e6 0x744bd86e8803b 0x14016800f00ba 0xf444f0400f8002) (w 0x5407e8c46803b 0x2c6462a80811262 0x94000833f009e 0x13c58c8c550746))) (q (q (w 0x140128001067e 0x1c3c1ca8006802b 0x252c0e98c55002a 0x940278b19003a) (w 0x14000802d067e 0x204451340078eaa 0xbd45288333071a 0x44c5e8800d1592)) (q (w 0x401683d1012a 0x130c00c8015804a 0x3c002802d000e 0x6740cc8098800f) (w 0x8b423d804f18aa 0x660008025067e 0x130c12f801501a5 0x1400080070032)))) (q (q (q (w 0xd438e4007801e 0x1c7405d8086802b 0x1e5a00cc0c90e16 0xb4015894b00ae) (w 0xa0200fc00f0002 0x12cc22c806900c6 0x41348ae9082a 0x288200ac001002a)) (q (w 0xb428480150032 0x1bf42988c22802b 0x420a80c70256 0x184005402188ba) (w 0x1c6c385871d00e6 0x308406780d50032 0x1a540108a210192 0x1f9c22e845f0c12))) (q (q (w 0xb400a84c300ea 0x14c45c6400b8002 0x5600080750fce 0x1d7400680bd004d) (w 0x322400a84c30c2a 0xb400586ef058a 0x3c00f80070002 0x6ac001400b800a)) (q (w 0x1d0c006c75104d2 0x2c39f874f0e12 0x2e000802d001e 0x401680b503a5) (w 0x1d3c0068708802b 0x3600080150e7e 0x74c00680170e85 0xb400780070016))))))) (q (q (q (q (w 0x260048004800f 0x19fc3c28307007d 0x1c3c3cd88af1082 0x252c008875b0f22) (w 0x1c5b7800903a6 0x48a004c4d1005a 0xf1c227400b80c2 0x105406089b51236)) (q (w 0x3124340802b0016 0xb40d9827b05e6 0x18c04b400b8002 0x22bc31685d310a6) (w 0x10543ad87910e1e 0x252c05a8c4908ba 0x2dbc004800b03a6 0x4002802d000e))) (q (q (w 0x16845e389228013 0x347408186a50006 0x6f43ac8ca11892 0x2439f874f0e86) (w 0xb40038b6f09a2 0x7450c40098002 0x4012833f0036 0xa420a400b800a)) (q (w 0x38c06f400d88ba 0x1e443c7879b082a 0x2c006c00d0eb6 0x2e016800716de) (w 0x3041e882fb108d 0x55c0868012801f 0x11743c28853054a 0x1e4c3cd80c301be)))) (q (q (q (w 0x643ad87910e1e 0x1424005800f1442 0xb4003800916de 0x1e6a002c001000a) (w 0xb4006400b96e2 0x1c6c38580be801b 0x406480cf0282 0x3c005870e801f)) (q (w 0x2743c2800d1442 0x245b780050986 0x16000802d000e 0x12cc28680a301bd) (w 0x1e443cd88af082a 0x74c4a580110eb6 0x160168007000a 0x43a7873f0005))) (w 0x1d0c3a881ab0e86 0x1c5b78009000a 0x178be1005a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h24 h32 h48 h55 h59 h61 h62 h76 h95 h96 h97 h112 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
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
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4160,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1256,(R u98 Z2158 98),Z3505⟩,⟨(R Z352 u87 87),Z1453,(R u62 (R u48 Z2343 48) 62),Z3758⟩,⟨Z621,Z1799,Z2692,(R (R Z3914 u8 8) u56 56)⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),(R Z1982 u55 55),Z3071,Z4012⟩⟩,⟨⟨(R u1 Z102 1),(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3589⟩,⟨(R u1 Z423 1),(R u62 Z1507 62),(R u63 Z2399 63),Z3800⟩,⟨Z650,(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),(R (R Z3936 u56 56) u76 76)⟩,⟨(R u82 Z907 82),Z2043,(R u62 Z3195 62),Z4054⟩⟩,⟨⟨(R u1 Z207 1),Z1344,(R u48 Z2241 48),Z3639⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2525,Z3858⟩,⟨Z701,Z1893,(R (R Z2911 u88 88) u128 128),Z3962⟩,⟨(R u82 Z1010 82),Z2088,Z3333,Z4103⟩⟩,⟨⟨Z300,(R Z1391 u123 123),Z2307,Z3703⟩,⟨Z550,Z1765,Z2624,Z3885⟩,⟨(R u95 Z758 95),(R u98 Z1936 98),(R Z2963 u125 125),Z3986⟩,⟨(R u82 Z1109 82),(R Z2116 u97 97),Z3452,Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1268,Z2170,Z3543⟩,⟨Z401,(R (R Z1470 u31 31) u61 61),Z2364,Z3763⟩,⟨Z631,(R u34 Z1810 34),Z2700,(R Z3919 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1997,(R (R Z3092 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1305 18),(R (R Z2222 u111 111) u123 123),Z3596⟩,⟨(R u65 Z441 65),Z1532,(R u48 Z2448 48),Z3809⟩,⟨Z654,Z1854,(R (R Z2776 u22 22) u56 56),Z3942⟩,⟨(R u23 Z934 23),Z2056,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1364 u31 31) u59 59),Z2252,Z3651⟩,⟨Z518,(R u34 Z1726 34),(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z719,(R Z1900 u97 97),Z2932,Z3969⟩,⟨(R u23 Z1037 23),Z2094,Z3341,Z4109⟩⟩,⟨⟨(R u23 Z317 23),(R u32 Z1400 32),(R Z2324 u111 111),Z3718⟩,⟨Z556,Z1778,(R (R Z2646 u119 119) u123 123),(R Z3897 u8 8)⟩,⟨(R Z772 u111 111),(R u98 Z1943 98),Z2968,Z3995⟩,⟨(R u24 (R u23 Z1130 23) 24),(R u34 Z2125 34),Z3463,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1280,Z2185,Z3561⟩,⟨(R Z405 u88 88),(R u95 Z1484 95),(R (R Z2381 u112 112) u126 126),Z3774⟩,⟨Z637,(R u34 Z1815 34),(R (R Z2724 u55 55) u61 61),(R Z3924 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2009 u111 111) u119 119),Z3111,Z4042⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1323 82),(R u48 Z2228 48),Z3616⟩,⟨(R u65 Z449 65),(R u127 (R u95 Z1595 95) 127),(R (R u48 Z2458 48) u64 64),Z3830⟩,⟨Z663,Z1877,Z2795,Z3949⟩,⟨Z952,Z2065,Z3318,Z4079⟩⟩,⟨⟨(R u65 Z237 65),Z1369,Z2276,Z3670⟩,⟨Z525,(R u98 Z1739 98),Z2594,Z3874⟩,⟨Z724,(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z3975⟩,⟨Z1057,Z2102,Z3428,Z4114⟩⟩,⟨⟨Z328,(R u32 Z1407 32),Z2329,Z3726⟩,⟨(R Z560 u76 76),Z1782,(R (R Z2673 u20 20) u56 56),(R Z3902 u8 8)⟩,⟨(R u32 Z783 32),(R u98 Z1950 98),(R u62 Z2977 62),Z4003⟩,⟨Z1235,(R u34 Z2135 34),Z3488,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1286,(R Z2196 u59 59),Z3577⟩,⟨(R u1 Z414 1),Z1500,(R u63 (R u48 Z2392 48) 63),Z3792⟩,⟨Z645,(R u98 Z1829 98),Z2736,(R Z3930 u76 76)⟩,⟨(R u82 Z901 82),(R u48 Z2016 48),(R (R Z3120 u123 123) u128 128),Z4047⟩⟩,⟨⟨Z194,(R u82 Z1332 82),Z2233,Z3632⟩,⟨(R Z484 u2 2),(R u32 (R u24 Z1620 24) 32),Z2499,Z3841⟩,⟨Z671,Z1886,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3957 u56 56)⟩,⟨(R Z966 u87 87),Z2077,Z3324,Z4093⟩⟩,⟨⟨Z275,Z1375,(R Z2297 u61 61),Z3688⟩,⟨Z531,Z1752,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R Z749 u31 31),(R u34 Z1918 34),Z2958,Z3979⟩,⟨(R Z1070 u87 87),(R Z2111 u97 97),Z3439,(R Z4120 u56 56)⟩⟩,⟨⟨Z335,Z1429,(R u48 Z2333 48),Z3738⟩,⟨Z588,Z1792,Z2681,(R Z3908 u8 8)⟩,⟨(R u48 Z790 48),Z1962,Z2995,Z4008⟩,⟨Z1247,(R u98 Z2151 98),Z3495,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4162 u56 56),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1259,(R u98 Z2160 98),Z3517⟩,⟨Z383,Z1455,(R u48 Z2344 48),Z3759⟩,⟨Z622,(R u34 Z1800 34),(R Z2696 u114 114),(R Z3915 u8 8)⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R Z1983 u55 55),Z3085,Z4013⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1299 18),(R Z2218 u111 111),Z3591⟩,⟨(R u1 Z424 1),(R u62 Z1510 62),(R u63 Z2401 63),Z3801⟩,⟨Z651,(R u98 Z1840 98),(R (R Z2752 u119 119) u125 125),(R Z3937 u76 76)⟩,⟨(R u82 Z910 82),Z2044,(R u62 Z3196 62),Z4055⟩⟩,⟨⟨(R u1 Z211 1),Z1349,(R u48 Z2242 48),Z3641⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),(R (R Z2537 u97 97) u114 114),Z3860⟩,⟨Z713,Z1894,Z2912,Z3964⟩,⟨(R u82 Z1011 82),Z2089,Z3335,Z4104⟩⟩,⟨⟨(R u23 Z314 23),Z1394,Z2311,Z3704⟩,⟨Z551,Z1768,(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨(R u95 Z762 95),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3991⟩,⟨(R u82 Z1119 82),Z2117,Z3456,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1271,Z2172,Z3553⟩,⟨(R Z402 u88 88),(R (R Z1471 u31 31) u61 61),(R (R Z2376 u112 112) u126 126),Z3764⟩,⟨Z632,(R u34 Z1811 34),Z2706,(R Z3920 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2005 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1306 18),Z2223,Z3613⟩,⟨(R u65 Z443 65),Z1534,(R u48 Z2450 48),Z3813⟩,⟨Z657,Z1866,Z2782,Z3944⟩,⟨(R u23 Z935 23),(R Z2059 u112 112),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4061 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1366 u31 31) u59 59),Z2257,Z3661⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z720,(R Z1901 u97 97),(R (R Z2933 u59 59) u61 61),Z3970⟩,⟨(R u23 Z1038 23),Z2096,Z3412,(R Z4110 u56 56)⟩⟩,⟨⟨Z318,(R u32 Z1401 32),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z557,Z1779,Z2647,(R Z3898 u8 8)⟩,⟨Z777,(R u98 Z1944 98),Z2969,Z3996⟩,⟨(R u24 (R u23 Z1132 23) 24),(R u34 Z2131 34),Z3464,Z4141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1282,(R Z2191 u59 59),Z3572⟩,⟨Z406,(R u95 Z1485 95),(R u63 (R u48 Z2385 48) 63),Z3784⟩,⟨Z638,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2010 u111 111) u119 119),Z3117,Z4044⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1325 82),(R u48 Z2229 48),Z3618⟩,⟨(R u65 Z450 65),(R u127 (R u95 Z1598 95) 127),(R (R u48 Z2459 48) u64 64),Z3833⟩,⟨Z664,Z1880,(R (R Z2804 u114 114) u126 126),Z3950⟩,⟨Z953,Z2067,Z3319,Z4081⟩⟩,⟨⟨(R u65 Z238 65),Z1370,Z2281,Z3680⟩,⟨Z528,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2598,Z3875⟩,⟨Z735,(R u34 Z1910 34),Z2946,Z3976⟩,⟨Z1058,Z2103,Z3432,Z4116⟩⟩,⟨⟨Z330,(R u32 Z1413 32),(R u48 Z2330 48),Z3733⟩,⟨(R Z561 u76 76),Z1789,Z2678,(R Z3904 u8 8)⟩,⟨(R u48 Z784 48),Z1955,(R u62 Z2978 62),Z4005⟩,⟨Z1236,(R u34 Z2137 34),Z3489,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1288,Z2198,Z3578⟩,⟨(R u1 Z417 1),(R u32 Z1501 32),(R u63 Z2394 63),Z3793⟩,⟨Z646,(R u98 Z1836 98),Z2745,(R Z3932 u76 76)⟩,⟨(R u82 Z902 82),(R (R Z2034 u8 8) u56 56),(R Z3121 u123 123),Z4048⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1334 82),(R u48 Z2235 48),Z3633⟩,⟨Z492,(R u32 (R u24 Z1623 24) 32),Z2511,Z3848⟩,⟨Z690,Z1887,(R (R Z2908 u88 88) u119 119),Z3958⟩,⟨(R u82 Z998 82),Z2080,Z3325,(R Z4095 u56 56)⟩⟩,⟨⟨Z276,(R u95 Z1379 95),(R Z2299 u61 61),Z3691⟩,⟨Z532,Z1754,(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨(R Z750 u31 31),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨(R Z1072 u87 87),(R Z2112 u97 97),Z3441,Z4121⟩⟩,⟨⟨Z341,(R (R Z1441 u76 76) u96 96),(R u62 Z2339 62),Z3739⟩,⟨Z590,(R Z1794 u97 97),Z2682,(R Z3910 u8 8)⟩,⟨(R u48 (R u32 Z793 32) 48),Z1965,Z3001,(R Z4009 u56 56)⟩,⟨Z1248,(R u98 Z2152 98),Z3496,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4163 u56 56),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1260,(R u98 Z2161 98),Z3524⟩,⟨Z394,Z1464,(R u62 (R u48 Z2345 48) 62),Z3760⟩,⟨Z628,(R u34 Z1801 34),(R Z2697 u114 114),(R Z3916 u8 8)⟩,⟨Z830,(R Z1984 u55 55),Z3087,Z4014⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),Z3594⟩,⟨(R u1 Z426 1),(R u62 (R u32 Z1513 32) 62),(R u63 Z2402 63),Z3803⟩,⟨Z652,(R u98 Z1841 98),Z2753,(R Z3938 u76 76)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2047,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4057⟩⟩,⟨⟨(R u1 Z212 1),Z1355,Z2243,Z3642⟩,⟨Z515,(R u34 (R u1 Z1669 1) 34),(R (R Z2538 u97 97) u114 114),Z3861⟩,⟨Z717,Z1898,Z2921,Z3965⟩,⟨(R u82 Z1012 82),Z2091,Z3337,Z4106⟩⟩,⟨⟨Z315,(R u32 Z1395 32),Z2320,Z3706⟩,⟨Z554,Z1769,(R (R Z2642 u119 119) u123 123),(R (R Z3895 u8 8) u76 76)⟩,⟨(R u95 Z764 95),(R u98 Z1938 98),Z2965,Z3993⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),Z3460,(R Z4129 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1274,Z2174,Z3559⟩,⟨(R Z403 u88 88),(R (R Z1473 u31 31) u61 61),(R (R Z2378 u112 112) u126 126),Z3765⟩,⟨Z633,(R u34 Z1812 34),(R (R Z2721 u55 55) u61 61),(R Z3921 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2006 u111 111),(R (R Z3094 u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1316 82),(R u48 Z2224 48),Z3614⟩,⟨(R u65 Z446 65),(R (R Z1548 u96 96) u126 126),(R u48 Z2453 48),Z3816⟩,⟨Z659,Z1867,Z2783,Z3945⟩,⟨(R u23 Z936 23),(R Z2063 u112 112),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4062⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),(R (R Z2271 u76 76) u112 112),Z3665⟩,⟨Z522,(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z721,(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61),Z3971⟩,⟨(R u23 Z1039 23),Z2097,Z3417,Z4111⟩⟩,⟨⟨(R u23 Z319 23),Z1404,(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨Z558,Z1780,Z2655,(R Z3899 u8 8)⟩,⟨Z778,(R u98 Z1948 98),(R u62 Z2971 62),Z3997⟩,⟨(R u24 (R u23 Z1135 23) 24),(R u34 Z2132 34),Z3465,Z4143⟩⟩⟩,⟨⟨⟨Z88,Z1283,(R Z2193 u59 59),Z3574⟩,⟨(R u1 Z408 1),(R u95 Z1487 95),(R u63 (R u48 Z2388 48) 63),Z3787⟩,⟨Z640,(R u98 Z1827 98),Z2732,(R Z3928 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,(R (R Z3118 u123 123) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),(R u48 Z2230 48),Z3619⟩,⟨(R u65 Z452 65),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u48 Z2460 48) u64 64),Z3835⟩,⟨Z665,Z1881,(R (R Z2805 u114 114) u126 126),Z3951⟩,⟨Z963,Z2070,Z3321,Z4083⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1372 95),Z2283,Z3684⟩,⟨Z529,Z1746,Z2610,Z3879⟩,⟨(R Z747 u31 31),(R u34 Z1916 34),Z2947,(R Z3977 u56 56)⟩,⟨Z1059,Z2106,Z3434,Z4118⟩⟩,⟨⟨Z331,(R Z1418 u20 20),(R u48 Z2331 48),Z3735⟩,⟨(R Z562 u76 76),Z1790,Z2679,(R Z3906 u8 8)⟩,⟨(R u48 (R u32 Z787 32) 48),Z1958,Z2989,Z4006⟩,⟨Z1239,(R u98 Z2145 98),Z3491,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1290 18),Z2200,Z3579⟩,⟨(R u1 Z420 1),(R u32 Z1503 32),(R u63 Z2396 63),Z3794⟩,⟨Z647,(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),(R Z3934 u76 76)⟩,⟨(R u82 Z903 82),Z2040,(R (R Z3122 u123 123) u128 128),Z4051⟩⟩,⟨⟨(R u1 Z205 1),Z1341,(R u48 Z2236 48),Z3635⟩,⟨Z504,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2512,Z3849⟩,⟨Z694,Z1888,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3959⟩,⟨(R u82 Z999 82),Z2083,Z3327,Z4097⟩⟩,⟨⟨Z287,Z1381,(R Z2300 u61 61),Z3692⟩,⟨Z533,Z1763,(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨(R u95 Z753 95),(R u34 Z1924 34),(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨(R u82 Z1107 82),(R Z2114 u97 97),Z3445,Z4122⟩⟩,⟨⟨Z344,Z1447,(R u62 (R u48 Z2341 48) 62),Z3741⟩,⟨Z618,(R Z1795 u97 97),Z2690,(R Z3912 u8 8)⟩,⟨(R u48 (R u32 Z796 32) 48),Z1971,(R (R Z3016 u114 114) u126 126),(R Z4010 u56 56)⟩,⟨Z1251,(R u98 Z2154 98),Z3498,(R Z4158 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4165,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1265,(R u98 Z2163 98),Z3540⟩,⟨(R Z400 u88 88),(R (R Z1469 u31 31) u61 61),Z2362,Z3762⟩,⟨Z630,(R u34 Z1802 34),(R Z2699 u114 114),(R Z3918 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1985,Z3091,Z4034⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3595⟩,⟨(R u65 Z440 65),(R u62 (R u32 Z1516 32) 62),(R u48 Z2446 48),Z3806⟩,⟨Z653,Z1852,(R u62 Z2761 62),Z3940⟩,⟨Z917,Z2053,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4059⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1363 u31 31) u59 59),Z2247,Z3644⟩,⟨Z517,(R u34 Z1719 34),(R (R Z2539 u97 97) u114 114),Z3863⟩,⟨Z718,(R Z1899 u97 97),Z2922,Z3967⟩,⟨Z1023,Z2093,Z3339,Z4108⟩⟩,⟨⟨(R u23 Z316 23),Z1398,(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨Z555,Z1777,(R (R Z2645 u119 119) u123 123),(R Z3896 u8 8)⟩,⟨(R u95 Z767 95),(R u98 Z1942 98),(R u62 Z2966 62),Z3994⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),Z3462,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1277,Z2179,Z3560⟩,⟨(R Z404 u88 88),(R u95 Z1474 95),(R (R Z2379 u112 112) u126 126),Z3773⟩,⟨Z634,(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),(R Z3923 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2008 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1319 82),Z2226,Z3615⟩,⟨(R u65 Z447 65),(R u127 (R u95 Z1592 95) 127),(R (R u48 Z2456 48) u64 64),Z3823⟩,⟨Z660,Z1875,Z2789,Z3947⟩,⟨(R Z941 u20 20),Z2064,Z3317,Z4063⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1368 95),(R (R Z2275 u76 76) u112 112),Z3668⟩,⟨Z524,(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z722,Z1905,(R (R Z2935 u59 59) u61 61),Z3973⟩,⟨(R Z1048 u22 22),Z2100,Z3424,Z4112⟩⟩,⟨⟨(R u23 Z320 23),(R u32 Z1406 32),(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨(R Z559 u76 76),Z1781,(R (R Z2670 u20 20) u56 56),(R Z3901 u8 8)⟩,⟨(R u48 Z781 48),(R u98 Z1949 98),(R u62 Z2972 62),Z3998⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2134 34),Z3467,(R Z4145 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1285,(R Z2195 u59 59),Z3575⟩,⟨(R u1 Z411 1),(R Z1498 u125 125),(R u63 (R u48 Z2390 48) 63),Z3789⟩,⟨Z643,(R u98 Z1828 98),Z2733,(R Z3929 u76 76)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u48 Z2013 48),(R (R Z3119 u123 123) u128 128),(R Z4046 u56 56)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1331 82),Z2231,Z3620⟩,⟨Z455,(R u32 (R u24 Z1617 24) 32),Z2488,Z3837⟩,⟨Z670,Z1882,(R (R Z2906 u119 119) u128 128),Z3956⟩,⟨(R Z964 u87 87),Z2076,Z3323,Z4091⟩⟩,⟨⟨Z244,(R u95 Z1373 95),Z2294,Z3686⟩,⟨Z530,Z1751,(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R Z748 u31 31),(R u34 Z1917 34),Z2948,Z3978⟩,⟨Z1069,Z2109,Z3437,Z4119⟩⟩,⟨⟨Z333,Z1424,(R u62 (R u48 Z2332 48) 62),Z3737⟩,⟨(R Z563 u76 76),Z1791,Z2680,(R Z3907 u8 8)⟩,⟨(R u32 Z789 32),Z1959,Z2994,Z4007⟩,⟨Z1242,(R u98 Z2148 98),Z3493,(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1293 18),Z2211,Z3582⟩,⟨(R u1 Z421 1),(R u62 (R u32 Z1504 32) 62),(R u63 Z2398 63),Z3799⟩,⟨Z648,(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),(R Z3935 u76 76)⟩,⟨(R u82 Z906 82),Z2041,(R u62 Z3194 62),Z4053⟩⟩,⟨⟨(R u1 Z206 1),Z1343,(R u48 Z2240 48),Z3637⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 (R u1 Z1663 1) 34),Z2513,Z3854⟩,⟨Z695,Z1892,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3961⟩,⟨(R u82 Z1000 82),Z2086,Z3328,Z4099⟩⟩,⟨⟨Z288,(R u95 Z1384 95),(R Z2302 u61 61),Z3697⟩,⟨Z536,Z1764,Z2623,Z3884⟩,⟨(R u95 Z756 95),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R u82 Z1108 82),(R Z2115 u97 97),Z3447,Z4125⟩⟩,⟨⟨(R Z347 u87 87),Z1452,(R u48 Z2342 48),Z3756⟩,⟨Z620,(R Z1796 u97 97),Z2691,(R Z3913 u8 8)⟩,⟨Z805,(R Z1979 u55 55),(R (R Z3017 u114 114) u126 126),Z4011⟩,⟨Z1254,(R u98 Z2157 98),Z3500,Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
