import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2088249 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879702673) (lf 66526963769369) (lf 113259361976336)) (node (lf 44531361882121) (lf 270248416591036442) (lf 61029808136231) (lf 128655746220096)) (node (lf 119309428007049) (lf 127008023044231) (lf 134706483585203) (lf 119309428007049)) (node (lf 56628540203047) (lf 53331750412305) (lf 1056887) (lf 56628540203047))) (node (node (lf 13356032135) (lf 133053122240658) (lf 8265118743802991411352) (lf 128653061865496)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 16712016103) (lf 136353804124246)) (node (lf 1286173) (lf 15638143177) (lf 138555110105300) (lf 1286173)) (node (lf 1400875) (lf 1728595) (lf 3244301) (lf 1400875))) (node (node (lf 13624270987) (lf 100617327796375) (lf 1135030266232471756) (lf 105564793733166)) (node (lf 85772108734610) (lf 1135012671898730652) (lf 129207784521898) (lf 138553901154406)) (node (lf 4362346525) (lf 6241787981) (lf 4722911483303528431672) (lf 4362346525)) (node (lf 1548459) (lf 14832836821) (lf 3195205) (lf 1548459))) (node (node (lf 3154255887) (lf 66524816023593) (lf 15101304993) (lf 138550679928886)) (node (lf 819738705199775878) (lf 1679561) (lf 7449927759) (lf 819738705199775878)) (node (lf 88521223381137) (lf 495439944778072078) (lf 2072701) (lf 88521223381137)) (node (lf 495421800352890894) (lf 14430134471) (lf 3342697) (lf 495421800352890894)))) (node (node (node (lf 1204363) (lf 12953460881) (lf 123709622509769) (lf 128652524994576)) (node (lf 88520417992841) (lf 549471593488007194) (lf 4353927053985891008550) (lf 1687630)) (node (lf 7969822186296669536392) (lf 5436416071) (lf 134156727763122) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 114912858316945) (lf 974959) (lf 127005338427527))) (node (node (lf 40133852274697) (lf 4094107701) (lf 53332555767837) (lf 102265050841116)) (node (lf 12013707411) (lf 68723839311901) (lf 136355080093896) (lf 1917034)) (node (lf 103914654638235) (lf 58829174317131) (lf 8121147447) (lf 103914654638235)) (node (lf 1342130966160039946) (lf 117661972979858) (lf 3195173) (lf 1342130966160039946))) (node (node (lf 7453250302387237781643) (lf 100617260679318) (lf 1135028616360984732) (lf 136351119769646)) (node (lf 3691192343) (lf 576496490458316832) (lf 16980484331) (lf 136355683172466)) (node (lf 6509830169) (lf 14832738507) (lf 136904835801273) (lf 6509830169)) (node (lf 1450125) (lf 14832803989) (lf 3342661) (lf 1450125))) (node (node (lf 96216999387275) (lf 94300641436780481642561560) (lf 1013430876934635680) (lf 1523770)) (node (lf 3246771085906328846344) (lf 1630279) (lf 15906513073) (lf 3246771085906328846344)) (node (lf 123705863938193) (lf 114912858300559) (lf 4722929499901061333084) (lf 123705863938193)) (node (lf 96768768688270) (lf 1777753) (lf 3277173) (lf 96768768688270)))) (node (node (node (lf 9597689991) (lf 63225610002451) (lf 136903762043033) (lf 100065759117336)) (node (lf 114909770817677) (lf 102816351084699) (lf 127008828350631) (lf 133054732320846)) (node (lf 3959660571) (lf 7047094345) (lf 13724918087124272185396) (lf 3959660571)) (node (lf 126455515504774) (lf 14027448465) (lf 8658067521) (lf 126455515504774))) (node (node (lf 109960827576454) (lf 252231819058266134) (lf 12839492372788570325020) (lf 1277980)) (node (lf 14161207443) (lf 139101174472891) (lf 4501501009324950700074) (lf 126458870415456)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 7986798679) (lf 8117288054694580748428)) (node (lf 12550758539) (lf 5973385299) (lf 3326245) (lf 12550758539))) (node (node (lf 86321394720907) (lf 35737953558569) (lf 15034138830) (lf 113261912113206)) (node (lf 5838921751) (lf 106115557105825) (lf 15906726093) (lf 5838921751)) (node (lf 18143888220177) (lf 15906513101) (lf 136904768684216) (lf 18143888220177)) (node (lf 1941645) (lf 65426915254343) (lf 3211609) (lf 1941645))) (node (node (lf 113811198713999) (lf 136902151184537) (lf 194621209395299) (lf 133053390143546)) (node (lf 101715631349911) (lf 56630687948871) (lf 15839396016) (lf 101715631349911)) (node (lf 123708011454617) (lf 13893198023) (lf 4722929496601989447740) (lf 123708011454617)) (node (lf 35737416622121) (lf 66526963769431) (lf 3187075) (lf 35737416622121)))) (node (node (node (lf 11208351879) (lf 133602945163411) (lf 136904298930377) (lf 117657945423896)) (node (lf 7674566190327676371080) (lf 102816283967642) (lf 127008761233574) (lf 123159664394326)) (node (lf 85772310036618) (lf 15638012103) (lf 139104664576213) (lf 85772310036618)) (node (lf 2751782921) (lf 123709085524113) (lf 3162371) (lf 2751782921))) (node (node (lf 11476770955) (lf 531454995955236886) (lf 123709890863261) (lf 133051376877596)) (node (lf 15944596496403) (lf 12953559197) (lf 129207851638955) (lf 138553498501216)) (node (lf 8117414157133615890572) (lf 128656552321162) (lf 66528440164409) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 14564368595) (lf 3211577) (lf 129205167055019))) (node (node (lf 10537279629) (lf 66524279136281) (lf 576514084792041504) (lf 126456051843126)) (node (lf 118207768879239) (lf 106115489988768) (lf 16980484301) (lf 118207768879239)) (node (lf 53328528777233) (lf 8707854109071898132620) (lf 8389615675) (lf 53328528777233)) (node (lf 61026184060967) (lf 531472590289027094) (lf 3162467) (lf 61026184060967))) (node (node (lf 927837190414786698) (lf 136352328261784) (lf 16242262243) (lf 117660629778496)) (node (lf 119307280490633) (lf 12027736550504451858438) (lf 67627817787443) (lf 119307280490633)) (node (lf 1008911880453062800) (lf 1712209) (lf 139104597278908) (lf 1008911880453062800)) (node (lf 11879702673) (lf 66526963769429) (lf 95667175669776) (lf 11879702673))))) (node (node (node (node (lf 141838208024582) (lf 12953460881) (lf 103972048106303450790821912) (lf 1179664)) (node (lf 2951623176328392572936) (lf 549472143847866410) (lf 4353927054535982596166) (lf 136352327729216)) (node (lf 6789122479188201341064) (lf 963883583378350214) (lf 133605898215603) (lf 6789122479188201341064)) (node (lf 56628540137479) (lf 53331750395921) (lf 1056879) (lf 56628540137479))) (node (node (lf 7305658333200028598407) (lf 133053390676114) (lf 9150593986187708924056) (lf 136349643374616)) (node (lf 5570453523) (lf 68723570860061) (lf 15638257865) (lf 138552827412566)) (node (lf 3394345040695296950284) (lf 14564270217) (lf 8121147507) (lf 3394345040695296950284)) (node (lf 32438747488267) (lf 47834460741651) (lf 3293453) (lf 32438747488267))) (node (node (lf 11476885643) (lf 101167352135846) (lf 1008927826794610844) (lf 113261375242286)) (node (lf 116558434312338) (lf 1581121) (lf 1941613) (lf 133056611369066)) (node (lf 6509830173) (lf 7315529805) (lf 4722911483302723125304) (lf 6509830173)) (node (lf 1400973) (lf 16443449557) (lf 3227973) (lf 1400973))) (node (node (lf 5301739535) (lf 66524816023577) (lf 15101272273) (lf 105565599039546)) (node (lf 963853893275631750) (lf 1745097) (lf 7449927727) (lf 963853893275631750)) (node (lf 106113677893785) (lf 495439944778039310) (lf 68727732084797) (lf 106113677893785)) (node (lf 97318524510351) (lf 14430134423) (lf 3309933) (lf 97318524510351)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 136904298930391) (lf 136349106503696)) (node (lf 97316511015049) (lf 103916399648939) (lf 128108608643271) (lf 123159127523406)) (node (lf 7969822190145161576584) (lf 5973286983) (lf 133605831098546) (lf 7969822190145161576584)) (node (lf 127005875298439) (lf 14027448521) (lf 70376932425838) (lf 127005875298439))) (node (node (lf 9740205152083657170950) (lf 7852204085) (lf 68725987057741) (lf 105563585773596)) (node (lf 14161191059) (lf 11658900734477227950108) (lf 1925227) (lf 1982578)) (node (lf 121506840682651) (lf 58829174300683) (lf 7986896999) (lf 121506840682651)) (node (lf 12550791339) (lf 133055135768722) (lf 3227941) (lf 12550791339))) (node (node (lf 15944059559947) (lf 1515577) (lf 1843415) (lf 138550143057966)) (node (lf 5838675991) (lf 576496490458251296) (lf 15906726093) (lf 138554706460786)) (node (lf 4362346513) (lf 15906480331) (lf 136905574121688) (lf 4362346513)) (node (lf 1941681) (lf 16443416725) (lf 3162439) (lf 1941681))) (node (node (lf 113809185431691) (lf 106115288719513) (lf 1859683) (lf 123157785346106)) (node (lf 3246879176145877778452) (lf 47834058006599) (lf 15638077617) (lf 3246879176145877778452)) (node (lf 123708011454621) (lf 14027448519) (lf 4722929499901061333052) (lf 123708011454621)) (node (lf 96768768655502) (lf 53332287348821) (lf 3309941) (lf 96768768655502)))) (node (node (node (lf 11208302727) (lf 11289920815357093109778) (lf 136904298930389) (lf 102264782405656)) (node (lf 97317584773257) (lf 103366643826858) (lf 127558852821190) (lf 136353267253326)) (node (lf 3959644171) (lf 7047159881) (lf 13724936101522781667380) (lf 3959644171)) (node (lf 126456052375686) (lf 15101206733) (lf 8658034785) (lf 126456052375686))) (node (node (lf 109961364447366) (lf 531455546046693414) (lf 139103322218709) (lf 123155772080156)) (node (lf 12013756563) (lf 12685107357) (lf 130307900334283) (lf 128657893703776)) (node (lf 8117414157133615939732) (lf 129206375243915) (lf 7986798647) (lf 8117414157133615939732)) (node (lf 15772115115) (lf 6241820755) (lf 3244331) (lf 15772115115))) (node (node (lf 9731940491) (lf 35737953558553) (lf 1843297) (lf 117659958689846)) (node (lf 100615582834835) (lf 106115288670369) (lf 16980484301) (lf 100615582834835)) (node (lf 35736342732825) (lf 15906611405) (lf 1121530463204868280) (lf 35736342732825)) (node (lf 1062952877965000844) (lf 531473140380483654) (lf 3277145) (lf 1062952877965000844))) (node (node (lf 113811198697611) (lf 105565532897432) (lf 133606435250403) (lf 136351925076026)) (node (lf 119307817394327) (lf 47834057990151) (lf 15570960560) (lf 119307817394327)) (node (lf 123708011454609) (lf 13893197967) (lf 139104664527069) (lf 123708011454609)) (node (lf 35737416622097) (lf 53332287348761) (lf 3219847) (lf 35737416622097)))) (node (node (node (lf 13355835527) (lf 133603213598867) (lf 123709622395033) (lf 1245208)) (node (lf 7674638247921714299016) (lf 1548349) (lf 1908841) (lf 126458199326806)) (node (lf 102265051635858) (lf 14564335817) (lf 139104933028053) (lf 102265051635858)) (node (lf 3825606697) (lf 14027399313) (lf 3285391) (lf 3825606697))) (node (node (lf 13624254603) (lf 101717107957927) (lf 139103322218653) (lf 136349911810076)) (node (lf 46731190542357) (lf 16980123837) (lf 129758144512202) (lf 128658296356966)) (node (lf 1318945) (lf 128656686538890) (lf 66528305946681) (lf 1318945)) (node (lf 129204361715851) (lf 14832804051) (lf 3277117) (lf 129204361715851))) (node (node (lf 112710479126669) (lf 35737953542169) (lf 576514084523606048) (lf 128655075131446)) (node (lf 118209782161559) (lf 106115221553312) (lf 7449960551) (lf 118209782161559)) (node (lf 53330676293661) (lf 1695823) (lf 8255332459) (lf 53330676293661)) (node (lf 495422350444281894) (lf 14564384979) (lf 3309923) (lf 495422350444281894))) (node (node (lf 927837190414786694) (lf 1531963) (lf 1892455) (lf 1572928)) (node (lf 119309428007061) (lf 127007486189767) (lf 64329148424243) (lf 119309428007061)) (node (lf 1008911880453030032) (lf 53331750412365) (lf 139104060407996) (lf 1008911880453030032)) (node (lf 1450159) (lf 53332287332377) (lf 100065222246416) (lf 1450159))))) (node (node (node (node (lf 1138823) (lf 1581233) (lf 136903762043093) (lf 123154966773776)) (node (lf 2951695242168969052172) (lf 549472143847866394) (lf 4353927054535982596134) (lf 138551351017536)) (node (lf 7969714099905612644488) (lf 1035941177416278150) (lf 134156727894226) (lf 7969714099905612644488)) (node (lf 100617059360903) (lf 53331750363153) (lf 1007735) (lf 100617059360903))) (node (node (lf 13745036271623) (lf 4094074931) (lf 1810525) (lf 138548666662936)) (node (lf 10134659219) (lf 35738221977629) (lf 136904835915977) (lf 1835104)) (node (lf 3394471143134332141580) (lf 15638012041) (lf 8121147495) (lf 3394471143134332141580)) (node (lf 58827831894059) (lf 133605092925651) (lf 3326221) (lf 58827831894059))) (node (node (lf 13624369291) (lf 101167352135830) (lf 1135030266232471708) (lf 1425454)) (node (lf 116558702747794) (lf 35738222010417) (lf 200118431989836) (lf 136355146301546)) (node (lf 2214797329) (lf 6241755149) (lf 136905641238745) (lf 2214797329)) (node (lf 1941675) (lf 14564368533) (lf 3260741) (lf 1941675))) (node (node (lf 43433863553039) (lf 66524279021593) (lf 15101272225) (lf 113262180548666)) (node (lf 963870385950048390) (lf 1745101) (lf 7449731119) (lf 963870385950048390)) (node (lf 123705863938201) (lf 495439394686681102) (lf 68727731888189) (lf 123705863938201)) (node (lf 96218744414351) (lf 14430036119) (lf 3285391) (lf 96218744414351)))) (node (node (node (lf 2617319431) (lf 32439284441139) (lf 136903762043081) (lf 138548129792016)) (node (lf 114908697059465) (lf 103916399648923) (lf 128108608643239) (lf 126457662455886)) (node (lf 7969822190145161560200) (lf 7047028807) (lf 2007157) (lf 7969822190145161560200)) (node (lf 100067236438150) (lf 114912858284177) (lf 8658067577) (lf 100067236438150))) (node (node (lf 84122371432583) (lf 1499191) (lf 53332555702301) (lf 113260167282716)) (node (lf 10403111059) (lf 12953559227) (lf 58830516477995) (lf 2031736)) (node (lf 121508719763613) (lf 1486246156249423882) (lf 7986896983) (lf 121508719763613)) (node (lf 11745452171) (lf 133055269986450) (lf 3260709) (lf 11745452171))) (node (node (lf 1207006482650996746) (lf 35737953558581) (lf 1843407) (lf 102266795671606)) (node (lf 47832447000599) (lf 576496490189815840) (lf 1941739) (lf 138555109113976)) (node (lf 6509830161) (lf 13758980237) (lf 136905574121656) (lf 6509830161)) (node (lf 1548429) (lf 9003002018649834406036) (lf 3293511) (lf 1548429))) (node (node (lf 96216999387271) (lf 136902151184567) (lf 63229100089443) (lf 126456320278586)) (node (lf 3246879176145877778440) (lf 56630151028807) (lf 15839592656) (lf 3246879176145877778440)) (node (lf 106113677861009) (lf 114912858267791) (lf 4722929499901061201980) (lf 106113677861009)) (node (lf 96218677297294) (lf 66526426882133) (lf 3342709) (lf 96218677297294)))) (node (node (node (lf 13355786375) (lf 102816619585683) (lf 123709622493337) (lf 105563317338136)) (node (lf 114909770817673) (lf 103366643826842) (lf 127558852821158) (lf 138552290541646)) (node (lf 102814874558611) (lf 5973286921) (lf 139104933028083) (lf 102814874558611)) (node (lf 3288670247) (lf 14027432081) (lf 8658034753) (lf 3288670247))) (node (node (lf 1138699) (lf 531455546046693398) (lf 123709890928797) (lf 126454307012636)) (node (lf 14161240211) (lf 16980091067) (lf 130307900334251) (lf 133055940280416)) (node (lf 8117414157133615939724) (lf 129206509461643) (lf 7986667575) (lf 8117414157133615939724)) (node (lf 15771984011) (lf 6241853525) (lf 3162419) (lf 15771984011))) (node (node (lf 10537246859) (lf 66524816023607) (lf 576514084792107088) (lf 1490998)) (node (lf 118207768879251) (lf 106115490054320) (lf 2072813) (lf 118207768879251)) (node (lf 53328528777241) (lf 14832738445) (lf 8389615731) (lf 53328528777241)) (node (lf 1433647) (lf 531473140380483606) (lf 3244381) (lf 1433647))) (node (node (lf 113811198697607) (lf 136352328261814) (lf 15705358563) (lf 138550948364346)) (node (lf 101715631349909) (lf 56630687883271) (lf 129757943038128) (lf 101715631349909)) (node (lf 1008894837687255184) (lf 13893165199) (lf 139104597410012) (lf 1008894837687255184)) (node (lf 35737416572945) (lf 66526426882121) (lf 83572547584016) (lf 35737416572945)))) (node (node (node (lf 11208417415) (lf 102266796662930) (lf 136904298930329) (lf 123155503644696)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 1621353597059530792) (lf 128657222615126)) (node (lf 102265051635850) (lf 15638077641) (lf 136355885498580) (lf 102265051635850)) (node (lf 7046832169) (lf 15101206673) (lf 3350935) (lf 7046832169))) (node (node (lf 10403045515) (lf 101717107957911) (lf 139103053717661) (lf 138548935098396)) (node (lf 86321931657363) (lf 139101174472861) (lf 129758144512170) (lf 133056342933606)) (node (lf 2214830105) (lf 1679437) (lf 4722911483303528562776) (lf 2214830105)) (node (lf 129205167022219) (lf 16443416787) (lf 3350935) (lf 129205167022219))) (node (node (lf 13758603405) (lf 66524816023605) (lf 15101305049) (lf 133053121708086)) (node (lf 118209782145171) (lf 696393) (lf 7449960527) (lf 118209782145171)) (node (lf 53330676293657) (lf 61028331806791) (lf 8255332411) (lf 53330676293657)) (node (lf 495422350444281870) (lf 14564384967) (lf 3342691) (lf 495422350444281870))) (node (node (lf 927837190347636870) (lf 67624059232307) (lf 61029942616135) (lf 123158187999296)) (node (lf 101715631349897) (lf 127008023060679) (lf 134706483716307) (lf 101715631349897)) (node (lf 19596214312) (lf 44535523155985) (lf 1139544861982818492) (lf 19596214312)) (node (lf 106114751783057) (lf 66526963769417) (lf 102264245534736) (lf 106114751783057))))) (node (node (node (node (lf 1204359) (lf 1450129) (lf 119311441764505) (lf 126453501706256)) (node (lf 2951695242168969052168) (lf 549472143847800858) (lf 4353927054535982366758) (lf 117661569302606)) (node (lf 7969822190145161576596) (lf 1035945575462789254) (lf 134156727894194) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 14027448525) (lf 1007727) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 7852171315) (lf 68725987057749) (lf 100066027552796)) (node (lf 10403094675) (lf 68723839311925) (lf 16712016073) (lf 1884262)) (node (lf 88521223397525) (lf 1663051) (lf 8121147479) (lf 88521223397525)) (node (lf 58827026554891) (lf 133605092909203) (lf 3178789) (lf 58827026554891))) (node (node (lf 13624500363) (lf 101167352037526) (lf 1135030266232406172) (lf 123156980039726)) (node (lf 1237015) (lf 576496490458316848) (lf 200119438647372) (lf 138554169589866)) (node (lf 4362346521) (lf 14027432139) (lf 136905641238713) (lf 4362346521)) (node (lf 1548465) (lf 16443482325) (lf 3293509) (lf 1548465))) (node (node (lf 5301985295) (lf 94300641405253634983526424) (lf 15101206689) (lf 117660227125306)) (node (lf 1253401) (lf 14228750536) (lf 15906709713) (lf 1253401)) (node (lf 106113677893777) (lf 14027448523) (lf 68727329235005) (lf 106113677893777)) (node (lf 96768768688294) (lf 972895731106496662) (lf 3178869) (lf 96768768688294)))) (node (node (node (lf 4765048839) (lf 63225878470707) (lf 119311441666201) (lf 85772107743256)) (node (lf 114909770817679) (lf 103916399583387) (lf 128108608413863) (lf 128656685744206)) (node (lf 1269787) (lf 5973352521) (lf 68727597867123) (lf 1269787)) (node (lf 126456052433063) (lf 15101206735) (lf 8658067553) (lf 126456052433063))) (node (node (lf 110511187435657) (lf 65424767508519) (lf 68725987057693) (lf 117658213859356)) (node (lf 12013723795) (lf 106115557187741) (lf 4501501009324950700106) (lf 2064508)) (node (lf 6936696433977169445004) (lf 129206509478091) (lf 7986896951) (lf 6936696433977169445004)) (node (lf 15772016811) (lf 1744981) (lf 3309861) (lf 15772016811))) (node (node (lf 1207006483456303114) (lf 31339772813337) (lf 1761487) (lf 105565330604086)) (node (lf 3691175955) (lf 106115557171361) (lf 16980484331) (lf 3691175955)) (node (lf 6510092321) (lf 14832771277) (lf 136905573990584) (lf 6510092321)) (node (lf 1941693) (lf 1761367) (lf 3342667) (lf 1941693))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 194621209362531) (lf 128655343566906)) (node (lf 88520954929289) (lf 56630687899719) (lf 15839592624) (lf 88520954929289)) (node (lf 123705863905425) (lf 14027448463) (lf 4722929499900524331068) (lf 123705863905425)) (node (lf 1450033) (lf 53332287348809) (lf 3252619) (lf 1450033)))) (node (node (node (lf 10134610055) (lf 133603213631667) (lf 136903762026649) (lf 113259898847256)) (node (lf 6493974569610265067656) (lf 103366643761306) (lf 127558852591782) (lf 1753174)) (node (lf 102814874558603) (lf 14027399367) (lf 136905641320661) (lf 102814874558603)) (node (lf 3825541159) (lf 15101206729) (lf 8657838145) (lf 3825541159))) (node (node (lf 10403029131) (lf 531455546046595094) (lf 139103322218701) (lf 128653330300956)) (node (lf 14161436819) (lf 139100906021021) (lf 130307900137643) (lf 136354475212896)) (node (lf 8117414155484147122316) (lf 113263389532298) (lf 2039929) (lf 8117414155484147122316)) (node (lf 102816082649227) (lf 7852466261) (lf 3277107) (lf 102816082649227))) (node (node (lf 13758472331) (lf 31339772715033) (lf 576514084792107040) (lf 123157516910646)) (node (lf 100615582834823) (lf 106115490054304) (lf 1941709) (lf 100615582834823)) (node (lf 35736342732817) (lf 15906480269) (lf 8389615723) (lf 35736342732817)) (node (lf 61026184060971) (lf 531473140380385302) (lf 3318163) (lf 61026184060971))) (node (node (lf 927820697673220230) (lf 136351858475160) (lf 16242229475) (lf 113262583201856)) (node (lf 119307817394325) (lf 12027736546106405347334) (lf 1990771) (lf 119307817394325)) (node (lf 1008911880453062808) (lf 936862535504150670) (lf 139104597409980) (lf 1008911880453062808)) (node (lf 12953460911) (lf 66526426882073) (lf 85771570872336) (lf 12953460911)))) (node (node (node (lf 13355901063) (lf 133053390700723) (lf 136903761928345) (lf 126454038577176)) (node (lf 7674638256168252850312) (lf 35738222026781) (lf 1621361843598065704) (lf 133055269191766)) (node (lf 102264984453258) (lf 14027399305) (lf 138554908754132) (lf 102264984453258)) (node (lf 3825541129) (lf 8265082710607389065360) (lf 3227913) (lf 3825541129))) (node (node (lf 11476787339) (lf 101717107859607) (lf 139103053652125) (lf 100067235512366)) (node (lf 117108525703317) (lf 16980091037) (lf 129758144315562) (lf 136354877866086)) (node (lf 2214830097) (lf 6241755211) (lf 4722911483303528562744) (lf 2214830097)) (node (lf 1450155) (lf 14295916693) (lf 3178821) (lf 1450155))) (node (node (lf 1171471) (lf 66524279119897) (lf 15101305041) (lf 136351656640566)) (node (lf 118209782145159) (lf 178126521466952) (lf 7449960495) (lf 118209782145159)) (node (lf 53330676293649) (lf 495439944778072134) (lf 8255266875) (lf 53330676293649)) (node (lf 495422350444249102) (lf 14564384919) (lf 3211625) (lf 495422350444249102))) (node (node (lf 1187857) (lf 67624059232299) (lf 57731273252903) (lf 126456722931776)) (node (lf 119309428072601) (lf 127007486173319) (lf 134706483716275) (lf 119309428072601)) (node (lf 1368103) (lf 53331750412361) (lf 1056891) (lf 1368103)) (node (lf 12953460911) (lf 53332287234073) (lf 105562780467216) (lf 12953460911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x772367c31b05cd 0x7cc16646d180c2 0x1b5614f82ca8da7 0xb9a36bc4730925) (w 0x53c22d440f881e 0x1b6e10c800a8db3 0x91236ec2550465 0xd1c36746df8496)) (q (w 0x1b8e0dc81ec8dc3 0x91a372c18103b5 0xa4a373c0d7030a 0xa7c31846e9842e) (w 0x912376c2c90dd7 0x157c33446ef81a6 0x1494293869a8de3 0x1afc29886a08de7))) (q (q (w 0x14d432f46f38de6 0x14a432946f58a4e 0x196237bc6f50d42 0x1afa37cc5250a52) (w 0x1be637c865f0a66 0x181237dc1a503b9 0x2a37ec14f0296 0x11cc35346ff8436)) (q (w 0x1c0629185250d56 0xb9a2dac5f10b69 0x1c0e18b8305070e 0x12fa382c1fb09dd) (w 0x1334383c1e90082 0x782384c1af03f6 0x7142bb470b84fe 0xa84164470d8382)))) (q (q (q (w 0x1c462c7814f0e1f 0x13ba389c4c909d9 0x61c24a47158942 0x1904327867f0942) (w 0x10442a847178d06 0x1c6e28a85088e33 0x152a38ec4c90975 0x165c335471f894e)) (q (w 0x164435c47218cc6 0x1a942cb867a8e47 0x45408b800a8e4b 0xb6a394c6690e4f) (w 0x1cb616b872b838e 0x16c416f859d0b91 0x10dc21982e68e5f 0x15ec0e582d8886f))) (q (q (w 0x101c20747318576 0x1cce0c381e6881f 0x46a39ac4590cf9 0xa1208dc11d0012) (w 0x83c11c411d8416 0x1a4c29486508e6f 0x1cee05680e48e73 0x1cf633c85350c9d)) (q (w 0xb6239fc1ad03d1 0x61c124474183ee 0x1d16208854e8e87 0x195c33e82550d6d) (w 0x16e42f985a88e8f 0x149c35b45b982fa 0x15542b647498d32 0x84c2cd85b68e97))))) (q (q (q (q (w 0x16fc16f459b8b5a 0x199c29386728e9b 0x5f42ce85b08e9f 0x16c601e81ec8b3b) (w 0xa4c059823b0016 0x153a3a8c1ab052e 0x6fc14947538a2a 0xa4a3aac2ad05aa)) (q (w 0x12fa3abc2950086 0x14a435b47598372 0x7fc16a475b8cae 0x1d7e28a85068ebb) (w 0x1b023b0c4730979 0x14542a547638942 0x1d9e250869a8ecb 0x1da62c7858d0d6d))) (q (q (w 0x1dae33e85930d05 0x1dac2cb85950d6d 0x195c2c9865e8ed7 0x1dbe10282d88edb) (w 0x1bc435447718576 0x1dd60c384968ee7 0x18f23bbc18703d9 0x18d23bcc2a1053e)) (q (w 0x19c23bdc66d053e 0x19da31cc639053e 0x79a3bec64109ca 0x1e06278877f838a) (w 0x16e4133478383f6 0x6dc2d8829684cf 0x1a1c270869a8b63 0x1e1e23686b28f0b)))) (q (q (q (w 0x1e2635885930d7d 0x1e2e03981b703d1 0x1e3621f82bf026d 0x12a23c7c4d709d9) (w 0x1e4627884ef063a 0x1e4e298852b0d3d 0x9123cac1110c69 0x13ca3cbc0d3042a)) (q (w 0x11e23ccc31b0642 0x1aca3cdc045097e 0x12fa323c64709be 0x1e7e0e0879d839e) (w 0x8da3d0c50f0a81 0xaa416447a3819a 0xa8c0d282868f4b 0x1ea61fb85408f4f))) (q (q (w 0x1d2a3d5c20f0509 0x1a9a3d6c42f0552 0xa4a3d7c6550302 0x6840f047b18416) (w 0x1ed60d281e08f67 0x1ede14a81c10531 0x169c2ccc5f10b31 0x69c3dcc17d0006)) (q (w 0x1eee0648236834f 0x5fc24447bd8c3a 0x1f060f981de8f7f 0x8e23e1c1f303b9) (w 0x83c14147c58416 0x1f260f782ca8f8f 0xb223e5c20b0469 0x1f3e14a87cd8536)))))) (q (q (q (q (q (w 0xb323e8c17f046d 0x95431147d383de 0x69432447d584a6 0x9642a046498ce6) (w 0x1f661c582e68faf 0x1f6e02180450981 0x13bc278831d073d 0x1f7e12a82cc8fbb)) (q (w 0xb223f0c4c90979 0xf1c22147e3853e 0x8ce10782328fcb 0x1f9e286829b0af1) (w 0x8d23f4c18103bd 0x83c11a47eb8192 0x7040e381e88fdb 0x1fc614d82848fdf))) (q (q (w 0xb2a3f9c4a309d9 0x14342a047f58536 0x1fe628786948fef 0x15e23fdc49b0a85) (w 0x96434147fd8562 0x20061e082e68fff 0xb9a254c4a909d9 0x130c2b448038832)) (q (w 0x201e1dd82e6900b 0x772404c51f0a95 0x604242480b80ca 0x203e0c88248901b) (w 0xb7c00185990b7d 0x2ec05c8029004a 0xe0a880eb01da 0xb9a014c27705ad)))) (q (q (q (w 0x85c12440b9872e 0x166610b829881d7 0x15d22dfc72f02f9 0x14542ba472f8786) (w 0x204e0c082389023 0x20562c785970d09 0x111622282e5088d 0xb22223c3c70a09)) (q (w 0xfcc22b48178afe 0x1842fd48198afe 0x166c0be463f8c7e 0x13e611384f90b37) (w 0xd561a783550135 0x115a40dc58507a9 0x85c285481d884a 0x2086291858a903f))) (q (q (w 0x3b2411c58f0b15 0x125a013c02704ca 0xa1a076c31d062e 0x16443d242658222) (w 0x20962ca82c88f4b 0xb5a413c4a109e5 0x1054173482982c6 0x126c27944158836)) (q (w 0x98c166854303de 0x200e20988029057 0x13b205cc3930171 0x20be279882d8396) (w 0x1e6427784d705cd 0x20ce1c0845a9063 0x20d606583f307ad 0x162a41bc4e50b15))))) (q (q (q (q (w 0x85c28348398a4a 0x20f610482da9077 0xd8241fc0cd07ad 0x3441eb48418702) (w 0x21160de85989087 0x120a423c37f08b5 0xbc41eb48498936 0x213621784569097)) (q (w 0x162a2e4c5c905bd 0xde422c484f8ab2 0x214e273854a90a3 0x1f5a42ac46b0905) (w 0xc1c1bb485787ee 0x14c42c54307889e 0x216e1f4845690b3 0x90c122801d0321))) (q (q (w 0x217e06583d690bb 0x912430c14308b1 0x170c16f40b18162 0x125401083028b87) (w 0x1262432c49310c7 0x12842a5486785fe 0x21ae299858a90d3 0x14122e3c5c705bd)) (q (w 0x52422b486d8a42 0x21c60df84f090df 0x18c1b14873897e 0x21de068823490eb) (w 0xf3243cc2f10905 0x11c19b487b817e 0x15d243ec4bd0976 0x116243fc5190866)))) (q (q (q (w 0xa6c16a4881884a 0x221624d84ee9107 0x13b2443c4370ae9 0xba41b148898942) (w 0x91400e82429117 0x223e136854e911b 0x1b62448c0a90189 0x1743c646d98b2e)) (q (w 0x1e9e2ac87a68f1b 0x210a449c59708ad 0xfcc41f48958a6a 0x226629a858a912f) (w 0x5f22d3c5a702f9 0x16ac0be45a98b52 0x16b62d6817c8b57 0xb7a0bec5af02f9))) (q (q (w 0x171416f45af8b82 0x17062f885d885bf 0x16a22e2c5f10b95 0x17cc2d745a98be6) (w 0x167e2f7859e8b5f 0x170a2d5c5ef0b55 0x17942d645c38bde 0xb7e2f282de8b5b)) (q (w 0x17322d1c5d70b45 0x175c2e345cb8bae 0x16962de85a48b8f 0x1e6a2dec5290db9) (w 0x53441945cd8086 0x17662c3870a8baf 0xea22f2c535112d 0x17be05b800b0602))))))) (q (q (q (q (q (q (w 0x141a2f8c23d0439 0x17ce28283a9016e 0x46236ec35309e1 0xa52385c2950086) (w 0x2d43db479b8232 0x225e15082ca9067 0x111a44dc4d30951 0xef428544478776)) (q (w 0x13742c5489d8a0e 0x228613182c8913f 0x162a01cc0390261 0x145c43448a38aae) (w 0x229e15c82d8914b 0x20b6250882d104d 0x91a454c5210a11 0x1f4c27848ab8316))) (q (q (w 0x22be294858a915b 0x90a458c4d90af5 0x82c36f48b3891a 0x12843e484f28dbf) (w 0x22de158857a916b 0x162a441c24b1105 0x229240dc0cb1036 0x11b443c48b98826)) (q (w 0x22f626184f09177 0x22fe1fb80cb07a9 0x1e82460c0190015 0xab43b747a18a46) (w 0x13142e385e29187 0x16a42ef849c898b 0x16a62ad858a893b 0x1cb22efc55d0b15)))) (q (q (q (w 0x214c2ba48c584da 0x23262508864918f 0x153a465c4cd09dd 0xd2425d48cd8a1a) (w 0x23460e384f0919f 0x234e26681b30979 0x235621e843f05cd 0x71c2bd48d78af6)) (q (w 0xd1c1a484f111b3 0x236e266887d0976 0x21ee28c83a510f5 0x15a2397c3c10e5d) (w 0x128c24948dd8a1e 0xb62470c2fd11bf 0xbf424948e38412 0xc6418b84ec91cb))) (q (q (w 0x13c418e84ee91cf 0x23ae239886c91d3 0x144a476c4730975 0x1412477c5430456) (w 0x14f2478c519074a 0x9840be48ef91de 0x23d60e384ee91e7 0x10c62e185d50861)) (q (w 0x4222e1c14f0591 0xc6424a45d59122 0xac414b48f78932 0x23ee12582c891f3) (w 0x23b447ec34910f9 0xd6c22848ff88e6 0x240e11082989203 0x241618d83210e25))))) (q (q (q (q (w 0x241e26482b50af5 0x6f4484c117052d 0x2436266887c9217 0x20ba29dc53b0ad9) (w 0x2dc419490f8946 0x24460d982969067 0x128c23b4913855a 0x2456264871310fa)) (q (w 0x31248bc2170485 0x296085810d014a 0x162a3f3c7e70591 0x214445a49198a4e) (w 0x16ac2d981a8916b 0x16ae13682d48353 0x125424980210319 0x246e11182488b67))) (q (q (w 0x12ea48ec3e90a9d 0x129c173491f8996 0x103420282e69243 0x249625284929247) (w 0xb9a472c4a511c9 0xb6a493c41f082e 0xf1c404492984e2 0x1b3a495c4a110d2)) (q (w 0x13b2367c3c1069e 0x1e7c2bd492d8996 0x9c42a8492f899e 0xa5c05982209263) (w 0x202249ac2931267 0x922404c2e3063a 0x123c1f34937842a 0x15442a78247077a)))) (q (q (q (w 0x24b249cc26f01b6 0xde4278492d8172 0x85c0d982929277 0x24fe10384f4927b) (w 0x15e245ac2a11169 0x35c4554941839e 0x250e10b82949157 0x15da4a2c059012d)) (q (w 0x2504408494789aa 0x252e15682d49293 0x20ba4a6c21710b9 0x1b3c2ba494f894e) (w 0x254e19782e692a3 0xb9a4aac4a10321 0x133c2bb49578a36 0x133410384f092b3))) (q (q (w 0x154413785b292b7 0x23762aa88dc92bb 0x1d2a48fc32f123d 0xb8c221474b8a1e) (w 0x2586158829292bf 0x258e2e385eb0a21 0x125a4b2c3491001 0x145c28249678936)) (q (w 0xe1c3ec4969874a 0xb9c1c5894e8fb3 0x241439782e6929f 0x4c018472f8992) (w 0x25b610284f092d7 0x81427881cf05b1 0x201e1a4880692df 0x257623984a112b9)))))) (q (q (q (q (q (w 0x253e4168387129d 0x125a4b8c20b0a0d 0xeaa4b9c18b05fe 0x13542bd49758772) (w 0x24924bcc2bf12ef 0x17ac477492585f6 0x1bcc2c545eb8b8e 0x25ee37f829491df)) (q (w 0x152a4bec20b0485 0x1354276497f8ae6 0x15e426989569303 0x260e25382bb0af6) (w 0xb9a4b6c4d512d9 0xaec1a78577078e 0x260e18e84e71306 0x260c26a820509dd))) (q (q (w 0x261627385749307 0x13b24c3c4a10925 0x262626985750a8a 0x262e2a783c70a3d) (w 0xb524b6c98312d9 0xf0c28f498383de 0x263e2358484931b 0x1942466c8cd0ad9)) (q (w 0x116a4c8c65b09ba 0x264e2c5836307a2 0x197a4cac42f1125 0x11cc260499784c6) (w 0x266e1f9845a9333 0xb224cec3f90b7d 0x169a4cfc25d054e 0x10d417349a183e2)))) (q (q (q (w 0xd0c26349a38872 0xa7412d82c8898f 0xa760f8817c84b7 0x13c24d2c1fb03d1) (w 0x128432c49a7839e 0xf0c1dc85049353 0x26b603681ea9357 0x225a4d7c20103d1)) (q (w 0xee41d449b183e6 0x26d60c981ec9367 0x26de0f581bf03d9 0x24b6209892d1005) (w 0x13c24dcc20103d5 0xd2c19b49bb83f6 0x229a4dec4c1097a 0x86c14a49bf8406))) (q (q (w 0x270e2cb858a9383 0x271609a80a70271 0x271e0e381cb0af5 0x272614b80b30525) (w 0x4ca4e5c3530951 0x125a4e6c131039a 0x1f4424c49cf8942 0x13a40e281e88fa3)) (q (w 0x274e0fd879093a3 0x2a4eac347073d 0x87428549d7815e 0x240e0db890293b3) (w 0x13ba4edc187048d 0x1cdc35549dd838a 0x277e0c684988e6f 0x27860f983910c05))))) (q (q (q (q (w 0x278e26081c50975 0x15e42bb83530885 0x279e24d848493cb 0x252a4f4c181090d) (w 0x69414149eb840a 0x6400d849893db 0x25f60bf897c93df 0xa0a4f8c4a10929)) (q (w 0x7cc16549f38416 0x27de247819093eb 0x20ea025c04b0f71 0x129c27647b98a2a) (w 0x133c15a857693f3 0x141c28280b7043a 0xd2c26049fb8a2a 0x184300434b897a))) (q (q (w 0x14d41ea49fd80ce 0x4e408c49ff81a2 0x19f40a685fe9403 0x1994088862c9407) (w 0x281e26684bc940b 0x282632a85350d2d 0x141c05b88d30439 0x19c33b4a0b8a0a)) (q (w 0x79c01e88c0941b 0xa5c4e488c183d2 0x1472508c1ab141f 0x15ec28ec577078e) (w 0x28560fd88c09427 0x285e283889d0a41 0x73c0f3818713a5 0x286e1c084589433)))) (q (q (q (w 0x8a50ec23b04e9 0x23dc1814a1f85fe 0x288e0e782929443 0x19e2512c4730931) (w 0x241a513c67f05e2 0x147615a84cf0a3a 0xea2514c2b51269 0x25042ba4a2b8776)) (q (w 0x28b626a89d29283 0x1e42517c1af0fc1 0x10043074a31899a 0x100430d4a338c76) (w 0x2e42794a358d5a 0x28e60c28248946f 0x28ee318842f0d5d 0x115a3fcc7f90d21))) (q (q (w 0x14542bb4a3d9476 0x29060dc89bc947f 0x290e17082e30891 0x12c2522ca3b0d49) (w 0x2d428444b188d6 0x6240f549c19382 0x5c00e81ea948f 0x90c525c9d71493)) (q (w 0x10dc2214a4d848e 0x293e1e388d5069e 0x7040e2857b0e1a 0x294e0d78a0694a3) (w 0x3618a800d0055 0x79a015c2e5073d 0x11da52ac1c50396 0xac416a4a5789fe)))))))) (q (q (q (q (q (q (q (w 0xb8c05c890e94b3 0x29762cb82cc94b7 0x293e2bb8a4f0af5 0x79a468c4d511a1) (w 0x6043e04a5f891a 0x1fb606687ec8f83 0xb9a530c15d1031 0x7142604a638736)) (q (w 0xea2532c47311da 0x872533c303000e 0x156444c4a69848e 0x29ae212857a9133) (w 0x252a536c045023d 0x164c3664a6f84da 0x19f23b4c7690d72 0x1542391c8150e46))) (q (q (w 0xfdc30e481584da 0xfcc35b4a7187e2 0x1862538ca710c46 0x88a34cc6990802) (w 0x1a82539c501016e 0x91234cca710d32 0xc9404d4a7194e6 0x29de15d82d494eb)) (q (w 0xfc0f34a7983ee 0x90c057822294f7 0x61c3c84a7d848e 0x28660e08a1894ff) (w 0x7aa0ddc1bb0e0d 0xe744fe470794f6 0x4443d34a7b871e 0x2a0e37b858a9503)))) (q (q (q (w 0xa8c542c1110509 0x1bee26f86fa950f 0x3237ec6fd1405 0x164444b400d8332) (w 0x1d2e2c6874a8333 0x28e244bc1af1349 0x101c43d4a0381be 0x267e2c6899e90f7)) (q (w 0x26523d0c58d0f41 0x14d442b499582b6 0x28e62c6882090af 0x228249cc4051271) (w 0x165445648a18b26 0x20ae2ca882a915b 0x1ea3e8c5290fa1 0x21ea03cc079000a))) (q (q (w 0x86c4e0407b887a 0x240e004890290f7 0x22fa4e0c5551471 0xb8448a48bf8a4e) (w 0x5760ae88a0922b 0xce2450c5971169 0x11cc43148b5808a 0xd441cf48638dae)) (q (w 0x2a2613b82d49473 0xcda545c0e30489 0x1c0c84a8d868e 0xbc43604a8f8446) (w 0x5c1234a918d2a 0x2a5605a850a9527 0x1dd254bc0431181 0x17ca54cc49b05d2))))) (q (q (q (q (w 0x6fc3b04a9b888e 0x1fde3fb8576953b 0x126254fc4a10a99 0x1fec3ba4a219442) (w 0x2a8e23384f09543 0x79a552c0ad0231 0xab43ae4aa7835e 0x2aae19280329553)) (q (w 0x5d2556c405111d 0x29ba557c391071e 0x2b414a4a6f840a 0x2ace10282d49563) (w 0x91255ac4c91425 0x1fec2794ab781b6 0x2ae610b8a168ff7 0xa4a55dc4d51425))) (q (q (w 0x1c08c4abd838a 0x2b061de851e957f 0x4622ddc5ad0b75 0x2b0e4e48297008a) (w 0xa5a562c1b9141d 0x59c16c4ac78566 0x245c00e82449593 0x1ba428e4acb842e)) (q (w 0x125a566c2ad0366 0x462567c4750602 0x12842a84ad18256 0x2b56253855095a7) (w 0x1542549c0191525 0xb9a18ec31d0636 0x10740714ad595aa 0x2b6610b851e95af)))) (q (q (q (w 0x2b6e14c803d0fdd 0x79a56ec18503d9 0x2b6c1494adf83f6 0x2b860e3870695b7) (w 0x914571c0ad0531 0x2b41224ae5842a 0x2126178884895cf 0x9123d0c3f70f41)) (q (w 0x61c1214ae981ba 0x2bb642884f295d7 0x1542577c3f108ad 0x26342a84af190b6) (w 0x1e8a579c54d131b 0x23c03b47a384b2 0x13bc0e789d105b2 0x38410284f30012))) (q (q (w 0x8fc00e8273031a 0xf7c1f28551092e 0x16ca11fc44f0942 0xfac2df49d18942) (w 0x11641a2819f062a 0x21404382cd0db2 0x6ac4e4419f8b2e 0x2bd62278688862b)) (q (w 0x2bde34681810ca1 0x1aea57cca4f09e1 0x18c257dc4e309be 0x137c0ee4afd8222) (w 0x2c0615d8ab295ff 0xa140d281110c6d 0x14542a64b038506 0x6041218654960b)))))) (q (q (q (q (q (w 0x15743d54b0782fe 0x2c2e2a385769613 0x19ba586c2b10aed 0x1af2587c55d0ab6) (w 0x32430c4b118a66 0x14bc11a461981a2 0x69432d4b13841e 0x164c2c54b158c9a)) (q (w 0x8ce2978232962f 0x186430880cb0ca5 0x5140a486048c33 0x1ab42918b169633) (w 0x1afa58dc6ab0d4a 0x1b4258ec65f0302 0x13ca58fc4df034a 0x19c1b24b218722))) (q (q (w 0x8da591c4e305e2 0x6cc3f04b2581a2 0x2ca60d081da964f 0x35406cc0d90015) (w 0x139403381de9657 0x4bc02d8440965b 0x138c2c54b2f8266 0x115c286891c9663)) (q (w 0x2340184b338ada 0x137c347408d863e 0x7f416c4b3589ca 0xa4c11d81e6966f) (w 0x2cee10b85089673 0x2cf617884e106c5 0x18ba59fc18714a9 0x109c2e34b418f4a)))) (q (q (q (w 0x2d16153859c9687 0x2d1e21584270b91 0x211a4b8c50d12e1 0x10ac5a1484787fa) (w 0x2d2627b8a7c9687 0x2a56dc1b715b5 0x1cc0f44b4b822a 0x2d3e4f78a20969b)) (q (w 0x115a5a8c075136d 0x153a29dc2c90a76 0x16441644b53883a 0x71438a4b558542) (w 0x2d663ec84f096af 0x2d6e265832f097d 0xea25aec4d71111 0x2d525afc50b113a))) (q (q (w 0x22e405c4b6184aa 0x2d9600c819296c7 0x20a5b3c163114d 0x1fbc16c4025804a) (w 0x2d9e0fb8b668107 0xb9a5b4c4dd0d39 0xe541cd8927114a 0x15645434b6b904e)) (q (w 0x2b260fe8ac896db 0x13542bd88e911a9 0x7ac1ba849896df 0x2dce15f8b6e96e3) (w 0xfe42e44b7583f6 0x2de62ca87de96ef 0x115a5bdc0b909e1 0x14544a3491d923a))))) (q (q (q (q (w 0x83c2ae8a8496fb 0x252628a8948950b 0x1a725bfc4a7146d 0x14542bc4b818abe) (w 0x1e644bf88e89707 0x14cc598497f894e 0x2e1e23989d0970b 0x53c150859111f5)) (q (w 0x1224186849e9713 0xd4c173430d890a 0x8d224fc4f10f32 0x133425f4b8b8c32) (w 0x2a161518a84971b 0xc325c7c4710909 0x2e462ee85e108e2 0x13c25c9c06703c1))) (q (q (w 0x2a7425d8b9586ce 0xb9a54ec4c908e6 0x146c3ec4b9789a6 0x27ee23989fa9733) (w 0x8725cdc0ed0fe5 0x14642bc4b9d816e 0x2e8626484f0973f 0x1dba24fc3c1093d)) (q (w 0x194a5d1c2bb02e2 0xe3c2794b8b9716 0x2e9e1388b52974b 0xa725d4c5970b85) (w 0x165c0cc88471686 0x2eb60d784be9757 0x16be2d785d10805 0x17460df81cb097d)))) (q (q (q (w 0x13c427984d71241 0x298e1ca8a629243 0x165c1654baf9242 0x2ece2cb88509763) (w 0xcb4176837f06bd 0x272176c5cf0b92 0x1c1c525432d80b2 0xd7e0c389db0486)) (q (w 0x293a2e7c7071499 0x29362788a4b91d2 0x23525dac5230d3d 0x1d4c5828b830642) (w 0x2ee646a8442976f 0x293a5ddc39b0fe5 0x2ef65d088e90382 0x14fc2a183b70a25))) (q (q (w 0x1a7e410869e977f 0x2086251839b09e5 0x15ea40ec81d0af5 0x2eec46b48819102) (w 0x129420f855091af 0x7fc42e4bbb84de 0xb225e0c26d0942 0x1a143308bc384aa)) (q (w 0x1b0c26e8690978b 0x2f262ab86a8978f 0x115c1f88a1b0d25 0x2f362aa86aa9797) (w 0x1b26293852d0d91 0x7a25e7c0130211 0x82c3e74bd18356 0x19ec32a825510ee))))))) (q (q (q (q (q (q (w 0x1d400547cf8e46 0x1f3c08b811508a2 0x1f3e37a83cf0d5a 0xb24126825102f9) (w 0x2f561f886ac97a7 0x4ec5e8c7cf17a1 0x7cc3ef4bd782f2 0x19545edc67b17b3)) (q (w 0x19145eec6ad0e46 0x2f5e09d8bd717bf 0x7bc32a87df0cf5 0x4ec5eb87df8d5a) (w 0x61452a4bd78e46 0x116c1bc800b09e2 0xb2a3c5c7970f16 0x13cc24d853d0ace))) (q (q (w 0x7cc22b845b06f2 0x1144293878b0c8a 0x14f6356867b079e 0x2b1a3c5c1850b9d) (w 0x14f43574be1822e 0x6dc484453d8e46 0xb344cf88f29213 0x23ce0f786ad1686)) (q (w 0x23ca4cfc1bf158d 0x14f422b845b070a 0x14f633d86af0e46 0x23ce09d8bd717aa) (w 0x1504164856708ad 0x2f5e52284568acf 0x4ec2fd82550acd 0x149c2ff860d0e46)))) (q (q (q (w 0x23cc3014be387e2 0x159c592865e91e7 0x19143e781eb02fe 0x92c39187df17ba) (w 0x5fc59245678dea 0x92c3e94be583d6 0x159e5ea856697cf 0x2f7432587cf17c9)) (q (w 0x1c8c2b3866117ce 0x19022b3c6f50496 0x193c5ed87df17a2 0x4ec0bc85670d06) (w 0x182a2b3c8f30e46 0x159e2b3864b97c6 0x2ce23e7c6d30c89 0x92c3e981ab0566))) (q (q (w 0x92c391813b0f9e 0x1d422847df82f2 0x6ac3a8818503da 0x70c09b47518566) (w 0x2f6e1598bd1958e 0x23cc2b387df0cf5 0x1c422845678c06 0x15c42aa851080e3)) (q (w 0x171c2f683430ade 0x944126829d0b3a 0x23ce52288928fbf 0x2f5a3d9c17f0f65) (w 0xa5a5ebc3f10e46 0x2f8e0e78bdd838a 0x1ab25f2c2170f6d 0x159c0b0813b17ae))))) (q (q (q (q (w 0x2f5e03a81ea8acf 0x1a925f3c2b30529 0x1d1c3d245678ace 0x2fa635c867d0c66) (w 0x258c45ec8bd0ad5 0x116c1eb83790612 0x344213842b03de 0x2fb65a1817c97d7)) (q (w 0x9345f58bef87de 0xb2c0cd8b330caa 0x120417b4beb8a6e 0x1d3411c85c5001e) (w 0xd7418488bd09f6 0x116c4ff83d706f2 0x3440f784270856 0x19540cd824d17de))) (q (q (w 0x2fac59989c30596 0x7ac322400f8b86 0x191431f87c286bb 0x17ec32d81b90b87) (w 0x184301463f8342 0xc245a18bd2917b 0x34422b83d708b6 0x11641a184c497a7)) (q (w 0x14345f684c58ae2 0xfa41f783eb0a9e 0xb240cd824d17a6 0x161c2ab863f0596) (w 0xa6414a829b001e 0x19144fa86088ae3 0xacc14b81ab0366 0x6e4354463f8aae)))) (q (q (q (w 0x18225e9c8bd0c8a 0x6ac0d986450f86 0xa6c14b81a117a6 0x18fe2c385570c7e) (w 0x162c3e1c9d115f5 0x18fc0074beb89fe 0x291a007c13b02c2 0x3c2b34a4780ea)) (q (w 0x2fac110400f8e46 0x4dc07b80bd0a9e 0x6ac0d981c30c8a 0x159c0b0863f0ae2) (w 0xa6c14b813b0e46 0x1f04322400f801e 0x11cc5e981b90d4e 0x180c3548b5f0526))) (q (q (w 0x7cc46086448ae3 0xe0c2e4463f83de 0x115c22c83ef07d6 0x167431f82cb0aca) (w 0x8e411a8197049a 0x1aac2b8820b0522 0x161c2ab85550c06 0x15c60688115079e)) (q (w 0x115c22d8385168d 0x191438a8afa8c7f 0x6ac0e281bf0366 0x15a23e0c58b0526) (w 0x2d1c2e484590686 0x14441a1c3ef07d6 0x16742f6863f07d6 0x13dc0cb824d0c06)))))) (q (q (q (q (q (w 0x82c1108239046a 0x45429b85710f82 0x7d4166451181a2 0xd0c31f41f584a2) (w 0x15a630181f50b3a 0x4a40b0813b0a21 0x159c391800f0caa 0x14462718644801f)) (q (w 0x1f3a2b8c4df0c89 0x137c32d47c18356 0x1f3e0d581b30c8a 0x180c43b87c10f61) (w 0x4a609d81290caa 0x4ec09487cd17a1 0x1c8c007824b01ea 0xf3c504400f82c2))) (q (q (w 0xaaa007c00f0253 0x3c35742ab8b76 0x62c59886a6801f 0x1b9c2aa82470c8a) (w 0x1e5c00586ab01ae 0x2a2ddc26f042e 0x14c429686bd1156 0x9bc3cb82170b76)) (q (w 0x35c00545bb8e46 0x1e5c08b85bb048a 0x3dc5ed45bb84de 0x2f6a3e0c26f0a9e) (w 0x2f9c3e08ad9017e 0x1abc00785670b76 0x42428b8890801f 0x134425f45bb8a9e)))) (q (q (q (w 0xb2c126829c89a3 0x14b432e47c1902e 0x2cc08c48178a6a 0xb9c40283589663) (w 0x143428b802f012a 0x4ec42d854f0b76 0x1a9c4098644900b 0x1aa40688999136a)) (q (w 0x82c40285570caa 0xaa45994805800a 0x161429a86271027 0x216c402822090b7) (w 0x11401b80e5148a 0x2cc5988005007a 0x1c8c09d83cf0522 0x20162b3800f02f2))) (q (q (w 0xdcc173802f0135 0x1aa425f832f06ce 0x143428b856d0aae 0x2f34599485b8a12) (w 0x26cc27e854e9663 0x2cc41e78b5f10b6 0x2d1c05a885a968f 0xf3c52284511662)) (q (w 0x155c2aa86c290b7 0x73c0e3885a968f 0x1c8c149829b039a 0x145c0df8bae90b7) (w 0xaa43184bd18a12 0x46405a8bd11662 0x1c8c42d8043148a 0x1f7e1f587de90b7))))) (q (q (q (q (w 0x159c09d880510b5 0x2eba402c00f02f2 0x2014357485b838e 0x2cc63d28626900b) (w 0x1b025e8c7a50c61 0x71432281810e2a 0x7bc14d82930356 0x82c59282cd0592)) (q (w 0x2f44330853510ee 0x1c8c09d88050496 0xa4a402c00f0ace 0x16741a1479d8f3a) (w 0x115c1f4854f0a1a 0x18c415484c48687 0x153c28683430aae 0x115c1f483ef07d6))) (q (q (w 0x1c8c5e88251049a 0x204c3184343948a 0x3c09d8342898b 0x21da1a1c6550ace) (w 0x2f4610588138a6a 0xd0c12587b71662 0xd0e402800f0276 0x1c52402c4a10d19)) (q (w 0x1aba5e9c1cf038e 0x291422c43438686 0x9bc52284c497b7 0x2fae391813b098b) (w 0x2fb603481b7135d 0x10c02282170f39 0x1e5c08c86a90d56 0x2fac2aa855704de)))) (q (q (q (w 0x2fbc5f286aa97df 0x2eba5f5cbeb0aaa 0x2fac3574bef840e 0x19ec2b3800f0686) (w 0x9c44f5400f8d4a 0x159e57786ac8687 0x4ec5f5ca450ed2 0x2f2a1a1c34302c6)) (q (w 0x18b434a8601085e 0x4ec2b3442f906e 0x2f343574bcb8ed2 0x1a325f9c21717e3) (w 0x27aa5fac4e509c6 0xd0c0074bf784d6 0x13fc54f400f8d4a 0x1f0c23c87c315f6))) (q (q (w 0x1840f981dd0687 0x6840d581b30c8a 0x18241a188a28f87 0x14d40d581b30c8a) (w 0x19ec35787c30bf6 0x4b409582970e46 0x2f7a1a1c00f02f2 0x4ac14b83430356)) (q (w 0x4ec0bc800f025a 0x228e57786828f87 0x2f7e06882550469 0xd0e1a187c30c95) (w 0x3c1a181610889 0x4b409582948687 0xd0c3e1c4450c97 0x6ac2e14343801e))))))))) (q (q (q (q (q (q (q (q (w 0x6845e885fb0f9e 0x19ec096812b052e 0xd0c125800f02f2 0x2f44598864e8b87) (w 0x1f3c40986608f9f 0x4ec10585c302c2 0x3c3e183430496 0x170e1e38ad88687)) (q (w 0x109409d826f1239 0x3c1a185c30e46 0x4ec29e86028b87 0x1f3e5ea81610686) (w 0x1b1403081f315fd 0x182c3a881b30c8a 0x4ec57781a1079e 0xa5c0b08723084a))) (q (q (w 0x1f3c007812b025a 0x4ec45183430b86 0x170c0078723084a 0x3c3e1800f088a) (w 0xd0c0b184448687 0x1962007c6a5001e 0x10821a1c5350a62 0x153c2a683c10642)) (q (w 0x170e0d589ae8643 0x114218ec31d14e9 0x1a40f44751879e 0x1f544cb86108f87) (w 0x1f543ff86148f9f 0x1ffe59a858a8fab 0x1a9c1c88207104d 0x180a48ec4e31147)))) (q (q (q (w 0x2e0c11049978702 0x26be15b81150256 0x21dc11482510555 0x191432a860313ea) (w 0x26a43bc20b0ac2 0x3f40e58a7590a2 0x28fc0358037084a 0x5e408c8b830ea6)) (q (w 0xa3405989af0442 0x15ea57fc00f0276 0x58443b4b31838a 0x21de13d813b0242) (w 0x2f4635485a90d55 0x1c340d9891d0a2a 0x2fee14b8bf98c8a 0x2fea43bc8770cf5))) (q (q (w 0x21dc0bc82b515fe 0x21a243bc3e9001e 0x205c1a18bfb8a2a 0x21de00783e910ee) (w 0xba45fec8430ca9 0x1ac493838906ee 0x2bfc08c81791586 0xa4414680b3135e)) (q (w 0x14542f94291801e 0xa5c0e2881c95ff 0x3c15a800f0276 0x113c50488770522) (w 0x2cc414942918d4a 0x2ffe15b864b10ef 0x2fe615a8bf90525 0x145415a870d0525))))) (q (q (q (q (w 0x2ffc0bc8bf9102e 0x24ea148c00f0522 0x4ac2b98459133e 0xadc09d8977084a) (w 0x2bec2c5470d8a9e 0xfa4137870c902f 0xa46148800f0d4a 0x115c386c42512ed)) (q (w 0x1a9415b813b133f 0x12fa148c00f0522 0x6cc5fcc4cf1586 0x81c26a84f09803) (w 0x16a43544c038722 0x5e4601800e8b53 0xad43ab42918522 0x235445882e6980b))) (q (q (w 0x154428d84a7180f 0x24c5d74c098a9e 0xa4639282909817 0x1b4a606c4e30fd1) (w 0x113c34b4c0f8496 0x113c14886969823 0x2234602800a8523 0x2f7c33d4c138f2e)) (q (w 0xa4437a86ad0caa 0x13243544bdf8416 0x156c3544c1589be 0x16a626485a8982f) (w 0x1b2432286ab182a 0x306e26486c49833 0x307626f851d0d51 0x85c35586c90b51)))) (q (q (q (w 0x16a63228217183a 0x284a60ec335097d 0x3c10b85a9056a 0x16a6148876b17be) (w 0x259a5efc3911159 0x1a9c1eb854305d2 0x954592817f0302 0x195433d80d107e2)) (q (w 0x2e824b3c6f50d5a 0x259c3224c1f840e 0x3086148876b12cf 0x3c611c2b51579) (w 0x30760de8c1c984b 0x2f7a600c2b51801 0x5e46128c130496 0x4ec356867b17fe))) (q (q (w 0x30842d4800f0522 0x16a615a893c8523 0x14ea148c2910d49 0x17c0f04bff8552) (w 0x113c14886969827 0x24ce0e289328523 0x1142488c2b51221 0x30961e78c218522)) (q (w 0x22025eec2b517b9 0x180c1c081f30fea 0x7cc40548818d12 0x146c5258920984f) (w 0x2f7414b8947037e 0xad44bb4a4b856a 0x1a4c5ec86009853 0x1812616c6511857)))))) (q (q (q (q (q (w 0x2f745094c2f8da6 0xad45eec295042e 0x1a9c58381e09863 0x12640d081b3166a) (w 0x147c28084fd0526 0x4c00a83e7077a 0x27f408483250062 0x1144208854f0e32)) (q (w 0x454093845101b2 0x3660bc82b3022e 0x8842dd85171815 0x153c0b082931392) (w 0xf9c18e8304824f 0x464003883300fa 0x49c02181bf0386 0x128438c841102c2))) (q (q (w 0xf2c06241278e32 0x25427840a7814e 0x49c0e381cf0212 0x584208854f014e) (w 0x49e15482ca814f 0x153c110851717dd 0x1d5c0e38a74863b 0x464029803d063a)) (q (w 0x4ec05380d501de 0x2914352841102c2 0x3640b0872308a2 0x2012053c2910c8a) (w 0x19dc30081f3181a 0xf9a06cc9fd0ca2 0x140459580ef9116 0xde41cf82e50a3e)))) (q (q (q (w 0x27f406c84a709e2 0x11442088645166a 0x114420887190a9e 0x6fc0d881c50366) (w 0xa441598297052a 0x224206cc179014e 0x4ec428431d8796 0x2914352820709e2)) (q (w 0x3645f181610e46 0x1b4c30040a7814e 0xebc49040d98cee 0xdfc1bd8b450b92) (w 0x7bc0f8860d06f2 0xb3436982c908b2 0xdfc50d85fe86ff 0xb7a1bfc7230c8a))) (q (q (w 0x100c1b085d3067e 0x21d42eb830b076a 0xdfc301838109ca 0x27f429b872301b2) (w 0x30bc33e42df8c8a 0xa4409d80e705be 0x92c3918645184a 0x2d0435142df814e)) (q (w 0x1e94316437f8cf2 0x4621d7c6950cee 0x7444e4809b007a 0x7bc1bc84f1038a) (w 0xb2416684590536 0x7bc49d44038cf6 0x1222ddc2cd08b2 0x8c05b800b0362))))) (q (q (q (q (w 0xd8c19382e907ce 0xde4048808f06c2 0x81c38a84f1031e 0x2f8c2dd402397c6) (w 0x63e09d84030123 0x1edc0c78a0d0045 0x29141d784e50806 0x1c8c322813b06fe)) (q (w 0x19f43d286328047 0xb7c0b080230d72 0x92c07f80f101fa 0x3094148813b014e) (w 0x29e18283e68047 0x3f63288c2b0ced 0x19520c7c99708b1 0xb7e30186ad17b2))) (q (q (w 0xdfe391813b0cf6 0x18b41d7c2550f49 0x1a5432886770d26 0x1ab41d786308807) (w 0xdec4ce43af8caa 0x116422b81f1054a 0x9541668bc5108e 0xebc36686610c7a)) (q (w 0x1c8c52284030cf6 0x8c1bf816117d2 0x8e32282910276 0xcfc1da830b0b5d) (w 0xe041b0836308b6 0x2cc414b437f89ca 0x26bc55e43af856e 0x63c212857b075e)))) (q (q (q (w 0x30840bc82b715ea 0x3f21d7c0230276 0x10c2201c645031e 0x116c19f83b50616) (w 0x15841c0836106c6 0x3f4201860309ca 0x4ec0bc89fd0242 0x8c14883af0c8a)) (q (w 0x4ac52540fd8e4a 0x5e415b84d50af6 0x2f6435b430b8046 0x195c302830b0ed6) (w 0x191409d80fd0cfa 0x13c41ca844281fb 0x1354103851b0617 0xad419fcc29128e))) (q (q (w 0xed61bd8b76875f 0x100e21684290b91 0xed622c83b508ad 0x135461483c70615) (w 0xe543f2430b928e 0x13245d0857b0aee 0xc2e103830a8853 0xc2a2d7c2a50b39)) (q (w 0x3f40b0830b856a 0x2f3c0c840238046 0x91c2088939017e 0x153c56c826f01b6) (w 0x114455b841102f2 0x3f6011826f0522 0x10440bc82b71811 0x9bc14880fd08a2))))))) (q (q (q (q (q (q (w 0xeac1f340fd8046 0x64449c8291891e 0x91c18e8109005a 0x36c38c82170a9e) (w 0x5846108ab70822 0x8c137879701fa 0x167442383b481fb 0xb2c15282cd04c2)) (q (w 0x1ba43d980ea876b 0x174e0f986028b77 0x14e455b8bf30b15 0x7cc22d82cd0496) (w 0x191427286030702 0x14e63528af50d5a 0x2bd22ddc0db0b75 0x1a9415b870d031e))) (q (q (w 0x1dac011813b0a72 0x19ec610817901fa 0x14e614d88fa831f 0x1c3610b85bb156e) (w 0x1ece3188bff0d5d 0xaa43a547e597e2 0x1f9435a86b90c66 0x1dac03386ad0e1a)) (q (w 0x1c3657a84e5148a 0x2c6a3a5c2b50b75 0x1aac21486a90ab6 0x18c41da81ef056a) (w 0x109461443b589ca 0x1394033874b076a 0x4ec185870c876b 0x8c61080fd0c8a)))) (q (q (q (w 0x8e33d818f02c2 0x3f630189b10d5d 0x10a6322818f8cd2 0x191409d8723031d) (w 0x9340cf418f8046 0x7cc44486d306f2 0x180c45e8c150d4e 0x19143f2c4e30caa)) (q (w 0x9fe13f81dc900b 0x22f40f9858b13ea 0x20ce50486690c06 0x1a5c3228805900a) (w 0x63c09d86a510eb 0xd9c444488b8046 0x60426484bf0d62 0x1b440ef86b30342))) (q (q (w 0x18140f98061163e 0x160c39085970cae 0x8c322818f1116 0x1abc45086a6831f) (w 0x222e32284e30cd2 0x161c14381d70595 0x213e42786ae83af 0x1a9444586691412)) (q (w 0x2222445c723148a 0x138c60a86a70722 0x7bc4f08ba09143 0xa7c2c587730596) (w 0x22843348a090c62 0x222c35286450b2e 0x4ec0c781611143 0x27a20c7c4510046))))) (q (q (q (q (w 0x76459248bd85e2 0x259c35241d9859a 0x13e249cc6970ed6 0x63c49c44f98146) (w 0x8c334418f8cf6 0x259e1f585c89273 0x77c152819704cd 0x1a9a4cec2cb059a)) (q (w 0x249a4d7c4e30942 0x13fc26f86a9123e 0x3cc20b82450a3e 0x9bc4d785510a9a) (w 0x26bc2a8451f8c8a 0x2624493454d84de 0x1b6422b8379084a 0x4ec28f854d07d2))) (q (q (w 0x3f4322451f8c8a 0x177e29685de8a9b 0x1aaa48fc4c90af5 0xb2c14d85df176e) (w 0x147c2a685d304de 0x1a5c322813b02f2 0x2cca28fc939031e 0x29143bc86af0ab2)) (q (w 0x21743b9811c8a9b 0x7bc4f088271742 0xa7c08882cb0c8a 0x5842a6811d8c62) (w 0x9bc011813b0a3e 0x1c5228fc939031e 0x147c22845df9472 0x1564357451f8d4a)))) (q (q (q (w 0x28ec35687b31313 0x26c609d80fd02c2 0x1aa454e82bf1425 0x137c2718c150d4e) (w 0x24e44d8817913d3 0x2072506c6450a3e 0x18ec31b83f10992 0x2076165829b053e)) (q (w 0x13c251cc64509be 0x292e0f78c1513c2 0x4ec50681611472 0x1a5c28f89391362) (w 0x1dcc2c54a0d8c8a 0x15ec53ac4c91473 0x149c14d8567084a 0x2af62e982cb0d5a))) (q (q (w 0x13c236ac6d50c61 0x1ab44f0852714ea 0x2af40b086d503de 0x4ec49c89b1141a) (w 0x147c01186970c8a 0x100c22b451f8d4a 0xb3415282610b3a 0x9fc4e142618596)) (q (w 0x1b562e3829c84ff 0x29f228fc51f08a1 0x77c493817f0ea6 0x2c7c0d086b316b6) (w 0x7cc13780610da2 0x160c3228c030c0a 0x1dac01187210e46 0x25542a847218b2e)))))) (q (q (q (q (q (w 0x914121888d01e6 0x1c8422840f384de 0x63e33d818f0a3e 0x12fc5d088e913a9) (w 0x664357451f8992 0x286a49cc1f30e43 0x39c29b859706fe 0x27f41e78af50c06)) (q (w 0x30b21bfc645089e 0x10c24d8c597089e 0x167c2d0443187f2 0x11641a2804f001a) (w 0x68c043808503be 0x7cc1c081dd0bae 0x270a006c4e50b2e 0x3430140878a52))) (q (q (w 0x3622789fd1362 0x91a2cfc4e515e9 0x1b4c2d0c17f0496 0x10c22ebc1f303be) (w 0x211c22c86d9068a 0x15841c08597010a 0x2160f986ad1272 0xb321a2c5970bad)) (q (w 0x180a218c1df0b42 0x3406d859f068a 0x4ec073866906fe 0x8c322844f13fa) (w 0x1a940c781790242 0x1aac3a986ae868b 0x165c5c28b090ab2 0x255401681088b43)))) (q (q (q (w 0x36c55b8247063a 0x128435385a10caa 0xb2412587190a9e 0x1044318829f0222) (w 0x1322d0c6450b2e 0x116409281a306f6 0x82c2d184030502 0x97455b829d0b3a)) (q (w 0xb2432a81f10496 0xa7c0888bc30596 0x1ab457a8631108e 0x14a431d404d8b2e) (w 0x168402641258c4e 0x8c322813b0cd2 0xd140b0807f031e 0x165c21840238d4a))) (q (q (w 0x8c33d407f89ca 0x2a7c28685688047 0x27d416682a70496 0x165c32a87e50d5e) (w 0x138c3538587029e 0x63e322860303e6 0xde444484cb124d 0x9bc2a883e90db2)) (q (w 0x26bc35386a9031e 0x191426f84e30d2e 0x2b2c3ab800a831f 0x259c31f41a3842e) (w 0x16741558383070a 0x165c1658697033e 0xb2c0cb8229029e 0x53c2cb81df0da6))))) (q (q (q (q (w 0x77e03081f30242 0xa0634b80d10ca9 0x1914301827b03bd 0xd160a78bb083bf) (w 0xb7a0efc18f03bd 0x14f216fc14f0b2e 0x165c35683f1181e 0x3064535453d829e)) (q (w 0x68c0a785970ace 0xadc166824b0f2e 0xb7c0a785970a7a 0x180c34b864503e6) (w 0x49c35741df83be 0x49e0a785970c62 0x100c2e383eb08ad 0x16740be8383070a))) (q (q (w 0x1b4c1528251033e 0x18c432a819f93ea 0x1840f9814f0b2e 0x304430181df0c8a) (w 0x19440f9819e85bf 0x1a1c4fe86010c5a 0x191416f814f0b2e 0x63c4ce419f83be)) (q (w 0x53c2cb80e70c62 0x191403081f3045a 0xe14130418f8a6e 0x18c435683f10db2) (w 0x19140f9814f0b2e 0x2cea0c7c18f0d2e 0x98628a87531366 0x77c0cf818f0c05)))) (q (q (q (w 0x67e4998c22831f 0xadc0efcb830af6 0x53c2cb81d885bf 0x133444441d98b12) (w 0x76432c865b0722 0x76626f84e30496 0x2e3a1c1c91d0c89 0xcf417343858bb6)) (q (w 0x155428b83850b8e 0x6042cb858b179a 0x126c25383eb07de 0x2c921c2c5510a9e) (w 0x270c2ab83850496 0x191422b88a30302 0x1abc2cb814f0caa 0x100e5be86aa870b))) (q (q (w 0x307c35489c30ab6 0x28241c282b70722 0x165c0a7845707d2 0x27ec0d98934870b) (w 0xe161c183848a7b 0x165c2b28b430f81 0x15a416f86ae8ad3 0x109432a83ef05bf)) (q (w 0x210c17782de8ad3 0x10940a789c30ad2 0x28241c288a30caa 0xcb216fc3830c8a) (w 0xcb61c882ef840e 0x1f7a16fc2df0d2d 0x116415487a507de 0x28ec09386af08ae)))))))) (q (q (q (q (q (q (q (w 0xebc318814f0b2e 0x63c16f85370c8a 0x2972093c6970caa 0x89c36a42df829e) (w 0x150418883b30682 0x115c36c8235059a 0xfc412a854313fe 0x53c06885970d5a)) (q (w 0x49c37b86550c8a 0x13245ef41278d2e 0xc360c0830c844f 0x2a093c12708a1) (w 0xcb4188c06b1526 0x2a1a0c26f0f2e 0x6c456343839596 0x1ac1964385822e))) (q (q (w 0x13143b18af08ad3 0x28ec137814f0b2e 0x19141d784e30b0e 0x8c0c781270682) (w 0x165c3fa81a2875f 0x131435741a3829e 0x272262c14f0b2e 0x68e0d181ef10a2)) (q (w 0x1ac01b84c517e2 0x1e5c0a785970232 0x270a262ca3b04de 0x2fc42d0c6ab0a5a) (w 0xd041d784c517ca 0x1a5c011818f024e 0x168e29686aa898b 0x175e354855b0d55)))) (q (q (q (w 0x98434b8c010b42 0x1e5c1a083af098a 0x49c0c7802304de 0xe4403782ee84c3) (w 0x62c50f43418e52 0xebe01680d700de 0x2b1a1a0c27b0681 0x137c1a086a90366)) (q (w 0x11d4159893c8683 0x85c5af800b075e 0x162a08ac115022e 0x45e5f885970d92) (w 0x2fc408b869f0d41 0x2aea1d7c1150b2e 0x45608a83af056e 0x1a5c08b821717cd))) (q (q (w 0xadc5ee4117822a 0x19141a08115022e 0x45e0028abe822b 0x68a1a0c2171809) (w 0x1ba20d1c14f0b2e 0xebe12585970f9a 0x28ec2cb87b30d59 0x68a262c14f17e2)) (q (w 0x1e5c08c806b006e 0xebe02183ae8347 0x6442468bb3105d 0xebc08c80d3126e) (w 0x28ec26281a31572 0x4541858117029e 0x8c0c7812704c2 0xebe3cb800a8347))))) (q (q (q (q (w 0x42c08183c51121 0x168601680d7111a 0x11c248885106ed 0x2d7c422829908ea) (w 0x28ec2cb8217122e 0x16841d7806b0f2e 0x24214cc4c5029e 0x165c51d82990496)) (q (w 0x49c1308115029e 0x30c40d18023031e 0x114409382610346 0xa5c0e1812e8123) (w 0x158c2a041158566 0x13c2093c597058a 0x2420c7c8e913aa 0x165c21440919202))) (q (q (w 0x1c08f41a3829e 0xe241774261800a 0xa6605e8107124e 0x40c0458417175d) (w 0x22e05e8299020e 0x1cec0458569023d 0x68c011845104c2 0xa840eb408b8122)) (q (w 0x53c2cb86650d2a 0xa640ec808a8533 0x24434b86450346 0x20cc322408b821e) (w 0xd620ecc14f0b2e 0x115c21289c5039e 0x2f408383e9124e 0x1ac1b9836f023e)))) (q (q (q (w 0x53c2cb8059065a 0xa660ec82610e76 0x2c82162c32d03b1 0x270c5f885090a8e) (w 0x47c3e980b3016a 0x92c50482c500d6 0x8c22881d90532 0x22c048814f0b2e)) (q (w 0x191448e84508117 0xb1610388ca8533 0xa6604882990345 0x11041a480490015) (w 0x71c0978135017e 0x26404e802d037e 0x1bc005409980b2 0x28e2035c09900d6))) (q (q (w 0x2741b982ef8f3e 0x1ac05e812f038e 0x4ba035c0590b2e 0x2fc17342ef85de) (w 0xe341c482ef075f 0x1642cb806b06ce 0x244504802303b2 0x194444c869480d7)) (q (w 0x22c14c806b0cca 0x1ae04886970b2e 0x21d415f820716dd 0x153a045c14f0b2e) (w 0x22c03541d98a36 0x249c56a406b8122 0x1ae480806a8117 0xb8c05f80310219)))))) (q (q (q (q (q (w 0x29b2045c9270116 0xc1a14cc359138a 0x275c1a482ef807a 0x71c42e82470532) (w 0x13b4490888912aa 0xb941c3805d09ae 0x984137808b05c2 0xa6605986ee8117)) (q (w 0x22a183c3c70881 0xa6408f803d065a 0x1ac13780910046 0xe3401780a08117) (w 0x4d405f81c705ce 0x153c18380590262 0xc4404c4299924e 0x2f442d8b2e8133))) (q (q (w 0xa6417283890132 0x8c04581a304de 0x22e228806b0122 0xc9442e82410215) (w 0x153c28d82e71776 0x26613789270aa2 0x68e15f843f1161 0x68c5db809914f9)) (q (w 0x8c045826f057e 0x222a035c06b0122 0x2284402408b829e 0x1a5c0a785970c8a) (w 0x1144048806b0116 0x165c2a686688117 0x19a204cc26f029e 0x9bc0a78597023a)))) (q (q (q (w 0x1ac045809908a2 0x26244e1406b8122 0x2660a787208117 0x13c426f84cd0d51) (w 0x3f41c8809903de 0x53c2cb86450cd2 0x20744f486448133 0x191426f80990cd2)) (q (w 0x53c048869700d6 0x191404c8a4b0b2e 0x149c04540998122 0x1dca045c6690d5a) (w 0x192436240fd983e 0xa6612582c6823b 0x2af41c880fd1385 0x149c0a786450b2e))) (q (q (w 0x1a5c04c808b0d5a 0x20da035c09100d6 0x1ac228408b8b2e 0x2462cf864480d7) (w 0x2bd4035409980d6 0xb341178b2c81fb 0x2cb2117c14f0b2e 0xa9c1668267032e)) (q (w 0x8bc0a7859701ce 0x53c2cb82cb1386 0x1a9c238830c84cf 0x2d144ae85dd0bc2) (w 0x53c2cb82cd04a2 0x2f342aa85850c8a 0x195416585570d52 0x19140a7859704ce))))) (q (q (q (q (w 0x197429589a884a3 0xb3412587190ea6 0x53c2cb822f0cc2 0x60459642678822) (w 0x1d4c2eb853d0d4e 0x104432a82cd0496 0x53c2cb86af056a 0x104412882671386)) (q (w 0x2dac35542518c8a 0x99e299852f0d4e 0x26432a86031386 0x3f412881f303de) (w 0xc1e322806b0132 0xc360c08b451721 0x268424d85c1171d 0xb24125824d0e32))) (q (q (w 0x14182424d8302 0x932188c33707ce 0x1aa44ae86a7061a 0x165c2aa8557179a) (w 0x16140f88411029e 0x3f41288655060e 0xc1e322806b0132 0xcfc0ef897f11a9)) (q (w 0x180c18386af056a 0x3f412881f303de 0x3f6322806b0132 0x85c1e582910321) (w 0x153c08581070026 0x91c12287970e32 0x104407e80db04de 0xb9a07ec06b0046)))) (q (q (q (w 0x3f435641df80f6 0x94612a82de81fb 0xfe42e3837b08b1 0x1594093829d07fa) (w 0x14a40a78597054e 0x2e5c46b412784a2 0x1ec2eb42919042 0x1a9c46b82910992)) (q (w 0xaac11285bd0302 0x49c357830b0242 0x180c4e1827b0536 0x9440f781f103e6) (w 0x191457a86550a52 0x2f0c035809901fa 0x3f40a785970caa 0x7c655a85d6824f))) (q (q (w 0x9460a785971785 0x270a0f8c1f117e1 0xa762dd86ab0a46 0x1d2c153c2b30e19) (w 0xa744e185230d56 0x49c0338537029e 0x26407e864515ea 0x16ec0f8429d80d6)) (q (w 0x132444041f18c8a 0x1d2c15b85d7076a 0x113c14e81f1054e 0x2bd409380670a6e) (w 0x165c035809901fa 0x99a04cc14f0c8a 0xdfc4e1822f03de 0x3f657a814f0c8a))))))) (q (q (q (q (q (q (w 0x6042ec824d058d 0x27ec3a986a70496 0x15742ac86ab0d5e 0x3f42c286f10ee6) (w 0x19a40a785970caa 0x10443228af500ce 0x4c4fb83e681fb 0x153c123810b14e6)) (q (w 0x36c1378719156e 0x244356841101fa 0x133c15f8a3e8123 0x1ac011809081fb) (w 0x139404340238132 0xa42043caf50caa 0x18c40f786a700f6 0xa7c13f8181001a))) (q (q (w 0x53c073829b0bb2 0x19c32a85850b0e 0x1abc2ae86ab15ea 0x19a432a8bc30ab2) (w 0x21c29b814f0b2e 0x19c03f400d8c8a 0x7bc148407f829e 0x1a9c355807b00fe)) (q (w 0x180c04585250a46 0xa8404286310d5e 0x14dc0a7829b053e 0x1ee57a806701b6) (w 0x53c2cb8bab0a75 0x1fc5b986ae80ff 0x7cc02681ef04ba 0x14dc57a807b068a)))) (q (q (q (w 0x19a403d82c9029e 0x34322814f0b2e 0x1ee03580990046 0x77a03fc5870861) (w 0x23a4301804d072a 0x1fc0f781f31742 0x1aac35780670992 0x19a42ae855915ea)) (q (w 0x3406d807b0ee6 0x1ac04c80230a6e 0x363228597029e 0x2a7a011c4a10589) (w 0x1a92026c4a1131a 0x34c5af400d801a 0x1d242c5406b848a 0x1fe2c181d680f7))) (q (q (w 0x216141897d03c1 0x1640d984cd03a5 0x4e0098954810f 0x1ada045c337097d) (w 0x17da048c657115e 0x1a8204cc15b02be 0x2a093c6c9176a 0x1c520adc4750316)) (q (w 0x2f2435741d7837e 0x7c624684ee83bf 0x8be32882550d25 0xd0c34d85330ca5) (w 0x1a6c29686bc849b 0x73c277425d8f26 0x9fe0e084bc84cf 0xa462828b9d0a0d))))) (q (q (q (q (w 0x15ec47483c71771 0x3433d429d8aee 0x9a62dc8268801b 0x18aa153c7c50525) (w 0x23d44a342c58286 0x246433c42c789aa 0xc1e5ca879e85bf 0xc2e297852b0cb1)) (q (w 0xc2e1858b110cb9 0x1b0a186c1430c51 0xcb658786710abe 0x284a19fc5930d59) (w 0xd0e158819f833e 0x1b1a1a2c2bb1575 0xab414a437f8ab6 0x58c39588288713))) (q (q (w 0xe562978654871b 0xb641dac1bf1269 0x1b1c4b686c487f3 0x10a659a8a3887fb) (w 0xf9a218c1a504c9 0x32238c0d5074e 0xd3c14e44c58576 0x14f626a857b09e2)) (q (w 0x131600684c5040a 0x153635685290ca9 0x5342fb45558ffe 0x814494455b8286) (w 0xf8c1ed81068ac7 0x10a443081248acb 0x73c2788379148a 0x158c10282d90572)))) (q (q (q (w 0x10a62628645001a 0x19ba2b1c4a108e9 0xde45ed45698ab2 0x81416a81cf09e2) (w 0x58c09d84c504e2 0x1552214c00d0852 0x10a632284290ee6 0x10a42aac58f0d5d)) (q (w 0x155c33a4429898a 0x1bec347459f8abe 0x9c44a545a18cca 0x16ee0ef858a8b73) (w 0x170633085290d99 0x77c2ecc54d0b15 0x8142dc85dd8ed2 0x13143228b35001a))) (q (q (w 0x162a214c6a50852 0x175455b45b9824e 0x9ac53b45d581b6 0x34102800d0852) (w 0x189e0b6883c8bc3 0x27b433289930ccd 0x4c084463f8c8a 0x18fc06d8411048e)) (q (w 0xde41cf82e51122 0x73c27884ef11d2 0x27f459a80f30416 0xb5414d86a90b3e) (w 0x189c16d813b02c6 0x1914006842904d6 0x123450b40138bc2 0x82c31f46498486)))))) (q (q (q (q (q (w 0x13c427783790c92 0x2cd447785b9039e 0x167c14d813b0c8a 0xb941f485d48b73) (w 0xde41cf803108b6 0x1e4427888e91156 0x1aa400985b9039e 0xb540b1813b0bc2)) (q (w 0x9ac31382db13fa 0x4e322800d0852 0x19d407981a513e5 0x164c2c7876907fa) (w 0xb5414d80130afe 0x9ac2f0864505b6 0x34102800d0852 0x2160d280848027))) (q (q (w 0x4c0068bf70851 0xa6c4c186fa8027 0x1814032855f010a 0x19aa042c26b0c4e) (w 0x34322808517ee 0x10a4009868b0d66 0x32009c645166a 0x262433440858e5a)) (q (w 0x1e7a214c58b01e7 0xb540c7c4cd031e 0x2140b68013040a 0x147a2dcc00d010b) (w 0x1dc40b682d3177a 0x2c24348451f8992 0xd822f0c651140a 0x1784332463f80ce)))) (q (q (q (w 0xde419384730c7e 0x7043cf8a070f22 0x9c445384cd12b6 0x5b410482d90536) (w 0x63e0c782d88bc3 0x13c41bc876917b5 0x63c0b1813b099a 0x147c32282710bc2)) (q (w 0x81400680130b72 0x2a14348418f801a 0x70415c87610c5a 0x10bc57a86968bc3) (w 0xb6409d816302da 0x1a3410284cd0bc2 0x138c33286510d2a 0x63c2c3858909ca))) (q (q (w 0x9c428f87690c8a 0x63e00680130b72 0xc9c28788ed0d69 0xde424d83610a7e) (w 0x133427884ef0f22 0x13940338529040a 0x1ae434586570d6e 0x4c28f8769031e)) (q (w 0x16e4138824b0c8a 0x58c16c418f801a 0x26643c8442f855e 0x6cc26689351586) (w 0x10bc4a58271055a 0x63c0068013040a 0x63e09f86328027 0x34009826b0109))))) (q (q (q (q (w 0x2161c889a68027 0x19d436384310c79 0x10bc2c78458885f 0x29140e784f106f2) (w 0x191416d813b02c6 0x10be14d8773001a 0x9c415c855b17d5 0xaec0428697085e)) (q (w 0x1a940068013089e 0xe1c278442f838e 0xa7610284d5053a 0xe1e009800d085e) (w 0x2f2a218c1630edd 0x1a5c16a82d904e2 0x147e5228205089e 0x341c386a50862))) (q (q (w 0x2e821c3c42f0026 0x15dc1e387d9040a 0x10be26482bb0af6 0xe1c10284cd060d) (w 0x32183c013001a 0x147a218c3070862 0x4c0068387085e 0xc1e3528431060e)) (q (w 0x251c26a851916b1 0xac44b682050686 0xd0e009800d060e 0x113c461800f0d2d) (w 0x3418383430026 0xc1e15688e2801f 0x2cca1a1c26b0719 0x19a431886af0546)))) (q (q (q (w 0x189c2ad838781e6 0xe361a18a6f04d6 0xe342ad85670d2d 0xd0c522826b0c4e) (w 0x1314006844f001e 0x1a9426285550026 0x3e1908578801b 0x4e0a781490c29)) (q (w 0xd0e334855d0d55 0x238a1c6c26d1601 0xaf44cf442f82ce 0x114c0ea800d0d32) (w 0x17d2218c44f071a 0xb640a681490406 0x3415e84310276 0x1a5a218c45303aa))) (q (q (w 0xe34262c6ad0a4e 0x17ac24d87128a3f 0x157422b83b3085a 0x206c18483790ee6) (w 0x19a441a845b0b16 0x158430d86ad0c62 0xc2622986990d2e 0xb5416b820302e9)) (q (w 0x175c10b8c2285af 0x2b34356858b0fee 0xc2415882d70496 0x147c1c684530d32) (w 0x754006844f0862 0x50c307430988a6 0x10c4184842d8292 0xc2622981d5001a)))))))))) (q (q (q (w 0x16243568c150fed 0x114c0ea800d0d32 0xaec16b824b089e 0x114c0ea800d0612) (w 0xaf414e4309871a 0x1dba14ec30908a6 0xa7433d43098276 0x185c2008692853b)) (q (w 0x3451a899e8863 0xe3415d845303aa 0x114c0ea800d085a 0x135410287dc871b) (w 0x114c15e81a3085e 0xaf620086728347 0x17d20d1c1a30719 0x10c41c0860b0802))) (q (w 0x19ea1c6c45708b2 0x184a0d1c29d0346 0x2bd4343429d857a 0x29141c342bd932e) (w 0x114c3a882bc870f 0x18941f986a2857b 0x863 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,217900418570965560726600687626),(6,15033811097),(7,626472924513693461712236642456),(9,105563317608481),(17,136904970133649),(18,24179697096512638378147847),(19,36573252854964684002082833),(20,9150454358654328242328),(21,8265100726655300206736),(28,66497229585940075653529739),(37,15717511525130361974661126),(38,1135044011537260728),(53,73450582433781526690152601),(56,1008923976020402319),(60,113261375783055),(61,74961665921292727900553312),(63,33550089841283958229434394),(65,869291496851112078),(66,113812138492049),(67,8670816494189584556177),(69,8707921661966729691274),(70,114908562792582),(72,74961665777177539824697440),(76,702640713217089569),(82,65289816507427531120648328),(83,569517707998579937309006938246),(88,950360688727310483),(92,15101231313),(108,510089329938156972324191330336),(117,1094477526070509718),(118,127007620407462),(119,534855084482396676455188258830),(121,16912957563),(126,1139547611231772829),(138,842261101785858196),(139,10470252679),(141,12483526811),(142,9150639005139001606187),(146,1116992773615968284),(147,136355683942519),(148,12214788183),(173,8634098644228005576842),(174,544988885588344857),(190,27112407080),(199,1008892084880678929),(204,562985691509030944),(207,9335169527058145960118),(209,9334876730404096180271),(211,32340684347767820887670790),(212,3910943956098701656074),(221,1062978716488294539),(235,136905037242539),(236,1139547609419653304),(239,16913350779),(248,1062976520887599271),(250,4722659247084745785361),(275,626468691907909913549509951520),(279,9150512902143969075257),(281,517946396499173414),(287,1121523315237912727),(294,126458199982199),(296,544988885588344887),(301,4722659249284574347289),(302,133056343752823),(304,12483518599),(306,549472143847800861),(307,15570804912),(308,4427506839406015479832),(319,129758144512189),(320,14362787863),(328,1099011914909302966),(332,833236304170287152),(334,9150422813660022513722),(339,56826413369847950113816598),(341,4575067281746565595164),(350,113259362132049),(354,864776896872185889),(355,16980541672),(363,8265010643116403949720),(367,64684615475634795948392512),(374,8275495497138859002593162274897930),(375,569515289851756770772730863750),(387,106115422748817),(388,12953550881),(389,133056343490679),(390,837755299107913761),(392,4665489063924366846437587418677398),(394,103366643802259),(398,134702188167317),(400,75264635291046463315312792),(406,133056611958907),(415,16644055137),(416,1139544308938367115),(417,16241868923),(418,139104865894593),(421,129207784546474),(426,8154384215269987958920),(430,96768164479022),(431,1040432681274704047),(447,1135035757280321651),(449,8965959894120512241802),(450,12550643851),(451,5111783781966493982174362758553632),(452,106115422896282),(454,614080524773717556881762517024),(458,12214788211),(471,918844285683703957),(474,1089974476467519665),(508,8929093429770149347488),(510,1053948423999258730),(513,139104932561010),(519,119311441690777),(522,123709622419609),(532,1135009369269649518),(534,85772108308513),(535,106115489833105),(536,9298122867041077305433),(539,139103322218696),(546,138553499295900),(547,133605831188693),(568,8966090515553142907027),(590,472934040799182888),(591,121510599196848),(596,1117022465396703432),(600,8375371309099063795754),(610,16644751479),(611,200119438647377),(616,129206375235754),(636,4538426008922577330216),(648,11677851751),(654,1139547061408850107),(668,851282042989060128),(669,2596457951153937206545746238079008),(670,139103254839472),(678,16644489335),(685,85771571437601),(689,136904903041251),(690,7933050312382290796692),(692,1053944575775694954),(696,11677851755),(716,1094477526070542490),(717,4206118886174890459154),(718,27447951400),(719,138550948356203),(720,70729761343726589921583118),(721,16241320023),(722,3350797),(723,26038665256),(724,1139544312159625399),(725,1121502422705299632),(726,26911080488),(727,1842007985816403997),(728,846779546028261515),(729,1044962122311057582),(730,3186995),(733,1135035757548716142),(734,544971292731129894),(735,378344154973241384),(736,1135043457754038391),(737,102816082436238),(738,3187015),(739,222656742391880),(740,224306009833544),(741,3318087),(742,1090000867430719627),(743,828762948562706598),(744,15772238001),(745,79169199677487),(746,534855084556336815274632355976),(747,16242262139),(748,1116992771736944750),(750,9298276034515096223854),(751,616563963295284832341723578512),(754,436896997308817433),(759,8523350641186648252554),(760,837771247530205330),(761,1099011914909532372),(780,117659959230487),(787,106115221364881),(796,8929061886975671803965),(803,1053965469784858720),(805,995398333932773533),(844,1117015867252736089),(871,14832836817),(872,495422350444281873),(873,4722659247634904252433),(875,1094503917638443206),(876,53332220182593),(877,1094475326778589318),(878,121509995192496),(879,100615380738099),(880,119311240405195),(881,1058448728514674830),(882,4058747597217511890986),(883,828762948495417479),(884,1094478076094898346),(885,85766269542459),(886,5755960647487771312160),(889,136354878636151),(890,136351656632407),(891,136353804632183),(892,136354878374007),(893,481917598943272974),(894,123158188392481),(895,1094477525801844870),(896,129207850967159),(897,1035944476555141254),(898,15839592623),(899,96768768655499),(900,15772016779),(901,6936818042713121456274),(903,4722929468561154310176),(904,563003284097818680),(905,139103993397456),(906,136905037242544),(907,68311392898438887511605294),(908,1121523864993988761),(909,1139547611231568050),(910,139103993348298),(911,136905573990601),(913,138553499058305),(914,15033958529),(915,102814874558598),(916,86322065752122),(918,12953518240),(919,139103993274572),(920,139102986444960),(921,1040432131049119914),(922,67706930024654873458901024),(923,8928755588870737018902),(924,1117005969500332110),(926,963875885588340800),(927,96768768458891),(928,106115489980576),(929,1040432131183337622),(930,1121530462063755417),(931,9150593972441799458873),(934,213310893555784),(935,1117010367815278650),(937,1139547611231617208),(938,106115422945458),(939,103366643826827),(940,1062978718233223343),(941,1117015865104982112),(942,106115490054319),(943,1139547611231699122),(944,1094504467595583658),(946,1139547611231748312),(947,1121524414682021974),(948,138555109933185),(949,136354475802753),(950,1117015865105063990),(951,12953551008),(952,16980123808),(953,15704998011),(954,1044962120432017583),(955,1040432130981970062),(956,1134992872366907451),(957,8486340029205837258813),(958,927847088032440384),(959,130303940485286),(960,114361021882534),(961,13960077478),(962,1035945575864721494),(963,8634085096041432768608),(964,1117019166458519654),(965,828762948562706567),(966,1139523416203935892),(967,15570960589),(968,136355281420464),(970,1035913683047768091),(972,14564270256),(973,6936818042712114741386),(974,1058456975657287850),(975,15772238013),(976,4612231017210057261081),(977,4464643538426188316697),(978,562985691307573277),(979,4612167936026263920666),(980,38690090871222504845148185),(981,4501523500931586908186),(982,38690238436167346182168605),(983,126456051392551),(984,103366643761203),(986,4058765613814977445902),(987,12550815898),(988,9335174031210079281335),(989,531455546046595097),(990,67705454240095177833635878),(991,6161744005855072501830),(993,792729753094332555),(995,4501523500931586908202),(996,797207507151323168),(997,806209208243904534),(998,851250702679736352),(999,1116992773347090489),(1000,69823804902845401987997718),(1001,797207507151290400),(1002,1116998270905163831),(1003,38690090871222504912248857),(1004,14228791503),(1005,129207784136843),(1008,139103993348266),(1009,4722659249284775673885),(1011,76472675234542805599060000),(1012,4058747597217511890958),(1013,531455546046693401),(1014,35667554821614120783503385),(1015,12685009038),(1016,851247403742150682),(1017,129757875929289),(1020,9298248997517256466510),(1021,62870636450401943523360824),(1022,1139544860908855483),(1024,121510599164104),(1025,136904298930380),(1027,121510196502728),(1028,9298280542512233455817),(1029,4058639506978097152017),(1030,35667370430758769427669039),(1031,8486326530506415587462),(1032,1139547611231781084),(1033,47832514355250),(1034,1121523865061171383),(1035,8634112124787297796143),(1036,4538335941879778246681),(1039,1094498968359362743),(1040,127007083331729),(1041,563017031550353505),(1042,544971293066723360),(1043,136904701509808),(1045,62868607263499693699891225),(1046,16711999696),(1047,1900752),(1048,127557913182384),(1050,531478088182710297),(1051,576527830432210991),(1052,576527830633791591),(1053,1099011914909311159),(1055,4353827965996116664345),(1056,4058720588815631785998),(1060,70424282919606135317782607),(1061,4353895520541424082966),(1062,4722929486155286315037),(1063,1134977482761289787),(1064,941322697374924832),(1065,1121530463540412625),(1066,8375353294700285845574),(1067,4722911482202070376473),(1068,576527829895536727),(1070,1035929081647349934),(1071,531473140380385305),(1073,73450914556265487358607560),(1074,8560329705974331457736),(1075,1040455772629418119),(1076,136905574113496),(1077,576527829895536695),(1078,9298276039463033012434),(1079,576514084792107033),(1080,15839396011),(1081,129758144364746),(1083,1139531664621789362),(1084,35667370430758769427931215),(1085,1099011912359174291),(1086,1062978719843991756),(1087,1139544312227045589),(1089,106114683740217),(1090,15839133801),(1091,1139544861982859464),(1092,136905037242576),(1094,101167352135815),(1095,1121530462130938039),(1096,116560246309013),(1097,436899747295928352),(1098,48384350666807),(1099,15772016782),(1101,9335169520462418518216),(1102,133605831123122),(1103,576527830432440399),(1106,1121529913381945557),(1108,9298276039462093471922),(1110,8707800018038217441312),(1113,8597223194669492920498),(1114,128656552321179),(1115,1139540462862344379),(1116,1121529913382019285),(1117,292188609947429304022713688143),(1118,292187098568775833105761493039),(1119,66526292623385),(1120,792729753094414482),(1121,12953542816),(1122,136902151168160),(1123,9335174031759432679633),(1124,9187519004480456212680),(1125,15772483760),(1126,616559428347356915480281186364),(1127,1062978719844114637),(1128,16980246717),(1129,15772434619),(1130,139103053611165),(1131,9335115477815303315601),(1132,139104060407985),(1133,139103993348302),(1134,4722929499351238410332),(1135,127008761258182),(1136,127008761372873),(1138,1121523315976626377),(1139,15839338695),(1140,15839338672),(1141,76171477315286115515269330),(1142,1094504467595583690),(1144,1139544311555875029),(1145,76170591479681533975470112),(1147,127008761258150),(1148,1139516821147566234),(1149,833236304170287136),(1150,8707921672962987114699),(1151,8966180598543021744334),(1153,8929066404873044705419),(1154,139103993274569),(1155,139103993299131),(1156,846779546028187787),(1157,1058449279075721355),(1158,129207784554700),(1159,15503851721),(1160,139103993028762),(1161,129205569806490),(1162,9335142501613433372873),(1163,1094477526137757862),(1164,576527830633791575),(1165,8929061901822569136274),(1167,139103993299132),(1168,136903426441392),(1169,136903762043084),(1170,1121523315976560841),(1171,136903761952921),(1172,1121502421899804825),(1173,9298280542513240187096),(1174,1121525515402617049),(1175,139103993299146),(1176,1121523865061171353),(1178,1089974476467519658),(1179,842273746773524627),(1181,15839133777),(1182,1094503914685292727),(1183,129757943038097),(1184,16980541660),(1185,1094478076094898330),(1186,6493974576207536177288),(1187,16980541628),(1188,139104933011676),(1189,106115422945456),(1190,8966153550553824026798),(1191,136904701542607),(1192,1139544861982793937),(1193,1058462474557808840),(1194,1121524411998199942),(1195,1139547611365736648),(1196,139104597401788),(1197,15772287121),(1199,1008927826257715356),(1200,1139516821147631786),(1201,36272091640008665385730100),(1202,121510599155912),(1204,1121529913046393045),(1205,109962371137673),(1206,16980582593),(1207,13960224928),(1208,133605830336563),(1209,1044962121035997319),(1210,133055471313042),(1211,16980345020),(1212,16980344989),(1213,8965964399367460831366),(1216,16980443344),(1218,1139544861781491921),(1219,136904701657286),(1221,9298280542512569057464),(1223,8375353294700285845542),(1224,1053955574717079606),(1226,563003285641371677),(1228,1094503917571096746),(1229,4722803379867624931353),(1233,123709890822301),(1234,11745443982),(1237,133605831155925),(1238,792729752825897095),(1242,8486322025257252274310),(1243,11745411214),(1244,96218408689806),(1245,15839396015),(1246,1058470171071824010),(1247,106113610784913),(1248,68727597850734),(1250,8117414157133615882380),(1251,16980345009),(1252,103366643761299),(1253,9150621009984228008136),(1254,990879889489084564),(1255,136904701427878),(1256,1121523315976356014),(1257,136355281420463),(1258,8265082710607321956496),(1260,8966135548799832473746),(1261,1040432681274695830),(1262,15570698411),(1263,8523413684433464967302),(1265,15772434634),(1266,9335151502765642449052),(1267,8596714223584733315110),(1269,12953542840),(1271,127008760782983),(1272,136904701657254),(1274,4722659249833927507985),(1276,136905037054153),(1278,113259361722383),(1279,48384350765111),(1280,544750442702745451429784289418),(1281,968374537145409671),(1283,15772434602),(1284,14362787959),(1285,1099011915513610422),(1287,846779546095444138),(1288,103366643810479),(1289,1139547061408858300),(1290,96218677207186),(1291,1135043461848514738),(1292,1116996623719071919),(1293,4722803382616336891921),(1294,1116998273120755879),(1296,8523413693231168536710),(1297,130304678707370),(1298,1094503917571063974),(1299,8486466149785069477952),(1300,1139543759182545066),(1301,121510397894802),(1302,139104865796271),(1303,139103993348271),(1304,136355214311600),(1305,9150287705671201398812),(1306,136349643186265),(1307,127558450053296),(1309,138548934877277),(1310,9297861645066738270240),(1311,1139547611231781052),(1312,8670987641421523443850),(1313,138553297805468),(1314,138553498763357),(1315,1040445325188653191),(1316,96768768532615),(1318,139104060145840),(1319,1139540462124204220),(1320,139102248304811),(1321,15772434607),(1322,15906234534),(1323,134705611301043),(1324,1139516821147680944),(1325,15503990985),(1327,8597223194668955984042),(1328,4538335941879778517017),(1329,14228791441),(1330,133606435250378),(1331,7896161342680993431751),(1332,6863017556168821358738),(1335,136902151200951),(1336,9039854957905986379926),(1338,9335119956671892209774),(1340,139101174431919),(1341,123709084262415),(1342,1089973376754573478),(1343,9150648010689123573927),(1344,563008781253206045),(1345,9150548930944343949422),(1346,563013179299782685),(1347,563017027590438941),(1348,9150454358654328373400),(1349,64684320575458384507191430),(1350,114912791191690),(1351,8929260061856313491623),(1352,9298194954321929101383),(1353,101167351849095),(1354,1094498966211616915),(1355,792729752087707787),(1356,1040432130981437511),(1357,1099011914909589718),(1358,1139544312159985871),(1359,136905574113464),(1360,4685726898013906062843038862606392),(1361,129757473013921),(1362,85772310077578),(1363,129204428857510),(1364,106115422945455),(1365,128103306305670),(1366,9187577545228230860983),(1367,941366132379713688),(1368,846779546229465235),(1369,12953551032),(1371,968375087236792473),(1373,139104865894588),(1376,138554908754131),(1377,914334090999971996),(1378,1058449279075877039),(1380,869298093920854161),(1381,1094477526137757831),(1383,8634121186418619629703),(1384,995384038737985674),(1385,136904701575352),(1387,75263934283242612441890950),(1389,102816284008587),(1390,824254950485901447),(1391,11745444006),(1392,103915594236043),(1393,842270998262898835),(1394,842274297670353043),(1395,828762948696760467),(1396,968375087236792467),(1397,1040432681274720431),(1398,8560081954110903648288),(1399,4722911471757045719072),(1401,1135044011537268920),(1402,1761358),(1403,8486430115490425069607),(1404,1139540461520126128),(1405,128658296397871),(1406,10469466139),(1407,9335174031210079502548),(1408,16980123832),(1409,70727916381078947948281903),(1410,1139547611231748280),(1412,517946946456313882),(1413,9335174027362258354361),(1414,1139544861982597307),(1417,517946396499173398),(1418,8633913996085943459883),(1419,549505682912428129),(1420,123154966257689),(1422,9150620988537844391975),(1423,481917598943272977),(1425,463918595677175855),(1426,531472588544073766),(1427,139103993348283),(1428,770176012641493030),(1430,43433930907686),(1432,139102986404011),(1433,5050775591933961418683076454088736),(1434,128656685785135),(1435,869298093920878737),(1436,56826413437437686773571754),(1437,1099011913835569335),(1438,463918595744325646),(1439,130307631538351),(1443,133056611459195),(1444,837770698042949747),(1445,842259452384067718),(1446,932341891634380939),(1447,8523413693231168536719),(1448,113811198886023),(1449,1121530462734844057),(1450,562985691509096480),(1451,136904701247659),(1454,136904701509837),(1455,1094498968627724434),(1456,4612230989720387510304),(1457,1121529913382019281),(1458,126456052375695),(1459,106114617417881),(1460,1053959967998656591),(1462,68723436568605),(1464,8523413689380864647334),(1465,16979984541),(1466,16979976349),(1468,544971292731113504),(1469,129757473308848),(1471,1121520016502104240),(1472,1053959968803962939),(1473,1139547611231649980),(1475,9187573052624927637678),(1476,833234657050370107),(1477,64684246648837511441743922),(1478,15772237994),(1481,495439392874512422),(1483,139104127451336),(1484,1139547611365777615),(1485,129757875871910),(1487,1139544311153205436),(1488,139103993200816),(1489,139103321989273),(1490,127558450012336),(1491,1121530462734917785),(1492,53330676514872),(1494,129758144315567),(1503,7545373322689643506665528953864244),(1504,9187527993535688491185),(1507,1089999766509469807),(1512,1089999761275011182),(1513,16711999677),(1514,136345952133207),(1515,932341891634348167),(1520,102815746990219),(1521,15906332826),(1522,133603213631642),(1526,102816082436235),(1527,16711843985),(1528,16913416315),(1530,126457662529583),(1532,9335110950576108945564),(1533,1139547611231740120),(1534,819720009273761862),(1538,139100771729547),(1539,1139527267380592797),(1545,644075223007969318),(1547,15704481907),(1549,1139547061072363626),(1550,1062978718568767627),(1555,4058639516323945988113),(1556,16980345019),(1560,1139547057717436570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088249,get4 s2088249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ea15ec2bd08b5 0x28d422b82bd085e 0x9b422981d5001a 0x8143fd42bd9566) (w 0xde435686970a4e 0x754006869908b6 0x9b415e844f08a6 0xaf61848ab30496)) (q (w 0xaf415c8453070d 0x3451a8a3c8613 0xe1e15c845303aa 0x13c2184c2bd0612) (w 0xab4184451f955e 0x9b41c34309857a 0x10b2184c2bd0612 0x75400683090572))) (q (q (w 0x17d215ec2bd08a6 0x1a9a0a6c14d0292 0x18ba184c6970a62 0x19ea1c3c63b0a4e) (w 0x30a0d1c1a3057a 0xaf609781350792 0x24f22aac59f0ad1 0x5c075455d855a)) (q (w 0x2d1c1bf86ca8acf 0x167c2aa86c686ff 0xb540e481368aab 0xb0c0d145698572) (w 0x16e61a784408b3f 0x2a2f0c167137d 0x2e4a2f5c0dd01be 0x694363462f834a)))) (q (q (q (w 0x6f4260463f8cea 0x19765c086668c93 0x2562317c17f0c5d 0x128440a46678576) (w 0x1a6601081908ce3 0x1a6e42e8a8f14f9 0x1a7e102826705b1 0x25c04e831f0065)) (q (w 0x1a8615c876e863f 0x1af630580650d25 0x232361c3491169 0x25b41a2408d8022) (w 0x1b260578ab0868b 0x1ea2365c5351649 0x81c04346d58a4e 0x1bbe29487a2810f))) (q (q (w 0x309a378c2e316fd 0x52c4fa470d89ca 0x1cae0a586d28e43 0x150239dc4e11179) (w 0x163429f47498b26 0x137e26f87b48e97 0x2cca3a8c5250a85 0x138417647638b1e)) (q (w 0x21e159808685db 0x1cea18dc31b1011 0xb8c015473b8a62 0x1894548885e8057) (w 0x18842af86128edf 0x180c0a2861a8f27 0x1e5e17886a6828b 0x18823d1c3791679))))) (q (q (q (q (w 0xb6234ec69d07ee 0xac437487a9837e 0x1ed610a800a8f67 0x1f0635884e10d15) (w 0x1a8a3e2c4e10d29 0x63c302476f8ede 0xae43a0418f8ab6 0x19bc26d866c8e83)) (q (w 0x18d426d86368fbb 0x1a9c26d86a88fbf 0x1fd609e86328fcb 0x1d723fbca330c65) (w 0x137434647fb8572 0x1f163e286c08fff 0x1aca402c16b0231 0x2ba2404c66b0abe))) (q (q (w 0x8645744815842a 0x20760c880ea9037 0x1422414c2630e21 0x64449b4833878e) (w 0x210e10b8b5e907b 0x4ba422c3a50a11 0x53c162484782c2 0x216e0a7867a858b)) (q (w 0x218633b8a2707a5 0x21d633f84db0d01 0x274a440c89b05cd 0x2dc058488b899a) (w 0x2de51386768163 0x1a3a3ffc7ff0d75 0x1ffe3ff84db09c2 0xcda44cc0b31529)))) (q (q (q (w 0x111c220436986d2 0x18ac0ac85fe9137 0x1b7c14240998132 0x62c43341598592) (w 0x219e0c28b508dbf 0x21120f6c1ab03d9 0x7dc39f48458a32 0x8641d3850a8e7f)) (q (w 0x175613785d49143 0xb3218cc3190609 0x9cc2a748a38f9e 0x22ae1398550914f) (w 0x1c3a457c1b71369 0x132443e470f84a6 0x49415185c09163 0x1f563ea864e824b))) (q (q (w 0x17de0a581410bed 0x17c53d873f0c89 0x22d629286a68e7f 0x1aa245ec02b0b71) (w 0x110244fc54d113e 0x2c7c30048e38056 0x2c6430e48ef8d1e 0x53c340414d829a)) (q (w 0x51c30e48f58d66 0x19dc0af86009203 0x504318415f8d16 0x18ac09e8614923b) (w 0x183e0a3860e9267 0x19ec30181a50e19 0x1e9e57e87a68e1b 0x24e617082e30881)))))) (q (q (q (q (q (w 0x257633b84dd0d01 0x259e35484dd0d11 0x8044bec1870f01 0x260e42d86a492ff) (w 0x23fc23983531135 0x2ea412588cc9137 0x1b761a786dc919b 0xa8429d88cd0d59)) (q (w 0x1094352867b10b6 0x112c391827b01e6 0x19dc270867e8e47 0x1a2427086a69313) (w 0x1e040b388e2931b 0x238e0c382d90dba 0x16e641688a50b71 0x8240ff88ef0c89))) (q (q (w 0xd3c4e548ef83de 0x265e44586449327 0x174436e499d8b3e 0x19124cfc4410692) (w 0x26862cf826d0ff6 0x58c45e897d04ed 0x16e435087fb0bc2 0x2cd43ff864503fe)) (q (w 0x2bc05348bd888a 0x223c4ce49a7800e 0xf1c28489a7043a 0x7fc36e84410776) (w 0x226c5fa87c10c8a 0x1f0649c8583117a 0x167c32281ff11c5 0x153442748bd888a)))) (q (q (q (w 0x1a9422282b9117a 0x111c4c98440909f 0x213e49c884f08ea 0x162c45ec5330ca9) (w 0x16e435389a111c7 0x111413d80f3109e 0x20e4356484f8d4a 0x213c44d86a701e6)) (q (w 0x1c8c3e086a50b1e 0x208a41cc27b0896 0x20e44d086550a66 0x163c427889b0d4e) (w 0x3cc39187c10d4a 0x1c8e225844504f6 0x1aba3e0c9a70439 0x25c42b647238e46))) (q (q (w 0xe9c10e4823850a 0x17c605785f09073 0x141a427c26f156d 0x20e644785051072) (w 0x127a307c1410c1d 0x108c00686cf03f6 0x1c8c1e0845d1272 0x11d42a2850492e3)) (q (w 0xf6c367882d09da 0xf0422e844106a6 0x127a4b8c9710e46 0x25944b886cf0ba2) (w 0x1c8e391845d1272 0x180245ec8bd0d4d 0x19ea4b2c6770296 0x115a4b8c6ad0b2a))))) (q (q (q (q (w 0x2686352899d946a 0xb1433e81410c65 0x79c4108a509353 0x340c382010f02) (w 0x23ee47d89da935f 0x23a24d8c7ff0b15 0x112c4d749b38402 0x186c2c5854d116a)) (q (w 0xa7c50d815d0c06 0x1ab413d87730c62 0x1aa426e844b0d4a 0x9ec3b98b1682bb) (w 0x137422586a50d5a 0x18bc32249af8d52 0x128c26e8775092e 0x153429286a705fa))) (q (q (w 0x216c0ae88d5135e 0x1ab433d86a50d52 0x1094225876b0d12 0x1324474415d8e46) (w 0xd4c47884428c5f 0x18ba47fc8ff08e6 0x10ec318829f0f92 0x19ec3528971086e)) (q (w 0x257a3e4c15d0e46 0x2144254495f85c2 0x114c4af84250992 0x1dac391845311fe) (w 0x344ce485188a6 0x114c50d86030402 0x10f417386890c5e 0x114c3b58851087e)))) (q (q (q (w 0x57439184250f92 0x2146034800a8f93 0x1a924b8c4c91365 0x25c4006499d8896) (w 0x10f4173899d0026 0x112c37e89a9087e 0x576391815d0f92 0x23523e4c4a7086d)) (q (w 0x17c438d4971894e 0x71c36e49b387c6 0x11d4478844313ca 0x25c4225851517f6) (w 0x1c8c0ae85150a96 0xd244038310936b 0x23fc2648a3f0f3e 0x26d44b8844b12be))) (q (q (w 0x14543a9854b1366 0x576391827b02ba 0xc46356854d162d 0x1aca19fc33f0d49) (w 0x19140d2811d0b26 0x1dfc277480784f6 0x2bc1f3848b0922 0x110c2238845043a)) (q (w 0x25c622581ff0dba 0x191459a83110d49 0x9ec3b9844b12e2 0x27644d3850a8623) (w 0x257c13d831108ea 0xcfc44f43118896 0xeec22186dd11de 0x57413d87730622))))))) (q (q (q (q (q (q (w 0x2112188c44b0e46 0x264c22183bb0f82 0x1c8c13d831111fe 0x26ba188c44b12be) (w 0x18ba3e0c6890a9a 0x1f0444fc8d5040a 0xc460ae87230622 0xaec52a8a4f0f01)) (q (w 0x110c2238475030e 0x112c4af81ff0dba 0x1a9419f859e8f83 0x1f044b8c64511df) (w 0x293a3e0c44b0e46 0x23fc26484a90576 0x112c4af87230f82 0x23fe1358a788f83))) (q (q (w 0x1f0618887c102b9 0x1c8c4b881ff16e5 0x1f04188844b02ba 0xeec4d983e68623) (w 0xd4c252848b05ce 0xaec3338a3f08ea 0x14543a9854b1072 0x1c8c13d815d0622)) (q (w 0xc46204843682bb 0x115a204c2551159 0x164c1f484250286 0xc4431886ad0d4a) (w 0x26820a1c72302ba 0x1a942c9848b8292 0x10fc207861b0d5a 0x57418884250286)))) (q (q (q (w 0x224c33d41438e46 0x18c40aa83e9084a 0x102c35284110c36 0x50c4b6815d0286) (w 0x103439188d50e46 0x24ca0a1c15d0286 0x98c30d41558c1e 0x1abc2c8867a82bb)) (q (w 0x111622584448623 0x17ee30381810bf5 0x10d421c8a5b05cd 0xf0441684228873) (w 0x6ac14b46679272 0x4b6095812d0e47 0x228a3e0c90912f5 0xeec419483983de))) (q (q (w 0x224e15987229067 0x16e2451c1891359 0x3aa499c82d0d9e 0x2d2a4b8c18b01be) (w 0x25ee37489430086 0x1044220834f0ccd 0x14ea2dcc5b90782 0x17644b8897b0536)) (q (w 0x1aa426e86690d5a 0xc4421c86a51266 0x109434486af0cf6 0x17660ef84450286) (w 0x17662ec844b1305 0x16ea333c1fb0db9 0xc442c549338ffe 0x149635386ad0a4a))))) (q (q (q (q (w 0x151c14981bf09e9 0x85c41d894d0566 0xd4c333886b0caa 0x14942258441069e) (w 0x111c33486a70622 0x50c2ec87ff08ea 0x9da27ac1df088a 0x1a844a5812b1286)) (q (w 0xabc225800d040a 0x1a2c2c786948a4b 0x7fc09682d88bb3 0x1102292c2af0a4a) (w 0x199e0ff844b0dba 0x13d40a185250cd1 0x10e42dc4525888a 0x163c2cf88e28b73))) (q (q (w 0x112c33386a50c8a 0x16e423a86a7088e 0x1abc35484dd0a4a 0x77c22284f50d12) (w 0x14961f180ea89eb 0x16e618081890931 0x199e4848b4b0f81 0x1d623e0c16304ed)) (q (w 0x2cea435c3530692 0x2ca2471c3bb078e 0xd4c36e84bf03de 0x285408a494b8692) (w 0xf1c284821b025a 0x21ac22083bb0792 0xf1c45341158372 0x244c09586a0825b)))) (q (q (q (w 0x229e39586028793 0x222c00687eb0c35 0xeec1e385090416 0x153432a89930882) (w 0x954225889b1272 0x1ab432a84f50cf6 0x19a427a84450792 0x6044a549138286)) (q (w 0x1384334886b0c8a 0x4b408a800c90d7 0x1a9c43584411246 0x13d4222844b1136) (w 0x19540a186690d12 0x13d422283c91226 0x267a08ac1430cd2 0x19a408a88e30896))) (q (q (w 0x19a208ac4f50286 0x248c38f43c98286 0x22b2220c43f11aa 0x111612a834f06a6) (w 0xf1c164829b128d 0x19ec12a84450886 0x1dac08a89a90d5a 0x2b3a222c6550896)) (q (w 0x199c0c485b90946 0x1d6c3de44f5856e 0x7cc41086028eb7 0x343e782cd03de) (w 0x1ef63b584f50c8a 0x45421d88d5145a 0x1eea410c3c9088a 0x1be4353861b0302)))))) (q (q (q (q (q (w 0x191400687cf0caa 0x235421d87bd1042 0x1ef608a84450792 0xadc333806d0b85) (w 0x53e0a789008b87 0x1ef437e85c3001a 0x45422283c90876 0x1d6626487588b87)) (q (w 0x340a788390c5d 0x170c48583370eb2 0x235421d876b087e 0x45422283c9056e) (w 0x1c2c4b0414f8cf6 0xe9c28084458562 0xe361c686a48b87 0x1fac3ad85930c45))) (q (q (w 0xe343c4876d0302 0xb5a1c6ca590496 0x53c22582b104ee 0x284216bc1150792) (w 0x1c2e00682b103fe 0x4541e4814f05ae 0x13d451642d78896 0x4541e482d711aa)) (q (w 0x13fc0e28b0c89eb 0x2384095864b11f2 0x1be4102838c8257 0x59c325812b0416) (w 0x13d432280290276 0xb5c46a844b084a 0x4541e4814f0562 0x58c3a0800c8257)))) (q (q (q (w 0x112c0a782d70256 0x4ac44f82d68257 0x4b2095c115029e 0xad44f2412d8782) (w 0x4b62258515025a 0x6ac51f81cb141d 0x112c096800d056a 0x25b408a812b0792)) (q (w 0x145422081150256 0x1ba2095c1150256 0x2a096c9430086 0x3460282791036) (w 0x1b74440897103f6 0xd3c22588e3042e 0x454225895f0886 0x53e09583c911c6))) (q (q (w 0x2b2c0b3c00d04f1 0x10ec15b897b1406 0x4541e48217029e 0xa74437414f8256) (w 0x68c32288ff0c26 0x19ac16186730b26 0x4ac0a781150896 0xf9a0a1c4250286)) (q (w 0x9ac23a84910846 0x205406e88a1126e 0x27944af84450b86 0x37615888e3042e) (w 0x112c06e864b0f65 0x50c10b8115029e 0x53c0a1855d0256 0xd0400540dd8256))))) (q (q (q (q (w 0x145459d83a712e2 0x50c2d484748287 0x4ac06e83c90f72 0x1fe434940dd822a) (w 0x1a4c26e86c4822b 0x1a5426e86c68257 0x53e00b8adc8287 0x27e214ecae10b61)) (q (w 0x204216bc6f10396 0x120c33f4341972e 0x2de2c18581016e 0x160405b85910edd) (w 0xd0420e840b07d2 0x1134102846b0832 0x13c444484ed0936 0x141405c880309ae))) (q (q (w 0xe362c083d4816f 0xe3432987e90ecd 0x2f0432289fd0c32 0xfa42c1820903fe) (w 0xe360f7841d0816 0xf2635185910cf1 0xf4e2c08a9107a5 0xf241e9859110c1)) (q (w 0x113426584f1071a 0xfa42c08475125a 0x2d7440180b90816 0xd0428180b91006) (w 0x2de05b83a10832 0xe3633085910c9d 0xf4e30a85910c49 0x106616a82ad0439)))) (q (q (q (w 0x108e36085910cfd 0x2de20580b70be5 0x20ba220c1ff0c89 0x2de05b854508c6) (w 0x2e4222c2051241 0x1a7c2a382da8907 0xd0227ac20508ce 0xb9a1a0c5150e3e)) (q (w 0xe322d8c2d70f1e 0x7ec322885d101a 0x160423584ff1242 0x16822e1c4230b06) (w 0xcec02282971646 0x19141ac89fd064e 0x71c0fd81c90696 0x135c49081ef037e))) (q (q (w 0x151c21185c317de 0x11342d8849b0942 0xb5c17383410792 0x2dc24180b90896) (w 0x1a542c886768677 0x126c23588788b43 0x21a42a585f30846 0xf242c185810676)) (q (w 0x120c1a085a10896 0x21ca05bc0b7089a 0x160442a433b899a 0xf4a1a0c2f10b06) (w 0x344065838d04de 0xd0428283a107b2 0xf242d0842305e2 0x204c32a43418b02)))))))) (q (q (q (q (q (q (q (w 0x11d4283820b1716 0x223c16984f1099a 0x11a44a48341174e 0x152c24d88b90b02) (w 0x112c28b854f0496 0xd0605b8413089a 0x1cfc2c183610d11 0x11d425f8327066e)) (q (w 0x230c16c82910382 0xde422682e508ce 0x152c27588b9111e 0x104c28b834110a6) (w 0x5fc1ae438d816e 0x2cf4243805f14f6 0xbc41bc85830b02 0xe341e485a10846))) (q (q (w 0xd0442984eb1022 0x152c226849b0896 0x2dc28b88b90826 0xb5c21b40b78d56) (w 0x13c216bc4330172 0x111c23a84cd08be 0xb5c18882051172 0x11221a0c0b70d56)) (q (w 0x1b7423083410d42 0x2dc16b8311040a 0x200c27a8868816f 0x128438a84f306a2) (w 0x71455182d88623 0x640f483418382 0x79a0c9c3110326 0x21f20c9c1930682)))) (q (q (q (w 0xa1a188c39309ce 0x2d940f4434195fa 0xe360d7835d83ce 0x13bc1c784770621) (w 0x13341e4c4f10e2a 0x1a5c39d865487a7 0xc9c5c644138d4e 0x9941b286a90342)) (q (w 0x1abc33482a30f4e 0x25b42c1857f0c62 0x1a5c34489fd0f2e 0x88c545426593d6) (w 0x1fbc54980770012 0x7fc3ae8aa90326 0x5c40b582650c8a 0x19c422684f702e6))) (q (q (w 0x1954232826d016e 0x18c435782a31612 0x2dc57e83cf12da 0x1a5a132c66902d6) (w 0x99613283658896 0x2cf4353442393d6 0x160c0f08af70893 0x147c4fe893b0d2e)) (q (w 0x24d40d081c50e2a 0x191421182d3059e 0x112c537817302d6 0x5c405b84f704ca) (w 0x108c0ff81928847 0x13020c9c26514de 0x21a2132c1b91586 0xffc2e444239582))))) (q (q (q (q (w 0xef41d5446587f6 0x26c02c81768757 0x1400480e2877b 0xef61de809e8907) (w 0x1c52243c51b10d1 0x1b3c05044c1899a 0x1da42c544f5820a 0x16c60048a968b43)) (q (w 0x16c09880f90141 0x15fc3f386d481f3 0x105423445c384c6 0xfdc415416f82de) (w 0xda61a383688ca7 0x7b2338c1850dc5 0x1cc4d246a180ea 0x85457141b7836e))) (q (q (w 0x1be611d8ada8de3 0x91c12281850f69 0x68e0d1867c8e3f 0x1134520890904c9) (w 0x1cee23b8b2684cb 0x204a39fc35d0019 0x7340504759841e 0x6fc277475b838e)) (q (w 0x1dae22f88d08ecf 0x15d22cac5950d59 0x117c1c9839712ae 0x1c9433d859511a2) (w 0x27e421b4789839e 0x1e2426a857b08be 0x1abc33d87250b2a 0xcda2c8c67b0b22)))) (q (q (q (w 0x27744d245958692 0x1f3c3ea472583f6 0x1e3e14f8b088f13 0x29f23d3c06306c1) (w 0x94c58947b38a8e 0x1ef600483368f73 0x22ea3eac0b91111 0x1f523f3c5830b02)) (q (w 0x26142a947d5890e 0x7ec36986428aa7 0x1f5438a860102be 0x164433b84d517de) (w 0x253c569824b090e 0x1bf4166415f890e 0x92c2a3857d086e 0x2f42243c4a70b22))) (q (q (w 0x191457d85910616 0x28fc23b87e103f6 0x135446884f1037e 0x14ac3bd82ca8afb) (w 0xbbc14b8bd10d56 0xd6446a84370dfa 0x164428d82e70662 0x153a198cafb147e)) (q (w 0x81c0f78331090e 0x1f840fd86450392 0x13c40df8a3f08ee 0x129c26a88d10016) (w 0x1b0c17743319302 0x1bec33182971852 0xcc42ff868100c2 0x2604253800b0c8a)))))) (q (q (q (q (q (w 0x1f840fd820703de 0x6fc4688a3f08ee 0x15da177c4d509e2 0x6444e48a3f0f66) (w 0xcb418588168663 0x7ec17783310c8a 0x28fc23b87e11302 0x135427881bf11a2)) (q (w 0xbbc1988a290b22 0x13c40fd81bf1302 0xbbe26a88d1147e 0xc2e4688b0b1119) (w 0xa5c2bd88d5022d 0x1c2be830b0446 0x23440df8a3f05de 0x260425384d509e2))) (q (q (w 0x164439a415f82be 0x1bf41bc85910592 0xa6c0af8391071e 0x92c0ec87d88447) (w 0x18ca0ecc15f0446 0x164433e866b0fc6 0xe2c26a8a4e8447 0x162a0ecc15f03b2)) (q (w 0x2e6446342ef8b22 0x57e0af81d9084a 0x293a0ecc4db0d65 0x164440b430b8992) (w 0x12ec1a3887c865b 0x2fd452986428663 0x7ec50843598ffe 0x57e0af86888717)))) (q (q (q (w 0xc5e43283170925 0xbc08089a308d1 0x1652080c0590142 0x17444838911008a) (w 0x136e1178676890f 0x26f413280410fdd 0x6e422684731332 0x15f60fb81ea84cb)) (q (w 0xe0e10b8ae70705 0x13c2321c25d0b15 0xab450746c38722 0x1cd60dc86fb83fe) (w 0x27a3bdc4eb14bd 0x1bea04fc06d005a 0x7140eb46fb8356 0x3421047b38526))) (q (q (w 0x1fa65e9838a8fab 0xea23fcc1710019 0x249c3a943a9816a 0x20562468550901b) (w 0x28da40dc1b90fc1 0x128e21b84330946 0xd7224ec19d0939 0x95441248218356)) (q (w 0x15e429c85529073 0x21ec515451b8a36 0xea229cc7fd0a12 0x7ec41043a98776) (w 0x19123fec6450aa7 0x138c37248558716 0x1644376867a8dcb 0xfac1f785c88ddb))))) (q (q (q (q (w 0xfbe2c7884c87d7 0xbba2e4c96d0cc1 0x1cb42c8484d8586 0x2ec1d9812290c3) (w 0xec404080e88247 0x1f8a040c0bb0246 0x247433d40bb8282 0x19cc12a866281d3)) (q (w 0x19a407486ec8763 0x1bb6009867c8767 0x2ce2435c4d50f21 0x2aa40fb81ab055a) (w 0x20fe1fb883e90df 0x20da439c52b0d55 0x167c110487b8b1e 0x2e84317830a8443))) (q (q (w 0x5260a4861a9103 0xd0c2eb81fb1589 0x22361a18bf1056a 0x223e5f882b50685) (w 0x226e2eb81b30685 0x40c08383231001 0x42404481068207 0x10602083688113)) (q (w 0xac444d8bf90bad 0x241a191c34317e2 0x88435283230876 0x223432285d70afe) (w 0xac444d89c90526 0xd0a110c34317e2 0x24741654323876a 0x7bc191829b056e)))) (q (q (q (w 0x19ec5f883430afe 0x113400643238442 0xed62bf86d286d3 0x2e84317888f149d) (w 0xc8c2eb8bf10992 0x104420f87d48647 0x20064468417083a 0x20042a884a10e75)) (q (w 0x175c5f8834304de 0x175c1a1851d0646 0x1094483432397e2 0x175c5f883431032) (w 0x19ec191861b028e 0x121c5d0451d8442 0x146c2e186ac8e77 0x1cec05c846308be))) (q (q (w 0x15fc28e86a5089a 0xc8c30d81470686 0x2fc42eb82210cf6 0x1a2410386c28a37) (w 0x191403080670c06 0x2fc42eb84c9111a 0x28d40eb84be8a3b 0x161c1b086d9064e)) (q (w 0x147419182210cf6 0xde457a844b0d4a 0x113c39d833108ee 0x2fc42eb84c90686) (w 0x75c28d869683af 0x8860dd855483af 0x1f52191c6cf093d 0x7aa1a1c3df15ae))))))) (q (q (q (q (q (q (w 0x6fc0a7449f837e 0x8f43da878b029f 0x18740a386ec8a37 0x10c43b7451d8026) (w 0x205a2e1c35b0d72 0x1ed406f825d03ae 0x1e1c35840df842e 0x37c53785908ddb)) (q (w 0x191410b847711a6 0x7c12089cf0a36 0x75c2c540df8f6a 0x75c4b682ee8a37) (w 0x1dbe43986a68e77 0x191457d82170e76 0x27c412080df053a 0x1cee120821708f2))) (q (q (w 0x11dc199872f15a5 0x6f43f084c9097e 0x8f406f82170e76 0x248c49380e2837b) (w 0xccc17283428667 0x90414e8005042a 0x85c0de8af3094e 0x190a199c0df047a)) (q (w 0x2bec1a1c5910896 0x1ac43d686348e77 0x21cc355867f0d82 0x19142c8873b065a) (w 0x11dc503837f14de 0xccc5f0854f0a1a 0x85c0de804d0362 0x90406f823d053a)))) (q (q (q (w 0xcce0d881d2837b 0x126239dc3c50185 0x153a3c3ca2107ca 0xbba1d5c9750756) (w 0x25c37e478b84ba 0x1c8430340978276 0xc7a3d6c5910cfe 0x642029c00500a6)) (q (w 0x205a026c247009a 0x75c23b825d140e 0xdac41647b58362 0x8ec3da84a1092e) (w 0x140de8217009a 0x29bc2c88645089e 0xb240d141b7836e 0x2f8c0aa84f1073a))) (q (q (w 0x9bc1258385040e 0x13413686450b22 0x1e410b81bd000a 0xf414b829b036e) (w 0xb340d1403f807e 0xd0e1a188018b22 0x1f6c0eb8495166a 0x72c27582970b9a)) (q (w 0x5540d881ef038e 0x22363ff86429033 0x151c2778497099a 0xc0c1d681d7079a) (w 0x2e4401844b08be 0xeb62c880050726 0x15c024828d0665 0x14c1cf89d509ae))))) (q (q (q (q (w 0xc6c40c83ad02ee 0xe1406081b1007e 0x92c11d826d0c8a 0x1341378215036e) (w 0x12610b81bd000a 0x16440d185d31001 0x15c22587b480af 0x13c455581d10136)) (q (w 0x1644125800509e6 0x20b4137826d02aa 0x15c0f7834280af 0x11dc5fa8a0706fe) (w 0x6c40aa8049105a 0x9b4322803f070a 0x6f4026824b04de 0xfe10b81b7000a))) (q (q (w 0x1262c8876f0b15 0x1c243ff821706fe 0xa740c3823b13d6 0x68a01fc1b7007e) (w 0x1362c886790896 0x19143b4859f0d49 0xd1202bc86f14de 0x1d5402bc057042e)) (q (w 0x304a0d8c26d0183 0xcc075835502fe 0x110c5528175022e 0x15ec28c864b12be) (w 0x6843ab85771426 0x1ea413581bf038a 0xa4c0d986470712 0x30402b886f055a)))) (q (q (q (w 0x17ac03d41b78362 0x1ee50b848d01d6 0x1ad428785230a7d 0x13bc3c8849b00f6) (w 0x1acc0db86b90aae 0x1d5c125859f0c8e 0xa4c0d981bf038a 0x15c0d8886f055a)) (q (w 0x6dc3b4407b8182 0x1ee0d8807b0b26 0x1adc2cf8a4d0ed1 0xa4c0df81c500f6) (w 0x19140d88057055a 0x113c06e405790de 0x7dc15d853c80f7 0xb6c0fe855a8183))) (q (q (w 0x1d04216813b04d6 0x4ec22b41b18276 0x79c51a81c105b2 0x7dc1af818704d6) (w 0x7dc52a8790836f 0xa3650b86aa83fb 0x222c261847511ba 0x1abc0fb823b14fe)) (q (w 0x73c3c84333836e 0x7f419982d50687 0x1da435681f7036e 0x6c55041b78182) (w 0x7f60c385cf0496 0x7f403b85e11475 0x61c2be81f70e0e 0xcce1b784f083fb)))))) (q (q (q (q (q (w 0x28d42be8b3f03fa 0x61c0fb85cf04d6 0xd5622784c483fb 0x9841f3873b026d) (w 0x9242818007098a 0x1dc52489ef0036 0x1aac51d85e106aa 0x70c13581fd0a46)) (q (w 0x1c1c0f385cf0382 0x10940fb81870afa 0x9ae2aa89b083fb 0x3cc2c5888b0fc9) (w 0x1da40db81fd116a 0x30602b80c10d5a 0x16ac3f781cf0665 0x28ec22c41b783ee))) (q (q (w 0x1fec0e784f106f2 0x16ac1368a790362 0x1b1a0d8c0c103ee 0xd843cf8287095a) (w 0x23c4ea8111090a 0x18f4360849b06f2 0x23a427784f10cea 0x16042c185d90b1e)) (q (w 0x61c0db81b10afe 0x1fbc0f3805f02fe 0xb6c14d81c1039e 0x9b42d58a790ff6) (w 0x1a940fb80570182 0x21741058a86811f 0xae45e985590c66 0x81458082d50d72)))) (q (q (q (w 0x9b404780570cd6 0x145c55685c28183 0x147c34d8bef0d2a 0xae40e78bd302ea) (w 0x341028b0105aa 0x167c430858f0b02 0x15c04786450182 0x23c32288ef04da)) (q (w 0x201c2c9866a80af 0x2b6c552408f823a 0x105c13940c18e86 0x2fbc28b88a5153e) (w 0x6de5b1882c8363 0x7f6137841d0aa1 0x61c51089ef136d 0x1d8438a86c484db))) (q (q (w 0x1e6405c842086ab 0x2a7c56988270786 0x18c415186ae86ff 0x1a4a1c4cafd050a) (w 0x113434443ad8b1a 0x91a1e6c0570787 0x642b34421837a 0x1bc40e086c8895b)) (q (w 0x147e164867a8a1f 0x1b24005453d8b22 0x1a0c36a86148ab3 0x212a2adc5910592) (w 0x1084121456781a2 0x108615a81de8487 0x175c21081ab0dd1 0x9e451f81de8b87))))) (q (q (q (q (w 0x201435945d38bae 0x35c2e9859f0f52 0x250c2bf86c90ab2 0x167e2eb86e9025a) (w 0x6842c38b930799 0x19c361868e8ba7 0xed4304858703c2 0x77c1cc8a4e876b)) (q (w 0x188431b86090202 0x23d40a381410296 0x1a0412583b50276 0x5fc0df81a10ba6) (w 0x1ba40e2859f01d6 0x175c21085c30c8a 0x2b2c2ac82448203 0x175c210812d0202))) (q (q (w 0xe6609685588203 0xe621dac5871725 0x175c56582450842 0x19ec07482c88843) (w 0x77c15885598afe 0x167e13d87290536 0x4f416482ad0d09 0x15fc15a863d0c4a)) (q (w 0x108412581010aae 0xadc0ef41018536 0x16642cf80d70202 0x108412585d70dd2) (w 0x1ea456888b68203 0x1421081c504f2 0xa3c0ef80d7000e 0x71451f45578202)))) (q (q (q (w 0x175c14781df0aae 0xe622abc7b70202 0x175c08085570382 0x155e1f887488203) (w 0x9e22cfc2b50dd1 0x28fc344836986d2 0x5fc32281c5076a 0x77c2cf828f0342)) (q (w 0x4045f2842101d6 0x77c2cf81ab0bae 0x6ac32285d30bae 0x404075817f0b3e) (w 0x1a02080c1df0bae 0x1dca147c6630abe 0x4fc2ff41018202 0x21da09fc5f70c56))) (q (q (w 0x1a9407482b70876 0x25821dac77310b6 0xed4210c2b10f52 0xed60ef87730276) (w 0x57a2afc0570b21 0x64c2c8415f92da 0x167e03d8a9a8327 0x20f20d1c55f0345)) (q (w 0x10442ea45c3800e 0x3e60b080f88ba7 0x2020cfc2b5033d 0x165c29d408182a2) (w 0x14ee2cb88cc82a3 0x165e16185910595 0x20fa2eac1b903d1 0xe3c18845f78a46))))))))) (q (q (q (q (q (q (q (q (w 0x17fe2968bfc8623 0x15fc1ea84f90a81 0x7bc2cb44f98b0a 0x16142bf87d68c57) (w 0x191e0c086ee8c7b 0x10860ef84210ee5 0x1a9229cc2b10a71 0x161423086ad0aae)) (q (w 0x14342108a590496 0x175c1e785390a2a 0x71445b442183be 0x25840df84210a73) (w 0x1b5430d442183be 0x1dca340c6ad0c97 0x158c3b244218842 0x1ab40ef85d70ebe))) (q (q (w 0x27fc32f456387d2 0x158e2b183a10202 0xb9c2bc8353147d 0xd4e28a84a5056a) (w 0xf3c2bc83a90529 0x175c0ef87730a2a 0x1dcc0ef8563056a 0x77c38d86ac852b)) (q (w 0x156a14ac5d7052a 0x89424e43a98f12 0x14fc2a082c90626 0x15e2252c2cd1026) (w 0x11fc17b455b856a 0xbdc05183d885ef 0x16d45df82130002 0x16742d385cb0bda)))) (q (q (q (w 0xb340ca822502fa 0x34436588130592 0x65427c400184aa 0x8dc00082cd07ea) (w 0x65415540019026 0x8dc16482cd044a 0x12920bec0d11026 0x84c05183d905e2)) (q (w 0x17b42db83ed0a26 0x6542ce85ad09f2 0x204c11b82a5059a 0x48406885850ab2) (w 0x175c27b857f04aa 0x9ec0ef8561076a 0x19ec08086550ee6 0x15fc0be82950842))) (q (q (w 0x77c2b083b50b0a 0x19ec12a877304f6 0x40432a82950842 0x19ec12a80d10002) (w 0x1dcc13d82950caa 0x4042c2857f0842 0x15841da85d709ee 0xb7424e400183be)) (q (w 0x17b423a851308f6 0x674286859d0a0e 0x13dc2c285430a82 0xb342eb81df0ac2) (w 0xb24152857f076a 0x1272051c3b50afe 0xb241668313054a 0x11d423d817d8a7e))))) (q (q (q (q (w 0x15fc284850b0a1a 0x28c2eb83b50b0a 0x16f40678212844b 0x16d42d68195046e) (w 0xedc28985e70bd2 0xb2416682a502fa 0x13dc2c2857f08f6 0x77c2b083b50bae)) (q (w 0x1dcc13d81010caa 0x1c1c3cd40a38146 0x5f60bf81810c8a 0x7bc0ce859b0b7a) (w 0xb3429f829b054a 0x13dc2c2857f0592 0x9ec32a8121076a 0x1a9c11283a70ee6))) (q (q (w 0x28c23a85070a1a 0x175c08080010d2e 0x33e0808655019e 0xb3414d81ef02f9) (w 0x1a9c06782370592 0x195411283a70146 0xed42c2857f0ee6 0x175c08080010d2e)) (q (w 0x95432a40a38242 0x2cc2051c0a30202 0x77c3b98631056e 0x1dcc15b82930146) (w 0x1ec051863103be 0x28e2eb80010d2e 0x1a5c22780dd0a71 0x1dcc4b085d70002)))) (q (q (q (w 0x28e051867b03be 0x15fc14d82b10a3d 0x2792067c24b0ee6 0x102c0678b83087e) (w 0xd4c3b28b051246 0x1ab43af851508ea 0x21141da80a30ee6 0x175c000869703be)) (q (w 0x33e262858a8147 0x3ca06ec0570896 0x3740eb81df0aba 0x79c0c3888a81bb) (w 0x1aea0bec1f7035e 0x19140fb817d12fa 0x37426e84e109ca 0x37602b83cd08ce))) (q (q (w 0x5f6356858d0d5d 0x163430540dd81ba 0x131c25741958c1a 0x171c2ed85e308de) (w 0x15fc3d3837d0102 0xe8c02540818b06 0xc12f85bf0246 0x9c040832b0652)) (q (w 0x250a001c3f70196 0x43c57e86690562 0xbac17882f30006 0x1aac1fb88bf10be) (w 0x186c31886030d52 0x5c409d83cd0d2e 0x158402b817302d6 0x24ba001c58101ba)))))) (q (q (q (q (q (w 0xf341b0832708c2 0x9e06e858300ae 0x132416884610af5 0x37402b83791742) (w 0x15c2258003004e 0x13dc1a280dc8007 0x1e5c34b40038006 0xc356402786c6)) (q (w 0x1b541258b008007 0xaec2bc404b8c36 0x11840b8804b0a1a 0x1a5c00180dd00ae) (w 0x1dca001c0570896 0x1ab2025c101042e 0x61c43540038006 0x18c2fc81ff03d6))) (q (q (w 0x374001805f00ce 0xe02b83cd02e6 0x19d2040c1f70105 0xb62041c6730b1a) (w 0x37600182051432 0x112c272817d019d 0x230c07980dd0c8a 0xc02b83cd0ee2)) (q (w 0x37657e86688007 0x1212080c1ef06bd 0x48e35a88730dda 0x2a8a0b5c8c50005) (w 0x81400185ab039e 0x2e2001c05702d6 0x200c2a780578a2e 0x73c0e384f10726)))) (q (q (q (w 0xa1439085fc82d7 0x16440bd8131021e 0x68c006885d0416 0xb9c36e86450006) (w 0x342aa80c314c6 0xa6c52b8517140e 0x71c27881cd0382 0x8640b582c1039e)) (q (w 0xc5e9885d0d36 0x26ac1ed87d482e7 0x116c358419d8a0a 0x116c43c868a8427) (w 0x84e5fa82130a62 0x4ec09880451519 0x10141e286970426 0x11d425f83670dc2))) (q (q (w 0xde42c8819d08d6 0x4c61f486450006 0x4c2029c03d00a5 0x126c0e681c10d9e) (w 0xb040e781c709e2 0xc5e9869b02d6 0x4c625381730a9e 0x10c2091c1230d61)) (q (w 0x11541f483e70a76 0x6f42c88a450756 0xc0d185d7042a 0x90c0bf8afb0246) (w 0x253414d800d0c8a 0x2f4c12186990566 0x112c3ff878a8247 0x234c2eb8123071e))))) (q (q (q (q (w 0xde4098894d08ee 0x73c0e3800309e2 0x13bc24d8bd310ba 0x2042091c1cf038e) (w 0x1a6c098c7530646 0x2f4c0e38123056a 0x1b643584123839e 0xc11685310e2e)) (q (w 0xf6c34b826b02d7 0x1b8425f84750a0a 0x2f4c29b80030b22 0xfa41bc81d50382) (w 0x13c423184ef0a8a 0x1b6a0b9c1cf038e 0xee4015850900d2 0x13c4231836f02e6))) (q (q (w 0x73c0e384ef0a8a 0x7044d281e7030a 0x71c0e781230262 0x676531807682e7) (w 0x6f61f382410a15 0x6142a785170339 0x6f41f18a708427 0xd8c34641bd8a9e)) (q (w 0x162c298816b07a2 0x6f434b80030b22 0x88405c84750ffe 0x1c0c19982130e12) (w 0x14dc0b9854f0a2e 0x79c0c281d517a6 0xde40e089a500be 0x73c091813109e2)))) (q (q (q (w 0x2b6c0054131838e 0x614098821715ca 0x48c0e381c103ce 0x85401f800a8263) (w 0x12f41b787fe82d7 0x1220b9c4f108ee 0x11dc25e81730bae 0x73c00189a50262)) (q (w 0x2f4c09181c70382 0x1eb429882ee8093 0xa1c0d286a88247 0x1c3434441738ee6) (w 0x2fd409141bd8d52 0xe7444380f30d2e 0xc24177412385c6 0xc7c0bb80fd01e6))) (q (q (w 0xb941718123073e 0x142207ecbf509e2 0x3f41d283e70be2 0x10427785490a8e) (w 0x13c45468005060a 0x9fa07ec2e3097e 0x73414d80fd08ee 0x71c001804904de)) (q (w 0x1265e981c1039e 0x166407ec47711a5 0x12fc54680450092 0x71c2788bd30382) (w 0x70425f8367039e 0x19140e781c709e2 0x12fc2788041134a 0x1060e781c1038e))))))) (q (q (q (q (q (q (w 0x19a43bc8afd02e5 0xc024c3cf009a 0xc02486448247 0x1b1413186208093) (w 0xf7c0d2824b0ea6 0x157c0ac82870592 0xf3c026804b0896 0x19a457e86eb0006)) (q (w 0xf3c026844b1352 0x12632280490006 0x130c38a815d0d59 0x208c2b781ef08ea) (w 0x2bf435782cb0592 0x183c2c886690ef2 0x15b2026c7730586 0x2db4151820d12c6))) (q (q (w 0x19541bd840107f6 0x163c344861b0c62 0x163c22c8457061e 0x19ec00186a50d5e) (w 0x18720aeca4509ee 0x19a20b9c42d0fea 0x1340bbc17302ba 0x1262026ca450ee6)) (q (w 0x11cc529420d830e 0x88654684be8427 0x6bc38481fb09e2 0x19142278225899a) (w 0x97e227896709ca 0xd2c265833110e1 0x113c12f8688852b 0xb94227890c84bf)))) (q (q (q (w 0x26f43ed82968547 0xaae45a86ac854b 0x77c3b482b78b16 0xa8c4b4825f0896) (w 0x7ec38342c191e2 0x22840c3800b05a3 0xb04225800d0b72 0x1dc13a808885bb)) (q (w 0x17042c54089936e 0xc404a882e85d7 0x123c50e8109020e 0x2405783e70112) (w 0x342dc82dd13b2 0x22744d582e3089e 0x14141e5844b12d2 0x1682018c2c1074a))) (q (q (w 0x25a412f80898a9a 0x25615181df0896 0xdc09c42dd91e2 0x276a08dc11f0236) (w 0x16e40c3878704f2 0x186c414866885e7 0x191217bc1a30d5e 0xb7435682f705e6)) (q (w 0x23c4225844f0062 0x5da018c2c112d2 0xb0c0ef844b089e 0x9dc2b4804c82ef) (w 0x112c4b4807b089e 0x23c415185050796 0xc400189d91132 0x15b417542dd874a))))) (q (q (q (q (w 0x2cdc14d81df0ed2 0x2772175c00302da 0x1dc2be81e9091e 0x291400681f705d6) (w 0xf9c16e800d16ce 0x27640038009015e 0x112c22780310006 0x25a447889ab04be)) (q (w 0xe94282850d113a 0x112c35282c10546 0xc410b80948063 0x186a018c8f1113a) (w 0xabc01440958916 0xa8e09d8013085a 0x252160c2170bb9 0x1da437f8385148a))) (q (q (w 0x1ec61440958896 0x15141f34095812a 0x14042a742dd8a0a 0x9cc175c2dd07b6) (w 0x38424989df0df6 0x22aa070c21b042e 0xf7425085b30df6 0x25610b809501c2)) (q (w 0x112c04a87e90019 0x15ec0e58a1081c3 0x28742b2886d056a 0x2fb437d889102f2) (w 0xc403d8385053a 0x25437f844b001a 0x25622586a501c2 0x92c12984190cf5)))) (q (q (q (w 0x82c59681ef0462 0x92c17540e18192 0x113c11c82310e72 0x85c06480e10416) (w 0x12640bf84930436 0x7430d82170caa 0x3432283010932 0x25622580950b72)) (q (w 0x38628583e1130d 0x1482118c2b510ed 0x254283823101c2 0x91204ac03100f6) (w 0x59e001874302ce 0x1534225833f0b15 0x112c1f181670146 0x133c13f857a82cf))) (q (q (w 0x142c0708a1702ce 0x19a2070c25f00f6 0x73c07981370712 0x6d401d8761099e) (w 0x5ea01dca650fb6 0x4dc09c803d0136 0x72c0e884e70092 0xc225800d00f6)) (q (w 0x112c006804882cf 0x5ec10381d285d7 0x59c09b81390086 0xc225800d00f6) (w 0x17f2021c2eb00aa 0x7cc2788a63037a 0x14c4e641678596 0x73c0b3813b029a)))))) (q (q (q (q (q (w 0xbac021829b038e 0x2aac01d81a30abe 0x62c00580310186 0x12640c3800d0c8a) (w 0x124c1d3821d0006 0x254070820b07c2 0xee227844b00f6 0x71c3b0873305d5)) (q (w 0x13542bd82bf0382 0xf94123404380f6 0x14e24a84990a8e 0x59e1ee848f0aa1) (w 0x59c0f9c2dd0925 0x141402982410476 0x14c021852080a7 0x141407080950062))) (q (q (w 0x2c0c33440438076 0x71c3b981e70c8a 0x15ec14a829b0382 0xb9c105878d09b2) (w 0xc403d844f11ee 0x10c4ec80a91132 0x14e01d80e1012a 0x634468819d0fdd)) (q (w 0x238417384d30af6 0xc403d844f00a6 0x10c4ec8009000e 0x1c12029c0950076) (w 0x27c40c6848f09ae 0x21b447282e703e6 0x276400380af00a6 0x254070803b0086)))) (q (q (q (w 0xd3425d403b8062 0x1de41a0404386ae 0x113c14a890c80a7 0x386292881e812b) (w 0x9e43c8877f0019 0x70c09b804c82cf 0x1c1c0f3811f0382 0x5ec4e68122833b)) (q (w 0x48e001807b0896 0x1244e687cd0235 0x68c5f786fd02f6 0x9bc061819d0c8a) (w 0xc403d844f02ce 0x112c2af80950076 0x92c07080031142 0x4e40244167848e))) (q (q (w 0x7240e3820702f6 0xc03d844b03f6 0x112c0fd800d0186 0xf601e811e833b) (w 0x254018819d02cd 0x5ea0b3c0e11142 0x7ce001813917de 0x1540bd811f1399)) (q (w 0x4c40f9429580b2 0xc03d844b052a 0x8f445080c301c2 0xc41f1886d0a16) (w 0x132098c16701b6 0x4c4026c44b089e 0x254070816701b6 0x9041f1850a81c3))))) (q (q (q (q (w 0x13604a804c8263 0x1c641928501014d 0x9bc2e9884f0822 0xec018844f0a42) (w 0x112c00681850262 0x6b43e140a781c2 0x41c08481790126 0x1414005823b07b6)) (q (w 0x340c280a70a0e 0xc422580c5009a 0x38409888a10006 0x8ec3a282b6809b) (w 0x77c01d825f0a0e 0x384225855f012a 0x140418c83e68127 0x9bc42784110e32))) (q (q (w 0x340c280930a42 0xec018844b089e 0x1fba049c0e10262 0x29e09c89cd007a) (w 0x7a409b81ad023d 0x214414a81f90fde 0xa540c280a702f6 0x2fbc09140a78006)) (q (w 0x29c322819104c2 0x112c04a803b00f6 0x24c061804d01c2 0xd0a062c8a10062) (w 0x6441308137038e 0x3140018295014e 0x112c02680930186 0x228401d803100f6)))) (q (q (q (w 0x7143b3404d81c2 0x642049c2b30dd2 0x24c08c811715b6 0x2f9429082450a8e) (w 0x4c4026883b042e 0xec01888a101c2 0x77c45e858a809b 0x79c0e082d48127)) (q (w 0x29e006827103ee 0x316003800900ed 0x386357858f0d49 0xec12f844b0126) (w 0x532026c04d012a 0x271c4354093801a 0xec03d82910a2a 0x20443c84095809a))) (q (q (w 0xc403d84d5033a 0x254450804d0076 0x4ec09a89a88063 0x2561d8864c8077) (w 0x113c02688db0061 0xc603d804d1852 0x136061817b0271 0x2a3419b82e10951)) (q (w 0x113c0e585d1008a 0xc423a8a31052e 0x30c23982c08187 0x13fc2ad825f0896) (w 0x132061c07b0062 0xd1c1a68ac312b6 0x153c491840509a2 0x2a32026c44b04e6)))))))) (q (q (q (q (q (q (w 0x74c27884bf006e 0x13410284cd006f 0xa5c10b821b089e 0xe2c225800d0186) (w 0x13603d803109fe 0x101413982051061 0x11d44348a9f0942 0x30c1c5800d009a)) (q (w 0xc427f82170896 0xa8c51a845a809b 0x13c43b4809106f2 0x11d400681df0e2a) (w 0x6cc0d581c5037e 0x85c12f844b009a 0x1ec01884ff0ab6 0x1dec00689a0809b))) (q (q (w 0x11d438a84f109de 0x16440e781c70516 0x1ec27f855b148a 0x13415682b31352) (w 0x13c2048c44b0062 0x1e442a784050dc2 0x1e7c1c6800d04e6 0x71c0e7809108e6)) (q (w 0x13fc10b804d055a 0x13c2026c0310896 0x73c3cf8045151a 0x113c0d98293038e) (w 0x22aa048c04d0f6e 0xac00681bf1062 0x20b40d887e90526 0x112c2278bd30942)))) (q (q (q (w 0xc40488475009a 0xac15687b28057 0xc40488475009a 0x77c12f844b0112) (w 0x24403d804d0462 0x2261bc882c8057 0x1ab43fb82a902a1 0x116422b8379105a)) (q (w 0x291435281df0d5e 0x30400686450346 0x157c4b887271352 0x1edc225802b0006) (w 0x11d403d804d0462 0x5dc015c0310122 0x29c1388814809b 0x2bb2048c44b0822))) (q (q (w 0x1da452281f7091a 0x112c01884750122 0xd04092858a814f 0x3cc0f381a10cd2) (w 0x101c45440c18ed2 0x29c06040c387b6 0x7dc015800304be 0x112c01884750122)) (q (w 0x9417c404d809a 0x1d342d285c5009e 0xca421383ff08ca 0xd8c22c845b0656) (w 0x186c1c080631082 0x1aa434486af0c06 0x2d9c070802588f6 0x13409082b91592))))) (q (q (q (q (w 0x112c22783cf08ea 0xe32026c03104be 0x134352404f88e6 0xc422581f7009e) (w 0x1784012404d8006 0x19a42c78a8102ba 0x11d435286a90d5e 0x21ea012c0f30586)) (q (w 0x24635286af117a 0x29e32685330cd9 0x112c07980030121 0x191401284730d12) (w 0x113c1e7804d001a 0xac018825f0896 0x17843a08092809b 0x11c400540918276))) (q (q (w 0x79c00c80690922 0x3406187ef06ba 0x704396800304e2 0x2440c7820305b2) (w 0xc4026813b0896 0x112c026809102e6 0x24e2258172809b 0xd74060c1f103cd)) (q (w 0x7040e78093001a 0x2440c7820305b2 0xc018844b0276 0x2cdc57e87f08127) (w 0x3140bb866902da 0x1c92061c0f3089e 0x11d4061857d091a 0xc410581f7009e)))) (q (q (q (w 0x134001802b043a 0x30e0798388809f 0x193430980a70fd5 0xb8401940a78186) (w 0x1e7c54683370136 0x2400382d5039a 0x92c39681750406 0x1f40128473014e)) (q (w 0xf3c027800d0c8a 0xc412f844b089e 0x87400480070416 0x24c001802b009a) (w 0x191425f80248067 0x74402e81e9066e 0x3140b182d30386 0x178409981370ad2))) (q (q (w 0x2a404980330572 0x13410e80090166 0x1ec225844f079e 0xc015803104be) (w 0xbf407883e6804b 0xb54173827701fe 0x72c27e851908ea 0x15e45c184cf09b2)) (q (w 0x9415d87310af6 0x96018807b0006 0xce0e081cf0181 0x112c006897708ea) (w 0x1ec4e3807b0062 0x1c5412886ac809b 0x1954334867b0542 0x7ec23a86a50d5e)))))) (q (q (q (q (q (w 0xf9c2038830809f 0x123442883a701aa 0x13c52a81890922 0x112c006847503f6) (w 0x1de42b786ae80bb 0x1644522867b0cd2 0x1dcc177407d8ee6 0x3d407b85510a9a)) (q (w 0x230403e8137026a 0x7a4246805d018a 0x130c0e281d114aa 0x7ec23a807b009e) (w 0xac012800d009a 0x113c225825f0062 0xc423a81fb0066 0x34112844b001a))) (q (q (w 0x19ea019c44b089e 0x1954334861b0e1e 0xac28e86af0b22 0x13622580250066) (w 0x133c2bd81c710d5 0x13e03d894908ea 0x150424d850d058d 0x1ab42c884010a86)) (q (w 0x14a4426405d8a9a 0x17430a86110c46 0x1e2402784730ee6 0xcc02680311292) (w 0x1ec12f802b004a 0x2362019c44b0d4a 0x122026c35f167e 0x22d4380804d12f2)))) (q (q (q (w 0x1ec4a482790d5a 0x1362c88a748093 0x1dcc23981bb10b9 0x1342bd81c70b16) (w 0x9142f5859104be 0x252413c894109fe 0x1912024c04900f6 0x7540d4404d844a)) (q (w 0x17ac105803510ba 0x96c0cc824b0336 0x564143828516aa 0xd615084750956) (w 0x1674215842705d9 0x664125819b0ec6 0x44c1508b5504b6 0x1c0435386ad006a))) (q (q (w 0x1a2435786690cf6 0x12ac07985910d4a 0x147402484750c36 0xbba01ac44f0896) (w 0x12412f803501e6 0x7ec5c485ce806b 0x1014452404f830e 0x13c32281bd17de)) (q (w 0x19a422786ad0cf6 0xd7a027c6af08e6 0xbdc322405d83f6 0x13c29b827900ba) (w 0x12401a86a50896 0x14c33440358896 0xf9c07d81370cf6 0x6840e181c10602))))) (q (w 0x7ec38381e70016 0x140c10c803d0aea 0x276c3b989b709fe 0x11cc59f81870e86) (w 0x36c225800d00f6 0x7b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,128654806835287),(1,1581239),(6,15033811097),(7,626472924513693461712236642456),(9,105563317608481),(17,136904970133649),(18,16309215425),(19,8486466104705159913486),(20,9150454358654328242328),(21,16309215419),(24,16309305559),(25,16309215414),(26,73450619331777671984504984),(27,71335294254822653940809883),(28,66497229585940075653529739),(29,67707963330606158870315041),(30,601708682934567747385434759321),(31,9298280512273448853643),(32,1121525514127253687),(33,129207784546445),(37,133606367748219),(38,15772270638),(43,1121531013698953425),(46,127005942538415),(53,73450582433781526690152601),(56,1008923976020402319),(60,113261375783055),(63,33550089841283958229434394),(64,106114617442446),(65,1135043458022514746),(66,113812138492049),(67,129205166907537),(68,16711999569),(69,8707921661966729691274),(70,14026924169),(71,74962034901242087692312619),(72,123158255607841),(74,9150449853955188408377),(75,67706930240855147390500897),(76,864776900026572833),(79,62870636662092568835793031),(81,15704932475),(82,65289816507427531120648328),(88,116010826260627),(91,136904298209394),(92,15101231313),(93,576496490391207965),(98,113259563843727),(103,1117010363922989166),(108,510089329938156972324191330336),(110,12483526683),(111,9187320822455002652810),(116,12886179873),(117,1094477526070509718),(118,127007620407462),(119,534855084482396676455188258830),(121,16912957563),(124,4462667441652123926058495919726737),(126,133056679428283),(128,1040432681274695729),(129,66800678634040638034854036),(138,9298276038911934242894),(139,10470252679),(141,66497856892333821424468114),(142,9150639005139001606187),(147,136355683942519),(148,12214788183),(149,1117021364273741935),(150,1094478076094898315),(159,105563586428961),(161,1135035762783256687),(162,10201727009),(164,10201341985),(167,824256050333147271),(170,105563586494497),(173,8634098644228005576842),(175,139104932790350),(181,9298280512273448853638),(183,8302025739450220486801),(190,16913465473),(199,123155772473377),(201,136904298471553),(202,1135043455203942416),(207,1139547061408456886),(209,1008911881928704047),(211,32340684347767820887670790),(219,136905507004641),(235,1982587),(236,1053965465556934752),(239,16913350779),(246,102816082608270),(250,4722659247084745785361),(254,1121523865665069209),(262,1040455772025577647),(265,133606435250351),(272,8707921663616131350666),(273,67706930285898837292154912),(274,15772270767),(275,626468691907909913549509951520),(279,9150512902143969075257),(281,517946396499173414),(287,1121523315237912727),(289,1121499123901980838),(294,126458199982199),(302,133056343752823),(303,1761391),(304,12483518599),(306,8966176092743968186543),(307,15570804912),(308,4427506839406015479832),(309,76170960747889310552817782),(310,8523413693231168676015),(319,129758144512189),(320,14362787863),(326,1135043460707270770),(327,1053947878404218944),(328,1099011914909302966),(332,833236304170287152),(334,102816082608267),(338,8670987641421590651050),(339,56826413369847950113816598),(341,16644882551),(350,56825417187140972361957516),(354,105563586043937),(360,11745411211),(363,139104932864221),(367,64684615475634795948392512),(375,105561304514670),(387,106115422748817),(388,15436791927),(389,1139539912368390332),(390,837755299107913761),(392,1058474020705149137),(394,103366643802259),(395,8560329705974331482318),(396,1049465170840576134),(397,1135044011537080521),(398,134702188167317),(400,75264635291046463315312792),(401,14832836784),(406,8634112159971669884975),(408,1062978719844016334),(413,15772287178),(415,16644833409),(416,702628616106106922),(418,16980525249),(426,73450951445219795627081834),(428,1035952172934488142),(430,1035927981665935530),(431,1040432681274704047),(434,1843286),(436,1117006519927775406),(447,9187518997881372934296),(449,8965959894120512315530),(450,12550643851),(451,1117010365802012700),(453,12617998511),(454,1058472368484516015),(458,12214788211),(460,8965964399369407094918),(468,614076294640189572301501988896),(469,1121529362283692178),(470,1117005965943611470),(471,918844285683703957),(473,105565599793208),(478,554660008826812765283393061000),(481,1843278),(484,9187568549575324868784),(489,1121529363894640816),(501,1837521980254511180),(503,563003285641101341),(508,8929093429770149347488),(510,1053948423999258730),(513,139104932561010),(516,8707800018038217433120),(519,119311441690777),(521,8486466144289189126191),(522,123709622419609),(529,9298280542513240146131),(532,1135009369269649518),(534,85772108308513),(535,106115489833105),(539,139103322218696),(540,127008694313117),(544,12953460782),(546,136903426441409),(547,133605831188693),(548,1035875748420378638),(577,117657945956491),(579,1139539912166957233),(591,96218744406158),(593,1139537714419048624),(596,1117022465396703432),(598,1094477526070321287),(600,8375371309099063795754),(608,136904970133680),(610,16644751479),(621,9150512907648506642489),(623,481917598876090382),(634,4482848325663525781442146834940040),(647,102816619356307),(648,11677851751),(653,133049497862254),(654,123158188458017),(670,105557143257120),(681,126456388042927),(683,4464643554371925893176),(684,864776898616983608),(685,139104597278907),(691,4353895520541424082999),(696,11677851755),(712,1572993),(714,121509860958346),(715,35738154827808),(716,1094477526070542490),(719,134156727894237),(721,16241320023),(724,1139544312159625399),(727,1842007985816403997),(728,96768768565387),(733,1135035757548716142),(737,8486344547653704138899),(740,1121502422302162998),(742,1090000867430719627),(744,15772238001),(746,1058448728581857422),(748,1135030265225158734),(751,616563963295284832341723578512),(754,436896997308817433),(757,118209782145162),(759,8523350641186648252554),(761,1099011914909532372),(763,4464630027628312977433),(765,8486322008206566809616),(767,819718360006320198),(780,117659959230487),(787,106115221364881),(789,97311141625888),(791,139103993143472),(796,8929061886975671803965),(798,4538444041465041969177),(799,9298212957725321977899),(801,8929260077246053302382),(803,4464575984431777832985),(804,1058470170803527819),(805,5608386725688245936184),(809,62868607263499143944077337),(814,1053959973032124502),(819,8965964399368870273158),(824,8670811988390866698375),(832,9150269678079827435576),(845,8929260061856649109678),(846,8634040080387332194393),(847,15570837664),(848,932347938948300935),(862,9150512881256066572303),(865,129756265054353),(869,47832514355238),(871,14832836817),(872,495422350444281873),(873,4722659247634904252433),(874,4722911482202070384665),(875,1094503917638443206),(878,14832738480),(879,1040455772629557383),(880,119311240405195),(881,1058448728514674830),(882,463901001410535466),(883,828762948495417479),(884,1094478076094898346),(887,544983387358937113),(888,842273747041968275),(889,136354878636151),(890,136351656632407),(891,136353804632183),(892,6899915550115495207051),(893,12953542831),(894,123158188392481),(895,1094477525801844870),(899,96768768655499),(901,1139533863980589209),(904,563003284097818680),(905,139103993397456),(906,136905037242544),(908,1121523864993988761),(910,139103993348298),(911,6899911046515867697290),(913,103366643802266),(914,15570690190),(915,102814874558598),(917,576496490189807633),(918,12953518240),(919,139103993274572),(920,139102986444960),(921,1040432131049119914),(922,129205569806511),(923,8928755588870737018902),(926,963875885588340800),(927,8486511180290295414937),(929,1040432131183337622),(931,9150593972441799458873),(933,4612231018861271253048),(935,1117010367815278650),(936,4722911475606074622008),(937,1139547611231617208),(939,103366643826827),(940,517961789863297079),(941,936852637080494216),(942,106115490054319),(944,1094504467595583658),(946,1139547611231748312),(948,138555109933185),(949,139103322218685),(950,1117015865105063990),(952,16980123808),(953,15704998011),(954,1044962120432017583),(955,1040432130981970062),(956,1134992872366907451),(958,927847088032440384),(959,130303940485286),(960,114361021882534),(961,13960077478),(962,1035945575864721494),(964,1116998272919207993),(967,4243043903368260198426),(968,136355281420464),(969,1053944577587634200),(970,1035913683047768091),(974,1058456975657287850),(975,15772238013),(976,4612231017210057261081),(977,941308952808382478),(978,562985691307573277),(980,106115489947808),(981,4501523500931586908186),(983,126456051392551),(984,103366643761203),(987,12550815898),(988,4243043903368260165654),(989,531455546046595097),(990,113263389532307),(991,6161744005855072501830),(992,9150454357005060808861),(994,1135033563760001135),(995,4501523500931586908202),(996,1139547610560602333),(997,806209208243904534),(999,1116992773347090489),(1000,69823804902845401987997718),(1001,797207507151290400),(1002,8265118743802991411374),(1004,14228791503),(1005,129207784136843),(1006,1053968769125048378),(1007,1053968767111782428),(1008,139103993348266),(1009,4722659249284775673885),(1010,15705358447),(1011,38992100915651085727359055),(1012,136904701337775),(1013,531455546046693401),(1014,35667554821614120783503385),(1015,12685009038),(1017,129757875929289),(1020,106114550341785),(1022,126456388042798),(1023,128658297176175),(1025,136904298930380),(1028,1053965470590263392),(1029,4058639506978097152017),(1030,9335174031208602861721),(1031,8486326530506415587462),(1032,1139547611231781084),(1033,47832514355250),(1035,8634112124787297796143),(1037,1139539913509134511),(1038,73450729886136376067539078),(1039,1094498968359362743),(1040,1035930730847666351),(1042,544971293066723360),(1043,136904701509808),(1045,62868607263499693699891225),(1046,16711999696),(1047,1900752),(1048,127557913182384),(1049,133605495578802),(1050,531478088182710297),(1051,576527830432210991),(1052,544971293066715168),(1055,4464643538427195088921),(1057,8966135550998922846354),(1059,56825306493165181198278796),(1060,70424282919606135317782607),(1064,788210208870621318),(1065,1121530463540412625),(1066,12617998382),(1067,4722911482202070376473),(1068,576527829895536727),(1069,12885696545),(1070,1035929081647349934),(1071,531473140380385305),(1073,73450914556265487358607560),(1074,8560329705974331457736),(1075,113811735830663),(1076,136905574113496),(1077,139104865796272),(1080,15839396011),(1082,1053968769527701568),(1086,1062978719843991756),(1087,1139544312227045589),(1088,139103993036976),(1089,106114683740217),(1090,15839133801),(1092,136905037242576),(1093,136355214311599),(1094,73148646198857137004740730),(1097,102816082534554),(1098,48384350666807),(1099,15772016782),(1100,133605830647955),(1102,133605831123122),(1105,1040428282691068039),(1106,1121529913381945557),(1107,648588719448064047),(1110,8707800018038217441312),(1111,69520134529876093897367686),(1112,1139539913509290188),(1113,8597223194669492920498),(1116,1121529913382019285),(1120,792729753094414482),(1121,12953542816),(1124,9187519004480456212680),(1125,15772483760),(1127,1062978719844114637),(1128,16980246717),(1129,15772434619),(1130,139103053611165),(1131,9335115477815303315601),(1133,139103993348302),(1135,127008761258182),(1139,15839338695),(1141,76171477315286115515269330),(1142,1094504467595583690),(1145,76170591479681533975470112),(1149,571983612963129092403693584416),(1150,8707921672962987114699),(1153,8929066404873044705419),(1154,139103993274569),(1156,846779546028187787),(1159,15503851721),(1160,139103993028762),(1162,9335142501613433372873),(1163,1094477526137757862),(1164,576527830633791575),(1165,8929061901822569136274),(1167,139103993299132),(1169,136903762043084),(1170,1121523315976560841),(1171,136903761952921),(1172,1121502421899804825),(1173,9298280542513240187096),(1176,1121523865061171353),(1177,9298212981920081379446),(1178,1089974476467519658),(1179,842273746773524627),(1181,15839133777),(1182,1094503914685292727),(1183,129757943038097),(1184,16980541660),(1186,6493974576207536177288),(1187,16980541628),(1188,139104933011676),(1192,1139544861982793937),(1193,1058462474557808840),(1194,1121524411998199942),(1196,139104597401788),(1197,15772287121),(1198,1053955575388168256),(1199,123160135016604),(1202,927847086018904097),(1203,15705161839),(1205,109962371137673),(1206,16980582593),(1207,13960224928),(1209,1044962121035997319),(1211,16980345020),(1212,16980344989),(1213,8965964399369407144070),(1214,1040445875414237359),(1215,1040445875414229137),(1216,16980443344),(1217,15033958433),(1220,1035941176878686272),(1221,9298280542512569057464),(1222,15436726383),(1223,8375353294700285845542),(1224,1053955574717079606),(1226,563003285641371677),(1227,136355214311470),(1229,4722803379867624931353),(1230,1761376),(1233,123709890822301),(1234,11745443982),(1236,123158188490785),(1237,133605831155925),(1243,11745411214),(1244,96218408689806),(1245,15839396015),(1246,1058470171071824010),(1248,68727597850734),(1250,8117414157133615882380),(1251,16980345009),(1254,990879889489084564),(1255,136904701427878),(1256,1121523315976356014),(1257,136355281420463),(1261,1040432681274695830),(1263,8523413684433464967302),(1265,15772434634),(1267,8596714223584733315110),(1269,12953542840),(1278,113259361722383),(1280,544750442702745451429784289418),(1283,15772434602),(1284,14362787959),(1285,1099011915513610422),(1288,103366643810479),(1289,1139547061408858300),(1293,4722803382616336891921),(1296,8523413693231168536710),(1297,130304678707370),(1298,1094503917571063974),(1300,1139543759182545066),(1302,139104865796271),(1303,139103993348271),(1311,1139547611231781052),(1312,8670987641421523443850),(1313,138553297805468),(1314,138553498763357),(1315,1040445325188653191),(1316,96768768532615),(1318,139104060145840),(1321,15772434607),(1325,15503990985),(1328,4538335941879778517017),(1330,133606435250378),(1331,7896161342680993431751),(1332,6863017556168821358738),(1345,9150548930944343949422),(1346,563013179299782685),(1348,9150454358654328373400),(1350,114912791191690),(1352,9298194954321929101383),(1353,101167351849095),(1356,1040432130981437511),(1358,1139544312159985871),(1359,136905574113464),(1361,129757473013921),(1362,85772310077578),(1363,129204428857510),(1367,941366132379713688),(1373,139104865894588),(1378,1058449279075877039),(1381,1094477526137757831),(1385,136904701575352),(1391,11745444006),(1397,1040432681274720431),(1399,4722911471757045719072),(1401,1135044011537268920),(1402,1761358),(1404,1139540461520126128),(1405,128658296397871),(1406,10469466139),(1407,9335174031210079502548),(1408,16980123832),(1412,517946946456313882),(1417,517946396499173398),(1418,8633913996085943459883),(1422,9150620988537844391975),(1427,139103993348283),(1434,128656685785135),(1438,463918595744325646),(1444,837770698042949747),(1446,932341891634380939),(1447,8523413693231168536719),(1449,1121530462734844057),(1450,562985691509096480),(1451,136904701247659),(1455,1094498968627724434),(1456,4612230989720387510304),(1457,1121529913382019281),(1459,106114617417881),(1460,1053959967998656591),(1464,8523413689380864647334),(1465,16979984541),(1466,16979976349),(1468,544971292731113504),(1469,129757473308848),(1473,1139547611231649980),(1475,9187573052624927637678),(1485,129757875871910),(1487,1139544311153205436),(1489,139103321989273),(1490,127558450012336),(1494,129758144315567),(1507,1089999766509469807),(1513,16711999677),(1514,136345952133207),(1515,932341891634348167),(1522,133603213631642),(1527,16711843985),(1530,126457662529583),(1539,1139527267380592797),(1547,15704481907),(1549,1139547061072363626),(1550,1062978718568767627),(1556,16980345019),(1560,1139547057717436570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3401e822508e9 0x9401a844f0896 0x9601880330056 0xae27884b506b9) (w 0x1de431482a90ce9 0xce08d81328063 0xd634984e10d7d 0x12ea01ec02503ad)) (q (w 0x1972024c46911fa 0xa3c404879314c2 0x1d94397841f081a 0x10940eb896d05ae) (w 0x24c2027c4a705c2 0x55c3024053924e 0x1ee04c86330cfa 0x1f6267879f147d))) (q (q (w 0x24e0eb80f30ee6 0xd7432281810d95 0x92c13781c70caa 0xd240128697101a) (w 0x28fc239866d0972 0x14542cf87730966 0x2660eb80f30126 0x9ca04dc2d701e5)) (q (w 0xafc15d84430082 0x26404d85150642 0xd243b984b3147e 0x3cc28a859f0126) (w 0x2352049c1d7004a 0xd2403e404f809e 0x1dcc1e0804f0886 0xb143f1404f83ae)))) (q (q (q (w 0xaec33d82bf0c62 0x92c04986a50afe 0x25640eb804f0ea6 0x13e0eb85150ee6) (w 0x117434488490ec9 0x11cc353804f089a 0x1a5c2c285870ee6 0x14542cf846b004a)) (q (w 0x1dca027c0f303ae 0x13c07988110992 0x24e356804f83ae 0x266036802d1289) (w 0x222a04dc26f16a5 0x2fd43ff864505ae 0x1f244e340a7889a 0x30651f86aa8153))) (q (q (w 0x186a061c1c70396 0x92c13886550fda 0x71c0e58a3f0b46 0x30c05485510006) (w 0x7bc14c85508187 0x164433d829f0152 0x30c4e3843b0c62 0x19ec2c882cc8187)) (q (w 0x7bc30d867b02a6 0x1544125800303fa 0x271c21d86310152 0x2a451486688153) (w 0x72c51f81bf0186 0x2a62258697038e 0x2602061c1710e61 0xb3412580a5064a))))) (q (q (q (q (w 0x164433d80e903de 0x162c2f981d6814b 0x29c18484750ae6 0x294251862f09e2) (w 0x118422f84330896 0x10dc21d859108ba 0xa2052c4610ee2 0xc15d82d90152)) (q (w 0xa6052845d08c2 0x10dc2c5891512cd 0x112c22686970b46 0x75c014859108be) (w 0x6cc243803681c3 0xad422684cf1222 0x14342c88680806f 0xa407085f315fe))) (q (q (w 0x3c62258433014a 0xe0a07ac4d50fe5 0x11d207bcc31025a 0x10dc22f80f101ea) (w 0x3dc3c44037806e 0x3c615a824b0ea6 0x117407880370d2d 0x3842258029014a)) (q (w 0x77448c811c806f 0x81c32289fd166a 0x135427881ef03f6 0x164422f844d05ae) (w 0x1dcc22586970052 0x165425f40f1806e 0x91442e8483035e 0x28fc2bb827909fe)))) (q (q (q (w 0x24a07ac473099e 0x1bcc28682ef0c96 0x29c3b58a3f0aee 0x3c4267804908e6) (w 0x1174230845f089a 0x38405280290b22 0xde01b844b0d2e 0x133c02488d101e9)) (q (w 0x112c230845f089a 0x117412587530f12 0xdc01480a501c2 0x168c28d402981e2) (w 0x12613186ac806f 0x124052c9490d55 0x2ec33940498052 0x2e0c28686d50c76))) (q (q (w 0xb2414d86390af2 0x1a5c2c880290092 0x1952024c1550896 0x191435382cb0202) (w 0x138414f824b04a6 0x18c433483b3106e 0x14b40eb858b0d12 0x1644226804909ee)) (q (w 0x19ec0aa844b0d2e 0xa44bb40498c36 0x168c0eb82ee814f 0x236a070c44b0d2e) (w 0x2b4a078c7ff08ee 0xd7c11780f5883a 0x92c0f7807f0c8a 0x50405d80f10596)))))) (q (q (q (q (q (w 0x1fe06e844d0c5a 0x61c47d80d71441 0x18dc58481410cb6 0x3c41128479178e) (w 0x1374322829b0b22 0x112c226807f09ca 0xa6c02480dd0b22 0x19ba024c0e1014e)) (q (w 0x139426e8645044a 0x113407080490cca 0xe740b740498cf6 0x21fc0e38b7a80ff) (w 0xa402484d50af6 0x30c0e58a888093 0x1454014857b0006 0x250402482bb0092))) (q (q (w 0x96434940a78052 0x194430b896d0eb2 0x1a5c22686650d22 0x29c02480030896) (w 0x2c4c4418b088187 0x3c65d1804881c3 0x38435683e90151 0xbc430d85f707ae)) (q (w 0x1a5c05385a301ba 0x112c02480030c32 0x29c35580f10186 0xa2410786aa8153) (w 0x2d3c4db8645034a 0x37422680a90d4e 0x29c23c844b03ae 0x12400186550d52)))) (q (q (q (w 0x2a415d891e8153 0x2a633480490052 0x1a5c05385a30e6d 0x12400180f10c32) (w 0x19a4054817f0896 0x12602480030caa 0x124053c02912f1 0x186c129867a8093)) (q (w 0x30e10986448153 0x3c633d814b0c05 0x3de14984ff0549 0xa60148c290091) (w 0x1a5a024c00305dd 0x60c24440fb8b46 0x3fe2c1858105ea 0x209a080c441104d))) (q (q (w 0x1b32083c71506a2 0x16042618c1b0ad6 0x6841aa41138b0a 0x11cc283850d0226) (w 0xa140d2811d0416 0x44416581ef050e 0x49c37985850b02 0x191437b80030d06)) (q (w 0x10f45cf41118e9e 0x19bc236866c8227 0x47640986568237 0x48626488cf1161) (w 0x20343a988030641 0xc2c38941238a2a 0x4b62508972824b 0x68a098c1851371))))) (q (q (q (q (w 0x2a099c003089a 0x4cc322414190ce 0x1d433841338282 0x5360c286a08283) (w 0x1bf20a8c0030659 0x138c35341538006 0x1914369860282ab 0x91c12587d317ae)) (q (w 0x1c09980030b22 0x55e2268153000a 0x75a0a8c1510c89 0x5460a8804b8096) (w 0x56c0a8884304b9 0x1c0ab81850316 0x227412e4151800a 0x1c543ec881708ea))) (q (q (w 0xa4c0df81c509e2 0x1edc3228aa50566 0x5c00e80df03da 0x14001859102a2) (w 0x9e456540df8096 0x3400186df08f2 0x1bcc40b4151889a 0xc2c8864502a2)) (q (w 0x37e0a680df0096 0x37a0a6c00304f1 0x139c25f41578366 0x194c30d415986ce) (w 0x3409386970d5a 0xc13c824682b7 0x55c0ac815a82bb 0x54c00280070266)))) (q (q (q (w 0x28944b9844d0282 0x128406f818b05fe 0xacc08c414192e6 0x3f410b893d0f6e) (w 0x37c0a08007000a 0xc1b48aca81bf 0x4661c880de81fb 0x5540eb86f305dd)) (q (w 0x3f607e86450006 0x3f408c895b02a1 0x37c037813101be 0x58418e854e81fb) (w 0x1f52084c10b0212 0x42420e841f082e 0x1438f80df005a 0x3f413780d7048a))) (q (q (w 0x42622683bc805b 0xce4084801506ed 0x2fbc469820705ca 0xc10b84770722) (w 0x37c016806f000a 0x714511401581fa 0x37c00a82070d86 0x26da00ac0fd025a)) (q (w 0x2164336402d830a 0x13c024406f8d2e 0xa140374049802a 0xc240aa804880df) (w 0x113c4338645025a 0x186c373800c8093 0x37e049824b04c6 0x12fc47681bf10d5))))))) (q (q (q (q (q (q (w 0x9400a80f30992 0x22b207ec1d70092 0x4cc226895b02a6 0x3f41b38005000e) (w 0x3cc04980df0992 0x113401280150266 0x12c003800503ae 0x2d7c05a8be4802b)) (q (w 0x170a06fc217103e 0x12e437886e90fde 0x5419a83730016 0x28c01280df08e6) (w 0x6e43ce40fd842e 0x11cc10b80ad0b86 0x28c5f2802501be 0x3072056c0fd042e))) (q (q (w 0x2b40058757039e 0x75c00a82170146 0x98c11388a6802b 0x3cc322800d0c36) (w 0x16445168093089a 0x12c079867b009e 0x5422686a510b6 0x540798a9d0006)) (q (w 0xff200ac04b03ae 0x12e2c885930b1e 0x2b60028073115d 0x36207ec1c106b9) (w 0x16443ff89fd004e 0x6140d58ade804f 0x6cc2e6808a8213 0xbba045c4cd0dae)))) (q (q (q (w 0xba42f2410b89ca 0x4b601286aa8233 0x4c629a86970a5e 0xd72099c1ff0ba9) (w 0xfc41f7414197a6 0x54e157842e82a3 0x209c250836d0925 0x209c5d2831682af)) (q (w 0x61c56f41598942 0x61c0fd8aa682b7 0x13c20b0c0030c82 0xd8a0b1c20d06da) (w 0x58c4ae86771276 0x11e402f820d05d2 0x1dfc001864102c2 0xc320818703c6))) (q (q (w 0xc3208187136e 0x2c069827880bf 0x17c0ad41638006 0x1dd202fc0030c82) (w 0x56e250882d06da 0xfdc2a18a9907ad 0x18540ad86830a4e 0x19e406380d30496)) (q (w 0x864012874315d6 0x164403a80730016 0x31e02f80030c82 0x5c0adc2d100ed) (w 0xa3c01282de82cf 0x25742c8816701d6 0x61c02f80c702c2 0x58600186830c82))))) (q (q (q (q (w 0x7ec0db80ed0bbd 0x19040c38161105a 0x31e00180c700be 0x61c063849f0eed) (w 0x1902063c0030c82 0x3b606380030402 0x34c1af8b570299 0x17c00582190e86)) (q (w 0x228c0c381e70e0e 0xc32080c701da 0x7fc1338a88818f 0x289435540ed8006) (w 0x586126858a829b 0x18942c9896d0c45 0x1c2a0b3c61d0b1e 0x25b413b416d8052))) (q (q (w 0x5b6001816d1602 0x138c0f081a1054d 0x191c322416f8302 0x5d61fb86ac82e7) (w 0x23a0bbc3d70c36 0x163c31f408f92da 0x7542c8808f0cd6 0x1afa047c6a9034a)) (q (w 0x5e634986bd167a 0x1a520bdc7cb0525 0x230c2c84183875a 0x84407f81a68313) (w 0x8dc11c824f04ae 0x3fe0c08581019a 0x199423480650f45 0x189c226898b0bfa)))) (q (q (q (w 0x3fc3098271083a 0x20c05b84f70b22 0x46c1b281a50cda 0x2dc27b847913a2) (w 0xa40c48b150106 0x6940ea85910006 0x62404740658d52 0xa4041406580ca)) (q (w 0x1aa40d2808f0326 0x163c36040ff80ca 0x3430e411b8d62 0x18942c686228313) (w 0x6462c8876902e2 0x16420ccc58f0c09 0x5ea0cdc0ff13d6 0x16040cd824b059e))) (q (q (w 0x1940d080ff0b22 0x5ee0cc860c81ff 0x197c2c680290cc1 0x6662c880030326) (w 0x195c3b6858f0b91 0x6662c880030332 0x6220cdc00d0c49 0x24d20c4c19b0b1e)) (q (w 0x112c0c482b1004a 0x3fc06886970192 0x7540d080650332 0x184a0c4c5910006) (w 0x3240c4808f02e2 0x1940cc859101fe 0x1642032c6a9034a 0x59c2c8408f855a)))))) (q (q (q (q (q (w 0x12e02586b281ff 0xc32b858f0cc1 0x8142c841678b22 0x19842c6865e8313) (w 0x66e26184b08333 0x1644001819f043d 0x944098696833b 0xc4b6876d033a)) (q (w 0x164416a824b0416 0x6620cec0290312 0xc2c081910fd6 0x1faa0c8c1930b22) (w 0x9c407f81670b02 0xb5412581910ed2 0x624105859105b2 0xab410f4189833a))) (q (q (w 0x164400180b709ee 0xa0c04141918312 0x1942c8857f055a 0x6440c4829b0416) (w 0x164400181988323 0x64601481908333 0x6240cec2bb0b21 0x5ec1048084833f)) (q (w 0x164403380610bb2 0x6440c4819f00c3 0x6045e9811a810b 0x5ee0b3876909be) (w 0x696335858f0ce9 0x6920d3c08f0311 0x2140cf81a702f6 0x2160c8804b0312)))) (q (q (q (w 0x3fa0bdc57f0f8d 0xb5412582710f76 0x1da40b381810b02 0x7bc37241898b22) (w 0x6260b380650312 0x2744102819b09dd 0xc2c1857f0942 0x1840f041918b22)) (q (w 0x46c0c481810b06 0x19402587690322 0xa32025c16703aa 0x214032819902f6) (w 0x1952030c47b08ea 0xc03080b702f6 0x164414d804b00ca 0x11343f3866480c3))) (q (q (w 0x99c225849b0d2e 0x18404180b70cde 0x1862c882ad0096 0x274433687c70cb1) (w 0x15fc05b84f708f2 0xa6c03285910006 0x7540258061011e 0x64c13b406182fa)) (q (w 0xc16c82d502e2 0x186030804b0b22 0x1840f785830da1 0x11e44e885fb00ca) (w 0xc02580b709ee 0x1644030820903aa 0x1840f7858303b6 0x142c355408380ca))))) (q (q (q (q (w 0x7bc2c1880a810b 0x184104819500ca 0x60a030c0830b22 0x12c0418061089a) (w 0x1dc2030c0290097 0x25b40018b010f82 0x12c4b6833e80cb 0x284a025c0610b22)) (q (w 0x20cc355406189ee 0x12c10283d28107 0x23e05b84f70b22 0x23e047802902f9) (w 0x133423b827f05a9 0x151c1738517040a 0x164402584a70942 0x164410288ca816f))) (q (q (w 0x2de02580b702f7 0x151c1a3879f05a9 0x1644102817b088a 0x2de02580b705ca) (w 0x12c16a81c1140d 0x16044c78591040a 0x6040bd849b0b06 0x133410287150236)) (q (w 0x16444b681670096 0x16044c74183811e 0x8cc35541898b06 0x6244698a0b034a) (w 0x46c0c081830496 0x13340bd87150936 0x25b40b380b7040a 0x23c02585910006)))) (q (q (q (w 0x6741028880816f 0x2dc02587690b22 0x7fc526404b811e 0x13542c8804b0c8a) (w 0x2de14886aa811f 0x1aaa047c19d011d 0x23c0be411b913a 0x5f60a082d882f7)) (q (w 0x19140ff800306b9 0xb520c0c5910096 0x32411b824b17a6 0x1284083805301fe) (w 0x5fc0bd85810302 0x12c32281ff03ce 0x14e04781670b22 0x7fc029819302f9))) (q (q (w 0x164402586450006 0x70416c405382f6 0x19142c881ff00a6 0xc14841078096) (w 0x1d7427785470356 0x71438a84750382 0x6bc0bd859103fe 0x5f6029804b0c8a)) (q (w 0x92c0d58b130349 0x1d7413880ff0192 0x12c32280530382 0x41c0c981670b22) (w 0x1aaa025c08f02f6 0x2a0c025c04b02fa 0x23e025858a80a7 0x1df2064c06d10a1)))))))) (q (q (q (q (q (q (q (w 0x11344ae898904ca 0x68c063867e81ff 0x19e439e8531020f 0xdcc1b7833a82cf) (w 0x16ea0bdc989112e 0x1a1a0bec04b0052 0x259c0be417f96d2 0x3d41bf417d889a)) (q (w 0x1e94165824b03de 0x1314357804b0552 0xa40be867b0612 0x3d631880e9004a) (w 0x14f20c0c7bf122d 0x37c23581810496 0x1a5c17884e101d2 0x60e2268689004a))) (q (q (w 0x195412a85590b15 0x60c21441898096 0x1384014867b0312 0x1ab4025844d0d12) (w 0x18c433d82a90d4e 0x6465fa804c8313 0x1a9c0c184e10851 0x19ec31882a90d12)) (q (w 0x60e0258029089a 0x7bc209838d0c89 0x92c2a882cb0936 0x22542c5855907d2) (w 0x93407a867b01d2 0x1a5c35382f10caa 0x19ec154804b004a 0x18c4012824d0312)))) (q (q (q (w 0x1abc22680f50322 0x62622686890052 0x1ba40c8c29b0a79 0x62407a80e90372) (w 0x6441cc41938496 0x6041258193103a 0x2f9406f811708d6 0x2a4436087c501d2)) (q (w 0x6240c186a3089a 0x1f1421480250052 0x624014844d0306 0x45e01283090096) (w 0xd7c0ac8111070d 0xb2c16481ef0496 0xc434b80e90a4e 0x11cc06f80290cf6))) (q (q (w 0x12c01280f5022e 0x3a602588368063 0x56607981118d12 0xc40ac826d0c89) (w 0x1134014802501be 0xc607a811708e6 0x113401481590185 0xc4504847311a6)) (q (w 0xc601280f5022e 0x77c28a859f1291 0x48c00682728187 0x15dc0e584d91422) (w 0x944b682b50ab6 0x13fc0ef80258052 0x28c02782170186 0x114c048842c8147))))) (q (q (q (q (w 0x1c6038800c8123 0x24ca061cb6308e9 0x3d60258029089a 0x43400b826f01c9) (w 0x236062808d020a 0x112c23c88c91119 0xa40ef844d05c6 0x1ffc0b040e58096)) (q (w 0x39428b88b90136 0x1134014844b03be 0x259406c40e58096 0x58206cc04b089a) (w 0x112406c410d8096 0x145c2a786970496 0x19141e4871513fa 0x24a40728225099a))) (q (q (w 0x113423383790896 0xcc401340d988c6 0xde4225844d08ee 0xc0c0c68496804f) (w 0x11e42e88337000a 0x4e409f80271192 0x113432281c9038e 0x92c274846708be)) (q (w 0x112c23184eb0aa2 0x145c1e5808d134a 0x6fc0fe89310a96 0xb8c17280d909d6) (w 0x118c233844b089a 0x23627f88b2804f 0x9e1ce80270171 0x9cc12688c30851)))) (q (q (q (w 0x47a06cc04b17ea 0x27140e98135036a 0x70c02a822081cb 0x104018893d01ca) (w 0x133432280d90006 0x113445c84eb044a 0x9c233845f0052 0x2e4231844b0a96)) (q (w 0x2a3402281348083 0x117c22685d10392 0xab4018404588ce 0x6cc07b80558566) (w 0x15c02040d9889a 0x9cc06180de8083 0x230c02080270896 0x11d4148405788ce))) (q (q (w 0xc05c85171172 0x1ba061c0570082 0x2734019810f0536 0x14141058219077e) (w 0x22e423a87ff113a 0x119c22f844d0a2e 0x15c014804103be 0x30c13980310896)) (q (w 0xce05c804b004e 0x214c27583c904d5 0x118c014854b10d2 0xcc22586970b46) (w 0x9aa020c04b089a 0x1a5c2d18029089a 0x15e02580330896 0x11dc02b84cd0661)))))) (q (q (q (q (q (w 0xeca02bc033089a 0x11e426684ef008a 0x151c02b831717a6 0x112c019824b0082) (w 0x1cac3004041889a 0x116025877d09ca 0x255418b808b08f1 0xc0c3db8937101e)) (q (w 0x113400382150a1e 0xe4c014831b0896 0x1c54266847880af 0x75c321806f9192) (w 0xf2c500408b8096 0xa5c149854b007e 0x6fc0e481c709d6 0x113402b808b0172))) (q (q (w 0x118c233845f0896 0x1da01fc0290636 0x7ec4d281e70df2 0x15e0d5844d0212) (w 0x15c3228045007d 0x9c226804104e6 0xfe2013c0330496 0x1ea201fc003055a)) (q (w 0x2a1431640418382 0x11634a86510cca 0x11407481410c89 0x10410282d90572) (w 0x75c355844d007e 0x1a5c2d184670052 0xcc22580270006 0xf2407a4027873a)))) (q (q (q (w 0x2b4c2a780b90a2e 0x118c2a884eb09ce 0x145c12e4033804e 0x112c56980b90066) (w 0x9e23180270a9e 0xce0a581470be9 0xfe239831110c5 0x259c020c4e50099)) (q (w 0x15e22680458d12 0x1394322844d0449 0x22e112896680ef 0x922061c04b019d) (w 0x30a067c10512d6 0xa401380f300ae 0xfc35340578896 0xde459e839703ae))) (q (q (w 0x23c22680630d2e 0x1bdc301817d00ee 0xfe1e180270896 0x2c39380390b31) (w 0x2fc06780d701a6 0x118c22f83970172 0x85c001803108ce 0x259a01cc03f00ae)) (q (w 0xf0c226808f00ee 0x9c01c812703ae 0xc33d40398896 0x61c013815c80af) (w 0x3140054063807e 0x18c38381eb1492 0x19140f786a7030e 0x217c39582cd05e2))))) (q (q (q (q (w 0x180c30d83f704c6 0xcc34b84c50d5a 0x112c226803900ae 0x12c1e1803f004e) (w 0x12c50d4027873a 0xe63b086aa8067 0x1aaa01fc5090d55 0x1bfc355406388e6)) (q (w 0x2e627b847880ef 0xb3205fc4ff0d55 0x12c22d40c38096 0x33e0258456818b) (w 0x1502069c5150d55 0x12c2a140e58096 0x3d6025853e81d3 0x15b207bc04b08b1))) (q (q (w 0x145c35541058096 0x43e10c86aa8213 0x11da08bc04b0591 0x3ac355412389ee) (w 0x4e647586aa81d7 0x1aaa09fc8a50d55 0x12c42b41418dae 0x58622386aa82bb)) (q (w 0x1aaa0bec4f71255 0x13dc18d418191da 0x6262f986aa8307 0x246a0c8c9ab0d55) (w 0x282c355419389ee 0x66627b8902832b 0x2aea0cdc8630d55 0x1ba4355419d89ee)))) (q (q (q (w 0x69648b86aa833f 0x1aaa0d3c7530d55 0x2e1c35541a996be 0x6d602581f48363) (w 0x49a0ddc04b0e55 0x13dc49a412789ee 0x70e27b825c837b 0x1aaa0e4c04b0ea1)) (q (w 0x2994355406b80d6 0x73627b869a8397 0x1aaa0e9c4f70689 0x199c35541d59132) (w 0x7764bd86aa83b7 0x4520f0c5a90d55 0x13dc211411589ee 0x2ee02580ba83c7))) (q (q (w 0x2bba0f6c04b1335 0x167c35541f18096 0x75e27b81d683e7 0xeaa0fac4f715e5) (w 0x6dc355420389ee 0x82625686aa836f 0x1aaa07dc4f701f5 0x13dc01b407d80fa)) (q (w 0x12c3e940378096 0x44e08986aa8423 0x146a06fc0df0d55 0x17a025c04b09ee) (w 0x3fc355405f89ee 0x84e10986aa81ff 0x1aaa018c0310d55 0x28c3554025804a))))))) (q (q (q (q (q (q (w 0x23604686aa8147 0x1aaa02ac0550d55 0x13dc03740d981b2 0x195412a809280df) (w 0x8565e9875c8127 0x1ffa10bc7ff011d 0xde407b42198942 0x199426e866e8437)) (q (w 0x88659a808e843f 0x47e4e2811f0269 0x76a07bc42501ed 0x13840474135813e) (w 0x165c0da85ae83b7 0x18ec341860b07d6 0x114c03d80cf07e2 0x19ec20486ac80f7))) (q (q (w 0x18c000808e836b 0x6349817909ca 0x24fa0bcc131011d 0x15140af42278736) (w 0x8be3ff84ef06b6 0x3a2118c2bf0339 0xad403042338936 0x8de15f89a880c3)) (q (w 0xa410386c308a1 0xa43b886fd09aa 0xaec11b423b8276 0x67409642378052) (w 0x26a211bc23b046e 0x89a11dc23712da 0x23544bc4227894e 0x8ec37e84d5044e)))) (q (q (q (w 0x89e014823712da 0x8de38a81fb13a1 0x4860918121042d 0x3040eb8131105a) (w 0xd6c4bc82bf09aa 0x75c090421782be 0xd6c15f84d50182 0x14546412182be)) (q (w 0x2e45cd85d1031a 0x1c5411b88d503f6 0x57c1ad82170242 0x13540608131045a) (w 0x1a92090c979057e 0x4841f48217819e 0x89c0538979084a 0x48647388de814f))) (q (q (w 0x155a118c0a70461 0x1a9433d869704aa 0x1434047823b807a 0x13542bd843b0aee) (w 0x28b43228afb057e 0x29c3568131014e 0x2fc0008644847b 0x1a5c0fd83790fb2)) (q (w 0x235c5b987f30242 0x15dc0898c07025a 0x882000c2bf09aa 0x191205fc7f30fb2) (w 0x301c5b980bf03f6 0x4c411e80010476 0x15ec21d8113014e 0xafc11885770a1a))))) (q (q (q (q (w 0x2de433d400189aa 0x1f644f384ec817f 0x2c7427180330d26 0x2fc35f86b70c16) (w 0x19143f0803908d6 0x7bc10381fb037e 0x4c411680011102 0x109408980a7044e)) (q (w 0xafc118857b0876 0x2be2000c06509aa 0x2c0413b817112be 0x8144b684d50af6) (w 0x8b4019c2bb0ee2 0x3a409540398002 0x1ec33e4065811e 0x6b45a640a78186))) (q (q (w 0x30e0eb8178817f 0x2c9c15a8afb10a9 0x1f72089c66d01d3 0x19140fd8a531042) (w 0x8b4061811309c6 0x25440af41138246 0x274c529822f09e2 0x1384271864503f6)) (q (w 0x1e3c33f412189aa 0x409087950c6a 0x30c08981230072 0x15ec1cb895e8187) (w 0x22245e980b9024a 0x44e26a82370942 0x48604a81170cc5 0xa6c0908afd1611)))) (q (q (q (w 0x89c01c8061033a 0x4061811309aa 0x95407a40c3845a 0xc8c0ed815e81eb) (w 0x19ea089c0a5009e 0xe409886ad01ea 0x48626a84ef0936 0x5e626a88d10181)) (q (w 0x20c03e87bd0439 0x2dc221835b08ea 0x5e4367834f02be 0x48438a80a501a6) (w 0x30c00084d5045a 0x341d4407d84f6 0x1a5c01c81fb044e 0x71c06180c1025a))) (q (q (w 0x1f611684d500fa 0x19cc0e3888501e9 0x4c426a8c290af6 0x3d410888848107) (w 0x2561168673012a 0xf1c221834f0369 0x135404a82b50aee 0xe400082270262)) (q (w 0x1a5a041c07d0106 0x19ea03dc12d00f6 0x19b2041c0390106 0x2f4c15a81c70226) (w 0x135403e80830182 0x3da03ec0c30262 0x71c2788379044e 0x143426a8575128e)))))) (q (q (q (q (q (w 0x1d1c08e408380fa 0x82c09686970106 0xd3c22183bb007e 0x15d400081c709e2) (w 0x1f4286894709aa 0x20e11680390186 0x1b3c111824b034d 0xad426a857502f2)) (q (w 0x86c4684095928e 0x251c2128083012a 0x135403e850d0aea 0x30c01c8001044e) (w 0x1ec3a3407d8052 0xcf42128039045a 0xd3c278820703de 0xa42bb83c70886))) (q (q (w 0xa6c06080010af6 0x1ee06184d500fa 0x109409680a70d2d 0x13c40f7820700f6) (w 0xa4221833d069e 0x15ec2bb80c1078e 0xe4061807d0536 0x626a82270002)) (q (w 0xe610380590141 0x1ab203dc0ab0109 0x57203ec6af1382 0x1f42728693022a) (w 0x20e0d180c680fb 0x7ac0dc80b9169d 0x2e4249409583ce 0x2cd4080812a8143)))) (q (q (q (w 0x2ae0968188814f 0x23a060c1d90d61 0x2c4c33440c381e6 0x3d60ff84c0818f) (w 0xb9a080c2ad1589 0x13345d641138212 0x64429080aa822b 0x47600a808e8157)) (q (w 0x278a090c0d90439 0x4840c482e5066e 0x18c226812d0352 0x14003814d0316) (w 0x18c10989de8243 0x1ec09b41318242 0x10c13f810f03aa 0xcdc2ca84b70016))) (q (q (w 0x281a021c9e3137a 0xc402189e3008e 0xc0908063089a 0x43c00540438262) (w 0x281a08dc11b00f7 0xbec4a9412180c6 0x7c2a38a688263 0x36404280070042)) (q (w 0x62453383030336 0x8602180630896 0x8409c85ef0519 0x18c098887d05c2) (w 0x60402380290086 0x113443e40218242 0x86031802105ca 0x48401084b713c5))))) (q (q (q (q (w 0x151c432402180c6 0xc4521872d0a42 0x7cc230844d025a 0x59a021c1610872) (w 0x41a023c52f025a 0x11c096864f0a56 0x4b4228404782ce 0x366159819e810b)) (q (w 0x186264871500c1 0x3d40ff80fd05b1 0x133455140f58006 0x28c04740fd83fe) (w 0x19ec0a3861a820f 0x4c6031828c8243 0x77a09cc1fb0719 0x4e43f2414d8042))) (q (q (w 0x57e027808e82bb 0x26920b0c2b303b9 0x6bc112811506e6 0x29043ed8198822b) (w 0x5e614d811682cf 0x20a0c0c0030345 0x149c41f40838006 0x1ae096806a8313)) (q (w 0x5da015c02b08e9 0x149c329412d8a5a 0x6460c5819282ef 0x28a0ccc1c3011d) (w 0x8cc279419b982e 0x14ac047419d86f2 0x39427d82348347 0x1e0c03c40e584aa)))) (q (q (q (w 0x9c13c81650072 0xc45498011089a 0x1c00b80190326 0x125c25080398006) (w 0x69e00c801b08ea 0x3cc0d4c309011d 0x5a43ad82bc835b 0x112c0d6416980b2)) (q (w 0x6b622687ff0052 0x6400d81a70932 0x5a408a80788037 0x9c00d803904de) (w 0x2a4c0088261089a 0x5c00c81930062 0x30a008c003000e 0x3cc08540178052))) (q (q (w 0xa4001844d0d12 0x7ac078862a8033 0xa8400c86451372 0x1abc334867b098a) (w 0x112c01480030316 0x2fd417740198022 0x6415580030037 0x66014844d01e6)) (q (w 0x4400c802d0c89 0xc00d86448033 0x6e01480f3089a 0x6c0c880210441) (w 0x1134003802d0c8a 0xb6008802901e6 0xb400e801f139d 0x444db401f8032))))))))) (q (q (q (q (q (q (q (q (w 0xb400f801b003a 0x4429681b68023 0xc2400c844b0d2e 0x442008c44b0022) (w 0x49a00cc1d7089a 0x112c0138019105a 0x19140fd80948033 0x44225844d0032)) (q (w 0x209c13c40198316 0xc406c80d7037e 0x62c00c80eb034a 0x6600880270006) (w 0x6e23a819901bd 0x66200ecbf503be 0x21c200fcbf503ae 0x37c01880d9096a))) (q (q (w 0xa4001801d003e 0x64008844b004e 0x6c008401d889a 0x6422687ff0896) (w 0x26e200dc02903be 0x48c104401f80da 0x61400d8a410dc6 0x4400c801d0c8a)) (q (w 0xb6a002c005089a 0x1914008c1ff04ee 0x6e07381488033 0x27404f80510015) (w 0x32416280130276 0x20aa009c4530dfa 0xa84412401d86f2 0xe60d58732805b)))) (q (q (q (w 0x91c5a4829d0bd5 0x1b6225844f010a 0x1e601e825f011d 0x2f4c26a80f70af5) (w 0x148c356882d06f2 0x21403c852b0d4e 0x3ba04ac44b089e 0x21457a825f03c6)) (q (w 0x30e1bc844b089e 0x135c0df84bf0171 0x248c37088310926 0x8fc061840507ba) (w 0x112c2278085105a 0x39c57a864500ce 0x14ac35385230d5a 0x112c227808500f2))) (q (q (w 0x148c35684a1012a 0x21403c852b0d4e 0x19a2061c44b089e 0x112c04180390e22) (w 0x61c036824b03f6 0x195429586a70186 0x113c04280790a5e 0xe604a86af0896)) (q (w 0x2140c382431691 0x34137844b089e 0x12840fa406d8896 0xe4036861a812b) (w 0x30e0d1861e80db 0xc641f380b10405 0x9bc37387190822 0x1b4061800d01b6))))) (q (q (q (q (w 0xf4225844f010a 0x1ab201cc03904be 0x113c04280790a46 0x21201cc44b0072) (w 0x1e4225844f072a 0xe622586a50072 0x1b60fc81f70df9 0x1e622583150019)) (q (w 0x1bf400581f90131 0x266006813b1352 0x26400187a90379 0xe422780850276) (w 0x63a03cc0790896 0x1e448489a9060e 0x112c00680390276 0x4ec03682d880f3))) (q (q (w 0x1b410086fc80db 0x2c601c844b001a 0x1b437e80591351 0x1662258039001a) (w 0xc143a1817d04e9 0x214207810307ce 0x2cc05a8007089e 0x13d401788d5108e)) (q (w 0x1bf405e80b101aa 0x4ec03c8059023e 0x3403689a90132 0x47c36e844b0072) (w 0x1b44d4813b00b2 0xe403c844b001a 0xbc1d740078162 0x25c097803b069e)))) (q (q (q (w 0x14403485b10026 0x1bf405880070012 0xe409d806d1352 0x1e225800d133a) (w 0xae41868afd0f55 0x195409d829b1186 0x1c42d80098006 0xe44ce8085007a)) (q (w 0x1472003c44f0896 0x267401c844b0122 0x52c3044007800e 0xbe13e81168027) (w 0xe63b9816d03bd 0x41201dcb350c89 0x65c13482290456 0x83c589823903e2))) (q (q (w 0xe601c808e807b 0x2192028c027105d 0x1c05c87ff14b6 0x7140cf4059889a) (w 0x9615a8577004a 0xfcc034c0070d2d 0x34c01240798c36 0x1e603c86a4804b)) (q (w 0x1c048c1270095 0x4ac0208692812f 0x89434e4041889a 0x185c27284dd0c8a) (w 0x1134003804107ee 0x10604b807900d2 0x9c003882d0331 0x26603c804103ae)))))) (q (q (q (q (q (w 0x45402cc21900b1 0x2c622684e50c8a 0x144250812306b1 0x10403c844d0162) (w 0x5d403440418132 0x140b080308133 0x20b2059c0030163 0x1c0d480b5804e)) (q (w 0x2f604c8079009e 0x134033805502dd 0x23c051814d0d4e 0x32c32a86891412) (w 0x1a42268029000e 0x26405e804d8166 0x15630d804100f2 0xd609580210069))) (q (q (w 0x2660bf80210f09 0xd4059c82d1319 0x113404c802707ee 0x843104099800e) (w 0x185c27084dd0c3e 0x10403c844d0132 0xc090404180aa 0x7b41bc817680ab)) (q (w 0xde445640798106 0x98c3f281ed0992 0x1e600180790cf6 0x98c334802d0d5d) (w 0x1ab400180790cf6 0x12fa016c09700d2 0x13244568367037e 0xba4096406180c2)))) (q (q (q (w 0x2e43548571041a 0x48c074407980c2 0x206a03cc26300f2 0x20c43a86450246) (w 0x1a400180790302 0x114401686ad012e 0x1e84357402d800e 0x19ec04cc26300f3)) (q (w 0x1ab40348003005a 0x48c1b3871c805b 0x1862648061115a 0x1a9403480cb0059) (w 0x1f4417485fe805b 0x19a403080b90fca 0x1c34b86551626 0x1a5c02087cf0132))) (q (q (w 0x1952030c0070c32 0x31c32a409984b2 0x19ec0b68078817b 0x18640308099017a) (w 0xb434b809708a2 0x1a92016c6ad000e 0x1312016c02d0036 0x25e0478061800e)) (q (w 0x2f60168085002a 0x162400ec01d03d9 0x15c00386970082 0x15e35280bd0d5a) (w 0xf5c17482330281 0x147402b40bd8196 0x1c02940578006 0x4079405380ae))))) (q (q (q (q (w 0x30e03187d08003 0x15c02980010ca9 0x1bd400e86ac8003 0x15c02080070d2e) (w 0x196423e81c8803b 0x14e04c80bd106a 0x30c35384810ddd 0x26402985e505d2)) (q (w 0x1c34b80410c32 0x1a5c37a802d0d5a 0x14e000800700ae 0x15c406281ff0339) (w 0x1e0205ec64f0cb6 0x3b424681eb06de 0x15c417481ff0fa2 0x19ec35487e50bca))) (q (q (w 0x18643568099017a 0x1bd40168041010a 0x400380570d2e 0x1da000c053003a) (w 0xbfc1b881310c92 0x18f2029c0630186 0x1dc1d0803f0a1a 0x2b4099807507aa)) (q (w 0x1a9c0b980070d2e 0x19ec047816d00a6 0x1864356865504b2 0x1bd40168041010a) (w 0x400380570d2e 0x4640614053803a 0x19ea03ac259019a 0x1a5c37a80530072)))) (q (q (q (w 0xe600e800700ae 0x1a9c27187350c89 0x1ab434b802d00ea 0xb600380570caa) (w 0xab43918a470e4d 0x33c2b88a4503fe 0xb44b386a90fca 0x7401c867b02da)) (q (w 0x6c35280410002 0x139402f40018d4a 0x98c3c486771312 0x1ab4014809100f2) (w 0x1c000844d00d2 0x19ea00dc6550006 0x10432a80031056 0x8437986ad004e))) (q (q (w 0x6e00080070036 0xa4356825900f1 0x7600080690036 0x1a9c34482f10311) (w 0x7401086ad089a 0x6e00080690036 0x1f432280110241 0x113401480550caa)) (q (w 0x1c34b813b0002 0x7602a801a8023 0x51409e81530c61 0xb6090802901e6) (w 0xb40478bf50031 0x84379801d0242 0x1c00d813b0022 0x2572008c001089a))))))) (q (q (q (q (q (q (w 0x1134013808f1056 0x1ab4293802903be 0x44000804100d2 0x23c0a3895c8033) (w 0xa40ef844d0032 0x4403486ad0a4e 0x264404740198002 0x3b424d80648037)) (q (w 0x9640478b350c8a 0xa40ef844d0036 0x4403486ad0a4e 0x400c80030082) (w 0x3941ea40018c36 0x6600384508023 0x200dc00701f5 0x6c025401d82be))) (q (q (w 0x92c0bc84028037 0x1c06980a50642 0x46c173402d8002 0x72c492832f066a) (w 0x31201cc04900c6 0x12e00080410112 0x2a7c029c1090fb1 0x2d541258055905a)) (q (w 0xc24025866b0d72 0x1c0238451005a 0xc22016c0010036 0x4003802d036e) (w 0x291410b402d8036 0x11440248161004a 0x1c01680010082 0x6c01680b10036)))) (q (q (q (w 0x2bc0a780e2804b 0x1c4ed835f15d6 0x1a40128128805b 0x1c08e8450804b) (w 0x140b0801c808f 0x72023c0470062 0x6c023401d804a 0xad40074047804a)) (q (w 0x3e000800701a6 0x1ec2025c025011d 0x265431888130566 0x1a9432a86af0152) (w 0x12c05181b30cf6 0x1a4020815f001e 0x6c0238273004a 0x13400e400f8002))) (q (q (w 0x3e00d8001001e 0x762c481590c89 0x2b4c35489050249 0xb42b884a117a6) (w 0x28bc3f240258002 0x2540128123039a 0x1f92012c001001e 0x48c0e6804794a6)) (q (w 0x20b2012c00f004a 0x40c389b706de 0x180a025c00708a2 0x15c40dd86a90046) (w 0x4041804b0c8a 0x11c28840238496 0x9401181230d4e 0x22c00e4023801e))))) (q (q (q (q (w 0x3c0118029089a 0x43c2a3803e8047 0xf5400584970742 0x61c4db807306ea) (w 0x40248041005a 0x942b886a8804b 0x434b85890072 0x302012c00708a2)) (q (w 0x4543f2402d822a 0x1c34b80cb004a 0xfe0aa86448073 0x1a5c06580250072) (w 0x8943ff4025800e 0xa4226801d036e 0x401180250073 0x1ee43344023801e))) (q (q (w 0x96065867b0caa 0x12e492832f0225 0x4026c27300a9 0xfa02ac00708a2) (w 0x8c012805502ba 0xe400780070d2e 0x1c34b8023004a 0x38a011c00f0002)) (q (w 0x1302012c0070a1e 0xd9c24980b90ba2 0x114441684a106d6 0x11a01cc001000e) (w 0x234c57d40558246 0xe409180550c8a 0x203a01cc023001e 0x5ac10c8225105a)))) (q (q (q (w 0x1134002802500a2 0x401c80270052 0x162012c023001e 0x2d40004051889a) (w 0x59c32240558072 0x14402a812317ea 0x40128039089a 0x8a012c023001e)) (q (w 0x1aa201cc0010fd2 0x15c400380df00c6 0x8c0078039009a 0x1c2288001004a) (w 0x5ec479802c8073 0x12423a816103c2 0x1144000804101be 0x8c0078553000e))) (q (q (w 0xe401f8039004a 0x2d44c64023801e 0x3c0008023089a 0x8e0038198801f) (w 0x652007c121001d 0x28c03181cb0096 0x114401b8a09011e 0x400780030d2e)) (q (w 0x1ebc11c4025800e 0x1bec14986450416 0x28c02782ad0366 0x93430c8655011e) (w 0x400d8003000e 0x23a012c00f004a 0xa40a6802d9412 0x6c0078003000e)))))) (q (q (q (q (q (w 0x159c3444037804a 0xdc12686550d4e 0x1a5c0208025089a 0x96003800f0006) (w 0x8141b584c10141 0x3c00084a1105a 0x63201bc00708a2 0xf041e2813704c2)) (q (w 0x74424b8725027e 0xdac1b787d9155e 0x2f4c102869f09de 0xc00084a1105a) (w 0x15c40d886a88073 0xe400080030fd2 0x1c2288025001e 0x60c0374037806e))) (q (q (w 0x1c4b6882d040a 0xfc001815c8073 0xde0078025006e 0xdc22680390001) (w 0x3f407a4039801e 0xe401fcbf50c8a 0x94007800100a2 0x29a01cc037089a)) (q (w 0xfc3ff40418042 0x9c22680390082 0x429b8025006e 0x5340474001801e) (w 0x96013896e801f 0x1c92000c0010c35 0x45400640378942 0x6fc3bb40398002)))) (q (q (q (w 0x2e41068b7106ea 0x400681870072 0x1c5ea86968073 0x6401c8654807f) (w 0x19ec00886ac8073 0x1a5c01f803901a2 0x1a9400d8589000e 0x7ec1b788268023)) (q (w 0x3400c8011112e 0x55c01b40398002 0x4401c80b903f6 0x4600c8001001a) (w 0x48c0008a530019 0x305c01140198022 0x3402380110032 0x4600881230002))) (q (q (w 0xdbc27881cf0715 0x660fd81ab03d2 0x4422680450035 0xa0407086688023) (w 0x7fc08080dd0caa 0xc000800716ce 0x2d9c0c7401b8022 0x5c401240238002)) (q (w 0xf435740258002 0x291432a82810cd2 0x14b416180e703a6 0x1a9460b80030d2e) (w 0x1c008800116ce 0x6ac0de40378036 0x440018037055a 0xdc004806c806f))))) (q (q (q (q (w 0x6c60b80110d4a 0x25ba004c011004a 0x3401380110ff2 0x1d72004c0010012) (w 0x7140e0879104e2 0x340ff80030e7e 0x95405d40118002 0x6e32a86310d5a)) (q (w 0x26dc1b781fb12f9 0x240428037830e 0x19a201cc001001a 0x6e01c867b0036) (w 0x20b4250836f0e49 0x4006801b0073 0xa3200dc009010a 0x11d443380bf00f6))) (q (q (w 0x2408a8a2d03f6 0x1aa01ec001001a 0x7ec23a80bf00f6 0x34004803f822a) (w 0xf413780490002 0x4e43ee40418002 0x1f7c14f8340808b 0x3439f838d0342)) (q (w 0x23c02281fb0002 0x3400d80411412 0x19ec04280070002 0xbc334401b8012) (w 0x5404986551026 0x1c34b867b0036 0x3200ac009010a 0xf400dc001006e)))) (q (q (q (w 0x2017c009010a 0x9bc0248009007e 0x4006801b005e 0x1aba00dc009010a) (w 0x19a43568b6116ea 0x4006867b0caa 0x3200ac01b002a 0x21400a80010072)) (q (w 0x14c05b402f8012 0xe340e284751376 0x400681fb0e7e 0x6c00a802f0012) (w 0x564c18009010a 0x18c435681510d5d 0xcc35280070d2e 0xc000800d16ce))) (q (q (w 0x1c40404003802a 0x34003813b0046 0xe00a80030002 0xc13882150021) (w 0xe000800d002a 0xc00080190019 0x1d0a001c009010a 0x1c1c0058163021e)) (q (w 0x2402e8201003e 0x56c4db400b830e 0x61c0018005089a 0xc0138782801b) (w 0x2c0064011830e 0x1a5c37a80168017 0x50a006c003000e 0x87c4ae812b16c2)))))))) (q (q (q (q (q (w 0xa40058655001a 0x240018021089a 0x2cd403082ee8017 0xa407980090042) (w 0x2c3228003089a 0x2e0018027105a 0x113408a801d05dd 0x1c005830901e6)) (q (w 0xa006c0030052 0x2e005800d035a 0x2c006c0250005 0x2400281608017) (w 0x1c01680058006 0x53400ac0310016 0x5e00480030052 0x5600480150005))) (q (q (w 0xc01880050aa5 0x6600b800b0012 0xa6c33d88390d59 0x344005806702de) (w 0x1a5c22686a70d12 0xc4002824d0caa 0x1c00580090006 0x5e00c8645002e)) (q (w 0x165400a833b0335 0x5c20e8469070a 0x24000803102ca 0x2c001844d004e) (w 0x135c4564015801a 0x268c12a8469082a 0x8448780b50256 0x40b280ff004e)))) (q (q (q (w 0x2c01880050caa 0xc2268015001a 0x2fd43fe40178012 0x340188005002e) (w 0xc2268009002a 0x1c016400b8016 0x56001802901e6 0xc01480f3012d)) (q (w 0x11a40468042802f 0x107404d81fd04de 0x240008015002e 0x4ec0018029004e) (w 0x132c25440158016 0xc20d8415004e 0x14840f940198002 0xc0148009086a))) (q (q (w 0x6c05584688037 0x7f425389a28037 0x107423480090062 0xc0138001002e) (w 0x1c086800b0276 0xc01480f3002a 0x4444587fe802b 0x113400a84e50c8a)) (q (w 0x25fc01d40118006 0x113400480270042 0x265c3ff40178006 0x444b2801717ea) (w 0xc22680150016 0x113400a80270166 0x75446040118006 0x3e404e848d03ca))))) (q (q (q (q (w 0x80402d84f30f02 0x4c00bc46900fe 0x84487895d1346 0x2c09d80270002) (w 0xc22680090062 0x76272864509ba 0x126c0f9850d0e95 0x11a410084f30056)) (q (w 0x95400c8607003f 0x26243ff87c50296 0x13942708645003a 0xa4005813b004e) (w 0xd400886550b12 0xc00a844d0012 0x268c00b8644803b 0x4010890f166a))) (q (q (w 0x24005813b004e 0x7a00bc003089a 0x2fd43ff86450032 0x1a5426d8965002e) (w 0x4ec0138035003a 0x162401480310016 0x44001844d002a 0x9c00a80b30012)) (q (w 0x3a008c003089a 0x1432a85350052 0xc00480310022 0x2a007c0070d2e) (w 0x21c008401581e2 0x5400180090062 0x9c004801a802b 0x2c09d80030052)))) (q (q (q (w 0x5c00a8474802f 0x240018031001e 0xe142ca833a801f 0x113400480310022) (w 0x4007841d08d2 0xc005813b004e 0x1432a8535020e 0xc400780070d2e)) (q (w 0x1e00480030022 0x4c10082b30269 0x4ec01380010042 0x137400180090016) (w 0x142a984e50c8a 0x1c9a002c4e50c8a 0x19144498201013e 0x4ec0138001166a))) (q (w 0x21c001844d0016 0x1c07f800512ca 0xc4005844d0022 0x680090006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h45 h79 h84 h86 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2088249 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1218 120),Z2242,Z3906⟩,⟨Z366,(R (R Z1468 u31 31) u157 157),Z2613,Z4074⟩,⟨Z611,Z1792,Z2948,Z611⟩,⟨Z935,Z2020,(R u63 Z3233 63),Z935⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1285 u81 81) u90 90),Z2271,Z3935⟩,⟨Z405,Z1504,(R u120 Z2678 120),Z4122⟩,⟨Z671,(R u98 Z1839 98),(R (R Z3017 u90 90) u114 114),Z671⟩,⟨Z1023,Z2064,Z3375,Z1023⟩⟩,⟨⟨(R u65 Z233 65),Z1381,(R Z2376 u109 109),Z4019⟩,⟨(R (R Z506 u66 66) u90 90),(R Z1549 u90 90),(R (R Z2752 u119 119) u125 125),Z4157⟩,⟨(R u15 Z780 15),(R u34 Z1916 34),(R Z3094 u188 188),(R u15 Z780 15)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2154 98),Z3633,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u15 Z308 15),Z1412,(R u111 Z2465 111),Z4049⟩,⟨(R Z559 u79 79),(R u98 Z1735 98),(R u63 Z2823 63),(R Z559 u79 79)⟩,⟨Z814,(R (R Z1982 u47 47) u167 167),Z3177,Z814⟩,⟨(R (R Z1155 u31 31) u151 151),(R u111 Z2207 111),Z3800,(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 Z1228 120),Z2254,Z3913⟩,⟨Z384,(R (R Z1473 u31 31) u157 157),(R Z2620 u179 179),(R (R Z4104 u45 45) u109 109)⟩,⟨Z615,(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z615⟩,⟨Z962,Z2041,(R u63 Z3241 63),Z962⟩⟩,⟨⟨Z159,(R u18 Z1299 18),Z2342,Z3945⟩,⟨(R u65 Z440 65),Z1516,(R (R Z2697 u84 84) u114 114),(R (R Z4128 u45 45) u109 109)⟩,⟨Z700,Z1855,(R u63 Z3025 63),Z700⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z2112 u97 97) u109 109),Z3489,(R (R Z1046 u17 17) u22 22)⟩⟩,⟨⟨Z244,(R (R Z1393 u95 95) u123 123),(R Z2380 u109 109),Z4032⟩,⟨(R u15 Z518 15),(R (R Z1629 u31 31) u160 160),(R u120 Z2781 120),Z4165⟩,⟨(R u15 Z784 15),(R u98 Z1936 98),Z3117,(R u15 Z784 15)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u98 Z2161 98),Z3641,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z329,Z1420,(R Z2487 u128 128),(R (R Z4055 u45 45) u109 109)⟩,⟨(R Z587 u140 140),Z1746,(R u120 Z2901 120),(R Z587 u140 140)⟩,⟨Z818,Z1988,(R Z3198 u190 190),Z818⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,Z3847,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1251,Z2259,Z3923⟩,⟨Z394,Z1490,Z2636,Z4111⟩,⟨(R u15 Z621 15),(R u34 Z1811 34),(R Z2989 u50 50),(R u15 Z621 15)⟩,⟨(R (R Z966 u81 81) u84 84),(R u120 Z2047 120),(R u63 Z3268 63),(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1362 u31 31) u155 155),(R Z2354 u45 45),(R (R Z3951 u45 45) u109 109)⟩,⟨(R u65 Z447 65),Z1530,(R Z2722 u181 181),Z4135⟩,⟨Z719,Z1882,(R u63 Z3035 63),Z719⟩,⟨(R u86 Z1057 86),(R u34 Z2119 34),Z3496,(R u86 Z1057 86)⟩⟩,⟨⟨Z275,Z1399,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4038⟩,⟨(R u15 Z531 15),Z1646,(R u86 Z2789 86),(R u15 Z531 15)⟩,⟨Z788,(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128),Z788⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2178,Z3726,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z336,Z1439,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4062⟩,⟨Z597,Z1763,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z597⟩,⟨Z822,(R u111 Z1995 111),(R Z3203 u190 190),Z822⟩,⟨Z1187,Z2229,Z3866,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1277,Z2266,Z3929⟩,⟨Z401,(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z4115⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1828 98),Z2997,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z973 18),Z2055,Z3317,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1367 u31 31) u155 155),Z2370,Z3958⟩,⟨Z460,(R u86 Z1540 86),Z2745,Z4140⟩,⟨Z723,(R (R Z1903 u97 97) u109 109),Z3081,Z723⟩,⟨Z1064,(R u98 Z2145 98),Z3582,Z1064⟩⟩,⟨⟨(R u86 Z287 86),Z1404,(R (R Z2459 u47 47) u176 176),Z4044⟩,⟨Z547,(R (R Z1656 u95 95) u128 128),(R u86 Z2799 86),Z547⟩,⟨Z792,Z1955,(R u63 Z3128 63),Z792⟩,⟨Z1136,(R (R Z2196 u47 47) u171 171),Z3765,Z1136⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1446 u84 84) u90 90),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4068⟩,⟨Z606,(R Z1770 u33 33),Z2919,Z606⟩,⟨(R Z827 u79 79),Z2011,(R (R Z3226 u125 125) u128 128),(R Z827 u79 79)⟩,⟨(R u86 Z1211 86),Z2235,Z3900,(R u86 Z1211 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u86 Z1222 86),Z2247,(R (R Z3908 u45 45) u109 109)⟩,⟨(R Z375 u136 136),(R (R Z1469 u31 31) u157 157),(R Z2615 u179 179),Z4077⟩,⟨Z612,(R Z1794 u97 97),Z2958,Z612⟩,⟨Z937,Z2026,(R u63 Z3234 63),Z937⟩⟩,⟨⟨Z139,(R (R Z1286 u81 81) u90 90),Z2275,Z3938⟩,⟨(R u1 Z426 1),Z1510,(R u120 Z2679 120),Z4123⟩,⟨(R Z693 u142 142),(R u98 Z1840 98),(R u63 Z3019 63),(R Z693 u142 142)⟩,⟨Z1037,Z2068,Z3378,Z1037⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u95 95) u123 123),(R Z2377 u109 109),Z4022⟩,⟨(R (R Z509 u66 66) u90 90),Z1606,Z2753,Z4159⟩,⟨(R u15 Z781 15),(R u34 Z1917 34),(R Z3096 u188 188),(R u15 Z781 15)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u98 Z2157 98),Z3635,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u15 Z309 15),Z1413,(R u111 Z2466 111),Z4050⟩,⟨(R Z560 u79 79),(R u98 Z1736 98),(R u63 Z2824 63),(R Z560 u79 79)⟩,⟨Z815,(R (R Z1983 u47 47) u167 167),Z3184,Z815⟩,⟨Z1158,(R u111 Z2209 111),Z3816,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,Z2255,Z3916⟩,⟨Z385,Z1478,Z2623,Z4105⟩,⟨Z616,(R u34 Z1801 34),(R (R Z2964 u123 123) u125 125),Z616⟩,⟨Z963,(R u120 Z2043 120),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z963⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1303 18),Z2343,Z3946⟩,⟨(R u65 Z441 65),(R Z1525 u22 22),Z2700,(R (R Z4130 u45 45) u109 109)⟩,⟨Z701,Z1868,(R u63 Z3029 63),Z701⟩,⟨(R u86 Z1051 86),(R (R Z2115 u97 97) u109 109),Z3491,(R u86 Z1051 86)⟩⟩,⟨⟨Z249,Z1394,(R u127 (R u111 Z2414 111) 127),Z4033⟩,⟨(R u15 Z519 15),(R (R Z1630 u31 31) u160 160),(R u120 Z2782 120),Z4166⟩,⟨(R u15 Z785 15),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),(R u15 Z785 15)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2163 98),Z3642,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z330,Z1426,Z2488,Z4056⟩,⟨(R Z588 u140 140),Z1751,(R u120 Z2904 120),(R Z588 u140 140)⟩,⟨Z819,(R u111 Z1989 111),(R Z3199 u190 190),Z819⟩,⟨(R (R Z1180 u95 95) u119 119),Z2224,Z3848,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1260 u17 17),Z2261,Z3924⟩,⟨Z396,(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z4112⟩,⟨(R u15 Z632 15),(R u34 Z1813 34),(R Z2990 u50 50),(R u15 Z632 15)⟩,⟨(R (R Z967 u81 81) u84 84),(R u120 Z2051 120),(R u63 Z3270 63),(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1363 u31 31) u155 155),Z2367,Z3952⟩,⟨(R u65 Z449 65),(R u86 Z1534 86),Z2732,Z4136⟩,⟨Z720,Z1888,(R u63 Z3036 63),Z720⟩,⟨(R u86 Z1058 86),(R u34 Z2122 34),Z3521,(R u86 Z1058 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1400,Z2435,Z4039⟩,⟨Z541,Z1649,(R u120 Z2793 120),Z541⟩,⟨Z789,(R u98 Z1948 98),(R Z3123 u128 128),Z789⟩,⟨(R u86 Z1126 86),(R (R Z2191 u47 47) u171 171),Z3729,(R u86 Z1126 86)⟩⟩,⟨⟨Z342,(R (R Z1441 u84 84) u90 90),Z2525,Z4063⟩,⟨Z598,Z1764,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z598⟩,⟨Z823,(R u111 Z1999 111),Z3220,Z823⟩,⟨Z1190,Z2230,Z3868,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1280,Z2267,(R (R Z3930 u45 45) u109 109)⟩,⟨Z402,Z1500,Z2647,Z4118⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1836 98),Z3003,(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z981 18),(R u120 Z2056 120),Z3324,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1369,Z2371,Z3959⟩,⟨Z472,(R u86 Z1541 86),(R (R Z2747 u119 119) u125 125),Z4153⟩,⟨Z777,(R (R Z1904 u97 97) u109 109),Z3087,Z777⟩,⟨Z1065,(R u98 Z2148 98),Z3602,Z1065⟩⟩,⟨⟨Z288,Z1406,(R (R Z2460 u47 47) u176 176),Z4045⟩,⟨Z548,(R (R Z1657 u95 95) u128 128),(R u63 Z2817 63),Z548⟩,⟨Z793,Z1958,(R u63 Z3135 63),Z793⟩,⟨(R (R Z1151 u31 31) u151 151),(R u111 Z2197 111),Z3773,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R Z351 u79 79),Z1447,Z2594,(R (R Z4069 u45 45) u109 109)⟩,⟨Z607,Z1778,Z2922,Z607⟩,⟨(R Z828 u79 79),Z2013,(R (R Z3227 u125 125) u128 128),(R Z828 u79 79)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z2236,Z3901,(R u120 (R u86 Z1212 86) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 (R u86 Z1223 86) 120),Z2252,Z3909⟩,⟨(R Z377 u136 136),(R (R Z1470 u31 31) u157 157),(R Z2616 u179 179),Z4078⟩,⟨Z613,(R Z1795 u97 97),(R (R Z2959 u123 123) u125 125),Z613⟩,⟨Z960,Z2029,(R u63 Z3237 63),Z960⟩⟩,⟨⟨Z146,(R u18 Z1293 18),Z2329,Z3939⟩,⟨(R u65 Z434 65),Z1512,Z2681,(R (R Z4124 u45 45) u109 109)⟩,⟨(R Z695 u142 142),(R u98 Z1841 98),(R u63 Z3023 63),(R Z695 u142 142)⟩,⟨Z1038,Z2093,Z3380,Z1038⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u95 95) u123 123),(R Z2378 u109 109),(R (R Z4024 u45 45) u109 109)⟩,⟨(R (R Z510 u66 66) u90 90),Z1617,(R (R (R Z2776 u22 22) u50 50) u56 56),Z4160⟩,⟨(R u15 Z782 15),(R u34 Z1923 34),Z3111,(R u15 Z782 15)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u98 Z2158 98),Z3637,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z310,Z1414,(R u111 Z2468 111),Z4053⟩,⟨(R Z564 u79 79),(R u98 Z1739 98),(R u63 Z2826 63),(R Z564 u79 79)⟩,⟨Z816,(R (R Z1984 u47 47) u167 167),Z3187,Z816⟩,⟨Z1167,(R u111 Z2214 111),Z3823,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1236,Z2257,Z3917⟩,⟨Z386,Z1479,Z2624,Z4108⟩,⟨Z617,(R u34 Z1802 34),Z2965,Z617⟩,⟨(R (R Z964 u81 81) u84 84),Z2044,(R u63 Z3265 63),(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨Z172,Z1341,Z2344,Z3949⟩,⟨(R u65 Z443 65),(R u86 Z1528 86),Z2719,(R (R Z4131 u45 45) u109 109)⟩,⟨Z713,(R (R Z1877 u33 33) u45 45),(R u63 Z3030 63),Z713⟩,⟨(R u86 Z1052 86),(R (R Z2116 u97 97) u109 109),Z3493,(R u86 Z1052 86)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z1395,(R u127 (R u111 Z2416 111) 127),Z4034⟩,⟨Z522,(R (R Z1631 u31 31) u160 160),(R u120 (R u86 Z2783 86) 120),Z4167⟩,⟨(R u15 Z786 15),(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),(R u15 Z786 15)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2166,Z3649,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z332,Z1427,Z2499,Z4059⟩,⟨(R Z590 u140 140),Z1752,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z590 u140 140)⟩,⟨Z820,Z1991,(R Z3200 u190 190),Z820⟩,⟨(R (R Z1181 u95 95) u119 119),Z2226,Z3849,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1273,Z2262,Z3925⟩,⟨Z397,(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4113⟩,⟨Z650,(R u34 Z1814 34),Z2992,Z650⟩,⟨(R u18 Z971 18),(R u120 Z2053 120),(R u63 Z3271 63),(R u18 Z971 18)⟩⟩,⟨⟨Z194,(R (R Z1364 u31 31) u155 155),Z2368,Z3955⟩,⟨(R u65 Z450 65),(R u86 Z1535 86),Z2733,Z4138⟩,⟨Z721,Z1894,(R u63 Z3037 63),Z721⟩,⟨(R u86 Z1059 86),(R u34 Z2128 34),Z3553,(R u86 Z1059 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1401,(R (R Z2456 u47 47) u176 176),(R (R Z4040 u45 45) u109 109)⟩,⟨Z542,(R (R Z1654 u95 95) u128 128),(R u120 (R u86 Z2794 86) 120),Z542⟩,⟨Z790,(R u98 Z1949 98),(R u63 Z3125 63),Z790⟩,⟨Z1129,(R (R Z2193 u47 47) u171 171),Z3745,Z1129⟩⟩,⟨⟨Z345,(R (R Z1442 u84 84) u90 90),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4064⟩,⟨Z603,Z1766,(R (R u120 Z2911 120) u128 128),Z603⟩,⟨(R Z825 u79 79),(R u111 Z2002 111),(R (R Z3224 u125 125) u128 128),(R Z825 u79 79)⟩,⟨Z1199,Z2231,Z3895,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1282 u81 81) u90 90),Z2268,Z3931⟩,⟨Z403,Z1501,(R (R Z2670 u50 50) u56 56),Z4119⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1837 98),(R (R Z3015 u90 90) u114 114),(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z983 18),(R u120 Z2057 120),Z3328,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1370,Z2374,Z3960⟩,⟨Z486,Z1542,(R (R Z2748 u119 119) u125 125),Z4155⟩,⟨(R u15 Z778 15),Z1905,(R Z3092 u188 188),(R u15 Z778 15)⟩,⟨Z1069,(R u98 Z2151 98),Z3613,Z1069⟩⟩,⟨⟨(R u86 Z293 86),Z1407,(R u111 Z2462 111),Z4047⟩,⟨Z554,(R u34 Z1720 34),(R u63 Z2820 63),Z554⟩,⟨Z796,Z1964,(R u63 Z3137 63),Z796⟩,⟨(R (R Z1153 u31 31) u151 151),(R u111 Z2201 111),Z3774,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R Z352 u79 79),Z1454,Z2600,Z4070⟩,⟨Z608,Z1780,Z2946,Z608⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2015,(R Z3229 u128 128),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1216,Z2240,Z3902,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 (R u86 Z1224 86) 120),Z2253,Z3912⟩,⟨(R Z378 u136 136),(R (R Z1471 u31 31) u157 157),(R Z2619 u179 179),Z4103⟩,⟨Z614,(R Z1796 u97 97),(R (R Z2960 u123 123) u125 125),Z614⟩,⟨Z961,(R u120 Z2040 120),(R u63 Z3238 63),Z961⟩⟩,⟨⟨Z158,(R u18 Z1297 18),Z2341,Z3944⟩,⟨(R u65 Z437 65),Z1513,(R u120 Z2690 120),(R (R Z4127 u45 45) u109 109)⟩,⟨Z698,Z1852,(R u63 Z3024 63),Z698⟩,⟨Z1039,Z2106,Z3488,Z1039⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u95 95) u123 123),(R Z2379 u109 109),Z4025⟩,⟨Z512,(R (R Z1628 u31 31) u160 160),(R (R (R Z2779 u22 22) u50 50) u56 56),Z4161⟩,⟨(R u15 Z783 15),(R u98 Z1932 98),Z3112,(R u15 Z783 15)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u98 Z2160 98),Z3639,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u15 Z320 15),Z1418,(R u111 Z2470 111),Z4054⟩,⟨Z565,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u120 Z2897 120),Z565⟩,⟨Z817,(R u111 Z1986 111),Z3196,Z817⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2220 u123 123),Z3842,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1248,Z2258,Z3918⟩,⟨Z388,Z1481,Z2630,Z4109⟩,⟨Z618,(R u34 Z1810 34),Z2966,Z618⟩,⟨(R (R Z965 u81 81) u84 84),(R u120 Z2045 120),(R u63 Z3267 63),(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨Z185,Z1350,Z2345,Z3950⟩,⟨(R u65 Z446 65),Z1529,(R Z2721 u181 181),(R (R Z4132 u45 45) u109 109)⟩,⟨Z718,Z1881,(R u63 Z3031 63),Z718⟩,⟨(R u86 Z1053 86),Z2117,Z3495,(R u86 Z1053 86)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),Z1397,(R u127 (R u111 Z2425 111) 127),Z4035⟩,⟨(R u15 Z524 15),Z1644,(R u86 Z2788 86),(R u15 Z524 15)⟩,⟨(R u15 Z787 15),(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),(R u15 Z787 15)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2170,Z3670,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z333,Z1430,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4060⟩,⟨Z596,Z1754,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z596⟩,⟨Z821,(R u111 Z1993 111),(R Z3201 u190 190),Z821⟩,⟨Z1182,Z2228,Z3854,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1274,Z2265,Z3928⟩,⟨Z400,(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),(R (R Z4114 u45 45) u109 109)⟩,⟨Z652,(R u98 Z1826 98),Z2994,Z652⟩,⟨(R u18 Z972 18),(R u120 Z2054 120),(R u63 Z3274 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1366 u31 31) u155 155),Z2369,Z3956⟩,⟨(R u65 Z452 65),Z1536,Z2736,Z4139⟩,⟨Z722,(R (R Z1900 u97 97) u109 109),Z3071,Z722⟩,⟨Z1063,(R u34 Z2131 34),Z3559,Z1063⟩⟩,⟨⟨(R u86 Z283 86),Z1402,(R (R Z2458 u47 47) u176 176),Z4041⟩,⟨Z546,(R (R Z1655 u95 95) u128 128),(R u120 (R u86 Z2795 86) 120),Z546⟩,⟨Z791,(R u98 Z1950 98),(R u63 Z3126 63),Z791⟩,⟨Z1133,(R (R Z2195 u47 47) u171 171),Z3756,Z1133⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1444 u84 84) u90 90),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4067⟩,⟨Z604,(R Z1769 u33 33),Z2912,Z604⟩,⟨(R Z826 u79 79),(R Z2007 u119 119),(R (R Z3225 u125 125) u128 128),(R Z826 u79 79)⟩,⟨(R u86 Z1210 86),Z2233,Z3896,(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1283 u81 81) u90 90),Z2269,Z3934⟩,⟨Z404,Z1503,(R (R Z2673 u50 50) u56 56),Z4121⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1838 98),(R (R Z3016 u90 90) u114 114),(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z984 18),Z2059,Z3353,(R u18 Z984 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1375,Z2375,Z4017⟩,⟨Z498,(R u86 Z1546 86),(R (R Z2750 u119 119) u125 125),Z4156⟩,⟨(R u15 Z779 15),(R u34 Z1910 34),(R Z3093 u188 188),(R u15 Z779 15)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2152 98),Z3632,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z300,Z1410,(R u111 Z2463 111),Z4048⟩,⟨Z558,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2821 63),Z558⟩,⟨Z797,(R (R Z1979 u47 47) u167 167),(R u63 Z3139 63),Z797⟩,⟨(R (R Z1154 u31 31) u151 151),(R u111 Z2203 111),Z3794,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z353,Z1456,Z2604,Z4073⟩,⟨Z610,Z1791,Z2947,Z610⟩,⟨Z917,Z2016,(R u63 Z3232 63),Z917⟩,⟨(R u120 Z1217 120),Z2241,Z3903,(R u120 Z1217 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
