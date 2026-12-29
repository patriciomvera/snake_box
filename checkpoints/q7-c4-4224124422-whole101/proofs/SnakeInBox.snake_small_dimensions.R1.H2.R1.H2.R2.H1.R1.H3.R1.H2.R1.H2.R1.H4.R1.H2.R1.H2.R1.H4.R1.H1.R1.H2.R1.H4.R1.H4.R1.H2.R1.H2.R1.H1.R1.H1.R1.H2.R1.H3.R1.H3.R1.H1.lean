import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 63225610018867) (lf 6241869909) (lf 100065759117336)) (node (lf 5570224147) (lf 103916332548268) (lf 1630362445917274154) (lf 131956831289446)) (node (lf 32437673615371) (lf 129207314768011) (lf 16712007896) (lf 32437673615371)) (node (lf 6912663591) (lf 1744981) (lf 3408215) (lf 6912663591))) (node (node (lf 13356032135) (lf 1482805) (lf 6376087583) (lf 131951865233436)) (node (lf 17044108140563) (lf 56630687883271) (lf 130307900154029) (lf 17044108140563)) (node (lf 120409073868947) (lf 15906611405) (lf 3211543) (lf 120409073868947)) (node (lf 11879653513) (lf 1761367) (lf 3457383) (lf 11879653513))) (node (node (lf 11476885643) (lf 100617260679318) (lf 16242229475) (lf 117659958689846)) (node (lf 118208171548823) (lf 5973286983) (lf 1990771) (lf 118208171548823)) (node (lf 10551960966121102983190) (lf 7583965261) (lf 3244331) (lf 10551960966121102983190)) (node (lf 3288703019) (lf 5973401673) (lf 3178869) (lf 3288703019))) (node (node (lf 647179) (lf 1414163272303001642) (lf 66527500755017) (lf 119860592590926)) (node (lf 88520954929301) (lf 50033081294923) (lf 1675403390463148084) (lf 88520954929301)) (node (lf 88521357631641) (lf 63227757748243) (lf 3178821) (lf 88521357631641)) (node (lf 7583703085) (lf 1117012018828214424) (lf 3506559) (lf 7583703085)))) (node (node (node (lf 1204363) (lf 63225878437907) (lf 121510733389981) (lf 119856968712216)) (node (lf 12013723795) (lf 12483739806) (lf 129207851638955) (lf 131957099724906)) (node (lf 50031738707979) (lf 1053962173263995018) (lf 3195139) (lf 50031738707979)) (node (lf 127005875314855) (lf 7852499029) (lf 3391835) (lf 127005875314855))) (node (node (lf 110511187370119) (lf 958517) (lf 5973352481) (lf 102265185058846)) (node (lf 30238650327059) (lf 127007486189767) (lf 1974385) (lf 30238650327059)) (node (lf 8043618172539877081226) (lf 44535523139655) (lf 3490079) (lf 8043618172539877081226)) (node (lf 3959791659) (lf 12617996333166656897046) (lf 3457387) (lf 3959791659))) (node (node (lf 86321394720907) (lf 991287) (lf 1612345848116297766) (lf 131953610063926)) (node (lf 118208171532435) (lf 7047159881) (lf 1666395641519685682) (lf 118208171532435)) (node (lf 87971601793174) (lf 132505178595533) (lf 3277107) (lf 87971601793174)) (node (lf 7315365933) (lf 5973385241) (lf 3252619) (lf 7315365933))) (node (node (lf 647199) (lf 12685107371) (lf 132506789404873) (lf 136353267253326)) (node (lf 720660063086346376) (lf 12175256455500821782538) (lf 136905641074869) (lf 720660063086346376)) (node (lf 88521290514576) (lf 120410953392339) (lf 3162439) (lf 88521290514576)) (node (lf 925745) (lf 12765570287955625001034) (lf 86871082516496) (lf 925745)))) (node (node (node (lf 319495) (lf 133602945179827) (lf 121510666272924) (lf 136349643374616)) (node (lf 14161436819) (lf 178126521466952) (lf 129207784521898) (lf 1966192)) (node (lf 120407194837147) (lf 7315529805) (lf 3326211) (lf 120407194837147)) (node (lf 126456052375686) (lf 14295916693) (lf 3375457) (lf 126456052375686))) (node (node (lf 1138699) (lf 16443154581) (lf 1585318751787155488) (lf 126454441230366)) (node (lf 47830836371463) (lf 127008023109831) (lf 1657386792527724592) (lf 47830836371463)) (node (lf 6936696433977169445004) (lf 114363102478534) (lf 3227941) (lf 6936696433977169445004)) (node (lf 7181131819) (lf 119311441748119) (lf 3285391) (lf 7181131819))) (node (node (lf 112710479126669) (lf 991273) (lf 127558852821190) (lf 117660227125306)) (node (lf 118209782210711) (lf 13490512009) (lf 134706483585203) (lf 118209782210711)) (node (lf 2214846489) (lf 132505178595473) (lf 3391803) (lf 2214846489)) (node (lf 15906250925) (lf 136903762043093) (lf 3187075) (lf 15906250925))) (node (node (lf 114910844690577) (lf 846779546229620890) (lf 136905372803273) (lf 136353804124246)) (node (lf 972865490711134344) (lf 129206509478091) (lf 66528306077785) (lf 972865490711134344)) (node (lf 1417385) (lf 133604958691475) (lf 3162443) (lf 1417385)) (node (lf 7583703081) (lf 121510733439179) (lf 119856431841296) (lf 7583703081)))) (node (node (node (lf 11208302727) (lf 133603213598867) (lf 778319) (lf 102265050841116)) (node (lf 117108525703317) (lf 14228750536) (lf 1639370194860736556) (lf 117108525703317)) (node (lf 120407060603019) (lf 15906480331) (lf 3514795) (lf 120407060603019)) (node (lf 860201) (lf 16443482325) (lf 3539297) (lf 860201))) (node (node (lf 2885902347) (lf 3691405335) (lf 194621209362531) (lf 136350046027806)) (node (lf 87421443301523) (lf 963883583378350214) (lf 132506990739632) (lf 87421443301523)) (node (lf 1302559) (lf 1712209) (lf 3162407) (lf 1302559)) (node (lf 129205167038635) (lf 118761685827734) (lf 3506545) (lf 129205167038635))) (node (node (lf 253969) (lf 33539064487963) (lf 1908841) (lf 131953878499386)) (node (lf 7896026205551489900690) (lf 15638143177) (lf 134156727763122) (lf 7896026205551489900690)) (node (lf 2214830097) (lf 1728595) (lf 3350935) (lf 2214830097)) (node (lf 352295) (lf 136903762043033) (lf 3383707) (lf 352295))) (node (node (lf 936845490254913676) (lf 4094124061) (lf 1117020816129196200) (lf 131956025983066)) (node (lf 50029859676187) (lf 129206375243915) (lf 136905574121688) (lf 50029859676187)) (node (lf 1368103) (lf 133605361344659) (lf 3490127) (lf 1368103)) (node (lf 97318323159184) (lf 120960977617050) (lf 136349106503696) (lf 97318323159184))))) (node (node (node (node (lf 141838208024582) (lf 32439284424723) (lf 6241869901) (lf 102264782405656)) (node (lf 3422773267) (lf 1532087) (lf 1630361895557480490) (lf 133056342933606)) (node (lf 50029859659787) (lf 1053962173398221003) (lf 3129438) (lf 50029859659787)) (node (lf 6912532487) (lf 5973385299) (lf 3424599) (lf 6912532487))) (node (node (lf 891803995751907463) (lf 434227) (lf 6376054863) (lf 136349911810076)) (node (lf 30238247673875) (lf 12027664488512367419398) (lf 132507057627309) (lf 30238247673875)) (node (lf 120409073868939) (lf 14832738445) (lf 3359007) (lf 120409073868939)) (node (lf 15637815465) (lf 48934106587207) (lf 3309929) (lf 15637815465))) (node (node (lf 13624369291) (lf 450613) (lf 16242262243) (lf 119858981978166)) (node (lf 100615582834823) (lf 7047028807) (lf 63228563054643) (lf 100615582834823)) (node (lf 10805829787) (lf 7583965257) (lf 3457327) (lf 10805829787)) (node (lf 4094009387) (lf 8120901719) (lf 3277173) (lf 4094009387))) (node (node (lf 253959) (lf 1414163272303001626) (lf 13282196222757367775272) (lf 126457662455886)) (node (lf 84122774184073) (lf 58829979639883) (lf 1675405039931916340) (lf 84122774184073)) (node (lf 88521357631633) (lf 63228026183699) (lf 3227973) (lf 88521357631633)) (node (lf 401449) (lf 1794139) (lf 3539327) (lf 401449)))) (node (node (node (lf 9799024774) (lf 11289668611578937106450) (lf 121510666338508) (lf 126454038577176)) (node (lf 14161207443) (lf 499761) (lf 129758144512202) (lf 136355146301546)) (node (lf 87421711769747) (lf 1679437) (lf 3227907) (lf 87421711769747)) (node (lf 127005875298439) (lf 14564368595) (lf 3473755) (lf 127005875298439))) (node (node (lf 92919001391241) (lf 16443154611) (lf 1585318752055656528) (lf 113260301500446)) (node (lf 47830836371475) (lf 113812943986823) (lf 62129722695761) (lf 47830836371475)) (node (lf 121506840682651) (lf 5436465227) (lf 3522847) (lf 121506840682651)) (node (lf 7181017131) (lf 12617996333166656798742) (lf 3178861) (lf 7181017131))) (node (node (lf 112709673787531) (lf 434201) (lf 1612345848116068390) (lf 136351656640566)) (node (lf 118209782145171) (lf 14027399367) (lf 1666395090623021106) (lf 118209782145171)) (node (lf 1318945) (lf 114912858316945) (lf 3309875) (lf 1318945)) (node (lf 11879686315) (lf 8120901705) (lf 3375481) (lf 11879686315))) (node (node (lf 9961593097067841011718) (lf 12550824107) (lf 132506789404841) (lf 1687630)) (node (lf 7969714099905612644488) (lf 12175328513094859710474) (lf 134706416484532) (lf 7969714099905612644488)) (node (lf 88521290481808) (lf 133605092925651) (lf 3211591) (lf 88521290481808)) (node (lf 3288702993) (lf 12765570287955625000986) (lf 100065222246416) (lf 3288702993)))) (node (node (node (lf 581639) (lf 133603213615283) (lf 121510263619740) (lf 1245208)) (node (lf 7748434236364146507923) (lf 1679561) (lf 1941613) (lf 1982578)) (node (lf 102814874558611) (lf 7315628109) (lf 3350935) (lf 102814874558611)) (node (lf 1384489) (lf 14832836821) (lf 3440993) (lf 1384489))) (node (node (lf 221195) (lf 1098981675319574676) (lf 1859683) (lf 128653464518686)) (node (lf 47832447049751) (lf 118211393151111) (lf 1657386792259289136) (lf 47832447049751)) (node (lf 8117288054694580748428) (lf 13960339658) (lf 3260709) (lf 8117288054694580748428)) (node (lf 7181000715) (lf 118211661586583) (lf 3375473) (lf 7181000715))) (node (node (lf 918828891648401546) (lf 991257) (lf 127558852821158) (lf 119859250413626)) (node (lf 118209782145159) (lf 14564335817) (lf 133605898215603) (lf 118209782145159)) (node (lf 2214846481) (lf 132505178579089) (lf 3506491) (lf 2214846481)) (node (lf 15906349229) (lf 119311441764505) (lf 3219847) (lf 15906349229))) (node (node (lf 792721505079361672) (lf 1548349) (lf 136905372803241) (lf 1753174)) (node (lf 972865490711117960) (lf 113813212455051) (lf 8121032793) (lf 972865490711117960)) (node (lf 1482921) (lf 133605361377491) (lf 3293515) (lf 1482921)) (node (lf 7583703057) (lf 120410684874907) (lf 126453501706256) (lf 7583703057)))) (node (node (node (lf 13355786375) (lf 837769598330101906) (lf 778271) (lf 113260167282716)) (node (lf 954862087250813074) (lf 1630279) (lf 1639371844329504812) (lf 954862087250813074)) (node (lf 120409073885339) (lf 13758980237) (lf 3547567) (lf 120409073885339)) (node (lf 11879653543) (lf 14832803989) (lf 3162467) (lf 11879653543))) (node (node (lf 10403029131) (lf 1396146124410372118) (lf 194621209395299) (lf 1294366)) (node (lf 100615582834835) (lf 1035941177416278150) (lf 132506990543024) (lf 100615582834835)) (node (lf 2214846491) (lf 5436465225) (lf 3211559) (lf 2214846491)) (node (lf 129204227498123) (lf 118211594469526) (lf 3359091) (lf 129204227498123))) (node (node (lf 647185) (lf 33539064422427) (lf 66528037642343) (lf 136351925076026)) (node (lf 7896026205551489900678) (lf 14564270217) (lf 133605831098546) (lf 7896026205551489900678)) (node (lf 270365) (lf 50033618231379) (lf 3375425) (lf 270365)) (node (lf 166029477363750) (lf 136903762026649) (lf 3408255) (lf 166029477363750))) (node (node (lf 936845490254913672) (lf 11658617006051033448476) (lf 1117024664621220008) (lf 136354072559706)) (node (lf 50031738724379) (lf 129207314800843) (lf 16712106216) (lf 50031738724379)) (node (lf 3691323431) (lf 981902380739747986) (lf 3162451) (lf 3691323431)) (node (lf 131953275011240) (lf 120960977551514) (lf 1179664) (lf 131953275011240))))) (node (node (node (node (lf 1138823) (lf 63225878470707) (lf 6241869853) (lf 113259898847256)) (node (lf 14161191059) (lf 1532063) (lf 130307900334283) (lf 136354877866086)) (node (lf 50031738740763) (lf 981897982156300426) (lf 3162371) (lf 50031738740763)) (node (lf 10847144912192706764806) (lf 6241820755) (lf 3490135) (lf 10847144912192706764806))) (node (node (lf 84122371432583) (lf 4094074931) (lf 6376054815) (lf 1277980)) (node (lf 30238650343447) (lf 12027736546106405347334) (lf 130307833036972) (lf 30238650343447)) (node (lf 6862900449933387776138) (lf 8707854109071898132620) (lf 3408159) (lf 6862900449933387776138)) (node (lf 15637749897) (lf 48934106587159) (lf 3342697) (lf 15637749897))) (node (node (lf 13624500363) (lf 450601) (lf 1892455) (lf 126456051843126)) (node (lf 118207768879239) (lf 5973352521) (lf 1666395641519816786) (lf 118207768879239)) (node (lf 10805829783) (lf 5436416017) (lf 3522863) (lf 10805829783)) (node (lf 7315234859) (lf 5973401625) (lf 3309941) (lf 7315234859))) (node (node (lf 5301854215) (lf 1414163272302936090) (lf 13282196226605859799080) (lf 131955220676686)) (node (lf 119307817394325) (lf 50033081278475) (lf 136905641320661) (lf 119307817394325)) (node (lf 88521357598865) (lf 12470512451469814947858) (lf 3293509) (lf 88521357598865)) (node (lf 7583703081) (lf 51133398278171) (lf 83572547584016) (lf 7583703081)))) (node (node (node (lf 1105927) (lf 11289920813158069854226) (lf 995415378645057692) (lf 128653061865496)) (node (lf 12013756563) (lf 499745) (lf 129758144512170) (lf 1917034)) (node (lf 87421711769739) (lf 5436448843) (lf 3260675) (lf 87421711769739)) (node (lf 100066833784966) (lf 14832804051) (lf 3490139) (lf 100066833784966))) (node (node (lf 110511187435657) (lf 12685058197) (lf 1585318752055656480) (lf 117658348077086)) (node (lf 47832446984211) (lf 127008023060679) (lf 1657386792527921232) (lf 47832446984211)) (node (lf 121506572230797) (lf 12322848423588720623686) (lf 3178789) (lf 121506572230797)) (node (lf 58827831877675) (lf 12617996332616565440534) (lf 3244397) (lf 58827831877675))) (node (node (lf 95118293049483) (lf 991285) (lf 1612345298024710182) (lf 1490998)) (node (lf 100615985488007) (lf 14564270279) (lf 134706483716307) (lf 100615985488007)) (node (lf 2214846493) (lf 132505178595529) (lf 3424567) (lf 2214846493)) (node (lf 15906218155) (lf 5973286937) (lf 3424633) (lf 15906218155))) (node (node (lf 5436219409) (lf 12550824091) (lf 136904835915977) (lf 119861129461846)) (node (lf 972865490711134356) (lf 12175328519691929477130) (lf 136355885252788) (lf 972865490711134356)) (node (lf 368681) (lf 118211795902611) (lf 3293511) (lf 368681)) (node (lf 7583703085) (lf 12765570287955624935450) (lf 102264245534736) (lf 7583703085)))) (node (node (node (lf 4764917767) (lf 133602810945683) (lf 778331) (lf 86871887822876)) (node (lf 86321931657363) (lf 1745097) (lf 62129722712141) (lf 2031736)) (node (lf 120407060603027) (lf 14027432139) (lf 3449251) (lf 120407060603027)) (node (lf 335911) (lf 16443449557) (lf 3490145) (lf 335911))) (node (node (lf 352267) (lf 1499191) (lf 63229100089443) (lf 131951999451166)) (node (lf 47832446984199) (lf 127007486173319) (lf 132506789224625) (lf 47832446984199)) (node (lf 8117414157133615939724) (lf 13960339654) (lf 3309861) (lf 8117414157133615939724)) (node (lf 10994736881380184383498) (lf 118761685926086) (lf 3457393) (lf 10994736881380184383498))) (node (node (lf 2080514059) (lf 1531963) (lf 127558852591782) (lf 126456320278586)) (node (lf 6715326495144419672198) (lf 15638077641) (lf 134156727894226) (lf 6715326495144419672198)) (node (lf 270367) (lf 132505178546321) (lf 3522875) (lf 270367)) (node (lf 15906218125) (lf 136903762043081) (lf 3416479) (lf 15906218125))) (node (node (lf 936836693155217544) (lf 4094124085) (lf 132506789159081) (lf 126458467762266)) (node (lf 1269787) (lf 129207314784459) (lf 1693419988130267224) (lf 1269787)) (node (lf 1482925) (lf 120410953375891) (lf 3342667) (lf 1482925)) (node (lf 132503030833297) (lf 120960977617098) (lf 128652524994576) (lf 132503030833297)))) (node (node (node (lf 11208417415) (lf 1089971177462849682) (lf 6376087639) (lf 119857237147676)) (node (lf 954862087519248530) (lf 56630687899719) (lf 132507057873101) (lf 954862087519248530)) (node (lf 120407194820755) (lf 14832771277) (lf 3383707) (lf 120407194820755)) (node (lf 11342766217) (lf 16443416725) (lf 3342691) (lf 11342766217))) (node (node (lf 11476770955) (lf 12282388631) (lf 133606435250403) (lf 102266795671606)) (node (lf 118207768879251) (lf 1035945575462789254) (lf 132506722107568) (lf 118207768879251)) (node (lf 2214846487) (lf 7583965263) (lf 3309863) (lf 2214846487)) (node (lf 129205167022219) (lf 1777753) (lf 3391859) (lf 129205167022219))) (node (node (lf 253963) (lf 32439015923739) (lf 62129454243913) (lf 1523770)) (node (lf 7896026205551422750854) (lf 15638012041) (lf 2007157) (lf 7896026205551422750854)) (node (lf 270361) (lf 63228026216531) (lf 3522881) (lf 270361)) (node (lf 1450033) (lf 136903761928345) (lf 3441023) (lf 1450033))) (node (node (lf 1204243) (lf 103916399665309) (lf 1925227) (lf 1785946)) (node (lf 32437673615379) (lf 120410416439435) (lf 16712106200) (lf 32437673615379)) (node (lf 6912548903) (lf 1089988771796639890) (lf 3277139) (lf 6912548903)) (node (lf 1466419) (lf 120410617757850) (lf 85772107743256) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 63225610002451) (lf 121510733455517) (lf 117657945423896)) (node (lf 10403111059) (lf 1499295) (lf 130307900137643) (lf 1884262)) (node (lf 50031738707987) (lf 1053955576194228362) (lf 3187075) (lf 50031738707987)) (node (lf 100616656707719) (lf 7852433491) (lf 3359067) (lf 100616656707719))) (node (node (lf 92919001325703) (lf 499765) (lf 6241853521) (lf 100066161770526)) (node (lf 47830836387863) (lf 118211393167559) (lf 131957301805228) (lf 47830836387863)) (node (lf 8043618171440365453450) (lf 1695823) (lf 3473695) (lf 8043618171440365453450)) (node (lf 1400875) (lf 12617996333166656897094) (lf 3391851) (lf 1400875))) (node (node (lf 909820593553113227) (lf 450585) (lf 1612345848116297798) (lf 128655075131446)) (node (lf 118209782161559) (lf 7047094345) (lf 1666395641519816754) (lf 118209782161559)) (node (lf 10671579287) (lf 7583965201) (lf 3162419) (lf 10671579287)) (node (lf 4094042157) (lf 8120901717) (lf 3342709) (lf 4094042157))) (node (node (lf 647175) (lf 1414162721943142426) (lf 136905372803303) (lf 133054732320846)) (node (lf 119307817394313) (lf 58829979607051) (lf 136905641320629) (lf 119307817394313)) (node (lf 88521223381137) (lf 12470512453668838203410) (lf 3342661) (lf 88521223381137)) (node (lf 401425) (lf 51133398212635) (lf 85771570872336) (lf 401425)))) (node (node (node (lf 188423) (lf 11289920815357093109778) (lf 121510666338460) (lf 131951596797976)) (node (lf 14161240211) (lf 175925887369248) (lf 129758144315562) (lf 136355548954736)) (node (lf 102815008792731) (lf 6241755211) (lf 3293443) (lf 102815008792731)) (node (lf 126455112851590) (lf 16443416787) (lf 3318163) (lf 126455112851590))) (node (node (lf 900812294652502150) (lf 16443220149) (lf 1585318752055590944) (lf 119857371365406)) (node (lf 30238650327047) (lf 118210990497927) (lf 1657386792527921200) (lf 30238650327047)) (node (lf 121506840682645) (lf 114363102478534) (lf 3195173) (lf 121506840682645)) (node (lf 3959775243) (lf 119311441748167) (lf 3342701) (lf 3959775243))) (node (node (lf 95118293082253) (lf 335897) (lf 128108608643271) (lf 113262180548666)) (node (lf 118208171532423) (lf 15638012103) (lf 134706483716275) (lf 118208171532423)) (node (lf 2214846493) (lf 114912858284177) (lf 3522871) (lf 2214846493)) (node (lf 12685025453) (lf 8120901657) (lf 3449251) (lf 12685025453))) (node (node (lf 114910844559501) (lf 12550758555) (lf 136904835915945) (lf 131955757547606)) (node (lf 972861642219094152) (lf 120410416455883) (lf 2039929) (lf 972861642219094152)) (node (lf 160532187676712) (lf 133605361361107) (lf 3342663) (lf 160532187676712)) (node (lf 3288670225) (lf 12765570287405265141786) (lf 113259361976336) (lf 3288670225)))) (node (node (node (lf 10134560903) (lf 133602945163411) (lf 778327) (lf 100066027552796)) (node (lf 99516339658901) (lf 1745101) (lf 62129722712109) (lf 99516339658901)) (node (lf 102814874558603) (lf 14832738507) (lf 3482023) (lf 102814874558603)) (node (lf 401449) (lf 14564368533) (lf 3514795) (lf 401449))) (node (node (lf 614411) (lf 3691405351) (lf 194620672491619) (lf 133051511095326)) (node (lf 84023517546404981246148614) (lf 127008023044231) (lf 132506990739664) (lf 84023517546404981246148614)) (node (lf 8117414157133615890572) (lf 13893189830) (lf 3326245) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 118761685926038) (lf 3482023) (lf 102815948431499))) (node (node (lf 139271) (lf 33539064487979) (lf 127008761233574) (lf 128655343566906)) (node (lf 7895918115861830975622) (lf 14027399305) (lf 134156727894194) (lf 7895918115861830975622)) (node (lf 2214830105) (lf 941365585509941392) (lf 3277117) (lf 2214830105)) (node (lf 401451) (lf 119311441666201) (lf 3359103) (lf 401451))) (node (node (lf 936845489248239752) (lf 4094124077) (lf 1080992019110232232) (lf 128657491050586)) (node (lf 32437673631771) (lf 120410282221707) (lf 136905641238745) (lf 32437673631771)) (node (lf 12081004712) (lf 133605092909203) (lf 3359055) (lf 12081004712)) (node (lf 132503030800529) (lf 990912328639266970) (lf 131951059927056) (lf 132503030800529)))) (node (node (node (lf 13355901063) (lf 1089973376486105234) (lf 6376087631) (lf 128653330300956)) (node (lf 1237015) (lf 56630687948871) (lf 132507057873069) (lf 1237015)) (node (lf 120407194820747) (lf 15906513101) (lf 3211535) (lf 120407194820747)) (node (lf 15637749927) (lf 9003002018649834406036) (lf 3424615) (lf 15637749927))) (node (node (lf 13624254603) (lf 12282290327) (lf 15705358563) (lf 113261912113206)) (node (lf 87421443301511) (lf 5436416071) (lf 1085497268139327664) (lf 87421443301511)) (node (lf 2080595991) (lf 5436465169) (lf 3162411) (lf 2080595991)) (node (lf 102266125508746) (lf 5973401685) (lf 3424627) (lf 102266125508746))) (node (node (lf 5301854219) (lf 11584825526706189451290) (lf 62129454243881) (lf 117661569302606)) (node (lf 1253401) (lf 1663051) (lf 66528306159701) (lf 1253401)) (node (lf 270353) (lf 50033618214931) (lf 3547567) (lf 270353)) (node (lf 401453) (lf 1117012018962530504) (lf 3473791) (lf 401453))) (node (node (lf 3422740499) (lf 103916399599773) (lf 1630362445917470762) (lf 128658296356966)) (node (lf 50029859659795) (lf 129206509461643) (lf 136905574121688) (lf 50029859659795)) (node (lf 3691307015) (lf 1089990970819895442) (lf 3359063) (lf 3691307015)) (node (lf 32439284441139) (lf 1810525) (lf 86871619387416) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcb234bc3730769 0x1a6e19e86998832 0xcca34ec2d30531 0xb2c199469f8672) (w 0x1642f946a1866e 0x148e2ec85228d47 0x502352c5d90ab5 0xd2c19946a7820a)) (q (w 0x157628d855c8d53 0x11422e6c5cf0b99 0xb5419a46ab887a 0x1abe1eb82988d5b) (w 0x1ac60aa841b0861 0x1642359c45b09e9 0x175c28145238a46 0x17642eb451d8a3a))) (q (q (w 0x1ade28185910d6b 0x163c29a46b98862 0x1aee148816f0aca 0x11342d0c5170b41) (w 0x140c35a85ca8d7b 0xbec1fa46b38d66 0x1afe14d83368d6b 0x11ea360c3b3066d)) (q (w 0xacc19b46c3833e 0xcd418a869c8d8b 0x1b2618a83348d8f 0xd3e1a5834f0531) (w 0x14aa365c2f30531 0x17242d646cd8a36 0x5bc24c85310b5b 0x12642d685628a63)))) (q (q (q (w 0x6040ed45638522 0x1b3e266848a8b5b 0x178a368c5e10a05 0x14ae29585030a36) (w 0xcd2369c2790c41 0x3141dc46d58536 0x105420b866c8daf 0x1b1e36383368db3)) (q (w 0x12ca36dc2fd066d 0x16cc21886dd89e6 0x86400546df8b22 0x14b42e885468dc3) (w 0xee22a3c16f041a 0xa62371c2cb05a6 0x1b9616582bb0692 0x1652373c3d90a01))) (q (q (w 0x165c2bc46e98b2e 0x145628a854c8af3 0x16442a6c5d90b0d 0x15462ea85508b0f) (w 0x44e08981170015 0x140a375c2b1065d 0xf4c35745dd8bba 0x150e28b85428d5f)) (q (w 0x15fa2c1c5cf0b05 0x21c06e457f8bb2 0x151628d85448ddb 0x1bbe32082490ce1) (w 0x1bc632083c30c95 0x14a22bfc57f0b21 0x158414845198a32 0x5bc28985368a53))))) (q (q (q (q (w 0x14de04583f88a27 0x15da379c375076d 0x17542c445778bb2 0xcd22c0c5810deb) (w 0xbf41fa46f7854e 0x1bee13c86248df3 0x140c14786a50bad 0x1a9621a86328baf)) (q (w 0x12f21b6c36d076d 0x178237ec19b033e 0xb6425e45e18b2e 0x145c2da46ff85a6) (w 0x1c0618f84a68a2f 0xff2381c2b50669 0x173c2df470586b2 0x16ee2ec85ba8b7f))) (q (q (w 0x14122ecc2b30669 0xc29687078ba2 0x6ac0d9870982de 0x16f62ea85bc8e17) (w 0xa386c2490d15 0xaf2282c5070a0a 0x7c19a45078596 0xcdc28383328e1f)) (q (w 0x91c12486108a0f 0x1c4e0d8865a8e23 0x18fa333c4190ccd 0x106433447158832) (w 0x105420c86608e2f 0x1c6e1a682988e33 0x181a28dc51b0aa9 0x6042264555848e)))) (q (q (q (w 0x1c7e17f83368e3b 0x1c8602080430921 0x197a391c2fb066d 0xff232fc419082e) (w 0x16a2392c12106ea 0x6c424047278b6e 0x169e2ea85a68903 0xcd2394c38f06f9)) (q (w 0x10d4241472b869a 0x1cbe28d82608e5b 0x15ea398c2490e2d 0x17442b8457b8ba2) (w 0x1cce17d83fc8ae3 0x1cd60f481e70bed 0xcda2cfc5cf0b3d 0xe4c14c45cf8562))) (q (q (w 0xc7437183b70e6f 0x12ec0d184788e73 0xacc1dd473b896e 0xa641c983f88e7b) (w 0x1d061c682988e7f 0xa9c1fd831d0e72 0x1d0e02183328e73 0x15823a2c4590a01)) (q (w 0x158614880030e0e 0x7fe0ff82030e11 0x1042383c38b07e9 0xcda207c40f052e) (w 0x165c2dc44118086 0x1d1e1b983b68b73 0x135236bc6af0dad 0xdbc1fc87498732)))))) (q (q (q (q (q (w 0x1d3617d832e8e97 0x1d3e1dd82cd076d 0x1da3a8c0590bd5 0x10b23a9c31d0646) (w 0xfe23aac1410a46 0x5023abc3fd062e 0x14923acc425014e 0x1adc21645d58baa)) (q (w 0x1d7637a85da8eb7 0x15823afc50307d2 0x1152170c2e105ca 0xc1a172c2d50596) (w 0xc1e1fc83f50086 0xba3b0c3210949 0x12f23b1c01b05a2 0x17542c4476588ce))) (q (q (w 0xd7c1ad85608b13 0xd7e2ef850286b7 0x7443b045d58b6e 0x162a2efc4bd096e) (w 0x120c1f485a90b6e 0x148c218458b85c6 0x16de07b81408b53 0xcca3b0c2b10775)) (q (w 0x161c216476785be 0x14442ac85748ed3 0x16523b5c00305d6 0x16a40a045958b72) (w 0x12b619e84ac8b53 0x11ae0c4846b08a5 0x16122dcc19b031d 0x17861d585030bc2)))) (q (q (q (w 0x140a3b6c52b0d4d 0x159c14845db8bb6 0x14ae29581408acf 0x17822c2c5970b09) (w 0x146c2f145e18166 0x1dc628182670edf 0xeda2a7c55f0a9d 0x1d6a2afc3b5003e)) (q (w 0x1adc215477382ba 0x1dde2a7823a8eeb 0x1de62af82bb0769 0x10ba3bdc33d0961) (w 0x5541f5877d8b0e 0x17542da477f820a 0x175605981408b6b 0xea23c0c45b088d))) (q (q (w 0x14022c9c5930b06 0x624229478388de 0x84426b478588de 0xcf43ba478789ce) (w 0x114c01082b88eeb 0x115a3c5c4510f13 0x1b0c22b478d856a 0x119c27c46c388a2)) (q (w 0x1e4617f83328f1f 0x1e4e0d382df091d 0xfb2133c10504cd 0x15941484795820a) (w 0x159617a83f48523 0x135426d822b09d9 0xbc41a483328f2f 0x13f23cdc2990f33))))) (q (q (q (q (w 0x165c2c6479d87b6 0x165e09183fc8b1b 0xe7a3b7c76f0a05 0x1dbc131439f8132) (w 0x122c02283048edf 0x1d741f5479f891a 0xa7c196475d8a06 0x1e8e14f869a8f43)) (q (w 0x12da3d2c2b10769 0x108435347a788ce 0x16a620d85a88d4f 0xa287c50f0005) (w 0x142400145118a22 0x142e28580028a13 0x5ba001c50d0005 0x14bc0b7450d8a5a))) (q (q (w 0x14be299816e8a5b 0x140a0b7c53502dd 0x17442cd45038bc6 0x14d62e885688a67) (w 0x14fa29cc5d10a71 0x174c284453f8ba2 0x14b62e9852c8a13 0xa285c5c90a15)) (q (w 0x16c429740038b62 0x15a62c7856c8a5f 0x143a2b6c58f0ae5 0x163c148450f8b1e) (w 0x14462ac85108523 0x17822acc4250ba9 0xb8c3d04573884a 0x5c423c84bc8b1f)))) (q (q (q (w 0x11e639d84a503a2 0x12ea2cdc3170665 0x143c2a545b18642 0x174617783328b93) (w 0x136a2e9c38d0e91 0x12922eac4d7071e 0x178625b84bd03a2 0xdea2f1c4e50f1d)) (q (w 0x119c2ef47498116 0x1e860e684a68bbf 0xa923d4c48b0922 0x1ea23d5c5110ade) (w 0xd641da47a985f6 0x153434d83e90536 0xb8c3af45778aee 0x1eb606083b68ebf))) (q (q (w 0xdfa2d7c5130b5d 0x1ebe1dc83b50116 0x11a422847b1855a 0xa543d847b3855a) (w 0x1ed615684508f63 0x1eca3dbc2ad0771 0x3041dc47b3887a 0x1eee21e87968f73)) (q (w 0x122a3dec0c10291 0x8a427047bf887a 0xbd4245422989ea 0xdc17644e1893a) (w 0xc6c03a42ed865a 0x1f0628985a489eb 0x1f0e22b82cf08a5 0x1e7a2c9c5930859))))))) (q (q (q (q (q (q (w 0x1f1621e87bf062e 0x24a3e3c2b70771 0x23c1be4093812a 0xa7c1d347c987f6) (w 0x1f361ac83a68f97 0x1f3e14984690bc1 0xa623e8c3590991 0x1e82204c409080e)) (q (w 0x1e8624584910642 0x10ba3e9c0cf0f8d 0x15c429446b78d6e 0x82426442ed85da) (w 0x1144010818c8fab 0xd4c25b47d788a6 0x2ac1d647d9893a 0x127424547db86c2))) (q (q (w 0x1f7e23882988fbb 0x1f861ea83d10531 0x12442508041037d 0x11b422847e38916) (w 0x1ed623687b48fcb 0x1f9e22882cd0f15 0x1fa61ee83db0531 0x14022d4c0a70b51)) (q (w 0xc7434e47eb88ce 0x11c4280469d8726 0x1f263e483f48fdb 0x13162ee85bf0989) (w 0x112a3f7c3590f59 0x1fce27c87f188b2 0x3c23fac4730a01 0x72c0fc402b8056)))) (q (q (q (w 0x1f2e1ae87ca8fef 0x136a3fcc4e709f9 0xb4c3e747fb86f2 0xc8418c83f48f9f) (w 0x1ffe18e82988ffb 0x1ed2400c04f00e5 0xbec19947b5887a 0x201624e82989007)) (q (w 0x1ad2403c2b108a1 0xebc36348098716 0x203617787c89017 0x6fa407c2f10531) (w 0xe3c14c4811839a 0x14a42b882ea9027 0x203614b880c902b 0x1b5622c86d5088d))) (q (q (w 0xa9240bc40907f5 0x561d483a7002a 0x206614a82a70f5d 0x1f72404c3931011) (w 0x7c428947dd85e2 0xa6c223481b83da 0xddc06583b6903b 0x208627284d4903f)) (q (w 0x4841fe482386d6 0xbc4354482586f2 0x209e18c84b68d53 0x1c6a414c2f1065d) (w 0x11c42f0471b8692 0xeda415c299069a 0xdbc26a482d86ee 0x20c605986a6905f))))) (q (q (q (q (w 0x1782413c8270bc1 0xcd2419c335059e 0xc5c3a0483586a2 0x20de1a485d08e83) (w 0x1712105c5490415 0x165421845498522 0x111c22c85e08b2b 0xcd4199829b05de)) (q (w 0x17860c5878c888f 0x1e360c582b508a9 0x1c7a41cc38b06fd 0x66c22a483b8562) (w 0x114416c86c2907b 0x1f9615487e4907f 0xa62420c27904c9 0xd741d44843863e))) (q (q (w 0x1ee635787b8908b 0xe9a085c10b0291 0x146c132484786ba 0xa6419084b69093) (w 0x14e18d80529097 0x2a426c0fb07d5 0xee2427c01d0116 0x14fc0da48518566)) (q (w 0x94c32548538a1a 0x215e21e849090ab 0x216619b834b0611 0x1cf415983f3066d) (w 0xee41c586c687e7 0x216e39e82b30d8f 0xcca42ec0690c7d 0x78c286485f86a2)))) (q (q (q (w 0x40c287486183be 0xc4424d486381fe 0x77c0f1816e8623 0xe541c584d490cb) (w 0xdea434c43d10cf 0xc7c247486b8716 0x15fe2bf86b090db 0xfd2358c0370ed5)) (q (w 0x1d223b5c3fb011e 0xc5418447498716 0xfbc2c083a690df 0x15262a482288b03) (w 0x1d403c81a10ec5 0x21c616c82988ec7 0x21ce21e88690fce 0x84e10984e709ad))) (q (q (w 0x185243ac2a90531 0xacc198415982b2 0x32c069800a8663 0x21e626e84fe90ef) (w 0x18ea43dc273051d 0xc74199487d8836 0x2206153833690ff 0x1ffa441c0890015)) (q (w 0x1ffe1fe83fb071a 0x1354442c22b0435 0x21bc19a488789b6 0xb3415d486f866e) (w 0x136a444c3bb076e 0x8ac26d488b86e6 0x1c22446c37309aa 0x86c26d488f8386)))))) (q (q (q (q (q (w 0x1cfa446c373111a 0x67c0c6473f8eae 0x1d82448c45108ae 0x91c30446c78d8e) (w 0xcd418a87b91127 0x22561438643066e 0x224c1ec82490cf5 0x52244bc2870c86)) (q (w 0x2c04e8899821a 0x3b41c780850462 0x13f430480c10f5a 0xacc1438643048e) (w 0x1c6436c8897112a 0x190c124867b10fa 0x3b2042c87d050e 0xe2c1dc46d9812a))) (q (q (w 0x21244ac2b30e7a 0x20442454085882a 0x1d3c39f48118922 0xac422b473f876e) (w 0xee400d80f0912f 0x924302871707b2 0x2c1f98715048e 0x52408f82870832)) (q (w 0x13ea1f9c87d010a 0x5cc118834908ee 0xf6c3f4809d0ba2 0x6c15580f101d2) (w 0x8c404e4717856a 0x1fa407684fd073a 0x1c5c19a8337062a 0x197c08886ef0aaa)))) (q (q (q (w 0x2140a4811f0016 0x21f414384170c82 0x105c2aa43f387e6 0x1ffa377c87d017e) (w 0x1c5e19b83330596 0x190244dc2fd023e 0x226c00580cd0dde 0x105c042887d0cbe)) (q (w 0x226c00540cd87e6 0x91c302465f819e 0x1c5406084190ddf 0x33406880850cbe) (w 0xa62066c3f310fa 0x155432042ad855a 0xa1c0a480c90172 0x21443e80cd023a))) (q (q (w 0xac44484085882e 0x60c0be8708819b 0x2140a1887c8307 0x2140a2887c87e7) (w 0xccc39c83368aab 0x216c00582fd0c83 0x182432fc73f06ea 0xa6415387b88e73)) (q (w 0x1cfc1b4864105de 0x51412387390cfa 0x10541f9808510fa 0x1ce629f850c8c83) (w 0x2a3dcc1450109 0x155432f489b85fa 0xa1c20a86410c86 0x13221f9c87d07e6))))) (q (q (q (q (w 0x15140ed45558b7a 0x197e15886c68c83 0xee2363c38b1015 0x1bba405c2d9059e) (w 0x5960f385ef02ca 0x91c27e83d90c09 0x16ec26484dd0e62 0x18140b0861a8993)) (q (w 0x156c147824704f2 0x193c10281650992 0x1c54142814b0832 0xdcc3338359050e) (w 0x21f404281430e7e 0x21f43dc83f30e32 0x50e1c6837c810b 0x19ca0b2c2ab0e55))) (q (q (w 0xd344194085810a 0x21620b808486fb 0x20121f9c46708a5 0xb3c15e44178dfe) (w 0x16ee16682bc8993 0x13ea30dc471096d 0x1242333c86710e2 0xae238ac48d0632)) (q (w 0x143c88891075e 0xc7c24e8477037e 0x86c0ba81730526 0x1c66048871504d6) (w 0x1c6424582f9037d 0x9ac10d817509f6 0x135404886670e2a 0x1a42f4466789ae)))) (q (q (q (w 0x1642f7471980b6 0xea238cc7190c56 0x127c246472b8166 0x199e33384fc8e63) (w 0x1292397c72f0a05 0x12e425e84a5863e 0x201621e84568f73 0xdea419c43d08a5)) (q (w 0x10143124871871a 0x188c1e785fc90fb 0x19ec1e78608913b 0x227e20286188c13) (w 0x2222196c2e30659 0x21f433e48a186ee 0x228e21a864490fb 0x10ba452c29706ad))) (q (q (w 0xb2c37e48a7867a 0x11d623a845308a2 0x7d4454c1f702ed 0x22b623384b89157) (w 0xfb2092c0430249 0xd5414c48af85c6 0x22c60d8847e86ab 0x1aaa459c15f0bd1)) (q (w 0x6fa16cc2d9059a 0x1c1bd48b5808a 0x84433348b78572 0x92431c48b989ae) (w 0xd7a45dc6270c73 0x11ea35ec4350d7a 0xf1430848bd85aa 0xf3c30346118786)))))))) (q (q (q (q (q (q (q (w 0x1344048821e8c0f 0x181c33840918456 0xb3c3bc44d18c22 0x31c31642cf876a) (w 0x22411e88848c0f 0x219c1b583b709aa 0xe5420b46118baa 0x105e28087b909f6)) (q (w 0x1ee21bec29306f9 0xa1c314462d88e6 0x55445946718506 0x21b618a886c8f73) (w 0x14a3a4c3b10e91 0x10843ca4053807e 0xd361a6861a8843 0x211230dc4250e55))) (q (q (w 0x107c2c7472b883a 0x1e5620f87ca8b1f 0x1b42212c4250fb5 0x5c4316441b8836) (w 0x162e20f858a8c5b 0x36a2c0c41d0b01 0x211a06cc0d9000e 0xf5440c40db883a)) (q (w 0x1f2e20c88a6883b 0x1d7a20cc4190ee9 0x9e42eb475f883e 0x175427684d68eeb) (w 0x93e127850c89af 0x1e22276c3ff07f1 0x1aea3c4c6ab087a 0x10d422447db8392)))) (q (q (q (w 0x211617d87169033 0xcfe335833f0bf5 0x19ac423c29f0d0d 0x229e15d83b8910b) (w 0xccc14d82df0b01 0x114c3e1847a8b03 0x1a1c22d86948f87 0x22fe02780789167)) (q (w 0x22d624688b50915 0xd6a3e0c7c108c5 0x8bc27d48c1853a 0x123438a84a6845f) (w 0x1417f8506891b 0x231616e802e9187 0x13aa303c6070bfd 0x14bc2ab48c7871e))) (q (q (w 0x155e1b984d48a5f 0x159a464c3730abd 0xb3439b481b9036 0x1402465c3b70776) (w 0x13b216ac2d505a6 0x60431f44ed86b2 0x3dc30e48cd8cc6 0x234623387d6919f)) (q (w 0x191a467c105119d 0x1d6a469c63d0362 0x23560428603079e 0x235e07d81050c29) (w 0x140a46cc0f90c31 0x236e0c086418c82 0x237632581810d09 0x1cfa46fc3510979))))) (q (q (q (q (w 0xd444748e186e6 0x220c1db488f83b6 0x238e0d381da9107 0x8ea472c1e9051d) (w 0x31400548e78406 0x23a6004821a818b 0x1e403a81a103f5 0x7540e8807891d7)) (q (w 0x23be19c880291db 0x23c60ed80350369 0x14e40ed80110309 0x121419945398a1a) (w 0x23d617e871691e7 0x1daa2b1c3130ac5 0x59414c476b85f6 0x23de17e884e82cb))) (q (q (w 0x141247cc2fd0665 0x119c27d48fb8202 0x121e243833291fb 0x123a424c8490a05) (w 0xdea47fc49d05ea 0x200a480c4db0baa 0x2142814903863e 0x241e147855d120b)) (q (w 0x2132484c0af0a09 0xe1c271490b880a 0x138e04285da870f 0x1f42486c2630aa2) (w 0xe5c09b44dd89ba 0x243e20286b68fa3 0x112422682c308c9 0x1bfc1908298889b)))) (q (q (q (w 0x3f447d44658976 0x242247dc50d0dff 0x5ec0ff49098152 0x24460d481af02fe) (w 0x132a397c1b10e5d 0x10dc1c3c4c7070e 0x143428985330b8e 0x18c02e850e898f)) (q (w 0x24560d481da9227 0x12c425782c708c5 0x1192231c1c70392 0x10438b44658726) (w 0xbec40889178922 0x20be272882e9233 0x246e0e581d1091d 0x12ec25e84a30fbd))) (q (q (w 0xd561a983548947 0x6c413044a38946 0x247e05d800a923b 0x115224dc5af0935) (w 0x171c1c345af859a 0x7a42eb49218412 0x11b41ee85009247 0x176c2d38482924b)) (q (w 0x16942264927886a 0x244c43249298a26 0x1fee10b87fa9257 0x12e2240c2e30901) (w 0x92430b4417882e 0x83e2e4820e8973 0x19aa2e4c0590c75 0x20c107461780d2)))))) (q (q (q (q (q (w 0x83e297827a8107 0x1c7213dc4a1091d 0x90c28644a1853e 0x74c0e788ac8a5f) (w 0x9ee0dc827a925b 0x17ea497c0590bed 0x3e43aa493180b2 0x24ce03188628eab)) (q (w 0x12f249ac0690cd1 0x24de1a8847303ee 0x199242ec85d0c4d 0x2154300493980d2) (w 0x6e439846018e22 0x2156034863a8e63 0x24ee2c683a507d5 0x12ca49ec80f0915))) (q (q (w 0x24ec29545b58b6a 0x1d5249dc75b0da2 0xf941d44755880a 0x1b443ad852b0b0a) (w 0x60414f86bc87cb 0x17e412485ea927f 0x250e03486349283 0x24ea3bdc1e90ef5)) (q (w 0x1a4314493b820a 0x1a432749458c9e 0x94413b816e928f 0x252e1488949849a) (w 0x19b633680b30c85 0xa9245fc1f5117d 0xc341f642a58582 0x176c35b86f5129b)))) (q (q (q (w 0xb403a494f8806 0x25e04b80e892a3 0x2da389c7130d15 0x2ac29540b78a42) (w 0x1486031891310c6 0x1dba4a9c04900e9 0x142428f4955840a 0x57c2f3406b80d6)) (q (w 0x16c2fd451f82b6 0x12e431149578cd6 0x18fc12486688973 0xf6c04c80ec92b3) (w 0x8141ae84ca92b7 0x1dd60ad877492bb 0x257e08381090a1d 0x4fc288894f0acd))) (q (q (w 0x258602e8063027a 0x23061d488c10755 0x159c4b1c4610451 0x148428884010b8a) (w 0x230409e80ab0eb6 0x172c1e1806300ba 0x14862ee85830a3a 0x1d6c215813b1299)) (q (w 0x164437a85210806 0x4ee1e1851d0bb6 0x5da133c1b104cd 0x10ae0d181cb8396) (w 0x2062290c14f0c31 0x1a431948c18302 0x25960348630929b 0x179a4b3c0690c5d))))) (q (q (q (q (w 0x19920a9c14f02a6 0x6343e145e79286 0x19640d8868892d3 0x54c0ac85e892d7) (w 0x5660a785b682a7 0x18d22e4c5c90bf5 0x5742ff492f925e 0x29c1f2496d82aa)) (q (w 0x53c2fe43e5878a 0x55c30a45fd82a2 0x1ae20abc5fd0bfe 0xf3c32d45fd867a) (w 0x215c0e687be92df 0x25be4b7860292e3 0x25ce30983c50ce5 0x26a4bac0690cc1))) (q (q (w 0x4c609881350736 0x15224bbc0690cc5 0xce438143898712 0x1974082867c92f3) (w 0x25bc0ac889c92f7 0x227641f83b882b3 0x17b24bec31d0815 0x50402c85f1020a)) (q (w 0xfde08c83f692ff 0x1a3244ec2b11139 0x1baa4c0c65d0362 0x22f43d287b111ee) (w 0xac4403883f0d86 0xac41dc46c38f86 0x1f0e0de84908f63 0xedc1dd82cd07c1)))) (q (q (q (w 0x227e44f865291ef 0x172c1a083430711 0x147435c875b0d66 0x454005438988b6) (w 0x2616010818e9307 0x18722dac45b0b69 0x19ba2dbc5b70d4e 0x1942337c60f078a)) (q (w 0x141a1e2c603078a 0x235432d49878086 0x1e416b802e91ab 0x694462498980e6) (w 0xcb620f832c834b 0x118a462c4151215 0x10543aa416d82da 0x108e211893e882b))) (q (q (w 0x22ba223c803088d 0x7d4251441f883e 0x10560a7841488c7 0x5da251c2951149) (w 0xf0c32841cd839a 0x82e001820a8ca3 0x1a1a3aac3c30ce5 0x15bc15148a58712)) (q (w 0x22be4b286628adf 0x225c44e819f0d85 0xdcc1fa46c3900e 0x14ec0008184900f) (w 0x1dc2000c52d0a8e 0x194432d452d8362 0x13641ca88f68a77 0xddc40f82170196))))))) (q (q (q (q (q (q (w 0x151e06586f2872b 0x76a0cec19d031d 0x574301465183d2 0x22761ff875a8de7) (w 0x136247bc28712d9 0x104c11e890b8732 0x11419948cb9196 0x7a445984b2927f)) (q (w 0x137c14848b38852 0xd0c13b816f0d66 0x248c34386930682 0xa1c31d44df8d72) (w 0x1a4426f86b382aa 0xa0c32e8251049a 0x12bc1a087da89bf 0x13cc128824d0dbe))) (q (q (w 0xf1c28e85b31246 0x22cc279c1e90796 0x137c348851d0b66 0x1f6e26088a489bf) (w 0x1f6a452c2870c61 0x205a26fc4df0d66 0x137c34847db8232 0x5542da88a489bf)) (q (w 0x137c27981e90852 0xffc2c944298d22 0x137e1fe83fb06b2 0x3a2279c5950965) (w 0x19ca2c9c09502ce 0x16561de83c3076e 0x6762dc819d00ed 0x17fa2dac0870015)))) (q (q (q (w 0x56604f80c702b2 0x17fc4b786a70c11 0x181a2dcc09f018e 0x1852303c09f0a56) (w 0x18aa304c15b02aa 0x554318461582aa 0xd144a585d6902f 0x59c4a8406d80da)) (q (w 0x10a62148694868b 0xd0c1c182231035 0x23143ad894f0ede 0x10143ba80fb121e) (w 0x206e368858d04f2 0x229a452c2770a25 0x229e1bf82950716 0x2c4055829d0ac1))) (q (q (w 0x18da14ec72b01b6 0xa7431546378276 0xa6c19a88af0f2a 0x18dc341429d81b6) (w 0x100c19c8287053a 0xf0c3ad86b90802 0x1b442c280310ce6 0x7241f38848853b)) (q (w 0x10d445884830936 0x1a34343824d04a2 0x169c32e89810d26 0x7263ad84030bb6) (w 0x181c30181050bfd 0xe8406880c704a6 0x10a425481c887cf 0x16e606885b88c6f))))) (q (q (q (q (w 0x11e4341c3510b91 0xa5414b82bb08f3 0x16541dc837f050e 0x18dc1de83cf0b72) (w 0x243688519053a 0x36a14ec2830852 0xce43c88693110a 0xf0c36886b90b0a)) (q (w 0x229c44442bb8ce6 0xce43c883e70f2b 0x1e421f3c0090d72 0x16e43ca82870d06) (w 0x1b4428c83e7079e 0xa7415d80090852 0x94c2ff429d8506 0x1db412986028577))) (q (q (w 0xaee04f80c70576 0x17ec200840300d9 0x1b63ad86b90cba 0xea415f801306b5) (w 0x18ea1f3c6730756 0x258c294413b8276 0x2c405585050b82 0x99c31d45c18ce2)) (q (w 0x146c2e086838d1a 0x10042ee85cd0a06 0xa1c1e1875b0806 0x19fc13386308b83) (w 0x24040fe85c10caa 0x1ae420183e7050e 0xf0c2c2851b0eb6 0x2433986d10a06)))) (q (q (q (w 0xf9e21f84c10062 0x1240cec19d0481 0x1a0c312806d03fa 0x1d6c20285030a36) (w 0xaec32e86b90672 0x1db403f89608577 0x140c28d86830c76 0xf2c2e6c65d0b83)) (q (w 0xf9c14382bb078e 0x4ea15dc283053a 0x1e4430b43e7850e 0x1ae419c86838c76) (w 0xa1c34148a7850e 0x16541dc836b0dca 0xef41e787550b72 0x10a43688519114e))) (q (q (w 0xa76141829d0576 0x170215dc2830c6d 0xaec1e383cb050e 0x1a1a15dc2830cba) (w 0xf9e260867307ce 0xddc3cb45c18576 0xa742e086110016 0xaee14182bb087e)) (q (w 0x36c14d83351109 0x1ae42c283390d26 0x1aba2e0c3c30da2 0x59c07681330636) (w 0x184c04a881100da 0x21f400580cb04a6 0x19cc220875b07fe 0x41431d431b8b82)))))) (q (q (q (q (q (w 0x204416f83ef0cba 0x16e42ca8359050e 0x19cc36885190b1a 0xc6c1e784410b82) (w 0xc6e15d8283053a 0xd2439d43e787ce 0x222435783d7093a 0x207c0658395872a)) (q (w 0xc6c00583e706ee 0x19f414e84290576 0x2604493868c853b 0xfec16f86870d26) (w 0xa74141875b07fe 0xbec44283a68577 0xffc1fc83fb06b2 0x19cc368875b0b0a))) (q (q (w 0xf5e180800a8637 0x22741fc83fb06ea 0xaee14e82bb0636 0x13141dc84f11039) (w 0x1a343098435018e 0xff41ac86870d26 0xc6e2ee859f077a 0x1a4c4c0872d0d19)) (q (w 0x169c18d82df0d0e 0xf0c33983cf0bb6 0x151c1eb83fc8637 0xf5e1de83c30ce6) (w 0xce43098345067d 0x104c38b82990d6e 0x12441fd803d07fe 0xc0427083cf1022)))) (q (q (q (w 0xc6c1eb83690016 0xef41e186730a8e 0xa7414184410576 0x1bf40c7403d8852) (w 0xaee38d8334831f 0xb4616682d101dd 0x221218dc8470ce5 0x1b442c283a71136)) (q (w 0xde41b986730786 0xf41fc83fb06b2 0x101c3cb433f853a 0xf5c0688159087e) (w 0x14643398373076e 0x1b441de83c3079e 0xa7401e82830eb6 0xcba01ec33f07fe))) (q (q (w 0x16e433940d18e36 0x5661e183cf0b2a 0x11e20e4c1c90cf9 0xa5414b8795050e) (w 0x19cc047837f0b72 0x7241e183cf02b2 0x12a414186d10a32 0x2a0e4c03d0852)) (q (w 0x2122090c1210246 0xa7632e86fb1302 0xa7219fc0f50232 0x3d419f800b022a) (w 0x48601e81c90242 0x48422087210079 0xce40c782408393 0x21c046818f8d72))))) (q (q (q (q (w 0xf40e4800b0852 0x23c1438128868b 0x7241a285b50b2a 0x18ea094c283007a) (w 0x88c128816f1226 0x21242eb876f0382 0x47408a865d0df6 0x1c8407a800b00fa)) (q (w 0x48414181290882 0xb4415e4121807a 0x1a1c086813a8253 0x130409dc00b10fa) (w 0x19cc1e1867d0eb6 0x23404784da8393 0xf421f81c905a3 0x7f40ce41c98242))) (q (q (w 0x94c3b8806d0c0e 0xec32e8981021a 0x1ae4005829d0672 0xa0c1d0867d01ea) (w 0x1732036c1c9007a 0xf1c141867d050e 0xf4168806d0796 0x2a036c43f0242)) (q (w 0xf40368283067e 0xf4090843f05a2 0x19f409d875a80db 0x130401e86730786) (w 0x63c214413b8242 0x23404780870b2a 0x215209dc03d0276 0xd641f78815050e)))) (q (q (q (w 0x253c36686f502b2 0x11f407a85030bb6 0x229c1e583c70062 0x1b4141800b0cfa) (w 0xe5440f4159807a 0x4ec0ac8087011e 0x4840368429007a 0xfd418d87cc8277)) (q (w 0x1d6c2c183ff0cd6 0x230c33983c30bba 0xdcc46583f482b3 0x464247849d02b2) (w 0xf400580430082 0x4ec090806d0852 0x23c2ca818e80db 0x10a4036808d010e))) (q (q (w 0x5742f2403d807a 0x107c315406d82be 0x55431d41218c66 0xf6359803c8277) (w 0x20d20acc5d30815 0xf434a418f8536 0x7261a888f8833b 0x110214ec3750e7d)) (q (w 0xbec3918811056a 0xdfc39e431b800a 0x90219fc007112a 0x24721a2c89709a6) (w 0xddc26d43958df6 0xbdc1fa43a7842e 0xa5c18c87c885ef 0xbde17b8306879f))))))))) (q (q (q (q (q (q (q (q (w 0xc1e183830107e9 0x115a1ebc83b0885 0xf9e3e382b7003a 0x20b2214c3170f41) (w 0xab434b44798192 0x151e23387e6855b 0x119c229819b0c59 0xc2419b419b91a2)) (q (w 0x1de421e888688a7 0x19ac20f867c8b2b 0xc5c181441f8d1a 0x18ac3af86328607) (w 0x55431945b98c5e 0x17360a6861c8b83 0x102a2ebc0850eb5 0x25022f2c293052a))) (q (q (w 0x139c3c7460782be 0x165623c85948c23 0x18b60d381dd11b5 0x91c1ac87ad0c25) (w 0x1a34143864d0ebe 0x18de335867d07fe 0x123c25d862d0d0d 0x102c18e83210f8a)) (q (w 0x19342ca838d0e82 0x179412a8637050e 0xc840ac4595810a 0x10820acc7c5087a) (w 0x16c2195c6f50656 0x178c4be45b1863a 0x214296462d8bbe 0x176c19586b68a5b)))) (q (q (q (w 0x554042863b0cfa 0x165431d866b07fe 0x13e422784d48657 0x18de04286b68b2b) (w 0x2140aa877d0841 0xa1c123864c8d07 0x1a0c31d81610c26 0x19ac19e868d05c6)) (q (w 0x2142bb46b38cfa 0x52406086128aef 0x16443e586e582ba 0x2c08686b30aee) (w 0x1a0c31d84790fa6 0x56419e868d05c6 0x19f433583ff081e 0x1ef223cc32b0d22))) (q (q (w 0x5741f5861301ea 0x176c35b86f50296 0x18ea2bbc08507fe 0xcf41ac85770efe) (w 0x19f41ff85e50ef2 0x11e419586910cd6 0x924321432b810a 0x15de4b6875a88f3)) (q (w 0x106430781510c69 0x19322edc0850eb6 0x1a5414386838492 0x5543b484208d67) (w 0x1acc31d46b7810a 0x19ac34682e30d6e 0x1cec34846b38cfa 0xffc35981590832))))) (q (q (q (q (w 0x179434e866b077a 0xcac1c9840b0642 0xf643b986128d67 0xcac35983bd07fe) (w 0xabc36b432b810a 0x1476042851c855f 0x187223cc4790cf5 0x22426d46b382b6)) (q (w 0x143235bc3b7110e 0x304300472d849a 0x1cfe14289668e77 0x1d062f981810bd5) (w 0xf82367c6cf09f9 0xf862f283930bbe 0x1fba3b4c38d1215 0x23543ad875f077a))) (q (q (w 0x2514042864f0cae 0x18b23adc32b07fe 0x1d6c2efc5df0d3a 0x1dbe42a89588eb7) (w 0xa0c3ad8773850a 0xc741f0475b8eb6 0x18b41c983d90816 0x11e2316c75b07c3)) (q (w 0x18b42ef86530506 0x92431e45df8656 0x55431482870c5b 0x55445d475b8cb6) (w 0x177c195875b050a 0xcac2ef875b0506 0x1d7c32b43e187c2 0x1a44ac45df8c9e)))) (q (q (q (w 0x10fc3cb83590b72 0xd642ef8283050a 0x174c19583ff0f2e 0x19723adc3e1087e) (w 0x1dfe142877d8656 0x1c622dcc0690b71 0x135427b84bf1156 0x10fc2dc83590ef2)) (q (w 0x179410983ff0cd6 0x1df42058321063a 0xf8421f85d30eb6 0x1cfc32943e18efe) (w 0xcac1f084bf8cc2 0x16e63af894c87c3 0xa0c19587730cb9 0x1b8239fc32b0cba))) (q (q (w 0x14023adc4db0abe 0x1dce39f83b5089e 0x215431fc6ef0c7d 0x1dcc1ec8283050a) (w 0x1bbe195873f0cba 0x10b22c5c58b1299 0xfac2a6859112da 0x153604280f5021e)) (q (w 0x9c414281a70b15 0xef41ec863f0a9a 0x134c266828309fa 0x10cc32e86ef06b2) (w 0xffc195840f0e7e 0x486034812089a7 0x16642ae88e50d21 0x9cc142896d085a)))))) (q (q (q (q (q (w 0x1e0c04283d9077a 0x134c13f827d02ee 0xcac1f0840f0cba 0x2a13ec73f07fe) (w 0x11a13fc75b06ee 0x44c13f8177036e 0x197410983230f06 0x11c370411387ce)) (q (w 0xebc26d826d04d6 0x4820dbc2831122 0x43c4b6842d0b0e 0x2141de863f01ea) (w 0x13cc0ee8752821f 0x114422b84590032 0xa140b58943067a 0x18fc08781310296))) (q (q (w 0x6dc00382b70506 0xef4109832307fe 0x250a087c08507b2 0x10b42cc855d11ca) (w 0xf641de828512da 0x43c13980850cd6 0x174c205865d0226 0xcac1ff873f04fa)) (q (w 0x19f41f08303081e 0x44e1ff85de821f 0xa141ff85b90cd5 0x174c3cb83590226) (w 0x12fc195810f087e 0xf642ed41138656 0xd643bc8121877a 0x19ac142894d0ebe)))) (q (q (q (w 0xcac089865d07fe 0x43e1f0810f0bca 0x43e087832b097d 0x44e1c683930ef1) (w 0x16c424781dd11c5 0x1de20b5c3170642 0x196420c83bd0d9e 0xc841ff818102d6)) (q (w 0x151432a864f062e 0x1cfc195863d0a06 0x43c0ac81130816 0x15da0b5c0850bca) (w 0x21427e83bd07b2 0xa14239817709ce 0xc741ff84b704f6 0x6de20583170642))) (q (q (w 0x199446681e90c81 0x133427e427d810a 0x69c13e81210ef2 0xffc142848b091e) (w 0xc5c190873f036e 0x564089840b02d6 0x1df2087c10f0bca 0x196a087c10f0506)) (q (w 0x92434741138c5a 0x566042875c8243 0x5020b5c473096d 0x2142184141810a) (w 0x9f6042842c836f 0xfaa13fc08507d9 0x2141f44303810a 0xf86042842e8657))))) (q (q (q (q (w 0xeb21d5c0850755 0x2141d443ad810a 0xf9e04283ee8753 0x17721f4c0850dbd) (w 0x21436843eb810a 0xd7e042835e87db 0x14aa1f7c0850ee1 0x214176440b810a)) (q (w 0x56042801485db 0x2132207c0850d71 0x21435e4419810a 0x10be04284c4885b) (w 0x243a218c0850e5d 0x2144934457810a 0x13160428640897f 0x253a266c0851275))) (q (q (w 0x21442444d3810a 0x14ae04287748a07 0x248a1f2c08507c9 0x2144aa454d810a) (w 0xe2604283888aef 0x25fa2c3c0850b6d 0x214279458b810a 0xf6042803c89e7)) (q (w 0x1db22ccc0850bf9 0x21426f45b1810a 0x16de042881a89bf 0xcca042c0850339) (w 0x246c25d419d904e 0x1a9c46c45b9893e 0xbbc37545d38282 0x177602481328bb7)))) (q (q (q (w 0xf261e483cd0acd 0x12c2065c0cb06d9 0x16442d983e10626 0x34c42843138682) (w 0x13f4238881286db 0xa0c04843cd8a02 0x11da048c4fd0482 0x2406b44779016)) (q (w 0x6540ed45df800a 0x1e9c0e88764832b 0x76e24f88ac83a3 0x1f0224cc1b10931) (w 0x65429c45e58332 0x2440cf84768bfb 0x67e1ec83b70a02 0x4da096c12d00e9))) (q (q (w 0x434099406f80de 0x5cc23d44778092 0xeb41df836688f7 0xb343a643678756) (w 0xd740ac42cd85a6 0xb4e2c280da82b3 0x1a2a316c35d07cd 0x16241f3463f886a)) (q (w 0xd361a6879a8b13 0x11a320c2050cb1 0x119c3c54047927e 0x11c623884bc8d73) (w 0x12f62c385d30ca5 0x161e24583150f3d 0xd7a2e9c3390c6d 0x145c36e46bd8a2e))))))) (q (q (q (q (q (q (w 0x16141d6451786be 0x15562aa84e28d9f 0x3a2368c3510975 0x3ca013c0270186) (w 0x23c00546dd82ce 0x13e622784f88dbf 0x7ee0b9817503f5 0x21d2375c72706bd)) (q (w 0xd3c199833505de 0x1cbe40484fc8ddf 0x9fa39fc33d036d 0x15e41f6474d880a) (w 0x1d6e19c840e8ea7 0x15823aec2e307cd 0x10840408383006e 0x3c2c684d30832))) (q (q (w 0xb1407b840b07da 0xba2162c6370bae 0x6b4384430d861a 0x102c1328035001e) (w 0x159a0d6c4e30aa2 0x163a1c1c3bf0782 0x3ec3a644198ea6 0x7ac0f7872c8843)) (q (w 0x4941fc41eb851e 0x1bac241412587ea 0xeac336862e83df 0x41432c456181b6) (w 0x1ddc482458f8cf2 0x1bae10283ee8cdb 0x14321a6c49d0699 0x4fc484826304ea)))) (q (q (q (w 0x102c37f852e8e5b 0x241428d81ff0e5a 0x9dc122805f00ca 0x14be28e855b051e) (w 0x13d2396c2fb122d 0x21c29b4315862a 0x14de05285b089eb 0xaba014c02901dd)) (q (w 0x30c48f42af8526 0x3b416d87368e9b 0x4ac09640e981d2 0x1be038806e81db) (w 0xea2038c69d08c9 0xfac2c185d709da 0x4b61c7837e8257 0x13f2232c1e90d21))) (q (q (w 0x1772276c839025a 0x52c30487b9022e 0xf5e1eb88968e6f 0x1d7e23184e511f9) (w 0x114a163c2c70bc9 0x139c47e4453852e 0x1dc600289868edb 0xa64364c6c9066d)) (q (w 0x1dd64c283348ee7 0xcd2014c7e90051 0xf0c0db4777869e 0x1df6069885a836f) (w 0xf3a23bc16308ed 0x1be417b43218642 0xc1e37c830685ef 0x15820a8c15107c9))))) (q (q (q (q (w 0xd143b043cf8742 0x7160e28498868b 0xf21f2c15b0b6d 0x30c014403d89de) (w 0x31e063819e8053 0x12920cfc3d91191 0x126645687650ebe 0x129635088430665)) (q (w 0x1e7a2b0c4e50b29 0x10ac25b4595894e 0x1c5424e85870976 0x180c129865a8857) (w 0x1984082864e8b0f 0x4143ae45b78c56 0x1d7647481be8df3 0x8661bb821909b5))) (q (q (w 0x20e11d82230105 0xb12111c1210c91 0x1bec32e42c5880a 0x166e18e859a880b) (w 0x50e1fd814307f9 0xff624581cd0921 0x1ee2248c2fd0fb5 0x13441d446fb850e)) (q (w 0xe4c34e884a89a3 0x1dfe19e86588ebf 0x1e2e21e878307f9 0xfe23cac4e71171) (w 0x157c18083b70b6a 0xbb22dac80706e6 0xff2176c699061e 0x1cd448346998f2a)))) (q (q (q (w 0x1e6e15382ba8f2f 0xef41e188c90ce5 0x119c3af87ea8f7b 0x1f1638686468f83) (w 0x194c07c88d70c31 0x6c428147cd919e 0x18d40a686208fa7 0x3ec13c8502829b)) (q (w 0x18860af85f881f7 0x14323edc0071141 0x90c1228861122a 0x202e05688e68fdf) (w 0x1d96456831f0ec9 0x11c21a6c2970699 0x1cba238c2990e36 0xb42397c71b09ca))) (q (q (w 0xf4c1db4813887a 0x219c44143d386d6 0x10aa40dc36b0baa 0x10d432a442b89c2) (w 0x228c323481d8cae 0x20b61e1840e903f 0xa6241dc1b10b59 0x140a166c809059a)) (q (w 0xa62404c90d1222 0x4d216cc86905b2 0x24024809b045a 0x8b605385b08137) (w 0x210e1ae810507cd 0x3aa35ec6bd0965 0xaac356438b8716 0x18ec08283ee8d5b)))))) (q (q (q (q (q (w 0x1974423c9810cfa 0xccc17782f11093 0x90414181fd050e 0x1ee43ad484b8186) (w 0xef4425834b050e 0x213617888109097 0x214617781fd1091 0x1cd442386bd0cb1)) (q (w 0xfd419c834b0e36 0x133c42688510666 0x140427e809108b2 0x7f400282871096) (w 0xa5c14180c30482 0xd2e14188488123 0xd2c178886d0665 0x87c4068175037e))) (q (q (w 0x1414380070122 0xa0c061824103fa 0x139435682988123 0x140427e822b043e) (w 0x90400380910fd2 0x3c2048c2830186 0x104c16e8029025e 0xe643f480c30532)) (q (w 0x166c3f4850109fa 0xe7414c40298122 0x1fa407782d509fa 0x62c06187750d92) (w 0xa400c8021030e 0xeac05386708033 0x103c19c83350536 0x643398603078a)))) (q (q (q (w 0xa614183ed0b0a 0x77c12588fb0eb1 0x241c307863503c6 0x1bfc12740918a9a) (w 0x89c31d86130eb2 0xa4143809104ee 0x146400c8673001a 0x119c3c6402987da)) (q (w 0x11644bc84f28123 0x1362053c1e90f1a 0x1b2414c836f09ca 0x1e3423682b5047a) (w 0x18d42d4860e81df 0xfe407a80a7025f 0xef41ed869d12da 0xa641b784e509fa))) (q (q (w 0x1c0c36486730672 0x1e34143846d0cbe 0x29e0778091056a 0xad405387230885) (w 0xd1419f40a78bc2 0x3be0c5800510ee 0x18d4337858f025d 0x7a435e412f8ce6)) (q (w 0x644b6812f043f 0xa1c3c684590672 0x24405380ef0506 0x25ec3ac40918e06) (w 0x592053c6130c76 0x12fc34640ef8ba2 0xa0c34386931302 0x24419982fb05be))))) (q (q (q (q (w 0xbec077843f105e 0x184a048c0910666 0x3be33e863b045a 0x180c31481510ca5) (w 0x23dc048828701de 0x1df414186730032 0xd243f0836c8123 0x25cc20740ef8122)) (q (w 0xce4077801911ee 0x1df401440918122 0xf641b640298122 0x6601488f70032) (w 0x1b5c1a783150661 0x22540a580250566 0xe4c03740298186 0x1d41a7809901d6))) (q (q (w 0x246400804f039e 0x8c04c82ab07bd 0x5dc0c380270056 0xa1c30480970122) (w 0x52c37d80250052 0xe2a013c0c30032 0x7a427940298722 0x246069873c8057)) (q (w 0x11a013c02711ed 0x11e3a182f30096 0x12e0f48517081d 0x225c066801d10b5) (w 0x34e1ec87ac8133 0xa64075c4e509f9 0xf441b5877881df 0x58c44c412f852a)))) (q (q (q (w 0x596158877282a3 0xed20c3c7a506d6 0x15841da422b89f2 0x1ada116c7e10532) (w 0xeea11ec3b5089e 0x135426c844f0112 0x8f422782188497 0x8f612584f7076a)) (q (w 0xf9a125c2111201 0x163407f840b0102 0x68c41e424f87da 0xaae14a879a8347) (w 0x21ca159c7530659 0x1a4a16ec43d09c2 0x100c29442f3900a 0xe5c04d43158802))) (q (q (w 0x2a04dc10d08ee 0x1f84077432d8216 0x26e34e809a81df 0xcc61a786f70531) (w 0x16d21a2c88b0d25 0x136c349434b85b2 0xe760ff82608717 0xd6421984c30715)) (q (w 0xfd623685ae87bf 0x241a227c7db0d25 0x53632c86d3029a 0x11de0e8861102ed) (w 0xfde17e840907ed 0x1bac10281d90cd9 0x135621e8794899f 0x1a4a1b9c3730d25)))))))) (q (q (q (q (q (q (q (w 0x85434942118422 0x136e2738692842b 0x1a4a26cc4d90d25 0x1304275443d887a) (w 0x13ae370869289cf 0x872221c4c10885 0x13041bf421d8982 0xdae1b5869286ff)) (q (w 0x1a4a1b7c36f0d25 0xde4349437186e2 0xdde1bb869286f3 0x1a4a272c4e50d25) (w 0x13043944217842e 0x1106260844089e7 0x1a4a27cc74b0d25 0x13043d745618f76))) (q (q (w 0x16a62f186928b37 0x1a4a2d7c7b30d25 0x175434945d18d56 0x178e41186928bab) (w 0x1a4a301c7b50d25 0x1a5c349460f8f7e 0x19b626087c88c23 0x1a4a337c7f90d25)) (q (w 0x130420e4671904a 0x1a5e4468692883b 0x1a4a333c6670d25 0x135c34942138426) (w 0x1aae3c4869289af 0x1a4a2abc5570d25 0x238434946ad910e 0x1b5e3c386928d6f)))) (q (q (q (w 0x1a4a370c9010d25 0x25c434946f790ae 0x1b0e26086c28df7 0x1a4a1d3c3a70d25) (w 0x130419046ff8ff6 0xcfe260833e8643 0x1a4a18dc4c10635 0x43c34942d185a2)) (q (w 0x1ca64038692821f 0x231a156c2ad0d25 0x20cc34947358982 0x1d2e3b686928e7b) (w 0x13b224cc4990d25 0x130441c44ed8982 0x67e0cf86928ea7 0x4b21ebc4c107ad))) (q (q (w 0x2084349412d8982 0x50e26081428eb3 0x1a4a260c5b50d25 0x1e5434945b58f16) (w 0x1dce3de86928edb 0x1a4a397c72f0d25 0x1a6434942198432 0x92e12586928d33)) (q (w 0x1a4a3bac8130d25 0x8b434942d985b2 0x61e0c38692845b 0x1a4a075c0eb0d25) (w 0x1d1c34947879036 0xf4e1e986928e8f 0x1a4a097c12f0d25 0x1da4349423d847a))))) (q (q (q (q (w 0xb7616e86928ed3 0x1a4a077c0ef0d25 0x11dc349434b8696 0x135626a869288ef) (w 0x9dc12f81c1051d 0x91412182390a1a 0x19620e0c51b0aba 0xf0c33d425f8da6)) (q (w 0x1d2c21f86d68d27 0x1d2e46286228da7 0x12ba3c4c45b1031 0x18f2163c4b1058e) (w 0x12be32b86551182 0x193a258c15d0c25 0x14b23c5c6590b32 0x1c1c336478d840a))) (q (q (w 0x1cac2c183ea8e0f 0x40c01b862c8e57 0x175c15f83150a0a 0x1cac05580b1081e) (w 0x1d42058c3ed0b1a 0xe6c074410386a2 0x73c14040e9852e 0xa0617a8728839f)) (q (w 0x19ea1cdc15b0c31 0x9e42bb46198e96 0xf8637483e08e97 0x1d43b182db0769) (w 0x1ba60bf823a876b 0xd1416880890d6d 0x14441e440898d2e 0x14d41ae801485a3)))) (q (q (q (w 0x4243754015862a 0xf2613b84c68213 0x1e2a29ac02501e1 0xfb21e2c6f3078a) (w 0x224c32146978d9e 0x1b3e12386128c87 0x151c3f647638c9a 0x1b2c06845478d72)) (q (w 0x4142c440d18556 0xaae2f885ed0b16 0xb7c00582fd0506 0x61a2c4c35900b2) (w 0x1622172c3d705ca 0xec41b683370f72 0xf5e04f808b0c76 0x8fc27682e50109))) (q (q (w 0x22c19a834f06d6 0xbf41eb83b106da 0xec41b6800b066e 0x160c26840858116) (w 0x35c00c867307d6 0x2140458359013e 0x104409940d78e9a 0x18240a587b90092)) (q (w 0xfc0218132847f 0xdec1c8823e807f 0x2102099c6db10e2 0x19dc329861d0362) (w 0x14942a886f507ce 0xaaa11fc4bd0f9a 0x8fc01f816700b2 0xd6404f82df05fe)))))) (q (q (q (q (q (w 0x21c431d85df0266 0x35c141837b0722 0x1b6c19b808b010a 0x59c2ee408581ae) (w 0xd6434b867281af 0x4ce1d9829b013e 0x23042fa4085810a 0x13f211fc5eb0be6)) (q (w 0x1b2406c87e909e6 0x21404580dd003e 0xdbc1a785c8803f 0x22c06e870f003e) (w 0x1d5434a401f810a 0xfb42c283a90557 0x19cc1ac809f003e 0xf0c2bf83a8803f))) (q (q (w 0x1b7431242e58cf6 0x27c17282ab082a 0xce431d84fd0ce6 0xe4400b83590e1e) (w 0x1724435837b071e 0x22c06e80d9003e 0xbfc0054017810a 0x5c04580c4803f)) (q (w 0x100c168861281b3 0x190c127832b081e 0xfb4205858d0066 0x176419c800d013e) (w 0x18ec1d9833705be 0x22c04280d901aa 0x25b206cc359002e 0x22c00b80d9018a)))) (q (q (q (w 0x1c8c00b83b30e3e 0x5a062c0170766 0x21e42fc40d98d82 0x10d43c48459085e) (w 0x167c02c85f5047e 0x1a8c3a8818107d6 0x225c1d88359125e 0x110c06c82fd109e)) (q (w 0x5c1b98085018a 0x5c1b483b30576 0x5c1b483b30eee 0xecc43740d98c76) (w 0x74066819081bb 0x5c0628443010a 0x162c06b84bc819b 0xb4601f83368323))) (q (q (w 0x173418184cf113d 0x52c32682d10f9a 0x14642c684110322 0x27c00280d507da) (w 0xe44045863b06b2 0xec41d9859b071a 0x646042801701b2 0xec41d984530b35)) (q (w 0x64406282d1802e 0x364168419181b2 0xcac33e42d1818a 0xb7c1f6858d10fa) (w 0x13fc4a042e5866e 0xb9406b823f08b2 0x1cdc20580f500b2 0x1406a83eb0b3e))))) (q (q (q (q (w 0x33444b819105a2 0x4b42218391071a 0x22c1ac809f0b36 0x3641d983b1010a) (w 0x33631d80c5002e 0x16403187410105 0x4b612a80310ea2 0x18ec08b80d71261)) (q (w 0x22c042800501aa 0x102c2a7812c81af 0xb5c079412d920a 0x4b40b48335030e) (w 0xec404f80d70eee 0xecc066836b0c76 0x21400280d5002e 0x22f422a40d78116))) (q (q (w 0x4b419a866f031a 0x1404e877702e6 0x1e5a04ec36b01a2 0x14c19b40f384e6) (w 0x3440798135009a 0x254a026c11706d6 0x38c04e804d069e 0xec404f80d701c2)) (q (w 0x3341b5863b0766 0x21400280d5002e 0x25f419a404d8116 0x33406c804d06d6) (w 0x162a026c0170766 0xdac1a783ed0a32 0x36404f804d066a 0x5c1d980cd0c76)))) (q (q (q (w 0xdac1a787b8809b 0xcd40268017019a 0x372026c0170766 0x5c02680d9018a) (w 0x21c2026c287002f 0x1343b1405387e2 0xa5c177837a809b 0x27630c865a810b)) (q (w 0x13405f808b003d 0xf0c04e40c5802e 0xfb42c2858d0752 0xa140a2803f09fa) (w 0xdec1848391071e 0x19cc1ac809f0e92 0x134060808500a6 0x226c062808b002e))) (q (q (w 0x5c045804d017e 0x5c0998336802f 0xfe23986e6802f 0x1ec2026c7dd0855) (w 0x1aba029c7a5002e 0x21602982b10d92 0x22e21e87dd05b1 0x155c14c83990695)) (q (w 0x27621e85af09c2 0x214a062c0b30d2d 0x240c24540cd8386 0x2462068c2fb0f52) (w 0x1b243f040d5887a 0x1d6206bc0530562 0x19bc0bb40d986de 0x200a06ec5b90fea))))))) (q (q (q (q (q (q (w 0x22c16e40e18e5e 0xdc43ac40e38fd6 0x45e1d788b681e7 0x1f5a096c2a9101d) (w 0x4ce21e81730422 0x4cc1fe81890435 0x12ea099c43d0e7a 0x13a414c413586aa)) (q (w 0x5a617a8298828b 0x19ca0c3c7e10a01 0x62614d82b10ae6 0x64614c82d90f6d) (w 0x199a108c6830d29 0xbcc0c5821109ee 0x10f43e382b70ba2 0xddc3c385608317))) (q (q (w 0x4ca11fc43d0012 0x25a2099c21b08f6 0xc6409984d702e6 0x1ab41b581910526) (w 0x4ce0c5823f087a 0x644168c36b076d 0x1f0c099419185b2 0x10f424e800b0632)) (q (w 0x4ce0c5823f0322 0xa1c16bc6170c75 0x183c18f87910266 0x62c11f800b008a) (w 0x11621e81910e2a 0x10f43c286d702ed 0xebc3b685b48267 0x6f409988910d5a)))) (q (q (q (w 0x62c00482f90376 0x11421e81910e2a 0x6340b8875c8267 0x8f41c5873d042a) (w 0x2c1bb8219074e 0x1c540c580450266 0x88a022c43d0322 0x4ce28e855b11ca)) (q (w 0x19e03380610a09 0x646339809f0cbd 0x502085c1630215 0x4c3d541bb9266) (w 0x1a5c1e0803301fe 0x8561ae872b0816 0xcec02f89090629 0xaca11ec40f0bae))) (q (q (w 0x8fe21383150582 0x43c206831d008d 0x7415b82f2808f 0xac441f401d8316) (w 0x14c1ec86c2821f 0x5340eb85028317 0x200a0a6c25f0cb2 0x10fc16686b5063a)) (q (w 0x21c1a28747089e 0x102a043c08f011a 0x10d4344408d8166 0x2f605e83b683af) (w 0x1d0a0a7c14f0589 0x18d402c85f7069e 0x97c202854c84bf 0xa1c1b781190c12))))) (q (q (q (q (w 0x1c6c199425f8506 0x97e1b782fd04be 0xac600780ab0a21 0x154a160c2fd0d41) (w 0x3d432e826307c2 0xce420283ff0c12 0xa641cc84d903fa 0xb0417e8333063a)) (q (w 0xa0c0048119024a 0x49647a825f050e 0x97e0e482870b91 0x3d412f854d0299) (w 0x47c3048405023e 0xbf40028506829b 0x5360a688f484bf 0xb0617e888107ed))) (q (q (w 0x124415386e3065d 0x97c17e82c1002e 0xbf40048142802f 0x173c0a68119024a) (w 0x5e17e814d002e 0x5e00b812311e9 0x1c040e481530c6d 0x1da41ff821b02ea)) (q (w 0x110425283390e52 0x1cb424788031186 0x10400b82fd0012 0x23d408f81230232) (w 0x1d0421685f2824b 0x22431d80590bea 0x72419b85070536 0x48c00b82fd000a)))) (q (q (q (w 0x49421f88f5023e 0x10fc0448770829b 0x5c47a8123024a 0x15d424a82e88393) (w 0x18f428888b103de 0x207c323864911a6 0x138c2d380b30156 0xb1600b864c8583)) (q (w 0x144422e856f0859 0x196432a84af0302 0x1d2c30f42dd8f1a 0xb1405482dd0cae) (w 0x102c2cf800f0582 0xf8c19381c907d6 0x53408c80f50062 0x5c47a8123024a))) (q (q (w 0xa8400783668583 0x19cc28681ff0af6 0x80c0e3858503ca 0xfb42628089044a) (w 0x6043c683ef0fa6 0x18c431486350362 0x10fc1f186270c66 0x80e103823a838f)) (q (w 0x195c031818105ba 0x24142a784cf0caa 0xe8409e83eb0b3e 0xb0432681c904be) (w 0xc9c092814d038e 0x48c07a80170062 0x1482092c8f5023e 0x46409180f5099e)))))) (q (q (q (q (q (w 0x173c339864d0166 0x5c47a82fd024a 0xdbc07482f6827b 0x4640a981570dde) (w 0x47c00b85cf0dda 0xbf437b814b000a 0x3a609288f50082 0x47c074813d0c75)) (q (w 0x47c31d40e991ea 0x234326411991ea 0x19cc08c80e901ea 0x23d417e81250b9e) (w 0x1dac0054017802e 0xdcc1fc408d802e 0x46623185fa81d3 0xe6130803904c5))) (q (q (w 0x49648682390815 0x1ab209ec65f0ce5 0x2e4085414d887a 0x54e0aa86288173) (w 0x241428d828d04c1 0x19043244157840a 0x89c16485e4838f 0x156c2c8828f0e7e)) (q (w 0x2de28480b68393 0x1c2211cc3d101d5 0x7fa12fc1a9035e 0x98c28181a9035e) (w 0x1f5a131c9050a36 0x14242b542a1887a 0xa0620482808583 0x17ea014c02906fd)))) (q (q (q (w 0x1d4c1dd42c582be 0x92431042c98772 0xa416ec55f07b2 0x193400382c90036) (w 0x52428f8111050e 0x1932014c14b019e 0x45c07842dd85ba 0xf4c0a5801b05ba)) (q (w 0xf6430340f1855e 0x44401480f10772 0x216c0a482870a3e 0x33c29a814b019e) (w 0x92434240298296 0xa34122826281e3 0xf64006864d0226 0x3d414282870052))) (q (q (w 0x12c40a580cf0292 0x47414e40298276 0x52c37241178192 0x47c005411d8276) (w 0xa409d8117023a 0xf640ad84b8822f 0x23c25882870f5a 0x52c0a48117024e)) (q (w 0x15da08ec4b10182 0xcca093c0f5051a 0x163420f429d869e 0x23ac24e83ed10fa) (w 0xb414c832511da 0xf9430f42af80ea 0x101428187d312d6 0xd5414c831f091e))))) (q (q (q (q (w 0x11c14e82af0dc6 0x45c359812707a6 0x3d4143864d0736 0x524020803b0086) (w 0x12c4060851f023a 0x304258403b8296 0x544085800a8083 0x68401740438052)) (q (w 0x10a017c07500f2 0xcb2020c03b0082 0x304014814b1132 0x4ec01d804100da) (w 0xee27284d88053 0x1062808459043d 0xa62021c6a90661 0x8741384047854e))) (q (q (w 0xa4142813a80db 0x184c37386948053 0x20ec21d407988b2 0x98c16485330516) (w 0x1124225829b0fde 0xfac2a2859f00f2 0x91c1248245120a 0x44407a800d0302)) (q (w 0x2c0b180cf0292 0x19aa03cc2870c9a 0x3d41f3868d05c6 0x52442d83ed0b1a) (w 0xadc1dd835902c6 0x524088867d019e 0x45e3438163019e 0x1a1c15b82c90089)))) (q (q (q (w 0x5240888079022e 0x197400580cf02c6 0x3240854079850a 0xed4017407980f2) (w 0x26e0b1809a805f 0x1402064c1a50a01 0x3240398075096a 0x544143873a819f)) (q (w 0x26c017410b80f2 0x12400281630762 0x42a017c1510182 0x1240028163019e) (w 0x1e401781510182 0x4c413981328137 0x2408680490052 0xa1c0a880c102c6))) (q (q (w 0x5cc0fd8988819f 0x3240e780728217 0x26c0858131019e 0x43402480c1005e) (w 0x1e4002800902a2 0xeea017c163050a 0x2162024c3b90d8e 0x160028703056a)) (q (w 0x19cc405828d1011 0x1ce482854f0052 0x108203cc0f50255 0x102a04dc4570652) (w 0x4c21640c181fe 0x65c0ca40118022 0x8ec0fe83de8027 0x17f2064c1810942)))))))))) (q (q (q (q (q (w 0x9dc14740cf84ee 0x106c05882d281ff 0x36c15f80148163 0xfb42eb840f0b0a) (w 0x16a41c987d0802b 0x13e0278463125a 0x163426986b10c59 0xf0c05840db87da)) (q (w 0x134c15883828163 0x197200ac015042a 0x42e33e864d1062 0xae2086c3c30711) (w 0x45404941118526 0x24e1bc82170176 0x45e21d85110b39 0x1a2c11e8909047d))) (q (q (w 0x141202fc05f0c96 0x114339411d849e 0x19ca093c09f0166 0x27c02e865f002a) (w 0x4c622285b10257 0x1a432e8151820a 0x160419a41738c2e 0x143c4a481ea832b)) (q (w 0xd4449841978a0a 0x834489854a8343 0x73a0f5c225039f 0xa220e7c22500fe) (w 0x1bec0bb41fb8272 0x10f400482ff0496 0xaa423485d0841b 0x2c10b85d50532)))) (q (q (q (w 0x1f7416c8053041a 0x83621e846b0bc2 0x14b412781eb0fa5 0xd4419982df020a) (w 0x1a3411a80590bf6 0x5cc30b820d0cba 0x18520b9c67d0422 0x5540b941eb8272)) (q (w 0x83619e804a82e7 0x876327865b0cb2 0x87e0d882eb049d 0x14342fe80b70ae2) (w 0x94413b8545002a 0x1740318253049a 0x15342d8890509a6 0x1a4332866903d2))) (q (q (w 0x560828235088a 0x198433d820d0cf1 0x560b9821d002a 0xd40f889090a19) (w 0x14bc2d8827704ea 0x1a3c102890d07de 0x88a05bc1050c96 0x1f5417041f182e6)) (q (w 0x1a6c2b184ad09e2 0xedc14d83590566 0x27c33981ed0772 0x15e42d985bd00ca) (w 0xef41e583c70a2e 0x138c2d88637105a 0xcf42cc83ed0a3a 0x25640b980b703e2))))) (q (q (q (q (w 0x5423c80150226 0x7cc1a383e8802b 0x19cc042858680cb 0x4fc1938445042a) (w 0x2dc095840a816f 0x14ea05bc327088a 0x194a095c3bd00a6 0x4c205bc015016e)) (q (w 0x17f2098c105064e 0x4c400a41ed8362 0xe040964131816e 0xccc35d8677025b) (w 0xce41a181b1066a 0x12c12885fd0626 0x239413b827503d2 0x241428e855d0a8a))) (q (q (w 0x2dc11a8015088a 0x4c40b986790cf6 0x540988478802b 0x5cc49c401582aa) (w 0xcf40e484b2816f 0x15b410f89128263 0x94413b816f0a72 0x15340f4805d049a)) (q (w 0x16dc48284d30a8a 0x4e449a80690c9e 0x7264ba8235088a 0x17e325812700bd) (w 0xedc1ac86f90d19 0x17c4168673008a 0xcf42cc87cb077a 0x14742c885b1013e)))) (q (w 0x72408983ed0b1a 0x7244ac8015016e 0x2dc0e48479016e 0x2de087805280bf) (w 0x100418a88150239 0x18c02e83410686 0x196c095804b0bae 0x87c47d064e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(2,8634116677870652891271),(8,63229100089351),(9,20267221033),(10,9150625511933110804511),(11,14698537099),(12,136903090692231),(14,1058472920454586482),(15,1058459725509836934),(19,113811735502881),(20,1761313),(21,508963938403745824),(23,118208171581585),(28,1414163272303001611),(29,1121513419297931378),(30,126456119214201),(31,1121528812796190873),(32,136903694098512),(33,1058464124160827537),(34,1058472920454709362),(35,968390482010407111),(36,118211393142934),(37,66528037437472),(38,1085496717980836020),(39,616566985867926131068355354738),(41,127008090284239),(47,74961924193767043591569439),(50,1855549574513688593),(51,26105995282),(53,2877827193384189640710),(54,465521978768795551508016021619),(55,66498631664601462463430801),(56,132505983983792),(57,265742616799428627),(60,8080070268882895724566),(65,6287829244992428595538186706436102),(66,127008023109785),(67,8486488680432690946162),(68,8338914727845095194738),(69,8892389116448593272946),(70,1058466873409659014),(72,968389382498607239),(73,8080498149338524049522),(75,6678442016945168629896),(76,1040455773166624950),(77,104575441059910245935218717),(78,8892389116448727556210),(83,86446239720618525666762784),(88,4464630029828476895263),(91,9150666051479267893455),(92,716158662683549841),(94,972895731106128019),(96,409845160357314579),(98,391858252256043039),(99,9187559539076192723097),(100,886458763679773548575596142614),(101,972895731307700371),(102,32038784983802034270830602),(103,747746613587538378143910199338),(104,1080993118353580239),(105,1121514518809403545),(106,8671010166567828144242),(107,136904701567183),(108,1121520566727778418),(109,2332739575214543080372216564695046),(110,75264524660118867777503346),(112,9187564045424867795058),(113,75264524660127114853007474),(116,990912328974418034),(117,136903694917746),(118,8154397715624180719752),(119,1121514518407086194),(120,136354877718583),(121,1121520566324584562),(125,50031738830877),(127,1441184319573172256),(129,8892272009661792043039),(132,4243160996958571937803),(133,86446239720631715443769375),(134,4464625538324551622688),(135,41210834807580117126276142745447039007),(136,963883583713894534),(137,136351925583930),(139,4206335084793312657414),(140,1121528812594896912),(144,136355548889143),(146,2213875031461878554650),(147,8671010108833265868823),(148,69521130730605173787492486),(149,9150625505885796638778),(150,8671010159970490048597),(151,9187514494833447780466),(152,8357263916845346266558722807791648),(153,1117024661197520928),(154,1085497266796888209),(157,1294369),(158,127007485771862),(160,1288047087694594070),(161,8080637785666051260531),(162,1121531011081502901),(166,71032915243979706371031154),(167,50031738740765),(168,571990864304171751467387191327),(169,102265185058849),(171,517946396431958049),(172,517964540790104090),(178,1040449725651345608),(180,1058466323184050376),(181,1121528814205796521),(182,111234457600773039487164461),(183,222104838832168),(185,9150670555078358155295),(193,3800263490556664102922),(195,136904768676044),(196,8523328116583991533599),(197,72544072590571531473723507),(199,132505043869767),(200,127007485247511),(202,62871779981883183280570394),(203,792318197325546644250522894342),(205,9187564044875917443254),(206,1085496168627699919),(207,9187464955233519591538),(208,132505178595359),(209,127006882013353),(210,128103306305670),(214,2170366398229017461856369264246802),(219,1585333595127021600),(221,14943150779228091572246),(224,130880534912427423506317335),(226,1639370192847331371),(227,8855274924974552252467),(229,98967926169768),(230,130304208887976),(231,4206132398073284124695),(232,1121528813870252205),(235,8855491060922825105507),(237,9187564045425672847533),(245,113254932422687),(246,747748126257445910474561814572),(247,58830449360938),(248,74961924193756048207511583),(253,12483739679),(255,17833685210871661313736710),(257,11437499269896189689875),(261,17531416866987303042629638),(263,2250764014361208225820),(264,2031798),(265,1121520564580032626),(266,284757040001736913736574427158),(267,100617327632498),(268,1017931725836279922),(276,113652751966364216383438932),(277,75264635322574959376261330),(278,75264155635162102235725938),(279,136904768463029),(284,136903627808882),(295,409868250168680467),(303,2176950011520534855686),(307,11585037213481465954335),(317,1058458625931436205),(318,193520221224992),(319,1558296054712582170),(320,71032472544650382047158386),(328,222656742391880),(336,8671014676762847412338),(338,12027736552154121953286),(341,16644751449),(342,69823546729544850863652978),(349,132505379922118),(352,179771359182854),(354,1179681),(355,911160140858078926697694363692),(358,1058466323519627468),(359,8597218685024632193230),(360,972895731307430002),(362,16711819465),(363,1687710),(364,1058472920589369458),(374,6774587279018832520536411041497158),(379,1053963273782313099),(387,990912328639283339),(390,12175256457150223441930),(392,1639371844329545772),(393,1855545174051389472),(394,213311497658440),(397,8670956116773820227699),(400,1067473522573025395),(408,968390482010407057),(415,8043748803866770071667),(418,1017933926738837618),(422,1121528814138679501),(423,116562259992721),(429,27506272503542194532073478),(431,424),(438,972895730905047175),(439,120410819158130),(440,117112149532786),(441,120410953375858),(444,120410684416114),(446,132506856317129),(449,224306345467980),(451,112443752355270242096021554),(452,4464625538324551630880),(458,1414216052082434098),(461,102265050841121),(462,6368825186185023938097789209231366),(463,73752592536779443454320793),(468,1540279456911474710),(469,1540279456911376406),(470,1540278906820018198),(482,8855401038963023216698),(484,61479228978963046655519744161149763624),(486,1121528812863643852),(487,846816880043695580120248672326),(489,968391028141899890),(498,62128514359325),(499,1558295504352788506),(501,420),(502,428),(503,32438948806682),(505,1121528813870399654),(506,1121523315372531878),(510,1058470170803470504),(514,12483526717),(517,17594266632214),(519,5906235424),(523,1121528813937098924),(524,3948067152569081397327),(526,9187460451637516640371),(529,4243233078744013463607),(530,12618090908207934595091),(532,1080993118353596621),(534,517972787932479526),(536,58827899101234),(542,129208120270962),(544,15436898419),(545,15705333875),(547,108207753172555520635887714),(550,891425031574052344718489354278),(561,1121528812594897041),(562,1966129),(568,9187564032779678744752),(570,1085494518957547689),(571,75264524642104469267742834),(572,136354073067610),(576,13355929156955451023419),(579,1067482318263410859),(582,1080993118353195178),(588,75264524655623512339390578),(589,4132561606655254822952),(592,13208332681419566997559),(593,117112015798416),(594,130306356666570),(600,1245217),(604,136351656935452),(607,517972787932512298),(608,8670960626972531286130),(610,3221569574),(611,7504788693721075031186426613301288),(612,1049465171377447046),(614,3394610784961363705887),(617,50032946708506),(618,1121525515335147634),(620,134154512908402),(621,136905640812658),(622,1666466566462398514),(623,66196141802109452939427862),(624,1085496717980950733),(625,416),(626,136905641074802),(627,134704402956403),(629,842271545871089778),(630,1121516168143847539),(634,120960977133715),(636,1017933926604423282),(642,213856219643910),(643,1035945575932575878),(644,216055242899462),(645,218254266155014),(646,213308745809960),(647,222652312666118),(648,224851335921670),(649,224853617901608),(650,3449143),(652,3514655),(653,3547451),(654,413),(657,2892063),(660,213310893555784),(661,3959816221),(662,58827831918618),(664,4021867631414115401768),(665,3187043),(666,7969714099905612619911),(667,3357573164031870754841),(671,3186987),(673,3481903),(674,3547439),(675,9187564043226314358990),(676,930967483754975380807849967688),(678,7583793184),(679,3547447),(680,3416379),(682,63779392602162),(684,10551929453568162258970),(686,3547457),(687,118761685926023),(690,1058466873409683661),(691,224306009833544),(692,3318087),(694,3318091),(700,3514703),(706,3514711),(710,3514715),(711,8855419042361449373723),(713,5792966772361025167496),(714,72544220164525770350887084),(715,986403780672577675),(716,62128313196576),(719,3449191),(720,3481959),(723,3416427),(726,1360143716006101034),(728,409860003831472150),(733,1035947225669755014),(734,3416435),(735,3449203),(736,128653464518689),(744,1058473471284658290),(745,14026506272),(746,124259109585010),(747,6174736416),(749,8523382168583667310797),(752,1040455772629557383),(753,1121520566459342962),(755,131955221053552),(766,91277662759918509840760874),(768,16644489368),(769,9187537021627811831922),(772,10604478497),(776,986407080079966322),(779,1687583),(781,12617969311018801094687),(796,136350045495326),(799,9150638968851158327395),(808,166033839439910),(815,127008023109782),(819,9187577556224219463794),(822,8117553798412569755763),(823,136903694655602),(824,986399381619105906),(833,1491065),(841,1117012560395837527),(843,47834259308566),(844,9187537018878160076914),(845,1504264403250921542),(846,14832836817),(847,13893189713),(850,8633787858466026315806),(851,10551947470165694996502),(852,129206509478033),(853,71032952232058840738758770),(855,119311441690777),(856,3911061066183835009030),(858,1058466873409683663),(859,986406526230118514),(861,3099395317540793450536),(862,62129386946608),(863,13893189703),(865,74962256293718162583183475),(866,118211393175687),(870,3547423),(871,1245239),(872,1085497266461343889),(873,9187564044872695849074),(874,13208918209852317950050),(875,1121520564311597170),(876,7969714102104837243027),(879,116008879734918),(880,8338910223695174844530),(883,136904768675993),(884,1396146124410241031),(885,517946396431958042),(887,1040451924674601105),(888,1117010367546597430),(889,102264782405665),(890,3416411),(894,132505111175335),(895,1017933924591100018),(896,131957301846188),(897,127007553347719),(898,120410080493651),(899,8117553800061971415155),(900,1918659564040838266886),(901,3947837442596651810822),(902,136355146186807),(904,16644243511),(905,1117021362931564587),(906,129207784546474),(907,120410416431258),(908,13825720464),(909,132505379938511),(910,1612345298024710199),(912,129207784136843),(914,986406529451647123),(915,3481963),(919,75264524660120517112094834),(920,1085496717980688557),(921,1058466323049865370),(922,134704335847539),(924,164380478373928),(927,1585329197147611168),(930,16711876713),(931,986407080079573106),(935,118211594494102),(936,100065222246431),(939,120410617782426),(941,14026473504),(943,1085495068377948360),(944,1040449725517127830),(945,1491096),(946,1121528813870227632),(947,13960339531),(950,1121525514999603314),(951,136353267761310),(953,986362543550120025),(954,1058472916428152946),(956,8486475169637500305608),(957,202317723697231),(958,118211393020039),(959,1080966170586767418),(960,13208413754460270772294),(961,136904701575337),(962,1121523315976364201),(964,108203325485551235583762470),(966,517972784979566618),(967,1121530463808970968),(969,129758143275051),(972,132506923425997),(973,1085485721925050569),(974,136905573965977),(975,8707921672962785788108),(976,1080993118353596618),(977,12322934004626561294410),(979,1121528814205984976),(988,10604380193),(992,1121528813870358728),(994,136355146809450),(997,1585329197416046624),(999,1085496168560664777),(1001,58827899101210),(1004,1085496718383489169),(1006,1085496717980852429),(1007,1121528814004502732),(1008,136903762043084),(1009,8670987640872774353051),(1010,1121523315976560841),(1011,8560329705974532849870),(1012,136903761952921),(1013,136905372786904),(1014,136905372664009),(1015,1747562685635420198),(1016,1612416766616059942),(1017,108208048433055081739894822),(1018,136905372663977),(1019,97318256050320),(1022,130306826453197),(1023,986403230916870298),(1025,129207314809039),(1029,11437373171306787553299),(1031,1058462474557808840),(1032,1058470170803519626),(1035,126454441230369),(1038,8634112156672665083962),(1039,8634112154473641828406),(1043,1085496168627699915),(1044,1058460275534569670),(1045,9187564044874642219212),(1046,66526292607008),(1050,132505044304017),(1051,132505849684173),(1053,11142315362309506523184),(1057,104576326557677776622018591),(1058,129207314800794),(1062,8670987641972487307402),(1069,118211392749703),(1070,113261912768566),(1071,132505044336785),(1072,26038665265),(1073,1824007878944710662),(1074,27112407089),(1083,118209782145162),(1084,136904768684149),(1085,175934544412704),(1086,14631010397),(1087,121509928083658),(1095,747734221765796387574675292166),(1096,1040455772025569414),(1099,1040455773166624934),(1106,1842005786659029032),(1108,1085466478122467473),(1109,132503232192657),(1110,1121528814205984944),(1112,1630362445917470779),(1114,1062978719843827884),(1117,136351656951838),(1119,8892267487368991449233),(1120,13208386729564038815799),(1121,1058472370632253579),(1126,1035941176207327271),(1134,1117019163639873575),(1135,1085495067438088337),(1138,175929444237344),(1142,1067467472507240593),(1143,129207314800721),(1144,91284894117785883143143462),(1145,1067482319538487503),(1150,136905574195431),(1151,1085496717511073962),(1154,432),(1155,4026925088),(1156,1751930493697449994),(1161,27179343890),(1164,1058470171944542394),(1168,1010270902122921203043815292947),(1170,136904701452441),(1172,7261399777570449922909246547361830),(1173,28590590910482),(1175,131951999713392),(1179,1121528812259319953),(1182,8707921672962383143112),(1186,113262181204026),(1187,113262180384799),(1195,1687696),(1196,136353267761230),(1197,9187437903399454187670),(1198,111829881506892948957519927),(1199,1824007880823758854),(1205,1080992565912535083),(1206,10604445729),(1211,126457662455839),(1213,119859249930267),(1216,15704997931),(1217,986374640459923590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x141426985ab0389 0x89c0f482c70bfa 0x24142a2854d04ee 0x65208ec51d0b66) (w 0xf0c19c834306b6 0x14742c884d3036e 0x19cc055811d032b 0x18c02e809f008a)) (q (w 0x111408781050b62 0x70c23f4045846a 0x14cc28984ab0872 0x14a42b3854911ca) (w 0x10042ae85cb0b4e 0x93412883410686 0x175c482851d09c6 0x196c0958657081e))) (q (q (w 0x9d4000410f888a 0x7a4262801304ee 0x146c38988e504ce 0x1a2c482855d0a8a) (w 0x19ca000c235088a 0x16c404f865f032a 0x414000806300ba 0x5cc3488045021e)) (q (w 0x1aea000c05f002a 0xd0c19a8333025a 0x94413b83390682 0x19ec2a6804b049a) (w 0x7a40f640458cf2 0x1514472827704ea 0x11433b89050aba 0x194c02f8235088a)))) (q (q (q (w 0x60b980010cf2 0x40f840458226 0x192c09385b0821f 0x47600a80450002) (w 0x19cc031805d0329 0x414087811d016e 0x540b9843d008a 0x2cc09e401580be)) (q (w 0x2de32585b1013e 0x6b208ec0850c01 0xd0c0558567114a 0x20b42d884d30802) (w 0x9341288647099a 0x47433981050492 0x402f810f016e 0x423c8045002a))) (q (q (w 0x16cc098400182aa 0x211200ac55b01fe 0x684401404581ea 0x260a02fc6170002) (w 0x14ac31187170636 0x196c00b82fb03d2 0x17c30b80010d1e 0x1a44477804a816f)) (q (w 0x430b805f016e 0x12e000861701aa 0x13e41b787750299 0x554025405f887a) (w 0x223c29e81848097 0x24ac48380631226 0x15142228251049a 0x2c05bc07d046a))))) (q (q (q (q (w 0x110c2f08905002e 0x402586170d2a 0x12e0aa86950d06 0x5c1b988770ec1) (w 0x3dc13c812481ab 0x3fe35b867281ef 0x5c05b87030015 0x19cc4168339120a)) (q (w 0x1e420540b781aa 0x185c05b800080f3 0x2a05bc04b0d2a 0x25b430480270126) (w 0x5c0258139016e 0x60fd80010c2e 0xf2013c2490d29 0x2ac06d404b8efa))) (q (q (w 0x2ac18786b08127 0x2de00781591086 0x1a0a06ac1ed0cfd 0x19f405886730096) (w 0x422086951232 0x217c33540b18c2e 0x7bc2fd82df00d2 0x1a3421a898100b2)) (q (w 0x41600080b10d0e 0x184c01280c30045 0x1a0c34a803d04a6 0x1e042fd81790536) (w 0x1a4421a80650f12 0x147434386950d1a 0x408283eb0b3e 0xdc28740238162)))) (q (q (q (w 0x95c20581ef001e 0x171c1c3820904b2 0x9d413b851302de 0xf201bc3eb0b7e) (w 0xea4339406586da 0xfe4074813f06b2 0xf43b9827d07fe 0x161428e859101ea)) (q (w 0x8c000868307da 0x3fa058c97b0d2a 0xc52061c09f0166 0xd941d2822908c2) (w 0x14141c2857d0b86 0x93c13f83e70006 0x17b41a8833305be 0x4e402c894500ba))) (q (q (w 0x3c2c6851d0b96 0xe32a840b07da 0x1961c483bd00c9 0xc32c8655128e) (w 0x19ca074c65b0ca6 0x195407480ff821a 0x196c32980030cb2 0x405880230226)) (q (w 0x15448481c08007 0x65a074c40b120a 0x12c30b405580aa 0x1ec04b88a88097) (w 0xce40b38025117e 0x2ac0db80550bf6 0x18940258673014e 0x3c09c803d029e)))))) (q (q (q (q (q (w 0x14742c8855b0cfa 0x102c04f83ed0a32 0x1a1c0328616807b 0xc34a803d0d22) (w 0x3fc00080230162 0xc011803d0d22 0x2c434a80010d0e 0x2a001c6950d06)) (q (w 0x84120403d85ee 0x1bfc296800b03fa 0x200c19a843f0d1a 0x19ac2fd801706a2) (w 0x2a025c06900b2 0xdcc35b8091010e 0x1a4430b80ff002e 0x1a54205809f0096))) (q (q (w 0x8c000865d0d0e 0x1aba025c0030162 0x1d1c3a7843f0502 0x19cc30983730112) (w 0x3dc05980a50c4a 0x102c04f865d0c9a 0x2c401180010096 0xffc26040018006)) (q (w 0xe39f87cb077a 0x203a011c8ef036d 0xf4c023404b854e 0x3d426f40478092) (w 0x1142ac40498282 0x60aa8000808b 0x1e7c3c1849f02ed 0x135421e804d05b2)))) (q (q (q (w 0x1963fa847680ab 0x193a043c4db09f5 0xf543f540918efe 0xbd43f040978f82) (w 0x2c604b83fb0fd6 0xab207bc7a107f5 0x3fe149829507aa 0x4161b483d10ef1)) (q (w 0xb3a086c3d50fd9 0x2a087c501079a 0x157c1cc84f5060e 0x44e1b4822b076e) (w 0x140408ec46d0531 0x1d6c19a41138226 0x148c02441258312 0x14c1e881648093))) (q (q (w 0x4ae272879c824f 0xbec01183c30091 0x11a423a82a08047 0x19cc20e81268093) (w 0xd3416687ea824f 0x12621e8048825b 0x4f60f281e103fd 0x53e03488cd0475)) (q (w 0x199412e813d0b59 0x18c422814f0cc6 0x3d408080c300d2 0x24142a283eb0a2a) (w 0x159435786048203 0xef42eb83ff0d6a 0x294339874706e6 0x1a42058559013e))))) (q (q (q (q (w 0x2961f685190202 0x102a021c3d30085 0x40629687d3039e 0x2bc05482c10545) (w 0x80438540af8166 0x145411d8063040e 0x18c041413d87d6 0x153c0a080330302)) (q (w 0xa7c17640838d9a 0xf041df833d0f96 0x47c18081428283 0xdd405e41598012) (w 0xdd427a83b6817b 0x2d4064869682cb 0x1284030880b022e 0x153c23e8181053e))) (q (q (w 0x3261f5859f120a 0x19ca08bc4370995 0x6c26441738052 0x257421e401b80f6) (w 0x444182407b8866 0x982088c8111122 0x504339418584be 0xbc402340038006)) (q (w 0x13f426e82ce808f 0x2d444741418a02 0x6260c0823b1016 0x8d4144419584ae) (w 0x16b401a80cc832f 0x62426340cd8caa 0x89c066820504ee 0x15140f4854d048a)))) (q (q (q (w 0xfac2df89050a9e 0x5061ec81408343 0x153412282430199 0x24142a2865903d2) (w 0x8ec0078504819b 0x131c28681811016 0x90c01c82610352 0x8140b9828d048a)) (q (w 0x155422c8878835b 0xedc14d83590896 0x153c11d809f0772 0x6de1f5859f120a) (w 0x60433981c187b2 0x91c34381a10c26 0x334348820509de 0x14d20d0c02708fa))) (q (q (w 0x1aa400587e9017e 0x153c0d641c59186 0xfac2df89050a36 0x16741b08116835b) (w 0x45e289850d0a0a 0x11f40d081ad0cb9 0x184a0d0c02709de 0x19cc04f85fb0086)) (q (w 0x42c20580e90a6e 0x8d431d897b0cfa 0x10e48286cd0342 0x1a4433580030b31) (w 0x14742c8847d0d0e 0xe1f183ed0af2 0x18ec05280430c2d 0x10e0d082350cba))))))) (q (q (q (q (q (q (w 0x167c34386bf0e39 0xbec21980a587d6 0x68400180e99232 0x27c02380a48007) (w 0x62411d843b0ce6 0x90c30982570a66 0x91c2a682450fde 0x1a4423281810ca2)) (q (w 0x153c2a2847d0d0e 0xbc2fd4047920a 0x324312805b0ce6 0x1a44335867d07ca) (w 0x33400180470d0e 0xe02181a108fa 0x124c3c940438276 0x6043bd87a30ca2))) (q (q (w 0x16cc32a86590c9e 0x15e448285450a3a 0xc0b980e907da 0x1a1c064866a808f) (w 0x684074804700b7 0x712023c00302e6 0xe6c0af85ed0172 0x10c013814b0de6)) (q (w 0x2a052c0030052 0x6bc05c806b001a 0x16b425886251016 0x19f41f2815f0302) (w 0x1a1c3488465058a 0x24142a7854502e6 0xa446183270272 0x11c0218003014a)))) (q (q (q (w 0x10e02d865c801b 0xc0b981a1001a 0x14140d781088007 0x704339880b016a) (w 0x8ec3f782470c26 0x1514343867d0302 0x3610289050a9e 0x9c220865d1232)) (q (w 0x8e43cd80ee808f 0x89c122819480b7 0x153c2a289070b5a 0x23cc33340a5920a) (w 0x17ec27283510da2 0x2940ee81e708e2 0x8d4343805b0ce6 0x197401380030f32))) (q (q (w 0x1f7c280405b808e 0x1972052c7e90256 0x294258400d801a 0xc02d80470f32) (w 0x41414c4047804e 0x1fba02dc7e10fda 0x60440580c980ce 0x153c2a2866b0d0e)) (q (w 0x16c339865d120a 0x1104023802709c2 0x36013800d0006 0xeec3f081470ead) (w 0x10cc38e829b0c22 0xfac2cf808906e6 0x182a02dc2350512 0xdcc02d824701a6))))) (q (q (q (q (w 0x43a02dc2350512 0x3363b6804d0fc2 0x26c312802f12ad 0x19f406684330e3a) (w 0xfb42c6866b0d0e 0xa2432e83eb0b3e 0x34001823500b6 0x4d2001c027008e)) (q (w 0x17bc052812b093a 0x11c021405b8c0a 0xe0018673001a 0x34001804302e5) (w 0x2d43744003808e 0x10e0d48116801b 0x2fc1d5829b1121 0x14c41634047813e))) (q (q (w 0x1f9c3c1409b84ee 0x129c45a40b588de 0x594390800a817f 0x8404b87e10162) (w 0xfcc09684510a8e 0xc01380bf08ce 0xbd43f180f68043 0x1c12010c02109c2)) (q (w 0x81437584cb01ea 0x69c24483eb0b7e 0x6fc24740978866 0x1cfa058c01705f6) (w 0x19ac348869b0746 0xfb42bc851d0b22 0xfac2df82050996 0x90c1228184819b)))) (q (q (q (w 0x814482851b051a 0x3a63f0811281a7 0x7a43f487450d79 0x9c32c83c50122) (w 0x132c1b080d28123 0x24410280cd001a 0x5640df848f05be 0x153c2df82890162)) (q (w 0x129c219890507d6 0x9c01080e90ce6 0x241a048c2350006 0xe5c03784050962) (w 0x8bc274878f0fd2 0x7dc3e0829902ee 0x22b416a835703ba 0x24409684670f4e))) (q (q (w 0x50a037c003004e 0x104c0c680ed000e 0xfd416d86fd03f2 0x1d7c34e80710726) (w 0x1bc24287eb0e0e 0x8d4048846701d2 0x1be0108003004e 0x8424780970cb9)) (q (w 0x193a038c06f05ea 0x132c0e382050ef6 0x14741f585b30b7e 0x1c043fe85db06b2) (w 0x8d403884930642 0x1bc01084330006 0x19b41d781a28043 0x1f043f587f70aca)))))) (q (q (q (q (q (w 0x119c47f87650fb2 0xa4c14b82f50042 0x86001802700de 0xf22037c7e909f9) (w 0x1a442a682450486 0x11f41f585bf040a 0xc32e84ef088a 0xe40214071804e)) (q (w 0xa34121824504c2 0x153c28d85bf001a 0x8140b9890507d6 0x11f4038800d8cba) (w 0x1faa01cc003088a 0xd3436780438fd2 0x24600180270072 0x151a04bc3d90fd5))) (q (q (w 0x1b3c04b867300f6 0x197433e83eb0b7e 0xe401080270006 0xef43f540218122) (w 0x23f203dc5d70073 0x76c0fa84a309ce 0x9c048807103a2 0x8601081750006)) (q (w 0xc222847d0019 0x9d404d400d8042 0x11942a682450626 0x197428e85b30d22) (w 0x9c277844508fa 0x213414c40218006 0x2fa038c00901e6 0x86c1bd8175052e)))) (q (q (q (w 0x1f94038814d0dc2 0x3da048c43d01a2 0x2fa04bc301023e 0xa6423682a102e2) (w 0x17c04b881105ea 0x5d42ca405f887a 0x1b841bd821b052e 0x44204bc43d029a)) (q (w 0x10f404b80070012 0x25c02f8288812f 0x9c01080290122 0x8600682350006) (w 0xb6414c82cb00c9 0x199c2e8804d09ca 0x10f4010846709aa 0x8d40018027001a))) (q (q (w 0x361ec80bc8007 0x20ea010c1d70d01 0x17e10284310516 0x1a1a032c1b102ad) (w 0x151432e868d00be 0x11a02fc003120a 0x11e0a486730706 0x5841898959112e)) (q (w 0x144c25c813102f2 0x91412486510c02 0x14742d9844503d2 0x24142a283ed0b0a) (w 0x4cc13b827504f2 0x3d409081b1046a 0x110c11a87c50f1a 0x5840c580468123))))) (q (q (q (q (w 0x4c418986cf0cd6 0x110c11a809109de 0x16142d9805f088a 0x146c1ca819707da) (w 0x914289878d01ea 0x9dc13a851d0d22 0x1a3410284650862 0x11e00189050cba)) (q (w 0x11c00180650d19 0x2a444740478cba 0x24618c84a480cb 0xe7a029c3d900a5) (w 0x139420383db06de 0x20ec34340978dde 0x151434881e90d1a 0x26e001865d120a))) (q (q (w 0xcc4af830d081d 0x10e41f783830906 0x14cc0bf82370ce6 0x144c32880530ada) (w 0x2604335816f0a1a 0x9d413b82450d1a 0xc4c2a285a7002a 0x2414271854d0d9e)) (q (w 0x13bc32e80470a3a 0x26c2228003004e 0x1ca00ac69103d2 0x2c018806b020e) (w 0xc9c04b867d000a 0xa341ce40058172 0x19ac3bd8061092e 0x5ec0bf8687000a)))) (q (q (q (w 0xb1431286511076 0x6c4348813b08ca 0x146c28e85b30d1a 0x197401389050a8a) (w 0x5540af8003008e 0x540ae861302b6 0xd4400d8334800b 0x77c2d6401591be)) (q (w 0x914494401b8356 0xa6c3f888268063 0xce38d82bb0666 0x19aa023c8371055) (w 0x19cc019880b0192 0x10fc11a808901b2 0xfac2cf854f00be 0x151432e8181000a))) (q (q (w 0x17e0018687120a 0x106403385ab0621 0x19cc335880b0902 0x18940b1802f002a) (w 0x17ec02f867d01f6 0x60400d81dd03ce 0x1a344c086871076 0x24142a785450952)) (q (w 0x197400184e30b4e 0x560028027032e 0x22c2017c0d9008d 0x241c34682770936) (w 0xa64185876503ba 0x1fac47e87cf09ca 0x169c32e8243048a 0x110c21984a909c6)))))))) (q (q (q (q (q (q (q (w 0x8d400a80050336 0x184a023c003004e 0xb140ae83530086 0x197445884930f4e) (w 0x11c34684e30b4e 0x1411a819b0866 0xe01380150006 0x174c40140058c9a)) (q (w 0xa6200ac08d07fe 0x11e08687e10196 0x18ea01dc3710075 0xa1c00240018002) (w 0x33a000c001000b 0x24142a6854504ea 0x32c276405f83d2 0x19cc3f08331076e))) (q (q (w 0x17ec04f80b70d52 0x25ec33e80590816 0xa2419384e30dea 0x2464030c47d0002) (w 0x197431d806b8882 0x45443f841280e7 0x85c1bc803b0e66 0x5c17d808d0016)) (q (w 0xcc201dc0010032 0x1b62044c7e105a2 0x29c00581670fd2 0x1aa404486731186) (w 0x23942fd809f080a 0x1a4433e80590d4e 0xfb428e85190ab6 0x414480190c76)))) (q (q (q (w 0x1cc144865d0076 0x18c09f80928077 0xc9c3148653042a 0xa2400c801480e7) (w 0x1cc09340158002 0xec222847d0002 0x540304073802a 0xff200ac63b00e6)) (q (w 0x1f9436b8071003e 0xec00a843d0f0a 0x5600082890032 0x4a41a788290531) (w 0x164c04a895b005a 0x64461800b0176 0x1ee430480290296 0x4ec00a401f92da))) (q (q (w 0x82c2e28386802b 0xb6031805d1226 0x1744c081830989 0x2c13b80d500fa) (w 0x15342a282270cba 0x18ec0f48003120a 0x400c8691002a 0x132a01dc0170512)) (q (w 0xb4060836300fe 0x138c2a685bd044e 0x1964314881d0ca6 0x5400084ef0006) (w 0x36c15f82a2805b 0x96c22586bd0cee 0x5bc262845f0362 0x15ac1f5859f0306))))) (q (q (q (q (w 0x17403189130a12 0x19cc063860c80c3 0x14b420580ab0142 0x1c6000820901fa) (w 0x89c13b806101a9 0xc9c00181e90a9a 0x992030c9050a8a 0x842c78013006e)) (q (w 0x1c4030896b0d12 0x138c48285510a8a 0x54144800109de 0x60a030c03b005a) (w 0x16f417385131242 0x7bc113827702fa 0x6c448384c509c6 0x1a94317863303d2))) (q (q (w 0xb403086350c62 0xec00a800109de 0x5c37f800a805b 0xee21f80010032) (w 0x19744bd81010d19 0x5414480030076 0x17a016c63b005a 0x111400186911302)) (q (w 0x5600a802d0cba 0x6c421a8013006d 0x402009c9050a8a 0x4ec00a402d92f6) (w 0xde035865c802b 0x111a009c0130fa5 0x207402c85ed06a2 0xfac2cf80150caa)))) (q (q (q (w 0x11c283403b806e 0x1a1a023c0190692 0x2c02382df097e 0x111a023c1b10032) (w 0x1a1c1f5859f086a 0xa2401d868d008e 0x5c01b8001002a 0x25ec00986868077)) (q (w 0x1974346800109de 0x672009c0370076 0xde02c85ed06a2 0x13142fd81dd11bd) (w 0xfcc0bc898100b2 0x4b400084670886 0xee00080150026 0x197419381510cf9))) (q (q (w 0x372009c0130076 0x439782cd05f6 0x16ec280403b802a 0xd4404483350992) (w 0x16420585fb013e 0x54144801912f6 0x543cc803b0002 0x10fc017403b8026)) (q (w 0x1a34001802c805f 0x4c01d802f0007 0xb632e8001002a 0x1e9a017c08b0fd5) (w 0x1394415871b0ffa 0x2c10b837909b2 0xda00cc019002e 0xa2400c84670006)))))) (q (q (q (q (q (w 0x400a802d005e 0x12fa001c63b0026 0x118c0bb40138ece 0x4c09586d30033) (w 0x205c00f85c10362 0x1ee449b835112da 0x14411781368027 0x1d7c02181770462)) (q (w 0x74449287eb11fa 0xd4449b801308ce 0x25b430487b902a6 0x52c00080150512) (w 0x18ec30b80050006 0xe12a8001800a 0x2002c1b90001 0x13ac0004013837a))) (q (q (w 0x7e0918000802b 0x2016c11b0001 0xc0da403784e2 0x10e14180008077) (w 0x2023c2850001 0x9b4000405184d6 0x186137800080bf 0x2035c2690001)) (q (w 0x165c00040718ce2 0x1fe109800080e7 0x83a044c00311e1 0x9ec000408b8006) (w 0x24e3988000811b 0x204ac2190001 0x1b400040978e4a 0xe00180828003)))) (q (q (q (w 0x672036c63f0d09 0x102a041c4350daa 0xd74062400f801e 0x19cc1e786930de2) (w 0x223a04dc3ed0b0a 0x69c0ec800100fa 0x70c39c80888143 0x29e44789068113)) (q (w 0x150c0f485ad0d0d 0x18c05080ab86be 0x153412282730486 0x19341af854303d2) (w 0x2c629f803a8143 0x2050c0a10c75 0x1f644781a700fa 0x84344801b0061))) (q (q (w 0x4ec05086908037 0x17cc49b89768063 0x2de0bb80a180b2 0xa6c03488350cd1) (w 0x1b402c871d0bf2 0x1b61af85a10492 0x6da05cc63901e2 0x8ec05986730fc2)) (q (w 0x2ee1f585150302 0x2fe22481990899 0xa6c3f940c18302 0x1f841db83b90e6a) (w 0x60404f80b30ce6 0x31e1a885fa818b 0x1a5c22c81870ce5 0x3261af85a10896))))) (q (q (q (q (w 0x29a065c0c70669 0x18c282824510c2 0x804103854300ba 0x2dc0c0835f0176) (w 0xc4108804d0126 0x9cc03e40a78882 0x90c0f3828f098a 0xd7c2a1851d0ab6)) (q (w 0x1f60c989370bd2 0x24dc03e80570bd1 0x1c64455841680af 0x5dc0c0847300ae) (w 0x110404980a70c62 0x32202bc0310422 0x10d426185f5031e 0x81c48985a30182))) (q (q (w 0xcc14b80c50176 0xd7c2d084ef0952 0x19ac019c0590302 0x2f4184407d80d2) (w 0x240d280e7057a 0x23b40008077000e 0xa5c0e981cd03aa 0xccc19a819d0976)) (q (w 0xdf41a881f508c6 0x28433185f302ee 0x18ec03e806900b2 0x6018821100ae) (w 0x1642f5893710b9 0x1e313809302ee 0x21743a883510105 0xd7c2d080070c8e)))) (q (q (q (w 0x84400086450c4e 0x26a000c0310882 0xd4442283350536 0xa43dc806903d6) (w 0x1ee441a81ea800f 0x30426180c90536 0x13403489130b46 0x8ec103800709de)) (q (w 0xd7c1f585a10a2a 0x193405984a90302 0xc4220800102e6 0x2fa003c001102e) (w 0x12a438684350492 0x244c2d181eb0066 0x60411d820700d2 0x16840b9864d0166))) (q (q (w 0x205c1f5851506be 0x1e0008031000e 0x1344b687e90fe9 0x110404981771176) (w 0xcd41a887b88013 0x108c216862b0536 0x18c40c080090c66 0x40b9864d000e)) (q (w 0x5d424640018062 0x69c0558690800f 0x1e0008441000e 0x1942004c0b10a19) (w 0x7a42a682450112 0x1e003864c8053 0x4f2018c2c3015d 0x6cc22f8069015e))))))) (q (q (q (q (q (q (w 0xd7c2d088c10586 0x22019c181085a 0x19440e1803300ba 0xd7c2a1854d048a) (w 0x13bc00d80098302 0x150c11081810422 0x6e343835f0b42 0x81c11d80810995)) (q (w 0x117c32880110e16 0x18cc35281811182 0x88400d86310c6a 0x14541af85a10a86) (w 0x1c32683eb0b7e 0x60426240078002 0x1bc3f681448023 0x21ec01b401b8fd2))) (q (q (w 0x69c38a80bb03fa 0x14742ad84410022 0x2ec10387088067 0x411084410fba) (w 0x77c0f1805d00c6 0xde00386870066 0x244c4848207029d 0xcc01b886510c2)) (q (w 0xfac28a80010442 0x80a019c68700ba 0xcc01340378152 0x1c5400d85fe8067) (w 0x440d3801b848e 0x6e220801a809b 0x15e3688351090d 0x28c33981410bfd)))) (q (q (q (w 0x19c103823b015a 0x17a400d80570c56 0x1340ee81e710c2 0x1c00082210882) (w 0xfac2df85150302 0xcc45d80330d0e 0x70c147401b8c9a 0x169406084350076)) (q (w 0x18c28585110a82 0x13bc0c084a9006e 0x4431d8033806a 0xd7c2d0851d0ab6) (w 0x2e434383eb0a2a 0x24aa01ac0070036 0xfac28a8221006e 0x77c49440378302))) (q (q (w 0xd401b86a503c6 0x411080b909de 0xd7c2d080070952 0x634381810036) (w 0xa6c24181d90859 0xd44199833505be 0xd7c393885d0ea2 0x191c40f86270c8a)) (q (w 0x4ec003801b0002 0x216c36f83b68003 0x1c843ee80270fc2 0x19ac07a840b013e) (w 0x102c059867300d2 0x18ec220800101ea 0x129449e40078c9a 0xedc3f083d105e2))))) (q (q (q (q (w 0x107419f800b011e 0x27c013872101a2 0x14642ac86730816 0x223a00dc0f507da) (w 0x90c47281e9048a 0x1a1c0c0801b0bce 0x1104205800f0152 0x14742ad800101ea)) (q (w 0x18ec003835f0a86 0xc422440078c9a 0xd7c2d080210e3a 0xcc008400f8302) (w 0x156c036807d006e 0x14541af85a10a3a 0x4600383eb0d0e 0x4400782430011))) (q (q (w 0x1a4205805d0d0e 0x18ec003800101ea 0x1e12180288003 0x1b0a000c0010c99) (w 0x5b40b7400981ae 0x15640c8400f8b46 0x4648286cd0816 0xd8421282a50c35)) (q (w 0x16cc00785691226 0x147412282430b0a 0x6e031854d07da 0x6a010c0850e21) (w 0x90c045401b8492 0x92412288e502da 0x14742d989050aba 0x19f407c81bb0b46)))) (q (q (q (w 0x4407a813f108a 0x1a441f68519088a 0x19cc00d86908053 0x111401484430012) (w 0x35c0104009864e 0xb5a00dc00105ae 0x19f2004c0010012 0xa6c33983ad06ba)) (q (w 0x4fc06588450036 0xfb4008858501ea 0x16400082d70012 0x6e01186948023) (w 0x66c04c82ab0249 0xb5c00880090886 0x10c326863b0002 0x26063819c8003))) (q (q (w 0x631d81550001 0x2008c2fb012d 0x11b40b44001808e 0x8605a82a10d32) (w 0x1aaa014c0031209 0x16540bb829308de 0x1621e807f000a 0xc6199804b0669)) (q (w 0x1d8a019c43d01a1 0x407040358086 0x28400c85f2806f 0x2414000800300b2) (w 0x12e362800a8077 0x241403480030cc5 0x4402540038002 0x2372008c01705f6)))))) (q (q (q (q (q (w 0x401440178046 0xdcc3ab822c8053 0xab2025c00101fe 0xf64260809d0852) (w 0x421e80d9006a 0x38c0198020809b 0x10f402180d9009a 0x17c2ea40218002)) (q (w 0xcc3b7404d89f2 0x12414c40338002 0x421e804d09c2 0x8602180210066) (w 0xbec19983390081 0x184247403385ae 0x1fa41ee831f0ffe 0xcc4974041806a))) (q (q (w 0xccc02080eb069e 0xce16b82fb0002 0x2940fb81cb11fd 0x1a402c85ef00b6) (w 0xdc01a80df0002 0xcc000866f0c76 0x8cc0728074806f 0x1fdc27b8323004a)) (q (w 0x12ec25b83fb02ee 0x184035800b02d6 0x1c4020801300a2 0x127417a88ff011a) (w 0xdc00080350fd2 0x963b780138066 0x149c003c543000d 0x11f401180450d1e)))) (q (q (q (w 0x19cc05980170166 0x1a7c01540178022 0x1bc4324864508b6 0x4445d80170c96) (w 0x4c010802505f6 0x19cc0598002802f 0x19cc059801a8007 0x4c01288bb0022)) (q (w 0x189c08183328023 0x5c01282fb0022 0xbe434c40118086 0x2543c182990016) (w 0xd41ec8603003a 0xa82009c001087a 0x1405a8715023a 0x10f433384e50026))) (q (q (w 0x24414c40058002 0x139400287e5127a 0x4008843d0cce 0x1af419c8030800b) (w 0x1b9c22c869103d2 0xb5c00083d901d6 0x3c4724013806a 0x19d4340806310c6)) (q (w 0x156c2d982450486 0x2cc28e80290816 0x5e326867309de 0x18d41af8181000d) (w 0x4c00b86270c62 0x16008847d000a 0xf041df8291001d 0x91412185b30626))))) (q (q (q (q (w 0x7a42a6851d024a 0x141084007888a 0xbc02a40058086 0x6438c400f8002) (w 0xf6401f812f0cde 0x140078001006a 0x1400780030022 0x292001c85d0022)) (q (w 0x140018035069a 0xe108863b0002 0x2cc002c0290d0d 0x4ec0218002801f) (w 0x12c00f800a8007 0x401a819f001a 0xd402986168017 0x1a44003866a8023))) (q (q (w 0x13bc008867300d2 0x2cc01c8078800f 0x2e003800b0ce6 0xf403983170825) (w 0xdcc0068345002a 0x406c8035033e 0x340078672801b 0x12006c00b087e)) (q (w 0x4006802d0186 0x22a2002c0030016 0x21c24c8167009e 0x2e01a800108ce) (w 0x1ea002c0050c99 0x16002800710fa 0x2c02c80090e31 0xc0038467000a)))) (q (q (w 0x6040328028800b 0x90c2a180630d0e 0x7a42a6835f048a 0x462003c0050d22) (w 0xfc03f817700b2 0x10fc00085e3006a 0x260028003000e 0x19cc059812b0075)) (q (w 0x10fc03f80070012 0x40018035000a 0x1934013863b0c9a 0x23813b0086) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h28 h32 h48 h55 h59 h61 h62 h95 h96 h97 h112 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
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
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1239,(R u48 Z2330 48),Z3923⟩,⟨(R u1 Z421 1),(R (R Z1548 u96 96) u126 126),(R (R Z2724 u55 55) u61 61),Z4154⟩,⟨Z632,Z1898,(R (R (R Z3122 u92 92) u123 123) u128 128),Z632⟩,⟨(R u23 Z935 23),Z2117,Z3718,(R u23 Z935 23)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R u63 Z2398 63),Z3957⟩,⟨Z513,Z1766,Z2789,Z513⟩,⟨Z663,(R u98 Z1948 98),Z3424,Z663⟩,⟨(R u82 Z1008 82),Z2170,Z3789,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1391 u92 92) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4039⟩,⟨Z545,(R u34 Z1801 34),Z2912,Z545⟩,⟨(R Z747 u31 31),(R u48 Z2025 48),Z3521,(R Z747 u31 31)⟩,⟨(R u18 Z1077 18),(R u48 Z2228 48),Z3842,(R u18 Z1077 18)⟩⟩,⟨⟨(R u23 (R u7 Z316 7) 23),(R (R Z1469 u31 31) u61 61),Z2655,Z4104⟩,⟨Z592,Z1854,(R (R Z2990 u50 50) u62 62),Z592⟩,⟨Z804,Z2080,Z3632,Z804⟩,⟨(R u23 Z1186 23),(R Z2275 u112 112),Z3885,(R u23 Z1186 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1254,Z2364,Z3930⟩,⟨(R u65 Z446 65),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2745,Z4158⟩,⟨Z638,(R Z1903 u97 97),Z3319,Z638⟩,⟨Z952,(R u34 Z2134 34),Z3735,Z952⟩⟩,⟨⟨Z176,(R u28 (R u18 Z1303 18) 28),(R u48 Z2453 48),Z3965⟩,⟨Z524,Z1778,Z2859,Z524⟩,⟨Z670,Z1959,Z3465,Z670⟩,⟨(R u23 Z1025 23),(R Z2193 u59 59),Z3806,(R u23 Z1025 23)⟩⟩,⟨⟨Z275,(R u32 (R u28 Z1401 28) 32),(R (R Z2616 u55 55) u59 59),Z4046⟩,⟨Z551,(R u34 Z1813 34),(R (R Z2935 u59 59) u61 61),Z551⟩,⟨(R (R Z772 u71 71) u111 111),Z2040,Z3559,(R (R Z772 u71 71) u111 111)⟩,⟨(R u18 Z1094 18),(R u48 Z2236 48),Z3854,(R u18 Z1094 18)⟩⟩,⟨⟨(R u23 (R u7 Z320 7) 23),(R u95 Z1475 95),Z2679,Z4112⟩,⟨(R Z612 u92 92),(R Z1874 u33 33),Z3007,(R Z612 u92 92)⟩,⟨(R (R Z827 u96 96) u112 112),Z2091,Z3642,(R (R Z827 u96 96) u112 112)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z2297 u61 61),Z3897,(R u32 (R u23 Z1191 23) 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1265,(R (R Z2379 u112 112) u126 126),Z3938⟩,⟨(R u65 Z452 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2752 u119 119) u125 125),(R (R Z4164 u62 62) u126 126)⟩,⟨Z648,(R u34 Z1917 34),Z3327,Z648⟩,⟨(R (R Z969 u81 81) u87 87),(R u98 Z2152 98),Z3758,(R (R Z969 u81 81) u87 87)⟩⟩,⟨⟨Z194,(R u82 Z1334 82),(R (R u48 Z2460 48) u64 64),Z3975⟩,⟨Z530,Z1789,(R (R Z2883 u55 55) u64 64),Z530⟩,⟨Z718,(R (R Z2006 u71 71) u111 111),Z3491,Z718⟩,⟨(R u23 Z1038 23),Z2200,Z3823,(R u23 Z1038 23)⟩⟩,⟨⟨Z288,(R u32 (R u28 Z1412 28) 32),(R (R Z2641 u119 119) u123 123),Z4054⟩,⟨Z557,(R u98 Z1829 98),Z2948,Z557⟩,⟨(R u48 Z784 48),Z2047,Z3591,(R u48 Z784 48)⟩,⟨(R u82 Z1115 82),Z2252,Z3866,(R u82 Z1115 82)⟩⟩,⟨⟨Z399,(R Z1498 u125 125),Z2690,Z4122⟩,⟨(R Z616 u92 92),Z1881,Z3085,(R Z616 u92 92)⟩,⟨(R u82 Z906 82),Z2100,Z3661,(R u82 Z906 82)⟩,⟨(R u32 Z1200 32),Z2307,Z3908,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1280,(R u63 (R u48 Z2390 48) 63),Z3945⟩,⟨Z498,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2778 u50 50) u62 62),Z498⟩,⟨Z653,(R u98 Z1937 98),Z3337,Z653⟩,⟨(R u28 (R u18 Z985 18) 28),(R u98 Z2160 98),Z3764,(R u28 (R u18 Z985 18) 28)⟩⟩,⟨⟨(R u1 Z211 1),(R u28 Z1344 28),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3979⟩,⟨Z539,(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),Z539⟩,⟨Z724,Z2011,Z3498,Z724⟩,⟨Z1058,(R (R Z2221 u111 111) u123 123),Z3831,Z1058⟩⟩,⟨⟨(R u23 (R u7 Z308 7) 23),Z1453,Z2647,Z4061⟩,⟨Z561,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z561⟩,⟨(R u48 Z792 48),Z2064,Z3613,(R u48 Z792 48)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z2259,Z3881,(R u23 (R u7 Z1141 7) 23)⟩⟩,⟨⟨(R Z403 u71 71),(R u32 Z1503 32),(R Z2697 u114 114),Z4129⟩,⟨Z622,Z1888,(R (R Z3118 u123 123) u128 128),Z622⟩,⟨Z917,Z2109,Z3686,Z917⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z2325 u111 111) u125 125),Z3916,(R (R Z1229 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1247,(R u48 Z2331 48),Z3924⟩,⟨(R u1 Z423 1),(R u127 (R u95 Z1592 95) 127),(R (R Z2726 u55 55) u61 61),Z4155⟩,⟨Z633,(R Z1899 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z633⟩,⟨(R u23 Z936 23),(R u34 Z2119 34),Z3719,(R u23 Z936 23)⟩⟩,⟨⟨(R Z139 u71 71),(R u28 (R u18 Z1290 18) 28),(R u63 Z2399 63),Z3959⟩,⟨Z515,(R Z1768 u33 33),Z2795,Z515⟩,⟨Z664,(R u98 Z1949 98),Z3460,Z664⟩,⟨(R u82 Z1009 82),Z2172,Z3799,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 (R u28 Z1395 28) 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4040⟩,⟨Z546,(R u34 Z1802 34),Z2932,Z546⟩,⟨(R u95 Z753 95),(R u48 Z2028 48),Z3540,(R u95 Z753 95)⟩,⟨(R u18 Z1081 18),(R u48 Z2229 48),Z3847,(R u18 Z1081 18)⟩⟩,⟨⟨(R u23 (R u7 Z317 7) 23),(R (R Z1470 u31 31) u61 61),(R Z2671 u50 50),Z4108⟩,⟨Z593,Z1866,(R (R Z2991 u50 50) u62 62),Z593⟩,⟨Z805,Z2083,Z3635,Z805⟩,⟨(R u32 (R u23 Z1187 23) 32),Z2276,Z3886,(R u32 (R u23 Z1187 23) 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1256 u17 17),(R (R Z2376 u112 112) u126 126),Z3934⟩,⟨(R u65 Z447 65),(R u32 (R u28 Z1617 28) 32),(R (R Z2747 u119 119) u125 125),Z4160⟩,⟨Z645,Z1905,Z3321,Z645⟩,⟨Z963,(R u98 Z2145 98),Z3738,Z963⟩⟩,⟨⟨Z184,(R u82 Z1323 82),(R (R u48 Z2456 48) u64 64),Z3969⟩,⟨Z525,Z1779,Z2871,Z525⟩,⟨Z701,(R u7 Z1962 7),Z3467,Z701⟩,⟨(R u23 Z1027 23),(R Z2195 u59 59),Z3810,(R u23 Z1027 23)⟩⟩,⟨⟨Z277,(R u32 (R u28 Z1406 28) 32),(R (R Z2619 u55 55) u59 59),Z4048⟩,⟨Z554,(R u98 Z1826 98),(R (R Z2938 u59 59) u61 61),Z554⟩,⟨Z777,Z2041,Z3560,Z777⟩,⟨(R u82 Z1103 82),(R u48 Z2240 48),Z3858,(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 Z322 7),(R u95 Z1484 95),Z2680,(R (R Z4113 u62 62) u126 126)⟩,⟨Z613,(R Z1875 u33 33),(R (R Z3016 u114 114) u126 126),Z613⟩,⟨(R (R Z828 u96 96) u112 112),Z2093,Z3644,(R (R Z828 u96 96) u112 112)⟩,⟨(R u32 Z1196 32),(R Z2299 u61 61),Z3901,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1268,(R (R Z2381 u112 112) u126 126),(R (R Z3939 u62 62) u126 126)⟩,⟨Z455,(R u98 Z1735 98),Z2753,(R (R Z4166 u62 62) u126 126)⟩,⟨Z650,(R u34 Z1922 34),Z3328,Z650⟩,⟨Z970,(R u98 Z2154 98),Z3760,Z970⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1337 u92 92),Z2488,Z3976⟩,⟨Z531,Z1790,(R (R Z2884 u55 55) u64 64),Z531⟩,⟨Z719,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3493,Z719⟩,⟨(R u23 Z1039 23),Z2211,Z3826,(R u23 Z1039 23)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 (R u28 Z1413 28) 32),(R (R Z2642 u119 119) u123 123),Z4055⟩,⟨Z558,(R u98 Z1836 98),Z2958,Z558⟩,⟨(R u48 Z786 48),Z2053,Z3595,(R u48 Z786 48)⟩,⟨(R u82 Z1120 82),Z2253,Z3868,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z400 u71 71),Z1500,Z2691,(R (R Z4123 u62 62) u126 126)⟩,⟨(R Z617 u92 92),Z1882,(R u28 Z3091 28),(R Z617 u92 92)⟩,⟨(R u82 Z907 82),Z2102,Z3668,(R u82 Z907 82)⟩,⟨(R u32 Z1202 32),Z2320,Z3912,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1282 u81 81),(R u63 (R u48 Z2392 48) 63),Z3949⟩,⟨(R Z509 u66 66),Z1746,(R (R Z2779 u50 50) u62 62),(R Z509 u66 66)⟩,⟨Z654,(R u98 Z1938 98),Z3339,Z654⟩,⟨(R u82 Z997 82),(R u98 Z2161 98),Z3765,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3980 u62 62) u126 126)⟩,⟨Z541,(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128),Z541⟩,⟨(R u7 Z726 7),(R u48 Z2016 48),Z3500,(R u7 Z726 7)⟩,⟨Z1059,(R (R Z2222 u111 111) u123 123),Z3833,Z1059⟩⟩,⟨⟨(R u23 (R u7 Z310 7) 23),Z1455,Z2652,Z4063⟩,⟨Z563,(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),Z563⟩,⟨(R u48 (R u32 Z793 32) 48),Z2065,Z3614,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2265,Z3882,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z404 u71 71),(R Z1525 u62 62),(R Z2699 u114 114),Z4131⟩,⟨Z628,Z1892,(R (R (R Z3119 u92 92) u123 123) u128 128),Z628⟩,⟨(R u23 Z922 23),(R Z2112 u97 97),Z3697,(R u23 Z922 23)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z2326 u111 111) u125 125),(R (R Z3917 u62 62) u126 126),(R (R Z1230 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1248,(R u48 Z2333 48),Z3928⟩,⟨(R u65 Z441 65),(R u127 (R u95 Z1595 95) 127),Z2732,Z4156⟩,⟨Z634,(R Z1900 u97 97),Z3317,Z634⟩,⟨(R Z941 u17 17),(R u34 Z2122 34),Z3722,(R Z941 u17 17)⟩⟩,⟨⟨Z172,(R u18 Z1293 18),(R u63 Z2401 63),(R (R Z3960 u62 62) u126 126)⟩,⟨Z518,(R Z1769 u33 33),(R (R Z2804 u114 114) u126 126),Z518⟩,⟨Z665,Z1955,Z3462,Z665⟩,⟨(R u82 Z1012 82),Z2174,Z3800,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R u28 Z1399 28) 32),Z2594,Z4044⟩,⟨Z547,(R u34 Z1810 34),(R (R Z2933 u59 59) u61 61),Z547⟩,⟨(R u95 Z756 95),(R u48 Z2029 48),Z3543,(R u95 Z756 95)⟩,⟨(R u18 Z1083 18),(R u48 Z2230 48),Z3848,(R u18 Z1083 18)⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1471 u31 31) u61 61),(R Z2673 u50 50),Z4110⟩,⟨Z604,Z1867,Z2994,Z604⟩,⟨Z808,(R Z2088 u33 33),Z3639,Z808⟩,⟨(R u23 Z1189 23),Z2283,Z3895,(R u23 Z1189 23)⟩⟩⟩,⟨⟨⟨Z88,(R Z1259 u17 17),(R Z2377 u112 112),Z3935⟩,⟨(R u65 Z449 65),(R u32 (R u28 Z1618 28) 32),(R (R Z2748 u119 119) u125 125),(R (R Z4161 u62 62) u126 126)⟩,⟨Z646,(R u34 Z1906 34),Z3323,Z646⟩,⟨(R (R Z964 u81 81) u87 87),(R u98 Z2148 98),Z3739,(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨Z185,(R u82 Z1331 82),(R (R u48 Z2458 48) u64 64),Z3970⟩,⟨Z528,Z1780,(R (R Z2880 u55 55) u64 64),Z528⟩,⟨Z706,(R Z1979 u55 55),Z3488,Z706⟩,⟨Z1032,(R Z2196 u59 59),Z3813,Z1032⟩⟩,⟨⟨Z281,(R u32 (R u28 Z1407 28) 32),(R (R Z2620 u55 55) u59 59),(R (R Z4049 u62 62) u126 126)⟩,⟨Z555,(R u98 Z1827 98),Z2946,Z555⟩,⟨(R u32 Z780 32),Z2043,Z3575,(R u32 Z780 32)⟩,⟨(R u82 Z1109 82),(R u48 Z2241 48),Z3860,(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 Z363 7),(R u95 Z1485 95),Z2681,Z4114⟩,⟨(R Z614 u92 92),(R Z1877 u33 33),(R (R Z3017 u114 114) u126 126),(R Z614 u92 92)⟩,⟨(R u18 Z890 18),Z2094,Z3649,(R u18 Z890 18)⟩,⟨(R u32 Z1197 32),(R Z2300 u61 61),Z3902,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1271,(R u63 (R u48 Z2385 48) 63),Z3940⟩,⟨Z486,(R u98 Z1736 98),Z2756,(R (R Z4167 u62 62) u126 126)⟩,⟨Z651,(R u98 Z1932 98),Z3333,Z651⟩,⟨(R u28 (R u18 Z972 18) 28),(R u98 Z2157 98),Z3762,(R u28 (R u18 Z972 18) 28)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1341,Z2499,Z3977⟩,⟨Z532,Z1791,Z2904,Z532⟩,⟨Z721,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3495,Z721⟩,⟨(R Z1048 u17 17),(R (R Z2217 u111 111) u123 123),Z3829,(R Z1048 u17 17)⟩⟩,⟨⟨(R u7 Z302 7),Z1447,(R (R Z2645 u119 119) u123 123),Z4059⟩,⟨Z559,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z559⟩,⟨(R u48 (R u32 Z787 32) 48),Z2056,Z3596,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u82 Z1121 82),Z2257,Z3875,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z401 u71 71),(R u32 Z1501 32),Z2692,Z4127⟩,⟨Z618,Z1886,(R (R Z3092 u59 59) u64 64),Z618⟩,⟨(R u82 Z910 82),Z2103,Z3670,(R u82 Z910 82)⟩,⟨Z1224,(R (R Z2323 u111 111) u125 125),Z3913,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1285 u81 81),(R u63 Z2394 63),Z3951⟩,⟨(R Z510 u66 66),Z1754,Z2782,(R Z510 u66 66)⟩,⟨Z657,(R u98 Z1942 98),Z3341,Z657⟩,⟨(R u82 Z999 82),(R u98 Z2163 98),Z3774,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u95 Z1379 95),Z2525,Z4034⟩,⟨Z542,(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128),Z542⟩,⟨(R u7 Z729 7),(R u48 Z2019 48),Z3505,(R u7 Z729 7)⟩,⟨Z1069,Z2223,Z3835,Z1069⟩⟩,⟨⟨(R u23 (R u7 Z314 7) 23),Z1464,Z2653,(R (R Z4064 u62 62) u126 126)⟩,⟨Z564,(R u98 Z1841 98),Z2965,Z564⟩,⟨(R u48 (R u32 Z796 32) 48),Z2076,Z3619,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1182,Z2269,Z3883,Z1182⟩⟩,⟨⟨Z406,Z1532,Z2700,(R (R Z4132 u62 62) u126 126)⟩,⟨Z630,Z1893,(R (R (R Z3120 u92 92) u123 123) u128 128),Z630⟩,⟨(R u23 Z924 23),(R Z2114 u97 97),Z3703,(R u23 Z924 23)⟩,⟨Z1235,(R (R Z2328 u111 111) u125 125),Z3918,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1251,Z2362,Z3929⟩,⟨(R u65 Z443 65),(R u127 (R u95 Z1598 95) 127),Z2736,(R (R Z4157 u62 62) u126 126)⟩,⟨Z637,(R Z1901 u97 97),Z3318,Z637⟩,⟨Z951,(R u34 Z2125 34),Z3733,Z951⟩⟩,⟨⟨Z175,(R u28 (R u18 Z1299 18) 28),(R u48 Z2446 48),Z3964⟩,⟨Z519,Z1777,(R (R Z2805 u114 114) u126 126),Z519⟩,⟨Z669,Z1958,Z3464,Z669⟩,⟨Z1023,(R Z2191 u59 59),Z3803,Z1023⟩⟩,⟨⟨(R Z244 u71 71),(R u32 (R u28 Z1400 28) 32),(R (R Z2615 u55 55) u59 59),Z4045⟩,⟨Z548,(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61),Z548⟩,⟨(R u95 Z762 95),(R u48 Z2031 48),Z3553,(R u95 Z762 95)⟩,⟨(R u18 Z1087 18),(R u48 Z2235 48),Z3849,(R u18 Z1087 18)⟩⟩,⟨⟨(R u23 (R u7 Z319 7) 23),(R (R Z1473 u31 31) u61 61),Z2678,Z4111⟩,⟨Z609,Z1872,Z2995,Z609⟩,⟨Z814,(R Z2089 u33 33),Z3641,Z814⟩,⟨(R u32 (R u23 Z1190 23) 32),Z2285,Z3896,(R u32 (R u23 Z1190 23) 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1260 u17 17),(R (R Z2378 u112 112) u126 126),Z3936⟩,⟨(R u65 Z450 65),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z4163⟩,⟨Z647,(R u34 Z1910 34),Z3325,Z647⟩,⟨(R (R Z966 u81 81) u87 87),(R u98 Z2151 98),Z3756,(R (R Z966 u81 81) u87 87)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1332 82),(R (R u48 Z2459 48) u64 64),Z3971⟩,⟨Z529,Z1781,(R (R Z2881 u55 55) u64 64),Z529⟩,⟨Z710,(R (R Z2005 u111 111) u119 119),Z3489,Z710⟩,⟨(R u23 Z1037 23),Z2198,Z3817,(R u23 Z1037 23)⟩⟩,⟨⟨Z287,(R u32 (R u28 Z1411 28) 32),Z2623,Z4053⟩,⟨Z556,(R u98 Z1828 98),Z2947,Z556⟩,⟨(R u48 Z781 48),Z2044,Z3579,(R u48 Z781 48)⟩,⟨(R u82 Z1113 82),(R u48 Z2242 48),Z3861,(R u82 Z1113 82)⟩⟩,⟨⟨Z395,(R u95 Z1487 95),Z2682,Z4120⟩,⟨(R Z615 u92 92),Z1880,Z3071,(R Z615 u92 92)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2096,Z3651,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1199 32),(R Z2302 u61 61),Z3906,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1277,(R u63 (R u48 Z2388 48) 63),Z3944⟩,⟨Z497,(R u98 Z1739 98),Z2757,Z497⟩,⟨Z652,(R u98 Z1936 98),Z3335,Z652⟩,⟨(R u28 (R u18 Z981 18) 28),(R u98 Z2158 98),Z3763,(R u28 (R u18 Z981 18) 28)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u28 Z1343 28),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3978⟩,⟨Z536,Z1792,(R (R Z2906 u119 119) u128 128),Z536⟩,⟨Z723,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3496,Z723⟩,⟨Z1057,(R (R Z2219 u111 111) u123 123),Z3830,Z1057⟩⟩,⟨⟨(R u23 (R u7 Z306 7) 23),Z1452,(R (R Z2646 u119 119) u123 123),Z4060⟩,⟨Z560,(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),Z560⟩,⟨(R u48 Z790 48),(R Z2059 u112 112),Z3602,(R u48 Z790 48)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z2258,Z3880,(R u23 (R u7 Z1132 7) 23)⟩⟩,⟨⟨(R Z402 u71 71),(R u32 Z1502 32),(R Z2696 u114 114),Z4128⟩,⟨Z621,Z1887,Z3111,Z621⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2106,Z3680,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1227,(R Z2324 u111 111),Z3914,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1286 u81 81),(R u63 Z2396 63),Z3956⟩,⟨Z512,Z1763,Z2783,Z512⟩,⟨Z659,(R u98 Z1943 98),Z3384,Z659⟩,⟨(R u82 Z1000 82),Z2166,Z3787,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u95 Z1384 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4038⟩,⟨Z543,(R u34 Z1800 34),(R Z2911 u128 128),Z543⟩,⟨(R u7 Z735 7),(R u48 Z2020 48),Z3517,(R u7 Z735 7)⟩,⟨(R (R Z1070 u81 81) u87 87),(R u48 Z2224 48),Z3837,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1468 u31 31),Z2654,Z4103⟩,⟨Z565,Z1852,Z2968,Z565⟩,⟨(R u48 (R u32 Z797 32) 48),Z2077,Z3620,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z2270 u112 112),Z3884,(R u32 (R u23 Z1184 23) 32)⟩⟩,⟨⟨(R u1 Z420 1),Z1534,(R (R Z2722 u55 55) u61 61),Z4153⟩,⟨Z631,Z1894,(R (R Z3121 u92 92) u123 123),Z631⟩,⟨(R u23 Z934 23),(R Z2115 u97 97),Z3716,(R u23 Z934 23)⟩,⟨Z1236,Z2329,Z3919,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
