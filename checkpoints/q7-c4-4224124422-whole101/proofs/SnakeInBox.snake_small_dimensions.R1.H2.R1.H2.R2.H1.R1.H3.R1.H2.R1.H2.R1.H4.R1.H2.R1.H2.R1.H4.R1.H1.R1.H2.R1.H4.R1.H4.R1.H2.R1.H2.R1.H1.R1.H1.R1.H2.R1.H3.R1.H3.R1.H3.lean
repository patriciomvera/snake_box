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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369683030) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 837764100167843978) (lf 120410819158163) (lf 3350935)) (node (lf 792721505079361672) (lf 16443154611) (lf 977398781112287384) (lf 3260753)) (node (lf 88520954929301) (lf 47834058006599) (lf 860261) (lf 3473791)) (node (lf 270365) (lf 6241755211) (lf 1080994217999302828) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 16241279077) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 5973385237) (lf 3522847)) (node (lf 12013723795) (lf 991287) (lf 120410617757850) (lf 3440993)) (node (lf 10404368996933625331722) (lf 127008023044231) (lf 127008761233574) (lf 128652524994576)) (node (lf 1466531) (lf 8707854109071898132620) (lf 1666395641519685682) (lf 16107044899))) (node (node (lf 5033517067) (lf 7583703085) (lf 12617996333166656897094) (lf 3309875)) (node (lf 30238650343447) (lf 4094009373) (lf 121510666338460) (lf 3391851)) (node (lf 8043618172539877081226) (lf 14564335817) (lf 136905372803273) (lf 126454038577176)) (node (lf 6912548903) (lf 62127843434569) (lf 136905641320661) (lf 133053121708086))) (node (node (lf 139271) (lf 133602810945683) (lf 5973401673) (lf 3227973)) (node (lf 118207768879239) (lf 581699) (lf 6241787937) (lf 3309941)) (node (lf 1302559) (lf 120410416455883) (lf 129758144512202) (lf 136349911810076)) (node (lf 401449) (lf 132505178546321) (lf 16712007896) (lf 15435874371)))) (node (node (node (node (lf 1204363) (lf 133055269191766) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 133605092909203) (lf 3547567)) (node (lf 936845490254913672) (lf 1098981675319574676) (lf 1794139) (lf 3359063)) (node (lf 720660063086346376) (lf 47834057990151) (lf 1908965) (lf 85771570872336)) (node (lf 88521357631633) (lf 5436448781) (lf 1657386792527724592) (lf 1335363))) (node (node (node (lf 84122371432583) (lf 128658296356966) (lf 84122371432583) (lf 84122371432583)) (lf 401451) (lf 16443416787) (lf 3326245)) (node (lf 14161436819) (lf 991285) (lf 761947) (lf 3539297)) (node (lf 120407194837147) (lf 1035945575462789254) (lf 62129454243881) (lf 85772107743256)) (node (lf 1384611) (lf 5302214727) (lf 134706483585203) (lf 16643981347))) (node (node (lf 13624369291) (lf 97318323159184) (lf 119311441748167) (lf 3473719)) (node (lf 47830836371475) (lf 103916399665309) (lf 778327) (lf 3244397)) (node (lf 121506840682651) (lf 14564270217) (lf 8855486620552901755048) (lf 136349643374616)) (node (lf 88859811120682653817520134) (lf 7583965261) (lf 1103514964915290292) (lf 14362820694))) (node (node (lf 647185) (lf 6863008549520194945170) (lf 8120901717) (lf 3162439)) (node (lf 100615985488007) (lf 630857) (lf 1585318752055590944) (lf 3424633)) (node (lf 10551960966121102983190) (lf 120410282221707) (lf 1941613) (lf 12483543070)) (node (lf 15637749927) (lf 63227757764691) (lf 208914994790492) (lf 16643981379)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 1089988771796639890) (lf 3326235)) (node (lf 3422740499) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3211609)) (node (lf 972865490711134344) (lf 127007486189767) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 88521290481808) (lf 15906480331) (lf 132506990739632) (lf 14362632278))) (node (node (node (lf 110511187435657) (lf 131957099724906) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 14564368533) (lf 3244331)) (node (lf 99516339626131) (lf 12685107379) (lf 761941) (lf 3424615)) (node (lf 120407060603019) (lf 7047028807) (lf 108807456308923179341512744) (lf 100065759117336)) (node (lf 1482921) (lf 114363102478534) (lf 134156727763122) (lf 113261912113206))) (node (node (lf 112709673787531) (lf 1466419) (lf 118761685926086) (lf 3375425)) (node (lf 47832447049751) (lf 1532063) (lf 6376087631) (lf 3408241)) (node (lf 121506572181645) (lf 50033081294923) (lf 59930565173323) (lf 12483526684)) (node (lf 127005875298439) (lf 7583965201) (lf 8121131097) (lf 15436562534))) (node (node (lf 253959) (lf 434227) (lf 136903762043093) (lf 3162443)) (node (lf 6715326495144419672198) (lf 1679561) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 87971601793174) (lf 129206509461643) (lf 7584194637) (lf 119857371365406)) (node (lf 1400875) (lf 63227757748243) (lf 3129438) (lf 15369617486)))) (node (node (node (node (lf 4764917767) (lf 136354072559706) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 5973385299) (lf 3408159)) (node (lf 5570453523) (lf 450613) (lf 120960977617098) (lf 3490139)) (node (lf 50029859676187) (lf 127007083520135) (lf 128108608643271) (lf 117657408552976)) (node (lf 417827) (lf 14027432077) (lf 1990771) (lf 1876131))) (node (node (node (lf 221195) (lf 136355548954736) (lf 221195) (lf 221195)) (lf 401425) (lf 9003002018649834406036) (lf 3457327)) (node (lf 954862087250813074) (lf 12550758555) (lf 761885) (lf 3178857)) (node (lf 120409073901723) (lf 14027399367) (lf 132506789404873) (lf 117657945423896)) (node (lf 1876149) (lf 13893189830) (lf 7852679253) (lf 15369420854))) (node (node (lf 95118293082253) (lf 11289920812058490978322) (lf 118211594469526) (lf 3522881)) (node (lf 118207768879251) (lf 499745) (lf 6375989279) (lf 3539313)) (node (lf 8117414157133615939732) (lf 58829979607051) (lf 1630362445917274154) (lf 126454307012636)) (node (lf 1035927981061849222) (lf 132505178595529) (lf 136905574121688) (lf 16644522104))) (node (node (lf 9961593097067841011718) (lf 958517) (lf 136903762043033) (lf 3457359)) (node (lf 7896026205551489900678) (lf 1876173) (lf 1053968771944571042) (lf 3359103)) (node (lf 2214846489) (lf 1053955576194228362) (lf 132507057873069) (lf 128653464518686)) (node (lf 102815948431499) (lf 120410953392339) (lf 3227907) (lf 133054732320846))))) (node (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 1053936882281627786) (lf 133604958691475) (lf 3449251)) (node (lf 936836693155217544) (lf 12685058197) (lf 1117012018962530456) (lf 3162451)) (node (lf 84122774184073) (lf 56630151028807) (lf 893029) (lf 3506559)) (node (lf 2214797329) (lf 7315497035) (lf 1974385) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 16242221170) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 7852499029) (lf 3178789)) (node (lf 14161207443) (lf 8120623145) (lf 1810525) (lf 3473761)) (node (lf 87421711769747) (lf 1035945575865450695) (lf 1908841) (lf 131951059927056)) (node (lf 1859747) (lf 1695823) (lf 1666395090623021106) (lf 16107462768))) (node (node (lf 11476770955) (lf 7583703081) (lf 12617996333166656897046) (lf 3326259)) (node (lf 47830836387863) (lf 499757) (lf 121510666272924) (lf 3441003)) (node (lf 1286173) (lf 15638077641) (lf 136905372803241) (lf 128653061865496)) (node (lf 3691307015) (lf 7583965263) (lf 136905641320629) (lf 136351656640566))) (node (node (lf 5301739527) (lf 133603213631667) (lf 8120901719) (lf 3260741)) (node (lf 118209782161559) (lf 614467) (lf 5973352481) (lf 3342709)) (node (lf 2214846491) (lf 129206509478091) (lf 129758144512170) (lf 10603487262)) (node (lf 860201) (lf 941365585509941392) (lf 7852630109) (lf 15704342595)))) (node (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (lf 4094042157) (lf 133605361344659) (lf 3383707)) (node (lf 7674638256168252833928) (lf 1499191) (lf 51133398278171) (lf 3424599)) (node (lf 7969714099905612644488) (lf 98530627489893313900199942) (lf 1941733) (lf 86871082516496)) (node (lf 88521223381137) (lf 7315628109) (lf 1657386792259289136) (lf 13825064995))) (node (node (node (lf 92919001325703) (lf 131956831289446) (lf 92919001325703) (lf 92919001325703)) (lf 401447) (lf 14295916693) (lf 3162407)) (node (lf 7748434236364146507923) (lf 335897) (lf 6241869853) (lf 3309923)) (node (lf 102814874558611) (lf 1646665) (lf 66527500755017) (lf 86871619387416)) (node (lf 1417379) (lf 12322848423588720623686) (lf 133605898215603) (lf 16644333688))) (node (node (lf 13624500363) (lf 131953275011240) (lf 119311441748119) (lf 3506487)) (node (lf 47832446984211) (lf 103916399599773) (lf 778319) (lf 3309933)) (node (lf 86322065875085) (lf 15638012041) (lf 9150634525732254580904) (lf 86871887822876)) (node (lf 100616656707719) (lf 5436448785) (lf 1117027413064843444) (lf 14631256154))) (node (node (lf 253963) (lf 8929043885775664726162) (lf 8120901705) (lf 3211591)) (node (lf 118208171532423) (lf 696393) (lf 1585318751787155488) (lf 3449251)) (node (lf 10805829787) (lf 129206375243915) (lf 7584194667) (lf 10603749406)) (node (lf 11879653513) (lf 63228026200147) (lf 208914994790460) (lf 117661569302606)))) (node (node (node (node (lf 188423) (lf 128657491050586) (lf 188423) (lf 188423)) (lf 7315234829) (lf 1089990970819895442) (lf 3391773)) (node (lf 5570224147) (lf 12282388631) (lf 12765570287405265141786) (lf 3359067)) (node (lf 972865490711117960) (lf 113812943986823) (lf 1612345848116297766) (lf 12483428368)) (node (lf 1335331) (lf 13758980237) (lf 132506990543024) (lf 14630469667))) (node (node (node (lf 110512261177481) (lf 133056611369066) (lf 110512261177481) (lf 110512261177481)) (lf 401453) (lf 16443482325) (lf 3309867)) (node (lf 99516339658901) (lf 12685107371) (lf 6241820701) (lf 3457383)) (node (lf 120409073885339) (lf 5973352521) (lf 108807751456828358694338600) (lf 12483493912)) (node (lf 1876137) (lf 114363102478534) (lf 133605831098546) (lf 117659958689846))) (node (node (lf 95118293049483) (lf 63225610018867) (lf 972895731106496662) (lf 3408193)) (node (lf 47832446984199) (lf 1499295) (lf 6376087583) (lf 3457393)) (node (lf 121508719730837) (lf 58829979623499) (lf 59930565173291) (lf 113260167282716)) (node (lf 819747502366670982) (lf 101553901283135817486237712) (lf 8121032793) (lf 15704997994))) (node (node (lf 5301854215) (lf 4094074931) (lf 119311441764505) (lf 3244363)) (node (lf 7895918115861830975622) (lf 1745097) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 1318945) (lf 129207314768011) (lf 7584194605) (lf 10604027934)) (node (lf 7181017131) (lf 102157552558725185994768402) (lf 3162371) (lf 126457662455886)))) (node (node (node (node (lf 10134560903) (lf 15435874405) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 6241820755) (lf 3440927)) (node (lf 10403094675) (lf 8120623157) (lf 990912328639266970) (lf 3318163)) (node (lf 50029859659795) (lf 127008023109831) (lf 127558852821190) (lf 119856431841296)) (node (lf 811043) (lf 15906611405) (lf 63228563054643) (lf 15435874339))) (node (node (node (lf 352267) (lf 136355683172466) (lf 352267) (lf 352267)) (lf 925745) (lf 1761367) (lf 3522863)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 121510733455517) (lf 3309929)) (node (lf 120409073868947) (lf 14564270279) (lf 132506789404841) (lf 119856968712216)) (node (lf 1026919682631073954) (lf 1712209) (lf 8121131093) (lf 126456051843126))) (node (node (lf 112710479126669) (lf 133602945179827) (lf 1777753) (lf 3547567)) (node (lf 87421443301511) (lf 4094042145) (lf 6376071249) (lf 3359091)) (node (lf 8117414157133615939724) (lf 99739700883462732043010058) (lf 1630361895557480490) (lf 128653330300956)) (node (lf 1384489) (lf 114912858284177) (lf 16712106216) (lf 13825065027))) (node (node (lf 1187857) (lf 7852236853) (lf 136903762026649) (lf 3490127)) (node (lf 7896026205551422750854) (lf 1876181) (lf 1089997568963535010) (lf 3383707)) (node (lf 2214846481) (lf 1053962173263995018) (lf 130307900154029) (lf 131951999451166)) (node (lf 129205167038635) (lf 133605092925651) (lf 3260675) (lf 136353267253326))))) (node (node (node (node (node (lf 1204359) (lf 128657222615126) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 133605361377491) (lf 3482023)) (node (lf 936845489248239752) (lf 16443220149) (lf 1117012018962432152) (lf 3277139)) (node (lf 119307817394325) (lf 56630687899719) (lf 958565) (lf 3539327)) (node (lf 270361) (lf 6241787981) (lf 1657386792527921232) (lf 1523747))) (node (node (node (lf 13356032135) (lf 16643981413) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 14564368595) (lf 3227941)) (node (lf 12013756563) (lf 8120623129) (lf 6241869909) (lf 3490145)) (node (lf 87421711769739) (lf 963883583378350214) (lf 66528037642343) (lf 133050571571216)) (node (lf 368681) (lf 44535523139655) (lf 134706483716307) (lf 16241279011))) (node (node (lf 13624254603) (lf 132503030833297) (lf 12617996333166656798742) (lf 3408183)) (node (lf 47832447000599) (lf 499741) (lf 121510263619740) (lf 3457387)) (node (lf 85837127663781805736280084) (lf 14027399305) (lf 132506789159081) (lf 131951596797976)) (node (lf 6912663591) (lf 5436465169) (lf 134706483601589) (lf 1523779))) (node (node (lf 253969) (lf 133602945163411) (lf 5973401625) (lf 3293509)) (node (lf 118208171532435) (lf 680003) (lf 1585318752055656528) (lf 3252619)) (node (lf 2214846487) (lf 113813212455051) (lf 129758144315562) (lf 10940039198)) (node (lf 11879653543) (lf 1728595) (lf 7852630077) (lf 16107044931)))) (node (node (node (node (lf 1335443) (lf 14630559834) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 1089990970954121427) (lf 3211535)) (node (lf 1204243) (lf 3691405351) (lf 12765570287955625001034) (lf 3490135)) (node (lf 972865490711134356) (lf 98531217785703672605851654) (lf 2007269) (lf 9663963152)) (node (lf 88521290514584) (lf 14027432139) (lf 132506789224625) (lf 13825761358))) (node (node (node (lf 110511187370119) (lf 133056342933606) (lf 110511187370119) (lf 110511187370119)) (lf 352295) (lf 14832836821) (lf 3309863)) (node (lf 86321931657363) (lf 991273) (lf 6241869901) (lf 3342691)) (node (lf 120407060603027) (lf 5436416071) (lf 66528037642313) (lf 10200834072)) (node (lf 1482915) (lf 114912858300615) (lf 134156727894226) (lf 12483739702))) (node (node (lf 909820593553113227) (lf 131953275011216) (lf 119311441649815) (lf 3522871)) (node (lf 30238650327047) (lf 103916332548268) (lf 778271) (lf 3285391)) (node (lf 121506572230797) (lf 8560262142083443769480) (lf 9150666052578913616040) (lf 10940022812)) (node (lf 127005875314855) (lf 7583965257) (lf 2039929) (lf 1523813))) (node (node (lf 5301854219) (lf 8929061900174174208146) (lf 8120901657) (lf 3293511)) (node (lf 118209782210711) (lf 696397) (lf 1859683) (lf 3187075)) (node (lf 10805829783) (lf 129207314800843) (lf 7315742797) (lf 113260301500446)) (node (lf 15637815465) (lf 63228026216531) (lf 208914994659388) (lf 119860592590926)))) (node (node (node (node (lf 319495) (lf 131956025983066) (lf 319495) (lf 319495)) (lf 11879686315) (lf 1089990970954113170) (lf 3490077)) (node (lf 3422773267) (lf 12282290327) (lf 121510733373595) (lf 3391835)) (node (lf 1269787) (lf 127008023060679) (lf 1612345848116068390) (lf 9664225296)) (node (lf 319523) (lf 14832771277) (lf 132506722107568) (lf 14631067738))) (node (node (node (lf 900812294652502150) (lf 136355146301546) (lf 900812294652502150) (lf 900812294652502150)) (lf 401449) (lf 14832803989) (lf 3326251)) (node (lf 117108525703317) (lf 12550824107) (lf 761933) (lf 3506535)) (node (lf 120407194820755) (lf 7047094345) (lf 108807751488355205353373736) (lf 10201096216)) (node (lf 1482925) (lf 13960339658) (lf 2007157) (lf 119858981978166))) (node (node (lf 112710479093899) (lf 63225610002451) (lf 118761685926038) (lf 3473729)) (node (lf 87421443301523) (lf 12483739806) (lf 6376054863) (lf 3482023)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 1630362445917470794) (lf 117658213859356)) (node (lf 1035927981128999074) (lf 132505178595533) (lf 1693419988130267224) (lf 16107651184))) (node (node (lf 647175) (lf 499765) (lf 136903762043081) (lf 3342667)) (node (lf 7896026205551489900690) (lf 1876169) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 2214846493) (lf 1053962173398221003) (lf 110016382146554406048989228) (lf 15369224222)) (node (lf 7181000715) (lf 102158438002440724053245970) (lf 3187075) (lf 128656685744206)))) (node (node (node (node (lf 11208302727) (lf 15436914790) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 6241853525) (lf 3473695)) (node (lf 14161191059) (lf 450601) (lf 120960977617050) (lf 3375457)) (node (lf 50029859659787) (lf 118211393151111) (lf 127558852821158) (lf 9664503824)) (node (lf 1368227) (lf 14832738445) (lf 1666395641519816786) (lf 15436374118))) (node (node (lf 614411) (lf 7583703057) (lf 48934106587207) (lf 3162419)) (node (lf 1237015) (lf 1548349) (lf 121510733389981) (lf 3342697)) (node (lf 120409073868939) (lf 15638012103) (lf 136904835915977) (lf 10201374744)) (node (lf 1368103) (lf 5436465229) (lf 8121131061) (lf 128655075131446))) (node (node (lf 112711552966797) (lf 102816485367955) (lf 5973401685) (lf 3178821)) (node (lf 118208171548823) (lf 401441) (lf 6241853521) (lf 3391859)) (node (lf 8117414155484147122316) (lf 99740291179273090748661770) (lf 130307900334283) (lf 131951865233436)) (node (lf 335911) (lf 132505178595473) (lf 16712106200) (lf 14362001475))) (node (node (lf 114910844559501) (lf 12685058227) (lf 136903761928345) (lf 3178833)) (node (lf 1253401) (lf 125358554317000) (lf 1089999767986790562) (lf 3408255)) (node (lf 270367) (lf 1679437) (lf 132507057627309) (lf 133051511095326)) (node (lf 129204227498123) (lf 118211795902611) (lf 3293443) (lf 119861129461846))))) (node (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 120410953375891) (lf 3514795)) (node (lf 936845490254913676) (lf 16443154581) (lf 1117012018828214424) (lf 3342675)) (node (lf 119307817394313) (lf 56630687948871) (lf 1876195) (lf 83572547584016)) (node (lf 270353) (lf 7315529805) (lf 1657386792527921200) (lf 1523875))) (node (node (node (lf 891803995751907463) (lf 16644874360) (lf 891803995751907463) (lf 891803995751907463)) (lf 8707709976289488486540) (lf 14832804051) (lf 3309861)) (node (lf 14161240211) (lf 434201) (lf 6241869901) (lf 3514795)) (node (lf 102815008792731) (lf 1035941177416278150) (lf 62129454243913) (lf 136349106503696)) (node (lf 10773348927599370633250) (lf 5436465223) (lf 134706483716275) (lf 16241680498))) (node (node (lf 11476885643) (lf 132503030800529) (lf 12617996332616565440534) (lf 3424567)) (node (lf 30238650327059) (lf 4094009373) (lf 778331) (lf 3506539)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 136904835670185) (lf 133051108442136)) (node (lf 6912532487) (lf 62127843434513) (lf 136905641074869) (lf 13825949774))) (node (node (lf 5301854225) (lf 133603213598867) (lf 66526426882121) (lf 3342661)) (node (lf 118209782145171) (lf 811075) (lf 1585318752055656480) (lf 3375481)) (node (lf 2080595991) (lf 129207314784459) (lf 129207784521898) (lf 100066161770526)) (node (lf 11342766217) (lf 50033618231379) (lf 7315628093) (lf 16241279043)))) (node (node (node (node (lf 89070240874630) (lf 15369715802) (lf 89070240874630) (lf 89070240874630)) (lf 7315267629) (lf 981902380739747986) (lf 3244315)) (node (lf 1812127763) (lf 3691307031) (lf 12765570287955625000986) (lf 3178841)) (node (lf 972861642219094152) (lf 118211393167559) (lf 1892455) (lf 10939924496)) (node (lf 88521290514576) (lf 14832738507) (lf 132506990739664) (lf 14362001443))) (node (node (node (lf 92919001391241) (lf 136354877866086) (lf 92919001391241) (lf 92919001391241)) (lf 166029477363750) (lf 16443449557) (lf 3162411)) (node (lf 117108257235091) (lf 991257) (lf 6241869853) (lf 3359079)) (node (lf 102814874558603) (lf 5973286983) (lf 66528037642281) (lf 10939990040)) (node (lf 1417385) (lf 114363102478534) (lf 134156727894194) (lf 12214362166))) (node (node (lf 86321394720907) (lf 131953274978448) (lf 118211661586583) (lf 3350935)) (node (lf 47830836371463) (lf 1532087) (lf 6376087639) (lf 3375473)) (node (lf 121506840682645) (lf 1663051) (lf 1925227) (lf 100066027552796)) (node (lf 127004935774343) (lf 5436416017) (lf 66528306077785) (lf 1876154))) (node (node (lf 647179) (lf 1482805) (lf 103972048106303450790821912) (lf 3342663)) (node (lf 118209782145159) (lf 11953940565911115726914) (lf 63229100089443) (lf 3219847)) (node (lf 10671579287) (lf 120410416439435) (lf 7315742765) (lf 117658348077086)) (node (lf 15637749897) (lf 50033618214931) (lf 208914457788476) (lf 13825253454)))) (node (node (node (node (lf 581639) (lf 133055537627226) (lf 581639) (lf 581639)) (lf 12684992683) (lf 1744981) (lf 3359007)) (node (lf 5570256915) (lf 100617260679318) (lf 120410684874907) (lf 3473755)) (node (lf 17044376608787) (lf 118210990497927) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 352291) (lf 15906513101) (lf 1085497268139327664) (lf 1335397))) (node (node (node (lf 1138699) (lf 133057014022256) (lf 1138699) (lf 1138699)) (lf 7583703081) (lf 16443416725) (lf 3440943)) (node (lf 117110136316053) (lf 12550824091) (lf 6241755165) (lf 3539303)) (node (lf 120407194820747) (lf 7047159881) (lf 136905372803303) (lf 113259898847256)) (node (lf 1876141) (lf 13960339654) (lf 8121131123) (lf 12214640694))) (node (node (lf 112711552835723) (lf 11289650596080848748562) (lf 118761685827734) (lf 3506497)) (node (lf 100615582834835) (lf 499761) (lf 6376054815) (lf 3506545)) (node (lf 8117288054694580748428) (lf 50033081278475) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 1035920284480454790) (lf 114912858316945) (lf 136905641238745) (lf 16241868914))) (node (node (lf 647199) (lf 434197) (lf 119311441666201) (lf 3359055)) (node (lf 7896026202252887867526) (lf 1745101) (lf 133606435250403) (lf 3539325)) (node (lf 2214846493) (lf 981897982156300426) (lf 132507057873101) (lf 126454441230366)) (node (lf 10994736873683535806474) (lf 102158438020455122562727954) (lf 3195139) (lf 131955220676686)))) (node (node (node (node (lf 13355786375) (lf 16107044965) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 7852466261) (lf 3490079)) (node (lf 10403111059) (lf 450585) (lf 120960977551514) (lf 3408225)) (node (lf 10404098780955983101962) (lf 127007486173319) (lf 127558852591782) (lf 126453501706256)) (node (lf 1400995) (lf 15906480269) (lf 1666395641519816754) (lf 15704342563))) (node (node (lf 5033385995) (lf 3288702993) (lf 48934106587159) (lf 3277107)) (node (lf 30238247673875) (lf 499765) (lf 121510666338508) (lf 3359083)) (node (lf 6862900449933387776138) (lf 13490512009) (lf 136904835915945) (lf 15369175064)) (node (lf 3691323431) (lf 5436465225) (lf 112434528969722038816768052) (lf 131953610063926))) (node (node (lf 918828891648401546) (lf 133603213615283) (lf 66526426882133) (lf 3195205)) (node (lf 100615582834823) (lf 175925887369248) (lf 6241853473) (lf 3424627)) (node (lf 8117414157133615890572) (lf 99740291233316286277107722) (lf 130307900137643) (lf 133051376877596)) (node (lf 7046766631) (lf 132505178579089) (lf 136905574121688) (lf 14630469699))) (node (node (lf 114910844690577) (lf 12148170901) (lf 1117012018962530504) (lf 3244369)) (node (lf 5972893719) (lf 1630279) (lf 827491) (lf 3441023)) (node (lf 2214830097) (lf 5436448843) (lf 1067481769849749676) (lf 136350046027806)) (node (lf 129205167022219) (lf 133605361361107) (lf 3326211) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeaa41ec40508a1 0x21061e1883f8996 0x210e17082e70a21 0x21160ca819b0a25) (w 0xed2423c34105f9 0xce41da48498776 0x19438f484b8772 0x213e37d86ae909b)) (q (w 0x1bec30b48518ca2 0x18da429c6510c2f 0x145c11786b10dd6 0x18de41787c3038a) (w 0xed242ac6fb0ca1 0x182432c485787ae 0x1ba637586e88cb3 0xeda42cc4f70a35))) (q (q (w 0x11dc17e485b8686 0x217e37586a090bb 0x21860be84cd09d5 0x1a72431c5250ba9) (w 0x1be42f848658c2e 0x1bec37c48678c16 0x17c4435c69d10d3 0x1b9a437c4eb10db)) (q (w 0x14944318511109e 0x199434d862690e3 0x21d61778873834e 0x145c359c6050d65) (w 0x20e411d863690ef 0x17c443486e68c6f 0xdb424c486990c6 0x21ee22783b890f3)))) (q (q (q (w 0xee243ec1e90a99 0xe34423487f863a 0xeda441c3b71103 0x1bec3674885871a) (w 0xf5c1ed82fc910f 0x222e1b282fc9113 0x8ba446c6090c41 0x16942b0488f838a)) (q (w 0x224e1dd83b69123 0x1c1244ac7030be1 0x188631085f10c12 0xeba44bc2ff076d) (w 0x38422b48999112 0x131c26487fc9137 0x220e44183b8913b 0x1dc244fc36f0771))) (q (q (w 0x162a450c4c7099a 0x99c00748a38ba6 0x1bb431e48a58342 0x8dc29785868c7b) (w 0xce41a08456846f 0x161444386ae914f 0xc9c1ea82fc8d5f 0x11e42f048878672)) (q (w 0x1bcc37a869e9153 0x22b63c8800e9157 0x195c457c6a70d49 0x19e636a86788caf) (w 0x191a33dc6a70cf5 0x219427446038c06 0x1bcc37a86528c8f 0x22ce26787709163))))) (q (q (q (q (w 0x22d60968131001d 0x1a7445bc6fb0d25 0x1e1c45a87ca9173 0x1e563ca800e916b) (w 0x22d4099812b025e 0x1e1e3c3800e916b 0xeba45dc123024a 0x1bfc2f848bd8636)) (q (w 0x2176239885c8dff 0x18e245fc65705bd 0x135c3f546398c0a 0x13543b748c18eda) (w 0x3a26cc8c109b2 0x131c40747998f32 0x192e303864a9183 0x186c461c6eb0d15))) (q (q (w 0x1a22462c4450c37 0x1e0c00746898df6 0x1826304863a8f07 0x18ee3d982a11015) (w 0x231e3d984630f85 0x1bca464c6890d39 0x181c30f48cb8dea 0x20043c881ba8c0f)) (q (w 0x1e4632e82ee8c3f 0x18060d386010c51 0x9de177827710e5 0x1f22314c0a30939) (w 0x101c22a48738992 0x233e27b8562919b 0x1a7433bc6fb0ced 0x1a5637a869491a3)))) (q (q (q (w 0x200a469c30f076d 0x2ea46ac8070a6e 0x54e141843502a6 0x1dba46bc36b0099) (w 0x134c3fe48b39166 0x1262459c8b309ae 0xfb440848d986de 0xb7c42a86f891b7)) (q (w 0x215616286f98be2 0x1dba3c6c78d001d 0x1dda46ec4c9099a 0x13bc3bc48df899a) (w 0x238e266877d11c3 0x1d92472c4cd0ee9 0x14342d648e7899a 0xff422a48e98a0e))) (q (q (w 0x75a476c47311d7 0x7a42ca41d7833a 0x1a9c38148ef83ca 0x142428685da8e07) (w 0xd041a3859491e3 0x23d630286d291e7 0x85e10b82230ac9 0x23de28583970b01)) (q (w 0x1b9c35fc6fb0d7d 0x23ee18f83b691f3 0x20236fc6eb0dbd 0x1bec36d48fd8086) (w 0x1bee18e83b68db7 0x23fe3da81c51021 0x15fa36dc6db0d9d 0x1bb42f949018a16)))))) (q (q (q (q (q (w 0x69c00086231207 0x241e0f981f5120b 0x1b72484c5b70efd 0xa8441a46dd8dea) (w 0x17d42f980009217 0x17d619c83288be7 0xeda486c8cb0da1 0x16dc2d0490f8046)) (q (w 0xee42fa83b49223 0xa7c15087488beb 0x7560ce81d49227 0x1fea48ac4cb0f61) (w 0x132c3f649178996 0xf6417e4919898e 0x247614f87389237 0x13ea48fc1c50a2d))) (q (q (w 0xee227dc1a30a0e 0x1242b3492186e2 0xdb41dc4923808e 0x249e26487ea924b) (w 0x1db2302c6050ca9 0xdb432ac4cb099a 0x181436949299142 0x24ae266872a8c0b)) (q (w 0x249a496c4cd0ecd 0x101c25049278996 0x239c007492f8276 0x217406c845291cf) (w 0x24c609d849c88a7 0x1b12499c4cd0ef1 0x1bd436049358daa 0x24de21484108d83)))) (q (q (q (w 0x1a0a49cc3d9076d 0x24ee32e86838dda 0x1282338c6ed0ce1 0x8e4391493d86da) (w 0x15ac2f7493f8476 0x250e18784569283 0x16224a2c4050941 0x1bac35849478ad6)) (q (w 0x1bae18d83b88d63 0x11544a4c42d05f9 0xeba4a5c395114e 0x7b42a5494d861e) (w 0x11624a7c58f0b26 0x10b424e4951863a 0x109c17e495385fa 0x93c0d7824c92ab))) (q (q (w 0xe544aa894a849b 0xec2127c30f093e 0x1241da495786c2 0x256e29185e092b3) (w 0x17ba397c72f001d 0x1972305c60b0de2 0x197617780011206 0x12620d4c1a9001d)) (q (w 0x141c27c4903884a 0x6cc01982fc89f3 0x257619d83248067 0x130a45fc8bf09cd) (w 0xee2260c4c105ee 0x1a9c36b44c38092 0x2586202845492bf 0x16b24b1c85d1135))))) (q (q (q (q (w 0xffc24e89658866 0x25a61b683ae92cf 0x25ae22c833b08a9 0x2124b6c0650e21) (w 0x12724b7c395073a 0x16ca4b8c4a1071e 0x21b4273497384c6 0x25de34a86fc92eb)) (q (w 0x12a44bcc5f1091a 0xd5c32e497b898e 0xce428f497d86a2 0x13dc2d6497f8686) (w 0x126402483789303 0xe6c2bf4983893a 0x123430586928aff 0x1a4e2b585548c17))) (q (q (w 0x261600f833f0069 0x13aa4c3c5370b29 0x19724c4c4451192 0x17c21f3c3ef07ce) (w 0x262e36a87018e02 0x16542c7821f0afd 0x1b1436a86968aff 0x1b161aa855b091a)) (q (w 0x124236ac31b08b1 0xd3c1da498d8952 0x17fc3278674931f 0x1a924c8c00106ba) (w 0xf342c246a592be 0x23441d5495f8a4e 0x192c34648d189d6 0x1a2c42f84e68c97)))) (q (q (q (w 0x217e1e185848d17 0x231606888c502d1 0x13aa4c9c53b0a39 0x1c0c3464995877e) (w 0x265e22287038be2 0x25d24ccc6fd0be1 0x12a44ba499b8972 0x1bcc37a86fc933b)) (q (w 0x1bf62f486f38be2 0x17aa333c66705dd 0x73c4c9499f8de2 0x5a24c9c1bb0b02) (w 0x22c42f746218c42 0x1abe35785109343 0x265a346c6a70d19 0x7fc452499781a2))) (q (q (w 0x193632d864c9347 0x196e228802308a9 0xbfc4d2c3bb075d 0x26a643684e4934f) (w 0x26ae32d832708a1 0x1b4a4d6c3c30b11 0x262e2c286d39316 0x11024d7c0d102d1)) (q (w 0x230c22149b18e06 0x14fc2f049b38d42 0x14fc0e6851c936b 0x170c12d85ae936f) (w 0x198633082ee9373 0xc924d4c3c31351 0x146c4ddc51d004a 0x26fe18f8520937b))))))) (q (q (q (q (q (q (w 0x21f628d887d0a41 0xed24e0c5370bb1 0xeec4c749c386e2 0xece17f83b2931f) (w 0x1262332c66505dd 0x134c2f849c586ce 0x272627685ac938f 0x16b42d982810b95)) (q (w 0xd8c1ea83b49397 0x145c0ef8534939b 0x273417e41df8a22 0x24ee49d82ee939f) (w 0x1a624e8c47b0bb9 0x4f425046998d4e 0x2756291851093a7 0xdda4ebc0b50871))) (q (q (w 0x27662b185610096 0x12a44e3886b09d1 0x17c44bb848e90d7 0x271e18d845092ef) (w 0x13e24edc5370b1d 0x68413644f98346 0x74e0ce81d284db 0x17220ecc19d03b1)) (q (w 0x68c27e45c98a1a 0x9ae0d0826a89fb 0x80a100c19f0401 0x6841344203833e) (w 0x172e28685ca84d3 0x15322a4c5090a91 0x142c2c0454d8a12 0x152e284854a8b03)))) (q (q (q (w 0xd7a298c5010a61 0xb8c1ae435f85c6 0xd6e171835a86bb 0x14ca0fbc19703ed) (w 0x140429a45338a02 0x16fe28285be8a6b 0x95a12cc19904b1 0x140c2ba42578332)) (q (w 0xfde17283f68aeb 0xfd21f9c2e507e5 0x6540e443f585ca 0xc36170830c8393) (w 0x13ca185c2e10615 0x66c27844f38336 0x13d60cd84f489e3 0x2632476c0d911d9))) (q (q (w 0xb8c4c8498d898e 0x241e0cb89069323 0x25f24c4c4c91311 0x132c468497d85c6) (w 0x2676263899c91a3 0x21aa1f3c2e507cd 0x1c4c9486b899a 0x17f62fe80009327)) (q (w 0x22ffc5ff0001 0x17e400045f78bee 0x62fd80008bf3 0x69a2fdc623034d) (w 0x189c0d346238c4a 0x189632f82ee834f 0x17c2177c66305dd 0x1bd430945f18e0a))))) (q (q (q (q (w 0x185635386148c27 0x18aa313c6ed0cd1 0x1bb4317462b8dda 0x17de37785f68c5f) (w 0x17e2312c6ef0c49 0x1b9431145f98dca 0x197e37286608c47 0x2330c6cd0d01)) (q (w 0x1b3417740018d9a 0x198e34d866c85df 0x19922fec69b0bf9 0x193c30846658d36) (w 0x18d632786348c23 0x17fa321c64f0c85 0x67400745ff8c9e 0x6b60d6800e833b))) (q (q (w 0x3a0d1c1a3001d 0x67c00741938326 0x6860d0800e833f 0x3a0d5c1ab001d) (w 0x1e5c007464f8f12 0x19b63b2800e8cd3 0x3a340c79d001d 0x1e8c007469b8f4e)) (q (w 0x1b363a6800e8d4f 0x3a372c7ab001d 0x1c0dd400f8e1e 0x2e00581ba800f) (w 0x13ca006c00d0375 0xb9c27841bb85ce 0x13ce17384f489e3 0x13c20ddc4ff0375)))) (q (q (q (w 0x13fc27944f189fe 0x13d628384fc89e7 0x265a27ec4d7135d 0x142c4c946ed89ae) (w 0x1bd60e882688ddf 0x87c0d7854b0b29 0x1c164a7854b9202 0x1c3e00580070341)) (q (w 0xed23a6c3650769 0x2a42d74765871e 0xe6c2c94789881e 0x1e7619988748f2f) (w 0x19023d1c6d30b11 0xd841da47a78bfa 0x259621389648f57 0x264e2d784290b65))) (q (q (w 0x163c2ca821f1201 0x26be1618600932f 0x27224eec5c11381 0x268416f49c987ca) (w 0x277e051840e9343 0x26824f0c5370afd 0x163c2ca85690462 0x15ac3d149a18a6e)) (q (w 0x106020835a8f47 0x182a4f1c6f30bd9 0x17a24f2c56b06aa 0x232c246859d0aa2) (w 0xc19483b693cf 0x16024f4c3b506f6 0x27b62b389eb8432 0x199435d49ef8ac2)))))) (q (q (q (q (q (w 0x15d433286ca93e3 0xdb424f49f38422 0x218c47c869293eb 0x21d2431c5b709de) (w 0x161243ac5730ae2 0x19bc18648f98ad6 0xdb44f749f78bfe 0x27ee1f2845493f3)) (q (w 0x27f608c84af091d 0x123417f83e508a1 0x27fe33b88b71082 0x25e249dc93b07e9) (w 0x78c298497986aa 0x280606e84548a63 0x104a501c56b0bd1 0x281622b84510146))) (q (q (w 0x1b242ba4a07862a 0xc5429c851a8d93 0x281e1798a069413 0x115a505c3150a35) (w 0x13dc5044a0d862a 0x284606e8456941f 0x226a509c2c3034d 0x13dc4e5489b8642)) (q (w 0xc240098444942b 0x285e27b85608613 0x28661c283810755 0x1104222809307ed) (w 0x4c41b9849e9437 0x287e094849c943b 0xfca298c5310ba9 0xfce2cf859d0132)))) (q (q (q (w 0x28862bb83670ac1 0xd7a511c0e108b1 0x20a1afc3ab007a 0x180435e43ab8726) (w 0x17b445584e6944b 0x148419e851c9157 0x26ce4d984e6944f 0x172a514c04b0405)) (q (w 0xe3c4ec4a2b850a 0x115a516c4f7142e 0x191c0b44a2f8642 0x28c605680aa8c8f) (w 0x28ce24f80a70821 0x28d61bb8009081d 0x110251bc3070881 0x7ec2c04a3987ca))) (q (q (w 0x265a51dc5670ac2 0x27ea51ec2f10a72 0xf942d04a3f817a 0x12f425d82fc9483) (w 0x159c1cd89ea9487 0x16d42ed49eb8ac2 0x1a7c46585ed148b 0x14dc4d083bb09d2)) (q (w 0x21b643684e89343 0x291e1af86710f21 0x1552524c9f10a65 0x940e94a4b8bc6) (w 0x163a526c51d0a36 0x111a527c57707be 0x1582528c3f10192 0x150417e4a538aee))))) (q (q (q (q (w 0x11d423882fc94ab 0x15ec023820094af 0x146a52cc5610ace 0x14f45054a5b8a7a) (w 0x12c422e84e49417 0x146c19d89bc94bb 0x11f423d82fc94bf 0x298e29b85e094c3)) (q (w 0x211e2168395108d 0x1262532c5410bc1 0x292c1f94a339466 0x292e0ef8307074a) (w 0x1672533c3430bc1 0x2802534c6ff0dbe 0x148c28a4a6b87ca 0x1722537c5d914db))) (q (q (w 0x150c2f04a71850a 0x29d6017811094e7 0x172253bc2150491 0x28da53cc5490362) (w 0x1772381c70307da 0x26d45264a378b86 0x29f620585b294f7 0x126251ec3411479)) (q (w 0xbf253fc39b0722 0xf0c47c4a81872a 0x170c12f85b091f3 0x2a1602c80809507) (w 0x282a3c4c7890b59 0xd3c1d94a0b89ee 0x2a1e18d88828767 0xed23a6c74d05f9)))) (q (q (q (w 0x15dc17e4a8986da 0x2a3618d851a9517 0xeba547c42510f1 0xeec1d94a91869e) (w 0x2a4e1b08a328767 0xc3254ac36305f9 0x17fc4c8866f05d2 0x123c00c803f011e)) (q (w 0x662218441091a 0x1772047c2190401 0x157c2c94a978b8e 0xd3c1dc4a998576) (w 0x10a417e4a9b92f6 0x1e44338835c953b 0x2a4e17b8a92953f 0x2a8629188970a21))) (q (q (w 0x43a551c03f153d 0x2a961948023003e 0x62553ca43093d 0xc3c502401987da) (w 0x10b45474aa985e6 0x294e1b18a52951f 0x17b2057c0af0155 0xeb424c4aab8b6e)) (q (w 0x9041218600955b 0x90e20182fc8483 0x2abe33286e10b7d 0x25ea558c38f1291) (w 0x107c5574ab387ca 0x17042d6427b84f6 0x17a255bc3fb156b 0x128213dc5ef04f6)))))))) (q (q (q (q (q (q (q (w 0x215a55cc40b0276 0xe442c7485786c6 0xf5429b88bd1577 0x2afe1c883b4957b) (w 0x265a48dc3d51235 0x2b0617e83d90a82 0x11524a6c3d91299 0xbdc23f4ac38812)) (q (w 0xe442a54ac585e2 0x2aee55d89968a97 0x265a2a5c54b129d 0xeda563c3b7067a) (w 0xe3c4aa4ac987ba 0x2b2e1ea87aa92ab 0x1a7434488b70031 0x18fc12b401989ce))) (q (q (w 0x2b3e35284ea959b 0xd842888523132d 0x2b461db83b505fe 0x26fa569c31f0771) (w 0x109420949bf83a2 0x2b5e18d892095ab 0x21f256cc1e50a3d 0x296a56dc51b068e)) (q (w 0xe5c17e4a5b8622 0x2b7e352858a95bb 0x2842570c3ed0885 0x48c0b84a1190ba) (w 0x2b8e1f684408247 0x2b96202830f08a1 0x2b9e17e839b0b1d 0x21d2574c42f0b91)))) (q (q (q (w 0x17a2ddc5bd0b76 0x13dc43e405f8726 0x84051819c95d7 0x2bbe18e845695db) (w 0x17ec578c62f03ed 0xe24210827695e7 0x51c0a281e1041a 0xb1425c88be828b)) (q (w 0x9de15787c2841b 0xdea1c4c4f70acd 0xee2210c3b907ae 0x2bd64a8831d092e) (w 0x115c441c4251105 0x2be64a8831d15ef 0x1d9a57dc0770f61 0xf741da4afd80ee))) (q (q (w 0xafc13c85ec95ff 0x8cc11a85fa9603 0x46c08e85fc9607 0x8cc11a81a6960b) (w 0x340058782960f 0x16b2584c0070f72 0x1ec2585c42f084a 0x13dc5854b0d80ce)) (q (w 0x2c46212840e961f 0x2182589c3970ac9 0xf44c84b159192 0x127c05384989323) (w 0x277e21289de962f 0x123258cc38d06f5 0x121258dc4e71172 0x2c22241c48305e6))))) (q (q (q (q (w 0x4ac0ac44858f72 0x21c0f589849613 0x2c458449858106 0x56c04d815e8163) (w 0x285c27b89ec8137 0x2c261a382fc93db 0x2c7627b8b0f14be 0x2c7e3c188a514f9)) (q (w 0x2c8612f85c30b5d 0x1a4a2e7c5cf0bd1 0x25643c149c99392 0xc4417e4b23813e) (w 0x2c9e1da8654964b 0x21743bf82a51255 0x2374472836114ae 0x2ca626688a10caa))) (q (q (w 0x23720bfc17f0e95 0xed2595c65510fe 0x252c5564b2d9296 0x4f43b4494b88b2) (w 0x196c597c8e7155b 0x1264250842d013e 0x228417e83f91296 0x2cc647288dd0caa)) (q (w 0x2ca447380ef1259 0x1144423849d013e 0x252c598836f075a 0x239417e83f90caa) (w 0xf5c1ed88a111ba 0x27c4734b318caa 0x136c3574b338936 0x1494277890910e2)))) (q (q (q (w 0x2cc459344db8efe 0x21c624c88a08d5f 0x152a593c31d0761 0x27c22a8b3594ae) (w 0xc3c494831b080e 0x239c4728361076e 0xdbc46e8b310df6 0x2cde32a88a10d5e)) (q (w 0x10cc59cc5dd0a95 0xd8417e849d085a 0xc3c59b831b1252 0x1bec4738407076e) (w 0x1954357836f1662 0x2cde47288a111ba 0x237407380ef11cd 0xd3452b877e9677))) (q (q (w 0x24b259ec5230a4a 0x114422c8b291676 0x1954450836f11ba 0x295c26d877c9653) (w 0x27c05284550b66 0x24b259fc4070ad6 0x1ac459d8517038a 0x1a4c23886c308aa)) (q (w 0x259c3be88e309b6 0x239c17e8407167e 0xc7418788df09f2 0x237447282ff0636) (w 0x22841b78361069e 0x2cdc3bd856b0caa 0x136e35789291266 0x1df420289671395)))))) (q (q (q (q (q (w 0x1abe3bf846d10c6 0x136c361c3b70ca9 0x21fc59944db9662 0x2ca4450865511ba) (w 0x114422c86c3108e 0x195444f88e511ba 0x2cb443848639142 0x237443188e5089a)) (q (w 0x27c250444d8caa 0x2284473844d08aa 0x237432a8863063a 0x2ab425088a0889b) (w 0x1aba226c44d1142 0x10cc59c877b0bba 0x13e44998495085a 0x24ac1d6834f0a1e))) (q (q (w 0xc3c1b082fd11da 0x11341b788e711ca 0x2374431831d1142 0x2cd43bd46af8caa) (w 0x127404f8b3f08aa 0x143c27c89330d5e 0xc3c1b083ad05fe 0x11341b788e711ca)) (q (w 0x2374431831d1142 0x29e42ee43ad8caa 0x1b6c2c2444d8bc2 0x1dfc48485250b3a) (w 0x1b6e1ec83ae8d5f 0xc3c47388870e99 0x101c28788e5063a 0x237445083ad07f2)))) (q (q (q (w 0x246c361474d8caa 0xfe432a88e50e9a 0x1b0e46e88a1075a 0x299a3a6c5b50bbd) (w 0x2cba431c2fd14ae 0xd841ca849f1656 0x101c32a88e510c6 0x218e46e88a107f2)) (q (w 0x21c645089570ca9 0x1b3c35f8a910d25 0x1c2c1e886550b0a 0x239a46fc56b09b6) (w 0x2cf400d83af06de 0xbf452b845711be 0x1954472886310e2 0xf4435783f9080e))) (q (q (w 0x24cc2b584db0e16 0x1df447186c30ef6 0xf9446e88a1080a 0x11242264863875a) (w 0x15ac3578863061e 0x238c361877b07a2 0xf9420283f90efa 0x195446e8933075a)) (q (w 0x143c26d870b1142 0x11361cb89c2875b 0xc7418788e705fa 0x19542b088dd11ca) (w 0x253417e44db9252 0x136c4b4839711ee 0x13ec2b085670432 0x2394203840507f2))))) (q (q (q (q (w 0x24a4450865511ba 0x252c04f8b2e89b7 0x237449484a110fe 0x1abe47288a10caa) (w 0x2564473813b0ed1 0x136c43f84a10d5e 0x195446e83ad1252 0xb7a1d6c50f1142)) (q (w 0x282456d44db857a 0xd8427a8a5705fa 0x1ddc18d88e51252 0xfe42028655075a) (w 0x1dda357c8a111ba 0x1b0e32a83ad0dd6 0x218e2288aed08ad 0x24ac59d82a51259))) (q (q (w 0x295c42e86d50efe 0x13d429088630d5e 0xeb43bb831b11ca 0xdbc1b0892911ba) (w 0x2ca2357c6551142 0xc6c45086af080a 0x237432a83ad0eee 0xeb626688dd0d86)) (q (w 0xf8a32ac30f0771 0x2840d046af871a 0x127c2138a808d87 0xa0413448718942) (w 0xeda450c5b30b5a 0xc9a46ec3b91632 0x237e22c84550676 0x16ca471c4050b65)))) (q (q (q (w 0x239620285ad0502 0x16ca473c2071209 0x24a620288e504d2 0x74a495c97112a5) (w 0x24b628d852103d2 0x1cea499caf70da9 0xe34508894b853e 0xb4c3da83b9076e)) (q (w 0x11e41508818929b 0x254e16987b51296 0x2ec4abc12502e1 0x10a404e82870f2a) (w 0x1cec06e8a01021a 0xb4c3da829f0bba 0x22744a9894d063a 0x20641d688c11232))) (q (q (w 0xeb416987b50542 0x25442128456913b 0x131c44e48c1863a 0x24661cd8580913b) (w 0x23e2b3808f0ac1 0x253622a896b1255 0x254e39c80e50e5d 0x2ea4b5c31b0a41)) (q (w 0x11e4500810d07f2 0xa7c150872f0dca 0x442504c783035a 0x245c23c8457003e) (w 0x245414f82a10e6e 0xb4c2658a0915ea 0x22740b881370252 0x15242ed4917875a))))))) (q (q (q (q (q (q (w 0x1eac0d8828707aa 0x42423d8a610176 0xc7c00f83130222 0x10dc14380ba9413) (w 0xe34530810d0bba 0x247450483b70772 0x200449381290c76 0x22740b88137115a)) (q (w 0xeb416984c90f66 0x299e17f85169413 0x247248bc9171411 0x28261d680db0992) (w 0xee41da833910e1 0x2a061b7813714f3 0x22b40748a090f65 0xeb449388011502))) (q (q (w 0x3a648b84c9113a 0x2a04493c29f0f05 0x3b426480dd12a6 0x1282504c0eb1502) (w 0x2a061b7813710f6 0x3ac54087991411 0x282614f87368f33 0x1e6448a80dd0996)) (q (w 0xeb407480ed113a 0xc5417e40e9922e 0x35448e87b28f33 0x4d4169817101ca) (w 0x132444e83ad01d2 0x4d618d892c81d3 0x241244ec36d0acd 0x16720e3c1c70382)))) (q (q (q (w 0x5ac1d6491589de 0x5b41d6416b81d2 0x93c1dc491781d2 0x1cbc1b7824f876a) (w 0x1cfc4a6840715f2 0xc3c508473f8e76 0x2476127836105fa 0x2472508c8f1104d)) (q (w 0x28443e5894d07f2 0x5b414f82a10e7e 0x5ac07483ad05a2 0x18bc2fd40e9898e) (w 0x101c1b7878282db 0x245c4a68af9049e 0x131c07487b90f6a 0x3a61d6816b05a6))) (q (q (w 0x8ba0b5c6dd0b41 0x2a3440e424f8c12 0x24ca2d0c5070a12 0x13fc482473f8636) (w 0xcf422b490585ce 0x132c3e34917868e 0x3a607483ad05a2 0x116422a83151255)) (q (w 0x24ae48b82fc923b 0x24ce001800901ed 0x24e2508c4270821 0xb4443949398626) (w 0x2b1a074c0e9075a 0x14dc28e43ad87b2 0x2a064798a8a90e7 0xca24eac9d50bb1))))) (q (q (q (q (w 0x15042c74a8b867a 0x2b1e58485da9523 0x2b1a57ac2690372 0x2bd415a85630a16) (w 0x2c2c2d785ad0152 0x158c1c88566958f 0x24b4224832495eb 0x152410080031386)) (q (w 0x6c417883970aee 0x2bd415a8269036a 0xdac1004af78152 0x6d42ed8af70ac2) (w 0x2b1c57a82b504d2 0x2b1e2d785ad0152 0x2bde03480770e15 0x2bdc3b680650e2d))) (q (q (w 0x110a58cc0851613 0x12e42734b2981a2 0x2cb62bc85629657 0x161a563cac70bb9) (w 0xbdc3c44b2f8476 0x27ac2b0849f0b02 0x1a6a598c04b008e 0x2cce411800b000e)) (q (w 0x1f3c00580070f0d 0x2c3364b35801a 0x1dd40068775000e 0x24061cb8900966f) (w 0x148259cc5910b2a 0x13dc28e4b3b89ee 0x2cfe213840e967b 0x6ea255c4ab0ea1)))) (q (q (q (w 0x237a5a0c6010d5a 0x25c41bc4b438812 0x12e43ab43798942 0x1a2c5704b458952) (w 0x2d1e27787ba8d17 0x2d261ab835107cd 0x3c25a5c56b0ef1 0x2cda5a6c4550cb6)) (q (w 0xe143ce4b4f8432 0x161410581e104ea 0x7862c385eb0bd2 0x13a23cec2f707c5) (w 0x14942c34b518786 0x23ba5aac23b16a7 0x151428e851b0672 0x9141238b3696af))) (q (q (w 0x2d6e018810a96b3 0x4fa5aec5370b21 0xa7c3954b5f8092 0x2d8e1aa849096c3) (w 0x12725b2c3e105f9 0x141934b678266 0x262a5b4c413140a 0x295c588498b8ad6)) (q (w 0xe442d780a90bba 0x61c3854b6b8aba 0x2dbe167876896db 0x21625b8c4a90ee1) (w 0x23a5b9c3470676 0x2dd60e682690012 0x16cc2e189a3166e 0x19b25bbc4f70b5a)))))) (q (q (q (q (q (w 0x2cc605485a91662 0x2ddc1f280e91361 0x1dbc27b8af508b6 0xbf41b18a170af6) (w 0x16ba4d8c775161e 0x1472598c5ad1662 0x294c59885d71362 0x13dc3ba8b0f05fa)) (q (w 0xc4418f831b05fe 0x2cc64da8b369363 0x113450b4b798b86 0x19b41b889ed06e2) (w 0x2de42d789c10152 0x113618f84f71362 0x285c33683630485 0x1dd4226821903fa))) (q (q (w 0x19b2121c311063e 0x2bd41b882fd0806 0x13dc3ba82430ace 0x1472121c311063e) (w 0x15ec5bb8b370a7e 0xbf457a8363142e 0x90c2d685c10b86 0xc4418f84f70eea)) (q (w 0x117c2338aa28487 0x22dc220848d091e 0x12bc2f486f10d12 0x1dc4459815d0e96) (w 0x1dcc3b5840b014e 0x19b2226c3e50ede 0xa1422648b39386 0x2743c485b50b96)))) (q (q (q (w 0xe5c4e588b30816 0x285c2b4839b073e 0x1dd417b837d06c6 0x1dfc1d184f70a9e) (w 0x1d2c15e815c889b 0x159c4d187688f13 0x264c201866d06e2 0x2dd428e48b389ee)) (q (w 0x8644d18b370a76 0x13dc50b856713da 0xdc445287689363 0x22cc2d685c51362) (w 0x90c22682fd1326 0x1dd418d831f0622 0x802121c2ff09ee 0xad43b4444d8096))) (q (q (w 0xc94002840e9167 0xc84204866c9547 0xbf41b38aa296eb 0x2764205866c96ef) (w 0x2dd45bb82f10632 0x12c45985b31326 0x90c27b87750abe 0x102c1b9866c9167)) (q (w 0x21457b4a35946a 0xc6451a89ca95ef 0x90c3ba82f3062a 0x2de627b88b315ea) (w 0x294050891d0649 0x2cb42a6491d800a 0xc8437789bd035e 0x16b42e2891d0cda))))) (q (q (q (q (w 0x158c121837307fe 0x2bd45bc82fd1326 0x247627b87751166 0x17a42f584af0f11) (w 0x16d421b88670de2 0x12419283fb0b5a 0xddc2688003008a 0xbf44b2891d0ee2)) (q (w 0x158c57a856916f2 0x1db427b87751166 0x17144d847898486 0xbdc4c983fb0b5a) (w 0x7fc3b448b389ee 0x247627b87890ace 0xc845ba88b31395 0x22ce3c484f70eea))) (q (q (w 0x26c627b8aa31395 0x1bbc5bcc25f0401 0xbdc2b38a170432 0xc944d884f71326) (w 0x90c3ba891d1166 0x171437749b18f12 0x1bbe17b83ff0b5a 0x19cc22f84670cbd)) (q (w 0x19dc344835f0882 0x1c2c1e385850d9e 0x272c0f683e5010a 0xe7c1cb877b0a9a) (w 0x1bbc17e837d1442 0x26f41928523003e 0x1dac3ba876f09b2 0x1db417f854f0ee6)))) (q (q (q (w 0x8642b4877f0486 0x13dc3c48567142e 0x22ca1afc9b10912 0x26c41af8945008e) (w 0xd7e27b87890ace 0xe7e08782a50e55 0xa943b382cf011d 0x2bb404e810f0e56)) (q (w 0x289c48e866d1396 0xbcc19d8319067e 0x1dd43bf878906be 0x86459842a589ee) (w 0xc6451a8a170ace 0x90c27b82f10676 0xd7e15285c30b82 0x2bd450b853f169d))) (q (q (w 0xd7c17e8b77137a 0x90c27b877516ea 0xd7e15285c30b82 0x147401289a30401) (w 0xa9427b8b370a7e 0x94132866c878f 0x1da2233c51d149a 0xbf457a83c703f6)) (q (w 0xa942e185c10eea 0x119a1e3c4f70b66 0x14f459884f7035e 0xd7c2d983c70676) (w 0xd7e15284f70b86 0xf1e2d7825b158d 0x17740478b0f16ed 0x2b1a233c4f70b5a))))))))) (q (q (q (q (q (q (q (q (w 0x19b418c846704c6 0x16b42d78b750152 0x90c27b877506be 0x2dac2d64319854a) (w 0x158c2b383730eea 0x13dc152831903fa 0xcec29e85e086bf 0x2bd41af85c105fa)) (q (w 0x96c4db8b3703fa 0x13dc15283190eea 0xcec29e8a7a86bf 0x9a44d18af505fa) (w 0x13dc3ba85c10b86 0xa9418c80090006 0x13dc1af8ac706be 0x79c57b435f854a))) (q (q (w 0x10c59b88f703ca 0x28d20f3c76d0432 0x159c57a82fd062a 0xc6400182430eea) (w 0x13dc1af89930b66 0x285c12181e688cf 0x2cdc29f851d0096 0x170c18c846703fa)) (q (w 0x13dc152835f0b5e 0xbf447989b483cf 0x14740f281e70aee 0x7f450b8b370a7e) (w 0x264c2e184670096 0xa9418c835f0b5e 0xbf20f3c4f70eea 0x27b2121c5770a72)))) (q (q (q (w 0xa96121854d05e2 0x96c2d789930b86 0x7f450b892d166e 0x7a43ba80030096) (w 0x79c42c84f70a42 0xd7e59082008633 0xa92233cb790b5d 0x2cdc1af84670b8a)) (q (w 0x7a43ba82190abe 0x79c42c84f70a42 0xb3c10042a58632 0x1366150877e88cf) (w 0xd7c23386738ece 0xd7e27b8319036a 0x103c0028b6f1259 0x119e27b81e70852))) (q (q (w 0x2a4344c6f50cd9 0xd9c43184668ddf 0x172c29e85d705fa 0x1dd437785af1326) (w 0x7ec1528a170632 0x14840f4835f166e 0xa960f3885909ee 0x1a2400282651259)) (q (w 0xa942d944678a42 0xd7c59b81fb08ce 0x13dc29081e90632 0x2c62152c1e710b2) (w 0x159c0f3846706e2 0x5b218cc4f7054a 0xec0fb829b0546 0x161c36c8609045e))))) (q (q (q (q (w 0x1d9c042870b047a 0x172c2d7831904c6 0x153417983430696 0x153c3b987630efe) (w 0x14840f481bd0a46 0x1dec2b481e710b2 0x89410f8205036a 0xa942b18af50b02)) (q (w 0x1704563431989ee 0x79c42c853d05fa 0x1dd427b82a515ea 0xd7c131876886bf) (w 0xc6429e82fd1326 0x2bd40f388590eea 0xe7a131c4f7054a 0x14844968021003a))) (q (q (w 0x264c12d827f0ece 0x90c3bf8b37161e 0x1dd41318537165a 0x79c42c852103d2) (w 0x79e27b82a50ac6 0x116c23185e10efd 0x13bc43b87008487 0x9fe1a1854c84c7)) (q (w 0xa9623184650e91 0x9b218cc46d0e71 0x2a614085a90152 0xa9615283191015) (w 0x26aa18cc6cf0b09 0x1d0a1afc451067a 0x38c3b7439f88ca 0x16160f3877c88cf)))) (q (q (q (w 0x2ce42ed842f1501 0xbc41d646898bc2 0x1b662a18b38875b 0x140417083011491) (w 0xb3c16987688603 0x1bd60be8b6c8ddf 0x1d263df83c30f61 0x44a3c4c38d1625)) (q (w 0x2c3438848778166 0x247653088769167 0x29c24d1c44b13bd 0x11402f49b18866) (w 0x2c616480b080bf 0x2a42387c00d0e1d 0x135c59449df87b2 0x28d62678ae093db))) (q (q (w 0x2972269c4d313f9 0x135c52844c98992 0x24160cd890493fb 0x24ea474c8e91395) (w 0x1414557493b85ca 0x29261718a9e9397 0x832381c4d10e05 0x6bc36c420d8302)) (q (w 0xc0618383008db3 0x1b1248ec1b91239 0x135418446c589a2 0x21d628188748613) (w 0x71a2ddc5030b75 0x131c00c41c7832a 0x3d400280f88033 0x3e62678ae281eb)))))) (q (q (q (q (q (w 0x2d42267c4751551 0x132c4d44a518996 0x25e626889789353 0x1256024849506f5) (w 0x16ba52ec7cf1669 0x4fa538c9930b96 0x127209fc003000a 0x13dc4dd4a7b8946)) (q (w 0x14943df49bb90b2 0x2a4627785129503 0x145254fc36d14f1 0x142c2c84aa9860e) (w 0xc9c22b4aaf8a12 0x1474513854c95c3 0x2bde02c808695c7 0x11362b1844d0ac1))) (q (q (w 0x176a512ca250a65 0xdb44254b0d850a 0x158c57a85809627 0x2c00686e49653) (w 0x17d2413c827000e 0xd2598c00306e2 0x119c3954b358696 0x2d3e1f6859c88cf)) (q (w 0x1c005800d0345 0x340ce4b518a0e 0x2db621485c896d7 0x16b25bac5b70f85) (w 0x101432d4b77880a 0x2dee099849e96f3 0x2df6044802f166d 0x15925bfc37313a5)))) (q (q (q (w 0x24344a349199232 0xcec4a4490d9282 0x17824a4c45508b2 0x29ea1a1c3430682) (w 0x1bcc5554a7b87ca 0x2aae183876c8de7 0x79e3be81e70ef1 0x2512574cae90bc1)) (q (w 0x254a5c0c0470096 0x67a4a9c43b01d6 0x1e325c1c00d000e 0x1fc4006800b000e) (w 0x1fcc0e287b08fe3 0x2e1e29b8a4c970b 0x1ce24f8c9f10a69 0x25d25c4c0d10182))) (q (q (w 0x2e2e074873308da 0x1f225c6c1190ea1 0x2e3e39987690186 0x2e2439880c30f65) (w 0x71406087409713 0x3400386809723 0x2cca40ec81d0016 0x1943b44b33801a)) (q (w 0x93c2f84b938e26 0x1f0c0e2882e849f 0x2e5e1ee8594972b 0x20f24a6c4051299) (w 0x20f219ec33d068e 0xd7a1a3c3390682 0x146405081a106de 0x25945bc883d0b62))))) (q (q (q (q (w 0xcf417e8ab10866 0x12744b8894d128a 0xec473433d880a 0x1b0c22a48e7845e) (w 0x2e6e0f8822e9733 0x67a5cec23b05bd 0x17625cfc0d901c2 0x9a2286c50d0a12)) (q (w 0x7ac1254ba18012 0x11525d1c0870106 0x87c0434ba58142 0x128c0ad4ba7844a) (w 0x1c64032876e9753 0x15d636585749757 0x2a22365c4b10cc9 0xafc4d74bad8776))) (q (q (w 0x2ebe01d81f6935f 0x1b8a5d8c8970a29 0x2ebc11742418482 0x12d42588666975f) (w 0x9e412085be9767 0x9e623589948483 0x2d02365c4b50d95 0x17522dec5b70b7a)) (q (w 0x540e44995866a 0x173c2724b41845e 0xa8c14d86008b9f 0xa8e03b876e8537) (w 0x24ea5dac12b1159 0x4cc4fa493b812e 0x17ec3158b4093eb 0x2d061f2859c8c57)))) (q (q (q (w 0x155a5dbc40b1261 0x12a42744557926a 0x2eee1b68b169773 0x2bb25dec1e51499) (w 0xdbc1da4bbf86de 0xfd620c83f49783 0x1b225e1c5370bb5 0x157c1da46238c46)) (q (w 0x2d7410c8b388abf 0x15dc1b385648d93 0x16cc4c9840e978b 0x2ee61e88bb8978f) (w 0x17c25e4c3971511 0xb7c32c8bcb81d2 0x2f3e06685f2979b 0x29025e8c0e91331))) (q (q (w 0x10c40af4a418b6a 0x16d422d89c097a7 0x2f5e03b87ea97ab 0x14d25ecc2ff14d9) (w 0x14d628985170662 0x2f6e2bb83df13b5 0x164c479839b05f9 0x2f760b3829091e7)) (q (w 0x159a5e7c0c7179d 0x1ac2fe4bdf892e 0xcd42994be180e2 0x82c10885890b0e) (w 0x2f8e5c4876e8417 0x1c62479c42d11e5 0x11c53c4be580d2 0xdb40478be78ace))))))) (q (q (q (q (q (q (w 0x1894348846e97d3 0x85410f85648c4b 0x16542be8a548d23 0xf7c5b24a558b26) (w 0x187a5f5ca5516cb 0x22b25f6c247048a 0xf745eb4bef81ae 0x2fce0c5815a97e3)) (q (w 0x1be25fac33b0a3d 0x1af429a4bf78476 0x99453e4bf98c02 0x44c0a8808294fb) (w 0x2fee1a2810a82a3 0x9622c8c6890b21 0x12a440c42598f4e 0x1e9e01f8a488d13))) (q (q (w 0x2ff62fc860f0241 0x2c1c33283870bdd 0x18443434bff8532 0x48604b83f70242) (w 0x1a1e17082e5088d 0x9660cc809504b1 0x17b2600c04302b9 0x15ec2b24c038952)) (q (w 0x301616287528af7 0x1782603c307123d 0x86c5ae4c098a8e 0x7ec2bd4c0b8446) (w 0x303603287228af7 0x1fe2607c0711609 0x1943934c1180ee 0x278e25489e29827)))) (q (q (q (w 0xf742a182470b29 0x305e57d8766982b 0x1cc260cc0770fed 0x2ff213bc91304ee) (w 0x3143954c1b8f26 0x2cb260ec43b1712 0x2c5c14c1f83f6 0x1c9603287249707)) (q (w 0x162a54aca950ac1 0x91c38746d38da6 0xbfc07c4c21848a 0x1a3424584429847) (w 0x309644a89750c42 0x309e0e2830704c5 0x1c42599c8231665 0x1dea614c7270542))) (q (q (w 0x8ec4d64c2b80ee 0x19b403b878c935b 0x26b43528a50985b 0xf0c56f8a50985f) (w 0x30ce1aa898c9863 0x1d7238dc4a90e35 0x46440a4c35858a 0x12cc3334c378eba)) (q (w 0xab44d744b3896e 0x30e6032871a896f 0x30ee3e380770ed1 0x1f1a61ec0650e25) (w 0x14042ea4c3f80ee 0xa843b34c418a0a 0x1ff406887b49887 0x17b41c389f2988b))))) (q (q (q (q (w 0x91457b49f38bd2 0x311e02d808295ef 0xc32624ca6107ae 0xdfc2484c4b865e) (w 0x129c4cc886d0d2a 0x2ed60978bb4989b 0x2eca627c3bb0105 0x140a04c51935e)) (q (w 0xc40414c538006 0x12ec05a815698ab 0x3166059810898af 0x4323d3c37f0f4d) (w 0x13c041410d8166 0x7ec2bc822698b7 0x183c08f4c5d80b2 0x317e04b860f8bf2))) (q (q (w 0x31860c081870e11 0x2aa2631c4ed0a2d 0xb2459b4aa9838a 0x15ac3fb4c658596) (w 0xb2430f4c678fea 0x1ec415087fa98d3 0x1214150882698d7 0x31be05a815e98db)) (q (w 0x17fa638c57713b5 0x31ce27986ad00de 0x31c263ac3e90cb9 0x178423d8a611236) (w 0x8545c14c718a6e 0x1d4263cc1ed18ef 0x7145484c7b82ee 0x31fe03b877898fb)))) (q (q (q (w 0x1dc2640c0770eed 0x1943904c8380ee 0x5dc0bd8708990b 0x321e61587f68e13) (w 0x1c2a644c1d315c5 0x1dea0bfc70902fe 0x6143954709981a 0x30c6124c0d82fa)) (q (w 0x1c3ca4c2588ca 0x20aa645c00d0016 0xf0c4374c8d860e 0x322e4078c8a991f) (w 0x3246399846d0fb1 0x1d4a649c4b90ec1 0x30e45b84c958972 0x5ec0c1872a9873))) (q (q (w 0x1c2c0bc870682f7 0x319c2f7417b82f6 0x56c21a80b88307 0x1dc3f9443582aa) (w 0x326658588e8992f 0x115a64dc38f0099 0xe5425f4c9d95b6 0x39c07781a2993f)) (q (w 0x126e098849a9943 0x327618d85a11939 0x271c5038bbf1179 0x2a3456d887d04fe) (w 0x2b8c287831b0b42 0x281e2878c9c90fb 0x115a571c5090a35 0x7fc2b34bbf8636)))))) (q (q (q (q (q (w 0x2c0038b6a993b 0x12ae25587ca96d7 0x26a443385e30631 0xc661e1852510d2) (w 0x1b4a651c02503ad 0x15ac37e46d38a4a 0x7340f6851c994b 0x32a60cf8566994f)) (q (w 0x32ae3a28465100d 0x32b639984650f91 0x1f62657c0490be9 0xd1401a4b8b9716) (w 0x1252658c081010e 0x7bc59a4495871e 0x254e06e8952966b 0x307219ec5090679))) (q (q (w 0x132c13c4c1d8516 0x132e2638bb884f3 0x28925dcc24518b9 0x66c2de4a258a02) (w 0x188e28186228b7b 0x306a26bc4d71189 0x133432348c58fbe 0x6960d2820a899b)) (q (w 0x2faa105c1b714a9 0x131c3454647836e 0x135626a8c268d17 0x2b422c8caaf0b21) (w 0xb2c5dc4a559512 0x13462688b6295a3 0x23ca2dec5050b79 0x91432348f3955e)))) (q (q (q (w 0x131e26389e28c8f 0x2e0a3cec2f30f39 0x85410142198432 0x1a5436e89e693c7) (w 0x2d8e291859693cf 0x2d7a555caab0eed 0x16cc24e849904ca 0x1a1e34387dc9773)) (q (w 0x2b325f5c4630f91 0x266c3a84acd8002 0x309e337830a9837 0x21f20f0c87503c1) (w 0x2a344b58a0703d2 0x281e202849890fb 0x23a24fdc45b13f5 0x10145dc8a8d92ca))) (q (q (w 0x15e02b83a09773 0x317630f8463104d 0x32ce41c8463100d 0x2ca25f5cbeb0fb1) (w 0x39c4664cb5833e 0x32de11d822e919b 0x1f2a65cc1850e65 0x128c4ba4cbb933a)) (q (w 0x32fe1698c0c997b 0xa4c660c4330b61 0x2fca661c949098a 0x12c1da4cc5809e) (w 0x26bc58386f8998f 0x33264ba8bb30d96 0x1e7e3cf87e310e9 0x161c3e2878510e9))))) (q (q (q (q (w 0x1b3c2e982ad0552 0x8ec235846910ce 0x179c5aa87d08fc7 0x219c5fb89750d9e) (w 0x162c1e685ba9997 0x210c422886916a6 0x1ac443386cf0a4a 0xb4c3bb45bb8dfe)) (q (w 0x211415685ba908b 0xb3c11d8ccb02fa 0x21160988aa68b77 0x1f8c16785bb0fa9) (w 0x16ee16787d5059e 0x2fba3f1c3db0761 0x128c4d94b5381c6 0x26ce250849f07ca))) (q (q (w 0x1b4a567cacf0b15 0x62c0844bef8786 0x11543e44ccb815a 0x1cba666c45b08c6) (w 0x3242667c09f16a6 0x18842334c9181c6 0x62c0aa4467817a 0x6040be874a99a3)) (q (w 0x33560be876c99a7 0x19b266bc17d0eed 0x334c0958cd982fa 0x337616787d899b7) (w 0x27ec24745bb8b76 0x2f444a869912ea 0x109457049fb8c42 0x168a570c41305e6)))) (q (q (q (w 0x332266fc1990336 0xaa42ea82ad0a56 0x332637f86e90b6e 0xeec1ee8c3910d9) (w 0x118c4ce47058e0a 0x237a670c7c91873 0x12dc37c48df95c2 0xd4c3338665160e)) (q (w 0x1e143e982a912f6 0x33341f287cd0f8a 0x2674234846b1922 0x27ca1a9c2cf19c2) (w 0x1bc4254886d0ba2 0x1be6235846910ce 0x160c3e687c5133a 0xb3c1a985bb0a9e))) (q (q (w 0x6b40d08a7086a7 0xd3c4d24ae18346 0xb3c1a987ca934b 0x193c664869a86a7) (w 0x64e33486810326 0x152a327c5b71155 0xeec20882f305f6 0xabc399454b90de)) (q (w 0x142449542af81c6 0x152c1fc82af132e 0x16ec1a9800906d2 0xabe167886f0776) (w 0x152e48881991991 0x110417087d10fae 0x1b7c44a868d0f92 0x219c3738c410dfe)))))))) (q (q (q (q (q (q (q (w 0x19a420381928cd3 0x127424f83e5055e 0xd4c16789750946 0xc1c2a587f8855f) (w 0xdb422082e10fa2 0x310424e849f07ca 0x1b9c34686df0946 0x219c44a86ff12ea)) (q (w 0xdcc0c9454b8f92 0x32f424e849f080e 0xd4c16782af0a96 0x1f5c48a87d28327) (w 0x1bfc36f85d10fa2 0xf946488ccc855f 0x152e23187c9055e 0x128c37885d10bd1))) (q (q (w 0x219c2b0849f0ad2 0x23342a5878706e6 0x64c22d84630f92 0x64e1a982cf09f6) (w 0xeda0ebc8ef03ad 0xc1c3e8454b9236 0xdbc3c346698f92 0x1a3422086690f8e)) (q (w 0xb3c3e48463112a 0x127c1f2840b080a 0x24461a98193093a 0x1f242028c9108a9) (w 0xb3c4ba845b08c6 0x244425183530326 0x6740d082968327 0x1514019834c9223)))) (q (q (q (w 0x151648d83ae8067 0x118c6668c910f91 0x20446648816922b 0x1b9c4ce8c410fbe) (w 0xb4c382492b90ce 0xbcc17d82f711be 0x1f2405384131922 0x1e144958463122a)) (q (w 0x1c160c985bb059e 0x1a6c16284b90de5 0x4cc09d813d0d9a 0x237e0988c1a8d9b) (w 0x24563c3812d1835 0xaba495c6cd11be 0x4542338ccd07ca 0xabe09b846308da))) (q (q (w 0x23341578ccf1221 0x116c231846d0f92 0x64c38286cd1256 0xeec0eb8296855f) (w 0x248c48a41d790de 0x67c5ef446789f6 0x1f2466788cd199a 0x119c22d846308da)) (q (w 0xabc16783531246 0x16ca157c4fb0326 0x1e1a233c0a5014e 0xb3c3e4846311be) (w 0x2ee2236c19306a6 0xb4c4b981a10262 0x119c236840511c6 0x64c15784f906a6))))) (q (q (q (q (w 0x12643348a3888db 0x25d446184a3192a 0x2cc43e484630dfe 0x101466184988cd3) (w 0x159428385770cd2 0x12402381311246 0x16ec0c982cf15c2 0xabe1a982af08da)) (q (w 0x29c09d8ccd03ad 0x16ec15780a5013e 0x1c1a0c9c3530326 0x1db20c2c187030a) (w 0x2dc40ebc77909a2 0x5f43b442af8ee2 0x64c16982cf06a7 0x334c0978cda8327))) (q (q (w 0x19a61ee89c288db 0x12fa366c46d06a5 0x5f43ba470592ca 0x1dd61f88c748e0f) (w 0x3372466c2ff1591 0xf745e048df8326 0x23c18f84fa9223 0x2456001836d124a)) (q (w 0x14460841312a1 0x99420485b29257 0x28e61b4849892e7 0x28ca5dcc12f0099) (w 0x163a5e0c2f70722 0x127a284c5090a16 0x2b6a5efc369027a 0x28e44c14adb95c6)))) (q (q (q (w 0x260c1b984989473 0x2b5e56b84f49307 0x28bc19080210a41 0x2f8e60e8be295c7) (w 0xd34477801d03a5 0x27aa60dc5390a3e 0x25544f54c1d871e 0x1e7a4aac96511d2)) (q (w 0x394561479f8ad6 0x31060d58cb49587 0x310263ac2d10f91 0x1e6441e4c418346) (w 0x324629b8a5e8f33 0x1b6265ac5091581 0x2e1c29b851d03ca 0x1b661bd83b883cb))) (q (q (w 0xdd25c3c09d0171 0x25e43bc4cbd871e 0x1dc2661c7710eda 0x5f43bc4cc982fa) (w 0x333e0ba8756999b 0x12fa66dc0e912e9 0x30a266ec2f105e6 0x170c4e04ce1830e)) (q (w 0x13dc1cd870499c7 0x15e459b4705945a 0x28b62ca85930a86 0x2a323cbc3950f2d) (w 0x277464f4a8d89da 0xe6c4a74ce593c2 0x2792673c4bf072a 0x14642d649e581d2)))))) (q (q (q (q (q (w 0x2d2c3bd4ce98bb2 0x33ae074886c9697 0x1ed24ffc0e913fd 0x26a441c4ced8542) (w 0x33c6606897499df 0x26a43a281790ef5 0x1a4a679c0e912ea 0x3b44504cf586aa)) (q (w 0x3b61f28ac308aa 0x219a67bc31712c5 0x33b440c4cf981d2 0x33ee0c0875699db) (w 0x115445080a10b65 0x2b406c810a99fb 0x1db41e1877a99ff 0x340e06e82769a03))) (q (q (w 0x2cba682c2dd0b15 0x16d44e446058c0a 0x266465289790d82 0x320a4e4c0e906aa) (w 0x22c45ce4c8385a2 0x342663385e89a0f 0x342e38f81c50e21 0x2782448c8910bb9)) (q (w 0x10b424384bf05f2 0x2e945a6448799ba 0x14362868ce4974b 0x317a660c4271981) (w 0x1234268803900c6 0xf14274869d116e 0x24ea031c0e906aa 0x1dcc66182af08d2)))) (q (q (q (w 0x116c53542af8efe 0x1f4c5c5897512f2 0x297249dc0e90f8e 0x30ea535c245048e) (w 0x143249dc4a31276 0x24ec4f0c9e1108e 0x1a54157493b8f9e 0xef41df89751332)) (q (w 0xabe03b80e919d6 0xb442cc843b18d6 0x24ec16784a31276 0x12fc1ca84869277) (w 0x121e286842d08f2 0xb3c676450d9276 0x143440789e10f96 0x203e15087ac8a1b))) (q (q (w 0x1f640be876905a6 0x27861688cd49277 0xb445c5c17d0ce5 0x24ec167850d1276) (w 0xb44664450d8a1a 0x121e243850c9277 0x14363e389790fa5 0x330c62fc07718d5)) (q (w 0xb4427c88e907ca 0x5f46614ce5859e 0xf94672850c9a1b 0x13e44b284a311d2) (w 0x19c0314ce5890e 0x25ec22d80ec80c7 0xd5427c80e912ea 0x2802033c7c70fa6))))) (q (q (q (q (w 0x19c65c84791566 0x1f1c3e983550946 0x19e67284871876 0x5c12c40ed85a2) (w 0x25ec2a8851717ba 0x9ec58089ab07ca 0x180c358845b0666 0x27ec4ba886d1196)) (q (w 0x2e1403589990dfe 0x1fd43f9876d0f62 0x21b607487ef0fb6 0x2c224fdc0771985) (w 0x16b42eb85971842 0x27ec1f289ab0b66 0x17342cc886d09f2 0xbe466e8b210946))) (q (q (w 0x12fc1cd839506fa 0x13e44b28ce500ce 0x3432436c0ed090e 0x303423c89ab07ca) (w 0x339466e84a310da 0x19c16780ed090e 0x1fb464187ca80cf 0x16f2033c06701db)) (q (w 0x1bc467a85e9046e 0x1a5c45b88f5126a 0xd544f2848d0586 0x23e211bc0e90ad6) (w 0x22bc36786f10b9e 0xf0c2b586c70d7e 0x2a3467a448781d2 0x1f6411b83e5090e)))) (q (q (q (w 0x128c3e387d30faa 0x25e463f42378a1e 0x16f609581a2890f 0x2e2c2cc843b055d) (w 0x8dc25182d118d6 0x19c11b82cf00ce 0x294416d8946846f 0x1b1c35f88af0d9e)) (q (w 0x196c45242af8786 0xabc48642db8b66 0x1f5467a823b0786 0x1782157c7c70fa6) (w 0x173e11b84510a32 0x16f234bca090f61 0x2d2c61745bd825e 0x10d40b980770ef6))) (q (q (w 0x25bc58446c78d2e 0x80c10a81af006a 0x1b1c00482670576 0x128c16782d10b7a) (w 0x295c1ce84791506 0x20c58442038a0e 0x33d43bd42158292 0x1a7435f80770ef2)) (q (w 0x85421a817309ce 0x1164075801b0d2e 0x80c0028321059e 0x11e452b8847073a) (w 0x337454185cf08b6 0x8dc27682af0a0e 0x3a425180670982 0x80e3628c7e8037))))))) (q (q (q (q (q (q (w 0x22dc34e8c0d09cd 0x3a408a8127091e 0xb440f88202842b 0x11e434b82150576) (w 0x169416785dd08b6 0xabc00d83e50b56 0x19c260823709da 0x1dc0eb401b8946)) (q (w 0x19644f08b9c8407 0x60e3fb81830dee 0xb446068a451155 0x11e422d853f057a) (w 0xb245a889b501d2 0x13b4157801b0596 0x8dc25180670982 0x32e423c89fe8037))) (q (q (w 0x15ac4a38c2f0d9e 0x1f541aa823b0786 0x1e3210ac7c70fa6 0x3422157c12f0256) (w 0x1b442ee88cb0b6a 0x319c2f08523165e 0x341c4a045078fee 0x141e25185068b7b)) (q (w 0x11b4353823b1861 0xaea236c12f0256 0xb6c4528409033e 0x2c0fc804c85b7) (w 0x26d4291846d05b6 0x2c841ce82d10bc2 0xbe425182150a0e 0x1dc63242db95c6)))) (q (q (q (w 0x141c16d82d1136a 0x229216dc4a3042a 0x16cc15b82b5009a 0x11b6167892d0892) (w 0x303427388b90405 0x116c34b8115024e 0x8c44b7412781d2 0x1484291801d159e)) (q (w 0x64461583c30a36 0x49c21a817305a2 0x1419082cf0d2e 0x2c841ce84a308da) (w 0x49e074847908b6 0x1aa432c8b9d1855 0x116c1688c0d09ce 0xaf4074818308f2))) (q (q (w 0x12fc10a82db024e 0x128c11b801b12ca 0x6e0338cbd0982 0x20542b5893b185d) (w 0x6c3f687cb1026 0x143200dc0670946 0x2d543f941278946 0x121c3fd8c670fee)) (q (w 0xb4425188670d9e 0x259447483e5024e 0x3a4033801b09f2 0x128c4e4412781da) (w 0x60e3ea87c70fa6 0x257c13d89e112e9 0x266443388cb0d9e 0x1f6c63387f70fe6))))) (q (q (q (q (w 0x33ca0c8c0e90fde 0x26ac101c45b08f2 0xb4463f897907ca 0x17342cc84a30322) (w 0xdf466e81270306 0x6c27c8965097e 0x23a00dc0ed00ce 0xa843ec406789da)) (q (w 0x25d20c1c7ad024f 0xb4c3b4817d0df2 0x1f6425187c50f9a 0x153c2c1818301d2) (w 0x8ec5f741918036 0x1c143e881910faa 0x3a43e387d90036 0x8560be8a508323))) (q (q (w 0x8de213842d1355 0x6c3828cdd19ce 0x1efc10a876685b7 0xa8431b42158f62) (w 0x9dc5cf845705fe 0x7c444a88af042a 0x33bc3fd446d81d2 0x7fc236845b0542)) (q (w 0x8544aa856509da 0x225445782d10946 0x12fc1cd838f01d2 0x1c1466e8191046e) (w 0x12fa10ac2db0036 0x85216dc2f905f6 0x6460c882db059e 0x2e6a10ac2d31875)))) (q (q (q (w 0xe6c3cb85650462 0x22444d542f9871e 0xbe43ea89a908b6 0xe3c1cd84a3038a) (w 0x17c430487d10f8e 0x8dc25f81910f5a 0x3a466e801b0e0a 0x116c23c8cf085f3)) (q (w 0x2e0c2e180e90bba 0x15ec2b282d10a86 0xe5416d84a30b1e 0xb6e25f838f0736) (w 0x1fdc5c2823b049d 0x7143df42fb81d2 0x16942ee446d9056 0x7c417d82031356))) (q (q (w 0x128c16885610aca 0xe3c1cd819105b6 0x1c1411b84bf05f2 0x85400dc01b19ba) (w 0x6e076801b059e 0x3b63d882d115f9 0x1dfa0c8c2a11071 0x5f43b3420382fa)) (q (w 0x8de0748976842b 0x5a216dc5430b1d 0x3a4220416981d2 0xbee07484ea85f3) (w 0x1242220c0e909cd 0x3a4247448781d2 0x1236074848c891f 0x1392248c0e909d1)))))) (q (q (q (q (q (w 0x3a422244bf81d2 0x111e0748446888b 0x124a221c0e90885 0x3a442a449381d2) (w 0x139e074860a89cb 0x1bfa274c0e9117d 0x3a444a44eb81d2 0x143607487008a0f)) (q (w 0x18822e7c0e91435 0x3a450c45f181d2 0x188607489a08c17 0x21ba31bc0e9148d) (w 0x3a410646bf81d2 0x1b16074898a841b 0x29a2131c0e904c5 0x3a443446c781d2))) (q (q (w 0x1be607486fc8def 0x1e8a379c0e90de5 0x3a412746fd81d2 0x1bfe0748c4c849f) (w 0x2fda380c0e91849 0x3a4652470581d2 0xc6607483188f47 0x266a42ac0e91655)) (q (w 0x3a4343486781d2 0x21a607489e68d0f 0x193a436c0e9159d 0x3a40c9464f81d2) (w 0x16ee07485ba8327 0x1b4a437c0e9191d 0x3a44d946d381d2 0x22560748b1a9123)))) (q (q (q (w 0x2ba2074c0e911bd 0x1112455cbc30a6e 0x2f8c3b348bf8d1a 0x2aec1da48df9712) (w 0x15e4348859291f3 0x186e30d84469277 0x255630c8695091d 0x22f24b7cb8d02d1)) (q (w 0x13c0ab497586c2 0x23ae07388ea92ef 0x1a6a4c5c2cf0f81 0x26661da88fb06de) (w 0x1b3c248838b0b11 0x2bba4cdc3c90d3a 0x150454e49a181de 0x15a4d4c5e10bba))) (q (q (w 0xb3c05440578afa 0x1242054c5dd052e 0x15222bec3bd094e 0x240794917922e) (w 0x25c32e49b38006 0x774117465d8836 0x278620386d49393 0x87e4ed821f130d)) (q (w 0x28924f2c57916b9 0x272431549e783c6 0x2a40f489168c57 0x2a623c84550bc2) (w 0x245e25f8cf90d39 0x1df63be82d10fad 0x118c48b49c982fa 0x55c4238112922f))))) (q (q (q (q (w 0x5360a6808293f7 0x2f4203ec07d02bd 0x4940ab415f9196 0x6c42a649ff809e) (w 0x28261628b9c8a9b 0xd061a0833b12d1 0x124a50cc3ed046d 0x8840454a1b87da)) (q (w 0x13bc41a42218436 0x273e4ef89ce944b 0x13424efccc70099 0x2da420644d18d32) (w 0x291629b89bc881b 0x14440e284ef0f81 0xfb42474a478a2a 0x2a0e1f6844694d3))) (q (q (w 0x1f2a32bc6570921 0xe344ec496f92de 0xeec6754a8d8ac2 0x1ac5e78168953b) (w 0xce428d4ab382ea 0x23d428649bd937a 0xc161828510959f 0x228e28688f51145)) (q (w 0x2f42571c68d088d 0x66c2ad416b82d6 0xf742c94ae9832e 0xa8e16882a295df) (w 0x22257ec2d11755 0xb443b74b1b8052 0x422595c17d0f92 0x11025aac02b01be)))) (q (q (q (w 0x2f42f84b698952 0x45463a876f1656 0x2cac22d8b689737 0x185c0888bdd8d3a) (w 0x2ed401581330ffa 0x17ba5f1cb9b0f92 0x69c16182df041e 0x196446585fd1602)) (q (w 0x2634354869f007a 0x2f7445b8b690952 0x5a4063811108b6 0x1f743c787ff17c6) (w 0x45463a876f1656 0xac0ed87b30022 0x4cc3fe8b9b176a 0x298431d402b8f92))) (q (q (w 0x1aa611d8806841f 0x44405e8c4f0999 0x454595814b0952 0x2ed401481330ffa) (w 0x214e42981689737 0x2ed40148b9b0225 0x5a430b8bdc9737 0x4543b78b2b017a)) (q (w 0x1f2463a81330ffa 0x2f3c14e85fa97c7 0xafc0b4898d007a 0x2f742748617116e) (w 0x2cc30f82050952 0x2e6c22d8be30212 0x2cac3ee878f0ffe 0x4cc3fe81150ede)))))))))) (q (q (q (q (q (w 0xa401587b318ea 0x1aa2015c7c9176a 0x2d40a5808b16ca 0x8c45da80291002) (w 0xa45f181088297 0x1f24015814b176a 0xeec25484cc89d3 0x13a40858b1b017a)) (q (w 0x2cac01582310296 0x4cc3fe81150ede 0x1f245da802918ea 0x52e1658c688057) (w 0x22e02d83df0115 0x1faa274c0ad02ad 0x200403b863b1892 0x1aa63b7802f0316))) (q (q (w 0x1aa458dc5e10c75 0x148c58d46a983da 0x1a8c47a823b0b16 0x16c10783bb10c2) (w 0x200435480890102 0x83e3b7802f0316 0x201c5f68bf10111 0xbc0d8818b041e)) (q (w 0x62c089420f8ede 0x1a8e107845b005e 0x2004354c88917ad 0x218635180b50ede) (w 0x6a417e80230699 0x7b4027805b0222 0x2b443080890106 0x83c22d86a3016a)))) (q (q (q (w 0x31d4017818b1002 0x20c4238110841f 0x1341c782fd0062 0x2b445680fb03f2) (w 0x1640aa815b016a 0x83c0a58c751002 0x1360c5802b0f92 0x18ea151c2a30fd5)) (q (w 0x5641ce86a3923a 0xac30f80b302aa 0x1f24107814b0316 0x10cc1444861809a) (w 0x974430803105fa 0x5541ce804f115a 0x13430f80b302b2 0x1f24107814b1002))) (q (q (w 0x187a026c18b0056 0x5541ce80590d46 0x1f24107814b02b2 0x134014818b0056) (w 0x16435480828057 0xac05a80b30c3e 0x83c63a876f1002 0xae02680290316)) (q (w 0x1762026c0a70359 0xac39c420f8a32 0x6c40da824a8bb3 0x1aa649a850c8d47) (w 0x15ac430ccf9133d 0x1d5414f85d8933f 0x1ecc59584e50bb3 0x2c925cdc23b1637))))) (q (q (q (q (w 0x22241da83b706c2 0x2ed654785dc964b 0x2e6e63a8b9b1755 0xbea5d5cafd0f91) (w 0x173431d4bd78786 0x2f8e1dd86be97bb 0x201c5ee88ab1015 0x1762455c4fb1736)) (q (w 0x1ecc59582df058a 0x2fc658d8baa97df 0x14dc5f882310b21 0x13ec45581b50c76) (w 0x1762455cb9b100e 0x2cac67587b30972 0x17663f58be50776 0x201c2ec83dd1755))) (q (q (w 0x290c4fa45d99736 0x1ce4014802693eb 0x22b4148829f017a 0x1c64482808d04aa) (w 0x1d403482350466 0x9bc117851300de 0x187c0e2832303aa 0x150c46a85370a82)) (q (w 0x1ecc2918bdd1016 0x18244048b9b100e 0x14343598bcb0c9a 0x2c6c5f241d58fd6) (w 0x22b62ca82310647 0x7c40ff81fb03aa 0x1fac5cd88070f92 0x130421c4b1b8bb2)))) (q (q (q (w 0xac53080b70b8e 0x150459a861f05fa 0x202c20a80850a86 0xc0048373008a) (w 0x165438c81d517ba 0x200419182310472 0x201c59685d90fd6 0x2c6c57a85671736)) (q (w 0x8a4191402b9156 0x18ea015c7eb0056 0x148c63e80b791aa 0x1acc4048b9b0f66) (w 0xac40288ad0a1a 0x17645cd88070fd6 0x7561188bf08057 0x17645cd88070b2a))) (q (q (w 0xc8c29b863a8647 0x13aa21ccb9b100e 0x1acc5d844c18d62 0xc8c291802b0a1a) (w 0x10e440187b3038a 0xadc24e402b8bb2 0x28a424f43238b52 0x150c31d44398576)) (q (w 0x219a2d4cb9b100e 0x1d5431d85dd08b6 0x1f2459585a90296 0x177422d88548297) (w 0x2eccb2b0c76 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,156547503123609431374476603121202731696160),(13,1094496220117393614),(21,133055269748822),(25,4888595568657767060404891605606545),(32,12175256455500821782571),(38,950359037580492934),(43,72845898136035275971076235),(47,111611974123661),(49,2170445636063934524385666412019729),(51,1058456975589851235),(62,544756790596415182150296567953),(69,72845344589573134576918664),(71,1058470170803519626),(77,8117414157133615882380),(84,75264487744112170787610774),(87,64383048328715367900954771),(88,8117409665079062012051),(91,8597146608731983495254),(116,136354878382214),(118,113262248509494),(122,963870386419859607),(124,12618090910408166268998),(134,7969808679346547925142),(144,34457706651298199509360650),(145,720663362091008147),(147,16644522039),(154,8523413693780991590534),(159,837756402579759239),(162,25942769225122153660684405521167819130019365756954),(165,9003060564343867752534),(166,66800826099905187521110152),(168,547234787032963468406331416712),(169,121508719665298),(175,381),(180,1288047087694594070),(181,63779392602162),(182,11031603344631304355874),(189,86871620321313),(191,86871888756769),(193,16644522166),(194,10201727009),(200,136355548889143),(201,1117019163707097209),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,111234457600773039487164461),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(221,194621209362531),(227,255045873673483131460744527882),(228,10847144912192706764806),(233,100066833784966),(234,117659959435350),(235,856725236946700783730016108570),(236,126456052375686),(239,7302553858654636807934968194465862),(240,34714767381635269648369680022214137009249253130274),(242,9187564044875917443254),(243,1040418382992457758),(251,1342130966025822218),(256,102266125508746),(257,136350046027809),(261,9187564032779745624237),(262,5905973277),(263,9187577554025263595719),(266,100066161770529),(267,129206173802669),(268,1067478468093370536),(271,1121528813870252205),(272,7674696810111240904840),(283,50583642456090),(288,297140974715081604424039538722),(289,1044921980941951006),(294,16107577488),(295,3221569574),(299,1378131176279400466),(300,34456821063449881121734662),(305,517972787932479526),(308,837769598330101906),(309,1089971177462849682),(310,1089973376486105234),(315,16644489368),(316,1585333594590093344),(317,63140763971218915807341201539184787522),(319,1117024664621293736),(333,15089981642828597788706),(337,117661570130006),(338,136353804386393),(343,7600900817820719300686),(365,1121528814205796521),(375,14794739153262386675778),(380,1540279456911474758),(381,193519952724000),(384,297137346941367964621597106216),(386,13208337187768711700553),(388,1540279456911450119),(389,12027664488512367419398),(390,12027736546106405347334),(396,544997684231733327),(401,9039999091788108751027),(414,1094502817254269082),(416,1058466323519627465),(417,16711819465),(419,1094495120404390089),(425,12483543073),(429,12175256455500821782538),(430,12175328513094859710474),(431,8597218685024632193230),(444,8634062630277010899082),(452,1094503917571096746),(463,1053925882802675799),(469,7674768884197953249416),(470,132506856317129),(473,113804889907271),(483,9187577560622870315189),(499,2028466291749516060052333485178886),(505,916177787583101432530488442964),(506,12470512453119216607250),(507,12470512453668838203410),(518,599232500292505204447992463560),(528,70730204169238078947467402),(538,465519862336850895076083253388),(540,579422437386157457088412221594),(544,193520221224992),(545,1540279456911474710),(546,1540279456911376406),(547,1540278906820018198),(550,1062978719843827884),(553,68916704763853643288092819),(563,133605830647955),(566,1080990366620844071),(577,136354006220952),(578,819754099772031030),(579,1558296054712582170),(582,1558296054712647754),(583,1558296054712647706),(584,193520221159456),(585,1558295504352788506),(586,128657693171867),(589,8117553796212875042955),(597,119859250954333),(601,15052993575241854238749),(603,1842038774759399458),(607,193520221225040),(608,359),(609,113812742299787),(611,7785373756),(612,193519885656144),(613,1585329197348552721),(614,3394561215127013769238),(615,9187568539678377894089),(616,15827788350986566361114),(617,1558295504352436253),(618,4243233078744013463607),(619,26599578080272879938953242),(620,136350045495326),(621,175934544412704),(626,3221487645),(627,3984911101120263831612),(628,66496823744058005826723980),(629,420),(632,194620672491619),(633,194621209395299),(634,16242262243),(636,15705358563),(637,16242229475),(638,10551929453568162258970),(643,428),(644,16175112400),(646,424),(664,931039717331005828323848421448),(665,13282196222757367775272),(666,891425031574052344718489354278),(674,8892357580805170086086),(676,1080992019110232232),(677,1085492868750631110),(678,1117024664621220021),(683,1914089222441812010),(687,1067482318263410859),(698,14905473674646081077292),(701,1058458625931436205),(702,1585317101915709472),(703,8892384613399460028624),(704,131957301805228),(706,1058472916629209118),(712,1121528813937098924),(720,125908511481958),(724,1049456373136695382),(733,136355549855927),(734,508965587939459104),(735,13724918087124272185396),(740,134706416484532),(741,136355885252788),(743,846853145309220565352855535686),(748,12987606823860561428509),(760,17594266632214),(761,14351864145614343323654),(762,1035945575932575878),(763,14499438098204019736582),(764,14647012050793696149510),(765,14315123789751604543522),(766,14942159955973048975366),(767,15089733908562725388294),(768,15089887040847405711394),(769,3449143),(770,176479200444520),(771,3514655),(772,3547439),(773,1504253408134668358),(775,163418362162067680691423887366),(776,3350811),(777,3416349),(778,3514653),(779,3383583),(781,1292580927314640918),(783,963869287847886934),(784,9187564043217320509472),(785,277331515939561726010775109666),(786,2434136767347830231678982132613144),(787,3187015),(788,990912324880752787),(789,6125540270295956658547411164413986),(791,3186987),(794,3350827),(795,454634856505781752285016908601761049657410),(796,3481903),(797,136353804632150),(798,3186995),(801,3350835),(803,1121528812594897041),(805,2810167),(806,3547447),(807,4464630030378300047392),(810,118211393175753),(811,176477790928928),(812,3547457),(813,118761685926023),(814,16617236416925606785221221818539524102),(815,14647165200672710262850),(816,3285329),(817,3318087),(818,14942313105852063088706),(819,15052993570294320398402),(820,1085496716705276043),(822,711649014735487006),(824,3187019),(825,136351656951838),(827,3383631),(828,3481935),(829,3514703),(832,1035908187906162790),(833,3187027),(835,188030850195478),(836,136354072559709),(837,34760011924706101771370518),(838,3514711),(840,129206173704365),(841,1630365194696540234),(842,3416411),(843,113261912719438),(844,3514715),(845,1089951383434608754),(849,16107610289),(850,3023201),(851,1080944184179867760),(852,363),(855,941365585442832528),(856,3449191),(857,3481959),(863,5906235424),(864,3416427),(865,98416425255046),(866,62129588469840),(867,63779392733266),(868,75264524655624065786445995),(869,1824012830908153922),(870,86871821565985),(873,544997684231667760),(874,1040449725517127830),(876,8634058125027982229642),(877,1085481323207401670),(878,3416435),(879,3449203),(882,1116972981198831736),(884,3449209),(885,127008023109834),(886,396364600662482975),(887,1499166),(889,66528171753532),(890,10604380193),(891,544999334170386520),(892,7785513052),(893,118211460325511),(894,62129588273200),(895,50032946708506),(896,409875396994261017),(897,4243215057748501389391),(898,7583793184),(899,15369224225),(900,131951999713392),(903,1026919683100868776),(909,119856431865872),(914,133050571571231),(919,684627416971264024),(927,1040456872678252694),(932,1080977172481056822),(934,136904768684149),(946,121509995208909),(954,19109680895795185690677187267669344262),(958,16241279006),(961,819735405792378934),(963,102264380407942),(964,129206643695786),(966,927821796849270862),(968,14315123807345938333762),(970,981864992377716826),(971,132505983885488),(972,601708682971479263127449272524),(974,117112015798416),(975,70726329902555008782991400),(977,63779258589276),(979,262473514573408822846990909467),(981,120410483581133),(1009,932356187030601873),(1016,927840490828922958),(1031,12483739769),(1038,1035926881885814886),(1043,1116991675178483832),(1054,1094495120471548102),(1055,1504246261309063238),(1056,1504264403250921542),(1057,196819561537603),(1058,8412701696994047139979),(1059,125359158403281),(1060,13893189713),(1061,13893189833),(1062,126453501706271),(1063,3383655),(1064,2941249),(1065,1445673074652561430),(1067,129206509478033),(1068,1094503917638443206),(1069,128106997817542),(1070,1026940026482163865),(1071,1657386792527921231),(1072,7785513020),(1073,972895730300936330),(1074,2892063),(1075,5905842205),(1076,126034796857422979273547858),(1077,50033148035103),(1078,4169432583403485921312),(1079,62128313196576),(1080,8412701700842472407194),(1081,1121528813870399654),(1082,279807395206457740615961870370),(1083,7969808679346547925128),(1084,1058466873409683663),(1085,968389932254576791),(1086,74962330121229603585056975),(1087,118211393175687),(1088,1026940026280878283),(1089,1026940026213753030),(1090,113813212455110),(1091,72846267160992591470190726),(1092,1026937277300465809),(1093,8412670174545636294795),(1094,3547423),(1095,1360143716006101034),(1096,66196141802109452939427862),(1097,13893156945),(1098,3394610785512663367712),(1099,13960339527),(1100,8412670174545569169553),(1101,1040450275608043655),(1102,1058470171944542378),(1103,120410416398475),(1104,8966135548799832473746),(1105,544997683292143664),(1106,1094477525801844870),(1107,118211527385238),(1108,136904768675993),(1111,3514721),(1112,3121473),(1113,927841588460568607),(1114,86322065752154),(1115,3383643),(1116,2892123),(1117,837756952402681990),(1118,1040449725382910154),(1119,1932092624492609558),(1120,968391031765778567),(1121,3449175),(1122,65889777709046191922167814),(1123,1117010367546597430),(1124,2892119),(1125,3416445),(1126,132505043869767),(1127,1094504467595583658),(1128,3246987288378746650656),(1129,118211460325577),(1130,9187528005075795230806),(1131,8670893046035924484235),(1132,990912328639307915),(1133,8486484121853924925523),(1134,1053962173465280650),(1135,963870386419859479),(1136,8633787858466026315806),(1137,1094498968963571890),(1138,1094498968963571893),(1139,411077715929231053555777610326019267510278),(1140,1117026313418997970),(1141,972895731307700371),(1142,118211795427475),(1143,132505111175335),(1144,2040037),(1145,1085489020795486384),(1146,3481969),(1147,131957301846188),(1148,1085496168627699919),(1149,127007553347719),(1150,6494024117452704669832),(1151,1035947773277192231),(1152,130307833077932),(1153,990912329109119178),(1154,29922832695026112912244742),(1155,264949393987766173110248816646),(1156,1116979576859156510),(1157,136355146186807),(1158,4169446096401391386672),(1159,114363102060679),(1160,1085487920612253835),(1161,16644243511),(1162,8929282597998271348871),(1163,66526628208720),(1164,8855495622802609111210),(1165,1085492868750647503),(1166,75263159357832243644145800),(1167,1612345298024710199),(1168,129206509420683),(1169,129207784136843),(1170,129207314800838),(1171,819735405792378905),(1172,73450582456316567458594962),(1173,8929206034605582499975),(1174,1040455772025569414),(1175,986406529451647123),(1176,990912328639144083),(1177,963870386017198219),(1178,3481963),(1179,1103514963975757970),(1180,132505044328583),(1181,1085496716772851885),(1182,1058466323049865370),(1183,16107307057),(1184,1711429987989159996),(1185,972895730905194646),(1186,1094495120404332698),(1187,1657386792460615728),(1188,8412710711340798935190),(1189,119856968712247),(1190,8966144560948835467414),(1191,74962293209726508034818248),(1192,968389382498336903),(1193,968361341193633816),(1194,1292583676697788442),(1195,720663362091008139),(1196,114363102093451),(1197,16711876713),(1198,977398780709625990),(1199,1657386792527913033),(1200,1094495120471548054),(1201,8412683683694915035271),(1202,133605831188693),(1203,1094498968963555482),(1204,1058466322915647686),(1205,1040455773166624934),(1206,100065222246431),(1207,86446239720617418101612566),(1208,120410617782426),(1209,1094498968694874259),(1210,8523382168583667310797),(1211,66496823744058005491163275),(1212,481935743771099215),(1213,6107578442),(1214,2028466290842674116885172300431366),(1215,127007620407462),(1216,1099011915513651410),(1217,8117553796213143863435),(1218,7674741838960152158348),(1219,1121528813870252208),(1220,3247018814125625311254),(1221,133053457252406),(1222,190221619118106),(1223,13892198475),(1224,32039412254177977467813894),(1225,133605831123122),(1226,13872496542762075299913),(1227,1085496168627699916),(1228,73148535468849800378728562),(1229,1855545174051389472),(1230,6107627552),(1231,63779258589244),(1232,972895730905047175),(1233,119861331779735),(1234,113812741693515),(1235,113813010128967),(1236,9187564041576375804108),(1237,8486475169637500305608),(1238,202317723697231),(1239,1842027227269890082),(1240,134706416558269),(1241,963857191877664907),(1242,136904701575337),(1243,1121523315976364201),(1244,1121529913046130869),(1245,73450914556265487358607560),(1246,8560329705974331482318),(1247,1040455772629557383),(1248,1121530463808970968),(1249,129206576603275),(1250,1058466873409683661),(1251,1040450275608510671),(1252,16241279009),(1253,297140974714950986839901093940),(1254,132506923425997),(1255,75264524664632914107597007),(1256,136905573965977),(1257,986403780672577675),(1258,108208048433055081740124230),(1259,73752592536779443454320793),(1260,8707921672962785788108),(1261,1121528814205984976),(1262,9187573055923462799573),(1263,7674777890847049482379),(1264,8523382168583599734931),(1265,128654740119690),(1266,9187564045425672847533),(1267,36271648864101102147436578),(1268,579425459663930110651060027592),(1269,1080993118353596618),(1270,12617969311018801094687),(1271,1080993118353457354),(1272,2434166482744992868098160277864488),(1273,63140682836628136580608174587552268354),(1274,71032804604059206840443037),(1275,2068998919981883390543564107759622),(1276,8855495625552529318092),(1277,4624906896931827901477658102431880),(1278,12618090908207934595091),(1279,66496823753066854013345931),(1280,972895731106177177),(1281,1711431637659377756),(1282,8929206035155875692742),(1283,1094495670428688586),(1284,175929444007965),(1285,9187573052624927908041),(1286,1040450275608436886),(1287,8966203116541158547657),(1288,1089992620221554834),(1289,14905419605058649391138),(1290,74962366992199753001500882),(1291,1094504467595583690),(1292,517964540790104090),(1293,12765664862997775466522),(1294,1058466873409249419),(1295,990912328638914717),(1296,1085496717980950733),(1297,968389381894381703),(1298,9150638968851158327395),(1299,127008761258150),(1301,136355885252797),(1302,616566986015657720641381187614),(1303,1040450275608019079),(1304,63475173277808086433841299),(1305,8929215044004330766538),(1306,12618090910408166268950),(1307,136905506881717),(1308,8634067138824709456011),(1309,8855495625551522644155),(1310,1085496168560664777),(1311,118761684885527),(1312,1666466566462398514),(1313,1026942225773822109),(1314,75264524642109967228846280),(1315,108207789899354949592866886),(1316,262473514573395310948597170186),(1317,1247046469598402444110914919839952431605977935049799202810015844524104),(1318,1044962122311057576),(1319,1085496718383489169),(1320,1585329197416046624),(1321,1085496717980852429),(1322,108207753172555520635887714),(1323,1121521666105204940),(1324,8670987640872774353051),(1325,1121523315976560841),(1326,102266662387880),(1327,8560329705974532849870),(1328,1121521666105114777),(1329,136905372786904),(1330,136905372664009),(1331,1612398074918617126),(1332,12765664863547799822362),(1333,1085469776858718353),(1334,1612416766616059942),(1335,108208048433055081739894822),(1336,1117026313418735794),(1337,136905372663977),(1338,7969754636150751019153),(1339,97318256050320),(1340,1026941125456904346),(1341,120406858768467),(1342,1094498968963309715),(1343,130306826453197),(1344,8855256877040266960950),(1345,12618090910408099020822),(1346,6494033124652764766344),(1347,8523422702080295076047),(1348,129207314809039),(1349,1049465171377447046),(1350,8707921672962785812686),(1351,1058466323519676623),(1352,13208386729564038815782),(1353,8929215044004330725581),(1354,71335294353922738880110792),(1355,136903694917813),(1356,4888642609170149545734679540662426),(1357,113812741775442),(1358,14026506272),(1359,1058471271456170138),(1360,13208918209852317950050),(1361,65894353330339971014918343),(1362,69521204585161304847884436),(1363,8412701696994047139994),(1364,13208337187767973437495),(1365,8486430102296889712670),(1366,986375190215745566),(1367,16175112368),(1368,1026942225639629000),(1369,963203791195346234260454613018),(1370,1121529913046376658),(1371,1121529913046393045),(1372,1094495119531794579),(1373,1085496168627699915),(1374,9187564043225576104141),(1375,130306088231117),(1376,75264524655621865488376012),(1377,1094493471136538771),(1378,136354006221005),(1379,9187577560622870315190),(1380,132505044304017),(1381,132505849684173),(1382,163424407602926079720237907974),(1383,369),(1384,8892389092256384262289),(1385,127007486197895),(1386,1089990971155439762),(1387,8929264587998345420939),(1388,1044962120431968425),(1389,9150666051479267909830),(1390,1067478470241165512),(1391,1589832797848731696),(1392,1117026308049682566),(1393,1932092074401251350),(1394,8966104026902922125513),(1395,72846340947973834312122568),(1396,199018785882147),(1397,614091710584585833374241325254),(1398,116009685147786),(1399,1085497266461343889),(1400,1751958532116537354),(1401,262473513392650549699564290058),(1402,129207784546474),(1403,8892267487368991449233),(1404,1026938926433222791),(1405,113261911916575),(1406,117660294709334),(1407,132505044336785),(1408,25502122037),(1409,1747451634491203618),(1410,122407096840658888262115334),(1411,1819509228529131554),(1412,13825720464),(1413,133605831155925),(1414,136904768463029),(1415,1094503917571219669),(1416,981904030141407378),(1417,129207314800841),(1418,188572150399007),(1419,120960977551507),(1420,7674773372954039386248),(1422,601709892008019875145216278732),(1423,601707171482019217629267410998),(1424,1121529913046163637),(1425,62871780391747587306209334),(1426,8523422703179605336209),(1427,968388282987135111),(1428,1080993118353195178),(1429,14362001441),(1431,202317723697256),(1432,1058472370632253579),(1433,1089970077414260850),(1434,128103306305670),(1435,810742502202261534),(1436,1085496168627437740),(1437,1094503917571063974),(1438,1094503917638443174),(1439,995415378779332754),(1440,1666447868389384290),(1441,73450730012249808406995078),(1442,14631010397),(1443,8486321992267675230262),(1444,2028466291749516073564784185065478),(1445,1080992564033462302),(1446,65289927304997658451706002),(1447,13651113095330339184727),(1448,124806650757288),(1449,6752197464743073595478),(1450,6752269527285920596103),(1451,1085494518957547689),(1452,8892141388778314014750),(1453,65289410570967669760229521),(1454,1121528814205984944),(1455,7490215850328657715346),(1456,86871619592222),(1457,1085497266528452713),(1458,1085492868750647441),(1459,990912328639144093),(1460,193520154116128),(1461,1026919682631073959),(1462,134706416476340),(1463,12282216478),(1464,119857371389982),(1465,1094503917571219657),(1466,1116992770998689846),(1467,1099011914909573335),(1468,1094495120471548039),(1469,990912328102273181),(1470,4219186909172772648747843791757342),(1471,1058466323049701515),(1472,1094495120404078731),(1473,1026919682631098536),(1474,1035941176207327271),(1475,954879131560116373),(1476,963870386016215063),(1477,136351656951841),(1478,837755298705039387),(1479,963872585443115031),(1480,8486186851288941322263),(1481,12483543184),(1482,1117019163639873575),(1483,1085495067438088337),(1484,7969961829223145488518),(1485,117659958911062),(1486,175929444237344),(1487,968367938397724810),(1488,837769598330101899),(1489,8855373998671816433804),(1490,65289927304997659861041304),(1491,1067467472507240593),(1492,6936696433977169379421),(1494,129207314800721),(1495,11143175551486863441958),(1497,1837523629790265410),(1498,9187577556223749955791),(1499,1094495670428459155),(1500,7453326872378002735243),(1501,1058466873409659027),(1502,8560329705972183736487),(1503,1040450275608486038),(1504,8929291605748087439565),(1505,136905574195431),(1506,1085496717511073962),(1507,8966135553199758000274),(1508,1067482319001608397),(1509,432),(1510,4026925088),(1511,117570471175457090184601610),(1512,416),(1513,66498926925102680015872140),(1514,1121528813869506649),(1515,1585329197147611168),(1516,1612416773058781222),(1517,9187564045425673085073),(1519,990912328303599755),(1520,1823994135250722834),(1521,14026473504),(1523,71032804635591001771688075),(1524,8670996659618042208442),(1525,136353804664921),(1526,8892294512816187121750),(1527,11806880077559659937840),(1529,66497856761726133561598092),(1530,1044962121707233446),(1532,487304290122605574901487157182466651111458),(1533,65289705903524282327285908),(1534,222849155601896803509655912454),(1535,517245814935963457858698799387290766811170),(1536,66497856824778177679360139),(1537,208914994651196),(1538,113260167282749),(1539,13208332681419566997559),(1540,136903694819497),(1541,1121528813870096557),(1542,10604445729),(1543,14942272563556993196059),(1544,133054732320799),(1545,136349106503711),(1546,1121528812259319953),(1547,113261912768566),(1548,131955220676639),(1549,72846304000435343800713398),(1550,1080993118353596621),(1551,1085496717980688557),(1552,8892357563211104788625),(1553,12618469225971206258775),(1555,15052930516600733884422),(1556,136351656837136),(1558,927828394455941254),(1561,1558304301049831450),(1562,131951865233469),(1563,8855419025868774957083),(1564,66526561099808),(1565,13825949854),(1566,12483428383),(1567,13825949727),(1568,1080993112984207494),(1569,100066162319390),(1570,8043744286519219970071),(1571,7674768860558251925640),(1573,12027736552154121953286),(1576,30226576909058900492615714),(1577,981886983952621703),(1578,7674750846159474008204),(1579,66196547657538609962229900),(1580,6678442016945168629896),(1581,7674566196924947456136),(1582,9150548929847785488473),(1583,136353267761183),(1584,10470162465),(1585,1612413468081176614),(1587,1080992567254687822),(1589,136353267761230),(1590,1116992775227015336),(1591,66498779238544706291048588),(1592,75264524660127115456929945),(1593,282282369144097637601349091334),(1595,1026919682966642856),(1596,1049464069583937707),(1597,102265050636319),(1598,13208386729564038815799),(1600,126454441230415),(1602,128652524994591),(1603,131955221053552),(1604,74962256293718160368271494),(1605,981883686357368922),(1606,8855473044873370263623),(1608,75264524642109967430238414),(1609,136349911810141),(1610,113260167405646),(1611,126457662455839),(1612,1117026313419038930),(1613,8154384211972057038987),(1614,1058470170803527819),(1615,121510666338513),(1616,1022435325195247754),(1617,126457193234599),(1619,1040455771018895529),(1620,8670987639219748421766),(1621,1080981568514555993),(1622,117660227666009),(1623,8486466158036507517062),(1624,53198934889711963091337350),(1625,1117024663345430617),(1626,75264524655613069126918348),(1627,166033839439910),(1628,12483493921),(1629,119859250397216),(1631,12282167329),(1632,133605495578802),(1633,70730204155700334916419614),(1634,66497856761726133561598091),(1636,119857371365409),(1637,5792966772361025167496),(1638,128653464518689),(1639,981870486713802783),(1640,56825306493165181198278796),(1641,10604478497),(1642,113260301500449),(1643,126454441230369),(1644,711649014735487009),(1645,6174736416),(1647,203417369329699),(1648,136351656837153),(1649,9187573055923462799541),(1652,75264635376620353927921863),(1653,6174670880),(1654,136354073067610),(1659,8412683683695116361863),(1660,413),(1661,119857237147681),(1662,73450582442805770187129014),(1663,65289927079803932852248712),(1664,1080977170870444062),(1665,1117010917302984855),(1666,1657386792259289121),(1669,1035927979517337616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17045d9829b1015 0x8c438c859316ca 0x154c181822f00d2 0x1ffc0e285130a2a) (w 0x182440087dd0f1e 0x15a428686b31796 0x17ac2f680b70ade 0xac3d98cf90de2)) (q (w 0xaf42918b9b100e 0x2da181c14b0b6a 0xe3410540b79736 0x187c17e821b042e) (w 0x18ec2a185410b82 0x2e6c4038801100a 0x85e0a582850056 0x29c4118891b0415))) (q (q (w 0x2f343f5861f1326 0x153c18185a909f2 0x2dc28782b1042e 0x201c01588011656) (w 0xa1415e87c91736 0xd9c5bd40b78296 0x29843aa87970297 0x1f2440085dd0bb2)) (q (w 0x1ff44578b9b100e 0x13b4289899d0d6a 0x2cac2ee8ac708b6 0x235414f8739038a) (w 0x2e6c01585230c76 0xe6411342178f66 0xbf40fd85790416 0x20042e185c10c3e)))) (q (q (q (w 0x2dc3e4802b042e 0x18ec40385410a86 0x4140ad420b9736 0x4cc521805d02ba) (w 0xa7c3aa82fd0e72 0x17742ec84251622 0x1ecc2d785ad04ce 0x187c2a080b71002)) (q (w 0x150c01587c91642 0x1c6202ecb9b100e 0x2bf205bc2390c8e 0x150c30f80b717de) (w 0x17045cd87c9100e 0x2c84328869d00ba 0xac10584f919f2 0x18ec40385370f92))) (q (q (w 0x1304289405d9736 0x2bf205bcb2109da 0x23540e280b717da 0x148c3e4802b0f66) (w 0x18ec5cd880700ba 0x2bf45cb82a28057 0xac3e48b9b100e 0xdfc1ad402b83aa)) (q (w 0x1174230866680bb 0x57625c8cea816f 0xc1c0eac8bf0a0d 0x85e2db86f88417) (w 0x2ac2113c3e705f1 0xa161da83b70676 0xa8e24c8b5f0939 0x156a181c17509c9))))) (q (q (q (q (w 0x31143b8435b8d52 0x92a07cc0f9088a 0x273a125c1ab0352 0xdb45f343e78aee) (w 0xeae1c683aa8933 0x43a2a9c09f0c51 0x62c5ad45a9805a 0x17ae1788cf68bb3)) (q (w 0x5522f6c0df16a5 0x5240a6461f8256 0x1f603f807c8293 0x1bf203fc84711e5) (w 0x22c4601414d8786 0x29ec221462985be 0x18ee27588c319b6 0x2a0a354c23b128d))) (q (q (w 0x13743d14719860e 0x10a420946c58d8a 0x7be0f78b188e73 0x1fda3aacc3505bd) (w 0x1ce42ee478f8476 0xdac2b2479795aa 0x1fb411d86288f67 0x4bc4bb46298fee)) (q (w 0x1fae0b98cd30dea 0x2f0a3fecad712d5 0x279a400c6470b82 0xbdc36c480b866a) (w 0x22ae2e18bc290ab 0x32ba456c0a5033d 0x22141dc48b18006 0xeda45fc2fd110b)))) (q (q (q (w 0xf9417c48d59946 0x16a653085a891e7 0x11024e7c889076d 0x118c17d4a2988c6) (w 0x23ce18388f294f7 0x862541c0ef15f1 0x6244ff42198a16 0x27fe1cd8bc08a17)) (q (w 0x260a51cc8d91471 0x2abc03f48d991b2 0x1426284857e80ff 0xca2bfc1790e01) (w 0xb9432e403385e6 0x3e621d80f88cbb 0x2ffa172c2e50ee9 0x17340c942d785ae))) (q (q (w 0xbd617a85ea8327 0x16a2019c3e10065 0x38c05443e181be 0x38e23c8b788153) (w 0x2ff22d4c34f1081 0x200448045eb8072 0x218a380cb5d130e 0x25ac18d8003150e)) (q (w 0x2b741da4775826a 0x4545d448019096 0xdd2480c493091a 0x10944d44375871a) (w 0x2abe5b88cea9307 0x2762558c5c119d1 0x31e42c74ad78b02 0x2bd42bb8a8d0b26)))))) (q (q (q (q (q (w 0x1cec06087b495bb 0x18a603b862895fb 0x16ca58ccba10401 0x189258dc40904ce) (w 0x1454289832f09fe 0x9c412c48439086 0x334a5a9c291165b 0x1efa5adc17302b6)) (q (w 0x21bc41c41918322 0x2e6e06c8cca96bf 0x2aa5d0c85d19fd 0xb143a840ab81b2) (w 0x2eae25487ec9753 0x1d925d8c30705f1 0xaac0d34765872a 0x12825e0c6250cca))) (q (q (w 0x1582508c49f1422 0x2f761b182f71002 0x2f962b082190acd 0x111a422c36f1089) (w 0x1bd2325c2910c96 0xa942214be785a6 0x2fbe64687f697db 0x2fc63dd80d10eed)) (q (w 0x2b9e216884715cd 0x110c3dd80c50e81 0x211c1424bf79762 0x2ffe1e187d4850b) (w 0x300e27b89b517c9 0x16ca1e3c5c3078d 0x1274361809f0346 0x101432d837308aa)))) (q (q (q (w 0xb9c6394c25940e 0x30be6038c2b8336 0x20fc1c082e30c6d 0x18de1e38be485c7) (w 0x2eca618c93f1799 0x30d622082fb077e 0x152a0a2c3330289 0x2b430f4c45861e)) (q (w 0x14dc5738a628c3f 0x313648587bc9893 0x5a25c6cb8d0f95 0x2fbc26b495592aa) (w 0x1dec0ba875c89af 0x1d7611d858882eb 0x93610e80830499 0x6a5afcb5f0ff5))) (q (q (w 0x61c3934bef928a 0x2d0e0028b42989f 0x31961bf83870aa9 0x31a60f181dd0a25) (w 0x31ce5ae8397130d 0x2ed21f3c2f707cd 0x119a5dac91b0b82 0x11cc22a4c7589ee)) (q (w 0x218c5134c7987f6 0xc5627b831516e6 0xfec4c98b0b1731 0x289e5108adc90c7) (w 0x2b763e984ef0fa1 0x1afa5a3cb470f79 0xd0417e4b9988c6 0x2dcc17e4c7f951e))))) (q (q (q (q (w 0x36c0b84b73961e 0x2e4141815a9907 0x21e205cc009009e 0x2a7c1ff813f1486) (w 0x2b3c2c5413f85e6 0x2b3e212810a8507 0x216a646c2c50eb1 0x2d3c3ff485b8626)) (q (w 0x141427f880d1042 0x200c53d882e8fff 0x2d3e3698cd69007 0xb32647c17d0ef5) (w 0x1bd45ad80290442 0xe4c6298cbb02e6 0xb3c16983b506c2 0x116c06f829704b6))) (q (q (w 0xb4c37a8be28443 0x88622d822107ae 0x32ea651c363011d 0x6bc1668ca596b6) (w 0x1bd465d4caf8a92 0x32be65785931842 0x2e4e2c98c211725 0x2e4c3ea86c50fa5)) (q (w 0xe341c98c53195e 0x148c17883610722 0xa0c3ea46c58b6a 0xeec1eb891b127e) (w 0x26fc65186c5076a 0x17842ee85230b4e 0xc169825b0442 0xb3c06f829711e2)))) (q (q (q (w 0xe4c652422185ee 0x26fc2a483d5076a 0xb3c62982f109ea 0xd8c3c483b487ab) (w 0x176c2ee845b07aa 0x6d4140827d0402 0x8841368a930362 0xa5c00182d3000a)) (q (w 0xbf2110c2cf01be 0xa0413685c110b6 0x88453085e10bba 0x37c14b88f1000a) (w 0x53c0884221859e 0xbf4262834b07c2 0x17742198a6101be 0x8843b28a610bc2))) (q (q (w 0x10dc17e414f91e2 0x43c110c3430bba 0x235444288f114c2 0x940e581d101be) (w 0x1bba087c14f003a 0xedc17f84450186 0x1ccc65686bf0776 0x141c346810f0f92)) (q (w 0x8ec14140c3859e 0x9b64788a56829f 0x30e4788a830185 0x43e08784791341) (w 0x2c9a061c0c3197e 0xc744b188890756 0x5cc16987070052 0x1f213ec0df1182))))))) (q (q (q (q (q (q (w 0x222405a810b085a 0x2a1402c821b0106 0x2d4189847e8217 0x72c5aa8a75004e) (w 0x1c1c62c810b000e 0xa413e82d319a6 0x37c061817317ce 0x72e2158ace8217)) (q (w 0xb6189802d0699 0x254213ec23b10d9 0x42c65f428181de 0x28c04f893c8217) (w 0x10a41b28544852f 0xc4e47884511352 0x25641b2805113bd 0x8ec45186be80a3))) (q (q (w 0xd3664c865a8697 0xaa415685d303c1 0x24b422788a083c3 0x2dac5a8887287ab) (w 0xf865de851c87af 0x25ac09a802115f1 0x1c1e23c8a008d8b 0xbf43b2c5c10bb9)) (q (w 0x11c41fd89aa8f13 0x19dc41f485b85e6 0x6244ab46778d3a 0xc6c2d088be90db) (w 0x228e45c848c8b43 0x22e64e383fb0b41 0x1142107c20f08a1 0x22fe52b82fd1562)))) (q (q (q (w 0x2306228851919f9 0x16c428c80a108b1 0x146458d45ad8b5a 0x16b42eb84511182) (w 0x230656f84908b5b 0x1d1c167829f0f81 0xb3c13547478fae 0x16405680b30872)) (q (w 0x62c099815b02b2 0xc422d81508873 0x12ec5218cdb1112 0x62c54f84390946) (w 0x45c2f941518266 0x262c14e85fb1566 0x208c0a8875f0582 0xaf428386070e8e))) (q (q (w 0x1c4035870504ea 0x27243f380770ff2 0x45e3eb88210f4a 0x10e62f880930925) (w 0x202439f80a90b75 0x2f406380c90f82 0x2724411811b0be2 0x92a054c8170e8e)) (q (w 0x224016824b815a 0x336c018845b0226 0x13c20b84a505fa 0x148c5d1866700b6) (w 0x1d742c3818b079a 0x81416082110ebe 0x1d1c41188210fce 0x143447a87050b06))))) (q (q (q (q (w 0x272411d8cf91336 0x2f0420f8a02805b 0x21ac5d78333016e 0x7741568b690952) (w 0x141c457802d034e 0x2f44465850d0c72 0x1c1413a8cf91336 0x1c403585ff102e)) (q (w 0x45c0548be10c66 0x1f9c2c180770ff2 0x1e9441089c90476 0x105c19b8790805b) (w 0xeec44482830d7e 0x45c05485f3005a 0x1dc03580710ff2 0x160c11d8cf91336))) (q (q (w 0x208c41087e70f4a 0x46c21c402d9392 0x20ea054c5070d32 0x2a9423184370bba) (w 0x24e437d82fd1012 0x24441b089990d36 0x208c04680a9102e 0xf741da834f076e)) (q (w 0x27243a3802d106e 0x5443eb411788b6 0x12cc253875f102e 0x208c41087e70f22) (w 0x27245e682bd0e8e 0xb0c0e3884282a3 0x118441d8a63105a 0x544174846b066e)))) (q (q (q (w 0x107408b85f30bfe 0x3f424886bf08b6 0x13ac3588507115e 0x9d43a3802d106e) (w 0x1f9c038806b179a 0x54641087a51392 0xc7415081930f81 0x3f4404846f0636)) (q (w 0x16fc37c41dd8e8e 0xbb41c381dd1452 0x272419984dd07a6 0x7761d18507115e) (w 0x110434684a90b9d 0xb064e48507115e 0x71c27982110ab1 0x20b428a8511045a))) (q (q (w 0xcd416088090636 0x11041c283d305d6 0x19f4347868503ba 0x17cc00086ab0dc2) (w 0x141c457807b17c2 0x143449a84eb0d62 0xbfc1da834f0746 0xb441b83dd076e)) (q (w 0x1c40358bcd04ea 0x20843d289c90fce 0x324222407b82a2 0x244434d86fb1012) (w 0x2340548117102e 0x141c34689c900f6 0xedc17f83b5069e 0x1ee016883707ba)))))) (q (q (q (q (q (w 0xfdc342806b0001 0x106c25487e70f4a 0x111417c80c9019e 0x11041db82ff0d1a) (w 0x45e4e48507115e 0x54634d88ed05f9 0x12a440b891106c2 0x45c404831d061e)) (q (w 0x22bc4e488230882 0x1d1c1db83b50a0e 0x45e016883707ba 0x208c18e830f02a1) (w 0x43c52341518e8e 0xeb441683290a46 0x118c41d89871576 0xd8441981511012))) (q (q (w 0xbfc1da89111512 0x43e1ee8747076e 0xdec164825d1531 0x16c027869b1666) (w 0x2240438029005e 0x4643af818b15ee 0x12a424387d7022a 0x8c408b810f102e)) (q (w 0x1d1c1da834f00f6 0x13ac35885070d32 0x3044016883707ba 0x1ee1a7898c805b) (w 0x512016c02d0e49 0x141c433815d0c2a 0x174c4f8410f8972 0x1df208bc1e3066e)))) (q (q (q (w 0xf0c0ae402d805a 0x54629b86c8828b 0x1b2c332846919b5 0x8fc1e783cb034e) (w 0x1b6a0eec2a9055a 0x7b456c423f8622 0xb062f5816883db 0x267a175c4ed15b5)) (q (w 0xbcc62242ed8b6e 0x13dc5108b1c870f 0xf3e59d802c8797 0x11842718b49107d) (w 0x19ec183820b088e 0x123a1fbc5070d1a 0x1e4220dc4df087e 0x32e221bc4a5094e))) (q (q (w 0x2e221ccc0d05a2 0x2e6092850b0862 0xbf2237ca570f11 0x1e62252c88911a6) (w 0x129e25e84bb14ae 0x3092259c8e30059 0x16cc01644dd96e6 0xf94276859b0a17)) (q (w 0x16ce29e8bf48ab3 0xf5a2ddcb430059 0x34122e9c21f19c6 0x33e4367852d0782) (w 0x1f1c0a687d48783 0x15c437c452d8fa6 0x17144c044ad895a 0x290c24d45c5942a))))) (q (q (q (q (w 0x233c016449b86de 0x185627b83c68bd7 0xb233eca6d0bc1 0x96c0164405880a) (w 0x97e12f802c84b7 0xb2130c2610059 0x16bc01645c38b86 0x16c62d8802c8b5f)) (q (w 0x172227bc4f70059 0x229401645c98b32 0x13d62cc84f48d1f 0xb22d3c5a70059) (w 0x169401645ab8b56 0x9ae2cc826a8b4b 0xb2209c5990825 0xffc01643fb87f6))) (q (q (w 0x100e201802c87ff 0x1052208c5990821 0x102c01644158b32 0x1026204802c8817) (w 0xb22e0c5c10059 0x994016426784ce 0x1a6e4a2802c84cb 0x13ea364c599126d)) (q (w 0x259c01644fb8b32 0x1b86474802c8db7 0x2812392ca150059 0x277401647478b32) (w 0x1df6507802c8ebf 0xb23c4c8590059 0x264c01647a592ca 0x1f5e55b802c8f83)))) (q (q (q (w 0xb23f3ca0b0059 0x20f401647f9942e 0x205e2cc8a329013 0xb2410ca370059) (w 0x2bac01648239572 0x20ce585802c905b 0x133a41bcae50059 0x2c3c01644cf8b32)) (q (w 0x20f6494802c9077 0xb2421c8e50059 0x2c840164859958e 0x233e58f802c914b) (w 0xb2469c5991361 0x26ec01648d594e2 0x23965bc802c91c7 0xb2474cb770059))) (q (q (w 0x2e0401648a19142 0xcf619e802c91db 0xb21a3c3470059 0x26e40164929929a) (w 0x25165e3802c926f 0xb21c4c3890059 0x166443e494d976e 0x255e4c0802c90fb)) (q (w 0xb24b1c9730059 0x16644ff496594fa 0x25ce570802c92cf 0x2452495c5991255) (w 0x119c01649158b32 0x6e00d802c88cf 0xb24c0ca070059 0x2b0c01647998f32)))))))) (q (q (q (q (q (q (q (w 0x10362cc840c9317 0xb24c9c59916d9 0xc8c0164999967a 0x22ae455802c8647) (w 0x1e5a380c7010059 0x166456a47978b32 0x38e071802c9353 0x1ce23fec5990ff9)) (q (w 0x2ad401647398b32 0x26e62cc8a109363 0xb24ddcc250059 0x300c01649c997de) (w 0xf1e1e3802c93bb 0xb24efcbb50059 0x18dc01649f19636 0xc5618a802c8c6f))) (q (q (w 0xb24ffcc750059 0x22fc0164a0196e6 0x16662cc87fe917f 0xb21eac3d50059) (w 0x1d9401647ff9172 0x218e431802c8ecb 0xb245cc9610059 0xd34016496198f2)) (q (w 0x216e42d802c869b 0xb209fc13f0059 0x330401645ad8b5a 0xf2e1e5802c9407) (w 0xb2237c46f0059 0x137401644a7894e 0x174e2e9802c89bb 0xb22e2c5c50059)))) (q (q (q (w 0x824447402d8c2a 0x199435d81a70a66 0x1d742c5838b066e 0x1fa43d488f50c72) (w 0x141a1c5c23b104a 0x3002268c4af09a2 0x13bc2ab4615808e 0x118c40c45578a1a)) (q (w 0x22ac27c893691eb 0x1f4c13187d09157 0x26c0a0815a940b 0x281e2928a908137) (w 0x202e2c4880b0b0d 0x1f4c3e88c7d0f59 0x283e2518cda9417 0x1f1a508c3c311a1))) (q (q (w 0x1efa50ac7d510de 0x1de250bc745053e 0x1ec20bbc75b02ee 0x217413b475b90de) (w 0x28ca51bc7b91467 0x219a519c7b914ae 0x291e3a7845b0302 0x205a481c903102d)) (q (w 0x13aa538c2f706ce 0x2a0e51a8a7d9186 0x2742088a5704ed 0x1ee40ad81590726) (w 0x5662128a470266 0x2a160158b890c75 0x55c13b839314ad 0x10940ac82c9170e))))) (q (q (q (q (w 0x4cc3dc8b7b16ce 0x5e45428a0f148e 0x291c099845b0e62 0x1efc1188b6282b3) (w 0xbb40be8bcd0baa 0x56c37382bd16ea 0xe441c98cf90f7a 0x2a9c3e1838d06ce)) (q (w 0x217423b8479097a 0x291c099845b0f72 0xd24084417982b2 0x1094208847f015a) (w 0x18ec25180bd16ce 0x291c099845b19b6 0x5e40ac817d0056 0x10441c984e88213))) (q (q (w 0x11ec4b884bd154e 0x5e40848a6108fa 0x291c3dc813302b2 0x116c0be899c8213) (w 0x1d9c08487b50ece 0xf744b641098f5a 0x85416887ac82b3 0x85610d82cc82f3)) (q (w 0x33aa10dc4a919d5 0x174413d42cd8bc6 0x33ac37c8cdb079a 0x31421c6ccf90de2) (w 0xe342c4833503c6 0x1b3c5e6899b0b0e 0x118c66d438d99f2 0x1046146859e8727)))) (q (q (q (w 0x114223fc1810ea1 0x13a604189850692 0x24a22e8c6051739 0x20f425984670142) (w 0x10144b88a328143 0x1c44610808488cf 0x1ee41e183c50f7e 0x181433b84908c0b)) (q (w 0xcfc3d8804502f2 0x202441b878305fe 0xd3c1a3846711ca 0x1a6c4b882fd0946) (w 0x210c20286db093a 0x13e405084b304ce 0xc8c474433f8f72 0xc8e3dc80a10966))) (q (q (w 0x1e643c18b7f067d 0x10144b88a5711ca 0x1ee405084b304ce 0x22cc0c68082867f) (w 0x2f422c8951003e 0x185c3b3817902d2 0x116c220869d0272 0xe541ce88e501c6)) (q (w 0x4cc09e84c5119e 0x5e4370833f022a 0x128c3dc80a1080a 0x1efa09cc3230f4a) (w 0x23441dd83c3129e 0x13e41b3855d14ae 0xbfc18b83210f62 0x1ee40bc845912a2)))))) (q (q (q (q (q (w 0x26041a78139080a 0x1d9a0c6c8e508b6 0x2f40bc80eb0be2 0x101424e8115031a) (w 0x163c50887be831b 0xd843d883270a32 0x10bc44082fd14fe 0x16c417f833b08b6)) (q (w 0x27c05284591172 0xd3c024818d0f06 0x1ee40bc8981093a 0x1eb20c6c139080a) (w 0x1ee414240ed81da 0x1d9a142c0ed031a 0x2c8c09b83bb099a 0x24f414b81150f06))) (q (q (w 0x10140bc89c709f2 0x23940c684a30272 0x3b414288b9017a 0x4e627689d481db) (w 0x1eb42f18b4116cd 0x1b041da834f0aaa 0x13ac5e884a30dbe 0x116c0bc8b4719b6)) (q (w 0x2b2c63f87bd148e 0x1aec298418d8f72 0x175419a8665050b 0x1afc1c284b10dd2) (w 0x1f0c5ba8cdb09d6 0x1ebc3db850f03ca 0x13d43df845b02f2 0xc8c5f1818c8647)))) (q (q (q (w 0x5e43df8acb18fe 0x2f8a0c6c45b0f72 0x1eb2193c45b02f2 0x291c17e842516ce) (w 0x5e466d84a30f72 0x1042aa433b88b6 0x1ef43dd8b470aae 0x1e443df86710ad6)) (q (w 0xbcc1958a5b196a 0x1ef43d887af0f6e 0x1ec463f833b09ea 0x1b0435f8385064e) (w 0x336c25887b917a2 0x5e422d899d0f6a 0xb7c1558c508083 0x1e043db89870462))) (q (q (w 0x33e432881790f5e 0xf9450f88de8677 0xcec3dd8bf70416 0x1041e183bf0f7e) (w 0xc9c523899d0f6a 0x5e435f8cdb0946 0xac27588c308b6 0x1ee4530873114ae)) (q (w 0xfa421186c68083 0xc1619a83048417 0x167c13883f104ad 0x19945ba86410d8e) (w 0x1eec5a3820b060a 0x336c1c287af0f6e 0x1ac422d81790d7e 0xbb2105c4eb0dbe))))) (q (q (q (q (w 0x199435d853118a2 0x2dd42ea833503c6 0x1ebc3c087b70962 0xc163e1838508b6) (w 0x1edc3658b750509 0x1ef2142c7c30f5e 0x26743da8c7f060a 0x336c3d887b90a1e)) (q (w 0x1ba422d81790d7e 0xa12193c04109d6 0x1afc02086e9077e 0x143c22d8cdb09d6) (w 0xcee2c1832702f2 0x5e419fc45b1339 0x10451b44258f6a 0xc9c63f820a885f))) (q (q (w 0x1c441e287b10417 0xac24181090316 0x109452387b9085e 0x10422d81790d7e) (w 0x1ee41d1820a8213 0x1272105c041084a 0x1efc19d87bb11e6 0xac10587b110de)) (q (w 0x336c25187b910ba 0x13ac461817908b6 0x10940848a470252 0xc12020c04104ee) (w 0xbbc34283f309de 0x1f0c37485d5066a 0x1ebc1be87b70d7e 0x336c25884eb0dbe)))) (q (q (q (w 0x5e422d899d16ea 0x4260208ac50876 0x1ef42788a211501 0x1a141f984ed0212) (w 0xcd436582ef0d56 0x12c437486df0baa 0x336c27586bf0f6a 0x2b145ba843b133a)) (q (w 0x1ebc3db845b0f86 0x426020837d02f2 0x1ed402087ab0eb5 0x5e435f83bb133a) (w 0xc8c5a3420b88b6 0x1ed402084ed1442 0x1efc0bc845b133a 0x292c3dd43058416))) (q (q (w 0x4242e687bd0646 0x1b0427586df0d62 0x1b2c35d830517a2 0x1ec41df82ef0d0a) (w 0x26743da820b031a 0x336c25887b70d7e 0x1041be817908b6 0x15dc1d041098f5e)) (q (w 0x1c4402d810906ce 0x1efc0c687b1078a 0x1ed425183bb0416 0x116c4ce8cdb0d7e) (w 0x1060208a4702f2 0x442084c8c905f5 0x32b450a418d8052 0xe9c35f420b9972))))))) (q (q (q (q (q (q (w 0xc16571850685df 0x1ed2191c3ed02d5 0x324453243279296 0x57c4a04335948a) (w 0xcee2b5855682bf 0x31b21d0c20903ed 0x6e40db81b3059e 0x110a0d9c7cf11e2)) (q (w 0x1dfc0dbc46314fa 0x228c24841b98ede 0xe1c445854487e7 0x6cc4e743878366) (w 0x1941678712884b 0x1ff44bf87fe885f 0x10bc5b744678a1e 0x1e5c23380e8885f))) (q (q (w 0xedc44483fb052a 0x10bc22589a10146 0x3a60d983b906de 0x268407482cf0f0d) (w 0x2fb2074c0a30896 0xb3c3e484eb1186 0xf9405e80f30186 0x177a079c0e90146)) (q (w 0xf6c62e84290a92 0xedc221888907ba 0x13ac03288c3001e 0x6b40d581a907ca) (w 0x37c2f688830366 0x2dbc05180bd01e6 0x1b62007c1b301d2 0x103c20a82f7079e)))) (q (q (q (w 0x25fc1ff82fc81bf 0x2494487888509ea 0x37c079c1b30a42 0x28c00785210346) (w 0x55a007caed01d2 0x5cc37a804f0986 0x1240ab40df99a6 0x10ac06f41a9808a)) (q (w 0x37e44f8b3f081e 0x186434a84930f95 0x30f20d5c96f171a 0xd3c0d581a90316) (w 0x26cc06f83e5017a 0x103c2158b3f16de 0x28c074800f059e 0x6cc44c40df8772))) (q (q (w 0x3c44f80de81d3 0x37e0c58976801f 0xf9418282cf0f91 0x3c22782ff017a) (w 0x1c7c63e8720801f 0x1b242ee41ab8e22 0x221407a8a61052b 0x3c05180fb0046)) (q (w 0x1bf438440f58366 0x1dec5a5838c87b7 0xe363b9876b0ec6 0x24fc1c683db1909) (w 0x3144675438d8dea 0x1efc40f8bcd053a 0x246c1c643db8dfa 0x249407a83ff1112))))) (q (q (q (q (w 0x3ec011890f0776 0x3d60d9800f0146 0x20d423181090885 0x6dc609877e871b) (w 0x3c01583e5017a 0x118c10141b781ea 0x13bc34944158056 0x32cc20a838d1006)) (q (w 0x1a7434686c10886 0xffc67c850717a2 0x3d40db83dd1112 0x249401583e5017a) (w 0xee41a7890f0776 0x3c05180fb0046 0x8c01080f30366 0x3ce00780a301f6))) (q (q (w 0xfca07ac71b0921 0x243c1dc83bb069e 0x25ec3b841b78046 0x118c58a8442871b) (w 0xac05e897b1032 0xeec1a7838d0bba 0x8c1f2890f0772 0x3cc588840f0852)) (q (w 0x3ce00780a301f6 0x3ee3b88b71036d 0x15a41a782bd09cd 0x1e1c2b185670576) (w 0x1e542548955022a 0x2e7c33681a30d86 0x28c1f280bd01c2 0x21ac19341b781e6)))) (q (q (q (w 0x3c407d86fb0776 0x3cc051800f036e 0x38466c40fb87ca 0x28c07980fb181a) (w 0x6de34c849281f7 0x3cc227892101f5 0x3ee079844f124a 0x1c9a1c6c87b01e5)) (q (w 0x281c29186c70e9a 0x19439081ab09de 0x25b40e284eb0d62 0x112c1f28709109a) (w 0xe341b78aed12d6 0x101400780fb09ea 0xfe4227854b01e6 0x113c4e781b301e6))) (q (q (w 0xfce0d980f307f2 0x1b0449c8b4b0aa9 0x19b43bb8bd111c2 0x2bb44b583f30ef2) (w 0xd3c1b0836f05fa 0x10141fc84f5071a 0x6cc07d80f30146 0xfce22788dc871b)) (q (w 0x113c3b883e51535 0x76220ac38d01e6 0x13d40078021026a 0x25ba0ecc0f301f6) (w 0xee2217cc3d01be 0x12ac24744678352 0x5cc2338b8d199e 0x181c34c84c3085e)))))) (q (q (q (q (q (w 0x2f400180f10a0e 0x10ac051841507ca 0x112c2278747084e 0x10be00780f3071a) (w 0x112c22788550e8d 0x10bc07d846781e6 0xe34233442f871a 0xb5c272446781f6)) (q (w 0x20343da87570666 0x33ac66d87df0f26 0x33e43788b45091a 0xee41a785070d32) (w 0x148c2ef8c288907 0x19424180df0356 0x1ac43f585f1022a 0x119c00180f109d6))) (q (q (w 0x109c0ec896b085e 0x1ce427a84170856 0x28c1f280bd0e8e 0xe34227844b001e) (w 0x6ae20a80fb01e6 0x1c438a8d0b16a5 0x76601b896d00ca 0xedc1dd806501e9)) (q (w 0x4bc06f8cf90d3a 0x3cc2278415071a 0x28c007800301e2 0x17c432681d881bf) (w 0xd1408941d99796 0x63c1db850f0ffe 0x2f406f842503b2 0x6ac1fd84150896)))) (q (q (q (w 0xc07880f3089e 0x147a06fc0a3001e 0xedc41081d304fe 0x2ec21281b103b2) (w 0x2ee1fd83870006 0xee20c7c2bd1861 0x63c0ad805300be 0x14e09783fb070e)) (q (w 0x2ec029888918b5 0x2f406f81010206 0xfec20a844f0896 0xc07880f30356) (w 0x3e0d980a3001e 0x3c1fd8c9f076d 0x3cc22781ab071a 0x14e0818c5a801f))) (q (q (w 0x6cc1fd88891879 0x6ac20a800f076e 0x1bd2007c0f3089e 0x3cc0d583fb1112) (w 0xbf2007c1b3001e 0x3a41b2804518aa 0x113c00783b6808b 0x2224022400f81e6)) (q (w 0x3ec1f940458366 0x3e079800f071a 0x17e0d9891b121d 0x42205dc2d3001d) (w 0xa9448784430776 0xf9405e802b01ee 0x260a06fc0bb0146 0x3dc011805f110a))))) (q (q (q (q (w 0x17e0d980bb0146 0xc4c3c1829f0e5d 0x3ac225844f0bba 0x3c051827700be) (w 0x249c4a9405f8176 0x3c07580bb0146 0xf944bd832681d3 0x3ce14f874081e3)) (q (w 0x132a078c0bb01e1 0x3c207dc9470d4a 0x3a61a780e906de 0x1bf43de829f0e85) (w 0x1e841ed883081e3 0xcac49f80f10fca 0xeec1ff82fd1112 0x220a078c2950366))) (q (q (w 0x37c07881018366 0x28c07b8023076e 0x3a4499837b00be 0xd84207405f8176) (w 0x177406f40f185ee 0xdb4080840f0852 0x3dc01180f100be 0x17e05d80a301d2)) (q (w 0x1a3422184630fb1 0x10a416885dd0a0e 0xf9405e89a3081e 0x17c06e80bb0056) (w 0x1e1a06fc0a3001e 0x37c1b780e985a2 0x3c051805f01b6 0x3c0b78a7880bf)))) (q (q (q (w 0x2f418240df8366 0x113c01582ff07ca 0x17e02f83b90176 0x3c600780a301d1) (w 0x10e207bc2ff0609 0x17c00780f101b6 0x40621c805e81e3 0x2d1434c848d19f5)) (q (w 0xee41a781a90a0e 0x2cfc21580f702e6 0x28c1f280bd081e 0x40406e802b01e2) (w 0x3e05d805f001e 0xeda02fc36f01bd 0x17c00740a381ee 0xf4407d400f81e2))) (q (q (w 0x2ee007845080bf 0x15602a8c9b02b5 0x289a06fc5431151 0xbf2078ca530366) (w 0x6cc44340fb8366 0x40e0d988808203 0x114a084c1b310b9 0x6cc392418f8366)) (q (w 0x360d9800c8353 0x1a005c1b30015 0x6cc56040078366 0x7660d988468357) (w 0x298213fc1b31485 0x6cc41642958366 0xbf60d98af8854b 0x21c2189c1b30e7d))))))))) (q (q (q (q (q (q (q (q (w 0x6cc53c43278366 0xe1e0d9870e868b 0x25221c6c1b31235 0x6cc49443db8366) (w 0x10560d98a9487e7 0x31c2212c1b31705 0x6cc54344278366 0x10ae0d98aa68853)) (q (w 0x1e62217c1b30a89 0x6cc5b244538366 0x120e0d989fa88cf 0x31da255c1b313e9) (w 0x6cc44444c38366 0x13360d98b248997 0x2daa24cc1b30931 0x6cc3ba44e78366))) (q (q (w 0x14660d9880089e3 0x21122a2c1b315cd 0x6cc1f345498366 0x178e0d989de87cf) (w 0x2f722f6c1b3153d 0x6cc62446058366 0x19c60d98a008c33 0x22fa33bc1b30d89)) (q (w 0x6cc1eb46a58366 0x152e0d9854a87af 0x4fa361c1b317d1 0x6cc63f413f8366) (w 0x8860d982208d8b 0x11ba26ec1b309b9 0x6cc253446f8366 0x17160d985c4894f)))) (q (q (q (w 0x12922e9c1b30ba5 0x6cc24d44a58366 0xf2e0d983ca8937 0x282364c1b31741) (w 0x108c12040a18366 0x6ce4cf815f179a 0x9063ee80d10d0d 0x108e4e3800f177d)) (q (w 0x1b6655e868784da 0x422370c2a10fd1 0x1c3e211831b110a 0x1c5627b8a530ce1) (w 0x1372217ca8f085d 0x288447480fb0866 0x10ba26ec4f70efa 0x10be1b684230636))) (q (q (w 0x225238dc0d10609 0x130428b47258952 0xb9c170891e8983 0x11e414f873485c3) (w 0x90417087e10846 0x1dc46186b10fb6 0x1b84168876b09d6 0xb861038af28483)) (q (w 0xdb44fc8bc90ac1 0x90612087c485cf 0x9b22b0c4f70d85 0x1b86211831b110a) (w 0x13dc211883309e1 0x1ebc16787c489e3 0xffc4d842418482 0x29cc4108b508e5f))))) (q (q (q (q (w 0x178c54447359276 0x298c38a83ca8e73 0x108c0ec88bc8797 0x1fe41cb8a3a8e7f) (w 0x100c4d8474789ee 0x1d5e2248aa28807 0x29323adc36301f5 0x1dae27b81b104b6)) (q (w 0x1dac5f281cd04d1 0x164a0e6c4f71332 0x171c07d476b88ce 0x1df61b380fa8eeb) (w 0x17823cbcc811709 0xdb434d479984da 0x2be1fe80ae8d37 0x110a1fec3dd0df5))) (q (q (w 0xe459647ab8cba 0x223432684fd0522 0x170424047af8482 0xc6c376802a8903) (w 0x39c4f046ed85fe 0x1ee627b88d481cf 0x1f1607d86711419 0x164a392c72519d9)) (q (w 0x1c940b983ab14ee 0x15dc3fc8a8d069e 0xa9627b8af5054a 0x101415285d710b1) (w 0x74400e81cf07ca 0x10a43c483cf08b2 0xc5422d883b0ce2 0x13dc0018a2f0642)))) (q (q (q (w 0x102443181a8803b 0x7320d4c4f70012 0x3222152c2690a9a 0xe4415288d50362) (w 0x22841fd87c505e2 0xa9600e81a909ee 0x19c43e283fb08a9 0xe4464e82a4862b)) (q (w 0xc5427b85771882 0x7ba152c01d0352 0x235400581cd194e 0x2ea431441cd89ee) (w 0x28ac1438b5b0c2a 0x73412d85af0b6a 0x15dc15282d30b0a 0xe5c4e180431392))) (q (q (w 0x12c0fe81ff0ff2 0x740d4819f008e 0x13dc18a8af505ee 0x26dc49b800a8087) (w 0xf1c4ee404b89ee 0x12c49688a10892 0x241b581fd03fe 0x13dc18a8af5003a)) (q (w 0x6bc58c404b8086 0x142c4cc826103a6 0x10244f889630b5a 0x74021804b033e) (w 0x10e27b831515ea 0x23b41f988ad0965 0x7418a8af50086 0x2e740c8404389ee)))))) (q (q (q (q (q (w 0x1b4a025ccf90ca2 0x8ec3e187bb0786 0x294420e838a8353 0xa8414e8b5f0786) (w 0x22bc28682750352 0x6a6635804b0a0e 0x90403a806f0be5 0x6a60d48190839b)) (q (w 0x7be01580bd0625 0x5a2091c1890245 0x27da0fec241181e 0x118401c811b002e) (w 0xfb454185f1060a 0xcbc2ea425b8482 0x270a130c52b0a22 0xb4464342878996))) (q (q (w 0x8419083ce854b 0xb443bd401d803a 0x4ec09e86a68043 0x84c2fe8574862b) (w 0x24c0098383007a 0x134c24381470bde 0x22dc30988cb02d2 0x12bc32886530c2e)) (q (w 0x4ec3ea41478482 0x21e41ca8a888427 0x22e42dd84f90d8a 0x29c052809f0966) (w 0x29606885f0813f 0x102c3ea893d0549 0x133438443838426 0x12742d8843309f2)))) (q (q (q (w 0x102c285838306f2 0x1400487d50d1e 0xde63ea82d10426 0x33421c1c17d0041) (w 0xbbc0ea438b80b6 0x1076109834485df 0x22bc64788930921 0xb5c3aa44298946)) (q (w 0x118467c86510de2 0x1e8413f81750922 0x24c425188af103e 0x1a3422383e9088a) (w 0x201c3df877b01a2 0x32ca0bac24106f2 0x11140ba83e994b6 0x1efc3bd80d10d1a))) (q (q (w 0xde41b684f5100e 0x5d417f842882eb 0xfa407d41759262 0x5d41f2840113da) (w 0xde41b0836d09ea 0x201c3df877b0d1a 0x1c220bac2d1083a 0x34405143e985a2)) (q (w 0x132c168877b07ca 0x1efc20388070802 0x28e3ea83e9059e 0x10a21f4c0d907b5) (w 0x11b413182ff05a2 0x24c441881751056 0x24f428387d5059e 0x5d61bc82130146))))) (q (q (q (q (w 0x98c17f818f142d 0xb3c09a882b08da 0x20c41bc84f5000a 0x84c3ea8971127a) (w 0xa94051c1750146 0x1dec0518c18826b 0x5d627788308147 0x1274538840101f5)) (q (w 0x4d43ea418f84fe 0x28e16980a2826b 0x10a109c4790321 0xa7c3a2437981ca) (w 0x10a606c8454883b 0x241a055c4090155 0x9042fc44af8482 0x6120800089a7))) (q (q (w 0x17fa288c2410bf9 0x90432f452b8482 0x15d612086648a9b 0x199a2d6c2410f21) (w 0x9042f945af8482 0x17ce12085f68b77 0x272a13dc24104f5 0x90443a45f78482)) (q (w 0x17f61208b048bf3 0x71a00cc2410031 0x90436541c78482 0x184e12088e68bff) (w 0x2f8230ac2411765 0x9045e746298482 0xb5e12082d68ca7 0x27ca32fc24117f9)))) (q (q (q (w 0x90412c46658482 0x183e120860e84b3 0x1892031c24100c5 0x90405b46258482) (w 0x199e1208c34816f 0x45a0f0c24103c1 0x90456641178482 0x43e120810e8d97)) (q (w 0xb020eec24103b9 0x90462842c18482 0x90612084368e4b 0x1d140708951190d) (w 0xb3c3df8161053e 0xa92010c021080a 0xc5435384a106de 0x8609a84050042))) (q (q (w 0x12a44bd855104f5 0x6442e6899d066e 0x145427686051062 0x232c358846d0a2e) (w 0x3ec1be8bd109d6 0x108c18782cf1056 0xe0c0108815103e 0xf941fd82a505fe)) (q (w 0x205419f845708aa 0x318a010c3830042 0x944228850b05fe 0x1ac43a2829108f2) (w 0x13ac14f81910c06 0x3c05e882b08da 0x8616787bf0042 0x8421182cf0425))))))) (q (q (q (q (q (q (w 0xa9416787bf083a 0x45e28081168043 0x19439184cb12b1 0x2ea438242138ef6) (w 0xffc0988cd30426 0xed2109c2cf05a6 0xffc1b78213071a 0xa961b783448427)) (q (w 0x1f4a18ac36f1095 0x256220ec7d50b7a 0xb4c00482a3072a 0xa9409882cf0426) (w 0x2cc414983da886f 0x3ec3d28a0309f2 0x4c41518315086e 0xb3c15282130012))) (q (q (w 0x334c20e429385a6 0x11c1c48ba90946 0x4c4151836f0526 0x84c16982cf0012) (w 0x2e643ec4389854a 0x3ec21983891382 0x1f241dd81d9072a 0xc5414986eb076a)) (q (w 0x4c410982a319a6 0x2416782d3054a 0x194377421386de 0xd12149c9110e26) (w 0xa4e1b78293027a 0x2ea414987050fa9 0x17d2149c13719a6 0xa92151c36f0006)))) (q (q (q (w 0x195424d42938526 0x229c1d7431586de 0xc540078549061e 0x26e218ac2a306de) (w 0x4c4109836f0012 0xa4c18a86eb0526 0x4f4152421386de 0x186c27e42138426)) (q (w 0x28243a5429381a2 0x24440bf8cea862b 0x128c13481b511ee 0x14641dd89811406) (w 0x15945448b3109f6 0x84c1b780090932 0x4dc09e8131008e 0x5743a54047854a))) (q (q (w 0x342c131871e8713 0x2841c480650e42 0xed42fa82ff0776 0xc48883b902fe) (w 0x4f4098821306de 0x11c27c82a5026e 0x13e405088b082ff 0x84c152813d008e)) (q (w 0xf6e06887ac872b 0x84c152813d0f59 0x149c6138262883b 0x1e1450581c50a56) (w 0x1f4c21bc7d50fa2 0x4c1ed841d018e 0xe5427585f10d62 0x5fc08a80370746))))) (q (q (q (q (w 0x84c152813d008e 0x107612a829087b7 0x1f4c03881c5086e 0x1ac45e5864d0fa2) (w 0xa8c21d816509d6 0x1da41ed8179072a 0xdc1d1804702fe 0xa9409b813d0426)) (q (w 0x4c409e8c7a806f 0x4dc09e8769054a 0x4dc5564047854a 0x2943d64165854a) (w 0x594023813d022a 0xdbc01b86eb0056 0x32a201bc213054a 0xdc0d180371776))) (q (q (w 0x101424e4047962e 0x5962dd85ac814b 0x10aa0bfc9f10141 0xe1432e42138262) (w 0xab42fd42a3865a 0xa961548bcd0586 0x22821b7c5bb0bf5 0x354091439589ee)) (q (w 0xf6e254868a81ab 0x25f221bc4df1431 0x43c5e6449988ba 0x22a4395410f858a) (w 0x9d419b89e68937 0x194434e82df17ae 0x162c2c482110a93 0x17d625482168423)))) (q (q (q (w 0x19aa302c4f71499 0x15e4577461b8be6 0xda61b4842a8cab 0x19760d181a111a9) (w 0x1162335c1cb0825 0x313a345c4571352 0x1bae32d84790542 0x14345801f0cd6)) (q (w 0x318409482d302f2 0x19ae0b980eb02e2 0x442375c6eb02f1 0x5cc00f86eb0eae) (w 0x3382088c2f512c2 0x19ac088845708f2 0x5c41698c610252 0x6340b980eb05fa))) (q (q (w 0x20ba088c17301d6 0xe6404042f58542 0x11e40c1466b8112 0x10e416882d30222) (w 0x1bd2375cc0d0223 0x5cc37580e1031a 0xa462346eb8222 0x5cc0848cd30dea)) (q (w 0x44460686eb0222 0x1d5e08886f48ddf 0x4443ab80291819 0x335c11886d28eaf) (w 0xeec0b983210cd6 0x42423c82030eae 0x1bac2398467191e 0x44437786f5181a)))))) (q (q (q (q (q (w 0x4445118c0c8da7 0x80c22d83188f23 0x323c2658cd508f2 0x3034375847308ce) (w 0x1f1608886ef0dea 0x55c05982150cd5 0x334c3ab81730282 0x76400186f50732)) (q (w 0x1bac08480050dde 0x1b1a0a0c111181a 0x5044c085b705d6 0x1e441f287c519ae) (w 0x11e410181d90da6 0x1bac23984670206 0x44437786f5181a 0xc840e780268283))) (q (q (w 0x116c3ab831919ae 0x119c64784790406 0x11cc37a84cb19aa 0x303407086ef0dd6) (w 0x50416482cb000e 0x2402003c11119a6 0x33341aa85070d32 0x11641f284130e8e)) (q (w 0x332418c8cd70642 0x116c070800516f6 0x323c08184790406 0x11cc2658cd508ce) (w 0x5cc0ec80070dea 0x334c37781090732 0x9e0888c0d0dd6 0xc8428f81d10305)))) (q (q (q (w 0xc642ea8cd70a46 0x260467c86e70b6e 0x323c00380270136 0x132c081839919aa) (w 0x11cc084820308ce 0x1bac22d81d908f2 0x1bbc6068cd30dea 0x1e0b980030222)) (q (w 0x33340ad82bd05d9 0x5cc0278a1d0262 0x108a013c6f519a6 0x37421c409b88b6) (w 0x5cc45d817081c3 0xd2070c0e1000e 0xd6041808703d6 0x21e1a980e108fd))) (q (q (w 0x3861fd85c10b61 0x40e06c840908a9 0x53a088c5690be9 0x316a098c5e10a46) (w 0x9fc66c8031068e 0x1014052897107d2 0x303400381730266 0x50604386f519a6)) (q (w 0xa1c027801b02b5 0x53e0438173025e 0x1a3c09580ad0155 0x3034043800719b2) (w 0x2d3c64740ab99a6 0x119c11882030f72 0x20c04083bb0442 0x13c08486f502e6))))) (q (q (q (q (w 0xbc143801b0fd6 0x53c16582c90016 0x334c37a8c0d0282 0x13c46b80870156) (w 0x334c055812f03fe 0x53c15886f5010e 0x334c05586f50282 0x19a448c414f810e)) (q (w 0x55400d82cb06e2 0x7fc0a780b50fd6 0x4bc0a08c0d02e6 0x334c055804f010e) (w 0x2ee4043414f8dea 0x1bd466980ab009e 0x2cc164815482af 0xaf45b8890c839f))) (q (q (w 0x335400d8b5b00ee 0xe0c24180b50996 0x20c11882470776 0x7e4005802f11fa) (w 0x73c0a78ccd0282 0x2ac09786f5009e 0x5cc0438c0d19a6 0x132c05a848283a3)) (q (w 0x7ae017808306ea 0x2d4022830f01f5 0x56c0aa80550036 0x55c0f5800b0596) (w 0x13c0a781cf03a2 0x5cc0a080ab025e 0x1bd46698c0d010e 0x15613582ba808b)))) (q (q (q (w 0x4bc0fc80ab859e 0x164165861f19b2 0x21c0038173036a 0x11437a8cd3181a) (w 0x21c0e780aa8283 0x91c04540ab82e6 0x1ecc0888cc88117 0xe0c1768ccd06d2)) (q (w 0x11e408482030116 0x4bc022817308ee 0x30340a0800b005e 0x334c04382bd0dea) (w 0x1ecc2b488608223 0x53e2db82ed199a 0x1140a785dd0405 0x3034017808b0706))) (q (q (w 0x334c37a81410016 0xbdc2e4808702e6 0x2d43f5408b808a 0x334c60688d30b92) (w 0xbc0b98112829f 0x29d20aac6f5181a 0x2d407d833900a6 0xaf4088808b02aa)) (q (w 0x240a0800b0156 0x4bc0e786f5008a 0x5cc0438c0d19a6 0x1bcc2548cc880a7) (w 0x21c1c18045004e 0x80c2a385de804f 0x3ec0298033004e 0x53c0aa80b502a6)))))))) (q (q (q (q (q (q (q (w 0x2ac15e81110116 0x2c00480450dea 0x3034669812f039e 0x9e0a08173010e) (w 0x91c1c183bb0df9 0x23f466680830462 0x2c017802703fe 0x21c0b9812f039e)) (q (w 0x50437a8cd3181a 0x340178b9a804f 0x9c66c812b039e 0x3034043800702e6) (w 0x9e0a086f519a6 0x3ec006825d015d 0x36405685d9005e 0x336408486c90256))) (q (q (w 0x504013804f00b6 0x5cc6068cd30dea 0x21c1688087000e 0x145c1a78066800f) (w 0x115c1f282ff0926 0x141c34c80eb0cb6 0x6da006c4eb0d62 0xf943e9850706aa)) (q (w 0xc843458459003a 0x115a013c7cb01d6 0x14b2019c007067e 0x20c11883df001a) (w 0xfec07d805b0cd6 0x45409487cb0892 0x3ac17e818902e2 0xb4c3d687d1038a)))) (q (q (q (w 0x1302006c317003e 0xbfc00688a109da 0x1f440e287cb0066 0x4a417e87c7004e) (w 0x6240758171022a 0xdda006c2d30f5a 0x7c502808f0756 0x3434584fb05fe)) (q (w 0x1f1c01387d1038a 0x5c408a81290f5a 0x62407480eb05fa 0x48a006c2d105a6) (w 0xd2006c00d01ca 0x76405c402789d2 0x2cd42f040338312 0x20c2c685e0806b))) (q (q (w 0x340a022c0350102 0x14e006886d05a6 0x6242258033004d 0x21b406e804f0006) (w 0x6240228052804f 0x21b406e804f0006 0x12a019c00d004e 0x13c0038435057a)) (q (w 0x3740c48009024a 0x32c2022c2d310da 0x202029c1b10d46 0x10d40228035042a) (w 0x374013803300a6 0x244368125009e 0x624168800d0006 0x12424b837a801b))))) (q (q (q (q (w 0x23ec18f8420804f 0xb443e940038006 0x28fc11b4033999a 0xcb417d40358be2) (w 0x12d430a80b7088a 0x16b4313830c808b 0x19e08a863a80a7 0x1144040c2ff0cf9)) (q (w 0x1e9c4bd4087801e 0x2ae08e8a488117 0x98a056c11b0be1 0x1aaa00ac015002e) (w 0x9442ac40af8aea 0x2d60e28c070522 0x2e65558d011311 0x5c01c83850f55))) (q (q (w 0x17c466d868d065a 0x203435f850703aa 0xa8a06cca830f26 0x336c35f87ef0f16) (w 0x17c401c801705de 0x754283868d0886 0x2034295804481bb 0x22bc66d848b0f26)) (q (w 0x17c422180970072 0x141c3468445002e 0x3a61ed87ca81cb 0x1ddc3b687030ee1) (w 0x1a0c2d640eb8ede 0x182c25883bf0b9e 0x336c35f88c30cf2 0x2f4a088c4eb0a1a)))) (q (q (q (w 0x191c605875f085a 0x264450d411d80b2 0x48e28386990dfe 0x2da2051c0a30d4d) (w 0x107c4be412588c6 0x1eb4068825a8283 0xfb45e886dd19be 0xbc4192414f8056)) (q (w 0x35c0968a3082a7 0x1ab206bc40b04ca 0x1f4a0aac4f30a56 0x10c3e441579866) (w 0x1f220adc0bd01a2 0x4942548cdb0136 0x30fc28388af0fb2 0x4960b082d48137))) (q (q (w 0x2c1a0c4cbeb16d1 0x58466a41b78c52 0x74603d83b4839f 0x14a0eac35d0151) (w 0x2a0c197801708be 0x124c1c08077060a 0x28641f685070d32 0xf0c2a4858a802f)) (q (w 0x1404281858680a7 0x5f404d87ca83d7 0xef425a84908137 0x2bdc62b846683f3) (w 0x2da101c18b00b2 0x4542f6421583f2 0x1cfc1c987c88443 0x11a11bc36d0946)))))) (q (q (q (q (q (w 0x1f641b6823715a6 0xe5211bc09b187e 0x13dc36d83ff13fe 0x8de0be823684bb) (w 0x72a132c3110fc5 0x9fc02341cb8052 0x1404281885e850f 0x16bc23486668547)) (q (w 0x72213cc1f904f2 0x1c431486130c5a 0xab415481b7179a 0x23414586090a1e) (w 0x1f343c28787036f 0x13d44df8bcb006e 0x25ac073819c8393 0x1f62073c9bf006e))) (q (q (w 0x26c11b8c3f0392 0x8de4ca82848393 0x7260be81c90305 0x10140738ca10da9) (w 0xf7447d40e7806e 0x128c08a80a4850b 0x12ca156ccdb0be2 0x1e1a158c1a10346)) (q (w 0x1f3401b81b711f6 0x2e641dd8bcb0f0a 0x17c2073c0e70f92 0x39c04d406780ce) (w 0x39e0e487d9187e 0x6de0ca8cb70f41 0x334c08580d719b1 0x7240b080e7181a)))) (q (q (q (w 0x49404d8c3f006e 0xc441ec8c1a8137 0x39e231806681af 0x116c22c80bd0559) (w 0x42e211831b080a 0x1b0a091c0c90245 0xfac2d6412589f6 0x19920e4c0a90b76)) (q (w 0x86c4ce846908d6 0xab667c86f10952 0x16dc15681250f95 0x26c3ec854f0f9a) (w 0x782092cc3f0b06 0x1b3c378846908d6 0x1f442db8cf90dee 0x1f343c287d90faa))) (q (q (w 0x496092809b03c3 0x33ac2b681dd07a5 0x17fc13c82a5042e 0x1904321863d0cc2) (w 0xa8412b41dd8c7e 0x9842cf809903ba 0x1b9c35886df0552 0x33e42758583115e)) (q (w 0x7842db85070d8e 0x1f643e987d115ba 0x49404d87cd0f0a 0x11041998664824b) (w 0x26840c941dd8922 0x85e0b3863a83c3 0x3be1f980ef0325 0x101404f82810f0d))))) (q (q (q (q (w 0x28e40d0409f806e 0x2eb453d41938a16 0x1f1c19f81e084af 0x1f6404d80770f96) (w 0x2f320f0c7d9101e 0x6243e542798586 0x6260f08cf90d3a 0x12a44ce845b0069)) (q (w 0x3be07787d8806b 0x1f2408a8beb042d 0x4940c4811501de 0x27c61d40ef8136) (w 0x2c1c152409f87e6 0xaa403586290b76 0x27c3e480c903c3 0x3bc2f880bd0026))) (q (q (w 0x1f340b08189024a 0x26e04d87d90f0a 0x60a04fcb0705bd 0xc3c3ad409b8136) (w 0x4244a180fa81df 0x5a408a8890824b 0x62611084fc8307 0x336204dc17d0135)) (q (w 0x9b453141cb8396 0x26d42bc84e6842f 0x2664078867113b2 0x88629b802d09ee) (w 0x176a140ca730ba5 0x86c3e542a58b86 0xab65ff87c68553 0xbae539882114b9)))) (q (q (q (w 0x16542bb854108dd 0xab410d42ed8b26 0xfd44bd42ef8f96 0x111217dc43b133a) (w 0x1f2418380d1016e 0x4295868505f6 0x2a42be806d00e6 0x141c1aa869d0d1a)) (q (w 0x1f1c3d687d319f2 0x63e687850fa2 0x1b630c847514c5 0x127c531836704d9) (w 0x27ac24f407380da 0xbcc23a845285f7 0x11c44d5431785e2 0x11d4532431987f2))) (q (q (w 0x1b3c1088bcc8643 0x23640d1421199f2 0x115432d84330aa6 0x3ea107c3f9041e) (w 0x83c2f0832d8a7a 0x1bb45f183b6841f 0x60e4328182867f 0x143c21184710b41)) (q (w 0xd562e089d0868f 0xdb412b84630305 0x14e45ab86048307 0xd1e267834686bb) (w 0x1b1453143698f92 0x1514538437587ce 0x2fea1c0c29508fa 0x24f44b4817b013a))))))) (q (q (q (q (q (w 0x4b4188834104ca 0xa5c1b6817304fe 0x4b627b835c813b 0x20420bdc3c904f5) (w 0x2e141484297806a 0xd43f6434180ee 0x5560cd815486bb 0xca21c1c1c514cd)) (q (w 0x2c4c49280fb027e 0x7460e887b4827f 0x334063861b0615 0x94c257430b81a2) (w 0x180c148807104aa 0x9c412c438589d6 0x28400087ca84b3 0x13e43d680d10f92))) (q (q (w 0x1c412c82908003 0x49212cc039038a 0x3ec18781090176 0x193412c81688177) (w 0x1c643e34109911a 0x1832092c7d10f96 0x16c203cc0790be6 0xfb44bd42598866)) (q (w 0xe4e4c58786861f 0xa0202fc23d00bd 0x33ac22d88c70776 0xa8c171423d99b6) (w 0x11741e18a51060e 0x32c24c42a388c2 0xefc4ce897b01a6 0x1a343e382a9024a)))) (q (q (q (w 0x1b7c1f68cdf0a0e 0xdcc4dc42e389d6 0x2aba1ccc009026e 0x101c21443bd9a02) (w 0x101c2a9845487b3 0x4464ce811087b7 0x3ea1f4c0071655 0x7c54543eb8a82)) (q (w 0x28f406b401f8112 0x24b40a9837681af 0x108c0154153811e 0xd7a1fac45b08ca) (w 0xd7e2f085dd1482 0x4360868a75166d 0xb821fcc28b05a9 0x1e143e8888f0076))) (q (q (w 0xd7e23c835e85c3 0xb82089c24b0225 0x8ec382829d0532 0x2f2c30487cd0faa) (w 0x5ac291874c8497 0x115417f83e50a2a 0x193414880bd08ae 0xb8627586b11796)) (q (w 0xa1a203c4170c49 0x153c125428786da 0x632204c3530497 0x215c3c3829501b6) (w 0x149c2fc40db9662 0xab455489ad0992 0xa6406a80db0f8e 0x1f540c38713053a))))) (w 0x1e143e88cb908fe 0x92c1f4800702e6 0x1ac467c86cf0d3a 0x36e204812709d6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4746653361939104872796739340591127),(1,8634116677870652891271),(3,1761313),(5,98967590600843),(6,118208171581585),(7,14161666199),(10,63229100089351),(11,2454456319082185917624026996621334),(12,19109802627393729415829663466943430688),(13,995415378846400626),(14,1058472920454586482),(15,576949579437758370963938082961),(16,1080982120619196528),(19,1053958324973297819),(21,14362787926),(22,1121525515335147634),(25,15704342561),(26,968323949811458074),(27,14698537099),(32,119309226369078),(33,1058472920454709362),(34,1010265470147019749198259290134),(35,8670960626971927199878),(37,1117024661197520928),(38,950359037580492934),(40,936862535705043083),(41,68462706006797076615649057241429196832),(42,465521978768795551508016021619),(43,72845898136035275971076235),(46,12175256457150223441930),(47,508965587872120849),(49,264946977058585739778976874513),(51,8080070268882895757334),(54,1121528813870358743),(57,75264524660127114853015706),(60,23575307996200166655868934),(61,190229135450138),(62,66498631664601462463430801),(63,132505983983792),(64,13208990271843865518118),(67,886440331730565115065897115686),(69,2150183033501095959570290290786331),(71,1058470170803519626),(77,16644522015),(78,4766938251957524535259148955312161),(79,122113314147677672334180384),(80,8338914727845095194738),(81,8855423544313554976880),(82,990912328974418034),(84,409868250168680467),(85,17614299410440977953203345825040949275),(86,409845160357314579),(87,1598832848935682120),(88,8117409665079062012051),(90,886458763679773548575596142614),(91,1837523629521952844),(92,4868347819559981454319086733606934),(93,968390482010407065),(97,136903090692231),(106,716158662683549841),(107,8892384612848294764726),(108,65890700316498841330507798),(109,1080993118621745207),(110,7600454922966447415318),(111,1121528812796190873),(112,1121514519010885746),(113,9187464955233519591538),(114,8043176780735476654102),(115,8080218887670598983702),(116,65893319875755051472650262),(117,569518312424578215683681878046),(118,986406528108871734),(119,8670938105125499658439),(120,1085496717980836020),(121,126454038577207),(122,12987489691780497276944),(123,109407246106646),(124,846816880043695580120248672326),(125,14228750536),(128,8892366588004559020166),(129,972895727280873586),(132,130870426294833414276374550),(133,69823546725036846611693599),(134,4381426374125137645248894987280414),(135,450378656582443034),(136,34458075604196274656034848),(137,4868313148474243369226288166404230),(139,504460888599330892),(142,616566985867926131068355354738),(144,34457706651298199509360650),(145,156547502900490542402913964823707813863430),(146,846820508149536209131449016342),(147,16644522039),(150,8892389116447519326322),(152,136903694098512),(154,131956093378672),(156,108208048433061136637419590),(159,4766935775472798587275838187880562),(160,19441987904646748472609581715368853510),(162,62127708831773),(163,53337545223216151992012020304975208474),(164,8154397715624180719752),(165,8670960626971792859293),(166,62129588265008),(167,4340896223886439635206749901029407),(168,9187564044875917033643),(169,39050758172415139412712453092930568326),(170,4206335084793312657414),(171,12766200843580503351322),(172,8892272009661792043039),(173,71032915135853724371771415),(174,5368971293),(175,62129588371516),(178,247613398103517339262421909510),(180,1288047087694594070),(181,63779392602162),(182,11031603344631304355874),(186,8855491060922825105507),(187,1053929184693141537),(188,12214255649),(189,63140763971220427259799655452164890696),(191,8338914727844826472562),(193,581898014790249660051473293334),(194,10201727009),(196,708172734943746073946409402399),(199,581898015048859899945064489075),(200,136355549462640),(201,579424250811919991410277793906),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,111234457600773039487164461),(211,14905419600110310195234),(212,9150666050928169631776),(213,9187564044874642219212),(214,99515601338502),(217,297140067983796383705364447264),(219,166042362265635),(220,9150548917747116654614),(221,194621209362531),(227,31133529438102815655477258),(228,1282428976983931286263464048971205446595592198),(229,35394975372388326405099088443415281697),(230,213860313481234),(231,113254932422687),(232,104580127113944095137382426),(233,100066833784966),(234,6693457639999320171120349900070922),(235,856725236946700783730016108570),(236,14832836817),(238,7708187194238272985746783735545888),(239,7302553858654636807934968194465862),(240,36573695545297256042348550),(242,9187564044875917443254),(243,1040418382992457758),(245,202317723639856),(246,127006882013353),(247,1040445325590577175),(251,1342130966025822218),(252,193519348719648),(254,122414291183437625738649622),(256,102266125508746),(257,72845861084894750093549713),(261,1080981572139040920),(262,5905973277),(263,75264155689210246371926220),(264,297139765346391501690844233760),(265,986399382491603083),(266,123323420558928964187971616),(267,1121528813870309580),(268,130304208887976),(269,6107562016),(271,1121528813870252205),(272,75264524660127114785833074),(275,465522895143708307142464802077541291606022),(283,4192877687674134084470198527603607687471439926),(286,596756922297662218694423920672),(287,1085494517682487497),(288,1747451637243011144),(289,1044921980941951006),(294,8855374001421468041352),(295,3221569574),(299,106394143082204136831901728),(300,995412629731557490),(301,2332729671694228797331117286088726),(302,71032915284526946693070962),(303,102816485367922),(304,113652235457531251960594505),(305,517972787932479526),(306,1040445326933696657),(307,102816350888050),(308,837769598330101906),(309,819754100241612915),(310,136903762043084),(315,16644489368),(316,3221594144),(317,7707612789455434058513330266013768),(318,508963938403745824),(319,121510733349021),(320,9187564043225643221106),(321,62129386946608),(322,1085494517682020487),(323,8670956116774759932038),(329,26297162157928485549760538),(330,136903761952921),(331,69521278376587312035520538),(333,15089981642828597788706),(337,500954136914040568625366261630482141274144),(338,136904768397426),(340,119859250331680),(342,131955221282897),(343,7600900817820719300686),(344,8080642258478279213170),(352,5800991986128499307670444194283526),(358,64328745746464),(363,7707563265203885106126945463443490),(365,1121528814205796521),(368,616559429490996489155993026598),(369,38219726954197442889527173948455182368),(370,2332724718724998253256490438705158),(371,1080993118353580239),(373,9187564034977292451954),(374,75264524660118318021476466),(375,1080983771162296352),(378,136354877718583),(380,1540279456911474758),(381,8855495625552529277082),(382,118211392749703),(384,297137346941367964621597106216),(385,3221479453),(386,47834259308566),(388,1540279456911450119),(389,193140409412957761349448032266),(390,12027736546106405347334),(391,63228026216522),(393,127008023109782),(394,11806627861684728102942),(395,9187519000632232583282),(396,75264118759691102709203144),(400,136905372655817),(401,522480784801194034),(403,986403230916870298),(406,1121524415823773900),(410,9187564043226314358990),(413,517976086736068650),(414,1049459124130234482),(415,69823103854494864977952799),(416,767592345192441855355444781078),(417,16711819465),(418,120410416431258),(419,9187519000082476818547),(421,66528037437472),(422,9150602992287317287026),(425,12483543073),(426,136903493099634),(429,58830449360938),(430,65894390196733391468224538),(431,916150893189923075177722044466),(436,75264155648671250641739862),(439,247603725516224686323537100806),(442,9187564045425673199823),(444,8671010164365583343730),(448,5050916749441153666872661962334323),(449,1612398074918617143),(450,2332742053813523996023376488685590),(451,98968060395688),(452,711654508400476190),(453,61964384938171274156474513),(454,132505379938511),(457,65289927196898621668769906),(458,71032915243979706371031154),(460,8670956120620299018355),(463,1053925882802675799),(464,1342132619454013450),(469,923349534779777160),(470,132506856317129),(473,113804889907271),(478,8855419053359652667422),(480,544997682620997665),(483,1121525514999603314),(485,75264524660127114853007474),(487,1058472919313989746),(490,4685796232327918672635962653196402),(491,9187564043223227007144),(492,986407080079597715),(493,990912329042026643),(496,1044962122311057585),(499,1121528814138679501),(500,704545),(501,1121528814004502732),(505,986406526230118514),(506,1040445325590601753),(507,2089335804690251615226250368565254),(508,12483543095),(509,118211795902578),(510,1085485721588998279),(511,120410819158130),(513,1121520566324584562),(514,120410953375858),(515,527398728199910118375115259928),(517,120410684416114),(518,569518312498392242719450267763),(520,13651113095330338889767),(522,8707921672962383143112),(525,104575441104955036557066263),(526,11437499269896189689875),(529,127008090284239),(530,98967590625448),(531,9187564045425673101465),(533,986399382491603098),(535,8892389116448727556303),(539,4243161013453393764378),(540,1245217),(544,193520221224992),(547,1540278906820018198),(550,1062978719843827884),(553,69823546729544850863652978),(563,132505379938449),(566,1080990366620844071),(575,12483526689),(576,75264672153005564112339058),(578,819754099772031030),(579,1558296054712582170),(582,1558296054712647754),(583,1558296054712647706),(584,193520221159456),(586,128657693171867),(589,9187523502029010092056),(594,968390482010407057),(595,75264155662188648540119154),(597,8670956116774760177821),(598,63779258458189),(599,32342455257716895141478406),(601,1017933926738837618),(603,1842038774759399458),(607,193520221225040),(609,98967926169768),(611,7785373756),(612,193519885656144),(613,116562259992721),(614,1040451924674601105),(615,9187460451637516640371),(616,481935193209544730),(617,1787947744971800582),(618,4243233078744013463607),(619,39881505337821465426856402930716893210),(620,136350045495326),(621,175934544412704),(622,8892389116448727556210),(626,3221487645),(627,98967590600871),(629,420),(632,8671010164368804855922),(633,194621209395299),(634,15705333875),(635,129208120270962),(636,15705358563),(637,15436898419),(638,10551929453568162258970),(643,428),(644,1085496168627806416),(645,124258908258418),(646,424),(648,1823976541990764550),(652,130306356666570),(661,1841990940500246534),(662,1080992567255318576),(664,931039717331005828323848421448),(665,13282196222757367775272),(666,891425031574052344718489354278),(674,1085495068377948360),(677,132505379922118),(678,1787984033285242952),(683,517973337956999210),(687,1067482318263410859),(688,8671010166567828144242),(698,1824012830304206920),(701,1058458625931436205),(703,50033617788953),(704,131957301805228),(706,1058472916629209118),(712,1121528813937098924),(716,1666451723256750181),(722,134705409843314),(723,134705409581170),(724,1504313883555913798),(725,124808731189362),(726,1747451636638908488),(727,1837523629186318408),(728,134154512908402),(729,1121523315372531878),(733,1751918947952836614),(734,508965587939459104),(735,13724918087124272185396),(736,136905641074802),(737,136905640812658),(738,9150643533480057020530),(740,134704402956403),(741,136355885252788),(744,508966138500579360),(753,75264524660120517112094834),(757,1062978720179241074),(758,129207314800794),(760,17594266632214),(763,36272091640008665385730100),(764,34156176172663297475412002),(765,14315123789751604543522),(766,14942272545964605792262),(767,222657816272968),(768,15089887040847405711394),(769,3449143),(770,8671014676762847412338),(771,3514655),(772,3547439),(775,10276976397484404739489798),(776,3350811),(777,50180385232885341968700090921890496518),(778,224307083714632),(779,3383583),(780,1121528813870358728),(781,1472695771055865862),(784,9187564043217320509472),(785,277331515939561726010775109666),(788,222653386579986),(789,6125540270295956658547411164413986),(791,3186987),(794,3350827),(795,9187537018878160076914),(796,3481903),(797,8080367507011749019670),(803,1121528812594897041),(805,26297162157928486757777430),(806,3547447),(807,4464630030378300047392),(809,14351814606019314769930),(810,8892389103251701997713),(811,176477790928928),(812,3547457),(814,9150395788766475239538),(815,27202085446041802861789190),(817,3318087),(819,15054128486197316149280),(820,1085496716705276043),(822,711649014735487006),(824,1058472920589369458),(825,136351656951838),(827,1040455773166624950),(828,3481935),(829,3514703),(832,1035908187906162790),(835,1121523315238363340),(836,136354072559709),(838,3514711),(839,842271545871089778),(840,129206173704365),(841,1630365194696540234),(842,3416411),(843,113261912719438),(844,3514715),(845,8670956121173276180594),(849,16107610289),(850,75264155635162102235725938),(851,1080944184179867760),(852,202317723689040),(855,941365585442832528),(856,3449191),(857,3481959),(863,5906235424),(864,3416427),(865,1058470171944542394),(866,1058466323519627468),(867,63779392733266),(869,16322417255883433553510406),(870,86871821565985),(876,1121528813870309583),(877,1017933926604423282),(878,3416435),(879,3449203),(880,136904701567183),(882,1116972981198831736),(884,3449209),(889,66528171753532),(890,10604380193),(892,7785513052),(893,118211460325511),(894,62129588273200),(896,75264524655623512339390578),(898,7583793184),(899,1121514518809403545),(900,131951999713392),(903,127008023109785),(906,8892389116448593272946),(909,391858252256043039),(914,3689767689093768347682),(919,1121520566727778418),(922,616566986015743308827658371186),(924,9187564045424867795058),(932,1080977172481056822),(938,11806997156854105505824),(942,202317723697232),(946,136903694917746),(949,1085497266796888209),(954,1121531011081502901),(958,1058466323184050376),(961,819735405792378934),(963,102264380407942),(964,1058473471284658290),(966,927821796849270862),(967,131955220398129),(970,981864992377716826),(971,8486430115495794229287),(972,136904768676044),(974,117112015798416),(975,70726329902555008782991400),(977,63779258589276),(978,124259646742642),(983,8782565635006296249892509514383366),(992,124259109585010),(1003,1121520566459342962),(1011,9187537021627811831922),(1016,927840490828922958),(1028,986407080079966322),(1029,7464223873909382567507512227364898),(1035,8117553798412569755763),(1038,1035926881885814886),(1040,136903694655602),(1041,986399381619105906),(1043,1116991675178483832),(1055,1504246261309063238),(1056,1504264403250921542),(1057,1017933926738862194),(1060,13893189713),(1061,13893189833),(1063,3383655),(1064,2941249),(1065,1445673074652561430),(1067,129206509478033),(1068,9187577556224219463794),(1069,9187514494833447780466),(1075,5905842205),(1076,126034796857422979273547858),(1081,1121528813870399654),(1083,7969808679346547925128),(1086,74962256293718162583183475),(1087,118211393175687),(1090,13893214406),(1094,3547423),(1095,1360143716006101034),(1096,66196141802109452939427862),(1099,13960339527),(1101,1040450275608043655),(1102,1058470171944542378),(1106,1121520564580032626),(1108,136904768675993),(1109,9187564044872695849074),(1111,3514721),(1114,86322065752154),(1115,3383643),(1120,4169432585602509176864),(1121,3449175),(1122,65889777709046191922167814),(1123,1117010367546597430),(1125,3416445),(1126,132505043869767),(1133,8486484121853924925523),(1135,963870386419859479),(1136,8633787858466026315806),(1137,71032952232058840738758770),(1140,1099002568590942322),(1141,972895731307700371),(1143,132505111175335),(1146,1117012560395837527),(1147,131957301846188),(1148,1085496168627699919),(1149,127007553347719),(1151,1035947773277192231),(1153,8117553800061971415155),(1154,29922832695026112912244742),(1156,1116979576859156510),(1157,136355146186807),(1161,16644243511),(1162,8670956116773820227699),(1163,66526628208720),(1166,75263159357832243644145800),(1167,1612345298024710199),(1169,129207784136843),(1170,129207314800838),(1173,8043748803866770071667),(1174,1040455772025569414),(1175,986406529451647123),(1178,3481963),(1179,1121520564311597170),(1186,8338910223695174844530),(1190,990912327095312498),(1195,1099007517198532722),(1197,16711876713),(1198,977398780709625990),(1199,1657386792527913033),(1200,968391028141899890),(1202,1017933924591100018),(1203,1067473522573025395),(1204,1058466322915647686),(1206,100065222246431),(1208,120410617782426),(1209,1116972981198831730),(1210,8523382168583667310797),(1212,481935743771099215),(1213,6107578442),(1216,990912328974811250),(1222,190221619118106),(1223,13892198475),(1225,134704335847539),(1227,1085496168627699916),(1228,1058473471284396146),(1229,1855545174051389472),(1230,6107627552),(1234,113812741693515),(1235,113813010128967),(1237,8486475169637500305608),(1238,202317723697231),(1239,1842027227269890082),(1242,136904701575337),(1243,1121523315976364201),(1244,8080637785666051260531),(1245,8670960626972531286130),(1246,8560329705974331482318),(1248,1121530463808970968),(1249,129206576603275),(1250,1058466873409683661),(1254,132506923425997),(1256,136905573965977),(1257,986403780672577675),(1259,73752592536779443454320793),(1261,1121528814205984976),(1265,128654740119690),(1266,9187564045425672847533),(1268,579425459663930110651060027592),(1270,12617969311018801094687),(1271,1080993118353457354),(1272,1017931725836279922),(1278,12618090908207934595091),(1281,121510330515570),(1284,175929444007965),(1289,14905419605058649391138),(1291,131953610391664),(1292,517964540790104090),(1295,990912328638914717),(1296,1085496717980950733),(1298,9150638968851158327395),(1300,1585333595462623264),(1302,616566986015657720641381187614),(1306,12618090910408166268950),(1308,1053963273782313099),(1310,1085496168560664777),(1316,262473514573395310948597170186),(1318,1044962122311057576),(1319,1085496718383489169),(1321,1085496717980852429),(1322,108207753172555520635887714),(1324,8670987640872774353051),(1325,1121523315976560841),(1326,102266662387880),(1327,8560329705974532849870),(1329,136905372786904),(1330,136905372664009),(1332,12765664863547799822362),(1333,1085469776858718353),(1334,1612416766616059942),(1335,108208048433055081739894822),(1337,136905372663977),(1339,97318256050320),(1348,129207314809039),(1355,136903694917813),(1358,14026506272),(1360,13208918209852317950050),(1364,13208337187767973437495),(1365,8486430102296889712670),(1367,981871585554333726),(1373,1085496168627699915),(1375,130306088231117),(1380,132505044304017),(1381,132505849684173),(1384,8892389092256384262289),(1387,72544220164525770350887084),(1390,1053968769125081187),(1396,199018785882147),(1399,1085497266461343889),(1400,1751958532116537354),(1401,262473513392650549699564290058),(1402,129207784546474),(1405,113261911916575),(1406,8043600154838469697559),(1407,132505044336785),(1408,25502122037),(1409,1747451634491203618),(1411,1819509228529131554),(1412,13825720464),(1414,136904768463029),(1417,129207314800841),(1428,1080993118353195178),(1431,202317723697256),(1434,128103306305670),(1435,810742502202261534),(1436,1085496168627437740),(1442,14631010397),(1443,8634112154473641828406),(1445,1080992564033462302),(1446,65289927304997658451706002),(1448,124806650757288),(1452,8892141388778314014750),(1454,1121528814205984944),(1456,86871619592222),(1459,990912328639144093),(1464,119857371389982),(1466,1116992770998689846),(1470,4219186909172772648747843791757342),(1471,1058466323049701515),(1477,136351656951841),(1479,963872585443115031),(1480,8486186851288941322263),(1482,1117019163639873575),(1483,1085495067438088337),(1484,66526292607008),(1486,175929444237344),(1489,8855373998671816433804),(1490,65289927304997659861041304),(1491,1067467472507240593),(1492,12483526717),(1493,119860592615502),(1494,129207314800721),(1495,11143175551486863441958),(1496,12618036865563303231567),(1501,1058466873409659027),(1505,136905574195431),(1506,1085496717511073962),(1509,432),(1510,4026925088),(1512,416),(1514,1121528813869506649),(1515,1585329197147611168),(1516,1612416773058781222),(1517,9187564045425673085073),(1519,990912328303599755),(1522,1058470170803470504),(1528,8486322015906839584791),(1529,66497856761726133561598092),(1532,487304290122605574901487157182466651111458),(1538,113260167282749),(1539,13208332681419566997559),(1540,136903694819497),(1541,1121528813870096557),(1542,10604445729),(1546,1121528812259319953),(1547,113261912768566),(1550,1080993118353596621),(1551,1085496717980688557),(1553,12618469225971206258775),(1557,4206335084797406363654),(1558,927828394455941254),(1559,7261384920476589719399252239728646),(1563,8855419025868774957083),(1564,66526561099808),(1565,13825949854),(1567,13825949727),(1568,1080993112984207494),(1569,100066162319390),(1573,12027736552154121953286),(1574,136355146809450),(1583,136353267761183),(1584,10470162465),(1586,1630361895557537869),(1587,1080992567254687822),(1588,196819494387753),(1589,136353267761230),(1591,66498779238544706291048588),(1593,1121528813870227632),(1598,13208386729564038815799),(1601,720663361889706119),(1603,131955221053552),(1605,981883686357368922),(1606,126454307012669),(1607,131951999451169),(1609,136349911810141),(1610,113260167405646),(1611,126457662455839),(1614,1058470170803527819),(1617,8670987641972487307402),(1621,1080981568514555993),(1622,117660227666009),(1627,166033839439910),(1628,12483493921),(1633,70730204155700334916419614),(1634,66497856761726133561598091),(1636,119857371365409),(1638,128653464518689),(1641,10604478497),(1642,113260301500449),(1643,126454441230369),(1645,6174736416),(1647,203417369329699),(1653,6174670880),(1660,413),(1664,1080977170870444062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21620c6c4ed0705 0x20422b41398272 0x20627586b1010e 0xfb450c845d0115) (w 0xccc22d80810056 0x1f2c15484a9133a 0x1f343e886c3038a 0x13ec1d1854f0516)) (q (w 0x6344b44081824e 0x13ac35885e30d86 0xe4a045c12701b6 0x13ac358808705fa) (w 0x21e3e88127038a 0x4e41bf843d12f5 0x11740ee85b50bee 0x116c4e180870056))) (q (q (w 0x267458083bb0666 0x22c3e584a90436 0x153c3e687d107f2 0x1bc434e85830b9a) (w 0xa2c27586b119f2 0x20606d81270102 0x3a2043c4611491 0xac3998cad018a)) (q (w 0xfac2f0408b8516 0x1f2a062c29506aa 0x2bfc389418d861e 0xfa40c68187069e) (w 0x36c04084fb0d86 0x2734062843883bb 0x49c06d808103ba 0x299418c80fa8103)))) (q (q (q (w 0x117408b41dd84da 0x1bc1df82e51762 0x2aa40fc883f00ea 0x1f343e887c7060e) (w 0x33e434e85830f0a 0x1ac4283868d0cf6 0xe64047834f09d6 0xa2c51081dd0056)) (q (w 0x36c27d8081024e 0xa7c203411787f2 0x116c19089ab081a 0xb8c4ce83bf0056) (w 0x1f1c3e582a903f2 0x1a742e6828b0f9a 0x49c040811719f2 0x3543c3411781b6))) (q (q (w 0xe640948c830497 0x5cc1a9847f0e26 0x45c21c8187000e 0x32c3078a188553) (w 0x494254835701a6 0x1e143e387cb031a 0x1a340c0817d0552 0x20408b83e90a0e)) (q (w 0x9b40b78970822f 0x247c17f880908b2 0x1ac4050840509da 0x49614582d509d6) (w 0x49414f87070e81 0x49614582d5080a 0x8c40068ba905bd 0xeec1e282ed0e26))))) (q (q (q (q (w 0x19443e387cb0436 0xa2c09282d519f2 0x49c040811701b6 0xcdc22e80ae824b) (w 0x2aa40fc811109e6 0x1f443e38307180e 0x1ac467c869d0f9a 0x15dc3b540af89d6)) (q (w 0x1cdc38b80c506aa 0x2042a780ae82df 0xa2c092802b022e 0x1f4460387c6815f) (w 0x29ac2338594824b 0x148c42c83c70b82 0x61c55484ed0e26 0x36c3e887c7024a))) (q (q (w 0xa2c09384eb0d62 0x20408b80af07d2 0x11ec50189d68103 0x2eea057c5c107fe) (w 0xdb44dc409d813a 0x45e094842a81b7 0xf52092c2d70921 0x13dc00e804306f2)) (q (w 0x1bc409282de83f3 0x30fa092c6510d3a 0xaa60938081068e 0xb5e29f8a5f1369) (w 0x672171c5810899 0x9b403983db1246 0x146c19a802500da 0xb8c29b887306ea)))) (q (q (q (w 0xbea012c081024e 0x94510836714b2 0xab411d8210804b 0x1b63c287d50f8e) (w 0xdc1b682010ac9 0x83e136820e80e7 0x8ec14a895b0505 0x49c3ea820b055a)) (q (w 0x94107858100e6 0x2f32105c081024e 0x10c403e8ba90872 0x2c342e389c1052a) (w 0x91c30c80fb16a2 0x2d741a183e30462 0x82c1ba853713b6 0x1f60408127004a))) (q (q (w 0x74c0a480051371 0xd244778249098a 0x76403f842d0b66 0x157453189030a8a) (w 0x82c29b820f00fa 0x9404081270516 0x51408b8750804b 0x11fc3ea87c71876)) (q (w 0x159403982010426 0x1ce012836705e2 0x1b3c3ea89ad0f8d 0x259c47b897519f2) (w 0x9404080730ad2 0x205c22481ec80e7 0x18645318a77138a 0x14dc5e28c73149e)))))) (q (q (q (q (q (w 0xbc417b836700e6 0x960408127004a 0x53a039c2950bb9 0xa2c3e587690552) (w 0x1f61d180810a1e 0x270c47d824b0e25 0x2ea41dd83d10e66 0x1f2c382821b053e)) (q (w 0x1f603e80810faa 0x5c41dc80bd01ed 0x28640c68115069e 0x5cc3e584a907da) (w 0x1f41a9807f87d2 0x14ca08bc2ef00fb 0x18d435d8baf037e 0x15cc23080b70aea))) (q (q (w 0x132425f828306a2 0x63411d84a9135a 0x1f543e587c7055a 0x45c00383e90b32) (w 0x1a7436786090dbe 0x1f467c8bcb09d6 0x1734040850f0a9e 0x298a08bc025024e)) (q (w 0x22e0458145852a 0x298a0a4c47914c5 0x5c666d814f88b6 0x49c04087cb0952) (w 0x1c4a012c117004a 0x32e40c3814517b6 0x49c0408117004a 0x2ebc2f28410804b)))) (q (q (q (w 0x182436f862f1016 0x2f2c27585fb0d9e 0x1c1414c829d19f2 0x1e143e687d50476) (w 0x1734040850f0a9e 0x1f436184ed024e 0x22a08bc025040a 0x45c36c83e706ea)) (q (w 0x1b2045c081024e 0x20409385cd0a1e 0x17245e141178116 0x87c4f282450f3a) (w 0x49c04581170403 0x22e01281b50102 0x11fc48a8b13050d 0x16cc2f041178116))) (q (q (w 0x74c3c38523031e 0x4a411d8c830506 0xd4c65c847f0732 0x5cc0d787d5055a) (w 0x94093828b000e 0x82e08b80810116 0xd0c12286af0d21 0x45c105821f13ca)) (q (w 0x45e0128081024e 0x18640c28c6f18c1 0xd0c1c683dd043a 0x1f410f89e51816) (w 0x5cc0128081024e 0x168a03ec1170116 0x1844276811f04aa 0x29a429180b7149a))))) (q (q (q (q (w 0x12fc2c5835106ae 0x8ec0c084a907da 0x1f2c3e382ad031a 0x1a6436f85990faa) (w 0x13ac0b0869d0d9e 0xa2c1a98cf90a0e 0x1c01281af0102 0x1f408b808b07d2)) (q (w 0x940da807d0402 0x16ba012c081024e 0x118414e83c9135e 0x39410d870508ba) (w 0x1f543e584f10056 0xb9c0ad87850f9a 0xa2c040802509ee 0x204012854f03ce))) (q (q (w 0x942a781e7187e 0x17e4405407d8102 0xa741e686cf08ba 0x33e44ce82bf0586) (w 0x1f2c11d87050436 0x173428787850faa 0x7e40158081024e 0xa2c04084f705ce)) (q (w 0x143c036807d004a 0x1b604081270b9a 0x242018ca301f5 0x6d417b82e280fb) (w 0xe544a28269081e 0x13dc1738a5b00fa 0xdcc09b82fa8117 0x18140d782e281cb)))) (q (q (q (w 0x23c1b380fb0a7a 0x23e27b825d01ca 0x9a417b81b515ad 0x13dc1ca8945081e) (w 0x14004815281cb 0xb52072c4f701ca 0x1c04580e5011e 0xa2c040812700da)) (q (w 0xce4140406d804a 0x3c42e0867101f6 0x14dc01688590f12 0x49c01284f700da) (w 0xf62012c28b0102 0x5d4415402d88f2 0xeec1d887c680db 0x1aa417f834f0752))) (q (q (w 0x1f4c3ea891f0d26 0x33e436787d115ba 0x2f4436084eb0d62 0x65c0db4081804a) (w 0x15ac161880a8117 0x1c141508299011f 0x1e143e987d50476 0x33e436780810a1e)) (q (w 0xdc0ce40e5804a 0x23ec03f851d01aa 0x11fc0c3852d0e26 0x20427a83531972) (w 0x148c35483bb01ca 0x1f4c2b5823b0b0e 0x1f540128cf90d9e 0x336c20f85be80ff))))))) (q (q (q (q (q (q (w 0x31c30940818f46 0xb0c367880a81ab 0x8ec3828cf90532 0x9ec66d40e58542) (w 0xf2414e86f10e4a 0x1bf43828cf9079a 0x45e2b582a10476 0x1f4c3e6878500fe)) (q (w 0x57a03fc7d5004a 0x47e35484e105b2 0x1f4c67c86cf0faa 0x146203fc07f004a) (w 0x11e421141378722 0x11ec1ff89d682a7 0x56e26685c10976 0x2e5c1ee801f076d))) (q (q (w 0x57e18880fa803f 0x5860f98233111d 0xa640bac29d17f1 0x2b743e881c502c2) (w 0x160c3c287cd0fa6 0x1ac45e5860900fe 0x49c2e6802509d6 0x20843238a5c830b)) (q (w 0xac399896108f2 0x406880c1182a 0x1940848713017a 0x61403f828b0136) (w 0x63e880251796 0x1f2a0dbcabf15dd 0xac2da80a1098e 0x199c22d80b70bba)))) (q (q (q (w 0x1c4c23381b70f8e 0xa2c5e682310472 0xa74300869d09f2 0x3141be83550532) (w 0x18240b0829f0e66 0x1f343e887d31796 0x49c03f81850f0a 0x2aea050c02519f2)) (q (w 0x152c1da82ff14da 0x3401541b7871a 0x199c03480b70e26 0x2845d481b70f8e) (w 0x49c1aa80c506fa 0x1fc14580010ed2 0x13ac3588cf90d3a 0xa74300829f0e66))) (q (q (w 0x6143e681c50532 0x1f445e5860902c2 0x63c280250fa6 0x2742006cacb0355) (w 0x7c53581b70b86 0x5cc01284eb0d62 0x61403f8001000e 0x2aec24f401f8fa2)) (q (w 0x1cbc09484670a12 0x25e4049860e80d3 0x1f2c25483f702ae 0x1bc03a852300d2) (w 0x1c4c00f87c71552 0x7140be81870302 0x1f441a98cb908fe 0x13e403f87850f9a))))) (q (q (q (q (w 0x1ac42838699030a 0x9401983e909d6 0x32000c1270002 0x287c16a401f8e5e) (w 0x219c4ce87510f96 0x116c51e85450b4a 0x13d429b8a631786 0xa2c000807f03ca)) (q (w 0x1c02019c025024e 0x61c152871314d6 0x1fc0f284f50a6e 0x94093828b0002) (w 0x67443940018066 0x257c0bd40258346 0x15ac254821b133a 0x1f4c3ea87d10f96))) (q (q (w 0x33e437886cf0f9a 0x128c54e8a888067 0x3ea023c36d008e 0x1a6190826d152e) (w 0xc8413688eb01f5 0x600087ac80ff 0x4169809b0ed1 0x28627a81e48137)) (q (w 0x25ec2dd84190b59 0xed43c3834f011a 0x86c19983bb1386 0x49e3e68785133a) (w 0x33e44cd807100d6 0x1f543b487cb0476 0x1b0c04d82d50186 0x1a6c09f412989f6)))) (q (q (q (w 0x215c09387cb116a 0x1c4c5d4807100d6 0x33e403287051336 0x1da404d82d50186) (w 0x49e09487d50476 0x96c03881670245 0xe8c3c287690f96 0xb5406180468247)) (q (w 0x48c1b440478136 0x49c287854f0136 0x6844a24047808e 0x2f941b183710d0e) (w 0x26dc52d893700fa 0x49c02384f70ac2 0xd4c04d82d50186 0x23403884ae808f))) (q (q (w 0x2b743c38c690676 0x1ac43e687d30fa2 0x1da4382827509d6 0x26c06180a3008e) (w 0x15d203ec03705aa 0x257c1e481a70b72 0x31a425481f30df2 0x15ac354870504ea)) (q (w 0x1f4456e87cb0676 0x22c3e687d30faa 0x13ac36786090d62 0x1f40238cf91796) (w 0xdc4b2878680fb 0x28e27c809b0186 0x28c04d85cd0065 0x28e13d84408067)))))) (q (q (q (q (q (w 0xf341e488af1196 0x161c46086d70da2 0x7f4049848e8247 0x17f43148617116e) (w 0x266c051412780e2 0x49c051c69d0de2 0x48c2948527034e 0xb52091c2c3057e)) (q (w 0xce03e80470066 0x8ec03ec275011d 0x17343e987d5173a 0x33e436786510a1e) (w 0x26c5e586090116 0xce1a980470066 0x11e27d8a5300fd 0x1f241da834f0319))) (q (q (w 0x1c4c3348787008e 0x1f2c10d80650776 0xcc36182d50186 0x2952023c09b09f6) (w 0x2b74032871307ba 0x13ac35880330fa2 0x16e4434407f808e 0xf4c33f854d0832)) (q (w 0x2674254833318ca 0x2b743e580650436 0x1b041d187cd0fa6 0x1fc019858317a2) (w 0xf7447c4047808e 0x14dc03fc0650e26 0xdd4061c09b011f 0x49e04d8033008e)))) (q (q (q (w 0x1f245c78cad01d1 0x11c36c8127084e 0x11c061809b0066 0xdb439a40478066) (w 0x26c2f186c50d86 0x29ac32a40c38066 0x116c389882105d6 0x26c0198cdb00ca)) (q (w 0x273406187cb0952 0x7a061c0470066 0x1d94323401f89f2 0x150c389845b14ba) (w 0x22ac03f8065133a 0xb54019801f0f96 0x1fe06180470136 0x23c061c71514c5))) (q (q (w 0x11c04d803300fe 0x416983530ed2 0x616980008067 0x11e53184811785) (w 0x842019c033187d 0xf0c11d834b0f52 0x4019876880ff 0xce463899c8003)) (q (w 0x23e41c833b105d 0x204dc25f0001 0x7ec00040e98592 0x4a60ff8000824f) (w 0x209fc68f0001 0x4ec000413d827a 0x4ce09980008277 0x2097c12f0001))))) (q (q (q (q (w 0xaec000412b8256 0x5ee167800082af 0x20c2c2d10001 0xadc000418d856a) (w 0x68615c8000833b 0x20d1c2b30001 0xb2c00041ab84ce 0x7ce411800083cf)) (q (w 0x2058c0b10001 0x229400041f993a6 0x7fe5b3800083f7 0x2100cb7f0001) (w 0x15ec000420b929a 0x8465688000841f 0x2109cbdf0001 0x3274000421d855e))) (q (q (w 0x92e25580008493 0x212ecc1f0001 0x52c000425f93e2 0x99e49780008297) (w 0x2010c0210001 0x2d1c2d1400180aa 0x15606380910126 0x5fc421834d0cb9)) (q (w 0x1e9451c4091880a 0x23a420280910b96 0x43c3a740919086 0x16720bfc7810f6e) (w 0x20ba134cb4716ea 0x43c3a54281944a 0x5fc27e87630ee6 0x1eea087cbcb111a)))) (q (q (q (w 0x86c3da417f8676 0x1ae40ef42878e92 0x2f5a0efc6530616 0x140c37c428b8546) (w 0x4ac0d642a38a0a 0x2a8447c412b825e 0x1efa154c4ef025f 0x17c20bfc7bd02fe)) (q (w 0x4f434040138026 0xfb438d413b8276 0xac07c88f5118e 0x193a156c5070d1a) (w 0x1f0c3a788c70972 0x1d3c08c84d0855f 0x1d9c3de87b10f6a 0x32dc44787968233))) (q (q (w 0x5e464382b38476 0xb9c28681a90c72 0x12b40ea42b589f6 0x1ac2db86750c52) (w 0x2e5447f8601034e 0x32dc16182bf03d6 0x1b3c025808b0476 0x644286863919f2)) (q (w 0x75633981a90746 0x1ddc5f88163002d 0x32dc4478b9511fe 0xfa428686390476) (w 0x1b74003859902f2 0xad40ea819117a2 0x153c093842503b6 0xa840bf401783e2)))))))) (q (q (q (q (q (q (q (w 0x5c047cc4d011e 0x78c597401783e2 0x8142b481a702c7 0x8ec0f585631652) (w 0x15ac0b184ae83ab 0x18a40ea8c4d011e 0x7ac0008071011a 0x8ec04582bd04ea)) (q (w 0x19cc36786390096 0x5c27d8cf90a1a 0x184a00bcb8b0322 0x7c41168001011a) (w 0x7560b68bae82c7 0x5b41d042b5840e 0x184c5e6416d8412 0x20442fe81a68413))) (q (q (w 0xb9c2f882c3056f 0x93c44782b3051e 0x1c414c829d0e0a 0x33e4367823b03d6) (w 0xace28686390116 0xaf414c807102c6 0x1c14045829d03d6 0x33e436784fb0476)) (q (w 0x12320b1c50d0c72 0xf341e4834f0392 0x1ed44f7821b0952 0x1ac60b82e710ae) (w 0x1edc032871100e2 0x1a6427d81630f02 0xec57841638a0e 0x32dc16182bf0bf6)))) (q (q (q (w 0x7140e4c705053a 0x1d8c3b987770ece 0x153c286863902c6 0xae603e882882c7) (w 0x184c0f8808d0001 0xae40e2888f0577 0x7ac15e829900e2 0x8ec382808b053a)) (q (w 0x143431c8cf90d9e 0x98c1d98c168593 0x1ef43548693045a 0x1eec165cb4702fe) (w 0x1b3c5e886c10592 0xec43b642c999f2 0xbfc1dd83a5069e 0x238413186a90d26))) (q (q (w 0x1ddc3b38779038a 0x33e436086cf0592 0x58e2e6816317a2 0x2c1c5e682c3175d) (w 0x2a426986290c62 0x215c40a89ef069e 0x321c038806b05ce 0x1e8403287230a9e)) (q (w 0x143431c881f0ef6 0x20c40b081748593 0xa64164817580da 0x11b428686390d66) (w 0x1e8440f87bf1056 0x5c2e684fb02c6 0x1d7427085ee802f 0xb6414e803b02da))))) (q (q (q (q (w 0x1ddc0e28299196e 0x153c0be87630ee6 0x2f444658c8f02f2 0x143431c8cf90d9e) (w 0xbfc4d28aaa82c7 0x71413186a90d26 0x5f43bb877911c2 0x33e436086cf02c6)) (q (w 0x323c0bc83e917a2 0x305464b4017802e 0x2074167c0650e3e 0x2414583827885a3) (w 0xbfc05485170c52 0x20641da83b7069e 0xa640ed85ed07ba 0x1ea441387fb0e4e))) (q (q (w 0x1ac03282a1104a 0x9740e2807100ee 0x1434359801709f6 0x2a213cc67305ea) (w 0xf743da83b5069e 0x1c460b81e10bda 0x1d9c3e180650e22 0x5c13c87810f6e)) (q (w 0x1dc56487fa84f3 0x19448f872705fe 0x143435982a10502 0xdba169c2f50503) (w 0xd6c00a856f007a 0xb4c26c403d8aae 0x9cc30a86f285a7 0x1c403586cb0a56)))) (q (q (q (w 0x2dd42cf82610132 0x1d9c1348b470f86 0xb4c3c087b70f76 0x13ac37386b30dbe) (w 0x5c13c8cf90a1a 0xac13682e08133 0x180c0e2829101a2 0x78c29a426189d6)) (q (w 0x9ce0e282698a26 0x115c4c982ff14dd 0x344015826d08aa 0x3d213cc1c5017a) (w 0xaa07ac3bb07ba 0x145418285230f32 0xeda16ac50d0d66 0x822170c5ed01ea))) (q (q (w 0x9cc27f829d1606 0x160c31485bb0d76 0x18e403580710b9a 0x1acc130825304aa) (w 0x9840cc81c50a1a 0x264078825d05a2 0xaea104c4fb002e 0x8e416f824f057a)) (q (w 0x18e467c86510532 0x1d8c60a870b0a1a 0x1c2a129c1db0ee6 0x18660a825300c2) (w 0x1845848b590b21 0x1ddc59b81c50a86 0x26427d825d0412 0x233416a4061802e)))))) (q (q (q (q (q (w 0x9cc277859b0e42 0x66412a86290d76 0x6dc17b827904c2 0x143435985cd0b06) (w 0xf2104c065038a 0x2541388c69095e 0xcc40ef85f10522 0x1e2c2778c7d04c6)) (q (w 0x1ac10487f50fde 0x160c0e2807100ee 0x180c28686b30b9a 0xf641bd403d89d6) (w 0x2459a81070652 0x2e9c0008085000a 0xbdc1118219044a 0xed41db88f90b26))) (q (q (w 0xeb41ee82450c8e 0xb3c3f9871f103a 0x601e807700ca 0xb3424e83e50d8d) (w 0x2abc1c485550976 0xaa41dc83bb069e 0x143449a86b3036e 0x263bb88e10ef2)) (q (w 0x165c1ef81dd155d 0xe9c01585550ad2 0x1db45558b590752 0x148c17f80091612) (w 0x23840e28c7d123e 0x24d400087770ef2 0x264030850d0d66 0x305460b4001802e)))) (q (q (q (w 0x97424280650e22 0xf7415440618ece 0x1843de8c1712da 0x1eec3b3850d0d66) (w 0x5c27d80990002 0xedc17f82ac8003 0x1dc0e783dd0bda 0x73a030c0070dea)) (q (w 0xb5417f86f51592 0x18a435d82730b36 0x1842e680f100ee 0x180c148819904aa) (w 0x71428684eb0d66 0xfa40bc80d10b06 0x335c00b84fb0002 0xa8413440618002))) (q (q (w 0x8242c1890b09de 0x1dc31486bb039e 0x714148819904aa 0x1acc1f4817901a2) (w 0x335c27586030a1a 0x186000801700c2 0x3c4606829514e5 0x13ec12e8b370ce6)) (q (w 0xedc1ee86f4810b 0x1354131876d05fe 0x1ddc0e280850ef2 0x41f4817900c2) (w 0x6d45944001802e 0x18627d82b2802f 0x18441581c50591 0x9bc27d801703e2))))) (q (q (q (q (w 0xad465b40618002 0x21611d8705053a 0x1dcc3bb877b038a 0x413780610ec6) (w 0x1862a7850d0c72 0xd3c65b80a9038d 0x5c4f782c303e2 0x25b42f688570f6a)) (q (w 0x1efc382806b182e 0x1843db87bb0ece 0x18e4000826f09f6 0xcc418540178a1a) (w 0x1dc185838480c3 0x14040fa81970a52 0x14343598c7d0662 0x64404ac1c504c6))) (q (q (w 0x2bca047cc4d011e 0x7ac103809500d6 0x1c14045829d196e 0x18e467c86cf0476) (w 0x5d204ac1c50a1a 0x173404a87a1103e 0x18e413781c5011e 0xae2047c50d0d66)) (q (w 0x20ac11d87050542 0x33e4367808f0f36 0xa4404985a2811f 0x32dc00a84af04aa) (w 0x23840e28c7d0a52 0x1dcc3bb877b0ef2 0x1acc31c826f011e 0x13ac36f86030a1a)))) (q (q (q (w 0x1eec16587be802b 0x1b3c49a8017002a 0x560008cf90a1a 0x1dd200bc1c5049d) (w 0x1a4015408f94ca 0x5a42f682b680d3 0x6fc14782c30fe6 0x2f3403b86070386)) (q (w 0x41378507049e 0x24e3bb881b0f36 0x1ac31486530839 0x2c0c27586030456) (w 0x41378093160e 0x24e3bb881b0f36 0x1ce14a808f00e5 0x24c0f88af501e6))) (q (q (w 0xbd400a800109f6 0x94426d8156811f 0x5c0f88af504c2 0x24e67c865109f6) (w 0x2665cb8bd905c1 0xbfc12a8905123d 0x13ec52982e104c2 0x1ac038800104de)) (q (w 0x1acc0328233046a 0x24c28388af0a1a 0xd02078c015011e 0x2c0c314865304aa) (w 0x3c43c587ef160e 0x180c000826f0126 0x23c035807709d6 0xb0c41281d48127))))))) (q (q (q (q (q (q (w 0x65c5e682a1053a 0x143431c81c5002e 0x31c20e40f18a9e 0xbfc1708c5e81e7) (w 0x8cc07989050a2e 0x19404980f1046a 0x4137807100d6 0x141c45781c5002a)) (q (w 0x13ac301850d0d66 0x1cc3954093811e 0x7c4078c29f15ea 0x13ec0784107802e) (w 0x2bbc1ee855e81e3 0xac1af872a82d3 0x95414880cb017e 0x3c40b4876d039a))) (q (q (w 0x8c411c8b030e16 0x413784fb020e 0x1b7c30181c5002a 0x1dcc3b1808f09d6) (w 0x23e04986730126 0x71c049c633175d 0xd3c24380a90bfa 0xf743da83b50952)) (q (w 0x1ac60b82c30bda 0x1945e6871100e2 0x1edc3c0854f04de 0x18e428386990ece) (w 0x2f645cb40a98a1a 0x305c1158098817f 0x2a411880650e22 0x22bc3b380150002)))) (q (q (q (w 0x1eec28686b30a0e 0x27f4034408f811e 0x69c05986290716 0x1d6415e82c30e82) (w 0x13945e6829f053a 0x1c7c1ee83b705fe 0x9bc03b80650fe6 0x206c3cd85070d1a)) (q (w 0x8ac079862880d3 0x9bc1698069160e 0x13ac30180150002 0x23c3bb881b0f36) (w 0x7dc10382de80d3 0x18c435e827309de 0x3cc03884d30a56 0x65c2e681c50b06))) (q (q (w 0xa7c24d40998076 0x24555802b0153 0x31f4131852305fe 0x194400b80990ef2) (w 0x180c28686b319f2 0xb4c03481c509d6 0x2ce2004c015011e 0x8cc48285130a46)) (q (w 0x3cc038806b046a 0x1434359826f036a 0x8c40e284eb0c06 0x8d41198bf88167) (w 0x2cc3b1877311c2 0x9bc16985cd0012 0x1acc00a85830002 0x1a40e2808f0a1a))))) (q (q (q (q (w 0x156c11682628013 0xed41db834f05fe 0x24d460b896d07ba 0x2d1c3b387bb0a1a) (w 0x5404780090f7a 0x562f68c168013 0x19cc034c0731819 0x1ddc00b81f115ea)) (q (w 0x240bc84fb02fa 0xaa40bb408f8002 0x73c0ab83dd01d2 0xa440f8807704a2) (w 0x1bd466b81c5002e 0x143435983e901a2 0x1a2074c4eb0c06 0x1db417f877f110a))) (q (q (w 0x71426a82631886 0xfa407487770ef2 0x40048179011e 0x416e80088003) (w 0x40b180088003 0x23e66b800880d3 0x1db2074c17d0011 0x135434986a9131e)) (q (w 0x323c074877911c2 0x143449a8cf90d9e 0x1a404783e90002 0xa4a000c00902f2) (w 0x51c04f400991b6 0x2343ac8c8d0c52 0xac1fe86810256 0xedc40882ff0012)))) (q (q (q (w 0x19438f83dd1512 0x248c2c1854f04de 0x1fcc40d879b09f6 0x26000811500ee) (w 0x2440e82cf05e9 0x1152004c4fb04ba 0x13613682fd009a 0x1c3438e81e10e4d)) (q (w 0xc0c3b0406980ca 0x13fc32981e11606 0x4ac17f891f0336 0x1a41ee83fd076e) (w 0x4c4918a53009a 0x2f428686b300d6 0x9bc08a85f1018e 0x1cc0d08af4809b))) (q (q (w 0x1cdc3c581e10ff6 0x4c03b804d0fde 0x4542f880c70182 0x7844c68818809b) (w 0xd3c48f819b09fe 0x2a241db83b505fe 0x294c13c806907ba 0x1acc28386990026)) (q (w 0x1a62f880c70a1a 0x1fc40f080df0ff5 0x1a43f787370f16 0x304063802b009a) (w 0x242f8801301a2 0x974000811500ee 0x2dc4243400989f6 0x159c44e834f0ee2)))))) (q (q (q (q (q (w 0x13627d8001022a 0x8c411c81690e15 0x1ddc02681f1002e 0x1a605a8446809b) (w 0x32c29582150ccd 0x1a4039c7730ec6 0x23e3b687771556 0x2bd42b381dd06ed)) (q (w 0x19cc27d89230342 0x1bc03a808f0056 0x1acc301804d0eda 0x13ac3468699115e) (w 0x400485070a1a 0xf7454481d08013 0x141c3d887110d32 0x243b3807700ca))) (q (q (w 0x5b2004c001022a 0x394159829d057e 0x1e6c40d882b0e0a 0x146420a408f8a9e) (w 0x1154136847106c6 0x133c4958c41014e 0x24a04fc92305ce 0x64431482c30476)) (q (w 0x153c04f808b0096 0x31c05e850d0c72 0x181c27e802b0be2 0x24e0e281150a0e) (w 0x8ec04fc29d0c25 0x1fbc3c58299173a 0x23c0e28093190e 0x17c400980c700d6)))) (q (q (q (w 0x408a84fb00ee 0x143431c8cf90ca2 0xb0c0ea408f8012 0xa645ce823b053a) (w 0x1dcc3bb877b038a 0x19442a7808f0ec6 0x24286863919f2 0x1ed403d89ee811f)) (q (w 0x305c4b682e710ae 0x141c34c808f0ece 0x408a84fb0012 0xa6414786128013) (w 0x2e7411d807b853a 0x23e3cd881b1056 0x19ec45786cf0515 0x247c03085128127))) (q (q (w 0x143435987a100da 0x4ec14b4061838a 0x1fcc047871f07fa 0x143431c8cf90ca2) (w 0x17c4032801300ee 0x26400b4013822a 0x1944140803d0166 0x180c28686b319f2)) (q (w 0x181c27e802b0026 0x4542f880550a0e 0x400484eb0dbe 0x18414c8094807b) (w 0x1ac0158013007a 0x1dc2f884fd00aa 0x141c3038001022a 0x4e00484eb0dbe))))) (q (q (q (q (w 0x9c1bd81ff0711 0xedc1dd8049092a 0x19ca013c3b9110a 0x9c555802b0152) (w 0x14343598c7d0a46 0x7143bc826305fe 0x2400080130eee 0xd3c4d385168027)) (q (w 0x1a4c11682290b12 0x1b3c3df817f0ad6 0x1b0427586b119f2 0x1ef43dd8b4717a2) (w 0x9c1ee812e804f 0x19403b87110f62 0x4c5a387670f76 0x2600484eb0d62))) (q (q (w 0x1fdc3c7807b0e09 0x31c01583130fde 0x1c42f884fd017a 0x1824045888d00ee) (w 0x1b8443e40139796 0xf612d8814804f 0x12635d81a5034d 0x2c1c11740558bfa)) (q (w 0xa8414e8825095e 0x13f40f740618532 0x1b65e5888d0be2 0x1ee1b981290ac9) (w 0xfc44fe8c4b13d9 0x7ac02486630c52 0x1a3430486cf0116 0x2f2c67c829d0532)))) (q (q (q (w 0x1c411d87050a0e 0x2563878912811f 0x1672047c2a1011d 0x2661f68a3517aa) (w 0x29e004814916c1 0x298a054ca4f0289 0x14dc14f872b0702 0x2cc04c87708167)) (q (w 0x13ac36f85070d1a 0x5aa04cc4ed0ede 0x214314828d012e 0xa7414c85e5034e) (w 0x39438286090ae6 0x143c6438bcb0026 0x25e03b878b0fde 0x2429b8a4f042d))) (q (q (w 0x116c06e40b39612 0x2cc01580d114c6 0x317c004854f012e 0x8ec1618052812f) (w 0x1d8c28785cd173a 0x321c33986cf0eda 0x2467c8bcb0cb2 0xcd4039809880a7)) (q (w 0x1d403780a70ede 0x243b68507115e 0x25c339809700a6 0x1ce14c8b0280a7) (w 0x321c3c58c6701c9 0x14c004850f00ee 0x25c0f28c5e812f 0x25e02984f50012))))))))) (q (q (q (q (q (q (q (q (w 0x143c3bd8b4b01c9 0x1d8c02980090133 0x79433940a7812e 0x13d404b80a70167) (w 0x252029c00900a6 0x25600480530dc2 0xf4047c3a3011d 0x22c2f680950056)) (q (w 0x4c304811502ce 0x14c1d1850f1796 0x3cc160403d8012 0x14841dd81bd02ba) (w 0x4d4353831f11f6 0x141c3038489006e 0x3da04bcbcb0c9a 0xc40a892d07da))) (q (q (w 0x22c0478709012e 0x4c015860902ce 0xf427a80271796 0x24029850f00e2) (w 0x69c06685fc804f 0xc3466f861a807b 0x23d4197843d015a 0x13ac36f80d9055a)) (q (w 0x1cc272408f8056 0xfb43c988c50b76 0x166401589fd088e 0xb842f6809505fe) (w 0x22bc36f811502ce 0x141c275806d0d1a 0x1ac0048053004e 0x1b92039c06500e2)))) (q (q (q (w 0x124204ac727050a 0x25e0c18c93175a 0x1392053c0e71069 0x144432f80610456) (w 0xdc2448095011a 0xd3c0538ae901ce 0x18243608115068a 0x1ac5e58bd100da)) (q (w 0xac068806500e2 0x13d40f284f50cee 0x3441d1808e80c3 0x184038806b0056) (w 0x19dc01381e50a1e 0x24029807309ea 0x26744928770804f 0x18618d842308b6))) (q (q (w 0x196418a884b0495 0x14c1b680271796 0xc8a036c0270ef6 0xafc2f28085051a) (w 0x182432c80e5173a 0x1dbc03687711796 0x14c287877b00c2 0x9c00487730ec6)) (q (w 0xba429840618a9e 0x78c14d86230d7a 0x17a42ea8275058e 0x12e446586e90c9e) (w 0x95c3a5869f0d42 0x24243bf824b08c6 0x10bc1ba823f0ede 0x1d8c029850f06da))))) (q (q (q (q (w 0x153c01380090ee6 0x19ca036c0610b06 0x9c02980090db2 0x53c3bf407380c2) (w 0x143c5b88c390032 0x243b180530746 0x1cc3b780610a9e 0x66013806d0ee2)) (q (w 0x6400487630131 0x6427a80b3004e 0x305c00cc009004e 0x54099874e804f) (w 0x565e586591412 0x286422e80ab0919 0x26741f683330792 0x543da821b0952))) (q (q (w 0x1a641d187b70ece 0x9c211802b0a0e 0x153c00c80410012 0x14bc3928a28802b) (w 0x1c1459783cd00fa 0x141c457823b0d52 0x14e2b58cf90d9e 0x1efc3db87810a1e)) (q (w 0x1ef402084230056 0x2401387bf002a 0xb1415740158032 0xdd411f824b0e9e) (w 0x186020842306da 0x1ed461c8a630f85 0x104211802b00c2 0x2e6411b8a2880c3)))) (q (q (q (w 0x2dd43e1802b118e 0x28467c869d0dce 0x108c00a858300c2 0x143c00c8041004e) (w 0x1f2004c17b0012 0x5667c87050d9e 0x207a00cc07103c1 0x9e2808503165e)) (q (w 0xe8466d8635016d 0x202c31585710bce 0x9d403e82c3100a 0x18242e687050476) (w 0x33e436780271796 0x18607a88f88083 0x782036c3710491 0x13d2039c0c9019e))) (q (q (w 0x1f629b83350152 0x21609982650855 0x7fc200800f0395 0xdc0b9827f01f6) (w 0x3e6068cd30dea 0x36a047c17b0001 0x4cc0048007013a 0x49c0f381568133)) (q (w 0xe6c05881ac813b 0x87c0a283d700a2 0xf7447d8c1513b6 0x2860be800880a3) (w 0x63c0e6832b0b59 0x2d42046c133011a 0x2241f0824d03da 0x2740ed84e6814f)))))) (q (q (q (q (q (w 0x9ac17f83010a3e 0xd3c1d5891d1082 0x23433689b90052 0xfa400381730b9a) (w 0x2843b987630012 0x1ec33985230266 0x13244d685690ae2 0x1de433d88af0d9e)) (q (w 0x5342838cf90506 0x303466986f507d2 0x1ee050823b0012 0x20fc19582550281) (w 0xc942ce85a305f2 0x293428f84ed05fe 0x1a3433d83ed03a6 0x23627586df0a0e))) (q (q (w 0x2244ae804f0225 0x1c0b980a71746 0x183c5b88a18809f 0x26f427685a304aa) (w 0x1dc41f68763000e 0xfa427586df0142 0xbc02740a98012 0x1c04681b1035e)) (q (w 0x334c37a87730ec6 0x1d40548771181a 0xfa4141852300de 0x1db4680807b0476) (w 0x240c0877b02f2 0x8c086402f8142 0x93402d80a7052a 0xa404480830d46)))) (q (q (q (w 0x1bd40b980a9005e 0x5e40c08c0d19a6 0xa0c291807500de 0x8ec680800900f6) (w 0x8e050876d0ef6 0x245c06581cd0481 0x8c3bf81b90782 0x5e403d877107da)) (q (w 0x1d8c00483e9000e 0x34043b6877b0ee6 0x3aa011c17b0142 0x4540998771086e) (w 0x3a017c3e9000e 0x2641b084f514b6 0x2466986f5010a 0x12fc2b88086801f))) (q (q (w 0xeba027c5890992 0x13c1dd84e31846 0x25ec247834f007e 0x8ec3b9854f16e2) (w 0x141c45786990d1a 0xfb41d18cf90d9e 0xfa4050800f0ee2 0xd64246403f8012)) (q (w 0x34c26f841b0c1e 0xbfc22380f90196 0x13d43bc8003125a 0x1bd43b18179007e) (w 0x141c34c868d0302 0x284007877107da 0xe0bd800907d2 0xc0bd80a10ce5))))) (q (q (q (q (w 0xe050877b0046 0x3e669802f011d 0x8e00180a10012 0x1e426f80cb1469) (w 0xec3b8801114d2 0x5c08a81330d9a 0x334c3b181790002 0x1a64346823b030e)) (q (w 0x241f4877b0a0e 0xe8c05080030eee 0x310a000c17b0046 0x1c03e877f02f6) (w 0xc02886728007 0x437a8cd3181a 0x5ec050800902e6 0x24050800f0007))) (q (q (w 0x1341548778800f 0x141c34c817b02f2 0xc3bb84eb0d62 0x400383dd0142) (w 0x16f2000c0090dea 0x1ca2001c4b9058a 0x1e14f87451412 0x6a4287807f18d5)) (q (w 0x3e18380688013 0x2008c36d04cd 0x14f43be4001830a 0x5e16b86050c6e) (w 0x8e0008c5f0b09 0x1a5a017c1091795 0xa7c3b3403f80ee 0x5ec01f804d8e56)))) (q (q (q (w 0x14fc471403f830a 0x49c56b842505e2 0xeda027c4f703f6 0x1ed2028c3b501de) (w 0xfa02dc7310afe 0x13dc17340698dc2 0xfd4396801480f3 0x143c1cf8cab0476)) (q (w 0x5ec01580670056 0x1342e6800100f2 0xfc0bd806911be 0x1d142b580e480f7) (w 0x1f614f872d0e86 0x15c4038806b02c9 0x86c056833308ba 0x1d1439d899d01ca))) (q (q (w 0x16c14f873d0e5a 0x237c015850f0b0a 0x40bd806900f6 0x1ac02087be80f7) (w 0x1824045804d00fa 0x5ec034807b1796 0x1b6402340418a1e 0x30c0bd80d70002)) (q (w 0x10601f80410002 0xc9c003811510a5 0x2c4c1b68a890496 0x119435f4007807e) (w 0x2a2400387310776 0x310443f88df0056 0x5ec1b6803703e6 0x5ec026803f0002))))))) (q (q (q (q (q (q (w 0xec40ec8980800f 0x4fc136831d06c2 0x101412f84b3169a 0x11e01b800102f6) (w 0x1a6000802f00f9 0x1b8c29385ff0101 0xb0c4d78b2f034e 0xaac38286cf054e)) (q (w 0x1eec3de856b19f2 0x1e043db87310f7e 0x11c46f804d00d2 0xfc0bd800709f2) (w 0x1e02085cd0002 0x7c023c0010e71 0x10401f8001000e 0xa7c0178740800f))) (q (q (w 0x71c309401f8002 0x1c403582a70586 0xaac38280ad0c12 0x1cc43dd87b51796) (w 0x8ec00f87810f6e 0xfec5d280e080d3 0x1c4442b826d094a 0x1ee000817b00ca)) (q (w 0x13203ec1670069 0x1fe46f8a1700d2 0x9d45c880c7013d 0x1cc407f899c8103) (w 0x1c4013808b0102 0x1c1457e86cf0c12 0x5ec0348cf91796 0x1fc010804d0476)))) (q (q (q (w 0x1c020800102f6 0x7c03e8afc80d3 0x191c40e407f82f6 0x42403282cf0e3e) (w 0x1212040cbcb0002 0x40fd87d70c8e 0x21403d84f8810b 0x1fc0328711182a)) (q (w 0x3054042407b82f6 0x1c03d407f82f6 0x13401f804100d2 0x7c5b0403f82f6) (w 0x1d9a00fc17b11be 0xfc015801f00b6 0x1e0bd8041000e 0x4fc49687c102bd))) (q (q (w 0xe1a00fc00102f6 0x1e241e7809b03d2 0x7c002831f128a 0x7e43f8972800b) (w 0x30340bd800704ed 0x4243f94007830a 0xfe0008bcb00ee 0xdb4008887f1881)) (q (w 0x60c5ca4011806e 0x185c34e80968083 0x4017404d8266 0x10144b886a4805f) (w 0x114a02dc001062e 0x11e44dd84dd183a 0x427b872f000e 0xf2c03c801680d3))))) (q (q (q (q (w 0x13dc0bd872f00d2 0x6743e040178002 0x1e401140698db6 0x4b407d40238002) (w 0x427b80691442 0x5e0bd80170046 0xb400882011859 0x400380e3080a)) (q (w 0xc54428891e8047 0x3445f88aab0ef6 0x8ec106875280d3 0x17e42e8407980ee) (w 0x148c03b878b180a 0x117414e82990bc2 0x195a03dc07908c2 0x1d2c18a8d010972))) (q (q (w 0x1db203dcc8700f6 0x32c06980691856 0x135a034c00101a2 0x224408a80b900f2) (w 0x1ec22d829506ce 0xac2a7800700d2 0x1a660b80170046 0x24a03cc017007d)) (q (w 0x2aa203dc6b5109e 0x1ddc3b6807b12b6 0xac244854f00f2 0x30ba03cc0170046) (w 0x32c069876d00f6 0x403c80d117e2 0xac00b84890a9e 0x12f40a540238046)))) (q (q (q (w 0xa540118c8680f3 0x305c003806900f2 0xed41dd81308047 0x1592034c02306da) (w 0x11f41cb83270342 0x1c2203dc007052a 0x1ec3b284cb00d2 0x8c1b68001076a)) (q (w 0xb410082b08047 0x400380e3080a 0x91c2618bc480d3 0x19438b816f018a) (w 0x1c07e800100ee 0x1e40624085808e 0x1a744278138810f 0xeec23384910b82))) (q (q (w 0x12e45848b59145a 0x1d2a044c0011042 0x2aac3bb8089010e 0x1c0008821010a) (w 0x1a40158023008e 0x20a023c01702f6 0xe740148289020a 0x127c5a88a770bae)) (q (w 0x67c16d85930b1e 0x4a40c681a10346 0x2f1410781f300f6 0xa54510857706ce) (w 0x1212014c001000e 0x11a034c64714e6 0x8e0bd80230052 0xa60118c5f0ce5)))))) (q (q (q (q (q (w 0x1874023c6390391 0x62441287a91072 0x104068854f0306 0x106008802b01a2) (w 0x1eec292884904f9 0x1043e188c70f7e 0xa41b680110ce6 0xfa008c023002e)) (q (w 0x106015801781a2 0xdb40f98037003d 0x1340c4401f8002 0x7c01580d10bda) (w 0x7e01180290ce6 0x7c3b381590769 0x5ec008802906da 0x7e09985ec8023))) (q (q (w 0x3ec620836b0c6d 0x1f9c00e825f136a 0x427b800708f2 0x2bd419686048047) (w 0x1704011804f05ae 0x8e00084f710b2 0x296c20a813701f5 0x13dc42c85c10046)) (q (w 0xd72011c0010022 0xa603b803f02ce 0xa1a01fc3bd182e 0x441de803f0082) (w 0xeec028403f8046 0x4010823b0506 0x11e43b288a90a46 0xfe003803f0002)))) (q (q (q (w 0x1c42fe80491739 0x206c3cd88111056 0x1944367829d0532 0x34467c802f0be2) (w 0x13e01585cd009b 0xb0c31c81c1175d 0x2f342868635135e 0x267411d83c9016e)) (q (w 0x1ed43df87bb0436 0x153c02787810f6e 0x714023404f8056 0x1d9c3bb877b0a1a) (w 0xfc02787630ee6 0x8e008854f0046 0x9c04585750091 0x266c31c846108ba))) (q (q (w 0xcfc14e82990d9e 0x8ec3828cf90a1a 0x284c092403f8a1e 0xa64230845d0c52) (w 0x33e419f80ad053a 0x82023c4a901a2 0x12600084f10012 0xfa027c0230011)) (q (w 0x124015804f0542 0x13e01180010b0a 0x13c019c0330f69 0x64400880230092) (w 0x1f401740498046 0x13e150882f1032 0x13c01582a10099 0xf2425b85ae809b))))) (q (q (q (q (w 0x86c23584690e0a 0x1edc3da87c3133a 0x644339804d0f02 0x5ec00880230092) (w 0x406182208047 0x1dc32387f08093 0x37c42d88211612 0x124000800708f2)) (q (w 0x12402080110046 0x10660b80110046 0x10400383e70189 0x9ea020c0010046) (w 0x2cdc1be82050c46 0xa744108a73018a 0x232c22d83331602 0x2abc5b88bd119b6))) (q (q (w 0x1043b187730ece 0x153c00380010b9a 0x10601185830022 0x232c03b8bab0bd1) (w 0x26640de82910c8a 0x2c12885690a76 0x171428585eb0b6a 0x25cc227812912ae)) (q (w 0x7412f80bd125a 0x427b825d0086 0x1fb461c87fa8017 0x44005802b00ee) (w 0x2e60b80410046 0x19dc529806d0009 0x427b825d0016 0x62002c0230022)))) (q (q (q (w 0x1f0c005c0350236 0x13c3c087b70f6a 0x6602080050022 0xbc4178c391021) (w 0xac019801d81a2 0x10400880050032 0x160bd80410ce6 0x460008103000d)) (q (w 0x334a00cc17d0009 0x2cda00fc005003e 0x3ec01888771812 0xa5409980af013a) (w 0x8e000800700f2 0xf9433c85a90941 0xc6148864b0c92 0x71401882510045))) (q (q (w 0x161455581330eee 0x18245d740238002 0x81460386330d6e 0x32c08681550a22) (w 0x1bc03a8023017a 0x5cc2a78c8f0476 0x1ddc0e2876307d2 0x1e414a81790b0a)) (q (w 0x1c000800519a6 0xc64108b368047 0x3354011821114e6 0x1c03c801f052a) (w 0x1437a800119a6 0x5b42f7401f8032 0xec14e829905b2 0xa52011c1c5196e)))))))) (q (q (q (q (w 0x2f4291810d149e 0x1ddc003800f1552 0xce10880010b0a 0xf9c60a82950061) (w 0x1dec10880330eda 0x230c35886390046 0x13ac28688cb0c06 0x1c00f8b7117a2)) (q (w 0x1bd466981730a9e 0x1d8c00283e902f2 0x642c287770ee6 0x5ec00c86730002) (w 0x16c09e8024800b 0x400380e3005a 0x425380a48033 0xfcc015401f8266))) (q (q (w 0x16f2011c0bd01a2 0x1dc3fa8c05192a 0x1c00081530042 0x1d5401f8c04804b) (w 0x1c43d7822b179a 0x1dc67c8bcb0ca2 0x4012802b01a2 0x25c414a40318b9a)) (q (w 0x169c2d5819d1382 0x19a019c001000e 0xac01dc0d1029e 0x2f3200cc0310032) (w 0xc34115866f135e 0xc14013808b0f5e 0x484367863900e2 0x118422e829d0072)))) (q (w 0x17c467c850d1796 0x122400080770c76 0x8c09981430a1e 0x7c01580010266) (w 0x7c015803b0032 0x198032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,62129587879965),(2,1925278),(3,152),(4,9150666037732418920480),(5,64984227366762148650024991),(6,9187564044875112022223),(7,886468442723354571917809344534),(8,14497276051),(9,72544072392325175194148890),(10,36271944034540772043014176),(11,8486430063262079123487),(12,616564870247948983137940537375),(13,995415378846400626),(14,74961887300213466439352351),(16,131955824672880),(17,66195403932360796061032471),(18,616566683747412930868208205855),(19,24698028133),(20,69521278376644488183676959),(21,14362787926),(22,1121516718168154259),(23,463901000336662550),(25,9187564043226381508787),(26,968323949811458074),(27,14698537099),(30,16617195782774502693846629036859809815),(31,39881525622728106539649575339776278559),(34,1010265470147019749198259290134),(35,38385657287717802528943236560831381535),(37,1117024661197520928),(41,34156102466767191441424416),(42,33615875857147258489749970348750086727150963220486),(43,72845898136035275971076235),(46,12175256457150223441930),(47,508965587872120849),(48,871582634071660676407038836752),(49,264946977058585739778976874513),(52,616566985314699461338707664950),(57,36573695783989135871827991),(63,75264524619585921307779126),(64,5050916747929258346861968987774998),(69,20268843043),(72,74962034910267431640809586),(74,614091105789508485208031035408),(81,68457675954360090751414883692145147936),(82,990912328974418034),(91,1837523629521952844),(93,968390482010407065),(95,886437913546812417843904962598),(98,1121528812057862258),(106,3367548648061371598905735853203326744133820422),(111,1121528812796190873),(113,9187464955233519591538),(115,8080218887670598983702),(118,986406528108871734),(128,8892366588004559020166),(133,69823546725036846611693599),(135,6715326497339147026458),(136,34458075604196274656034848),(139,34458555305117729239089184),(140,70730204155713533485744182),(142,616566985867926131068355354738),(143,202317723688993),(145,10962533576283664647589790623673750583899045756959),(153,14698127515),(159,98415552807026),(168,9187564044875917033643),(169,1121523315238363289),(171,103366039781530),(173,616563963110808357464184070258),(176,1360145918250639405),(182,269902968788015713165857013770),(184,1121528813869301792),(188,12214255649),(189,183),(194,159),(200,136355549462640),(201,579424250811919991410277793906),(211,14905419600110310195234),(213,12013690994),(217,297140067983796383705364447264),(221,194621209362531),(235,856725236946700783730016108570),(242,9187564044875917443254),(243,12684992669),(252,120410617757835),(253,136904365744242),(254,122414291183437625738649622),(257,72845861084894750093549713),(261,120960977100914),(265,120960977576075),(269,6107562016),(270,927827845304074318),(275,465522895143708307142464802077541291606022),(286,596756922297662218694423920672),(289,1044921980941951006),(300,995412629731557490),(317,7707612789455434058513330266013768),(337,827484),(338,136904768397426),(348,7464506159599862629362946181300258),(388,1540279456911450119),(414,1049459124130234482),(415,69823103854494864977952799),(421,66528037437472),(426,136903493099634),(454,132505379938511),(500,704545),(514,120410953375858),(517,120410684416114),(529,127008090284239),(563,132505379938449),(578,819754099772031030),(584,193520221159456),(599,32342455257716895141478406),(601,1017933926738837618),(614,1040451924674601105),(629,420),(636,15705358563),(643,428),(646,424),(666,891425031574052344718489354278),(674,1085495068377948360),(698,1824012830304206920),(728,134154512908402),(734,508965587939459104),(768,15089887040847405711394),(769,3449143),(771,3514655),(775,10276976397484404739489798),(784,9187564043217320509472),(796,3481903),(822,711649014735487006),(825,136351656951838),(836,136354072559709),(841,1630365194696540234),(842,3416411),(852,202317723689040),(856,3449191),(864,3416427),(890,10604380193),(892,7785513052),(893,118211460325511),(894,62129588273200),(896,75264524655623512339390578),(898,7583793184),(903,127008023109785),(914,3689767689093768347682),(919,1121520566727778418),(932,1080977172481056822),(961,819735405792378934),(966,927821796849270862),(970,981864992377716826),(975,70726329902555008782991400),(977,63779258589276),(983,8782565635006296249892509514383366),(1003,1121520566459342962),(1028,986407080079966322),(1099,13960339527),(1101,1040450275608043655),(1114,86322065752154),(1121,3449175),(1123,1117010367546597430),(1125,3416445),(1140,1099002568590942322),(1146,1117012560395837527),(1149,127007553347719),(1206,100065222246431),(1208,120410617782426),(1213,6107578442),(1227,1085496168627699916),(1230,6107627552),(1239,1842027227269890082),(1265,128654740119690),(1268,579425459663930110651060027592),(1329,136905372786904),(1365,8486430102296889712670),(1367,981871585554333726),(1380,132505044304017),(1405,113261911916575),(1408,25502122037),(1412,13825720464),(1431,202317723697256),(1442,14631010397),(1448,124806650757288),(1452,8892141388778314014750),(1464,119857371389982),(1470,4219186909172772648747843791757342),(1486,175929444237344),(1493,119860592615502),(1509,432),(1510,4026925088),(1512,416),(1529,66497856761726133561598092),(1547,113261912768566),(1563,8855419025868774957083),(1583,136353267761183),(1587,1080992567254687822),(1589,136353267761230),(1605,981883686357368922),(1606,126454307012669),(1607,131951999451169),(1633,70730204155700334916419614),(1634,66497856761726133561598091),(1636,119857371365409),(1638,128653464518689),(1641,10604478497),(1642,113260301500449),(1643,126454441230369),(1645,6174736416),(1653,6174670880),(1660,413),(1664,1080977170870444062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x64c0fc838f0989 0x101401684b3027e 0x4397800701c6 0x20ac6468b9c803f) (w 0x34467c802f0ca2 0x6427c801f0056 0x1dc63386f8805b 0x25c42da84a30176)) (q (w 0x1c20288e9014a 0xc600084f90e5e 0x1e6c41480531055 0xc4015802f1036) (w 0x401681330046 0xcf44cb40238032 0x7c45a89710202 0x38c23c84051012))) (q (q (w 0x13e43978489000e 0x3400b401f8002 0x1cbc011801f0056 0x14000801909f2) (w 0x1940ad8710802f 0x1dc3d880070002 0x1ef43df80030e9e 0x12e416286208007)) (q (w 0x4741238b508033 0xa940f287010316 0x8e00380010a6e 0xb600c874f12da) (w 0x14a439240038006 0x1b3c1e68b2f0146 0x15ac0d98cf90dfa 0x1e042e687bf0476)))) (q (q (q (w 0x1eec00287bd0f6e 0x3457d40318002 0xc27c872f0062 0xe0028001002e) (w 0x9c3cf823b0145 0x1b3c199845d186e 0x336c087829d0532 0x940158cf919d6)) (q (w 0x2d1400285cd0002 0xaf466240178006 0x1e3402f85bd0e2e 0x2eac10e87ed0fea) (w 0x8444d801b00ee 0x1c23c81530022 0x17434940258002 0x6ec6758813102a))) (q (q (w 0x1ab433a804503fa 0x2f3416189af034e 0x9c04587af0456 0x18e4303807100d6) (w 0x1b0434e86cf1186 0x2f2c03b829d0532 0x33e4275850d0a0e 0x9401580d117a2)) (q (w 0x5c002850f0002 0x2d140b840178006 0x2c22012c003002e 0x33e434e806500c2) (w 0x5c29b80250046 0xba00bc003000a 0x22c15c81c501aa 0x1b3c31c8071004e))))) (q (q (q (q (w 0x33e4286829d0532 0x84012c23b0e0a 0x20aa018c5cd0002 0xac0688025005e) (w 0x1400b85cd0062 0x1e541b28056804b 0xc625184a91916 0x1ac0cb84af02d9)) (q (w 0x8c4147822f053a 0xccc13d85690b26 0x124466d82a31602 0xdf406380cd0062) (w 0x2ec1c686fb0102 0x440fd85cd0052 0x1f5c00380df08f2 0x18e467c869d0002))) (q (q (w 0x2f4446584f90a1a 0xc00b8005004a 0x3441aa80808023 0x7ec01280110056) (w 0x14003801709f2 0x8ec00a40118002 0x1ef43c085cd0f7e 0x14016850f000a)) (q (w 0x15ac09185bc802b 0x43df823b0952 0x1ed43db87810b9a 0x79c5f940178f76) (w 0x6c08c811500b2 0x37c03f8035090a 0x40fd87b5000e 0xbcc17b89e88037)))) (q (q (q (w 0xeec00d8c1700d2 0x267410d871108b6 0x40fd87b500ca 0x543de84f9002e) (w 0xe00280030022 0x1dcc3b181170ef5 0x1de43b380118002 0x84a00ac0050006)) (q (w 0x5444f1847d0a8a 0xaf40ab8a63018a 0x1c0998033179a 0x5e000853703ca) (w 0x54c01582431339 0x1dc45b880630eda 0x8c3858239002e 0x5429b80190e96))) (q (q (w 0xc3bc8763000e 0x443bc4015800a 0x4443b64011800a 0xac00680b71556) (w 0x360008773003e 0x15d42a8841912f5 0x2abc4ce833304f6 0x14d4006877116e2)) (q (w 0x69c300837d0d7a 0xa640b080c506aa 0x232c3588639053a 0x160c5e884eb0a1a) (w 0x543bb81c50022 0x1d8c3b987670ef2 0x1c00085cd0006 0x42c0044003800a)))))) (q (q (q (q (q (w 0x31aa004c0010042 0x39c03b8191007e 0x26004802b01a2 0xa6403880550025) (w 0x143c150829d1032 0x33e436780270096 0x64428686390116 0x1e0a004c0030012)) (q (w 0xeec25188fb0416 0x305c01b834b19b6 0x1f0c00080ed118e 0x3600487bf0006) (w 0x89a008c70f000d 0x230c038806b112e 0x4401588c709d6 0xeec3a483cd0792))) (q (q (w 0x1efc00687b50696 0x243c087b70f86 0xc62f40098006 0x102c12c820a801b) (w 0x1c9c04a84cd0356 0x317c15080370002 0x46004800300ca 0xac009c07301cd)) (q (w 0x1e043db87c301da 0x4600180010022 0x116c66d82a10d11 0x44001800d0846) (w 0x6544128046801b 0xcfc3d782a111ea 0x1c406880011796 0xc006802b18be)))) (q (q (q (w 0x1c3c60b400d8022 0x1ed4254823d000e 0x40048011001a 0x39c017882e8013) (w 0x4c3e1400d81a2 0xac00687810f6e 0x1427c80010122 0xf2006c0030012)) (q (w 0x58401a8b01053a 0x20d440c8689005e 0x18e4412882f0f52 0xa8400e802b0a1a) (w 0x140068bd11196 0x231a004c0030012 0x1f0c3da899d0016 0x3400487810f6e))) (q (q (w 0x5ec00186730006 0x16c2004c17d0007 0x19b409f85b50816 0x138401b88fb0f46) (w 0x323c35483bb1a02 0x437a8cd30046 0x33340048cf90d9e 0x47a005c003000a)) (q (w 0x2df2006ccf90d9e 0x1dec2338b590406 0x13e40fd872f001a 0x5cc00381330016) (w 0x1bd4666800119a6 0x1e00280030012 0x334c011800d191d 0xc0028ccd0dea))))) (q (q (q (w 0xc0068ccc8017 0x1bc307400d800a 0x3c1f7843f0612 0x50c66a8cc303ae) (w 0x2f4434a876319a6 0x13ac35888c30c06 0xc664800507d2 0x2fc564400f96e2)) (q (w 0x343bd8b59001e 0x13e466b81fb038a 0x13ac35880070016 0x1437a80010012) (w 0x19ca000c00302f2 0x6140bd80010012 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h7 h23 h28 h29 h32 h48 h55 h59 h61 h62 h95 h96 h97 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u126 := (R u62 Z3177 62)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4117,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1070 u87 87),Z2097,Z3328⟩,⟨(R Z400 u71 71),(R u82 Z1323 82),(R Z2271 u112 112),Z3692⟩,⟨Z592,Z1751,(R u34 (R u18 Z2557 18) 34),Z3884⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1910 34),(R Z2805 u126 126),Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4147,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1119 82),(R u34 Z2132 34),Z3467⟩,⟨(R u65 Z446 65),(R u32 (R u28 Z1401 28) 32),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨(R Z643 u29 29),Z1792,(R (R Z2646 u119 119) u123 123),Z3913⟩,⟨(R u82 (R u65 Z864 65) 82),Z1955,(R (R Z2935 u59 59) u61 61),Z4009⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1197 32),(R Z2191 u59 59),Z3560⟩,⟨Z518,(R u32 Z1514 32),(R (R Z2378 u112 112) u126 126),Z3803⟩,⟨Z670,(R u98 Z1836 98),Z2690,Z3934⟩,⟨(R u23 Z924 23),Z2017,Z2994,Z4047⟩⟩,⟨⟨(R u23 (R u7 Z306 7) 23),Z1271,(R u48 Z2228 48),Z3635⟩,⟨Z547,(R u34 (R u1 Z1663 1) 34),(R u48 Z2450 48),Z3848⟩,⟨Z724,Z1880,(R (R Z2747 u119 119) u125 125),Z3959⟩,⟨(R u28 (R u18 Z981 18) 28),Z2056,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4121,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z2106,Z3339⟩,⟨(R Z404 u71 71),(R Z1337 u92 92),Z2276,Z3716⟩,⟨(R Z612 u92 92),Z1764,(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨Z805,(R u34 Z1918 34),(R (R Z2883 u55 55) u64 64),Z3991⟩⟩,⟨⟨⟨Z172,Z4153,Z172,Z172⟩,(R u23 (R u7 Z1132 7) 23),(R u98 Z2151 98),Z3496⟩,⟨(R u65 Z452 65),(R u32 (R u28 Z1407 28) 32),(R u62 (R u48 Z2332 48) 62),Z3764⟩,⟨Z648,(R Z1796 u97 97),Z2654,Z3918⟩,⟨(R u82 Z901 82),(R u7 Z1971 7),Z2948,Z4013⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1229 u87 87) u96 96),Z2198,Z3577⟩,⟨Z525,Z1532,(R u63 (R u48 Z2388 48) 63),Z3813⟩,⟨Z701,(R u98 Z1840 98),Z2696,Z3938⟩,⟨Z941,(R u48 Z2025 48),(R Z3016 u126 126),(R Z4054 u29 29)⟩⟩,⟨⟨(R u23 (R u7 Z310 7) 23),Z1282,(R u48 Z2235 48),Z3642⟩,⟨Z555,(R u34 Z1719 34),(R (R u48 Z2459 48) u64 64),Z3860⟩,⟨(R Z747 u31 31),Z1887,Z2753,(R Z3965 u29 29)⟩,⟨(R u82 Z1000 82),Z2067,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4099⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,(R u18 Z1094 18),(R Z2114 u97 97),Z3449⟩,⟨(R u1 Z420 1),(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3726⟩,⟨(R Z616 u92 92),Z1778,(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,Z1182,(R u98 Z2158 98),Z3521⟩,⟨Z491,(R u95 Z1474 95),(R u62 (R u48 Z2341 48) 62),Z3787⟩,⟨Z653,(R u34 Z1802 34),Z2670,Z3923⟩,⟨(R u82 Z907 82),(R (R Z2006 u71 71) u111 111),(R (R Z2961 u123 123) u125 125),Z4038⟩⟩,⟨⟨Z277,Z1235,(R (R Z2217 u111 111) u123 123),Z3614⟩,⟨Z531,(R u127 (R u95 Z1595 95) 127),(R u63 Z2396 63),Z3827⟩,⟨Z715,Z1854,Z2706,(R Z3945 u29 29)⟩,⟨Z963,(R u48 Z2031 48),(R u28 Z3087 28),(R Z4059 u29 29)⟩⟩,⟨⟨(R u23 (R u7 Z317 7) 23),(R u28 (R u18 Z1290 18) 28),Z2252,Z3661⟩,⟨Z559,(R u98 Z1735 98),Z2511,Z3873⟩,⟨(R (R Z772 u71 71) u111 111),Z1894,(R u62 Z2767 62),Z3971⟩,⟨Z1023,Z2080,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),(R u34 Z2119 34),Z3462⟩,⟨(R u1 Z426 1),(R u32 (R u28 Z1395 28) 32),(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨Z622,Z1782,Z2623,Z3907⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),Z2912,Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4163,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u32 (R u23 Z1190 23) 32),Z2166,Z3540⟩,⟨(R Z509 u66 66),(R u95 Z1487 95),(R u62 (R u48 Z2345 48) 62),Z3793⟩,⟨Z660,(R u98 Z1826 98),Z2679,Z3929⟩,⟨(R u82 Z914 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u62 Z2971 62),Z4043⟩⟩,⟨⟨Z287,(R Z1260 u29 29),(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨Z542,(R u32 (R u28 Z1618 28) 32),(R u63 Z2402 63),Z3832⟩,⟨Z720,Z1872,(R (R Z2724 u55 55) u61 61),Z3955⟩,⟨(R Z969 u87 87),Z2043,(R (R Z3118 u123 123) u128 128),(R Z4063 u29 29)⟩⟩,⟨⟨(R u7 Z322 7),(R u28 (R u18 Z1303 18) 28),Z2259,Z3684⟩,⟨Z563,(R u98 Z1740 98),(R Z2537 u97 97),Z3880⟩,⟨(R u48 Z784 48),(R Z1901 u97 97),Z2783,Z3976⟩,⟨Z1057,Z2091,Z3321,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u87 87),Z2100,Z3333⟩,⟨(R Z401 u71 71),(R u82 Z1331 82),(R Z2272 u112 112),Z3697⟩,⟨Z593,Z1752,(R u34 (R u18 Z2560 18) 34),Z3885⟩,⟨(R u48 Z795 48),(R u34 Z1911 34),Z2859,Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),(R u34 Z2134 34),Z3488⟩,⟨(R u65 Z447 65),(R u28 Z1403 28),Z2329,Z3761⟩,⟨Z645,(R Z1793 u97 97),Z2647,Z3914⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,(R (R Z2938 u59 59) u61 61),Z4010⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1200 32),(R Z2193 u59 59),Z3561⟩,⟨Z519,(R u62 (R u32 Z1515 32) 62),(R (R Z2379 u112 112) u126 126),Z3805⟩,⟨Z671,(R u98 Z1837 98),Z2691,Z3935⟩,⟨(R u23 Z934 23),(R u48 Z2019 48),Z2995,Z4048⟩⟩,⟨⟨(R u7 Z307 7),Z1274,(R u48 Z2229 48),Z3637⟩,⟨Z548,(R u34 (R u1 Z1666 1) 34),(R u48 Z2453 48),Z3849⟩,⟨(R u7 Z726 7),Z1881,(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨(R u28 (R u18 Z985 18) 28),(R Z2059 u112 112),(R u62 Z3194 62),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1087 18),Z2109,Z3341⟩,⟨Z405,Z1341,Z2283,Z3719⟩,⟨Z613,Z1768,(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨Z814,(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64),Z3993⟩⟩,⟨⟨⟨Z175,Z4154,Z175,Z175⟩,(R u23 (R u7 Z1135 7) 23),(R u98 Z2152 98),Z3498⟩,⟨Z455,(R u32 (R u28 Z1411 28) 32),(R u48 Z2333 48),Z3773⟩,⟨Z650,Z1799,Z2655,Z3919⟩,⟨(R u82 Z902 82),(R Z1979 u55 55),Z2958,Z4014⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1230 u87 87) u96 96),Z2200,Z3578⟩,⟨Z528,Z1534,(R u63 (R u48 Z2390 48) 63),Z3816⟩,⟨Z702,(R u98 Z1841 98),Z2697,Z3940⟩,⟨Z951,(R u48 Z2026 48),(R Z3017 u126 126),(R Z4055 u29 29)⟩⟩,⟨⟨(R u23 (R u7 Z314 7) 23),Z1285,(R u48 Z2240 48),Z3644⟩,⟨Z556,(R u34 Z1720 34),(R (R u48 Z2460 48) u64 64),Z3861⟩,⟨(R u95 Z753 95),Z1888,(R u62 Z2755 62),Z3967⟩,⟨(R u82 Z1008 82),Z2070,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4128,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1095 18),(R Z2115 u97 97),Z3452⟩,⟨(R u1 Z421 1),(R u95 Z1379 95),(R Z2302 u61 61),Z3733⟩,⟨(R Z617 u92 92),Z1779,(R (R Z2616 u55 55) u59 59),(R Z3902 u29 29)⟩,⟨Z830,(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),Z3997⟩⟩,⟨⟨⟨Z186,Z4159,Z186,Z186⟩,(R u32 (R u23 Z1184 23) 32),(R u98 Z2160 98),Z3524⟩,⟨Z497,(R u95 Z1475 95),(R u48 Z2342 48),Z3789⟩,⟨Z654,(R u34 Z1810 34),Z2671,(R Z3924 u29 29)⟩,⟨(R u82 Z909 82),(R (R Z2007 u71 71) u119 119),(R (R Z2964 u123 123) u125 125),Z4039⟩⟩,⟨⟨Z281,Z1239,(R Z2218 u111 111),Z3615⟩,⟨Z532,(R u127 (R u95 Z1598 95) 127),(R u63 Z2398 63),Z3829⟩,⟨Z716,Z1860,Z2707,Z3949⟩,⟨(R Z964 u87 87),Z2034,(R u28 Z3091 28),(R Z4060 u29 29)⟩⟩,⟨⟨(R u7 Z318 7),(R u18 Z1293 18),Z2253,Z3665⟩,⟨Z560,(R u98 Z1736 98),Z2512,Z3874⟩,⟨Z777,Z1898,(R u62 Z2768 62),Z3973⟩,⟨(R u23 Z1027 23),Z2086,Z3317,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),(R u34 Z2122 34),Z3463⟩,⟨(R u65 Z437 65),(R u28 Z1398 28),(R Z2324 u111 111),Z3756⟩,⟨Z631,Z1789,(R (R Z2641 u119 119) u123 123),Z3908⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z2932,Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4165,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u32 (R u23 Z1191 23) 32),Z2170,Z3543⟩,⟨(R Z510 u66 66),(R Z1498 u125 125),Z2362,Z3799⟩,⟨Z663,(R u98 Z1827 98),Z2680,Z3930⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,(R u62 Z2977 62),Z4044⟩⟩,⟨⟨Z288,Z1265,Z2223,Z3620⟩,⟨Z543,(R u32 Z1620 32),(R u48 Z2440 48),Z3833⟩,⟨Z721,Z1874,(R (R Z2726 u55 55) u61 61),Z3956⟩,⟨Z970,Z2044,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4079⟩⟩,⟨⟨Z353,(R u18 Z1306 18),Z2265,Z3686⟩,⟨Z564,(R u98 Z1742 98),(R Z2538 u97 97),Z3881⟩,⟨(R u48 Z786 48),(R Z1903 u97 97),Z2789,Z3977⟩,⟨Z1058,Z2093,Z3323,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2102,Z3335⟩,⟨(R Z402 u71 71),(R u82 Z1332 82),(R Z2274 u112 112),Z3703⟩,⟨Z604,Z1754,(R u34 (R u18 Z2561 18) 34),Z3886⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64),(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),(R u98 Z2145 98),Z3491⟩,⟨(R u65 Z449 65),(R u28 Z1404 28),(R u48 Z2330 48),Z3762⟩,⟨Z646,(R Z1794 u97 97),Z2652,Z3915⟩,⟨(R u18 Z890 18),Z1959,Z2946,Z4011⟩⟩,⟨⟨(R u65 Z227 65),Z1224,(R Z2195 u59 59),Z3574⟩,⟨Z522,(R u62 (R u32 Z1516 32) 62),(R (R Z2381 u112 112) u126 126),Z3806⟩,⟨Z694,(R u98 Z1838 98),Z2692,Z3936⟩,⟨(R u23 Z935 23),(R u48 Z2020 48),Z3001,(R Z4051 u29 29)⟩⟩,⟨⟨(R u23 (R u7 Z308 7) 23),Z1277,(R u48 Z2230 48),Z3639⟩,⟨Z551,(R u34 (R u1 Z1668 1) 34),(R (R u48 Z2456 48) u64 64),Z3854⟩,⟨(R u7 Z729 7),Z1882,(R (R Z2750 u119 119) u125 125),Z3962⟩,⟨(R u82 Z997 82),Z2064,(R u62 Z3195 62),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4125,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1088 18),(R Z2111 u97 97),Z3384⟩,⟨Z406,(R u28 Z1343 28),(R Z2297 u61 61),Z3722⟩,⟨(R Z614 u92 92),Z1769,(R u98 (R u82 Z2587 82) 98),Z3898⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1932 98),Z2904,Z3994⟩⟩,⟨⟨⟨Z176,Z4155,Z176,Z176⟩,(R u23 (R u7 Z1141 7) 23),(R u98 Z2154 98),Z3505⟩,⟨Z486,(R u32 (R u28 Z1412 28) 32),(R u62 Z2337 62),Z3774⟩,⟨Z651,(R u34 Z1800 34),Z2664,Z3920⟩,⟨(R u82 Z903 82),Z1985,(R (R Z2959 u123 123) u125 125),(R Z4034 u29 29)⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1232 u87 87) u96 96),Z2205,Z3579⟩,⟨Z529,(R (R Z1548 u96 96) u126 126),(R u63 (R u48 Z2392 48) 63),Z3823⟩,⟨Z706,Z1850,Z2699,Z3942⟩,⟨Z952,(R u48 Z2028 48),Z3071,(R Z4057 u29 29)⟩⟩,⟨⟨(R u7 Z315 7),Z1286,(R u48 Z2242 48),Z3649⟩,⟨Z557,(R u34 Z1723 34),Z2488,Z3866⟩,⟨(R u95 Z756 95),Z1892,(R u62 Z2761 62),Z3969⟩,⟨(R u82 Z1009 82),Z2076,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4129,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1103 82),(R Z2116 u97 97),Z3456⟩,⟨(R u1 Z423 1),(R u95 Z1384 95),Z2311,Z3735⟩,⟨Z618,Z1780,(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),Z3998⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4160,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 (R u23 Z1187 23) 32),(R u98 Z2161 98),Z3525⟩,⟨Z498,(R u95 Z1484 95),(R u62 (R u48 Z2343 48) 62),Z3791⟩,⟨Z657,(R u34 Z1811 34),Z2673,Z3926⟩,⟨(R u82 Z910 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2965,Z4040⟩⟩,⟨⟨Z282,Z1251,(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨Z539,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u63 Z2399 63),Z3830⟩,⟨Z718,Z1866,(R (R Z2721 u55 55) u61 61),Z3950⟩,⟨(R Z965 u87 87),Z2040,(R (R Z3092 u59 59) u64 64),(R Z4061 u29 29)⟩⟩,⟨⟨(R u23 (R u7 Z319 7) 23),(R u28 (R u18 Z1299 18) 28),Z2257,Z3670⟩,⟨Z561,(R u98 Z1737 98),Z2513,Z3875⟩,⟨(R u32 Z780 32),(R Z1899 u97 97),Z2776,Z3974⟩,⟨(R u23 Z1039 23),Z2088,Z3318,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1114 82),(R u34 Z2128 34),Z3464⟩,⟨(R u65 Z441 65),(R u32 (R u28 Z1399 28) 32),(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨Z633,Z1790,(R (R Z2642 u119 119) u123 123),Z3910⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61),Z4006⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u23 Z1192 23),Z2172,Z3553⟩,⟨Z512,Z1500,Z2364,Z3800⟩,⟨Z664,(R u98 Z1828 98),Z2681,Z3932⟩,⟨Z917,(R u48 Z2013 48),(R u62 Z2978 62),Z4045⟩⟩,⟨⟨Z293,Z1267,(R u48 Z2224 48),Z3632⟩,⟨Z545,(R u32 (R u28 Z1623 28) 32),(R u48 Z2446 48),Z3835⟩,⟨Z722,Z1875,Z2732,Z3957⟩,⟨(R u28 (R u18 Z972 18) 28),Z2047,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4081⟩⟩,⟨⟨Z395,(R u82 Z1319 82),Z2269,Z3689⟩,⟨Z565,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2539 u97 97),Z3882⟩,⟨(R u48 (R u32 Z787 32) 48),Z1905,Z2795,Z3978⟩,⟨Z1059,Z2094,Z3325,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),Z2103,Z3337⟩,⟨(R Z403 u71 71),(R u82 Z1334 82),(R Z2275 u112 112),Z3706⟩,⟨Z609,Z1763,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64),(R Z3986 u29 29)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4150,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1126,(R u98 Z2148 98),Z3495⟩,⟨(R u65 Z450 65),(R u32 (R u28 Z1406 28) 32),(R u48 Z2331 48),Z3763⟩,⟨Z647,(R Z1795 u97 97),Z2653,Z3916⟩,⟨(R u18 (R Z900 u2 2) 18),(R u7 Z1965 7),Z2947,Z4012⟩⟩,⟨⟨(R u65 Z237 65),Z1227,(R Z2196 u59 59),Z3575⟩,⟨Z524,(R u62 Z1520 62),(R u63 (R u48 Z2385 48) 63),Z3808⟩,⟨Z695,(R u98 Z1839 98),Z2693,Z3937⟩,⟨(R u23 Z936 23),Z2021,Z3007,(R Z4053 u29 29)⟩⟩,⟨⟨(R u7 Z309 7),Z1280,Z2231,Z3641⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),(R (R u48 Z2458 48) u64 64),Z3858⟩,⟨(R u7 Z735 7),Z1886,(R (R Z2752 u119 119) u125 125),Z3964⟩,⟨(R u82 Z999 82),Z2065,(R u62 Z3197 62),Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4126,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1089 18),(R Z2112 u97 97),Z3445⟩,⟨(R u1 Z417 1),(R u28 Z1349 28),(R Z2299 u61 61),Z3725⟩,⟨(R Z615 u92 92),Z1777,Z2594,Z3899⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z3995⟩⟩,⟨⟨⟨Z184,Z4156,Z184,Z184⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2157 98),Z3517⟩,⟨Z489,(R u32 (R u28 Z1413 28) 32),(R u62 Z2339 62),Z3784⟩,⟨Z652,(R u34 Z1801 34),Z2665,Z3921⟩,⟨(R u82 Z906 82),(R (R Z2005 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z4036⟩⟩,⟨⟨Z275,(R (R Z1233 u87 87) u96 96),Z2211,Z3613⟩,⟨Z530,(R u127 (R u95 Z1592 95) 127),(R u63 Z2394 63),Z3826⟩,⟨Z710,Z1852,Z2700,Z3944⟩,⟨Z953,(R u48 Z2029 48),Z3085,(R Z4058 u29 29)⟩⟩,⟨⟨(R u23 (R u7 Z316 7) 23),Z1288,Z2247,Z3651⟩,⟨Z558,(R u34 (R Z1729 u2 2) 34),Z2499,Z3868⟩,⟨(R u95 Z762 95),Z1893,(R u62 Z2762 62),Z3970⟩,⟨(R u82 Z1012 82),Z2077,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4130,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1107 82),Z2117,Z3460⟩,⟨(R u1 Z424 1),(R (R Z1391 u92 92) u123 123),Z2320,Z3738⟩,⟨Z619,Z1781,(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R Z2911 u128 128),Z4003⟩⟩,⟨⟨⟨Z194,Z4162,Z194,Z194⟩,(R u23 Z1189 23),(R u98 Z2163 98),Z3539⟩,⟨Z501,(R u95 Z1485 95),(R u48 Z2344 48),Z3792⟩,⟨Z659,(R u34 Z1813 34),Z2678,Z3928⟩,⟨(R u82 Z912 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u62 Z2966 62),Z4042⟩⟩,⟨⟨Z283,(R Z1256 u29 29),(R (R Z2221 u111 111) u123 123),Z3618⟩,⟨Z541,(R u32 (R u28 Z1617 28) 32),(R u63 Z2401 63),Z3831⟩,⟨Z719,Z1867,(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨(R Z966 u87 87),Z2041,Z3111,(R Z4062 u29 29)⟩⟩,⟨⟨(R u23 (R u7 Z320 7) 23),(R u28 (R u18 Z1302 18) 28),Z2258,Z3680⟩,⟨Z562,(R u98 Z1739 98),Z2525,Z3879⟩,⟨(R u48 Z781 48),(R Z1900 u97 97),Z2782,Z3975⟩,⟨(R Z1048 u29 29),Z2089,Z3319,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4145,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3465⟩,⟨(R u65 Z443 65),(R u32 (R u28 Z1400 28) 32),(R (R Z2326 u111 111) u125 125),Z3759⟩,⟨(R Z639 u29 29),Z1791,(R (R Z2645 u119 119) u123 123),Z3912⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),Z4007⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1196 32),Z2174,Z3559⟩,⟨Z515,(R u62 (R u32 Z1513 32) 62),(R (R Z2376 u112 112) u126 126),Z3801⟩,⟨Z665,(R u98 Z1829 98),Z2682,Z3933⟩,⟨(R u23 Z922 23),(R u48 Z2016 48),Z2989,Z4046⟩⟩,⟨⟨(R Z296 u66 66),Z1268,Z2226,Z3633⟩,⟨Z546,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u48 Z2448 48),Z3837⟩,⟨Z723,Z1877,Z2736,Z3958⟩,⟨(R u18 Z974 18),Z2053,(R (R Z3121 u92 92) u123 123),Z4083⟩⟩,⟨⟨Z399,(R u82 Z1322 82),(R Z2270 u112 112),Z3691⟩,⟨(R u28 Z575 28),Z1746,(R u34 (R u18 Z2551 18) 34),Z3883⟩,⟨(R u48 Z792 48),(R u34 Z1906 34),(R Z2804 u126 126),Z3979⟩,⟨Z1069,Z2096,Z3327,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
