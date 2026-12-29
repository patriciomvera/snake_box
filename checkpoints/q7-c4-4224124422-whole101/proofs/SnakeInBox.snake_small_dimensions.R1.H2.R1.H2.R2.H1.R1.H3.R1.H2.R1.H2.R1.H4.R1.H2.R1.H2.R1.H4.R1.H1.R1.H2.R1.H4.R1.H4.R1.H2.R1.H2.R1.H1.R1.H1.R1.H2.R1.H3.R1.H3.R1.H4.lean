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
private def s2400002 : Store4 := (node (node (node (node (node (lf 90119) (lf 12684992683) (lf 119311441649815) (lf 3277107)) (node (lf 936836693155217544) (lf 991285) (lf 778327) (lf 3441003)) (node (lf 84122774184073) (lf 14564270217) (lf 136905372803241) (lf 128653061865496)) (node (lf 270353) (lf 7583965257) (lf 7852679221) (lf 14630469699))) (node (node (lf 10134560903) (lf 401449) (lf 5973286937) (lf 3522881)) (node (lf 10403111059) (lf 614467) (lf 1585318751787155488) (lf 3309941)) (node (lf 6107127827) (lf 129206375243915) (lf 1062978719843958954) (lf 10603487262)) (node (lf 10773348927599370633250) (lf 50033618214931) (lf 16712106216) (lf 14362124374))) (node (node (lf 352267) (lf 7717969971) (lf 12765570287955625001034) (lf 3490127)) (node (lf 47832447000599) (lf 47834057990151) (lf 1908965) (lf 3383707)) (node (lf 10478164982626875818004) (lf 7315628109) (lf 1974385) (lf 1335363)) (node (lf 6912532487) (lf 1089990970954121427) (lf 3350935) (lf 15704342629))) (node (node (lf 253969) (lf 12685058197) (lf 6241869853) (lf 3440993)) (node (lf 100615582834823) (lf 1035945575462789254) (lf 1908841) (lf 128652524994576)) (node (lf 10805829783) (lf 12322848423588720623686) (lf 63228563054643) (lf 16241680498)) (node (lf 15637749897) (lf 14295916693) (lf 3440927) (lf 136355548954736)))) (node (node (node (lf 1138823) (lf 11879686285) (lf 118761685827734) (lf 3211577)) (node (lf 7674638256168252833928) (lf 11511308763640348606488) (lf 6376087631) (lf 3309933)) (node (lf 720660063086346376) (lf 50033081294923) (lf 9150666052578913616040) (lf 86871887822876)) (node (lf 88521223381137) (lf 132505178595529) (lf 136905641320661) (lf 16241279043))) (node (node (lf 13355901063) (lf 3288702993) (lf 119311441764505) (lf 3227973)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 87421711769739) (lf 129207314768011) (lf 62129722712109) (lf 113260301500446)) (node (lf 1417385) (lf 102158438002440724053245970) (lf 7852630109) (lf 131955757547606))) (node (node (lf 10403029131) (lf 133602945179827) (lf 121510733439179) (lf 3342675)) (node (lf 30238650327047) (lf 118211393167559) (lf 1612345848116297798) (lf 3506559)) (node (lf 121506840682645) (lf 13758980237) (lf 1657386792527921232) (lf 14362632278)) (node (lf 127004935774343) (lf 1089990970954113170) (lf 3547567) (lf 16241279077))) (node (node (lf 647179) (lf 3691405351) (lf 6241820701) (lf 3162467)) (node (lf 118209782145171) (lf 7047028807) (lf 66527500754985) (lf 85772107743256)) (node (lf 2214846493) (lf 114363102478534) (lf 1666395090623021106) (lf 113261912113206)) (node (lf 7181017131) (lf 16443482325) (lf 3195173) (lf 7181017131)))) (node (node (node (lf 1335435) (lf 15906218125) (lf 66526426882133) (lf 3506491)) (node (lf 3422740499) (lf 21072527386) (lf 6375989279) (lf 3457393)) (node (lf 972865490711134344) (lf 99739700883462732043010058) (lf 1630362445917274154) (lf 113260167282716)) (node (lf 352291) (lf 132505178546321) (lf 1103514964915290292) (lf 13825253454))) (node (node (lf 92919001325703) (lf 132503030833297) (lf 136903762026649) (lf 3162439)) (node (lf 99516071190675) (lf 1745101) (lf 1053968771944571042) (lf 3375485)) (node (lf 120407194820755) (lf 1053962173398212746) (lf 7584194605) (lf 15369224222)) (node (lf 1876141) (lf 118211795902611) (lf 25502253148) (lf 15369715802))) (node (node (lf 13624369291) (lf 1089970077883973778) (lf 990912328639266970) (lf 3490135)) (node (lf 84022336846697872777953286) (lf 118210990497927) (lf 128108608643271) (lf 86871082516496)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 132506789224625) (lf 1876131)) (node (lf 7046766631) (lf 7852433491) (lf 3211543) (lf 128658296356966))) (node (node (lf 647199) (lf 12282290327) (lf 121510733455517) (lf 3408231)) (node (lf 118209782145159) (lf 14027399367) (lf 108807751456828358694338600) (lf 100065759117336)) (node (lf 2214846481) (lf 1712209) (lf 133605898215603) (lf 15369420854)) (node (lf 129204227498123) (lf 1761367) (lf 3326245) (lf 129204227498123)))) (node (node (node (lf 188423) (lf 166029477363750) (lf 66526426882121) (lf 3408193)) (node (lf 5570453523) (lf 1491102) (lf 5973352481) (lf 3359091)) (node (lf 6107144219) (lf 129206509478091) (lf 129758144512202) (lf 128653330300956)) (node (lf 1400995) (lf 50033618231379) (lf 8121032793) (lf 131955220676686))) (node (node (lf 900812294652502150) (lf 1466419) (lf 1117012018828214424) (lf 3342667)) (node (lf 954862087519248530) (lf 1630279) (lf 860261) (lf 3473789)) (node (lf 981871590655615114) (lf 7315497035) (lf 130307900154029) (lf 133051511095326)) (node (lf 3691323431) (lf 133605361377491) (lf 3195139) (lf 133055537627226))) (node (node (lf 95117487743115) (lf 958517) (lf 1810525) (lf 3490139)) (node (lf 118207768879251) (lf 127007486173319) (lf 127558852821190) (lf 113259361976336)) (node (lf 1302559) (lf 1695823) (lf 132506722107568) (lf 15704809578)) (node (lf 11342766217) (lf 7852433429) (lf 3293467) (lf 131957099724906))) (node (node (lf 114910844559501) (lf 450585) (lf 121510666338460) (lf 3309929)) (node (lf 7896026202252887867526) (lf 14564335817) (lf 132506789404841) (lf 119856968712216)) (node (lf 270365) (lf 7583965263) (lf 133605831098546) (lf 133053121708086)) (node (lf 7315234859) (lf 12617996333166656798742) (lf 3440943) (lf 7315234859))))) (node (node (node (node (lf 155655) (lf 11611234445) (lf 118211661586583) (lf 3326259)) (node (lf 936845489248239752) (lf 335897) (lf 778319) (lf 3457387)) (node (lf 119307817394327) (lf 15638012041) (lf 132506789159081) (lf 131951596797976)) (node (lf 88521357631641) (lf 7583965201) (lf 8121131093) (lf 15435874371))) (node (node (lf 11208302727) (lf 7583703081) (lf 8120901657) (lf 3547567)) (node (lf 12013723795) (lf 680003) (lf 1585317652275527712) (lf 3342709)) (node (lf 6107127819) (lf 129207314800843) (lf 129207784521898) (lf 10940039198)) (node (lf 1384611) (lf 63227757748243) (lf 16712106200) (lf 15369683030))) (node (node (lf 614411) (lf 7717937171) (lf 12765570287955625000986) (lf 3162451)) (node (lf 30238650327059) (lf 56630151012359) (lf 1941733) (lf 3408255)) (node (lf 10478164982626875817996) (lf 14027432139) (lf 62129722695729) (lf 13825064995)) (node (lf 88859811120682653817520134) (lf 981902380739747986) (lf 3449251) (lf 15705350250))) (node (node (lf 5301854225) (lf 16443220149) (lf 6241869909) (lf 3490145)) (node (lf 118207768879239) (lf 1646665) (lf 66528037642343) (lf 131951059927056)) (node (lf 10671579287) (lf 114912858300615) (lf 1666395641519816786) (lf 16643981347)) (node (lf 1044931881915957384) (lf 14832836821) (lf 3490079) (lf 136355683172466)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 118211594469526) (lf 3359035)) (node (lf 1204243) (lf 3422904347) (lf 6376087583) (lf 3285391)) (node (lf 7969714099905612644488) (lf 58829979639883) (lf 1925227) (lf 10940022812)) (node (lf 88521290514584) (lf 114912858284177) (lf 136905641320629) (lf 16643981379))) (node (node (lf 13356032135) (lf 7583703085) (lf 136903762043081) (lf 3260741)) (node (lf 14161436819) (lf 1679561) (lf 106994141352965631956762658) (lf 3449251)) (node (lf 120407194837147) (lf 981897982156300426) (lf 7315742797) (lf 117658348077086)) (node (lf 1482921) (lf 102158438020455122562727954) (lf 208914994790492) (lf 133055269191766))) (node (node (lf 11476770955) (lf 133602810945683) (lf 121510733373595) (lf 3359063)) (node (lf 47830836371463) (lf 127007486189767) (lf 1612345848116297766) (lf 3539327)) (node (lf 103914654638221) (lf 14832771277) (lf 1657386792527921200) (lf 14630469667)) (node (lf 127005875298439) (lf 1744981) (lf 3383707) (lf 16242221170))) (node (node (lf 253959) (lf 3691405335) (lf 761933) (lf 3309923)) (node (lf 100615985488007) (lf 5973352521) (lf 66528037642313) (lf 86871619387416)) (node (lf 2214846493) (lf 13960339658) (lf 134706483716307) (lf 117659958689846)) (node (lf 352267) (lf 14832803989) (lf 3227941) (lf 352267)))) (node (node (node (lf 1335443) (lf 3288686631) (lf 5973401673) (lf 3522875)) (node (lf 5570224147) (lf 172626681348122) (lf 6376071249) (lf 3482023)) (node (lf 972865490711117960) (lf 99740291179273090748661770) (lf 1630361895557480490) (lf 117658213859356)) (node (lf 417827) (lf 1080978823360118984) (lf 1117027413064843444) (lf 15369617486))) (node (node (lf 110511187370119) (lf 132503030800529) (lf 136903761928345) (lf 3162443)) (node (lf 99516339658901) (lf 1876173) (lf 1089997568963535010) (lf 3391869)) (node (lf 120407194820747) (lf 1679437) (lf 110016382146554406048989228) (lf 126454441230366)) (node (lf 1876149) (lf 133605361361107) (lf 3129438) (lf 126458467762266))) (node (node (lf 13624500363) (lf 434227) (lf 120960977617050) (lf 3211609)) (node (lf 84023517546404981246148614) (lf 127007083520135) (lf 128108608643239) (lf 10939924496)) (node (lf 8117414157133615939724) (lf 14832738445) (lf 132506990739664) (lf 15435874339)) (node (lf 401449) (lf 7852466261) (lf 3277079) (lf 131956831289446))) (node (node (lf 9961593097067841011718) (lf 100617260679318) (lf 121510733389981) (lf 3424615)) (node (lf 6715326495144419672198) (lf 14564270279) (lf 108807751488355205353373736) (lf 10201096216)) (node (lf 270367) (lf 5436465229) (lf 134156727894226) (lf 126456051843126)) (node (lf 94569476931722) (lf 48934106587159) (lf 3162407) (lf 94569476931722)))) (node (node (node (lf 319495) (lf 1450033) (lf 8120901717) (lf 3440961)) (node (lf 10403094675) (lf 401441) (lf 1585318752055656528) (lf 3391859)) (node (lf 2080595987) (lf 113813212455051) (lf 129758144512170) (lf 131951865233436)) (node (lf 1466531) (lf 63227757764691) (lf 1693419988130267224) (lf 133054732320846))) (node (node (lf 1138699) (lf 3691421747) (lf 1794139) (lf 3359055)) (node (lf 1237015) (lf 47834058006599) (lf 893029) (lf 3506557)) (node (lf 981870491076804746) (lf 6241787981) (lf 132507057627309) (lf 136350046027806)) (node (lf 6912548903) (lf 120410953375891) (lf 3260675) (lf 136354072559706))) (node (node (lf 112709673787531) (lf 12685058227) (lf 6241869909) (lf 3318163)) (node (lf 87421443301511) (lf 127008023044231) (lf 127558852821158) (lf 117657408552976)) (node (lf 2080595991) (lf 44535523139655) (lf 1990771) (lf 16107044899)) (node (lf 15637749927) (lf 14564368595) (lf 3490077) (lf 133056611369066))) (node (node (lf 114910844559497) (lf 991287) (lf 121510666272924) (lf 3342697)) (node (lf 7896026205551489900678) (lf 15638077641) (lf 136904835915977) (lf 10201374744)) (node (lf 2214797329) (lf 5436465169) (lf 2007157) (lf 136351656640566)) (node (lf 3288702989) (lf 12617996332616565440534) (lf 3457327) (lf 3288702989))))) (node (node (node (node (lf 155659) (lf 15906218155) (lf 118761685926086) (lf 3424567)) (node (lf 936845490254913676) (lf 991273) (lf 778271) (lf 3539307)) (node (lf 119307280507017) (lf 8560262142083443769480) (lf 8855486620552901755048) (lf 133051108442136)) (node (lf 88521357631633) (lf 132505178595533) (lf 8121131061) (lf 15704342595))) (node (node (lf 13355786375) (lf 401425) (lf 103972048106303450790821912) (lf 3178821)) (node (lf 14161207443) (lf 811075) (lf 1859683) (lf 3252619)) (node (lf 85232590831888008332066826) (lf 120410416439435) (lf 1941613) (lf 100066161770526)) (node (lf 1417379) (lf 63228026183699) (lf 136905574121688) (lf 126458199326806))) (node (node (lf 2885902347) (lf 92487031301390908245950482) (lf 12765570287955624935450) (lf 3277139)) (node (lf 47830836371475) (lf 56630687883271) (lf 2007269) (lf 3441023)) (node (lf 86322065875085) (lf 14832738507) (lf 62129722499121) (lf 13825761358)) (node (lf 100616656707719) (lf 1089988771796639890) (lf 3482023) (lf 16107044965))) (node (node (lf 647185) (lf 16443154581) (lf 6241869853) (lf 3514795)) (node (lf 118209782161559) (lf 5436416071) (lf 62129454243913) (lf 133050571571216)) (node (lf 87971601793174) (lf 114363102478534) (lf 1666395641519816754) (lf 16644333688)) (node (lf 1400875) (lf 16443449557) (lf 3522847) (lf 1400875)))) (node (node (node (lf 1335431) (lf 12684992653) (lf 1777753) (lf 3391803)) (node (lf 1543675923) (lf 21072592938) (lf 6376054863) (lf 3375473)) (node (lf 972865490711134356) (lf 50033081278475) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 1335331) (lf 132505178595473) (lf 134706483601589) (lf 117661569302606))) (node (node (lf 891803995751907463) (lf 7583703081) (lf 119311441666201) (lf 3293509)) (node (lf 7748434236364146507923) (lf 1745097) (lf 106994141370980030466244642) (lf 3187075)) (node (lf 120407060603027) (lf 1053955576194228362) (lf 7315742765) (lf 119857371365406)) (node (lf 1876137) (lf 120410953392339) (lf 25502318700) (lf 136353804124246))) (node (node (lf 13624254603) (lf 133602945163411) (lf 120410684874907) (lf 3408215)) (node (lf 47832447049751) (lf 113812943986823) (lf 1612345848116068390) (lf 83572547584016)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 1657386792527724592) (lf 14631067738)) (node (lf 819747502366670982) (lf 5973385299) (lf 3211535) (lf 16643981413))) (node (node (lf 5301854215) (lf 1396146124410372118) (lf 6241755165) (lf 3342691)) (node (lf 118208171532423) (lf 7047094345) (lf 66528037642281) (lf 10200834072)) (node (lf 2214846489) (lf 13960339654) (lf 134706483716275) (lf 119858981978166)) (node (lf 876587) (lf 16443416725) (lf 3260709) (lf 876587)))) (node (node (node (lf 89070240874630) (lf 401451) (lf 8120901719) (lf 3350935)) (node (lf 3422773267) (lf 12685050028) (lf 6241853473) (lf 3506545)) (node (lf 1269787) (lf 99740291233316286277107722) (lf 130307900334283) (lf 119857237147676)) (node (lf 811043) (lf 941365585509941392) (lf 2039929) (lf 126457662455886))) (node (node (lf 92919001391241) (lf 97318323159184) (lf 1117012018962530504) (lf 3244363)) (node (lf 117108525703317) (lf 1876181) (lf 1089999767986790562) (lf 3416479)) (node (lf 711654513434574986) (lf 5436448843) (lf 132507057873101) (lf 128653464518686)) (node (lf 1026919682631073954) (lf 120410819158163) (lf 3162371) (lf 128657491050586))) (node (node (lf 909820593553113227) (lf 7852171315) (lf 120960977551514) (lf 3359067)) (node (lf 87421443301523) (lf 127008023109831) (lf 128108608413863) (lf 100065222246416)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 132506990739632) (lf 15436374118)) (node (lf 860201) (lf 5973385237) (lf 3293463) (lf 133056342933606))) (node (node (lf 1187857) (lf 450613) (lf 121510666338508) (lf 3457383)) (node (lf 7895918115861830975622) (lf 15638012103) (lf 136905372803303) (lf 113259898847256)) (node (lf 2214830105) (lf 5436465225) (lf 134156727894194) (lf 128655075131446)) (node (lf 1417261) (lf 12617996333166656897094) (lf 3309863) (lf 1417261)))) (node (node (node (lf 581639) (lf 401453) (lf 5973385241) (lf 3473729)) (node (lf 12013707411) (lf 21475229728) (lf 1585318752055656480) (lf 3424627)) (node (lf 2080595979) (lf 129207314784459) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 1859747) (lf 63228026200147) (lf 136905641238745) (lf 136353267253326))) (node (node (lf 106507) (lf 7717953587) (lf 51133398278219) (lf 3408207)) (node (lf 30238650343447) (lf 56630151028807) (lf 958565) (lf 3539325)) (node (lf 981871590588432522) (lf 7315529805) (lf 1067481769849749676) (lf 12214255651)) (node (lf 3691307015) (lf 133605092909203) (lf 3293443) (lf 15435874405))) (node (node (lf 95118293082253) (lf 12148170901) (lf 6241869901) (lf 3375457)) (node (lf 100615985504407) (lf 963883583378350214) (lf 127558852591782) (lf 119856431841296)) (node (lf 10551960966121102983190) (lf 5436465227) (lf 64329148555315) (lf 16107462768)) (node (lf 11879653513) (lf 14832804051) (lf 3359007) (lf 136355146301546))) (node (node (lf 114910844690577) (lf 8120623129) (lf 121510263619740) (lf 3359083)) (node (lf 7896026205551422750854) (lf 14027399305) (lf 136904835915945) (lf 15369175064)) (node (lf 2214797329) (lf 62127843434513) (lf 8121131123) (lf 13825065027)) (node (lf 7315267629) (lf 119311441748167) (lf 3522863) (lf 7315267629))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685025453) (lf 118761685926038) (lf 3522871)) (node (lf 936845490254913672) (lf 991257) (lf 6376087639) (lf 3244397)) (node (lf 119307280490633) (lf 1663051) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 88521357598865) (lf 114912858316945) (lf 112434528969722038816768052) (lf 16107044931))) (node (node (lf 11208417415) (lf 925745) (lf 136903762043093) (lf 3195205)) (node (lf 12013756563) (lf 630857) (lf 63229100089443) (lf 3375481)) (node (lf 87421711769747) (lf 129206509461643) (lf 7584194667) (lf 10603749406)) (node (lf 1482915) (lf 102157552558725185994768402) (lf 16712007896) (lf 128657222615126))) (node (node (lf 5033385995) (lf 100617462112403) (lf 12765570287405265141786) (lf 3293523)) (node (lf 47832446984211) (lf 98531217785703672605851654) (lf 1892455) (lf 3473791)) (node (lf 121508719730843) (lf 15906480331) (lf 62129454063665) (lf 14362001443)) (node (lf 127005875314855) (lf 1089990970819895442) (lf 3514795) (lf 16108003440))) (node (node (lf 253963) (lf 1499191) (lf 761941) (lf 3539297)) (node (lf 118208171532435) (lf 5973286983) (lf 66527500755017) (lf 136349106503696)) (node (lf 1318945) (lf 114363102478534) (lf 1666395641519685682) (lf 12214362166)) (node (lf 368683) (lf 14564368533) (lf 3178789) (lf 368683)))) (node (node (node (lf 1204363) (lf 15906349229) (lf 5973401685) (lf 3473723)) (node (lf 1812127763) (lf 21072592922) (lf 6376054815) (lf 3408241)) (node (lf 972861642219094152) (lf 58829174300683) (lf 1630362445917470762) (lf 10469531676)) (node (lf 319523) (lf 132505178579089) (lf 136905641074869) (lf 119860592590926))) (node (node (lf 84122371432583) (lf 7583703057) (lf 136903762043033) (lf 3342661)) (node (lf 86321931657363) (lf 1876169) (lf 133606435250403) (lf 3219847)) (node (lf 120407060603019) (lf 1053962173263995018) (lf 7584194637) (lf 10604027934)) (node (lf 1482925) (lf 133605092925651) (lf 25502318684) (lf 14630559834))) (node (node (lf 11476885643) (lf 819754100241744018) (lf 120960977617098) (lf 3424599)) (node (lf 47832446984199) (lf 127008023060679) (lf 1612345298024710182) (lf 85771570872336)) (node (lf 8117288054694580748428) (lf 14027432077) (lf 1657386792259289136) (lf 1335397)) (node (lf 1035920284480454790) (lf 6241820755) (lf 3293455) (lf 16644874360))) (node (node (lf 647175) (lf 12282388631) (lf 761885) (lf 3359079)) (node (lf 118209782210711) (lf 7047159881) (lf 108807456308923179341512744) (lf 10939990040)) (node (lf 2214846489) (lf 13893189830) (lf 134706483585203) (lf 12214640694)) (node (lf 7181000715) (lf 9003002018649834406036) (lf 3309861) (lf 7181000715)))) (node (node (node (lf 1105927) (lf 352295) (lf 5973401625) (lf 3375425)) (node (lf 5570256915) (lf 1499295) (lf 6241787937) (lf 3539313)) (node (lf 2080612379) (lf 120410416455883) (lf 130307900137643) (lf 126454307012636)) (node (lf 1368227) (lf 1728595) (lf 8121131097) (lf 128656685744206))) (node (node (lf 110511187435657) (lf 131953275011240) (lf 977398781112287384) (lf 3293515)) (node (lf 954862087250813074) (lf 125358554317000) (lf 827491) (lf 3441021)) (node (lf 981871590655615122) (lf 6241755211) (lf 132507057873069) (lf 131951999451166)) (node (lf 1368103) (lf 133604958691475) (lf 3187075) (lf 131956025983066))) (node (node (lf 86321394720907) (lf 434197) (lf 120410617757850) (lf 3391835)) (node (lf 100615582834835) (lf 118211393151111) (lf 127008828350631) (lf 9664225296)) (node (lf 8117414157133615890572) (lf 8707854109071898132620) (lf 132506990543024) (lf 15704342563)) (node (lf 11879653543) (lf 7852499029) (lf 3162395) (lf 136354877866086))) (node (node (lf 97316510998665) (lf 450601) (lf 995415378645057692) (lf 3211625)) (node (lf 7896026205551489900690) (lf 13490512009) (lf 132506789404873) (lf 117657945423896)) (node (lf 2214830097) (lf 62127843434569) (lf 134156727763122) (lf 131953610063926)) (node (lf 3288703019) (lf 12617996333166656897046) (lf 3359023) (lf 3288703019)))) (node (node (node (lf 4764917767) (lf 7583703085) (lf 8120901705) (lf 3506497)) (node (lf 14161191059) (lf 581699) (lf 1585318752055590944) (lf 3277173)) (node (lf 6107160603) (lf 120410282221707) (lf 129758144315562) (lf 136349911810076)) (node (lf 434221) (lf 63228026216531) (lf 136905574121688) (lf 119861129461846))) (node (node (lf 221195) (lf 3691405331) (lf 50033349713947) (lf 3457359)) (node (lf 47830836387863) (lf 56630687948871) (lf 1876195) (lf 3359103)) (node (lf 1286173) (lf 5436448781) (lf 1080994217999302828) (lf 12215148598)) (node (lf 6912663591) (lf 133605361344659) (lf 3326211) (lf 15436914790))) (node (node (lf 112710479126669) (lf 16443154611) (lf 761947) (lf 3408225)) (node (lf 118208171548823) (lf 1035941177416278150) (lf 127008761233574) (lf 126453501706256)) (node (lf 10805829787) (lf 5436465223) (lf 64329148424243) (lf 16241279011)) (node (lf 15637815465) (lf 16443416787) (lf 3408159) (lf 133057014022256))) (node (node (lf 792721505079361672) (lf 434201) (lf 778331) (lf 3391851)) (node (lf 1253401) (lf 15638143177) (lf 136905372803273) (lf 126454038577176)) (node (lf 270361) (lf 7583965261) (lf 7852679253) (lf 14362001475)) (node (lf 11879686315) (lf 119311441748119) (lf 3162419) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd823f2c3b90809 0x1fa61bc87e78906 0x1fae14f82a50991 0x1fb60c781950995) (w 0xdaa3f7c2f9056d 0x1b7a3f8c36f05e2 0x1b0433747f380c2 0x177636085dc8feb)) (q (w 0x17e633986ab0bf1 0x5723fbc6c10c2d 0xe1c1b547f9823e 0x18862e486208ff7) (w 0x186c3fec6ab0d51 0x1ffe25784d88c37 0xada400c2fb06d9 0x1b042fb4803885a))) (q (q (w 0x1aa435586608bef 0x5cc24284a08cc3 0x2016271859a8d53 0x16ca403c5dd0cb9) (w 0x1afa404c5cb0d7e 0x203632e880b8d82 0x2046250880f8b66 0x201426487f50d4d)) (q (w 0x1b04305481389c6 0x1cdc1c186d08c17 0x18b432d85ee902b 0x206615488178342) (w 0x133c33ac5c50ce9 0x16cc40586a69037 0xc8c227480b900a 0x207e15c836e903b)))) (q (q (q (w 0x1422410c40306dd 0xb5c1b7482383b6 0x209e1a187ee904b 0xd0c1b6482986da) (w 0x20b6360868c9057 0x20be1c3838b056d 0x1792418c31b056d 0x79428d48338b92)) (q (w 0x20de0df8218906b 0x20e63db84610e35 0x1b2a41dc6c90b65 0x17962f285b30b92) (w 0x102241ec2b906d9 0x12043cf483f81c6 0x20a41b7484188fe 0x210e192836e9053))) (q (q (w 0x211623f84850e59 0x1284423c5990a9d 0x17fa424c65d0d1a 0x68412285e70d5a) (w 0xbc417c84088bff 0x1524416866e9097 0xb7c1c282b68cdf 0x182c30b482d85e2)) (q (w 0x213e21785a6909b 0x214635986b50cbd 0x1ac2429c7490029 0x199433148558b96) (w 0x127c42cc61f10af 0x1a4c31f485b853a 0x190633286408c7f 0x127a2e1c5c30c09))))) (q (q (q (q (w 0x1ad430c4605900e 0x121c396485d8d66 0x2186360865490bf 0x171c30848638cba) (w 0x183635a860c90cb 0x219432c48678bbe 0x1d363a6801490cb 0xd92434c8610d61)) (q (w 0x1b142d9486b85aa 0x200e21488028d8b 0x17ea42cc8590539 0x3c09b45fb8b8a) (w 0x123c3c641378272 0x123439541398e52 0x5209cc1390922 0x124615b848d8ea2))) (q (q (w 0xa3a3a8c47f0f61 0x1aac327486d8472 0x192a2f0c5e10c9f 0x28407e464b8d82) (w 0x1cfe39f801490df 0x1eb22fec5c90bf9 0x21ce3b5887184f6 0x21d63b584150ef5)) (q (w 0x1aca43bc64b0cb9 0x171c2f148798d6a 0x178e21785a28b8f 0x68430486af0bd1) (w 0x1e8c3a481b48c13 0x21ee31282a88e93 0x17060d085c10be1 0x95e1548257102d)))) (q (q (q (w 0x15d22f8c0a508a5 0x101a40bc4bf098a 0x2144251487d8776 0x2206257851a90ff) (w 0x197431dc6c10c75 0x221635a86569107 0xdb2443c2d506d9 0x13d43d248898592)) (q (w 0x217c395488b8f52 0x123c245879e90bf 0xc94227485f90be 0xa743fb86be911b) (w 0x182414446bf8b66 0x1d1400a42898f9a 0x1204242872a8c13 0x1fde24287328e8b))) (q (q (w 0x1ce4447c4a70e69 0x97405c4891890a 0x225624287309127 0x15ca44bc4850e45) (w 0x101a44cc4bf098a 0x226e21483b18762 0x15620e7c197039d 0x1b2244ec1d703b6)) (q (w 0x13142d046c98cca 0xbfc2ac489f8982 0x171434848a185f2 0x14428f84b49147) (w 0x130c1a6853e914b 0x19f6360867c914f 0xb641b648a98d4e 0x22b60f682909157)))))) (q (q (q (q (q (w 0x1a72457c39708ad 0x12c03f469d8d56 0x1b0636086989163 0x1ac2459c2d706d9) (w 0x1b0434648b58cfa 0x16bc42a8698916f 0x1a9a34cc2410aca 0x130c29e48558c16)) (q (w 0x22ee35685b49173 0x22f60d080070bce 0x1a6a45fc57d0e75 0x9ec3ee469b8d6a) (w 0x16dc2da80069183 0x16de17882e08b6b 0x1a3a251c4230945 0xa41b6468f90f2))) (q (q (w 0x23162be85669187 0x16de1b785b706d5 0x231e13c827b0e0d 0x1e6a426c84d0521) (w 0x120c3b448c98906 0x2336241879c9197 0x233e23f84830f1d 0x184a468c389056d)) (q (w 0x11bc2d745c98b92 0x234e13c86f68c27 0x12ca46ac1bf099d 0x1ac2259c19d097e) (w 0xdba46bc28f0c16 0x14429148d9864e 0xc8c1b748db809e 0x237e240878c91bb)))) (q (q (q (w 0x238624188410646 0x1ca22e2c5c50c39 0xc8c471c483090a 0x171434848e5908a) (w 0x239e24286ea8b8b 0x15a2474c4850e49 0x120c46f48eb8482 0x225e44b801491bf)) (q (w 0x1a0a476c4850e69 0x23be30786838d26 0x1442478c241051d 0x23bc14848f383da) (w 0x1ad433f48ef8a22 0x23d61ef83c48cff 0x1b6a47bc38906d9 0x172414648f9830e))) (q (q (w 0x23f610d855891f7 0x1ed247fc47f0f65 0x9ec466490188fe 0x190e35686429207) (w 0x1ab431949058c4a 0x241e19184568c67 0x242611382250dc5 0x16c2485c5270b61)) (q (w 0xb2420448b5916a 0x243e1dc8456921b 0x19ca488c5270a99 0x17e426646738d56) (w 0xb541b745f98432 0x244e1f182b68d57 0x24561a5884b080e 0x141a48bc2c906c9))))) (q (q (q (q (w 0x24662a9855703be 0x114a48dc2d70815 0xada48ec2b707c6 0xd2c48a891f87ba) (w 0xd9a490c2c908aa 0x1441b54923862e 0x249e27085a6924b 0x1442494c32908ad)) (q (w 0x1bbc00a492b8d06 0x24b635885b08ddf 0x22ec31245cb8b96 0x22f2312c2a9000e) (w 0x164a45dc23b047e 0x68c00a492f84c6 0x12c625f84b08347 0x11ea42cc8590939))) (q (q (w 0xdba23cc4790562 0x199434a447b80a2 0x24c61dc84068d2b 0x15ca41fc803107d) (w 0xecc229893387d2 0x24de1918364926b 0x24e620582f3080d 0x20a49dc0610da9)) (q (w 0x114a49ec34b06a6 0x57249fc457068a 0x12ca4a0c48f017e 0x1ad42ef44d789ae) (w 0x2516407849c9287 0x11044a3c8850d85 0x11fc22f89498b66 0xc2418686249297)))) (q (q (q (w 0xbec17884dc929b 0x25462578572929f 0x114c22780510659 0x14f61a8853c92a7) (w 0x172e22085cb0ca9 0xfbe201840107dd 0xe232ac5270a19 0x15624aac02505ee)) (q (w 0x250c32b495789ea 0xe841cc86248caf 0x1b1e36385b29287 0x13842ac46938d26) (w 0x82c29e49598436 0xada29ec5590aa6 0x256e45085550a76 0x572403c8070941))) (q (q (w 0xb54205495d822e 0x258622f844492bf 0x18e24b1c30706d5 0x1c18985bf0c2a) (w 0x198e34a866292cb 0x139627283810a91 0x1a56250888306c1 0x136a403c80702b9)) (q (w 0x259e0e3888389f2 0x73a4b4c3750941 0x1b24328496b83ae 0x197c24e46c98b66) (w 0x25be36185b292db 0x25124b8c46f1289 0x1ad4361497388be 0x16ac359c5b30d66))))))) (q (q (q (q (q (q (w 0x18be31782a88d6b 0x220a361c6b10b59 0x220e0da853f0392 0x16c22f2c5e502b9) (w 0x19bc264497590ba 0x194633286508cdf 0xa4c4bbc5c90d95 0x188c30349798b66)) (q (w 0x101401484068c0f 0x25ee0bf89448c47 0x9b24bec80f0935 0xb7c202497f8c0e) (w 0xde42a649818c46 0x1a4634986909307 0xfd2349c0cd02b9 0x13f42d349858d92))) (q (q (w 0x13f40e384da930f 0x162c12485749313 0x18a631482a89317 0xb724bec37912f9) (w 0x263626c84db0056 0x137a4c7c2d909bd 0x167a411c4d91046 0xc9c1b5499189ea)) (q (w 0x794183851e9327 0x265e0178080932b 0x16ba4ccc1db0a09 0x9242bb499b8af6) (w 0xae41b4499d8b16 0x267e08f844486d3 0x113a316c62d0551 0x122c2d949a1863a)))) (q (q (q (w 0x15e412f85929347 0x171414e49a58ae6 0x1986330859a934f 0x26a618c838506d5) (w 0x132426781d109e5 0x26ae4d482b683a3 0x168a482c9050551 0x199432c49ad8862)) (q (w 0x25de4bb85b28cb3 0xa3a4d7c4e10991 0x14c195497792ee 0x127a4d8c51b0a32) (w 0x203622f89a3101a 0x251e2d989470885 0x7ca4d1c2bf0fd1 0xb5420249b38402))) (q (q (w 0x26de27a8552936b 0x12c2449c09d1125 0x66c12844b1833a 0x7360cb81cc84a3) (w 0x12d22c8c4c50b21 0x6640f944b5833a 0x93e0cd824e83e7 0x14122c9c4c50b25)) (q (w 0x130428445058982 0x14fe261853e8a13 0x24ba283c4c10a0d 0x66c4d9492f87d2) (w 0x13be25c84ee9367 0xc4a18ac2a10629 0xa8418843138542 0x13c625c84f08623))))) (q (q (q (q (w 0x161a279c4b909e5 0x64c1224587897a 0x14ce25d8532848b 0xe9a1d5c2a30755) (w 0xa8c1d443a78546 0x70e0c781c28753 0x12aa163c29f058d 0x65425444ab832a)) (q (w 0x12b60ca84ac8953 0x1fe244dc0d91135 0x11fc4b047f98916 0x17fe0c985fe92c3) (w 0x2592144c7630511 0x67445249658542 0x2536150894c914b 0x25ca34ac4830d29))) (q (q (w 0xa8c4a1497388fe 0x201e24288069287 0x220a406c4851019 0x16f40034883801a) (w 0x16fe2df80068b7b 0x1a2dcc5b9000d 0x179c0d040078b76 0x179e2f481a08b77)) (q (w 0x6822f4c5eb0341 0x17bc0d045eb8bda 0x17b631382a88343 0x16ca154c62b0551) (w 0x19942ed45b38d96 0x17be35686688bb7 0x175a313c6ad0c61 0x1ab42f945d78d5a)))) (q (q (q (w 0x16e635785b88be7 0x17b22f3c6af0bcd 0x1a942f445ed8d5e 0x18a635286288bd3) (w 0x17aa003c68b000d 0x1a2c15445eb8d16 0x173e32d85ce8553 0x17622eac65b0ba9)) (q (w 0x196c31b45d98cb6 0x18c632d86468c57 0x18b22dec65b0b79 0x1854301462d8cb6) (w 0x16fe30a85be8c07 0x520cbc1970029 0x67400a41a7834e 0x6360c68014833b))) (q (q (w 0x520ccc1990029 0x69400a419b8336 0x18563a08014834b 0x5231bc74f0029) (w 0x1d5400a46478e46 0x19963b080148cb7 0x52334c75d0029 0x1d9400a468b8e16)) (q (w 0x1ab63ac80148d4b 0x6d200ac6d30029 0x440da400d801a 0x4e00981b48023) (w 0x12a20dac2a50955 0xa9425644a9854a 0x6d625b81b48957 0x12aa254c4b70951)))))) (q (q (q (q (q (w 0x12fc25a44ab896e 0x12d6262892e895b 0x2292262c48f0d25 0x130c4414693809e) (w 0x1b2e0e5824e8d5f 0x82c0d485070ab1 0x1b4e48c85079172 0x73a385c119051d)) (q (w 0x340cd47238046 0xc6c1b547418022 0x1d561a2836a8e9f 0x1d661e180ab0ae9) (w 0x13a627384e91031 0xa3a3aec6910a99 0xc5c1b54761822e 0x220e1ee89328ecb))) (q (q (w 0x22962ba83df0af1 0x154c2ac820b1171 0x16c44348444925f 0x2642434c4650232) (w 0x25d414e49338b12 0x26e605283c292eb 0x19224ddc4a50af1 0xe5c2bb46498b7e)) (q (w 0x26fe14285fe937b 0x26ee11c83971375 0x14f24e0c1e91031 0x86c4ba49c389ea) (w 0x154c4bac5590a4a 0x149c3ae49c589ea 0x271e16d840a8ebb 0x16ba1d2c3a51299)))) (q (q (q (w 0xc2c2e549c98d66 0x157c2d749cb8a4e 0x2736102853e8abf 0x274628c89cf8a46) (w 0x10144da83630966 0x275606083f693a7 0x1a224ebc62d0cf1 0x1952344c5330c5a)) (q (w 0x15f425388051152 0x22a615c88dc900b 0x2766298852f1031 0x27424edc5270a91) (w 0x15ec2d149d18646 0x277e0bc885893bb 0x2522482c9050751 0x215c24d49498616))) (q (q (w 0x13be0ea84ee93c3 0x5924f1c0df080d 0x2941e349e5822a 0xb3c4f3c409080a) (w 0x14ce343853293d3 0xb3c343c4f709b1 0x27a615689e893d7 0x10224f6c0e50811)) (q (w 0x12bc4f549ef859e 0xbd4178855293e3 0x27d606f840893e7 0x6d41d486310cd5) (w 0x27de25789a48753 0x60c4fcc0df02c9 0x27f6257851893f7 0xcde19d833706c1))))) (q (q (q (q (w 0xfd41fc80930755 0x2806095845493ff 0x280e097832908a9 0x166a502c12b08a5) (w 0xe5c2b944ef89de 0x158c04c83a6940f 0xc7428c43a78aca 0x38c2054a098a6a)) (q (w 0xd8402183149417 0x28361a48080862b 0x19ea4e3c0f1138d 0x214424e4a0f8b82) (w 0x243a509c5af1423 0xd40f14a15825e 0x137c17a84da83c7 0x28661318592942f))) (q (q (w 0x12bc4fe83451361 0x287616d84089437 0x2b2302c60502b9 0x2a41e24a1f815e) (w 0x3c1e14a2188aa 0xafc1fa4a238656 0x289e1cb83f4944b 0x2762514c5970b5d)) (q (w 0x16bc2c28583050a 0x13dc4974a2b8b62 0x17043514a2d8556 0x11cc23882b6945f) (w 0x148c1a889cc9463 0x15ec2d049cd8a32 0x127c32f88790b5e 0x10224e2c9c506e2)))) (q (q (q (w 0x13d44e24a3381da 0x203e407849e938b 0x143251ac9d709e1 0x21442d84a378b52) (w 0x732428c46f093e 0x28e626d84d90056 0x251451dc40d0b45 0x14d41c78552947b)) (q (w 0xe8c06283fa947f 0x290e29a85189483 0xada522c4ff056d 0x7ca523c42b084e) (w 0x14642918539009e 0x292e27d84d89493 0x2936233840f0935 0x293e26c82f31319))) (q (q (w 0x29462198431056d 0x169a403c0bf100d 0xd2c3f74a5389ea 0x13fc2d347ef87c6) (w 0x295e4ee85ae94ab 0x114a510ca21089d 0x28dc1d34a59825a 0x7460e882bf06b6)) (q (w 0x16c251bc2fb0b4d 0x1a742b14a5b8a8a 0x13842664a5d8d8a 0x2986131859094bf) (w 0x442531c5010b4d 0x7fc11a4a65806a 0x269e4d3854e94cf 0x29a628281ab0b21)))))))) (q (q (q (q (q (q (q (w 0xe92290c3070a41 0xe7c512439d873a 0x162c2d143a58d92 0x28961df85788d93) (w 0x113a516c2f91459 0xada535c351068e 0xde44ed4a6d8696 0x29be02e807e93b7)) (q (w 0xda23acc7590ae5 0xb544144369860e 0xfd41b4844094e3 0xada1b4c64b10c2) (w 0xc8c1b5474f8e9e 0x29d629a82b694e7 0x207253bc2d509b1 0xc1c1b24a7987b6))) (q (q (w 0x29f61fe882894f7 0xada53fc3171441 0x2a0621984310632 0xdba541c20503e5) (w 0xada542c94b060e 0x18cc1894a8787be 0xf7c40e4a8990f6 0x105c4ea4a8b87d2)) (q (w 0x29fe1588a7e93ab 0x1152023c0471511 0x7c1634a8d9462 0x279a163c3f707ea) (w 0x29e2547c2ad0592 0xc645214a7987c6 0x2a462be85ae9487 0x1702549c363089d)))) (q (q (q (w 0xda2115c22b045a 0x94c2ff422d873e 0x2a561db82b686d3 0x1a8631686a10b0d) (w 0x111254bc3451225 0x161a54cc83b0cb2 0x3a42034a2f945e 0x16242b94a9b877a)) (q (w 0x1fee18c87fa953b 0xdaa54fc3470aa5 0xc641b24aa1868e 0x23461c288d09547) (w 0xadc1c484ff125d 0x245e1c48916954b 0x15ca553c3bd080d 0xac421a4aa98766))) (q (q (w 0xe244444aab8556 0x141e1a38506955b 0x24ba557c25b049d 0x141c48c4a9f953e) (w 0x2ac61a2891e8a0f 0x15a2559c3850ec9 0x8e42ba4ab58472 0x198e33184a0956f)) (q (w 0xc5c26484e1125d 0x2ae61b6836b0572 0x114a55dc2d906dd 0x7bc2894abd876a) (w 0x263e0e5898e957f 0x1372560c3bf14b1 0xf1a561c1cb05b2 0xb5446c4ac587b6))))) (q (q (q (q (w 0x2b260eb84dc958f 0x2b2e05480a112bd 0x2b3626c82ff1045 0x292a330c6610941) (w 0x227426d4a4b8596 0xd3415b4acf89f2 0x2b4e1cf83f695a3 0x5924fac80313e9)) (q (w 0xe7c1fa4ad5824e 0x2196432829095af 0x154a56cc5c90521 0x164256dc2b706a2) (w 0x160c4ec4add87ca 0x4642214adf8b0a 0x2b8e257882295c3 0x2b9601380a5032d))) (q (q (w 0x2162573c2d70811 0xf5412b4ae988be 0x5040e981fb067e 0x49c39f41fb8286) (w 0xf56143877a84af 0x216a575c0df0de1 0x108c5754aed88be 0x148a575c77b10ea)) (q (w 0xe1c1974aef895e 0x11341b74af186de 0x20a2579c91b05ae 0x2bde2048af587b6) (w 0x276257cc91b05ae 0x95a57dc4eb09da 0x171448842578252 0x2bf603887688b8b)))) (q (q (q (w 0x16ba57fc38d06d5 0x8842dd4b0184b2 0x213414e4b03843a 0x87411081a0909b) (w 0x4c008873e960b 0x15ca583c00d0ee2 0x12bc584c3e507b6 0x2c361ed83c29617)) (q (w 0x154a587c34d0a3d 0x21dc3544b1189a2 0x135e2ad84d69627 0x2c5622a80a9089d) (w 0x11024dcc3db1371 0x2c1a58bc49d10c6 0x7744aa4b078ee2 0x55a4aac081010a))) (q (q (w 0x273a58cc1530136 0xada4e7c9fd095e 0x2c2c5278b1b85fe 0x4644564b1d895e) (w 0x284492873e963f 0x2c8e16582b69643 0x239a592c36b11c5 0x291c401873b04fa)) (q (w 0x238c3a28895062e 0x1c22593c485108a 0x20943a24b2982ee 0x24541b54b2b91c6) (w 0x102c48a8a92965b 0x16c411c88d69527 0x274c46bc5250aee 0x182c45649d38a3e)))))) (q (q (q (q (q (w 0x274c476890b0d62 0x2843118897009e 0x11641f183e9022a 0x2a4c39b844f08ae) (w 0x238c42282b7075a 0x23a24e9c8950e8a 0x284593889701e2 0xd8c20287ef08a6)) (q (w 0x238c54989d3064a 0x1d1444a82b7075a 0xe1c1c5838d108a 0x28444b49d391c6) (w 0x124c3374b2f88a2 0x138c25388bf1026 0x274c59244938e76 0x204e22788448cdf))) (q (q (w 0x184a592c2d706cd 0xa442bd860b0d62 0x147c25981e50aee 0x2cce52385069663) (w 0xb541dd80a1080e 0xc5c1b682c911ca 0x274c4598897112a 0x211433783250e8a)) (q (w 0x168c2834b3591c6 0x114c1f183e9166f 0xb544728317056e 0xeec1b682c9166a) (w 0xc944e988b3112e 0x21143a288e30cde 0x3c444b4b35912a 0x1cea59cc74501d2)))) (q (q (q (w 0x13842718305148e 0x2c9c59c88e8860b 0xc943a284050816 0x1ce2593c8e3108a) (w 0x101c2bc8a470926 0xeec29380a1014e 0x133c0df88e89677 0x1a0420386731672)) (q (w 0x22442498655084e 0xeec59d89350e72 0x1fdc2588897056e 0xae416a82d70592) (w 0xc5c1838745112a 0x149c4718845064a 0x23944768b350e6e 0x24d44d244938cde))) (q (q (w 0x108c40287390772 0xdb4471466f8e76 0x124e4e984930d03 0x238c3a28825165d) (w 0x1a043f78b27108a 0x22543a284050816 0x1fde42288e31086 0x20161c1887f1215)) (q (w 0x22542008b2d1025 0x204e47187450fee 0x204c20380a108ad 0x1fdc16b8845112e) (w 0x22fa409c74511c6 0x21e4309857b0b46 0x128c47346718ce2 0x14f4072885706e2))))) (q (q (q (q (w 0x184c39b88e90d76 0x1cec45f84e30d32 0x19c426484e10b4e 0x5dc22c82b90802) (w 0x238c1648a310e12 0x1b4444a88450e8a 0x5de44887390926 0x5da200c4571089)) (q (w 0xd2c48a82b71106 0x12c444a8401124a 0x238c3fb82c9098e 0x204c44688130e8a) (w 0x19ba0bbc84511c6 0xfa459b87370b46 0x12c4476844b07c6 0x239c1b18307098e))) (q (q (w 0xb2418b82b71136 0x5dc1928897112a 0x1d143fb82d7108a 0x2ccc39b440191c6) (w 0x114c0508b3b080e 0x131c25888ed0802 0xb2418b83630572 0x5dc1928897112a)) (q (w 0x1d143fb82d7108a 0x29a42d1417791c6 0x22dc2a444018b4e 0x1cec45f84e30ac6) (w 0x225c416874e8947 0x131c44a82d70592 0x21140bb83ad0776 0x1a0229ec8e30e8a)))) (q (q (q (w 0x238c44a853d11a2 0x1d144228177075a 0x184e2bd85a48a7b 0x19be15b8a47146d) (w 0x4bc384846f1009 0x2cac473889702fa 0x1154200840d085e 0x19bc15583170696)) (q (w 0x124c36888e3112a 0x21141dc83ad0776 0x238a337c7370e8a 0x1952338c8451246) (w 0x1524346867d14f6 0x124c368838311c6 0xc9444b46818a4e 0x1a04182802106ca))) (q (q (w 0x19c415b8a470812 0x131c47188950cde 0xe0c25183ad0776 0x23b429384930da2) (w 0x1ce4448853d0e6e 0xe5c3a288450772 0xff4200402182ee 0x149c25180210592)) (q (w 0x224429e87370706 0xe5c1dc83ad0e72 0x238c3a288ed02ee 0x131c24986d1108a) (w 0x5de1a689928043 0xb5c1648897056e 0x238c28c8745112a 0x245c15b430591ca))))))) (q (q (q (q (q (q (w 0xc1449b834d114e 0x12cc28c8523040a 0x22541dd83b9075a 0x239442288e30e8a) (w 0x24dc3f78404860b 0x235c2594493903a 0x2a2c02785230a3e 0xd2c05082b7112e)) (q (w 0x45422c88251526 0x124c16488e508ae 0x2114471881d0e8a 0x2cc428c44a3912a) (w 0x101c1f182b714d6 0x249444b80a1014e 0xb2451887090946 0x209422b81150926))) (q (q (w 0x844728305103a 0x21144718745112a 0x17a431a4021898e 0xadc4f58acc860b) (w 0x239418b84ad148e 0x8439982d5112a 0x1d141d683b911c6 0x1aac3994493908a)) (q (w 0x1022251c8e30042 0x23a229ec40515ca 0x1cec4738b3904fa 0x124c523880312be) (w 0x225425684df0a7a 0x1d14010873305aa 0x2114192831711ca 0xee4593449391c6)))) (q (q (q (w 0x1ccc16a88450926 0x128c3a288e30042 0xdba010c4850e8a 0x28c0cd44938592) (w 0x11541ee8a6c8947 0x97c127466f88ae 0x1a062bc85730ce3 0xb7a34cc52d0b59)) (q (w 0x1d16205840705e6 0xee42bc474f8776 0x15cc12f85788fef 0x93c2bc48058772) (w 0x2472409c3b9100a 0x171414e4825927e 0x3b457c45c5845e 0x3b4073874c908b))) (q (q (w 0x137c0ed81cc90ff 0x2bdc4af489189b2 0x225e13c86f8912b 0xdbc1b6834313ea) (w 0x246245bc2970eda 0x1eea46bc82d1542 0x1db444b842f04f6 0x4a40b248e3852e)) (q (w 0x9943a680b911cb 0x278c08683df013e 0x9e42d186f901be 0x22dc16b82970eda) (w 0x1d44467884111c6 0x1db413d87bb0042 0x1be245bc021052e 0x2bc08648e382fe))))) (q (q (q (q (w 0x246c1ed840891cf 0x11fc45b48e985ae 0x148c5418518916f 0x101c49c882491db) (w 0x1bdc07386ee922f 0x248e16a84de923b 0x278c08683ad0171 0x9ec37786a5085e)) (q (w 0x274e39f81a704f2 0x10bc20480250221 0x9e413d86f5119a 0x120c4e98af31196) (w 0x594099812b052e 0x1682466c021116e 0x6ac13283850a0a 0x10c452880b90eca))) (q (q (w 0x9416681110212 0x99405c49d385b2 0x294408685a307da 0x274c1b6836f0686) (w 0x237c095887311a6 0x59409988530f46 0xa5c240876b116e 0x234a05cc8cd0042)) (q (w 0x233601080db0902 0xdbc1b582f10cdd 0x27ae192813313a7 0x214c07588cd0ed5) (w 0x8446f87a313d6 0x3ae05c8481116e 0x27ac466c2790e7d 0x3bc24080df123a)))) (q (q (q (w 0x9b24f5c0ed13d6 0x208422b4a378b86 0x27aa534c3250266 0x27ae0768a69091a) (w 0x120c534c2790de9 0x22dc4f588cb01be 0x2e401080eb01de 0x3ae16782b68173)) (q (w 0x39c06a88d30ed5 0x2e4098829702ca 0x2e624088b70042 0x22f245bc2d51121) (w 0x820ddc1c10376 0x147a4f5c0b902be 0x5840104a6d8a4a 0x24841b74a7b8172))) (q (q (w 0x1bbc192892186d6 0x1bf448b83bb15f2 0xb244fa4a938df2 0x2bce4908317056e) (w 0x2bca57bc89f0f9d 0x269a579c917075a 0x1eec1c1842f124e 0x89c57b8af30dba)) (q (w 0x9e413d8a93030e 0x2e40b3802102c2 0x153a493c47f13d6 0x58405c4a938d1e) (w 0xeec192873e95e7 0x29ec48b8af91242 0x11fc49387710eda 0x249e01089eb052e)))))) (q (q (q (q (q (w 0x86257bc69b0acd 0x11fc36e4b278bfa 0x2cb623f86f89657 0x12fc2608a770f7d) (w 0x2cbe23f876c8f7f 0x29f244ac2d51129 0x11fc3db4a7d87b6 0x10bc13c8b2c9663)) (q (w 0x249c59882b711ae 0xa5c597889515f2 0x1d4453e89390816 0x109c46348d78042) (w 0xa5c59788d70852 0x61c59648d78042 0xa7411282791656 0x24e601080b902ce))) (q (q (w 0x167c13d847f0f75 0x185c3fa84cd09c2 0x1fd60df83df1272 0x7b410d84e10bf1) (w 0xd1c48085570aa6 0xadc416836b0632 0x102415c82c90fea 0x23fc0df88d7080e)) (q (w 0x2cbc3a88af9112a 0x249c5988021052e 0xa9425b88bc8bf3 0x2e40b085f88ea3) (w 0x243424845f98042 0x123448b83ad14fa 0x130c2a987c68923 0x102c48b83630982)))) (q (q (q (w 0xe3411a85548feb 0x6c426084c30f8e 0x2be41b6882d835a 0xc5c49048d785ae) (w 0x115a246c491091a 0x20b449044918fea 0xeec246832506d6 0x17e453d88d70922)) (q (w 0x1e4a246c9eb124e 0xbd420445f98906 0x61c53447f585fe 0x1bd2416c2250db2) (w 0x240c13c85a3085e 0x1b0636085670af6 0x20b436086170539 0x232c0b384830482))) (q (q (w 0xee44648397052e 0x2e40af85f9122e 0x2bcc24688cf0042 0xb3c412448d8042) (w 0xada2fcc40b080e 0x1a6c2b446c18fea 0x2096112829c8feb 0x20b62a681e514d9)) (q (w 0x232629283710a99 0x232e004800f01f1 0x238428f88c906d5 0xa440f281ed0f4e) (w 0x185c30e860b1146 0x237c0b38115053a 0x123405c8481044e 0x237c47089d29193))))) (q (q (q (q (w 0x1d42467c48d1082 0xfc04a823b0a52 0x1444289801b0372 0x19f410c8291051a) (w 0xa7430b85f70c16 0x274c18382970ed6 0x1d1c42088df02ce 0x232446787a703da)) (q (w 0x2e424082270f46 0xf123a8c48d0042 0x12043d448c987ba 0x155246bc751091a) (w 0x149410d88711116 0x144c288829d094e 0x183c30586830c2e 0x1eac1208167051a))) (q (q (w 0x89447c88d28c1f 0x1dac05c8167053a 0x21c62468021052e 0x214c469c2cd11ed) (w 0x15e449a83bf056e 0xa342898239094a 0x21c430b860b0cfa 0x233c3d381ed0c1e)) (q (w 0x274c1838317064a 0x57c14b876b0f46 0x21043a888d711be 0x120401080b9091a) (w 0x2e627a84da8043 0x1d320afc23b0519 0x29d2246c0d501b6 0x26bc2cf460f9142)))) (q (q (q (w 0x210617a82e08ea3 0x1682438c4ff0aa5 0x2ac12781b31636 0x233e58485750ae6) (w 0x235e28d83470a45 0x264c44883fd05b9 0x14d428281f30012 0x6bc0d582ab069a)) (q (w 0x237e05588d7049e 0x237c28c832103e5 0x235c12781af0b42 0x15d42b980ab119e) (w 0x19403886d0919f 0x1ca403086d891bf 0x23de04188e191be 0x168a47cc5370a35))) (q (q (w 0xac43ac48cf919e 0x273428c84550a7e 0x16ca47fc053009e 0x4432348fb91f6) (w 0x1cc40098731001a 0x240e2f784aa9203 0x15542ac834d1171 0x248616c802c921b)) (q (w 0x137a493ca1705b9 0x12bc26d4939895e 0x29a61ee83c293d7 0x29d61bd83830f31) (w 0x29ee38f84230dd1 0x29f63dd84230df1 0x1d121b0c30b06c1 0x19436a4af3877a))))))))) (q (q (q (q (q (q (q (q (w 0x117c23787149637 0x2cb62be879a9657 0x250a597c4a70ee5 0x26f2186c30d0612) (w 0x149c39a49bd8af6 0x2cce10289009663 0x16842d182ff1331 0xab44cc85a6966b)) (q (w 0x266659a859107ca 0xe5259bc12f08a9 0xde424f43958562 0x2cee271854a9673) (w 0x136c26c82f11139 0x8cc48045038a06 0xdc0854b3d8462 0x2d0627a8554967f))) (q (q (w 0x15a25a1c0510269 0xe4415b4b458d3a 0x193643c864c968f 0xf1c4f3800b05bd) (w 0x2ba60108ae89693 0x2ac2d18a471619 0x2d2e28a83470aea 0x1ca25a6c1ed0a1d)) (q (w 0x274c010845912fa 0x147c0f9804f08aa 0xffc05283c3063a 0x2cd415b81a904e6) (w 0x15dc25783db0a0a 0x1cc4206859d0aea 0x24f43684b358e6e 0x8442b849d0302)))) (q (q (q (w 0x24f622c85af0d76 0x22c45a7c1810da1 0xd5c1b889a702ce 0x7840ef81f30096) (w 0x27f428f85050352 0x22c62708737044e 0x117c1bc8a930b5d 0xc6418e87290e5a)) (q (w 0x138439b82271162 0x24f424c829c9163 0x228c0f081df0a9e 0x1af435c85050c42) (w 0x11641a285af13fa 0x15ec2c482b71162 0x1cc42708b350b46 0x1cb235cc737044e))) (q (q (w 0xbcc3ff493d88be 0x18fc3f442ff85fe 0x93c00788ec8fd3 0x162c48089a7838e) (w 0x2a4e25785730af2 0x2ac2b788ff0c8d 0x2cd6010898491ff 0x1cac2068a93072e)) (q (w 0xadc18c89fd0a72 0x15d25a8c7311616 0x136a47fc57311fe 0x290c47f859d16a2) (w 0x12bc3988b0b056e 0xb2c16c82d50572 0x2d464c3890091ff 0x5dc4fe4b538b16))))) (q (q (q (q (w 0x191c19389cf064e 0x2d4c2ba89910156 0x5de16c84af11fe 0x27f432383191529) (w 0x1cc40bb820503e2 0x191a0bbc2cb05b2 0x235c19382b7076e 0x12bc39881770a46)) (q (w 0x136a0bbc2cb05b2 0x23fe549890109fa 0xadc18c89fd0a72 0x5dc2b985890b16) (w 0x5de16584af0e62 0x110c2088419008d 0x192c43083f50882 0x1c2423285ab0d62))) (q (q (w 0x2a4396885f02aa 0x1cac3978727077e 0x264c3234047872e 0x164c13180468b57) (w 0xefc04f87590af6 0xd541a689a50b56 0xc644fe852506a2 0x142c39882b10666)) (q (w 0x11e39d8359095e 0xc9c29181e511f5 0xecc1db885f0c8e 0x16ae25788a50472) (w 0x240427c89a709b5 0x27f429189cf040a 0x21542cd49a7895e 0x28e438484e10e16)))) (q (q (q (w 0x26cc0d4820302aa 0x2402385c23903e6 0x105438588f9159e 0x554384470b864e) (w 0x14fc4348211041e 0x142451c48558a4a 0x215444081f30352 0x191c12680a70e16)) (q (w 0x269c1838363064e 0x16341f6872d10be 0x16ac2b9881d0af6 0x11c15b8883114a) (w 0xb2c39581770e76 0x12bc39882d505b2 0x14c0f940478572 0xcac15889a482ef))) (q (q (w 0x28e417a82dd0bf2 0x29c05181770352 0x1cc400580ab049a 0x16ae0298047095e) (w 0x191c16d813911f5 0x14c0f280470b56 0x2c1e145ab8472 0xef4323470b85ba)) (q (w 0xc74385485f85b6 0xefc3234869856e 0x21a415582d31362 0x16ac2bc88a510be) (w 0x12bc398851700a6 0xca43234517808e 0x237a2d5ca23077e 0x16ac4d248df8106)))))) (q (q (q (q (q (w 0x1cc415682cf05a6 0x12bc28b88d7008e 0x28c2fc82dc9367 0x14222fcc00b014e) (w 0x1abc4c681a911f2 0x16342fc864705b6 0x11c19483b30ae6 0x26cc15b88a50a36)) (q (w 0x12bc398851711ae 0x15ec40486c28bf3 0x2416e83af0ae6 0x17e4396832b0912) (w 0x235c29289b3056e 0x12bc39885170a36 0x269a28bc0470e52 0x22941d785730b1a))) (q (q (w 0x216a2fcc4af0562 0x2cac1bc822702f2 0x98c13281550e12 0x142451c82490aea) (w 0xd4439684890356 0x78446f49a78e6e 0x93c0e384db03be 0x269c2c989010aea)) (q (w 0x17e415b8535069a 0x3c027804b05ba 0x11c39487310012 0x145c29189fd040a) (w 0x17e44d249a7895e 0x145c257873110be 0x148c54189fc8bf3 0x269e28b89a7095e)))) (q (q (q (w 0xecc2b9858d0d5d 0x106431449b38562 0xc541fa86350822 0x1524346863b0c96) (w 0xe5c04186d106fa 0x1cdc28489a503be 0xccc5048355069a 0x138401289b3056e)) (q (w 0x1cac09c898d05ba 0x142c39787270e62 0x1cec02387290572 0x148c4fe82050a4a) (w 0x269c21d84af0a2e 0x243c02785f886fb 0x145c29189a706fa 0x86c041437d895e))) (q (q (w 0x1b1a208c21911c2 0x79402584110bf6 0xbdc17885170a46 0x6dc16780470272) (w 0x4e6257837d142e 0x9f6087827d0dd5 0x12bc28b813911d9 0x148c1028b508273)) (q (w 0xbcc16985ab13fa 0x162402384af0556 0x2cca1bec1390b16 0x263446b89fd09fa) (w 0x217c1be82b710d2 0x162402384af0e62 0x23fa1bec1390b16 0x4e425789fd040a))))) (q (q (q (q (w 0xac12686468823 0x22c428bc4db1472 0xd1c4db81f30352 0x235c2088343068a) (w 0x16242bd8731056e 0x12bc2bc81390b16 0x12bc0d485168823 0x104417984fb16a2)) (q (w 0x12bc2c5837d0af2 0x924467437d8272 0x2c2c43444118aea 0x12bc2b985a311da) (w 0x217c055864705a6 0x1cc41be85730aea 0xb4e09c8047095e 0xca43988b4b0ae5))) (q (q (w 0xb4c0f8851b0a46 0x169a1bec4af0272 0x162415b82f309f6 0x24040f888d706fa) (w 0xb4c39882491312 0x93a1bec4af0272 0x4e4169800f0b16 0x12bc1be88cf06fa)) (q (w 0x76446f437d8272 0x12c48088a703ae 0x16aa28bc729040a 0x148c46b82b7059e) (w 0xb4c00480470e62 0x12bc1be88a50af2 0x27f402385168b57 0x240427e84db00a6)))) (q (q (q (w 0x162c16985ab03e2 0x12bc09c837d0aea 0xadc4508986808f 0x136c0eb80470a6a) (w 0x7c44fe890109fa 0x22942c585ab00a6 0x4e4169837d0aea 0xada023c4af0e62)) (q (w 0x273a09cc53509ee 0x162c09c85090556 0x24041248575114a 0x14c0f889fd1122) (w 0x137c0ed87310012 0xb4e02387ff095e 0x9ec39d437d9506 0x7ca28bc72509fb))) (q (q (w 0x22422d5c2d3035e 0x2c27d84f50d72 0xf7c2b783c30b26 0x11c3ff85ab06fa) (w 0x1b2c32345f9895e 0x17e231ac0ab0c53 0x167415b831d0a7a 0x15d4452859309f6)) (q (w 0x27f416987310c6a 0x12bc26f85ab06fa 0x22421bec0470ffe 0x137c314800b049a) (w 0x17e41be85788bf3 0x11c25782d30b56 0x17e419388f685a7 0x12bc1698523008e))))))) (q (q (q (q (q (q (w 0xbec18185930aea 0x137c0ed8509055a 0x82c0d780470ffe 0x146c46b853f0422) (w 0x21521bec4af05a6 0x8439685f900a2 0x22942b983b307c2 0x13ec15b85891106)) (q (w 0x1cc429f81af06fa 0x235c28d80470ffe 0x12bc1698523060e 0x9c011827c86fb) (w 0x97439284df1122 0x240458588a50492 0x13d447c81390e76 0x137c0ed873106fa))) (q (q (w 0xb4c28d80470ffe 0x14409e4047895e 0xb4e2d3873a84fb 0xdf6253881b0d8d) (w 0x14222d5c1191531 0x105c38345f985f6 0x108c37b4629882a 0x15bc05582508c6b)) (q (w 0x18d43d6456f84be 0x1a342a446298c52 0x101417a89808a93 0xc1618283128c6b) (w 0x19c2189c0e50e55 0x101c2b980a304de 0x18ee4528b09075e 0x183a325c0470e71)))) (q (q (q (w 0x169c48685a107ca 0x19c6280890c8c1f 0x1ae620685a70c51 0x12e414f82bb1469) (w 0x206e0b98b4e8d97 0x44a42ac343161d 0x36c39f485f8166 0xffc4dc486981aa)) (q (w 0x237e1f48a609163 0x267a434c0dd10d1 0x4c3a0448b8916 0xe261c488708e83) (w 0x1a4a47cc48715a5 0x12045264693897e 0x123e2478a4091ff 0x4e24cfc4851075))) (q (q (w 0x22644d241398986 0x24161518904934b 0x2a22350c4bd0d41 0x12241d249a78542) (w 0x19c60d48670874b 0x256a365c2bf0d95 0x12ec4ec495b8362 0x26e623f8aec9367)) (q (w 0x2b7a4e7c4b915f5 0x63c0dd49d98976 0x13a625c84e88377 0x3de07b800b01f5) (w 0x2b5a07dc48113a9 0x10ac5474481890e 0x288e2418b3893ab 0x25224bec48312f9))))) (q (q (q (q (w 0x121c11649498912 0x22942c98574845b 0x28d622c8452890f 0x132a520c4e30eed) (w 0xc8c4e94a4d894e 0x2a0e15f84cc94c3 0x1552544c3430655 0x1022547c4c10986)) (q (w 0x285c2844a9385be 0x1740424a9589b6 0x146c0bb85189533 0x13c650784f082ef) (w 0x1fc2507c2630b41 0x235c29f4acf8646 0x138c3f14ad38a36 0x4c3524ad78faa))) (q (q (w 0x1f3e3e7800d0022 0x16da493c92709bd 0x1eaa56fc009064e 0xc2c2894aed8afa) (w 0x2c3e181803895f7 0x1012189c3130dd5 0x4c0ce4b338892 0x2ce625f800d0022)) (q (w 0x1f7a5a5c013032d 0x15f43bd4b4f8afa 0x10061f4840096a3 0x3425a9c3b90c45) (w 0x24425aac5b90ba2 0x18ba347c90b0d1e 0xbcc48949118456 0x169a5abc4070816)))) (q (q (q (w 0x1baa17dc2fb05f2 0xe5c51a4b5981ca 0x2d6e3598a90946b 0x26f622189bd0b5d) (w 0x20ec40486590d62 0x2d7e15f872896bb 0x11e39c80470e69 0x16845b0cadd0b4d)) (q (w 0x273c20c859a96c7 0x14c48744199366 0x3b448e49cf809e 0x34356491d87e2) (w 0x2d963e180130022 0x2d9e009800d0331 0x4c008800d0c11 0x6fc3b44b698f26))) (q (q (w 0x45c38a4b6b8f2a 0x2dbe27a8a3896db 0x13ca477c1ed11dd 0x47c5b649d793ae) (w 0x247e48f862296db 0x2dc606680bd0ded 0x1c225b9c1ed0ee9 0x1daa5bac119023e)) (q (w 0x2dc65b886f1017e 0x16ca5bbc3070a21 0x2de60df8b27964e 0x2dee3bd81bf0fad) (w 0x15625bec0610e71 0xee448b4b7f871a 0x2e0e25184069703 0x9b25c2c2270539)))))) (q (q (q (q (q (w 0x2e260478b87847e 0x1a8a1aac3550a7d 0x95412285870c06 0x28ee2bd8a3a8c07) (w 0x93a5c5c5271699 0x77411b4b8d801e 0x11125c7c0850102 0x82c042486590ca)) (q (w 0x116442d4b918422 0x2e4e233862c90b7 0x203a5cac37114e5 0x119c3174a5b94b6) (w 0x15ec55b4b9788d6 0x2e660f28ad2956f 0x2e4a4b4c41f12d1 0xbb42cd4b9388d6))) (q (q (w 0x86400d81c29737 0x2e7e02b814c973b 0x2e862dd85f31739 0x11bc3cf8ac10e25) (w 0x143a5d1c45908be 0xc8c58a4ba58d06 0x106c20f89b2974f 0x2eae46982b69753)) (q (w 0x20243588a291289 0x25a42e08b97175b 0x2ebe404865d0502 0x29ca5d8c32515c9) (w 0xc941b54bb3871a 0x2ede08e85b4976b 0x16825dcc21b0d7d 0x17a42994bbb89ea)))) (q (q (q (w 0x17a656c85b28a67 0x79456cc02111f5 0x1e7c08f8960977b 0x147a5dfc3070646) (w 0x214a5e0c535063a 0x20725e1c8ab064a 0x22941e1485b90b6 0x22144de4bc58af2)) (q (w 0xd3453949bd90f2 0x2f2601085b2978f 0x16d25e5c29d0c42 0xbac31240c98192) (w 0xf41ec808d0032 0x127424f85af067e 0x1ac40a1814102ba 0x182c2ed85c710ae))) (q (q (w 0x45c237828f0c22 0xdfc488403d890a 0x47c22a879e811b 0x11845704141822a) (w 0xcfe010896e8287 0x55a1ecc28f0c1a 0x182c4784ae187ce 0x11844074bcd8c2e)) (q (w 0x169c1f2895a979f 0x222c5a08bbb0c1e 0x256e3d287a30f52 0x16d25e8c0710f19) (w 0xc8c5004bd383d6 0x117c237879f0e26 0x85447d471388b2 0xae452f4a018482))))) (q (q (q (q (w 0xe341b6855314bf 0x168c540851e97ab 0x1ea4113821903ca 0x60437b86db17aa) (w 0x14942bd8a3d02fe 0x1e8c38985b10b5e 0x202435885b30bfa 0x13ca540c6c50ce6)) (q (w 0x13ce26584cf05d2 0x19ec2798a010955 0x9d458185c10bde 0x1afc1138221043a) (w 0x142c3628673037e 0x8fc5c489768cf7 0x22f2500c5b30c0e 0x9d40f581e700de))) (q (q (w 0x16cc2fe821904ee 0x19ec14d81bf1402 0x1e843bf8a810f1a 0x1e940df85950e8e) (w 0x13342708b7e8cf7 0x16d4037801d0f1a 0x2c0c01f87a90db6 0xa4410d8227044a)) (q (w 0x1e9c0f6821902be 0x17243398a010cf6 0x6fc2d986c50bfa 0x1d1c3d0877f0f4a) (w 0x86c113895a8cf7 0x168a500c6bf117b 0x16bc2bd87fb14a2 0x5fc37b87a30e26)))) (q (q (q (w 0x26da389c1810db6 0x169c5288535071e 0x131c3d187a91116 0x126c22f83149117) (w 0x13c4206863905d2 0x14c429785a70b82 0xde42a7854d09c2 0x1e8413b82751116)) (q (w 0x190426385950e8e 0x2024346883b10ae 0x1c4c3c688bd0a16 0x5fc37b88090d62) (w 0x131c50081810db6 0x9a410c44f18cf6 0x18e647d85b30bfa 0x2d040da85251699))) (q (q (w 0x89c58187a90bde 0x57c12086390436 0x13c43d381ed11f6 0x16cc4b785c90cfe) (w 0x19ec26387470f42 0xa643b5802110e6 0x22841a882b689e3 0x2efc4e946398aae)) (q (w 0x4543d180710f1a 0x2eda33dc11f0f3e 0x1dae2dd87138236 0x9b2061c0c30191) (w 0x6e445d40c9842e 0x6e60f381eb037a 0x23ea3c6c41f0935 0x1134291487383da)))))))) (q (q (q (q (q (q (q (w 0x1ac03385bc889b 0x22f60f382189117 0x18e247dcb710e55 0x222c0d0463987c6) (w 0x117c08f89bc9403 0x2a0614b84f0937b 0x274a5c4c2970e55 0x23b45dbc523009e)) (q (w 0x8745d74bbf8646 0xdac5398506975f 0x1b6c5c9838d05c6 0x89c1128b050f52) (w 0x1e8c3d0877f0d7e 0x2eb422f879f0e8e 0xdaa5eac7ad0042 0x1ea436d838d1786))) (q (q (w 0x117c3cf8227044a 0xa045ea86bf1746 0x1cac0b98021175a 0x2e4c5824ba38f5a) (w 0x1cac5d18bd09787 0x20425d1c4f1052e 0x17045cb841f1736 0x1a9c35885ad03fa)) (q (w 0x5cc5ad88090d7e 0x843a387a10efe 0x2bb45c487ab0f5a 0x1eb414282811746) (w 0x21b44de4aed89e2 0x1864305886d823e 0xc2c24549bd8c2e 0x1d241d9899c9747)))) (q (q (q (w 0x14d428084ff056e 0x1e8c2ab85590a6e 0x17b43298424933b 0x1ac4430848a884b) (w 0x14941b585b1060e 0x86c36d838d0aae 0x117c4de829d104a 0x2ee2329c1730042)) (q (w 0x1cac0b989bd8042 0xecc112885a9773 0xdc41c688d10db6 0x8427887a3133a) (w 0x6ec110821890b7 0x47408d899d8bfe 0x182c146829104a6 0x2aa22fbc1ed0bee))) (q (q (w 0x13fc15b8aa98b12 0x1b6c1c68b7f0eca 0x7d42fb8617104a 0x131c258898b0e92) (w 0x216c3d3867112b6 0x1504329879f1772 0x99c3d187a10efe 0x5cc2ad84f115da)) (q (w 0x82c28f45f78e56 0xdc4416465383fe 0x218433d8a73109a 0xa7430e88a30c2e) (w 0x18761918173044e 0x1ea433dc2270d7d 0x1cac0b980210bee 0x156429d8a448bef))))) (q (q (q (q (w 0xe3c5a3453b8aae 0x2f4229dc53b0f43 0xa322fbc72b0bee 0x95434487a383da) (w 0xcf41e986a1033e 0x182c43c85b10b5e 0x2ba430b861905d6 0x67e22f829d1372)) (q (w 0xa44146809506d1 0x13c414b85f68c33 0x20b64cd8a3c8bef 0x117c3cf8bb317a1) (w 0x1ac4112882d0db6 0x843d488090d7e 0x259236dc72b15da 0x1ac033809106fe))) (q (q (w 0x26e42458a23051e 0x177422f811f0ff2 0x215c30b88610c16 0x19e113829d0c3e) (w 0x142c033861d0f3d 0x1cac36d8bd10e8e 0x1164183814080cf 0x19fc41682910a26)) (q (w 0x16cc4b786b10b92 0x86c4ad84a71012 0x1eac57680211796 0x19ec3d381ed0bee) (w 0x2a04010872b00ce 0x19c0b98b8880cf 0x35c429406789e2 0xdfe01b810e8283)))) (q (q (q (w 0x169a245c371101d 0x144a2eec4fb0866 0x17de253896f0cfe 0x289230ec88b1609) (w 0xc2c479461f849a 0x1d1e17e810a8db7 0x1c72307c60f0aa9 0x9ec386479f8afa)) (q (w 0x20b622f87ba8f4f 0x2c14316833d0b61 0xa8c1fd484d84ea 0x117c2d74853853e) (w 0x14e629c851e90b7 0x16ea479c2bf11a9 0x81c5a0495b84ea 0x1843714965841e))) (q (q (w 0x1dcc27a8776944b 0x1b641bc86e2947b 0x1c43cd4a4594ea 0x2a06038879c94eb) (w 0x2722576c0610dcd 0x8cc2ac49c988be 0x1e625a3c38d0a02 0xf543784b8980e2)) (q (w 0x30437543d5918e 0x2d9a5dcc3f116e2 0xfcc2214b678022 0x1a442a74bd18cb2) (w 0x8c411987408d23 0x20ec5e885e497ab 0x11b440c4bd1928a 0x1b725ebc413081e)))))) (q (q (q (q (q (w 0x9ec36a4bd980ca 0xa741128bdb8dce 0x2f7e038873697bb 0x24024c1c2271305) (w 0x117c36e4be180e2 0x224e1f6889297c7 0x11a623684690c5d 0xa8c3c089490f09)) (q (w 0x110404b85b488db 0x1bc034835d088a 0x2f4608f8bd086bb 0x25da5f1c06117c5) (w 0x77c11a4be58472 0x2fa617289fe97cf 0x47c35f82150bd1 0x12f425c859a97d7))) (q (q (w 0x2a661188a9897db 0x11125f7c05f0101 0x25bc4078885066a 0x72c490433588ba) (w 0x4f2490c02f01c2 0x2a625f8c0090016 0x17c0a74a99871a 0xd5c58c827c97e7)) (q (w 0x11c405a814e97eb 0x2fe6059810897ef 0x2f463dd845f17a1 0x34a5fdc1ed0fb9) (w 0x2cc08640d38ba2 0x2ff617686a08ba3 0x70e58185f30385 0x54a2f9c0570101)))) (q (q (q (w 0x9044bb4bf597ea 0x1cc2dc85cc97ff 0x5e40c086ce9803 0x301625284ce9807) (w 0x1e32603c0d70c8d 0xe74221478d86ea 0x6fc541439d888a 0x302615f84ce9507)) (q (w 0x302e3cb85270f31 0x1e723d3c7a70e3d 0x1f3a606c76904f6 0x432607cb0704f6) (w 0x304e2188c11816a 0x305620983751021 0x305e120839f0ad1 0x206260cc1790d7d))) (q (q (w 0x306e3d7874b0f02 0x1d6c3e287871031 0x1c8e0ec87229033 0x53a60ec45f0f69) (w 0x1fa60fc295041a 0x30860828a5100b6 0x250e1b983751285 0x2d52611c39b0c49)) (q (w 0x2d561fc83f50126 0x30960ef81ff16cd 0x1cb2613c1bf1499 0x1b3a614c78f00e2) (w 0x1e62615c16b02e2 0x73454a4bdf97be 0x30be3a08bc4985b 0x1f7438f8b1f0f75))))) (q (q (q (q (w 0x1ec03b8356963f 0x1ee0f687d880ef 0x2ca66158b290da1 0x5da615c16b12b9) (w 0x1ac44854c318986 0x289651287369867 0x1baa61ac17f0e05 0x30ba61bc17302fe)) (q (w 0x1d32617c0131672 0x30e60098011001a 0x30ee0b7816b0dd1 0x30ec37581750e11) (w 0x30ee1bc881082eb 0x27f23d8c7b11871 0x1c4261ccaef040a 0x2f8c49e471188de))) (q (q (w 0x5c40be86ea97c7 0x1b440b786cc82e3 0x302c2d8416f82e2 0x54c1f580b682e3) (w 0xc8c476417d829a 0x30f649286a49817 0x29ea61fc3711155 0x2b342044a7b9856)) (q (w 0x310e1a584749883 0x574030811f0db9 0x3a4078819c82bb 0x311e0978450988b) (w 0x310616a87bf1881 0x26d44f48bb110d5 0x29dc56688230bf2 0x2a5426382d50f7e)))) (q (q (q (w 0x208e2638c408bf3 0x10225d8c4c109b1 0x345a54c4185aa 0xbcc21c4b4b8022) (w 0x1522624c4070816 0x202c4be88090b52 0x1bd22a4c37909c6 0x4b435245a986f2)) (q (w 0x313601581ce9897 0x1c52348c4e30d21 0x1ad2627c95d0ff2 0x77c26d4c518a4e) (w 0x6642914c53838e 0xc744e68a2098ab 0x105c3d44c578562 0x242c3db4c598e06))) (q (q (w 0x31762be880a98b7 0x2e0262fc0510b6d 0x31861dc81331132 0x1fc04282fd0071) (w 0x2c3e0f08b0e85fb 0x2472108c21106a9 0x99c5dc435581be 0xd862448360923b)) (q (w 0x30aa0a1c47f0285 0x120c4b44bb9890a 0x1a2625d868892d3 0x6e2299c4bb0a65) (w 0x121430241b98326 0xf60b5803c890b 0x14ea0b5c1931175 0x227c4cc453b8362))))))) (q (q (q (q (q (q (w 0x183e547860e8c0b 0x2ae21aec48906b9 0x11fc43648bb94e6 0x120e241878c90db) (w 0x14ea31cca8f0c71 0x11fc4e4453b8462 0x40e0818c2088ff 0xe723c6ca0918ad)) (q (w 0xab41ca439d8912 0x8161028b66872b 0x14b41cd823d09d1 0x2d3452e85650a56) (w 0x1b1c341857d094e 0x1cca244c6c50d3a 0x9345a1499996be 0x27262bc8453089e))) (q (q (w 0x1e7a107c20f15a5 0x1e7e2d885ad08de 0x248c41181db0bf1 0xee422741db94ee) (w 0x272444189a48bf3 0x7b44bc48238772 0x1d2420a87ce9393 0x1f8420a87a88e93)) (q (w 0x2dd45b6872c8f9f 0x2b4e0cc8ad29573 0x3a42bb83e51891 0x2d7e1de8a9b049a) (w 0x73a43ec0e910f9 0x52c0414b7583b2 0x89c10c414b810e 0x308614387028433)))) (q (q (q (w 0x11644a24c2b8cf6 0x315e14b8c369893 0x15f423f4c2b9856 0x31961f4857698c7) (w 0x319e5ab847d04de 0x31763998c5d0e71 0x1afa634c05306d5 0x31ae4a28b93160a)) (q (w 0x89c2a78b5b15ad 0x317256bc4950932 0x317633d8173052e 0x5cc636c2970e6d) (w 0x166c2738c6b18df 0x1d6c3c387d3169e 0x1a9c5f6828118ba 0x2b5c33d4c5d9012))) (q (q (w 0x2f0a56bc8090d1a 0x5cc14e8a91047a 0x2d3c3ef87370ace 0x2b5c3ad87870f8a) (w 0x3942038397052e 0x103420a841f00ce 0x185c358869b18ba 0x159e615880912de)) (q (w 0x2cec2a7838113b1 0x138c3f587ed1016 0x1b1433988090d1a 0x202e14b87328d37) (w 0x5cc40582850d35 0x2a3234dc2270cf6 0x1ec1948ad7825e 0x31ac30c866905c6))))) (q (q (q (q (w 0x1edc110821d1582 0x1afc14084590e36 0x156c4a2897112e6 0x1f1c3e287870eb6) (w 0x99c63785b30b92 0x202a34dc5670d36 0x89c24c81730d22 0x11fa405c69b0cf6)) (q (w 0x202c3db8ac18b2e 0x19c07284070772 0x159c34d840d082a 0xe2c1b345679856) (w 0x1a6e0c48b9e86cf 0x301a0a0c0e50281 0x198c2a740dd81ba 0x2bc0c481088cc7))) (q (q (w 0x105420380669017 0x5043774b3b881a 0x49c41c4b4f8142 0x29ec37548398262) (w 0x29f253dc0bb01ca 0x2ec07286eb0ff2 0x2ec2f2831294fb 0x301e0c4814c8627)) (q (w 0x30ae0bc81730e11 0x9740b38297173e 0x1ca262ec25104b6 0x5cc3994c6f82e6) (w 0x31ce0b9864698e3 0x31d62b3867b0fc1 0xe041e682531221 0x50c4a2833512ee)))) (q (q (q (w 0x118460c8119179e 0x296a488c83b0cb2 0x202435886bf08be 0x5cc14b873a94b7) (w 0x2a4a2b3c56718ea 0x2a4e1e382ad07b6 0xa042cd84e718d5 0x31d636287fd0afa)) (q (w 0x203a53ec0ef14f9 0x1b4c1b8838d17c6 0x2a4e54987448da7 0x2f8e0c8819312f1) (w 0x2024358845f1451 0x66c2434c7792e6 0x16da63cc19d034e 0x107c5e14c7b860e))) (q (q (w 0x31d435f828116b6 0x1d2c3d7878118fb 0x31fe63b87b90f66 0x2c14635863117d1) (w 0x251435f84670502 0x20ec32884151022 0x306c17284cc97d3 0x84c3a5878109d2)) (q (w 0x119c10e82210c32 0x19cc3d786bf0502 0xcec2d985c90d8a 0x156c13389451022) (w 0x2e4c2d74c1b8f66 0x1afc1408b050b2e 0x31ae20f88090d62 0x1d2c3d787811836)))))) (q (q (q (q (q (w 0x199260dcc7718fe 0x196c0c6861518ea 0x15f45094c778c6e 0xab415a85069903) (w 0xf164088371078a 0x1c1437986ed18f9 0x2fb407282870dfe 0x1b02283c8090d4e)) (q (w 0xeb4283892f0982 0x306c007831f078a 0xf1640883710ace 0x141e462819318e9) (w 0x1d4c14e82811785 0x141c3af8be88d83 0xfd414f82e50d82 0x185c408894500ce))) (q (q (w 0x1b1434e883b0ca2 0x2f0e40486a717da 0xf145e183bb18ed 0x11642298455072e) (w 0xf1660d843b128a 0x1b0415f85070f35 0xc8c1fa829f05ca 0x2fb42298455072e)) (q (w 0x1a9c328869d08b2 0x1b144a288110c2e 0x141e03388091076 0x11541dd832918ed) (w 0xf142838c4908a6 0x12dc63e43c59836 0x23142b18193054a 0x1e243af8c6a8a0f)))) (q (q (q (w 0x12dc36048c58f92 0x23142b18507054a 0x185c20f85971452 0x1b1434e88090d62) (w 0x114c22c8b5a883f 0x141e462841f072e 0x115c07283290ddd 0x19c43e84231676)) (q (w 0xf122b1c40d082a 0x73a1e2cc1b0a0e 0x23441b64507913a 0xbcc17b810e918b) (w 0x19c15f86c09453 0x1d0c5f446c1853e 0x6345f44bc3853e 0xb943608bc3064a))) (q (q (w 0x19445f683f5053e 0x251440886170d4e 0x105421d88091076 0xe5c1df83b900ce) (w 0xf142ad845308aa 0x11c44d24bc39836 0x158c0778a7b0962 0x171c03383b9080e)) (q (w 0x20ec20684150846 0x116460d83c5128a 0x86c14e43c59786 0x65c0cd82728ac7) (w 0x2f0e468836494f7 0x108c59d8a7d00cd 0x31d43dc4c49882a 0x25cc5f687810f66))))) (q (q (q (q (w 0x1b4a635c8090d4e 0xad41588a93052e 0x2a41e38a7d055a 0x10542118c4900ce) (w 0x2f8c41d85c718d6 0xad61e281150ace 0x17a40f689710e31 0x29f608a812f0da7)) (q (w 0x29f463b812d0da5 0xe5c20f46d3822a 0x108c08a83131676 0x29ea189c133082a) (w 0x19c43e8313169e 0x1b4c20684150846 0x17fa15ac3c5056a 0x141c139431383ee))) (q (q (w 0x1e7a20fc81106e2 0x7dc12982850a66 0xcec2f486bf12ee 0x20244a288110d62) (w 0x31dc096850b17c6 0x141e25988db022a 0x21f459d81990899 0x10542118067169e)) (q (w 0x31fc46d8507081a 0xf142b38541056a 0x28a417042b58966 0x29c054857885c3) (w 0x18dc30a8be88847 0x10ec08a8a7d17c6 0x156c60d8067082a 0x208a226c3c5056a)))) (q (q (q (w 0x1fdc14b819b025e 0x12c460d8423089a 0x289a226c3c5056a 0x2fb42278c150d82) (w 0x193c31084590e22 0x1b142d989450ffa 0x141e56f8067082a 0x141c1dc8c67089d)) (q (w 0x236c28f84bf0a6a 0x31e4028804f025e 0xad42268567078a 0x2cec20f42b59836) (w 0xad405380a10152 0x1b3215ac3c50ace 0x11fa1e2c18102fe 0x5cc3968739117e))) (q (q (w 0x26fa20fc2b5052e 0x21cc29685e9012a 0x20243538bed03da 0x70410e88bc889b) (w 0xafc2418b550d12 0x113439a8adf0e52 0x16c42c28583067a 0x197449e849b08fe)) (q (w 0x1b1432788090d62 0x105401d85b30bfa 0x5cc39087270e5a 0x156c2a0826700ce) (w 0x11366388c3701fe 0xc1c1cb8aff0e89 0x141e22f89610886 0x267235fc38d1325)))))))))) (q (q (q (q (w 0x1b060f688730a5a 0x7041618c050a31 0x120c220894d060e 0x1afc3a28729072e) (w 0x160c29286c10e6a 0x11fc2d881210b0a 0x19742ad893d0a0e 0x1b1433988090d62)) (q (w 0x25bc44285b30bfa 0x1c9c397872d0076 0x113407281730e42 0x30dc2b3826718e6) (w 0xa5c0e0cc711036 0x48c22342c3856a 0xe341b28007060e 0x1c8406887290ba6))) (q (q (w 0xb1415f81730e5a 0xfd41fb829f0572 0xe5c1de8067082a 0x93406b80af015a) (w 0x193c44282c30116 0x31c407f86c512de 0xa5c61b881b1856 0x107c15a856704ce)) (q (w 0x7060e082b48587 0x26c1398b750211 0x30dc0e080a70142 0x59c20f82c3052e) (w 0x5e4345409b856a 0x200c18f8a8c8383 0xc941b242c3885a 0xae415f8729071a)))) (q (q (w 0xfe400c8b54883f 0x1c9c01d8415083e 0x9ca01dc1730e42 0x3941618a65039e) (w 0x1b14327803b00ce 0x31cc62e81730e62 0x206c0b3856704ce 0x31c461b80ff1856)) (w 0xee15a809b052e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(16,95),(29,5030636814204615218998740694016094),(30,3689646079807389425693),(35,1040418382992457758),(51,1753174),(59,71334740848004539675189385),(61,131957099724843),(70,2292159898610926742703633380810786),(77,74961887300266248299815006),(92,1121528813870399654),(97,117570471175457090184601610),(100,1396146124410413078),(105,118477903405421912725274630),(110,6752197464743073595422),(117,8523422700980582056135),(123,963870386419859607),(125,1540278906819895321),(129,616563056342517056409858875531),(155,119857371906203),(156,8892398125847945208020),(160,6752197464743073595478),(161,190221619183645),(165,7674696811760307019912),(174,86446239531432148891590678),(175,172627016982570),(181,247607957162471252242194317318),(183,86871620321313),(184,14020606488586513776718),(186,86871888822305),(187,129758144512172),(190,465519862336850895076083253388),(198,80273610948643),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,297140067946871365413154193440),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194621209362531),(220,3689646082557309444135),(221,255045873673483131460744527882),(224,702641815480746017),(225,2069053383902744706177133699153926),(230,100066833784966),(231,126455112851590),(232,1247046469598402444110914919839952431605977935049799202810015844524104),(237,74962330121229603585056975),(241,8560081976655523029137),(249,11544125578),(253,3166841946426044148032764345796133203772416026),(258,1067478468093370536),(263,8855504637700055998634),(264,16108069005),(268,166033839439910),(277,15089945614031377539106),(278,1022601344229814078840305811543),(290,11289920813158069854226),(295,100067639189650),(296,133052988022930),(299,6715331001493094449206),(318,981896329801457810),(324,74957828277907669257617432),(340,14794739153262386675778),(346,74961887142613322434330656),(355,6937391252185562137352696987500616),(361,1044953871409938462),(368,69521130730605173787492486),(381,16711819465),(382,53198934889711963091337350),(383,1094503917571219657),(386,17614299378252118969355661541422415882),(390,2028466291749516073564784185065478),(392,12175256455500821782538),(393,2312442299146564760276648040136722),(394,6775141880085588885621298107613254),(410,423388397919535130),(411,12322848430735546228806),(415,416),(426,968361341193633816),(430,963221926042033300959302008866),(432,12322906976431257542726),(435,932356187030601873),(436,34458075451054093767082002),(446,4243233078744483151910),(447,7969898747490334834833),(452,1121528814205788361),(458,117112015798416),(462,57491443542417847953778846112267059206),(466,4243215057748501389391),(467,916177787583101432530488442964),(468,34458149440711615975153682),(469,12470512453668838203410),(472,972895731307430035),(482,10201727009),(490,16644489368),(492,409626),(503,73752592532275843088703636),(512,616568195199875894981376540872),(520,9187577560622870315189),(524,511804786775567017320404041085301027045410),(527,4888602979975179625347900439584798),(529,133605830647955),(530,2434136767347830231678982132613144),(564,15052993575241854238749),(566,1053962165746786371),(572,14832844956),(573,113812742299787),(575,950363),(576,12618090910408166268998),(577,1585333595462557769),(578,3394561215127013769238),(579,1117026313418735794),(580,2454456320593527713630098138087458),(581,114905274089504),(582,8043496572600890507354),(583,12618090908207934595091),(584,66196621669722373959630960),(585,118211393175753),(593,98416425255046),(596,194620672491619),(597,194621209395299),(598,16242262243),(600,15705358563),(601,16242229475),(602,136355885326525),(610,10551929453568162258970),(619,124807925784691),(626,1657386792527913033),(628,2454431560583041301546289728946210),(631,931039717331005828323848421448),(632,14362787926),(633,891425031574052344718489354278),(638,136350045495326),(641,1085494518957547689),(642,1080992019110232232),(644,1117024664621220008),(651,136351656951838),(656,1062978719843696715),(665,277331515939561726010775109666),(668,1058458625931321514),(669,1121528812594897041),(670,972895730300936330),(671,131957301805228),(676,4464621029226762141775),(687,1711431086494081075),(689,21476286496),(691,9150666050926625734750),(695,16443400371),(707,13724918087124272185396),(712,134706416484532),(713,136355885252788),(724,927825093705998360),(725,423388948615217181),(730,14351864145614343323654),(731,1035945575932575878),(732,14499438098204019736582),(733,14315123789751604543522),(734,14942159955973048975366),(735,15089733908562725388294),(736,15089887040847405711394),(737,3449143),(738,508965587133923345),(739,3514655),(740,3547451),(741,3984920108869878431818),(743,3318031),(744,7969808679346547925142),(746,3318039),(747,3186971),(748,3318043),(749,3514653),(750,136904701452441),(752,2810143),(753,136905573982361),(754,423355959239458838),(755,14499591230488700059682),(756,6308577306),(757,14794739135668052885538),(758,14499591248083033849922),(759,3187043),(760,990912324880752787),(761,7674566196924947456136),(763,4243233078744483184682),(764,1094495670428688586),(765,3481903),(766,3547439),(767,282280554095039643588122443794),(769,36272091640008663909163026),(770,9187568551774012211367),(771,3547447),(772,927821796849270862),(773,3383611),(774,3416379),(775,1121528813937098924),(777,136904768684149),(778,80273610948675),(780,94904883147786848496336936),(781,3088705),(782,30225580694797579968569362),(783,1094498968963309715),(784,3547457),(785,118761685926023),(786,2028448957264014187361744988487686),(787,3187015),(788,136353804386393),(789,3318091),(790,14942313105852063088706),(791,15052993570294320398402),(792,3318099),(793,3187019),(794,8597218685024632193230),(795,80273610948709),(796,1085489020795486384),(797,133605831139541),(799,3481935),(800,3514703),(801,3187027),(803,711649014735487006),(804,12507189738243388162054),(805,1058472916629209118),(806,3121495),(807,3449175),(808,3514711),(809,129206173704365),(810,1630365194696540234),(811,2842911),(812,3514715),(813,1035908187906162790),(816,36574286156393677350109216),(817,34155991750267354625736736),(818,1089951383434608754),(820,1080944184179867760),(823,8412701700842472407194),(824,1121528814071316649),(825,3449191),(826,3481959),(829,7584071712),(830,3383659),(831,3416427),(832,1094498968359321746),(833,3481963),(835,1085494518957547718),(836,277331515939597768003812868140),(839,508965587939622960),(840,4464621029226762076208),(841,1090000867430719627),(842,3246987288378746650656),(844,208914994782253),(845,56825306493165181198278795),(846,3449203),(848,297140974714950986839901093940),(850,1116972981198831736),(852,193519952723999),(853,127008023109834),(854,1053922586415644778),(855,71637378225854510466957447),(857,3121246),(858,63778922938460),(860,127557711364185),(863,1085496716705276043),(865,27649802348),(866,3440734),(867,3473502),(868,136905506881717),(869,297137346941367964621597106216),(877,1630362445917413455),(887,684627416971264024),(901,65894353330339971014918343),(905,14351864145615215878150),(913,15436406921),(927,819735405792378934),(928,1026919683100868776),(930,8486470663288824971398),(931,65289705903524282327285908),(932,9150548929847785488473),(934,981864992377716826),(935,69521315270132641979064454),(936,108208048433055081740124230),(938,121509995208909),(940,9003105606939157643476),(942,508965588073840688),(944,172626681258013),(946,120410483581133),(949,2028404384168011861222356397809670),(966,8929282601847367581901),(976,1085492868750647441),(977,21073059890),(979,136351656935452),(984,981883686357368922),(991,125908511481958),(999,1117024663345430617),(1010,1094495120471548102),(1011,1504246261309063238),(1012,1914091969341636678),(1013,196819561537603),(1014,196819561537571),(1015,125359158403281),(1016,13893189833),(1017,126453501706271),(1018,1878064273109434418),(1019,1094498968963571890),(1020,1288079523354763286),(1021,129206509478033),(1022,3449209),(1023,1094503917638443206),(1024,128106997817542),(1025,1026940026482163865),(1026,1094498968963571893),(1027,26599578125296231761788953),(1028,3383390),(1029,5792966772361025167496),(1030,50033148035103),(1031,51683221176352),(1032,51682952740896),(1033,8966135553749580955794),(1034,1080950781651853342),(1035,16309330098),(1036,594245071879327059109264850984),(1037,10604380193),(1038,1058466873409683663),(1039,13893189703),(1040,968389932254576791),(1042,21475098641),(1043,1026940026280878283),(1044,1026940026280861894),(1045,113813212455110),(1046,136354072559709),(1047,1026937277300465809),(1048,8412670174545636294795),(1049,3547423),(1050,129758144512043),(1051,1360143716006101034),(1052,8855153312943353757789),(1053,3506270),(1054,13960339527),(1055,8412683683694915035271),(1056,1049465171377447046),(1057,120410416398475),(1058,1026938926433296519),(1059,13577348635933522133040),(1060,124523824041331083014701088),(1061,118211527385238),(1062,63140358268550226789391943284245798946),(1063,136904768675993),(1064,486440442171490333),(1065,1540282755446235158),(1066,129206643695786),(1067,3514721),(1068,423388948413677600),(1069,25502318683),(1070,3121473),(1071,7969808679346547925128),(1072,3383643),(1073,2892123),(1074,3468402267055859253274),(1075,2580767),(1076,716156463526002742),(1077,1040449725382910154),(1078,1878173684247257119),(1079,7896026205551691227270),(1080,1121528814205796553),(1081,7181418546),(1082,1117010367546597430),(1083,2892119),(1084,3416445),(1085,14315123807345938333762),(1086,986407080079843475),(1087,8043748777478558138458),(1088,1094504467595583658),(1089,133605831188693),(1090,3416411),(1091,127008023118031),(1092,118211460325577),(1093,1823994135250722834),(1094,990912328639307915),(1095,8633787858466026315806),(1096,1040455772025569414),(1097,134702188167317),(1098,1040456872678252694),(1099,119856968712247),(1100,16309330130),(1101,118211795427475),(1102,132505111175335),(1103,2040037),(1104,132505715417264),(1105,3481969),(1106,133605831123122),(1107,131957301846188),(1108,129207314800711),(1109,127007553347719),(1110,21073059866),(1111,120410080493651),(1112,119861331779735),(1113,118211460325511),(1114,24361402460),(1115,8523413693780991590534),(1116,130307833036972),(1117,108207753172555520635887714),(1118,166029477388326),(1119,1116979576859156510),(1120,136355146186807),(1121,114363102060679),(1122,1085492868750631110),(1123,16644243511),(1124,1089992620221554834),(1125,963870386017198219),(1126,819735405792378905),(1127,9187577560622870315190),(1128,1085492868750647503),(1129,132505044328583),(1130,1612345298024710199),(1131,129207784546474),(1132,129206509420683),(1133,129207784136843),(1134,129207314800838),(1135,134706416558269),(1136,13825720464),(1137,119856968712225),(1138,720663362091008139),(1139,7969714102104837243027),(1140,968391031765778567),(1141,1666395090623021111),(1142,129207784521866),(1143,59380809154586),(1144,172631043530778),(1145,13208332681419566997559),(1146,1103514963975757970),(1147,7674773372954039386248),(1148,12618090910408166268950),(1149,7896026205551489368087),(1150,132506722107441),(1151,193519885656144),(1152,810742502202261534),(1153,213862662881379),(1154,282280555275775397087943393298),(1155,1058466323049865370),(1156,16107307057),(1157,208914793455708),(1158,1085496168627437740),(1159,1094495120404332698),(1160,279804675492384057566221828125),(1161,1026942225639637192),(1162,8412710711340798976150),(1163,8412701704141543784598),(1164,74962293209726508034818248),(1165,968389382498336903),(1166,711652309847171095),(1167,68916926151810173283926151),(1168,8523328107792261324935),(1169,1040455773166624934),(1170,114363102093451),(1171,8523413693231168536710),(1172,1058466323049431179),(1173,1914089222441615402),(1174,27649736796),(1175,1085496168627699916),(1176,1094495120471548054),(1177,9187573055923462799573),(1178,1094498968963555482),(1179,1058466322915647686),(1180,1094503917571063974),(1181,100065222246431),(1182,119857371389982),(1183,120410617782426),(1184,10551929440923711389721),(1185,2028466291749516082574179912728582),(1186,51683221241888),(1187,423388948615282714),(1188,481935743771099215),(1189,6107578442),(1190,2028466290842674116885172300431366),(1191,127007620407462),(1192,1099011915513651410),(1193,8634067138824709456076),(1194,7674741838960152158348),(1195,1121528813870252208),(1196,132505110650929),(1197,14315123791400871985186),(1198,10551960966121103007766),(1199,1040449725517127830),(1201,13960339531),(1202,1121528813870096557),(1203,1085494518957400233),(1204,1585333594590093344),(1205,126455716831366),(1206,1873549128207368224),(1207,3407966),(1208,51682952347677),(1209,6107627552),(1210,8892398124196998905888),(1212,51680402292762),(1213,51683221241881),(1214,62128581705807),(1215,1950088878576943126),(1216,8486475169637500305608),(1217,202317723697231),(1218,423386749323591750),(1219,136904701575337),(1220,1121523315976364201),(1221,1121529913046130869),(1222,8560329705974331457736),(1223,1040455772629557383),(1224,1121530463808970968),(1225,129206576603275),(1226,129758143275051),(1227,7674566194725924208775),(1228,8486430102296889712670),(1229,25503375452),(1231,3506207),(1232,1058466873409683661),(1233,12322934004626561294410),(1234,1117026313418997970),(1235,262473514573395310948597170186),(1236,132506923425997),(1237,8892389114798990287048),(1238,136905573965977),(1239,1612416766616289350),(1240,8707921672962785788108),(1241,279807395206457740615961870370),(1242,1040450275608510671),(1243,1121528814205984976),(1244,50033148166176),(1245,133597307232307),(1246,1450016),(1247,299615947582513081169580752914),(1248,17780452892580513814275791073520713762),(1249,75264524655623515829674192),(1250,9187564043217454989344),(1251,1040449725516931207),(1252,58830180728858),(1253,34156102430733996644778063),(1254,1080993118353596618),(1255,1094495120404078731),(1256,8855495625552529318092),(1257,1026941125456904346),(1258,9187568539678377894089),(1259,2434166482744992868098160277864488),(1260,299616854756740847033538379810),(1261,1657386792460812367),(1262,16711876725),(1263,423388948413677597),(1264,1932095923363184720),(1265,972895731106177177),(1266,87971601760283),(1267,8929206035155875692742),(1268,8929264583050610270409),(1269,1094503917638443174),(1270,972895730301067417),(1271,1040450275608436886),(1272,8966203116541158547657),(1273,132506990485703),(1274,8412683683694915084441),(1275,74962366992199753001500882),(1276,968361891486449817),(1277,968361341596418201),(1278,1094504467595583690),(1279,6937420966373282454330931436748870),(1280,247607957051759260403119677458),(1281,1058466873409249419),(1282,990912328638914717),(1283,134156727894099),(1284,1085496717980950733),(1285,968389381894381703),(1286,7674768884197953249416),(1287,136904768463029),(1288,1715923141249400864),(1289,522469239996219424),(1290,8966104026352293486731),(1291,127008761258150),(1292,136355885252797),(1293,73450951463264434129682638),(1294,1040450275608019079),(1295,63475173277808086433841299),(1296,8929215044004330766538),(1297,1585329197416046624),(1298,131951999713392),(1301,940871004032346922659332243490),(1302,1085496168560664777),(1303,2434178864865468816020628893401122),(1304,1026942225773822109),(1305,972895730300870791),(1306,120406858768467),(1307,1896045683048497174),(1308,1044962122311057576),(1309,16711065689),(1310,9187527987483609186358),(1311,1085496718383489169),(1312,8855256877040266960950),(1313,1085496717980852429),(1314,131955220938833),(1315,1121521666105204940),(1316,1058470171004977307),(1317,1121523315976560841),(1318,13208386729564038815782),(1319,8560329705974532849870),(1320,1121521666105114777),(1321,136905372786904),(1322,136905372664009),(1323,208923921154140),(1324,990912328638898323),(1325,62128715948064),(1326,522480785271013458),(1327,1612416773058781222),(1328,1058471271456170138),(1329,136905372663977),(1330,7969754636150751019153),(1331,97318256050320),(1332,995415378779332754),(1333,130306826453197),(1334,129206173646957),(1335,6494033124652764766344),(1336,8523422702080295076047),(1337,129207314809039),(1338,133054732320799),(1339,1044962122311327951),(1340,1058466323519676623),(1343,8929215044004330725581),(1344,136353267253279),(1345,13208337187767973437495),(1346,113812741775442),(1347,1103507267192979656),(1348,981899631557959818),(1349,1103511116020621519),(1350,8412701696994047139994),(1351,16175112368),(1352,208915330392156),(1354,9150666051479267508390),(1355,1026942225639629000),(1356,8892262983769364078737),(1357,1094493471136735379),(1358,1121529913046376658),(1359,1085496168627699915),(1360,130306088231117),(1361,1058460275534569670),(1362,75264524655621865488376012),(1363,1094493471136465043),(1364,1121529913046425813),(1365,136354006221005),(1366,132505581248713),(1367,103916064104594),(1368,1026942225236975816),(1369,132505849684173),(1370,1666430276136091730),(1371,133605830336563),(1372,119857371906075),(1373,127007486197895),(1374,990912328840200339),(1375,1630361895557480459),(1376,8120918105),(1377,1044962121035997319),(1378,1089990971155439762),(1379,1058472920455176331),(1380,1044962120431968425),(1381,1040449725315375251),(1382,74962256293719262833090758),(1383,129207314800841),(1384,1067478470241165512),(1385,72544220164500477556375686),(1386,720663362091008147),(1387,8412701696994047139979),(1388,409642),(1389,72846340947973834312122568),(1390,134706416525492),(1391,1058472370632253579),(1392,66498926925102680015872140),(1393,614091710584585833374241325254),(1394,116009685147786),(1395,972895730904776839),(1396,50033685037088),(1397,9150404803113427607606),(1398,136349106503711),(1399,1094503917571096746),(1400,70730204169238078947467402),(1401,73450730012249808406995078),(1402,1026940026213753030),(1403,1878064824006098994),(1404,1026938926433222791),(1405,13355924648408021327914),(1406,113261911916575),(1407,132505044336785),(1408,25502122037),(1409,1747451634491203618),(1410,1819509228529131554),(1411,819754099772031030),(1412,133605831155925),(1413,1094503917571219669),(1414,981904030141407378),(1415,128103306305670),(1416,8892393620048891740359),(1417,188572150399007),(1418,120960977551507),(1419,28413151371729298268962848),(1420,8117414157133615882380),(1421,100065222451254),(1422,601709892008019875145216278732),(1423,11585672299654677758072),(1424,62871780391747587306209334),(1425,8523422699330979070151),(1426,968388282987135111),(1427,51680268075046),(1428,86871888756769),(1429,14631010397),(1430,1089984367642452046),(1431,8486321992267675230262),(1432,1053929181807484958),(1433,8154447287659701821638),(1434,48384350765126),(1435,990912328102027403),(1436,124806650757288),(1438,8892141388778314014750),(1439,65289410570967669760229521),(1440,1121528814205984944),(1441,914317596245057682),(1442,1896078671618916402),(1443,1121528812259319953),(1444,4908912642396202648349303235002568),(1445,1026919682631073959),(1446,199018853261410),(1448,1116992770998689846),(1449,1094495120471548039),(1451,8412710711340798935190),(1452,7932924197298468274200),(1453,66528171769948),(1454,8965919312239735300122),(1455,9150679553479170785427),(1456,1121531013631901876),(1457,136905439903924),(1458,1053941280395296874),(1459,1026919682631098536),(1460,927840490828922958),(1461,1035941176207327271),(1462,119857236664347),(1463,9187564043226314096808),(1464,963870386016215063),(1465,128655074705451),(1467,1630414672786972714),(1468,463922442357047338),(1469,1117019163639873575),(1470,133051511095313),(1471,1085495067438088337),(1472,8966144560948835467414),(1473,7969961829223145488518),(1474,21475762208),(1475,1396146123604934675),(1476,131955220676639),(1477,199019188805730),(1478,100067639189643),(1479,8855373998671816433804),(1480,1067467472507240593),(1481,1824012830908153922),(1482,129207314800721),(1483,1837523629790265410),(1484,1080993118353195051),(1485,13872496542762075299913),(1486,91284746525816695933976616),(1487,56825417187140972093513867),(1488,50180425894264476946820392258879422498),(1489,12765628834750780792863),(1490,1914089222441812010),(1491,1058466873409659027),(1492,299615645683257204522665443362),(1493,8892357580805170102407),(1494,66526762467360),(1495,2454419178462380841124545071169568),(1496,127008962789574),(1497,1085496717511090321),(1498,120410483581067),(1499,71032804635591001771688075),(1500,157232243384342),(1501,136905574195431),(1502,1400882),(1503,1058471271926030543),(1504,1085496717511073962),(1505,8892357580805170086086),(1506,8966135553199758000274),(1507,1067482319001608397),(1508,432),(1509,393248),(1510,176479334227994),(1511,423388398120861725),(1512,74961444137006784365985823),(1513,14351864150563219456006),(1514,8892357563211104788625),(1515,16617236431784211581225751566692401181),(1516,119856431841359),(1517,136351656837136),(1518,1441288232415395872),(1519,131955221053552),(1520,810742502202261583),(1522,12013256730),(1523,128104984314000),(1525,51683153674271),(1526,206716307021912),(1527,7674768860558251925640),(1528,119857371897991),(1529,66498483964537087903039633),(1530,39216688545572550453213172169052496012),(1531,66196547657538609962229900),(1532,6678442016945168629896),(1533,136355146301483),(1534,2434178864865653283477311055216692),(1535,63228227280922),(1536,193138594659056679163395129350),(1537,10470162465),(1539,56825306493165181198278796),(1540,13208332681419566997542),(1541,1058470171944542346),(1542,136353267761230),(1543,1116992775227015336),(1544,7969952794534623781014),(1545,9187437903399454187670),(1547,13651108582384393183287),(1548,6308626461),(1550,128657491050589),(1551,66497893758800371213615252),(1552,131951596871792),(1553,156546505898354161178027518096747805097990),(1554,1049464069583937707),(1555,13208386729564038815799),(1556,119860593147994),(1557,10604478497),(1558,74962256293718160368271494),(1559,73450656238788712510881960),(1560,129207986045100),(1561,226506979500124),(1562,131951596797985),(1563,10604445729),(1564,1094503917571096749),(1565,508958440845598752),(1566,74961075593972016821092472),(1567,127007485648977),(1568,1040450275608486038),(1569,121510666338513),(1570,1022435325195247754),(1571,8117553796212875042955),(1573,74961481197161656525832312),(1574,126457193234599),(1575,86446239585475344420036630),(1576,522479686363365468),(1577,1040455771018895529),(1578,8670987639219748421766),(1579,12282167329),(1580,1080981568514555993),(1581,14020606479783776976986),(1583,8486466158036507517062),(1584,8966104026349407748235),(1585,8121114715),(1586,1094496219781808306),(1588,114363102224523),(1590,131953677172766),(1591,113260301500449),(1592,126454441230369),(1593,711649014735487009),(1596,1117026308049682566),(1597,1035945575932018763),(1600,4464630031478080340000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400002,get4 s2400002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149434481f502ed 0x16b439a846708d6 0x166c273848916b6 0x1c843938541117e) (w 0x105440486b10d4e 0x1d1418b84508587 0xeec43e880308b2 0x1ce4161806716b6)) (q (w 0xec06b81730e62 0x31c461b85670966 0xee15a809b052e 0x115c19484b11349) (w 0x5cc20f89848587 0xe5c1dc8067082a 0x59c02b8bf70586 0x31c4615881b186e))) (q (q (w 0x93406b8a1e8587 0xec1618c73077e 0xa5c6158c370ace 0x31ca01dc2b50136) (w 0xec161c12f025a 0xad404d82971856 0x26e44184748077 0x308a15ac1730e61)) (q (w 0x2fac3dd441f8746 0xec14b873b02e6 0x12261c68bb4889b 0x159c03086e71502) (w 0xec35282970e76 0x18344364507889a 0x2fec63d85f68b67 0x1a2e3f187d70fba)))) (q (q (q (w 0x1a2c07483bb0921 0x12cc00785411816 0xa5c39d85671502 0x1136226803b0a0e) (w 0x12460b98bd10f59 0x2d7c2bb80b10b25 0x3a454d80ad07ce 0x11341268491077a)) (q (w 0xec14b873b0a0e 0x12460748b808163 0x115c25883231501 0x93405883bf0af2) (w 0xec14b873b089a 0x8e43d140b18a0e 0x23b416c84b2889b 0x141e004832311ba))) (q (q (w 0x164e28f865303e5 0x2c47483c71235 0x12fc0d88c308d17 0x248c2b882728d83) (w 0x9341de85788ae3 0x1c4618f844e8da7 0xa723cfc1311579 0x130c2a947ad90ba)) (q (w 0x3a43a748238982 0x21b617a82de8e9f 0x254a43ecbb11599 0xca422747118e22) (w 0x2b1c256496192a6 0x23ee48e88fa92ef 0x254a200c4010b45 0x2a9a48ec2b10766))))) (q (q (q (q (w 0x694569495381ce 0x12c4455819c930b 0x26160ce8984933b 0x28ca075c0eb0fc9) (w 0x22b43ba4a2785ae 0x28ce27a8a4e9453 0x19c2527c8231549 0x2dbc27a84db03ae)) (q (w 0x29ee197836e8ce3 0x1a0253ec2f10809 0x5aa549c981095e 0x1c02553c1eb03ce) (w 0x316c3da4abd83da 0x1ca44a48734958f 0x47c2214acd8e5a 0x2b4e3fc86570042))) (q (q (w 0x1b6259dc3951885 0x242c3714b4f8302 0x60436e4b558302 0x2dd60c086e096bf) (w 0x1cd25d8c1730e59 0x4644324bb582e6 0x202461948658042 0x5fc3804bd18042)) (q (w 0xf442968a2e97c7 0x16c40e9875b0f8a 0x2ba4580890b10b6 0x1974430830b0882) (w 0x8424e865f10f2 0xde44f086ba945f 0x278601087b7158e 0x2fa63c78c6f15d1)))) (q (q (q (w 0x1cda602c0211289 0x2d725d1c7b71746 0x4645aec02117ca 0xa1c112819e97cb) (w 0x60c0c286f50db2 0x22e20cfc77d0f22 0x302e2ab83511722 0x86c11286d90916)) (q (w 0x11e43c7819f1796 0x8422c855b0a82 0xaac1568474833f 0x8c42e88b688917) (w 0xd2c06f8c0b0466 0x1bd44f183dd08ea 0x67c0b38b4f02fe 0x86c3d6419f88f2))) (q (q (w 0xd442bd85570b5e 0x101c1ee84750b46 0x116414b816107aa 0x11e40c28b3b0306) (w 0x149445a86da8f5b 0x86c11285570dc2 0x116459d8bd91796 0x144c4dd8440916b)) (q (w 0x182c18581ed0f46 0x2186010867d10c2 0x58c127825b173d 0x220c2038577033a) (w 0x247c1ee83eb07d2 0x2a3c605834b08ea 0xa5c4a9848b08f2 0x67c45a89bd123f)))))) (q (q (q (q (q (w 0x6045ed47ad8f5a 0x16bc2bd85a3116b 0x11645ba88610d62 0x303c06f85d09377) (w 0x16bc2bd85a307aa 0x8c42e8c8090d62 0x26ec48f8b3b8466 0x67c23c8459052e)) (q (w 0x67e01087ad02ce 0xd4c04280211675 0xa5c1ee84750696 0x67c4718b5f13c6) (w 0x11e422c87ad02ce 0x1eb62c58990833f 0x2f9a48fc3971291 0x147c2ab855303fe))) (q (q (w 0xf74558847506a2 0x2a4a0ffc8230916 0x26f42ab49bb92a6 0x11d41a583511527) (w 0xa5c4dd83dd1563 0x174259dc19f0916 0x7fc2ab86530466 0x11d41a58351068a)) (q (w 0x116414b89bb07ba 0x59c0cf848b08f2 0x155a0cfc0211676 0x47c5ae41ff8ac6) (w 0x12c44418ab08ba3 0x2f2c1108bae9377 0x1c9c39087290e76 0x2fac558c0210e5e)))) (q (q (q (w 0x208c4e18b3b8042 0x11d44998b3a969f 0x26ec0cf8b4f0696 0x2cee0108bac9377) (w 0x26ee0cf89bb1851 0x14ae241852b1209 0xa64072891f080d 0x31bc22c8735186e)) (q (w 0x26ec0b9819f1376 0x24160cf89bb1762 0x286c25783510135 0xdd458086a08137) (w 0x203c43c83d306e6 0x844b7847f12e6 0x140429b8900923f 0x247a480c5590aae))) (q (q (w 0x1c9c3948ab10b2a 0x11642e8855b08b2 0x165c24d49bb833e 0x16c4292891906e2) (w 0x20ec23f887910ae 0x1cc422c873b12de 0x1b2459e45978042 0x11d41a589008e63)) (q (w 0x1cc44c083dd0d92 0x241404d848b0b2e 0x17440cf89bb1036 0x21e452b459788b2) (w 0x2cec3dd802112de 0x67c22c85971762 0x160c29585b0833f 0x11fc43c88570242))))) (q (q (q (q (w 0x25bc41d8acd16ba 0x8439a872f0ab6 0x160e01089c88a57 0x1c622cbc5010f61) (w 0x1da22e8c71b17a2 0x844e54731852e 0xa3c55b85ae8f63 0x24163598ac69203)) (q (w 0x29144078b5516e9 0x26ee010896f10f2 0x149c1cb89e31869 0x120c51549c99292) (w 0x12ec3ab87d90fba 0x278c61049cb8b62 0x149c1cb87370fc2 0x11b42d889cb1292))) (q (q (w 0x21e442b811f02e2 0x844b7883b16ba 0x67c22c890508b2 0x2f445d149058042) (w 0x2ac60c181649397 0x2ade39b89fb1841 0x2762182c7430609 0x27663a984838906)) (q (w 0x276427187ed0905 0xe5c22082a1060a 0x161425d81231302 0xa14010852f0a62) (w 0x16bc08a811f156e 0x21e44428b5d0b62 0x19cc41d885712de 0x1c1a182c0210d8a)))) (q (q (q (w 0x5fc08a873b13f2 0x296c5ae85b302ce 0xc143f0802112de 0x116423c848b0136) (w 0xc16482850b033e 0x1ecc31582bd0629 0x14c42c28a1b0342 0x16bc15383770a4a)) (q (w 0x19041428a2b0b62 0x11644b7883b10f2 0x1d2c3d787810a16 0x1edc01082a78f1e) (w 0xa9c48242bd8f76 0xc143dd819f0f6e 0x272448f42a78042 0x21e42d8855b0fb2))) (q (q (w 0x1c02182c02112de 0x149c52d817f13f2 0x21e42d88185060a 0x1cd2182c02112de) (w 0x17444dd83051396 0x221443c817108da 0x25bc5f28115023e 0x16540cf845916ba)) (q (w 0x26c182c021054e 0x168c2b589cc862b 0x26041cb8441060e 0xc144b7888508b2) (w 0x67c15383150916 0x13442b942a78042 0x2cc439b43058b3e 0x1ed4113868e862b))))))) (q (q (q (q (q (q (w 0x1e3c22c809b06f2 0x11b6153819f0f6e 0xb7a241c021101d 0x238c06f8409132e) (w 0x120c0b38bb116be 0xf7423a834b06a6 0x122c23684591302 0xa9c3db878f06f2)) (q (w 0xa5c606419f833e 0x103431c821b17d2 0xa9c3598170854f 0xf8c23a834b08b2) (w 0xa9e010809b033e 0x47c4fd852b0e75 0xd4e1f88b5d022a 0xd4a236c6b110b5))) (q (q (w 0x10e404d847908b2 0x67c1f182a70916 0x16cc0b9896c854f 0x9ec3b643538e76) (w 0x21645d882970a57 0x103422c86390436 0x1e3c4f080210f76 0xd2c2068459054e)) (q (w 0x26c0cf83e308ea 0x5c40bf8a10854f 0x30d2298c0210dea 0x156c51788611866) (w 0x89c0bf89b88ad7 0x15ac3ec870106f2 0x10bc4e1853113c2 0x116404d82a70b2a)))) (q (q (q (w 0x11d41a582b3081a 0x5c204dc19f07c6 0x844b788791232 0x1f642a487d082e3) (w 0x1f72153c9490042 0x246415387e10f62 0x2ec44f28900854f 0x2514306887902ce)) (q (w 0x22c40b882a712de 0x103425889a5072e 0x27945ae41718042 0xa9e0c180df08b2) (w 0x1ca463785b312d9 0x14c60108459054e 0xa9e1f182a70871 0x1cda1a9c02106a5))) (q (q (w 0x31c42a4896f0b66 0x841a9891912e6 0x103422c8531054e 0x10e41a8834b0566) (w 0x246415e42a787c6 0x11e422c8171054e 0xd441a582b30916 0x26c0cf83e308ea)) (q (w 0x15d42e4844c82e3 0x284c24e857b0cce 0x1bd43cb82a782fe 0x281c4a442b38042) (w 0x25ec23f87010af6 0x12c415984b10042 0x10340b8842f0136 0x1ed2159c459033e))))) (q (q (q (q (w 0x116415986f9054e 0x67c0b8842f081a 0xa9e010809b0962 0xace37a82790e61) (w 0x86c0f28b790de1 0x1bfc31c851f052e 0x25f461a42bd8042 0x11644b9817f057a)) (q (w 0x10bc159842f081a 0xd1404d8171054e 0xf8c23a834b06a2 0x89c3db409b833e) (w 0x5fc42c821b0c72 0x103422c809b0df2 0x10bc1f184750696 0x26e010819f02e2))) (q (q (w 0x10bc04d8c371289 0x67c206845902e2 0x149c36d409b8042 0x67e168883e82e3) (w 0x1eea153c0211011 0x5e438a42b38a56 0x1a040518578857b 0x3640854353880e)) (q (w 0xde439b4439815e 0x15c4aa444d8e52 0x122e06f83d488f3 0x30d2295c29b0a9d) (w 0xf74632453186f2 0x16160b985168ad7 0x17461ee83e31301 0x18ae3e981bf0eed)))) (q (q (q (w 0x1cea359c27b0fc1 0x5cc39246db82e6 0x1cc601089468e2b 0xfd2404cb2d0f39) (w 0x8425043f58042 0x1276010849c8943 0x110a222c0210889 0x8422044438042)) (q (w 0x127e010849e8883 0xfe224dc0210935 0x841fd43f98042 0xfde01083f687f7) (w 0x2122223c021088d 0x842e5480f8042 0x2126010895c8b97 0x20ea362c0210d89))) (q (q (w 0x84363483b8042 0x216601089788d8f 0x1792430c02113fd 0x8419b45e58042) (w 0x240601089c4866f 0xb1a428c02110a1 0x8440842c78042 0x16ae01085aa9023)) (q (w 0x29721bec02106f9 0x8433049058042 0x247e01089de8cc3 0x2d6a35ac0210d69) (w 0x8443949458042 0x1d76010875c90e7 0x2f3a33dc0210cf5 0x842fb49478042)))))) (q (q (q (q (q (w 0x25760108b268bef 0x17a219ac0210669 0x8442945e98042 0x25b60108c1890a7) (w 0x2ffa4b7c02117d5 0x8462849798042 0x1526010854892f7 0x5724bec021189d)) (q (w 0x844b8415d8042 0x198e010866292e3 0xea4cbc0211901 0x84509403b8042) (w 0x159e01085669373 0x1a424ddc0211875 0x8448846918042 0x270e0108b169223))) (q (q (w 0x2d82010c0210161 0xfe2058cbbb09ea 0x23ec39249c58ca2 0x119443248fb96e2) (w 0x219654f836a88cb 0x194e29b86530aad 0x53a2f0c5e107f5 0x108431749c980ae)) (q (w 0x3a41d8441d883a 0x10860788ae68763 0x169c2d184ff150d 0x168c2b782729397) (w 0xdcc22e849e8adf 0x2400780f493b3 0xf3c04b862493bf 0x27861dd895e8c4b)))) (q (q (q (w 0x78e0e384f903c5 0x27964db820b12ad 0x1c724fdc5371681 0x1ce40b3817915aa) (w 0xa9c32e49ff82e6 0x1e840404a078936 0xf6413b8aa69423 0x4a433280170bd2)) (q (w 0x1f244ff8165022a 0x1c7414b87790f12 0x59c0b9873902f2 0x104c17483f893ff) (w 0x153c2a688ff1366 0xfdc1e889b285d3 0x12641c085b10b5e 0x9d413b82e9092e))) (q (q (w 0x20ec42b8651044e 0x1e2415386b10d1a 0x37c3d580bb0ebe 0x5cc39c817f0e0a) (w 0x2d450842e98fbe 0x9ec3f143d18202 0x20408287898b46 0x1e22508c7cb0f42)) (q (w 0x53446f8a1107c6 0x4a417483d1029e 0x35406d866500ae 0x1b9414b877913fe) (w 0x60439c87050e3a 0x1f2c0b9817f02f2 0x105450342e982ce 0x1e603c81568ccb))))) (q (q (q (q (w 0x20238ec30d0889 0xcfa3c4c157020e 0x41c04449ff90f2 0x53a503c05f029e) (w 0x1422508c0570252 0xc0401c4a138356 0xfec20783aa9457 0xbcc49b4a2f87f2)) (q (w 0xe7c3984a5b85f2 0x81c106808894bb 0x83632b84468113 0x26aa32bc3450655) (w 0x31a402a43898712 0x7e60fc82909357 0x1dda148c24104d9 0x18d42cf4a87852e))) (q (q (w 0x2d241e049919322 0x2a9e27a898c8783 0xfea55bc4ff0ab1 0xd0c4d84ac7873e) (w 0xdc42414acd8a32 0x2c5e45186c695cf 0x211e36388a3108d 0xcfa593c65107f5)) (q (w 0xe342ab4af795ee 0x24ae49586c6965b 0xc601880e10211 0x1034598c45f0939) (w 0x2d3e057814e9693 0x8da5aac4d10b3d 0x1b1a11bc1ab035e 0xa9c3614b5b8d06)))) (q (q (q (w 0xc5c59146c38a4e 0x2c8e417836b06da 0x20ea5aeca790b45 0xdc44084b618c82) (w 0x2dc61128bca96d3 0x24aa5bcc6730d89 0x2de4265492b8616 0x2e8e1858446973f)) (q (w 0x18ba4ffc9ff0b61 0x20ea5d6c40f0826 0x2ebe15f89c5938a 0x114a35ac57d0d69) (w 0x144a227c44f1686 0x47c3db451396b6 0x25fe4bf8bc89687 0xe2242cc24110b1))) (q (q (w 0x9ec3bc43898a6a 0xf5c2c34b5b852e 0xa9c35889ff0b5a 0x2a0c31a87aa8b0f) (w 0x1e6c27084311396 0x15543ea87a1071e 0x14945a08557165a 0x1c142f5869f0b0e)) (q (w 0x19cc372827904ea 0x86c10e8221044a 0x1d7c3e48bcb0d8a 0xa5c3bc82e90f96) (w 0x1f7a2aacb5b0fc6 0x155617485550cf6 0x1ce22f5c2e90cf5 0x1a7e174855512de)))))))) (q (q (q (q (q (q (q (w 0x144429289bd1659 0xcfc33f836b060e 0x1ee45d987db03da 0x1f7c174838d0d3e) (w 0x56c14742e98bd6 0x1794389895a8bd7 0x2f242e4816b0bd6 0x1b942aa8b7c8bd7)) (q (w 0x155439c8a7505d2 0x15562938b7685d3 0x283234fc323176d 0x2842f846e58686) (w 0xce019810e8be3 0x153a382c189167d 0xaac0cf4739844e 0x5060708140833f))) (q (q (w 0x42408683011225 0x1e603e80788ebf 0x216a03ec7ef0c71 0xfda31cc29d10ba) (w 0x1b143278c05146a 0x1cdc18a854a8ef3 0x1eae15f8ac68f37 0xf1a2d4c17f0b51)) (q (w 0x78447b47b987be 0x2b143dc85a28f93 0x1e3c11386388f97 0x1fc40d46398f32) (w 0x25dc49147d582ce 0x2402c82fc8fb7 0x1f7e1588a7a80b3 0x10da3f1c58b1775)))) (q (q (q (w 0x2eec52983e51142 0x21743e28a0090bb 0x86c07f83f1044e 0x214c12981d30326) (w 0x1f34500485d817e 0x94c0e9819310ba 0x87414380bf10a6 0x2176053819890a7)) (q (w 0xdba450c00918bd 0x4540a7482b9056 0x244e41582b691ef 0xfd24adcc4d06d9) (w 0x3a42054977872e 0xca500c2d5077a 0x20bc1b6403394a2 0x28d620a849c941b))) (q (q (w 0x25da53ac4150941 0x3c457c4977857e 0x20c017818a9507 0x130c102418b810a) (w 0x37607080dc840b 0x78a3a7c00b0e9d 0x61450841e38466 0x1c4644687108467)) (q (w 0x1f24b0c88d12c1 0x6a402c407d951e 0x2846411891880b3 0x18922e8c2ad0ba1) (w 0x62450346258546 0x107e151841e940f 0xf422b8c57112bd 0x5e448843d18312))))) (q (q (q (q (w 0xee2ca803a9223 0x2c20cfc2af033d 0x38401940b1835e 0xabe15c83fa8067) (w 0x102c09882db0339 0x2b1e1dc8c611702 0x2b463f88ad106d5 0x120a59fc3db1395)) (q (w 0x16241824b5b927a 0x2dde29f89b0860b 0x2b342ab8c250aa5 0x55a5bec8d70a6a) (w 0x4de09e81370092 0x18e25dbcc1f02a1 0x47c3c7463980e2 0x47c5d14bcf8e52))) (q (q (w 0x2e365c681f29747 0x2f660b381531855 0x10e2359c6b30eed 0x36405644399006) (w 0x4de09b815097b7 0xfd25f2c45f0f1d 0xd2c3aa4be7857e 0x115446484568eab)) (q (w 0x146410285229193 0x2b5e1928ad68a47 0xfda5f4c2971035 0x1fbc56d4beb8c52) (w 0x14c424d4adb87c6 0x30437f4531893a 0x3065f383f70ee6 0x101a50ac3291429)))) (q (q (q (w 0x86c48f4bff885e 0x12bc4c38522923f 0x10462c58410930f 0x128c050819d0af1) (w 0x188c194840708a6 0x2f2a2c5c5f90772 0xdd45cb4c0b9212 0x1cea60ac49d0942)) (q (w 0x2d6260cc6eb050e 0xbac0fd4b5981de 0x306e16488c483f7 0x6002800101a1) (w 0xef450084b10af1 0x2b6c5294005849a 0x13542b74a0189ea 0x13560728409080e))) (q (q (w 0x17a260fc8c10ee9 0x47c3b64c2183da 0x1cdc0b4871a9847 0x1536113854c82d3) (w 0x1b9a612c90f0135 0x2c5794c298302 0x24fc523899095e7 0x2c0c45e85ba9323)) (q (w 0x2e1a45ec27504ee 0x20a44704b87818e 0x2d041a689569053 0xe2615883889863) (w 0x2ade15b88d1156d 0x2d76468858916b9 0x101a619c4af0845 0x285a61ac3af0852)))))) (q (q (q (q (q (w 0x12bc16782ff0a7a 0x22945848b828a7b 0x28245be4b09875e 0x2e0e134895c96fb) (w 0x2b6261dc1ed10e6 0x5e43744b839706 0x2cbe59787748dd3 0x20da621c4151021)) (q (w 0x296c15b4c4983da 0x75c5b74c4f94f2 0x17a20ebc0b91682 0xada0dcc3d90372) (w 0x59217fcb0b05fe 0x9840a94c5181b6 0x2de0078057016e 0x153a130c11f088d))) (q (q (w 0xf6c0854b17962e 0x2006166880098b7 0x1e963d28a750fad 0x1b6c113869118e1) (w 0x317e0b9873698bb 0x24844144c5d98ba 0x16843ac84b109a2 0xc5c158889f052e)) (q (w 0x281c0c548298632 0xa520c5c21b1212 0x206c5ec802f0112 0x154c0c58bcb02ce) (w 0xd245f888290b3a 0xa5c1b58317068e 0x22607082730492 0xe1c14b881b16d1)))) (q (q (q (w 0x23b2044c40d0112 0x624605418b8632 0x43c0888bd91126 0x14140d481e1052a) (w 0x2f5440d8bca9053 0x2fc441485570436 0xc5c1a383430692 0x206c60548298556)) (q (w 0xe1c484c8d11127 0x15b44c7882906d6 0x92404485a70b46 0x384139889f052e) (w 0x2f644de40898562 0xdac1a383490aae 0x12b44c78505070a 0xdaa414cbf10556))) (q (q (w 0x1684414831910aa 0x6bc12f825b03e6 0x2241288a7f0356 0x9cc00482970016) (w 0x200415b408981c2 0x168c12f82510b12 0x2c0448a510b4e 0x2260708273113e)) (q (w 0xc0c01981490221 0x294407082b708fa 0x29442d385a307d2 0xce44f80890eaa) (w 0xbec2d183ed056d 0x227c528810f0113 0x72c070895b1056 0xcc011802b038a))))) (q (q (q (q (w 0x9fc3b589408067 0x1d6c39b8221043a 0x2f2c38187870f8a 0x19c00b82970cf6) (w 0x43e41d85c70066 0x198a0a4c4f51585 0x89c56184e1187e 0xecc2c4857684bf)) (q (w 0xb64137882b056e 0x9be56184c109f6 0xfb639b88070e05 0x30dc229811504be) (w 0x168c20684310fde 0xdc415b83b30b12 0x2254455882b00ce 0x2b0c14b84c109f6))) (q (q (w 0x97e137814905b2 0xb6412f88dd0959 0x15c4345425f931e 0x263c0e58009188a) (w 0x31645a183ec84df 0x2c5a1f6c0670e6e 0x30dc1f68431844e 0x2b0c27083710066)) (q (w 0x52412f826f052e 0x208c5d541499156 0x22e40ff425f8eca 0x9445e481af0c42) (w 0x1d940198c570016 0x9cc554836b0646 0x256c12f88c30962 0xdac1918a9f0a02)))) (q (q (q (w 0x85456c41ff8292 0x1ccc4b787b284bf 0x16ec38983d884df 0x24f425e82590472) (w 0x256c4ff85ad04e6 0x140429287eb0fda 0x8742ac855709c2 0x1ac433a821b0442)) (q (w 0x9bc15386c71796 0x315c0ff82971186 0x2a0c0a480170066 0x227c52341499046) (w 0x5241c2842103ff 0x105c5b886cc87db 0x315c408838d00ce 0x5241b883ed0066))) (q (q (w 0xfb631088248293 0x227c0a48a83021d 0xcc2178420821f 0x2c92019c10f18ae) (w 0xb5c41f882f0dca 0x59c14b82b5005e 0x1e2087c0e111d2 0x20bc05a810b07c6)) (q (w 0x29bc02e82070102 0x2d4166843480f3 0x7140188a65005a 0xad45fc8079001a) (w 0xbc08782971856 0x384019816717d2 0xb61f08c5a801b 0x315a018c0f11235))))))) (q (q (q (q (q (q (w 0x284483400d801a 0xc6c5e14079814a 0x227c20289cb07be 0x43e62684088217) (w 0x249418d805b1355 0x89c423881080b7 0x7165608c048293 0x78618181e10a11)) (q (w 0x1cda107c20f0a35 0x4c440942cd8b8a 0x15da16bcb81158e 0x1a02181caaf096a) (w 0x3aa18dc8910806 0x24fc4c88a470b12 0x22641dc82d702c6 0x2ce405c40eb8772))) (q (q (w 0x9c57c42d79696 0x278a20bc923116e 0x16242d14435885e 0xebc4c0447d856e) (w 0x2602213c2ad084e 0x61447244b594fa 0x15c633d86688a13 0x171616a87bf1225)) (q (w 0x1712331c8630881 0x1012345c9b5075e 0x13441a946cd96aa 0x28c2054353880a) (w 0x15ce2b9857709a2 0xd4e2b9859d06a5 0x161a2b9c2491789 0x2b64115855d0d46)))) (q (q (q (w 0x1a0c293815f0a1e 0x1b0c5e485c90d8e 0x15745fe854a8b0f 0x57c2878ad90b0e) (w 0x172436386831146 0xcec36183d71792 0x27022c3c52713fe 0x9dc19d858705da)) (q (w 0x1b1c451875d0a96 0x149c4ff86c307ae 0x1f343c58763044e 0x2fec0af45878fba) (w 0x161e5e485c90b0e 0x150c2a28ba90cc1 0x118c1cc89488a87 0x151614185c088c7))) (q (q (w 0x204422d83750c5d 0x215c4ec841d180a 0x16644eb46a39076 0x1f9a0eac1d505de) (w 0x5e44a3443d887a 0x8ac12c86c28b33 0x77e0ef8ac88457 0x1b0a12cc4a510f9)) (q (w 0x149450846c38afa 0x1d761568c1a8eab 0xd823b5c5190e01 0x282458e47bf96c2) (w 0x24e417447eb895e 0x126418687e68fdb 0x2ebc1fd88018826 0x20ec3288641057e))))) (q (q (q (q (w 0x1c0c2d48738900f 0x138413d870709ea 0x208e37f873989ba 0x20a624a83f30885) (w 0x20fe3f384970889 0x1254220806f1299 0x21ea423c413081e 0x20a222dc45b08ba)) (q (w 0x2f9c42383fb011e 0x1bc403445d857e 0x194432c845d07e6 0x10f424d43f39076) (w 0x125c1ae887a887b 0x215c21e837506e6 0xafc1cc883b0cb2 0x1bcc376883b0c82))) (q (q (w 0xe74174435d8df6 0x12941ba84970d02 0x6fc15c84cf087a 0x59437881150816) (w 0x1bb400580ed052e 0xe661cb81670df6 0x9b445e80990b69 0x1bc405d81bf00d2)) (q (w 0x1bcc37682970e8a 0x131c1ac83970df6 0x30dc5e486070bfa 0x19041ae86f70732) (w 0x19d441d88570cb2 0x2660378c370d8e 0x101425a847906a9 0x10341f986f7080e)))) (q (q (q (w 0x1bec37684c70132 0x59c1e28c370dd2 0x17a204cc359072e 0xc1c21f805503ca) (w 0xdc441d86410fce 0x4a40b382b912aa 0x1ba41e28057186e 0x8cc1f380b686bb)) (q (w 0x77c51540b78252 0x2dc3f78081010a 0x2402b835d080a 0x26437f83970dfa) (w 0x30dc0b383c50dd2 0xd7656a86ee83bf 0x77c1aa840b05b6 0xe5c0b38c370dd2))) (q (q (w 0x14220efc0990dfe 0x250c21e43999196 0x1bb403780691002 0x1904153865d0df6) (w 0x2f4c4ae439d9076 0x1ce40db829b117a 0x1bb41ce82b90582 0xe841ac86fb0de6)) (q (w 0x2f242fe80990dfe 0x1bdc37882a70d1a 0xd6c24d409983be 0xaec2da845b0882) (w 0x211c1fb83f5003e 0x1a432e86510cb2 0x2bda00fc2a71076 0x48439841df8482)))))) (q (q (q (q (q (w 0x884299401f803e 0x2e0c0af8227043a 0x1c04292851f03ca 0x27fc2e483070612) (w 0x1bb45e4894b1292 0xa5c378809908be 0x291c23e4099986e 0x20ac02f89548577)) (q (w 0x235437f42c1870e 0x2da184c2b905aa 0xdb420283550fde 0x18ec25283090816) (w 0xa5c37886fd075e 0x20bc44482b6873b 0x15c1aa835c87cf 0xd761b688b312aa))) (q (q (w 0x1bfc25984a70ed5 0xba416a830906c6 0x20dc41a87008613 0xfce53b86ff1892) (w 0x12cc19383551129 0xc241b783f3095a 0x2c5c2a684e10a4a 0xdc41c68703044e)) (q (w 0x1bf41f3839d06ba 0x1a345e485fd0de2 0xa5c3638675054e 0x2e2c38143098582) (w 0x1c04197836b071a 0x30021aec4a5095e 0xe34381821903d6 0x133c15c82c506da)))) (q (q (q (w 0xd7437f81bf170e 0x1bb42528c1705d2 0x17f437a843b0de6 0x1a0c33a8bc90c0e) (w 0xd76362869d0d8e 0x15341b88b910a7d 0x794380851b0a4a 0x150411382191892)) (q (w 0xe7637881bf02ce 0x146c292845f13fd 0x2a641b581f3065e 0x7ce160843b071a) (w 0x153405d849907f1 0x5dc093852502ca 0x255419786ef00ba 0xdb41b588ab0572))) (q (q (w 0xfce0b38c370582 0xd8c10c85191579 0x149426d84d9036e 0xdc458b854d09c2) (w 0x89c1ce86ff07e6 0xe641ae81f30e06 0x5cc16083090dee 0x2f242fe86f10302)) (q (w 0x20ec32882a70d1a 0x1ba414b80990dea 0x10ec0b383c5186e 0x298429387008133) (w 0x28c43cf41f38dfa 0x230c17a86ef056e 0x1c0c1c6855306da 0x1a0c288852503e6))))) (q (q (q (q (w 0xb040f683070d8e 0x29840b2870113a6 0x26437c812b0dfa 0x30dc37482970732) (w 0x208a0f9c167078a 0x2b941fd82b9057e 0xb0605d86f5072e 0xe442928871118d)) (q (w 0x114c22c8a3113fe 0x20ec34686510582 0x1bc409586fd054e 0x4ac0b28c37052e) (w 0x10da160c167186e 0x162423389b305c6 0xba217ac6f30dda 0x114c17a839703be))) (q (q (w 0x1684298857b08b2 0x9dc13a86b90b4e 0x1a34270898307aa 0x1bc41538b170cba) (w 0x1c0c2d48703044e 0x26437c812b0582 0x1ba414b86f70732 0x7cc37a83c5186e)) (q (w 0xb061aa816483e7 0xba40f2824115b1 0xbd650a832900aa 0x1fc3818b0f1219) (w 0x30ec10d822700b2 0x15c17a87010012 0x1be409581f30582 0x1ba414b86f10132)))) (q (q (q (w 0x1660b383c5186e 0xba20f9c7f705d1 0x2ac22942c18b66 0xc262bc82e885eb) (w 0xd761cb84a50ac2 0xba21c8ca1b05d1 0x5a45e5439995e6 0x1cc4358855e82d3)) (q (w 0xb5a1cec2a707b2 0x14aa1f9c9e50f5a 0xa9c34684eb06ee 0xfee0c0801486ef) (w 0x1bac368817b0599 0xb360fe853282f7 0x10de4fb858d12a1 0x10f61928a31188d))) (q (q (w 0x2164120821712fd 0x117644082e8887f 0xba223cc4af0821 0x156c12843b98772) (w 0x92612482e884a3 0xba2125c24b05d1 0x15dc174447d8aea 0x12be25782e88933)) (q (w 0x12b225ac55b0b21 0x15b417444ad8ab6 0xf1e2ad83c68a57 0xba21d7c3af05d1) (w 0xedc17443b38766 0xf262ad83c8876f 0xba21dfc3bf05d1 0x162417443bd877a))))))))) (q (q (q (q (q (q (q (q (w 0x93612682e88a63 0xba22afc55b0d25 0x156c47a4561921e 0x12ce2ad84b28adb) (w 0xba22bac93505d1 0x27dc1744577934a 0x16262ad89e68af3 0xba22c6c93305d1)) (q (w 0x1ffc174459193e2 0x16ce44182e88b53 0xba2349c8a505d1 0x156c4f446b993fa) (w 0x1bb63f282e88dd3 0xba237bc55b1441 0x2a6c17446fb8eb2 0x1b2636482e88dfb))) (q (q (w 0x275239ccae305d1 0x2c2c17447598ab6 0x1e7e40982e88ed7 0xba23d6c80505d1) (w 0x156c46f47e5919e 0x18162ad86048fcf 0xba2243c48705d1 0x18ec17447f796a6)) (q (w 0x1a0634082e88c77 0xba23ffc9cf05d1 0x156c56e48019702 0x201e4c582e8900b) (w 0xba2409cbc505d1 0x30e4174482395de 0x76e2ad81da9053 0xba23c6c55b0f19)))) (q (q (q (w 0x1b4c174483598c2 0x187e30f82e88da7 0x141a423cc7905d1 0x124417445078ab6) (w 0x108e21182e88923 0xba204dc09b05d1 0x17e41744863923a 0x21f64a982e88bf3)) (q (w 0x2022200c55b0801 0x156c05848098ab6 0x220661782e88163 0xba21e0c55b0781) (w 0x1f8c174488393d6 0x22262ad8b628fc7 0x2b123e5c55b0f95 0x156c3ed48958ab6))) (q (q (w 0x205e40b82e88fb7 0xba23dcc55b0f71 0x2a741744305860a 0x156e2ad88c89133) (w 0xba22c5c58b05d1 0x261c174489f984a 0x104620882e8914b 0xba245cca1505d1)) (q (w 0x1417448c996ba 0x14f629e82e8800b 0xba22b9c57305d1 0xbfc17448cf9866) (w 0x3ae07582e885ff 0xba2181c30305d1 0x1a2c174431b8636 0x237e58482e88d17))))) (q (q (q (q (w 0xba2474c93105d1 0x109c17448f5986a 0xd4e1a982e8884f 0xba22b5c56b05d1) (w 0xaec17447eb8fd6 0xfce1f982e88577 0xba221bc43705d1 0x10cc1bf42e988f2)) (q (w 0x10ce2538afa86ff 0x11e636384a71749 0x201a486c4150f75 0x1e8a487c7e30962) (w 0x244e5e485c9047a 0x247658c813d02a5 0x29320a1c1430e3d 0xe0404644e389c6))) (q (q (w 0x2660bf8098811b 0x1dda490c3790d29 0x24ce381893184f2 0x1da249ac2410b05) (w 0x200c1ea49399376 0x5e44b84941948e 0x1bda4a1c70d081a 0x1b1237bc2b1063a)) (q (w 0x252647c89478c9e 0x185c3bb85470539 0x15f42cd4547854e 0xa9c20686a70ef6) (w 0x151c47e829c929b 0x1aa41b8894d09c2 0xa9c30b865d02e6 0x1bc22a3c725081a)))) (q (q (q (w 0x15c43446a982fe 0x1c3247ec1650102 0x60436a494d82f2 0xac41f5875e92a3) (w 0x424434871487d7 0x1c524a9c1670ebf 0x15c4a9814511fa 0x23f64a681670102)) (q (w 0x2bc39f8c510e29 0x253402b8167028a 0x253402b81670ebe 0x1c541198868828b) (w 0x1dc408981090fde 0xa52084c94d02ce 0x19943bd4113840e 0xd2c06f808909e2))) (q (q (w 0x54c0b284590fde 0xdc44a681670ee2 0x1dd41a685928113 0x117c17c868f056e) (w 0x21a43b68a890222 0x44c04481290256 0x20bc3d087770e2a 0x86c08480b50166)) (q (w 0x23f41b8814500fe 0x2264a681670ee2 0x212084c0a70931 0x2c1c15b82070696) (w 0x126418182630a62 0x23e20a2caaf0ee2 0x1dec5758a910c9a 0x29a40a287e70b46)))))) (q (q (q (q (q (w 0x15c22c8a310eda 0x21a406a84f10466 0x2ec082810101be 0x1dc438a825702ca) (w 0xbc01b894d02ce 0x21a20a2c089006a 0x95c0b281010d36 0x224017894d02ce)) (q (w 0x2264a88715028a 0x1aa20a2c2390931 0x4542f240898112 0xa5622f84828467) (w 0x144a17cc4151809 0x27cc3434303836a 0x50e0a187ba8b27 0x193638f81190f75))) (q (q (w 0x222343c857093d 0xc04202468f852e 0x162180c08112aa 0x6f4136469b82fe) (w 0x1c560bc87168d53 0x7cc21180a31001 0x1c5e3b884238f3e 0xdc41bc89190eed)) (q (w 0xc7428a8a470d2a 0xb4416d87690962 0x224205891b0572 0xc1c38b83b90ee2) (w 0xb463fb840d0bf2 0x22407685e50e49 0x114c08a82d10176 0x24843bb42d18772)))) (q (q (q (w 0x1da416f84d10aa6 0x209c15b8a6b062e 0xae4179840d07ca 0x29c20588e90932) (w 0x144168873f0142 0x2242fc8453060e 0xb4638b83b90ee2 0x26e4147857b0289)) (q (w 0x1f20a2c1150112 0xee40a2407d923e 0x22424e86670b92 0x5161688459081a) (w 0xee40a2893f1281 0x121439241458ee2 0x1cfc590813306e2 0x12c44838079022a))) (q (q (w 0x1c5c1dc8089136a 0x2ec3fb82d108b2 0x16c2179c14511d2 0x212429285df10f2) (w 0x1ffc392870d0a3e 0x28439f81331172 0xb4422c80890896 0x51447480bb0fee)) (q (w 0xf9635885ae8143 0x39c39282f315f9 0x15841948717033a 0x5143fb88e90142) (w 0x1ddc0758aea8143 0x215c4248a230e4a 0x26e435e86bb1066 0x2ec22c80890b5e))))) (q (q (q (q (w 0x1c34179876911d2 0x1c5c25882cf1462 0xb443b881450dda 0x1c945758c0481d7) (w 0x12642d28239007a 0x1cf43b780eb0af6 0x11641dc80890ece 0x28c438684d111d2)) (q (w 0x1bb438b84b1059e 0x2841688771028a 0xc1c5b985f6807b 0x313c3ba877306d6) (w 0x13ba050c7711566 0xbb431680eb8cf2 0xcec23387fd0b36 0x2d4460286c51022))) (q (q (w 0x1dbc26386710ef6 0x1ddc20680890ece 0x2da40504145895a 0x1ddc5598c4f028a) (w 0x28620687710112 0xb46206808916d1 0xb444558a590e7d 0x1dc415b83db087a)) (q (w 0x103460284591286 0x7bc18842f38112 0x1dcc59784790a1a 0x149c21d82f303df) (w 0x19fc3b88c4f0eea 0xe0443d8633067e 0x2044602833b08ce 0x1dbc1ac840d0112)))) (q (q (q (w 0x7bc3ba42f38ece 0x21ec3bb86330a4e 0xab41718a4b149e 0x1dd43b487670ede) (w 0x2cbc45d41ef895a 0x1ddc49784f5147a 0x1da462781ef05e6 0x19cc408833b05a2)) (q (w 0x1dc419f867f0d8a 0x25cc3b68c0508ce 0x255a0f7c089081a 0xa9c30b80890ac6) (w 0xe5c50288fa855b 0xab43b980c1175e 0x1db40f783790eee 0x1164168894312e6))) (q (q (w 0x10340448811180a 0x291c27886c50c9e 0x1202060c77114a2 0xf5c48241ef907a) (w 0x1a6427442ad8736 0x2d442b2859b04a6 0x1cf43b98b2f055a 0x2044602833b0ece)) (q (w 0x1a743fe840d0112 0x1dec19f88790d8a 0x1b0c27742d18eea 0x166c176862d0cf2) (w 0x1d9c3b7846716a2 0xb8e3bd833b081a 0x3aa163c39f058d 0x1d9c3b78b9316a2))))))) (q (q (q (q (q (q (w 0xb8c3ba40eb8ef6 0x131c4b9876d189e 0x204460287690ee2 0x1b143fe840d0112) (w 0x189c16342f38182 0x1ff41ba80ea858f 0x301436288110182 0xbcc04484c7081a)) (q (w 0x10344b943118a82 0x151a1cdc76d0112 0x313c16843d78182 0xe6c3b8835905e6) (w 0x25dc22942d18182 0x26ec3bb83110ee6 0x200c27882d10ed2 0x103460284590ee2))) (q (q (w 0x4ac362864f0112 0xf541cd83d71286 0x129c17140c18182 0xbb41548645074e) (w 0x20443bd87fd0b36 0x1a743b383330ede 0x2d4460284670d8a 0xfc4044840d12e6)) (q (w 0x2902168c0c11556 0xb443ba84a91412 0x19ac32283a7094a 0x166c1768b930552) (w 0x1db423387fd0d3a 0x25cc60286c51022 0x1dec5558b5107e2 0x2243b3876f081a)))) (q (q (q (w 0x24e2168c0c10666 0x25cc3b680c10eca 0x1034044881106e2 0x28240a28b2e85c7) (w 0x25cc3b680c1094a 0xb8c3bb8089081a 0x5140e8877285e7 0x19cc16885950eea)) (q (w 0xcfc33f86c50d3a 0x19145c9867905e6 0x2843b483750552 0x20444b9876d05c6) (w 0x103460284670ede 0x1d9c06083330112 0xc7429a8356828b 0xdec36a805f028a))) (q (q (w 0xb8c3bb80a10ed2 0x20443b6845906e2 0x2242068973180a 0x1b12050c0c11286) (w 0x21dc25040c18d3a 0x7460178110828b 0x2042154c885067d 0x2c9c41d42d186be)) (q (w 0xbce44b876c85c7 0xc465538a3314a9 0x2f82199c2970ee1 0x1f0c61d8771052e) (w 0x8d41c6879302ee 0x12fc2a98a8f0436 0x6c40d684c30982 0xccc15a41ad8366))))) (q (q (q (q (w 0x6ce4398bcb0482 0x2b6211ac1b712b9 0x89c0d942b59732 0x6b43e386c10f86) (w 0x205c11c88728367 0x8e415a43338366 0x6cc19987c3102e 0x6b60d881ad097e)) (q (w 0x6c620a894707ed 0xf7c2d1872b0e76 0xe5c05d8b0d0786 0xcc60c41b3814a) (w 0xaba15ac0a501ea 0xc94362836f0c9e 0x1cac1cb80bb0366 0x30620d9c2b501ba))) (q (q (w 0xffc1ef80e50b46 0x198c24f42af8366 0x1d744188bc2856b 0x6b45064333835a) (w 0xd7c40a817a86bf 0xccc07283270e6a 0xffc2108647055e 0xdbc0d98403014a)) (q (w 0x8320bdc1b30806 0x1b740ae81b3823e 0xc1c00a8325041b 0x1a2a157c39700c2) (w 0xcce26387db129e 0x10841b7881b055d 0x2ec052817b07fe 0x6ce0d987f8855f)))) (q (q (q (w 0x9c43e583330041 0x2941b6882f075e 0xc9415783ff0842 0xcce0d6836f00a2) (w 0x6cc3a683ad1419 0xabc19986ef02da 0x1084072836f060e 0x2941cb80bb07fe)) (q (w 0x2faa0b6c1ad02f6 0xcc03386c50c9e 0x2941cb80bb01ea 0x14142d240f582da) (w 0xe341c5874907be 0x541b683f7105e 0xe5c36280610c9e 0x6b40d381a50346))) (q (q (w 0x3d4070814115ea 0x5b40bd80a50176 0x1fb453d40f5835a 0x5061e183c90562) (w 0x12b44a783b3056d 0x137c46e88c31056 0x6740a081b3835a 0x5b405280f509be)) (q (w 0x11ec0a740f595ca 0x30ac0b3881b00ae 0x134028814e8283 0xf0c1f08140809b) (w 0x1ed20a0c84314d2 0x18344428447115a 0xabe4be8b6d0bbe 0x1340c480610419)))))) (q (q (q (q (q (w 0x2ec1838327055e 0x5ec4ef8141072e 0x3d41e183e114d2 0x210c1b780a502da) (w 0x6244e440f581ea 0xe5c17180668283 0x3d420182b90176 0x1b7c61386e081eb)) (q (w 0x15b42d1416d8daa 0x20ac07b8a5102f7 0x3d405280fd0052 0x20bc48440f7835a) (w 0x3f446180f70766 0x3de0d680f5014a 0x1f7420a814507ed 0x6c4576873a841b))) (q (q (w 0x3d427883970176 0x105436d42af81ee 0x129c32a433389e2 0x1f3c199820d0f4a) (w 0x1974328867f07ee 0xecc153883b067e 0x3dc157838d105e 0x237427883970176)) (q (w 0xdbc18388c306e2 0x3d405280fd0052 0xa401381b3035a 0x3de07a80a501fa) (w 0xdbc1b883070569 0x1cb20d9c0291186 0x2c4c1fb420d9296 0x2ec4a587bb082a)))) (q (q (q (w 0xc1c10685a309e2 0xe5c461836f06e2 0x2c341e183df0052 0x3d405280fd01ee) (w 0x1cb449e81b281ef 0x1d3422f8ad281fb 0xe5c05d80e30c8e 0xbca0d9c0f7014a)) (q (w 0x3f44598371101a 0x29407a81b301e6 0x31ca07ec39701ee 0x3dc07e8c3701c6) (w 0x3dc20188d9014a 0x3f607b840311ba 0x1b9a0d9c82101ed 0x138c27089050c26))) (q (q (w 0x184370816d094e 0x24ec0df86c50ce6 0xffc1cb8a250fe6 0x6cc1928ae51246) (w 0xee407a80fd095a 0xeb420188c501ee 0x100c50681ad01ee 0x5b60d680f7075a)) (q (w 0x19fc46983150a19 0x191c399833f111e 0x2b94491816d0e6a 0xc1c18b8325056e) (w 0xee41d684ad0366 0x6b407e80f7014a 0x1cb41cb8a8482db 0x6ce0b680f70806))))) (q (q (q (q (w 0x8360b3804d1855 0xabe0ae814112f9 0x10fa15ac04d06dd 0x59c04482b516da) (w 0x20ec2e3847b055e 0x6cc05d800901e6 0x16241ee83e1014a 0x3dc0b683ff0806)) (q (w 0x9045a240f381ea 0x196c25380f58d8a 0x1f7c2c442af8d5a 0x3f407b83ff0806) (w 0x572079c16d01e6 0xebc417883b0b8e 0x5b405d836d035a 0x3dc20180f30366))) (q (q (w 0xebc417881a81fb 0x6b407e80f701e6 0x3ce07b840306da 0x3de0d688d11185) (w 0x3ca07ec891055d 0x1124534415d852e 0xfdc1b8814482db 0x13c407c86291186)) (q (w 0x57405283970176 0x3dc4158b3e828b 0x57405280f90052 0x9e437740f7835a) (w 0x100c2d1810b0e7e 0xf5407b80ed07fe 0x3de0ae80f3014a 0x57405288cd06a9)))) (q (q (q (w 0xbca085c0f301da 0xc940ae83971296 0x302a085c3070216 0x5ec0d683b3105e) (w 0x6ce0d68af482f7 0xa41b6814502f6 0xcbc07b80a501f2 0x3de0ae810b1196)) (q (w 0x5ee15883170785 0xf0c1ef85a30289 0x5ec07b83230366 0x29408580f90052) (w 0x69c440402982ba 0xc9c1e481a50346 0x37c06d80a50646 0x3de0d680f30052))) (q (q (w 0x19641fb84150285 0x1342d1883b0ca2 0xcbc1f083df02c2 0xe5c05d88b10786) (w 0x5ec0b6815d09e2 0x294079802901be 0x3f423e40f981ee 0x15c207ec19d0e7e)) (q (w 0x3f41b683df11a2 0xc9425182e30572 0x36c27880f701f2 0xe5c05d802901be) (w 0x6b40ae80f3014a 0x3cc0b189d28053 0x2ec17140f7835a 0x100c27882b9072e)))))))) (q (q (q (q (q (q (q (w 0xa41b7815d01f3 0x1b141208a368053 0xa404481bf0176 0x20bc1fd40fd82ba) (w 0x67425180290d26 0x3f60d680fd014a 0x3f40ae80f906d9 0x3f615c82e281f3)) (q (w 0x196c45b84f11122 0x5741cb80bb01f2 0x3ea07cc0a5033a 0x13c402c883b0ca2) (w 0xe5c07c80ed01b6 0x574014808901e6 0x3ee34d802881f3 0x2cac32c84410579))) (q (q (w 0xdbc183804d1076 0x29a41f080fd02ce 0x2941cb80bb0786 0x3ec06f84f101f2) (w 0xa60ae802901e6 0x3e4014832501ed 0x136280884e8053 0x3ce52181ad16f9)) (q (w 0xada07bc9730ed9 0x6b441340f9835a 0x3f60d6880281f7 0x15e2085c1ad1229) (w 0x6b40094143835a 0x460d680108027 0x1fba0a2c1ad1549 0x6b45184161835a)))) (q (q (q (w 0x5ee0d68a5082db 0x245a0d9c1ad0e71 0x6b44fa42af835a 0xade0d68844856b) (w 0x19ba179c1ad15f1 0x6b44e94315835a 0xcbe0d68740862f 0x2a5a199c1ad11a1)) (q (w 0x6b45ab435f835a 0xe6e0d6880086f7 0x40a1d3c1ad16cd 0x6b45384103835a) (w 0xf5e0d68a8c8793 0x12421edc1ad1785 0x6b45ea43df835a 0x100e0d687a087c3))) (q (q (w 0x20ba1e8c1ad07a1 0x6b45914421835a 0x112e0d6869e887f 0x2ada23dc1ad15a1) (w 0x6b456d4481835a 0x12fe0d68ad68923 0x23221c4c1ad0711 0x6b453044c1835a)) (q (w 0x138e0d68a008987 0x105a17fc1ad05fd 0x6b416b4417835a 0x13a60d68bbe85af) (w 0xaea277c1ad189d 0x6b421b42bb835a 0xfce0d683f2886f 0x10f21f3c1ad07cd))))) (q (q (q (q (w 0x6b43f5443d835a 0xfae0d683ea8a03 0x108a21cc1ad0871 0xe1443241ad835a) (w 0x25c32483aa8847 0xafc5d782e3079a 0x1b62f2803f00da 0xc341ad80cf07f1)) (q (w 0x125c1ba8731088a 0x25e41d86590ca2 0xa9415081ed0a25 0x26d40148c40861b) (w 0xb5441580fc8757 0x116424243cd8756 0xa8c15288ea892f 0x12bc52182fe8a2b))) (q (q (w 0xf6e53c83da8a8f 0x9822b1c0710ef9 0x1452130c2a30542 0xb541ed40c18182) (w 0x270a1edc3230756 0x6bc0bb451588be 0x18ec07c853501e6 0xc343c284af0b22)) (q (w 0x1e04232870e8adb 0x29c2d9857502aa 0x121c07c824f013a 0x6bc100820301e6) (w 0x164c0eb817703ca 0x12bc13382a108ba 0x227204ec30d0f0a 0x140c16e888306c6)))) (q (q (q (w 0xcbc448882309f2 0x12bc24386af171a 0x172a0ebc5370a6a 0x4e41d9878108be) (w 0x75c0d584371472 0x149429a82ff14a6 0x99c15182a1013a 0x15b41868785095e)) (q (w 0x2ec242409d8182 0x2de4267410b8216 0xa7c04e8783037e 0xa7c46a409d854a) (w 0x2f1c28c4139854a 0x1b1a0ebc32313a2 0x1e1c150829f0fd2 0x12bc274409d813a))) (q (q (w 0x13a44a587808407 0x19cc09c8783095e 0x1df415182a10d8a 0xc343c280c1013a) (w 0x3061548260813b 0x2cd209cc30d0f09 0x19ea130c2a3053e 0x1d9c14b872702e6)) (q (w 0xecc44c429f813a 0xa7e14f87868543 0x1c9c22c83710215 0x300c08a8297124a) (w 0xc9444684bf0ac2 0x2743b38aad0912 0x1c9a085c3b9053e 0x42e085877d00e2)))))) (q (q (q (q (q (w 0x1d9c08580ef1069 0xa1c37940ef813a 0xc740ff80fd0f16 0x20a085c5f90b16) (w 0xd0c1a486d707c2 0x7cc3d68063004a 0x12c4205877d065a 0x1d9c4e380f10062)) (q (w 0xa7c39380ef013a 0x18e08583b90bf2 0x102c53583431621 0x3a430f874f065a) (w 0x42c0318615000a 0xa7c04e87670bf2 0x1c3a002c0ef0772 0xf7c096840d00fa))) (q (q (w 0xa7c04e87670dfa 0x11cc09a406388b2 0x1854078839b06f6 0x3bc1dc809d0ece) (w 0xa5c0028063000a 0x1d9a002c09d0ece 0x982031c09d052e 0x16002877f082a)) (q (w 0x194c53186c91671 0x1df42608a7280fb 0x1c9c18680710f0a 0x143c5829f00c6) (w 0x294c2a38500800b 0x3be2068a568107 0x1c9a085cb4914ad 0x2743b382970182)))) (q (q (q (w 0x1600287810183 0xa8c15287f5067d 0x135c1394135800a 0x2743b3800511ba) (w 0x3043c081350472 0x5741198906800b 0x1c9c0b980050176 0x1e0404e876700c6)) (q (w 0x3043c084e90182 0x1603187270ac6 0x18e1d5816110d5 0x2262002c0050271) (w 0xff4385409d876e 0xb2c18c80f88183 0x6ac1248a38826b 0x71c1274139895e))) (q (q (w 0x12bc44181390a46 0x2bdc51d89488273 0x71e201855682bb 0xe62119c3bb055d) (w 0x9861de840b0592 0xdea14fc3230ac1 0x2782151c47507ba 0x12bc24340e981d2)) (q (w 0x3e417f89ee854b 0xabe28a82b28553 0x59c3728a670aad 0x1ae45668307055e) (w 0x12bc46b81b30a6a 0x6cc2ce87e48367 0x8c0e483970772 0x16a43f6840b0396))))) (q (q (q (q (w 0x10343b582ff0792 0x2450e82db0a7a 0x237c0a141b3895e 0x726257800f077a) (w 0xabe1278a130271 0xabc24381ab1859 0xebc15482ab068e 0x6cc0e484af0d02)) (q (w 0xaa41d78406855f 0x14d415742a985fe 0x314c3e442af8552 0x12bc24380110272) (w 0x28645ec86388273 0x4e4124847d0af6 0x14d415782970c96 0xd344c9804b113e))) (q (q (w 0x13c02981f10d72 0xac40d981c90332 0x12e25782a911ae 0x12bc4c488070021) (w 0xff420888a480a7 0x7c402988910d02 0x235c0d9800f0642 0x14e02584af0552)) (q (w 0x92c0e681a91719 0x1b4c1a983091106 0x12c0298199077a 0x12bc15488d70366) (w 0xe6c42e81f28097 0xaa446b804b0ffe 0x1aca025c4af0366 0x14e1538617170a)))) (q (q (q (w 0x1403780690b69 0x7260c28ad48273 0x73600285450d45 0x139c26482e70b35) (w 0x65460487528493 0xd2c02d42a9831e 0x1fb2157c09b08ee 0x9e0d9802705b6)) (q (w 0x5a40d9c2150bd1 0x4b4098811502d3 0xb9e06685e48567 0x1862186c42f11d1) (w 0x18842e4829d03a6 0x15ec15383e48633 0x11641cd80a30932 0x28e1df82b308a6))) (q (q (w 0x1294184823915b1 0x241c3ec807b0a26 0xdcc09c887a865b 0xbac207832d0f32) (w 0x1d6c0458483180a 0x116422b83070f8a 0xacc05187a908a6 0x266a051c005077e)) (q (w 0xacc229832d88b2 0x128c0b2432f877e 0xcfc43c832f0932 0xacc1df800f0016) (w 0x28c62f80a302ce 0xb4616889c48147 0xcbe1598449062d 0x11643d1855d0b5d))))))) (q (q (q (q (q (w 0xcfc28986b10c1a 0xc1c229807b054e 0x241c05187d908ae 0x21cc3ec43478566) (w 0x241a1a4c0a30482 0xacc1a48ba7065e 0x1430e895c865f 0xd240db82728693)) (q (w 0x1d6c04582970e6e 0x1ec05580a50f8a 0x28e05187d91226 0x130c051832f0eed) (w 0x2e24051c3470566 0xed407c40a58e6e 0x2ae0b684530dee 0xcbe5dc88670ec1))) (q (q (w 0x127a1a3c16702c9 0x25b4114881117ae 0x1b8c3e2875b148a 0x60c0c3871b000a) (w 0x8a613a827702ca 0x8a43d483bb17fd 0x28c13383470d66 0x29406a82a70cba)) (q (w 0x28e0528a870566 0x24cc052c2970149 0x5e460540a38146 0xace0c381648453) (w 0x2ac406a871b0452 0xd4e41c822981aa 0xd8e1838a6d0b61 0x16ac0f2807b0d62)))) (q (q (q (w 0x4543db85e9054e 0x8a4093871b0146 0x39c025422986a6 0x1c0c14b893086a7) (w 0x9fc0e642298452 0x1e0028006839b 0x16fa1bdc0050b79 0x1443d4399800a)) (q (w 0xf26002862e876f 0x16d21f0c0050bd9 0x142dc43e5800a 0x10de00286a08823) (w 0x6ea224c0051365 0x1434441bb800a 0x1066002841888af 0x2e5a22ec0051725))) (q (q (w 0x144454465800a 0x30e00280c288eb 0x1c4a0b5c00502d5 0x142344477800a) (w 0x1216002884c88d3 0x1072243c0051221 0x142f5441d800a 0x109600284248947)) (q (w 0x232264c0051759 0x140fd408d800a 0x135e0028c1483f7 0x7520dcc0050371) (w 0x142a141d5800a 0x7e002801e89cf 0x1b222dc00508b5 0x12e40ea4005800a))))) (q (q (q (w 0x7560ac8c2a80db 0x18437184211249 0x4bc615867b0e6e 0xdaa27cc2970766) (w 0xecc19284f90666 0x1406192831689f3 0x1842281c3250fe1 0x30ac08a828f0d0e)) (q (w 0x126411c837108b2 0xdac1a580f907d2 0x4bc2278503064a 0x140427c8297001e) (w 0x12245f48b70889f 0x308408a831689f3 0xc9424484f90dc2 0xb5616a884289f3))) (q (w 0x1c22281c8510d9d 0x1494281806110a2 0x24942af8b2906e2 0x12cc16a855b025e) (w 0x122427c844b052e 0xb562278325001e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(2,2312449737668424247267662166745110),(3,1805962143481282566),(6,113811735502881),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(15,247615816508626471118841331745),(16,1117019163707261062),(19,1058472920454586482),(20,14161666199),(22,7859263322892843270280),(24,968389382498607239),(25,136903090692231),(29,126456119214201),(30,986406528108871734),(35,1040418382992457758),(37,1058472920454709362),(38,1121528812796190873),(41,136355549462560),(44,10200817688),(45,936862535705043083),(49,1040453024387555530),(51,1753174),(54,504460888599330892),(59,71334740848004539675189385),(60,1058466322848080019),(61,131957099724843),(62,616566986015743308827658371186),(65,75264524660127114853007474),(68,12214255649),(70,34155844131274918505881634),(75,16617195864489124752838068570528423962),(76,10201292833),(77,995415378846400626),(78,1121520566324584562),(80,119309226369078),(81,131956093378672),(82,1080984319374286960),(85,581898015048859899945064489075),(88,1121528813869965427),(91,544759207414955676838015410315),(92,1121528813870399654),(96,65894464010804413272228039),(97,14351814606019314769930),(100,1396146124410413078),(105,118477903405421912725274630),(110,824242854582894622),(116,8523382168583600005267),(117,62478746290117686690466502209677361206),(119,208923920138329),(121,1085496717980836020),(122,63228495937591),(123,981884780230918176),(124,14228750536),(125,119311240405195),(126,119311441690777),(129,75263638950656313262219403),(132,1098993768202395762),(133,14021110899983466061856),(135,8486475169634681413782),(137,12685050033),(154,8671010162719537586375),(155,544759510679432752772762730642),(156,213860313481234),(160,66496713050082214595928203),(161,9150643533480191475826),(162,9187564044874642219212),(164,66528037437472),(165,7674696811760307019912),(174,75259875432023019672190998),(175,172627016982570),(176,14832836817),(180,1080950782457413658),(181,30225174861921610354475014),(182,121510733349021),(183,86871620321313),(184,1630365194696482895),(186,86871888822305),(187,129758144512172),(189,136903761952921),(190,465519862336850895076083253388),(197,1058470171139219594),(198,80273610948643),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,118210990121095),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(214,1017933926738870386),(216,66526292623382),(217,401434),(218,194621209362531),(220,54979272695834),(221,31133529438102815655477258),(224,702641815480746017),(225,2069053383902744706177133699153926),(226,66526628241440),(227,1085497266796888209),(228,716158662482223249),(230,30226503153595706606092313),(231,126455112851590),(232,7969714099905612619911),(234,10469253151),(235,1080993118353580239),(237,74962256293718162583183475),(239,63779392602167),(240,136355549880457),(241,8892371075658583056529),(247,103370832354893808502767703),(249,1017933926738837618),(252,172630640795674),(253,47189622319132747471717176462190813210),(255,136903762043084),(257,1058472920723611762),(258,130304208887976),(262,8117481710027910766625),(263,1080993118353334442),(264,16108069005),(268,166033839439910),(276,131952066846832),(277,15089945617882889461794),(278,1022601344229814078840305811543),(281,986406526230118547),(282,11207573546),(283,16107610289),(290,11289920813158069854226),(292,113652235457531251960594505),(293,99517816004722),(294,100617327632498),(295,100067639189650),(296,98968060182643),(299,6715331001493094449206),(300,9150666051478663774307),(303,409649),(304,8486470658337264525426),(311,1035947771666677792),(318,981896329801457810),(324,74957828277907669257617432),(328,1396179110094749718),(330,6107562016),(335,8670956121173276180594),(336,1121520566727778418),(337,995415378846384278),(338,9150643533478043730034),(339,413),(340,1612415116274950179),(342,517967839459205205),(343,547235391754361879383183024242),(345,716157013416132753),(346,968386083359547545),(347,118211392823431),(349,1121514518407086194),(350,119857237147681),(352,229255825547295),(353,8080385559347973898273),(355,7890704121567751854611087714009160),(358,277331515939561726011110653986),(360,396364601266274326),(361,1044953871409938462),(362,1085487920612565131),(363,9187564043223227007144),(368,69521130730605173787492486),(369,47834259308566),(371,391843406298734618),(372,1121525515335147634),(377,118211392749703),(378,990912326558498963),(380,66526628208672),(381,16711819465),(382,53198934889711963091337350),(383,1058472920589369458),(384,532377693172994132397702389900),(385,13060808273374600577066),(386,75264155639667351533183090),(388,124258908258418),(390,9187464955233519714418),(392,9187564043226314358990),(393,2312442299146564760276648040136722),(394,986403230916870298),(395,120410416431258),(396,130870426281322066443845664),(397,571996610391573603401981804658),(406,25503375581),(407,27489871306774),(409,132505379938511),(410,50032946708506),(411,1504253408134668358),(415,416),(419,87421510402081),(420,30225064140921472513466386),(425,8671010164365583343730),(426,968361341193633816),(430,97863179329587),(431,121510599155912),(432,12322906976431257542726),(433,1711497062426312779),(435,932356187030601873),(436,34458075451054093767082002),(443,544997682620997665),(445,1823976541990764550),(446,517972787932479526),(447,9187383856355165241489),(452,1121528814138679501),(456,71335294367430789385797746),(458,117112015798416),(460,1841990940500246534),(461,986406526230118514),(462,63228093358106),(466,4243215057748501389391),(467,98967590625448),(468,34458149440711615975153682),(469,127008090284239),(471,118211795902578),(472,972895731307700371),(473,120410819158130),(475,1747451636638908488),(476,120410953375858),(478,118211661160562),(479,120410684416114),(480,569518312498392242719450267763),(482,10201727009),(483,981901281160478835),(484,1837523629186318408),(486,127008023109785),(488,72843573598554318691246220),(490,16644489368),(491,986399382491603098),(492,409626),(493,8892389116448727556303),(495,8080642278820318175346),(496,1769969634775760968),(498,1751918947952836614),(499,968390482010407057),(501,995412626375909526),(502,29058400273),(503,73752592532275843088703636),(505,75264524642104469267742834),(506,1540279456911474758),(507,1540279456911474710),(508,1540279456911376406),(509,657604719695413281),(512,75264487744115471537471603),(513,132505379938449),(520,1769933346462318598),(523,1040455773166624950),(524,62476170260689333168994633920605913122),(526,1837523629521862681),(527,2332724718724998253256490438705158),(528,116562259992721),(529,1085496168627691725),(530,297135835857889432578000748568),(531,9187514494833447780466),(536,7584153680),(537,109412029908202684592807978),(538,1121514518809403545),(539,36272091640008665385730100),(540,64987289796530653948436616),(542,8080619774019407945867),(543,1040451924674601105),(544,1558296054712647754),(545,1558296054712647706),(546,1558296054712582170),(547,1558295504352788506),(548,34156176172663297475412002),(549,1058470171944542347),(550,1080977170870444062),(551,986402130129674354),(555,33853944816845430664527916),(557,1747451637243011144),(558,222657816272968),(561,481935193746874447),(562,224307083714632),(564,1837523629790265373),(566,27649802331),(570,222653386579986),(571,1751918948825391110),(572,517973337956999210),(573,130306356666570),(574,134155586650226),(575,950363),(576,9187564032779678744752),(577,6174670880),(578,7707563265203885106126945463443490),(579,508961739581440029),(580,1085487920612253835),(581,1117010917302984855),(582,8043496572600890507354),(583,12618090908207934595091),(584,1085495068377948360),(585,118211393175753),(587,8153821186144078086166),(588,134154512908402),(589,193520221225040),(590,193520221224992),(591,193520221159456),(592,193519952724000),(593,2028377147069148342651763315261446),(596,194620672491619),(597,194621209395299),(598,15705333875),(599,129208120270962),(600,15705358563),(601,15436898419),(602,134704402956403),(607,986402131270672523),(608,75264524660120517112094834),(609,129207314800794),(610,10551929453568162258970),(612,1837523629521952844),(618,75264229494199290384801945),(619,15054128486197316149280),(625,1121528813870358728),(626,1657386792527913033),(627,2454458798287142358056858212909088),(628,129207784661199),(631,1058466323519627468),(632,14362787926),(633,891425031574052344718489354278),(638,136350045495326),(640,120410416038027),(642,1080992019110232232),(643,1058466322847948915),(644,716158662482206859),(649,58830449360938),(651,136351656951838),(656,1062978719843696715),(657,1058470170803470504),(661,134705409581170),(664,136905641074802),(665,277331515939561726010775109666),(668,1058458625931321514),(669,1121528812594897041),(671,131957301805228),(676,544997684231733327),(678,202317723697232),(682,1630414673122517034),(685,8080637785666051260531),(688,986406529451376754),(691,1117024664419754118),(693,121510330515570),(695,9187451442237627744406),(696,1080944184179867680),(697,68312352552513623454531698),(698,1017933926604423282),(699,1117016966630621298),(705,7181058074),(706,136351656951841),(707,1117021358502322231),(708,8043753311868605218931),(710,9187564043225643262066),(715,75264524651112766155096154),(716,6107562013),(724,1058473471284658290),(729,124259646742642),(731,1035945575932575878),(733,14315123789751604543522),(736,15089887040847405711394),(737,3449143),(738,8523364152535823220838),(739,3514655),(740,3547451),(743,3318031),(744,1035949424760234190),(746,3318039),(747,3186971),(748,3318043),(749,3514653),(750,136904701452441),(752,1292580927314640918),(753,136905573982361),(754,17594266632214),(755,14499591230488700059682),(756,344090),(759,3187043),(760,120960977133715),(761,7674566196924947456136),(763,517972787932512298),(764,990912328974811250),(765,3481903),(766,3547439),(767,282280554095039643588122443794),(769,36272091640008663909163026),(770,9187559539073843781747),(771,3547447),(772,927821796849270862),(773,3383611),(774,3416379),(775,1121528813937098924),(777,136904768684149),(780,94904883147786848496336936),(781,3088705),(783,1017933924591100018),(784,3547457),(785,118761685926023),(786,2028471242300489109506482273075206),(789,1080990366620844071),(792,3318099),(794,8597218685024632193230),(795,80273610948709),(799,3481935),(800,3514703),(801,3187027),(803,711649014735487006),(805,1058472916629209118),(806,1117012564825276443),(807,3449175),(808,3514711),(811,995415378242396298),(812,3514715),(813,1035908187906162790),(816,4464634540574997348384),(818,66526628208720),(820,1080944184179867760),(824,9187564044875917443254),(825,3449191),(826,3481959),(829,925728),(830,3383659),(831,3416427),(832,1017928976721657970),(833,3481963),(839,10670751777),(840,544997684231667760),(841,124259109585010),(844,208914994782253),(845,1245217),(846,3449203),(850,1116972981198831736),(852,1396146124410241031),(853,127008023109834),(854,1053922586415644778),(857,136355549462640),(858,66528171884636),(863,1085496716705276043),(865,66528171925611),(866,420),(867,424),(868,136903694655602),(869,297137346941367964621597106216),(870,75264635322574959376261330),(877,136350046027809),(882,923349534779777160),(884,8523377665534265466995),(886,986407080079966322),(887,684627416971264024),(893,9003029041347177382002),(894,972895729294139506),(898,65289410557456870878118033),(904,1053963273782313099),(906,126454307012641),(910,470967413034733159802024464445375066095622),(913,15436406921),(927,819735405792378934),(930,8486470663288824971398),(931,65289705903524282327285908),(934,981864992377716826),(936,108208048433055081740124230),(938,9150670554527931367533),(940,9187460451637516640371),(956,8080367507011749019670),(964,4462667441651496664702395689869452),(966,8670987648570161209459),(973,111230030895630445860749342),(979,136351656935452),(981,103367400792108542871592982),(984,4169446096402129764431),(988,1103501769634365555),(991,481935193277063238),(997,1121516168143847539),(1002,792720405232156705),(1009,1121528813870030962),(1010,9187577556224219463794),(1014,1058472919313989746),(1021,129206509478033),(1022,3449209),(1026,134704738500723),(1027,1121520564311597170),(1028,1117005965138223182),(1029,5792966772361025167496),(1031,15200662114419358433312),(1032,5906235424),(1033,8338910223695174844530),(1036,594245071879327059109264850984),(1037,10604380193),(1038,1058466873409683663),(1039,13893189703),(1041,1058472919582457970),(1042,21475098641),(1044,1058472919582482546),(1046,136354072559709),(1051,1360143716006101034),(1053,428),(1055,856755455849084218238610710554),(1056,1049465171377447046),(1059,1116972981198831730),(1061,118211527385238),(1063,136904768675993),(1064,59378996871197),(1065,846820805547246032212413587474),(1066,129206643695786),(1067,3514721),(1068,63225609928730),(1069,25502318683),(1071,7969808679346547925128),(1072,846853145309220565352855535686),(1073,8634067138824910782578),(1076,716156463526002742),(1078,1049465170840576134),(1079,7896026205551691227270),(1080,1121528814205796553),(1081,876594),(1082,1117010367546597430),(1084,3416445),(1086,972895727683526770),(1087,8043748777478558138458),(1089,1058473471284396146),(1090,3416411),(1091,127008023118031),(1092,136904768389235),(1095,8633787858466026315806),(1096,1040455772025569414),(1097,16107421840),(1098,981904029939548275),(1101,118211795427475),(1103,8154429267762761384050),(1104,1035945575932190859),(1105,3481969),(1107,131957301846188),(1108,129207314800711),(1109,127007553347719),(1111,120410080493651),(1113,118211460325511),(1114,136351656837153),(1115,8523413693780991590534),(1116,8670956121169920614514),(1117,108207753172555520635887714),(1118,14316033543265350631458),(1119,1116979576859156510),(1120,136355146186807),(1123,16644243511),(1127,1058472916428152946),(1129,132505044328583),(1130,1612345298024710199),(1131,129207784546474),(1133,129207784136843),(1136,13825720464),(1137,119856968712225),(1138,720663362091008139),(1139,7969714102104837243027),(1140,986407080079573106),(1142,129207784521866),(1143,59380809154586),(1144,172631043530778),(1145,13208332681419566997559),(1146,968391028141899890),(1147,8117288054694178029595),(1151,193519885656144),(1152,1121528813869301792),(1153,213862662881379),(1154,63779392733266),(1155,1058466323049865370),(1157,208914793455708),(1158,1117012560395837527),(1159,9187564044872695849074),(1161,7718395957),(1166,544759510679432752772762665098),(1169,1040455773166624934),(1171,8523413693231168536710),(1172,1058466323049431179),(1173,486447589735653418),(1174,27649736796),(1178,63229099696154),(1179,1058466322915647686),(1182,119857371389982),(1183,120410617782426),(1186,8121114716),(1189,6107578442),(1195,1121528813870252208),(1196,132505110650929),(1198,3221569574),(1199,1040449725517127830),(1200,990912328639283339),(1201,13960339531),(1202,1121528813870096557),(1203,1085494518957400233),(1204,1585333594590093344),(1205,126455716831366),(1206,393245),(1207,6107168799),(1208,5905842205),(1209,6107627552),(1210,8892398124196998905888),(1212,7717969946),(1213,63779258589276),(1217,202317723697231),(1218,1080993112984207494),(1220,1121523315976364201),(1222,8560329705974331457736),(1223,1040455772629557383),(1225,129206576603275),(1226,129758143275051),(1227,544998783005163552),(1228,8486430102296889712670),(1230,8634098657974585278602),(1231,3506207),(1232,1058466873409683661),(1233,12322934004626561294410),(1235,262473514573395310948597170186),(1236,132506923425997),(1238,136905573965977),(1239,1612416766616289350),(1240,8707921672962785788108),(1243,1121528814205984976),(1244,63777849147424),(1245,62128313196576),(1246,1450016),(1247,299615947582513081169580752914),(1250,48384350666774),(1254,1080993118353596618),(1261,1657386792460812367),(1262,16711876725),(1265,972895731106177177),(1266,1121528813870252205),(1270,972895730301067417),(1276,968361891486449817),(1277,9187564045425672847533),(1279,884828),(1281,1058466873409249419),(1283,4462667441652123926058495919726737),(1284,1085496717980950733),(1285,968389381894381703),(1287,136904768463029),(1291,127008761258150),(1295,63475173277808086433841299),(1299,972895730904850567),(1300,1414258938069041178),(1302,1085496168560664777),(1303,846853145309220564801958363154),(1306,1585333595462623264),(1308,1044962122311057576),(1309,16711065689),(1311,1085496718383489169),(1313,1085496717980852429),(1316,1058470171004977307),(1317,1121523315976560841),(1321,136905372786904),(1322,136905372664009),(1323,208923921154140),(1325,1058466323519627465),(1326,517964540790104090),(1327,1612416773058781222),(1329,136905372663977),(1333,130306826453197),(1337,129207314809039),(1338,1585333595127021600),(1344,136353267253279),(1349,1103511116020621519),(1352,208915330392156),(1353,132506990542880),(1354,9150666051479267508390),(1356,8892262983769364078737),(1360,130306088231117),(1361,1058460275534569670),(1365,136354006221005),(1367,103916064104594),(1369,132505849684173),(1370,1666430276136091730),(1372,119857371906075),(1373,127007486197895),(1375,1630361895557480459),(1377,1044962121035997319),(1381,1040449725315375251),(1383,129207314800841),(1386,720663362091008147),(1388,409642),(1391,1058472370632253579),(1392,66498926925102680015872140),(1395,14026506272),(1396,50033685037088),(1397,9150404803113427607606),(1398,136349106503711),(1400,70730204169238078947467402),(1403,63779392602162),(1407,132505044336785),(1408,25502122037),(1409,1747451634491203618),(1410,1819509228529131554),(1415,128103306305670),(1418,120960977551507),(1419,62129386946608),(1421,100065222451254),(1423,11585672299654677758072),(1428,86871888756769),(1429,14631010397),(1430,1085497266461343889),(1431,8634112154473641828406),(1432,193520154116128),(1433,8154447287659701821638),(1435,990912328102027403),(1436,124806650757288),(1437,8120926240),(1438,8892141388778314014750),(1440,1121528814205984944),(1441,1080983764852793371),(1443,1121528812259319953),(1446,199018853261410),(1447,66496823744058005826723980),(1452,968374535332282392),(1453,981871585554333726),(1455,119856431841313),(1458,1053941280395296874),(1461,1035941176207327271),(1463,9187564043226314096808),(1465,128655074705451),(1466,128652524994593),(1467,72544220164525770350887084),(1469,1117019163639873575),(1471,1085495067438088337),(1475,1396163716931960851),(1477,199019188805730),(1479,8855373998671816433804),(1482,129207314800721),(1485,13872496542762075299913),(1486,91284746525816695933976616),(1487,57181517660198),(1488,50180425894264476946820392258879422498),(1489,12765628834200420999199),(1491,1058466873409659027),(1495,463919145969901590),(1496,119857371365409),(1497,1085496717511090321),(1498,128653464518689),(1499,8117378128336596975764),(1501,136905574195431),(1502,1400882),(1504,1085496717511073962),(1508,432),(1509,393248),(1510,176479334227994),(1511,981897979068268571),(1512,7584178268),(1516,8117414156033902870561),(1517,64987511238522682488291475),(1518,1441288232415395872),(1519,131955221053552),(1521,128653061865505),(1522,119860592615502),(1523,12618036865563303231567),(1526,206716307021912),(1527,7674768860558251925640),(1529,66498483964537087903039633),(1530,39216688545572550453213172169052496012),(1531,66196547657538609962229900),(1532,6678442016945168629896),(1533,136355146301483),(1537,10470162465),(1538,6174736416),(1539,56825306493165181198278796),(1541,16107307040),(1542,136353267761230),(1543,1116992775227015336),(1544,7969952794534623781014),(1545,9187437903399454187670),(1548,136350046289950),(1550,128657491050589),(1551,136355146809450),(1552,876570),(1553,981884777949028379),(1556,136349106503713),(1557,10604478497),(1560,1121528813870227632),(1563,10604445729),(1565,7181099056),(1566,74961075593972016821092472),(1569,66526292607008),(1570,1022435325195247754),(1573,74961481197161656525832312),(1576,720663361889706119),(1577,1040455771018895529),(1578,8670987639219748421766),(1582,9150666050924947570721),(1583,131951999451169),(1585,8121114715),(1590,131953677172766),(1591,113260301500449),(1592,126454441230369),(1593,711649014735487009),(1597,1035945575932018763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45416a867b02d1 0x5a60998c2b0266 0x16da16ac1170bd1 0x140227cc3250012) (w 0x124c21e416982d2 0x212c1b2443d864a 0x10f401484bf0592 0x156a164c4f9064a)) (q (w 0x4bc2278325001e 0x5a416486ab02d2 0x17842624169864a 0x2ca424142c9819a) (w 0x93c0d788a70912 0xdc42fc856b08b2 0x29cc56f84b308f6 0xc94007844b0a3e))) (q (q (w 0x4cc097804f02d2 0x6b445043658a02 0x5a428083650962 0x172408a8a28887b) (w 0xd940b485011792 0x140408a843d12f2 0xecc1f5871086cb 0x4bc5948175087e)) (q (w 0x4cc0b486ab10de 0xc9441181670012 0x25e41b28501009e 0x5a428081150112) (w 0x147c292885082eb 0x13c08a89350e6a 0x1c940ba836b06e2 0x4bc384832502d2)))) (q (q (q (w 0x11a1f5c5010266 0x4cc08a83eb1842 0x17a21f5c50106ca 0x5d408a82e716e6) (w 0xd9435584f107d6 0xb9e0b48501064a 0xb241cb84971039 0xdbc15c8115019a)) (q (w 0xfac0ba836b06e2 0xb9c0b486ab09e2 0xb261b28501064a 0xb24621859f0ef5) (w 0x134423d84ef1516 0xb9c225851f10aa 0xdac278837102ea 0x13c1b286ab06de))) (q (q (w 0x5a619281690a02 0x6740b48ba718a9 0x114a0bacb1502d2 0x8e405642c98772) (w 0xb9e09783d6815b 0xc96172833b0c49 0xbca1b2c1f706d1 0xc3c55f436981e2)) (q (w 0xa34022828e861f 0xf6413585e4808b 0xfae5e6829c86df 0x1a0221ec3e50b75) (w 0x3540e4444b895e 0x11ee59c8522889f 0xb4a212c2ef0849 0x2c5c407840d09c2))))) (q (q (q (q (w 0x183a169c2a71376 0x34a058c4f50162 0x117c35a40d38822 0xf9425e85ba8913) (w 0x9040f381eb0aca 0x7ac0b544938322 0x172414785e903ce 0x12bc51c428f9792)) (q (w 0x12fe08f839c892f 0xf5a167c2cf01f1 0xef408443d7863e 0xb601683c68213) (w 0x13e620488950815 0x188c217827b1851 0x13e4012802d0a03 0x4ac14b80890016))) (q (q (w 0x59c07681651806 0x140e5fc824e805b 0x442280c5010111 0x59c01285010182) (w 0x222060c19f11ea 0x60436f419f84f6 0x102421788b48a03 0x300c095802d0182)) (q (w 0x3b41798165052e 0x59c07681d102ce 0x9dc3e6828e805b 0x1fa060c08904f6) (w 0x30228ac087069e 0xa5c016842f002e 0x59c0768165022a 0x12c42bb402d8d36)))) (q (q (q (w 0x14660168c368183 0x146407181d11035 0x2fba28cc02d02ce 0x3f4615881b005e) (w 0x30dc28c802d02ce 0xb440d453d805a 0x150c0178c368a87 0x86c3484543805a)) (q (w 0x59c16d851518e2 0x10bc36d854306e2 0x10a42018c5f01fa 0x14f440d8c370a32) (w 0x282c61b4545805a 0x10342a44547805a 0x1084637842f0db6 0x1464214840318be))) (q (q (w 0xb429e881b186e 0x2cc08985148abb 0x150c0b3813d029e 0x2440d834f1856) (w 0x3f4005853d02c2 0x4f60168c370a32 0x17e42be82591209 0xe5c2ae8c71027a)) (q (w 0x1b6c0b085450a8e 0x10a420180fb085e 0x14f440d8c370a32 0x77c044413d805a) (w 0x13742a381cb072e 0x166c63884e105b6 0xa9c353857d0a92 0x317c09e891d0bf2)))))) (q (q (q (q (q (w 0x108407d834f18de 0x10a407e86db0806 0x14642068161085e 0x14f461b8c2b1036) (w 0xb60b38009005a 0x3ee1dd812d08a1 0xb407d8b3718e5 0x2ef402a40fb9856)) (q (w 0x90440d8c2b00ae 0x20202ac02d18e6 0x15404480e51096 0x5b401b805702ce) (w 0x5a444f881b186e 0xb4639812f01f6 0x3f438240559856 0x15406c80af02da))) (q (q (w 0x30ac61b80fb08e6 0x2cc08940559036 0x3ee02b814102a6 0x20403f82f11666) (w 0x2fdc07e80f9006e 0x30dc0b38057063e 0x10e209ec81b1856 0x54e239816d006e)) (q (w 0x54c0a8825b176d 0x31cc05783bb17b6 0x30dc0168167027a 0x154161881b1856) (w 0x8ca02ac02d1856 0x1a6a09ec0e70262 0x54602a816713f2 0x544099812b0381)))) (q (q (q (w 0x1560168055027a 0x278c21781790f4d 0x4ec054869b052e 0x37c0b3816500aa) (w 0x4544bc413b8d36 0x546210836a827b 0x14941538b2b1259 0x20401b80f906ae)) (q (w 0x1c643e0848682a7 0x17a4610819300f6 0x3e41a6851f07b2 0xabc0a9884b0806) (w 0x15415e813d11ea 0x14408a82970112 0x4ec0b2804f0092 0x59c34d80df1806))) (q (q (w 0x14620683aa8093 0x4ee06f809910fd 0x4ec0b384291821 0x54e04c88e2827b) (w 0x4f60248055027a 0x4f428480df02a5 0x1ab209ec04900aa 0x17a41f381ed0ff6)) (q (w 0x14240b281c9022a 0xf9a0e0c02d02ce 0x70409d842100b6 0x77401c413b80aa) (w 0x1a6a01cc081010a 0x59c01c41c181be 0x12402f82ab005a 0x77e0938b4e83bb))))) (q (q (q (q (w 0xd5c0f685251255 0x182446b83310d5a 0x77c3a6819d0332 0x4ec02a802d02ce) (w 0x1ab2119c05f0a12 0x66428e824110e6 0x49c1a34259833a 0x195c04d835104b2)) (q (w 0x22401681dd0466 0x4ec0e08509052e 0x49e0248055027a 0x14745b282271875) (w 0x69c0d281a30cd2 0x224016819d0332 0x54a09dc509052e 0x100c1a6813b03be))) (q (q (w 0x17c093834b0686 0x15409e81c102ce 0xbdc08841278092 0x26415a80f901fa) (w 0xb40b381c90e9a 0x4f40e0850900aa 0xfea093c1270092 0xb40b388e515aa)) (q (w 0x12409383c501be 0x49e55c89788093 0x22145d1893d0881 0x4ee1b0830b0c7a) (w 0xd2c1a78b4f078d 0x504639413d8562 0x3e415183b1016a 0x30ac0168167027a)))) (q (q (q (w 0x54e61b80e51036 0x1b6c4a280711279 0xf1c158839314a6 0x2ed402581530152) (w 0x1545d883710276 0xb416f82b918de 0x12461b80e505e2 0x1efa09dc3fd072e)) (q (w 0x31bc02a8bb106e2 0x12a0a9c0490572 0x1b6c0a98bb518c6 0x39409d8407085e) (w 0x12402a8bb1186e 0x4ee178802d05be 0x4f609e80a9078d 0x4ee09d80490531))) (q (q (w 0x1ec449e811f11dd 0x12c5da830b0a4e 0x152463883971762 0x10bc36d840d18be) (w 0x59c205813d186e 0x10a440d84031856 0x67a09ecc3701fa 0x31bc02a813d01ca)) (q (w 0x30dc21786db0276 0xebc202413d8092 0x66647b897882a7 0x54c0b3840507ba) (w 0x27b40448403016a 0x206c6158057186e 0x14bc1e98424833f 0x11fc1138b170936))))))) (q (q (q (q (q (q (w 0x1cbc39b893d1306 0x1a342c2859500e2 0xdc41f882a70cba 0x27b407f8c6f1762) (w 0xb4639819f186e 0x15409d8049027a 0x67c06c8408833f 0x12461b813b027a)) (q (w 0x5cc2b385168277 0x4f44ee847e827b 0x3f41d58bb1005a 0x30dc40d8387071a) (w 0x4ee09d804900aa 0x124016803b0531 0x67e1de8406827b 0x4f6024813d0db5))) (q (q (w 0x25ea0e0c5c10791 0x2a642d18c5f0af6 0x17cc5da80350022 0x30ac61b81671326) (w 0x67a0eec4591036 0x1b240ee8c7301b2 0x30dc217802d0136 0x10bc06c88e6833f)) (q (w 0x5142c785e283bf 0x31cc4c981dd00b6 0xb43ac840103be 0x30dc217881b1856) (w 0x169a0eec19f02ce 0x7742e8858910da 0x30dc217802d033e 0x1f2c31a884e833f)))) (q (q (q (w 0x1c141e041dd885e 0x364057889b0e8a 0x206c615802d03ba 0x2fca0eecc37085e) (w 0x226c20380f90152 0x1d420efc0d9015e 0x101c20487b90572 0x4dc13181128467)) (q (w 0x19cc11981010bc6 0x2145da84a70d8a 0x31cc02b89930be6 0xb40ee875903be) (w 0x10bc638881b1856 0x4f40b3819f186e 0x77602a80490276 0x82c05a807701f1))) (q (q (w 0x3ec008815704fa 0x21401a80370226 0x59c63980570be6 0x1de40d8c2b186e) (w 0x8ce06c826103bd 0x1da12cc1130109 0x67c0ee86c90466 0x206c6158055005a)) (q (w 0x59c09d8c37085e 0x43203bc13d0092 0x4f605780d902ce 0x10bc0cfc9450db5) (w 0xd14031809b027a 0x226c024805501f2 0x1c1209ec45900ee 0xf3c1d441dd885a))))) (q (q (q (q (w 0x19fc22284470a1a 0x149441d833f0cb2 0x2ed4198830b06ae 0x22c00784c7119e) (w 0x8ce6378bb1022a 0x20fa130c5250911 0x9f641d86410cb2 0x9f2151c9790111)) (q (w 0x8cc1308357060e 0x1b6c2058c6f0572 0x4540548acb1762 0x17c0ef814f085e) (w 0xfc40ee80f9027a 0x4ec024805502ce 0x2bc03b889b01b2 0x12461580491036))) (q (q (w 0x169c26a82a28153 0x11645d8811f033e 0x1dc02a83ab0136 0x1384218413d8092) (w 0x138c62f844d0b4e 0x116409e89450db6 0x1541d5809b0dd2 0x101a09ec04900ee)) (q (w 0x2d41e385f30202 0x101c60883c6833f 0x30ac02a816701ca 0x662072c0490152) (w 0x4ec02a8167033e 0xb40548c7300ae 0x4f4024881b1856 0x54a072c0e50112)))) (q (q (q (w 0x1494477415387de 0x54c07c83570333 0x441858263021a 0xd401b8207176a) (w 0x13c04080851046 0x53c1068137022a 0x1545d8813b02ce 0x15c03b83ab18de)) (q (w 0x30ac01680a918e6 0x39409e80491036 0x4ec0b38258809f 0xb40548c7300ae) (w 0x30ac02780b31036 0x82c5fa40e58092 0xd401b801101f2 0x2d40728081010a))) (q (q (w 0x15c09e804f0166 0x59c615881b18e6 0x4ec0248055005a 0x59c3c440118152) (w 0x2512027c81b1856 0x10bc36d808588b2 0x13c1af80630136 0x15421680770276)) (q (w 0xb40548c7300ae 0x124008881b1856 0x39622c8a90809f 0x21e407280fb140d) (w 0x206c6158167067e 0xd5c185819881f7 0x5041068bb5022a 0x15c5d8809b0096)))))) (q (q (q (q (q (w 0x26e637881b1856 0x30ac02b820d06ad 0x51c07d41379036 0x41c04d8261026e) (w 0x13c2e28081020a 0x31cc07c86db00ae 0x10bc615881b1762 0x2a40088429085a)) (q (w 0x12402a802d02ce 0x30dc03b84c70276 0x9e41aa40118092 0x10bc4368408805b) (w 0x1bbc607884f16de 0x89c10e8669039a 0x63431b819d0022 0x6940d181a70c12))) (q (q (w 0x44095874d1796 0x1cfc0c2802d02ca 0x297c2044049852e 0x303c377842f109e) (w 0x19cc016873f04f2 0x68c0d281bf0d8a 0x12445b865b034e 0xb614b873f033a)) (q (w 0xa3a024c4b9051d 0x19cc02484cb096e 0x5c0df82770d8a 0x6140768165022a) (w 0xf4c21b4049805a 0xe740e28b0106ea 0x117c14a897310b6 0x13e19f8879066a)))) (q (q (q (w 0x44024876d0ed2 0x4ac08a82f3052e 0xb40c280ed02ca 0x30741858be48093) (w 0x196408a8443088e 0x59409582f31076 0xb6c2058397030a 0x30843da405581da)) (q (w 0x594095811500aa 0x1eca02ac18501da 0x154027c795009e 0x59408a812b0022) (w 0x15607682f3030a 0x12a027c011009d 0x15402782db09f2 0x59408a812b0092))) (q (q (w 0xb407682f3030a 0x12612d814c805b 0xb601680e70391 0x2da01cc3010071) (w 0x169a027c18502c2 0x15442d34055961e 0x1de02a807f0102 0xb428482970915)) (q (w 0xffc02780388137 0x37c02b8009030a 0x1dc04d40398a12 0x37c02b8009030a) (w 0x13e01680390a12 0x14e14b801100a5 0x1de0d5823705f9 0x14c02a811300fd))))) (q (q (q (q (w 0xe4027807702fa 0x1424094805701be 0x6140168009001e 0x89c5bf87d8805b) (w 0x307424d40398436 0x1dd43e08757012e 0x20ec42b87970f6a 0x445da8067052e)) (q (w 0x125438e801e809f 0x20ec32c804f0826 0x19c3e087570f2e 0x2bc200fc7b50022) (w 0x12c400f899d05b2 0x140c00b80091026 0x31440958115052e 0x5e438c81670022))) (q (q (w 0x2ed406d8b75005e 0x314408a897917c6 0x59c5f182970eea 0x9a41464009976a) (w 0x4e42dd88bd03ce 0x7e2fe827704ea 0x2f2419f860d0242 0xcfc306801e809f)) (q (w 0xa5c3ba87971792 0x14e3ab87c1176a 0x13c02981b9170d 0x1d5c3cb8bc90c0e) (w 0x2ed414b87750f82 0x13e3da801100ce 0x2abc127825d180d 0x404210808080a7)))) (q (q (q (w 0x5744604055816a 0xcb424c839f0482 0xcfc43c80550282 0x1dd43da804f0052) (w 0x15c02985090176 0xa5c00486ad0252 0x2ed40b3801100ce 0x2f8c5ba81790e32)) (q (w 0x105417d87dc8053 0x4041fb80f90102 0x11540a08397063e 0x2fdc28480bb08a6) (w 0x20ec328812900ae 0x1c6400486ad0052 0x19c5f18b7502f2 0x13e0088bb502ce))) (q (q (w 0xdc417d86650fb9 0x11640b680370102 0x1ab402b8029009e 0x2dd40bc87190012) (w 0x59c008806717c6 0x2dd40bc8719089e 0x1282004cbb517c6 0x119426483f905ca)) (q (w 0x4543bc402988d6 0xeec0738406809f 0x15625289ae80a7 0x23cc136823906b9) (w 0x1d0c1924077837e 0xb4460288110f22 0xfdc2f2803f003a 0x1fe4e2883b0ca2)))))))) (q (q (q (q (q (q (q (w 0x1ccc39483a50e59 0x190c1db40978e56 0xcdc233837510c2 0x3014408864f0c7e) (w 0x2b8204dc6c50d8e 0x14ec4b2858d07c6 0x334148405d80ba 0x29605286688153)) (q (w 0xb7205bc93d17a1 0x4b450f40e78556 0x3b61df824d01ae 0x1d8c3eb80050f39) (w 0x26a03fc07f082a 0xc6207dc7690ede 0x7b45e48101843a 0xe6433641059796))) (q (q (w 0xa0458141078956 0x4a65f687cc8227 0x2c1209bc41b0791 0x23c43bd413b88ba) (w 0x506100891c827b 0x51e3dd82870df1 0xa62028c05100cd 0x20a423d414d82b2)) (q (w 0x12bc00783270ae6 0xb2c27b85a882a7 0x211c126869301f2 0x290c17f83ab02a6) (w 0x5762578967131e 0x166a0a3c3cd028d 0x86c270829d0c36 0x5862be85570aa6)))) (q (q (q (w 0x1ff414e89590b35 0x16b435e86b70c42 0x5862be81610a4a 0x1eec0a38067121a) (w 0x1b741f6866682fb 0x5f41b8838d14ea 0x51e0a380670f76 0x5f65e481011795)) (q (w 0x51c0ae81050f69 0x1c43c787af04ce 0x31ba082c14d12de 0x5cc082414782b2) (w 0x1a4c1258bb6820b 0x233c05781350b66 0x1afc423889111da 0x4d61c688ab095e))) (q (q (w 0x1c40aec67b0f31 0x8bc1c1880e831b 0x10541d580668333 0x19ec3db419f881a) (w 0x4140d3c96f0347 0x11ac24f410582e6 0x107426b41b986e6 0x7160dc827f0b82)) (q (w 0x1d0c23b81131795 0x44e038806b0f22 0x44c0d9c1b31795 0x19ec3f041cd9502) (w 0x1174172886083bb 0x119c5818b050c86 0x2f2c59d82810ca2 0x77e20a8c43133e))))) (q (q (q (q (w 0x1982100cbb315d9 0x5d41b88ac309c2 0x265a103c32314e6 0x81e2be820708b2) (w 0x8041ed8067082a 0x312a100c1cd020a 0x25b438f83170a0e 0x1f840b48323044e)) (q (w 0x82e10081cd020a 0x8360b485070149 0x82c1068b950291 0x52608281cd0402) (w 0xcbc38f8acf02d9 0x5d40318067019a 0xc8c3bd82411576 0x18c17c80668403))) (q (q (w 0x5d2031c32308b2 0x80419180631576 0x80c08281cd0292 0x862031c105039a) (w 0x233c2254149836e 0x73625785750766 0xd9a031c17300c5 0x5b40ba42018596)) (q (w 0xab411e84188407 0xa9c353857d0aca 0x2512105c6c50d3a 0x44c2f4420d88d6) (w 0x2a04038879703da 0x8be26484d68227 0x115a089c0630225 0x5cc089423383fa)))) (q (q (q (w 0xf2420d84d68227 0xa2211bc1b912d2 0x21cc10e823d10a6 0x20ec3288bcb03a6) (w 0x1a9404580e900ce 0x5a42568267131e 0x92e03187dd020a 0x9dc25181e90519)) (q (w 0x2a4262811d0036 0x170c2e4841700ce 0x1b145e482410b8e 0x1f74125877b1076) (w 0x18c25687cd0ec6 0x248c07481968153 0x8ca074c98f02d2 0x119c2cd85ad05da))) (q (q (w 0x1ac4353857d1796 0xd22119c33b054e 0xa141408bcb0386 0x64c56c41c383da) (w 0x123c4e280cb0386 0x8cc1b681ed0572 0x310c51a812906e2 0x19742a084c7082a)) (q (w 0x20ec32882a70d4e 0x3a403380a904ce 0x41403184ad0226 0xeac13d80a08467) (w 0x15f45cd80ea8497 0x310c51a841504f6 0x1a9c32e8541098e 0x8cc1258067054e)))))) (q (q (q (q (q (w 0x292054c1130152 0x5a44c780eb8cf6 0x12b408980a9020a 0x161c3bd423380c6) (w 0x23414e424b8fc2 0x4a430b843f0796 0x310c15386a7082a 0x1ddc0cc82810daa)) (q (w 0x92c153827b0e7a 0x2a40ed80670466 0x44c03184ad020a 0x21cc1da80ac811b) (w 0x53c165805f01f2 0xa9c35880e506da 0x2bc5da816701ae 0x22ac639812d186e))) (q (q (w 0x30ac0b4881b071a 0x2360b9808c8153 0x257a056c05f06ad 0x5a41dc80e9188a) (w 0x1b9c1838afe81cb 0x12945fd80610a26 0x1a92074c0630fba 0x6660b4861f131e)) (q (w 0x2a040cc80e903b9 0x56436d808d020a 0x66608b836e81d3 0x27fc2d7833d086d) (w 0x76e15386b10906 0xa421b86990b81 0x104c20781db08d6 0x45413b82750ef2)))) (q (q (q (w 0x179432e86b10ca2 0x76e06682a71076 0x77a074c0e90299 0x19a119c7910e86) (w 0x134c01c424b8736 0x93406b8bcb04e6 0x1b8445586ad0c3e 0xe60b4870100c2)) (q (w 0x160a027c04f0bc9 0xe40e1819302b6 0x31413384c7050e 0xdc4094804f0196) (w 0x10541538c430d4e 0x414072806700c6 0xe604680e90226 0x13e0c782190eb5))) (q (q (w 0x34072c0ed18e5 0x56401c8c371856 0x4140898169011a 0xa2c1364039829a) (w 0x3a623b8b02811b 0x161a076c67b17bd 0x552082c6b304f6 0xda401d40b5816a)) (q (w 0x4a612181ba8227 0xb320aac2cd0b59 0x16bc2d6828508d6 0x1d0c4048bcb0502) (w 0x15042858a8100e2 0x12fa0c7c2a70d62 0x70e27487bb105a 0x11ac0fe874b0a65))))) (q (q (q (q (w 0x2cec2d6847f050a 0x1ac42be8bcb0502 0x12cc0e184e9054e 0x63c2a080390a16) (w 0x12cc0eb818c831f 0x6360c78039034e 0x63e0f4852d0a1d 0x170403380bf0051)) (q (w 0x8f40dd8348817f 0x3084439811d0236 0x1f743b187cd17f6 0x129c19f867f031e) (w 0xe40c687d70fba 0xa0414281548377 0x2f2c59d86b108d6 0x70e3ab8155854e))) (q (q (w 0x47408d81930879 0x7f40e18c2110e6 0xa0414285ad0976 0x5c1538bcb0d62) (w 0x7020f4c5410076 0x1dcc3b7873d0492 0xa041428699165e 0x19cc235846704f6)) (q (w 0x2cec0e186a70d62 0x7a42be82a70d8a 0x6342a081bb0afa 0x139423241bb8072) (w 0x1f84485822b0a4e 0x1f343b187d70fba 0x70615386b10d1a 0x70e3ec875709cd)))) (q (q (q (w 0x1f4c40c84a70491 0x119c0fe81c30d86 0xa0459d85ad08d6 0x2f2c0e981c10afa) (w 0x1b1435386b10ce6 0x63401c81bb054e 0x6ee10a82d4831b 0x24141cb808508a5)) (q (w 0x1de2042c1150afa 0x3c401d41c182b6 0x33412541c38736 0x66c0f941e98176) (w 0x187c0b483b90062 0x7ce5ca8a748337 0x30f20fec36f0ef5 0x127c20683710dfa))) (q (q (w 0xb04010865f1662 0x1e741b487bb105a 0x47c0fe818d00e2 0xd92010c0390f76) (w 0x17a41ec81d3018a 0x840338bcb0bca 0x1eec08f81fd04ce 0xe62010c18d0f9a)) (q (w 0x197401d8237002e 0x46c3a587af054e 0x2f3a115c11f023a 0x8ae0ac822b0226) (w 0x24412987af0bfd 0xf644b78221043a 0x8ac1338bcb0bca 0x8ae0c680210072))))))) (q (q (q (q (q (q (w 0x34a11bc27b1845 0xa1c39e80910082 0x6413d83d90bd2 0xfc411582370bca) (w 0x1ebc0ef40d38042 0x19c010811f0e96 0x860d9818d01a6 0x34e23a8b051795)) (q (w 0x1a9423883290181 0xb2407881c30e3e 0xee41ef839b0ac2 0x56c03f40c1822a) (w 0x3c608a843b0986 0x99c0788bfb0201 0x3045e48bcb00ce 0x552078c7cd022e))) (q (q (w 0x7dc0d084bd0cf6 0xdec300824515b2 0xaa403f80cb000e 0x1b143398bcb03a6) (w 0x130c13382330502 0x47408a843b0a16 0x56c0d8407f8236 0x12c42ba8577072e)) (q (w 0x3c4033811500fe 0x16b203fc1170182 0x1fa060c4bd0976 0x1fe010818d0072) (w 0x1164206857b1371 0xa7c40e88e90212 0xc42588c450d4a 0x1c43ce81690336)))) (q (q (q (w 0x3042ff40318772 0xa0404880cb83ee 0xf642f481d30d62 0xc45e582a70bca) (w 0x94c065403184ce 0x17a40e986b1018a 0x2f2c15385e507b2 0x99c03f803100ce)) (q (w 0xc6010818d0072 0xe6c07180d90d49 0x12c43d381151172 0x6b40cc827b06de) (w 0x76c3ee407f807a 0x334002879d0986 0x10ec3b187d70ef6 0x19c15386b10182))) (q (q (w 0xe401883d500fe 0x702002c18d0042 0x454002827b10ea 0xc41ea807f00ce) (w 0x1601c818d0042 0x179414080910625 0x7f41b783d90bd2 0x74c35880c1000a)) (q (w 0x6340188bcb054e 0x2ed41b18444800b 0x5cc002402197a2 0xc653183f2800b) (w 0xe629582730531 0x1fe5a189790eed 0x156429a84ff0575 0x100c36e40918aae))))) (q (q (q (q (w 0x24610d82250122 0x316271842b14a5 0x1154529831d03fd 0x86c05840cb818a) (w 0x2c61538617053a 0xc12066c9cd08a9 0x1fb450b80f90766 0xbfc52989850396)) (q (w 0x201c291831d0652 0x36625789890c3e 0x2952071c12f07ad 0x3bc60240f18856) (w 0x8ba080c2a70d62 0x8f407441098f7a 0x2f2c10a8ad90bd2 0x1c43a1879100d6))) (q (q (w 0x13fc4ba887081d3 0xc6208bc45902da 0x2f2c08dc21d042a 0x3a45e4879104ce) (w 0x5360a680e980e2 0xfa42f889610339 0xeb436684070c46 0x169c27d80f882ab)) (q (w 0xeb4167415582aa 0x56e07e84070812 0xbfa0c6c5311359 0x13bc52941999556) (w 0x27c3a3419b8712 0x804483893702de 0x5b409682cb14b6 0x1e603c832302ce)))) (q (q (q (w 0x12bc0e68a0901f1 0x88c10f816a813f 0x1c45b5826c82d7 0xa2c0b5883682df) (w 0x5bc3ca87910f32 0x7a4038806b0986 0x1b142e18115023a 0x1bd2035cbc90bfa)) (q (w 0x116440e89a101fa 0x23a41dc840d180a 0x131405d80bd00ce 0x171c03580710bca) (w 0x654083406b9076 0x3f645484ce817b 0x41e03984110b99 0xecc22940198032))) (q (q (w 0x301451a8050823b 0x101a028c83b10ae 0xb8a0b5c3bb0be2 0x2e1c05e80cf00ee) (w 0x6fc15f88f300d2 0x19cc5e486070a16 0x19ac18140778d8a 0x26c22e835b057e)) (q (w 0x25a46218415146a 0x26a05ec83b10ae 0x11bc2d8409b92e6 0x6562068a2682df) (w 0x25c20d8c4a90ad1 0xa9c358846f01de 0x20445ca8b2a8367 0x70641d8857093a)))))) (q (q (q (q (q (w 0x19a0e1c5250a41 0x22a446a41db8022 0x7a627f80f883bf 0x9604380251081) (w 0x23b444880e70655 0x7de249828c81cf 0x3f20fec00509f9 0x4ac26140fd894a)) (q (w 0x7ac00b83e48403 0x2e1c10c88bd0d4a 0x1d8c56f81bf089e 0x7a10ac7d70f9a) (w 0x1e7410fc1bf170e 0x30a40bc871f042a 0x231c0ee801103b6 0x2f242fe86070b92))) (q (q (w 0x1d8c3e687e10fae 0x235210ac1fd04f6 0xefc50f42238956 0x12ac120825e8457) (w 0x17bc2f3867709e6 0x9dc13a88bd043a 0x17f43e687631796 0x8ce36286731792)) (q (w 0x113c08380170d49 0x25743ce81eb15be 0x2e1c38f829b003e 0x76c61481790302) (w 0x172446382330022 0x1f5c5bd8bc90c0e 0x150413d87630f9a 0x142c13381fd042a)))) (q (q (q (w 0x99c14c41fd800a 0x12f425b8564842b 0x8de0df8b9e8467 0x5645c38181020d) (w 0x31bc3a182c50082 0x6fc47988d5106e 0x19cc5e486070bfa 0x184a020c1db0d8a)) (q (w 0xe5c2668af709c2 0x2ec20484070572 0x19cc5e4860704da 0xc8c101423d8d8a) (w 0x19ec03f87368407 0x1fe259826709d2 0x3b2121c67b0e6d 0x10bc11e407f80fe))) (q (q (w 0x8f608a82b281db 0x302c4bc87030176 0x19ec315827904da 0x2f24303824104ce) (w 0x7940e1407f80fe 0x24f456c894b13fe 0x2ec41cf8979023e 0x2f620e1c24103b6)) (q (w 0x149410889ff08b2 0x79408a851b041e 0x12cc1208ad912f2 0x2ec1a3420f80fe) (w 0x19b41d181b08423 0x6c62e085bb07ca 0x9dc13a81bf037a 0x79c08a821104da))))) (q (q (q (q (w 0x2b644bc80450322 0x1a7410782410466 0x2f2436286070b92 0x1fe285807f03b6) (w 0x99c121806b034d 0x207c46a406b80fe 0x19ec0ef87d2841f 0x1b1433984e9094a)) (q (w 0x13c406f830c83bf 0x1f4c3cc870300ee 0x99c0ef867b04f2 0x1ae0fe806b00fe) (w 0x117c1e982eb0909 0x1edc23f829512e6 0x19ec5e5875b0f8a 0x1ae03582a70d62))) (q (q (w 0x8207ec0fd09d1 0x7940f58019011a 0x317c49e87210432 0x2e1c40d807502e6) (w 0x3f45d881db037e 0x31c40df807718de 0x1ac403581db00fe 0x2f2430385fd054e)) (q (w 0x1b14339883b0cb2 0x1b14339820e8033 0x8410087148043 0x1ac2748323094a) (w 0x14944ca40218032 0x22f44818040811b 0x6fc03b87430536 0x3045e485fd0a16)))) (q (q (q (w 0x1fc03581db0042 0xfe2020c2a70d62 0x112436580c705de 0x14bc13b8275003e) (w 0xde44c188ff0a9e 0x1d4c3e98795044e 0x165401080c10082 0x1a3432e806b03b6)) (q (w 0x2f242e482a70d62 0x860fe883b0ca2 0x41c2f7801d0445 0x20dc0c881eb117a) (w 0x76c0df8b870536 0x19cc5e486070bfa 0x2772020c1590d8a 0x1ecc3fd847f02f6))) (q (q (w 0x5fc02c80410a02 0x3041ac850b0302 0x1ac03f82a70d62 0x31e010801903fa) (w 0x76c28580770081 0x9d4209843681fb 0x11fc47f849b0a5e 0x1e541bc898308be)) (q (w 0x60407e87d30f66 0x1a3432e81db0b2a 0x31c15386b10182 0x1fc0fe80190042) (w 0x15fc242401980d6 0x2d6c4b9847f05d6 0x175c0618125127a 0x9b42dd808f027e))))))))) (q (q (q (q (q (q (q (q (w 0x25e409380450322 0x6fc10e822104ea 0x13a41378bcb15b2 0xa9c35882410466) (w 0x1a745e485c90c0e 0x492010c4b30d8a 0x3bc4b9406b8366 0x1fe15386b108be)) (q (w 0x175c047806b80d6 0x64410985bb04da 0x88413a8979008a 0x8cc5e58ad9043a) (w 0x181c01081590482 0x1b1434e8bc90b92 0x295415d402183fa 0x129411b40c383fe))) (q (q (w 0x1f942d086ff09c2 0x86c2408531031a 0x844d482791796 0x860fe801904ce) (w 0x168c2d3858f0b2d 0x42a063c6f902f6 0x184430588570d62 0x6340f485a681df)) (q (w 0x12cc0e1410782f6 0x123411e89788217 0x27fa093c8e316be 0x90456c894b011a) (w 0x49c22f81db073e 0x13a4085801115be 0x1a6a046c0210966 0x8404689a9020e)))) (q (q (q (w 0x1cb2010c1fd0032 0xe64117408d80fe 0x42e0dc8b87019e 0x9b404785d900d5) (w 0x7ac1098979160a 0x2b645e582750322 0x2f2430382410466 0x49e0ac86c50d3a)) (q (w 0x85209fc0cf09e1 0x87a093c1fd024e 0x181c6388c6f0e42 0x8cc0ed8bc90b92) (w 0x70e362869d0482 0x25e408a82110191 0x181c12081c315b2 0x49c01081731792))) (q (q (w 0x7fc0b1893e8193 0x235415c86ed0816 0x19cc0d683b9094a 0x49e13382990d8a) (w 0x49c13c84350dfd 0x49e13382990772 0x109c5e5807f0121 0x840648019024e)) (q (w 0x14d40e3409183fa 0x1bd436c8107031a 0x17040dc8108824f 0x87409380770552) (w 0x9dc13a80c10436 0x6413c88251796 0xa9c358865d0c2e 0x7f401086c50ce6))))) (q (q (q (q (w 0x99c04884f10192 0x1e44020879480ef 0x11cc1c780ac8083 0x2460838535063a) (w 0x7c0018121051d 0x1c5404887b304ee 0x10407e82a90a02 0x142c0bf818100b2)) (q (w 0x1b143398bc90b92 0xa9c35880c103b6 0x99c064829900ee 0xe010801903fa) (w 0x2e9a00cc1310985 0x9ec0ee401f80f2 0xdec1d185688043 0x9b42f781bd0952))) (q (q (w 0x79c10881a10b76 0xf641468045022a 0x9d430385c90d3a 0x9045e486c504ee) (w 0x76c13d87630f9a 0x131c28584fd0042 0x56a020c00300c6 0xb406f864d1782)) (q (w 0x12a409f849280ef 0x9b4336808f00ee 0x9d40f282130b82 0x1b9c463821d0442) (w 0x4f4412829d15b2 0x8cc13d873b0ec6 0x185c30385c90d3a 0x9041538bc90d8a)))) (q (q (q (w 0x18c263850b04ce 0x1aa2020c0410006 0x79c0d84077819e 0x9dc13a804500f3) (w 0x8cc13d876315b2 0x181c2e4869d00ee 0x76c2858bc90d8a 0x10400184c70482)) (q (w 0x12c1a9831a8083 0xa92013c4af004e 0x28e40d5804b849e 0x27c0a184f7077e) (w 0x1212047c4af039a 0x2f2c3588413081e 0x2461538973052a 0x1eec41687630f9a))) (q (q (w 0x13c4010808f04f6 0x104031864b004e 0x28e2010c2670006 0x12bc0f0888303b2) (w 0x217c06a804a813f 0x5e402c871f0222 0x59c04f827b02fe 0x440cc80630c96)) (q (w 0x10413380030042 0x26c415886fa8097 0x1c7c292857b026a 0x5e404c89ff08fe) (w 0x9ec61487bb105a 0x12bc133804b011e 0x440b380030082 0x14fc0bb40218042)))))) (q (q (q (q (q (w 0x5ac46d81968083 0xac06281ff0196 0x2e40cd84d90622 0xc010804109ea) (w 0xc7452480cc8057 0x22ba015c02b1412 0x90442c8569022a 0x7da025c6c50d3a)) (q (w 0x2f242e4827504ee 0x16612086c50d3a 0x162031c1ff02a9 0x90403b85690746) (w 0x2f2436286070d3a 0xac03184f1094a 0x16613380030042 0x129428f81e50095))) (q (q (w 0x12e02c831d0056 0x12c535839701e9 0xae02c802b094a 0x12e010807f0345) (w 0xa34022819100f1 0x1dc119827504ee 0x1b1430385c90d3a 0x16612081db1792)) (q (w 0xc263850b0096 0x294a015c02b0097 0x117c480406382f6 0x84058800280ef) (w 0x142c02c402b8056 0xc0158059898e 0x69433d80a28057 0xac02581690a0e)))) (q (q (q (w 0x1be405a8b2a8097 0xfac08a890100ee 0x86c10484e304f2 0x27ec4b282fb0666) (w 0x84025819b13ca 0x1c6a025c02b0006 0x302c121802d0366 0x84025867b029a)) (q (w 0x7ac085826c80f3 0x1f1432e86070426 0x2f245e58ad90eb6 0x13c433d815d054e) (w 0x12c133824100f2 0xe5425a8bba80f3 0x1e44f289fb0462 0x6bc00180210096))) (q (q (w 0xae00180590056 0x11c25781d7034d 0x534001802b0a16 0xc015850b008e) (w 0x1edc22f80908097 0x1ac433d80c10eb6 0x75c01384f1054e 0xac1338003095e)) (q (w 0x170411740598096 0x1d6c10e822104ea 0x6e433d8bcb0182 0xa9c32e86b102ba) (w 0x12c02c802709e2 0x9e13380030056 0x3c04e818b01f1 0x6bc15880408097))))) (q (q (q (q (w 0x112c409824f0786 0x12bc0eb8a4b0096 0xca409980cc80b3 0x125c0d4804080f3) (w 0x23b418e80f909f6 0x10625781cd00f2 0x93c15881af16ed 0x12bc22588130786)) (q (w 0x2c00780e680f3 0xa62007c4af00f2 0x4402c800f0082 0x99c0018021004e) (w 0xbc4018400f8056 0x3cc29882ff01f2 0x13d417487e50b52 0x8401584af001e))) (q (q (w 0x22fa001c2670006 0x904439400f800a 0x9e33d87d88043 0x9a015c191009d) (w 0x22013c0030042 0x9e01380030042 0x412018c42f0755 0x169a020c00304ce)) (q (w 0xacc27085710206 0x7439b84cd0452 0xfc1f28475002e 0x1c0c582823f022a) (w 0x17a445e8c0b0436 0x2f2c13c815f15b2 0x1f143e9807b0c56 0x1724339802b0cf6)))) (q (q (q (w 0x99c5e486c50bfa 0x28ba015c0030082 0xc400e84f100fe 0x173c318879900e6) (w 0x2c0c1a48139007e 0x8fc134826b160a 0x308432887030476 0x99c41d827915b2)) (q (w 0x30ec11287c50eb6 0xac33d87d900f6 0x760018041004e 0xc004829b1875) (w 0xdb200ec01d004f 0x965bf838d004a 0x8fc09c402b981a 0x9d45e588731606))) (q (q (w 0x2e1c02283e48063 0x22f407684f1019e 0x8413687570e02 0x181c2fe8267037e) (w 0x9041198bc90b92 0x10613c86c50d3a 0xc1338021183d 0x8402087d0808b)) (q (w 0x512010c003008a 0x2a842ab40419566 0xaa027c107070a 0x1c1c10d8031030e) (w 0x9e45e58bdd0ec6 0x740d680c104f6 0x85435880210962 0xc1538617183e))))))) (q (q (q (q (q (q (w 0x244278402b84ce 0x2c7c41687bb005a 0x30413d8bdd0ec6 0x1ac430b82670056) (w 0xc5e485c9054e 0xa4080402b842a 0x17040df80690216 0x19743ab87d10f2e)) (q (w 0x20ec3288bc90c0e 0x88410e86b10182 0x16615382751796 0x11f42bd80290b5d) (w 0x64c11c826b0b82 0x13c4020805910e6 0x12c413381ad0542 0x7441d86510cba))) (q (q (w 0x1ac406080210056 0x9d45e58221043a 0x1c0202cc003054e 0xfc035404f809e) (w 0x64c11f8b030bae 0x3040278c2110e6 0x2f2c10d82790d62 0x1ed201fc2a704ea)) (q (w 0x1fc3c7404f80fe 0x13c43981930062 0xac0608059007e 0xa9c3588021003a) (w 0x9c10a81590006 0xae15080408043 0x6d41b583070a25 0x2c0c60685ef071a)))) (q (q (q (w 0x2f2c0af8bdd0062 0x11413d87cd0ec6 0x172401084c703da 0xa9c30b8c1f1792) (w 0x9c1338003003a 0x3e44de8c30804f 0x294c5dd8a2d0a62 0x8400e8671095a)) (q (w 0xc6001802704ce 0x14945a0821b1875 0x2419f867f169a 0x99c33884a50062) (w 0x9c0108003003a 0x6740cb80b88007 0x11645738a728013 0x3e200ec32302ea))) (q (q (w 0x8607881ff0762 0x1dda013c00d0075 0xc04480318cf6 0xa5c0028242807f) (w 0x640ce4041807e 0x1cea00cc4e902d2 0x104013c005004e 0xfe01f8297007e)) (q (w 0x19c51a81f31279 0x20ec42b873b0226 0x10600280030e4a 0xdac18387550a21) (w 0x19c6218371008b 0xcfc33f811311a6 0x1c9439d803f0076 0x10439a81ed0006))))) (q (q (q (q (w 0x60c1ea4041800a 0x166001825702ca 0x4642cc81fb0939 0x215c2ed896d08c2) (w 0x2bac4b9406b9076 0x1cf4035870d00b2 0x10400c876d0ede 0x8f437840198006)) (q (w 0x1dec1438c2117ba 0x16615386170006 0x1bc41fc80df09e1 0xdc41b682870572) (w 0x19443bd8aeb1022 0x1dd402c80bb1076 0x6600180410032 0x6145e5821b0049))) (q (q (w 0x209436a4059805a 0x16443a81c080f3 0x185c03c838d1166 0x6542784059854e) (w 0xdc43bd8c431022 0x1645b98775008a 0xcfc00c867f11a6 0xa5c020803f0006)) (q (w 0x9c04440198082 0x22414b80030032 0x24f200cc0030032 0x192c0cf8997040e) (w 0xc392873b0032 0x40924027800a 0x17042ea85d90052 0x8741108b05012a)))) (q (q (q (w 0x2cc44b882811842 0x19c5e5828715b2 0x194442b8371110e 0x1c8441d80511022) (w 0x9c39a81ed0e5e 0x1cec00c819f0006 0xb1c1db4001800a 0xf2c1a084eb0e5a)) (q (w 0x15343328b170406 0xd641b8838b0842 0x20ec32882270e5e 0x1cb2013c2a70d1a) (w 0x191c00f802983de 0x206c0cf80271326 0x1cec2638c2b001a 0x194400c864b03b6))) (q (q (w 0xc39280011076 0x8b42364027800a 0x67c396893d001e 0x1cec40d838d1766) (w 0x64325800103b6 0x9e00280270e6e 0x13840438371162d 0x2a5426d8c53006a)) (q (w 0x2c5c27583e0807f 0x1cc1b883cb0b9a 0x10c19c836b02a2 0x12942898b4d060e) (w 0x30dc40d8075007e 0x59c397873b06b2 0x6dc113833f0cfe 0x7b439b82190036)))))) (q (q (q (q (q (w 0x1cd400c8bc90bfa 0xc3928001004e 0x2a4014401b800a 0x9c41d865103b6) (w 0x206c1c680030e4a 0x640cf801b0002 0x8aa00dc0050e76 0xa60b4864701ba)) (q (w 0x27fc12a852d137d 0xa4396893d08fe 0x8e408a80950036 0x30ac0068ad91842) (w 0x7b4397873b186e 0x1c9400080270e6a 0xc2000c0050006 0xa5c000400d8006))) (q (q (w 0x1ddc1b881608037 0x640cf867b1022 0x114a013c0030ef6 0x5a439f83bf0262) (w 0x11641b888ab01ee 0x67c00080511022 0x6401380030ef6 0x222000c001052e)) (q (w 0x600180010036 0x19c200cc0030d1d 0x69c121401b895a 0xa64019801c804f) (w 0x7612181a70002 0xb842108aa301f1 0x202c0578c13006e 0xcc56f8c7301ae)))) (q (q (q (w 0x206c615801102ce 0x7c0ce4029986e 0x30ac01984e902d2 0x7e00082990052) (w 0x126a018c1730039 0x48c4d383810826 0x29742bf833910ae 0x11fc4a589ff1076)) (q (w 0xc43978737127a 0x76c2858359073e 0xc600e801f1762 0x292c025815318e5) (w 0x7c01884af1312 0x414c80330052 0x3aa00ec01d0022 0x5a414c80010066))) (q (q (w 0x31ec2fb401f804e 0xa64008803318e2 0x400e8bb503da 0x304c0a84027803e) (w 0xcc0b48c7301ae 0xc661b881b02ce 0x2ed45d8811f1841 0x29201bc01f003a)) (q (w 0xdc0b480310aaa 0x4019833f0cfe 0x2ed40f6829903aa 0x392018c01f003a) (w 0x1e6a01bcc3702d2 0x6dc01384db09c2 0x12b4153895d0d1a 0x1cd40f68737044e))))) (q (q (q (q (w 0x1cda013c031003a 0x30ac01b8735016e 0x414c80270066 0x76018801d003e) (w 0x840638581017d 0x14dc07c85b10b5a 0x1d3427f85250a6a 0x1b7435f8b7f165a)) (q (w 0x874110874b0f5e 0x194442b821b044a 0x20ec5e5896f10f2 0x7414c8033067e) (w 0x7e25984e90002 0x4b42f882f504e5 0x2d1c38c81cf022e 0x2f2c37081bb071a))) (q (q (w 0xa6401986ad00c2 0x9e0008169003a 0xcc1c280210b6d 0x5641280148043) (w 0xc1c2fb88250dbd 0xcc1c680150042 0x1494596402183da 0x2f2c23c821b0063)) (q (w 0xa9c30b865b002a 0x129c45d401583da 0x34a01bc6c50ce6 0xdc3a987bd1226) (w 0x9c01080150116 0xa6401982a70c2e 0x5a400f8001003a 0x86c01886dc802b)))) (q (q (q (w 0x2f2c4b7882508f2 0x185c02781ed04de 0x7c00a801d054e 0x2c400040158002) (w 0x1f200ac01d002a 0x130427784e90646 0x46a00fc01d0002 0x2f2443c8bcb0182)) (q (w 0x5600a8003067e 0x101a013c4b10055 0x29ac4db402b8ade 0x126429881450666) (w 0x5a4004824d077e 0x13d421140098066 0x12cc274808c8063 0x23201bc0150002))) (q (q (w 0x7401b89a9003e 0x2a4a00fc0150002 0xa9c30b81690042 0xa6423c8525011a) (w 0x7b43998001003a 0x8600a801f0e6a 0x7c01080270119 0x7e00a8001003a)) (q (w 0x24010c0770e59 0x5400f80b10c96 0x2600e82990002 0x31ca00ac9630bed) (w 0x243c02d853b0026 0x7b400a8107031a 0xcc6388029176a 0x206c5a3838d186e)))))))) (q (q (q (q (q (w 0x17c50781568027 0x124403182d704ca 0x27942ee8a531776 0xe345a3801309ea) (w 0xa6461b8c2b1036 0x240b38001003a 0x4e00682970013 0x1c32006c2970019)) (q (w 0x94292818502de 0x86c11286d5165a 0x561538bcb0d62 0x7603b819b0ed9) (w 0x13a400fc07f0ed9 0x9600180010966 0x5401289a90185 0xc0008009003a))) (q (q (w 0x960b4801e803b 0x9e0508053003d 0x74c10e80ef0c31 0x10343b68ae908be) (w 0x1cfc013887d007a 0x963b782b7004a 0x514386812b0239 0xc422c846f0eda)) (q (w 0x5400d890100ee 0xc00e8b73004a 0xa5c00080130012 0xc004868f0012) (w 0xc0a687248003 0x89c16940098002 0x3a439b872906f2 0x3a2009c0090002)))) (q (q (q (w 0x4a004c0090002 0x4470400d801a 0x342268c5c8027 0x82a00ac0050002) (w 0xfd415c84d9094a 0x13b4034806f083e 0x260c58b834109c2 0x19943468651044e)) (q (w 0x192c153883b06ee 0x1134394872f0e42 0x340ed84150002 0x13b41408ba08037) (w 0x260c0f68b170a52 0x1b1c45185fb044e 0xc226801b176a 0x1cbc390800d0e76))) (q (q (w 0x131c00080050e52 0x340448297002a 0x1463640158006 0x54001800d0112) (w 0x1c8c4b587d4802b 0x2ec41cb89288037 0x194415f87ab05c6 0x12200ec1db1076)) (q (w 0x2ec139825104ba 0x59c46d801b003a 0x31c4615800118de 0x31cc25980030112) (w 0xc1c097855a8037 0x7b421985f71762 0x31cc02b801b176a 0x30ac0008c6f0022))))) (q (q (w 0x6e63886c70d06 0x2fe4128860504e5 0x59c00d80e1005e 0x340448c371856) (w 0x222200dc0150006 0xd41398505048e 0x2bc405837f0e46 0x30dc615801b01ae)) (w 0x54001800d0112 0x37 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207),(1,55),(2,2031647),(3,1805962143481282566),(4,10603462687),(6,1966112),(7,136350046003315),(8,1761313),(9,1294480),(10,2031856),(12,1302561),(13,1080990365010501747),(15,1121516166196936736),(16,75264524642105565422813214),(21,9187451444436650999958),(22,118208171581585),(28,9039927004503162929266),(29,126456119214201),(30,986406528108871734),(35,1040418382992457758),(38,1121528812796190873),(42,1612416774937829446),(46,616566985867926131068355354738),(51,1753174),(53,450409992798076957),(54,504460888599330892),(63,16710852640),(65,75264524660127114853007474),(66,986354846565941275),(68,12214255649),(71,74962293205223457559068786),(75,569518312424578215683681878046),(77,34458075604196274656034848),(80,119309226369078),(85,581898015048859899945064489075),(88,1121528813869490208),(94,2454453844713264616878167260741664),(108,9187537021628080119922),(110,824242854582894622),(113,986401031759044747),(124,14228750536),(125,4178627022984250655067996907028512),(131,1121528812057862258),(135,8486475169634681413782),(148,284757342565075569891080462346),(155,15053088154683460649032),(156,213860313481234),(157,3689767689093164441634),(160,4462669906952847124536984108892298),(163,113254932422687),(164,166037463900202),(165,7674696811760307019912),(182,121510733349021),(184,1630365194696482895),(187,129758144512172),(189,136903761952921),(190,513465336725848096),(198,136903493099634),(199,199018786078765),(217,16710369309),(220,193519348719648),(226,871540013717181823280579084313),(228,716158662482223249),(232,7969714099905612619911),(237,704545),(241,8892371075658583056529),(252,172630640795674),(258,130304208887976),(262,8121114701),(268,166033839439910),(282,11207573546),(296,98968060182643),(299,6715331001493094449206),(339,413),(363,9187564043223227007144),(369,47834259308566),(371,986399382491603083),(372,1121525515335147634),(388,124258908258418),(391,1630361895557521419),(394,986403230916870298),(415,416),(445,1823976541990764550),(446,517972787932479526),(456,71335294367430789385797746),(467,98967590625448),(488,72843573598554318691246220),(506,1540279456911474758),(513,132505379938449),(557,1747451637243011144),(561,481935193746874447),(564,1837523629790265373),(577,6174670880),(598,15705333875),(599,129208120270962),(600,15705358563),(601,15436898419),(625,1121528813870358728),(644,716158662482206859),(665,277331515939561726010775109666),(668,1058458625931321514),(669,1121528812594897041),(710,9187564043225643262066),(736,15089887040847405711394),(740,3547451),(750,136904701452441),(765,3481903),(766,3547439),(769,36272091640008663909163026),(783,1017933924591100018),(799,3481935),(805,1058472916629209118),(808,3514711),(826,3481959),(830,3383659),(831,3416427),(839,10670751777),(846,3449203),(866,420),(867,424),(882,923349534779777160),(893,9003029041347177382002),(927,819735405792378934),(966,8670987648570161209459),(1002,792720405232156705),(1009,1121528813870030962),(1026,134704738500723),(1027,1121520564311597170),(1032,5906235424),(1037,10604380193),(1053,428),(1066,129206643695786),(1067,3514721),(1069,25502318683),(1073,8634067138824910782578),(1076,716156463526002742),(1081,876594),(1082,1117010367546597430),(1084,3416445),(1092,136904768389235),(1095,8633787858466026315806),(1097,16107421840),(1105,3481969),(1131,129207784546474),(1142,129207784521866),(1146,968391028141899890),(1161,7718395957),(1171,8523413693231168536710),(1182,119857371389982),(1186,8121114716),(1195,1121528813870252208),(1204,1585333594590093344),(1206,393245),(1209,6107627552),(1217,202317723697231),(1220,1121523315976364201),(1222,8560329705974331457736),(1228,8486430102296889712670),(1233,12322934004626561294410),(1261,1657386792460812367),(1281,1058466873409249419),(1284,1085496717980950733),(1287,136904768463029),(1306,1585333595462623264),(1309,16711065689),(1311,1085496718383489169),(1321,136905372786904),(1322,136905372664009),(1323,208923921154140),(1352,208915330392156),(1370,1666430276136091730),(1388,409642),(1419,62129386946608),(1421,100065222451254),(1438,8892141388778314014750),(1446,199018853261410),(1452,968374535332282392),(1465,128655074705451),(1477,199019188805730),(1479,8855373998671816433804),(1486,91284746525816695933976616),(1495,463919145969901590),(1496,119857371365409),(1498,128653464518689),(1508,432),(1509,393248),(1516,8117414156033902870561),(1523,12618036865563303231567),(1532,6678442016945168629896),(1538,6174736416),(1545,9187437903399454187670),(1548,136350046289950),(1552,876570),(1557,10604478497),(1563,10604445729),(1569,66526292607008),(1583,131951999451169),(1591,113260301500449),(1592,126454441230369),(1593,711649014735487009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2ed428e85251305 0x133c0f281ed094a 0x463782bf0432 0x85c56c401d83b6) (w 0x15418440258472 0xb8c20683970b4e 0xafc13980bb175e 0x94013c6c70cea)) (q (w 0x268c183801d036e 0x17ec31f86750036 0x31bc63886c71146 0xc006808903b6) (w 0x2ad200dc001002a 0x764938273094a 0x79442a8539171d 0xe7c00e81b70432))) (q (q (w 0x3e419080e31762 0x17ec00881671826 0x76c362869d0d8e 0xc04485dd0002) (w 0x30dc00a8c5f0036 0x224c0068c2b00ae 0x13841bc8b16804b 0x9413884dd044e)) (q (w 0x177416e8c6f18e6 0x317c00d80030112 0x461b8893002a 0x2ec2012c00d0022) (w 0x74053839f0156 0x30ac008800104e6 0xc04480d703b6 0x6bc402401d986e)))) (q (q (q (w 0x21542698b8f0b42 0x6dc10c81e511ae 0x43407c805f003a 0x9406b80af1826) (w 0x1b1c2fd8c2b02ce 0x2242ee86c50d3a 0x5462f801b0006 0x760068c371126)) (q (w 0xbc1398bf904a1 0x59c00581cb01c2 0x137a005c0030112 0x2ed425681ed0292) (w 0x177400582dd003a 0x6c00886c70bf6 0x317c0008c2b1126 0x7600a800d186e))) (q (q (w 0xe9c1c881f10281 0xba446b8989040a 0x59c00080d9095e 0x276a012c0030112) (w 0x8640db84dd09c2 0x1a1433e85fd0d1a 0x2ed40f6800118de 0x38c6394029801a)) (q (w 0x5c42528bb10c3e 0x4416e80291716 0x463780030112 0xc60068bb51856) (w 0x45434b85c90525 0x1b9410d83150a96 0x263427087d50102 0x17c000801102ce))))) (q (q (q (q (w 0x9cc11c802f1856 0x2240e58c3701c2 0x134401440338006 0x129401c8b4d0b42) (w 0x3462f8bb50a4e 0xcc2ce86fa8053 0xbc0888029131a 0x149c01881cb01c2)) (q (w 0x17c0128bb503da 0x742ee818d01f2 0x59c0008c371856 0x6c00180890022) (w 0x224c006801518be 0x2a42006c00d0032 0x565e582810276 0xcfc43c872f0e42))) (q (q (w 0x1cec41d885712d2 0x6e00080050e52 0x100c62188f500cd 0x6c043800d06e2) (w 0xbc0708bf9167a 0x1c9439d800d0076 0x5200ec003000a 0xa9c42b86b112d2)) (q (w 0xc0be40159076 0x11c0f680050e5e 0x3064002801d0036 0x62460c401b800a) (w 0x4e00980050036 0x120c6028373026d 0x8742e0896908d2 0x2f2c42b8281050a)))) (q (q (q (w 0x1cbc390873b1076 0x1c2400080050e52 0x11a2009c0050026 0x1a4003401b8b82) (w 0x2f9c04980d10ba6 0xc41d8baf0ca2 0xec20a801703b6 0x1c8400187250e76)) (q (w 0x4c0ed80010e52 0x30dc07f80050e66 0x8d449340078026 0x45da84ad03da) (w 0x129404240178022 0x14940fa81f902ee 0x8342d6893d0a66 0x5c285800f128a))) (q (q (w 0xa6c14082850016 0x1ac4390873b0a82 0x30ac5e485c9054e 0x2e00680051036) (w 0x1bc2fa809506f5 0x2e744398c2100d2 0x11c0f6829b050a 0x1c8439d80030016)) (q (w 0x1ca45e485fd098e 0x1c0098001000a 0xaa002c013186e 0x2d64217804d021e) (w 0x8740e240078dd6 0xa0c42b800b9796 0x1cbc390800f9076 0x1c9400380010e52)))))) (q (q (q (q (q (w 0x3400280090006 0x280c06e8c12800f 0x295c52a845901f2 0x4a2009c78d02f6) (w 0x21cc1be8017861e 0x4c39a888f1226 0x6cc37587090312 0x1cb410e8221038a)) (q (w 0x34259807f1796 0xc392872f0e42 0x19fc15386b10cba 0x266403286d1067e) (w 0x1ccc0008729000a 0x4e004800700ce 0x84c207806d0999 0x5f404d801d8372))) (q (q (w 0x150400180131796 0x1ccc394872f001a 0xa9c32e80671332 0x2400386c70cea) (w 0x2c400640078002 0x82009c005000e 0x100c2c683e310c6 0x1943688b3d12ae)) (q (w 0x1ca4009864b0fc6 0x3400080070012 0x29541734007800a 0x1450488ed02f6) (w 0x1c40a34009801a 0x3e2009c001000e 0xca452a80dd1826 0x59c504800902f6)))) (q (q (q (w 0xc0448c370966 0x1400980071856 0x28ec42d4009801a 0x1ac40088bb1012e) (w 0x21ca008c001054e 0xdf4489818f002e 0x440048bb5111e 0x266439987290e5e)) (q (w 0x4009833f0cfe 0x26002800703b6 0x283c059805f02ad 0x294c44484e302f6) (w 0x59c61b8c2b0bba 0x3400484f5000e 0x78c16b4009800a 0x5da008c7e300ba))) (q (q (w 0x14d429d8a3f00aa 0x19d415f818d020e 0x31c40008c6f0d8e 0xc0448c370022) (w 0x1440d80091856 0x1c0ed800d02ce 0x2cf4011814a802f 0x201c0138bd918e6)) (q (w 0x76c07184730c3e 0x17c15580030112 0x206c006838f1856 0x180a010c00118de) (w 0x845d8885b08c6 0x21cc08a8239012a 0x5c5da84b11842 0x31c400982a70d62))))) (q (q (q (q (w 0x31bc61b81070022 0x22440d80091856 0x1654003816703b6 0x340008003000a) (w 0x1da400a877a800b 0x4001873d0ede 0xc3478005052e 0x21a40e44007800a)) (q (w 0x29540b640098e7e 0x142402b83d1029e 0x284003800d0012 0xc00282570306) (w 0x6403286d5003e 0x43b48007000a 0xa0c00540098006 0xa9c32e80090de2))) (q (q (w 0x143b7873d0032 0x2600180010ed2 0x1406d818303a1 0x43b480a11636) (w 0x1bc2004c0090006 0x1dbc3b48009001e 0x6400080030e7a 0x260028297000a)) (q (w 0x1c00481b30e19 0x1414b80030112 0x116c1d08138800f 0x21d415f8a3507ea) (w 0x25a458d802d00ce 0xa9c41d865d0ca2 0x1da43b7873d0eda 0x26001877b0002)))) (q (q (q (w 0x19c43a82bf01f5 0x14004843b007a 0xc0008769000e 0x874140801a8013) (w 0xdd44b68c050442 0x1cf401e88751022 0x1dec00087690ede 0x1c00180090e1a)) (q (w 0x1cf4035876c8017 0x2c007c0030ede 0x1dcc00180090e1a 0x2600282970006) (w 0x23c3ba8b730179 0x43b4876f001a 0xf4033843b0ef6 0x2600480070006))) (q (q (w 0x1c34016887512e5 0x243b6800f1636 0xc0008769000a 0xc3478005052e) (w 0x7407d4009800a 0x2f2c0be88570cea 0x1dcc41d86c7057e 0x2243b785410106)) (q (w 0x19c21d80010ed2 0x1c0048003007a 0x1dbc0be4001801a 0x1c0008b730112) (w 0x22403f40018006 0x43b680090006 0x282970006 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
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
  have u93 := (R u29 Z1447 29)
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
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
  have good : Claims4 f s2400002 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1107 82),Z2205,Z3559⟩,⟨(R Z401 u71 71),(R u32 (R u28 Z1407 28) 32),(R u63 (R u48 Z2388 48) 63),Z3805⟩,⟨Z593,(R u98 Z1840 98),Z2691,Z3935⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2028 48),(R u62 Z2972 62),Z4083⟩⟩,⟨⟨(R u65 Z116 65),(R u32 (R u23 Z1187 23) 32),(R u48 Z2241 48),Z3619⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),(R (R u48 Z2460 48) u64 64),Z3848⟩,⟨(R u29 Z637 29),Z1888,(R Z2751 u125 125),Z3961⟩,⟨(R u18 (R Z900 u2 2) 18),Z2077,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4116⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u29 Z1248 29),(R Z2297 u61 61),Z3686⟩,⟨Z522,Z1764,(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨(R Z694 u30 30),(R u34 Z1922 34),Z2859,Z3991⟩,⟨(R u23 Z936 23),(R Z2111 u97 97),Z3328,Z4143⟩⟩,⟨⟨(R u23 (R u7 Z308 7) 23),(R u82 Z1331 82),(R u48 Z2333 48),Z3760⟩,⟨Z546,(R Z1796 u97 97),Z2647,Z3913⟩,⟨(R u95 Z756 95),(R Z1979 u55 55),Z2932,Z4012⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),Z3463,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u82 Z1114 82),(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨Z405,(R u28 Z1418 28),(R u63 Z2396 63),Z3816⟩,⟨(R Z612 u92 92),Z1854,Z2699,Z3940⟩,⟨Z814,Z2043,Z2994,Z4097⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1196 32),Z2253,Z3635⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),Z2511,Z3860⟩,⟨Z646,Z1898,Z2757,Z3969⟩,⟨(R u82 Z906 82),Z2088,(R u62 Z3194 62),Z4120⟩⟩,⟨⟨(R u65 Z225 65),Z1265,Z2307,Z3706⟩,⟨Z529,Z1777,(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨Z710,(R u98 Z1938 98),(R (R Z2880 u55 55) u64 64),Z3996⟩,⟨Z953,(R Z2116 u97 97),Z3339,Z4147⟩⟩,⟨⟨(R u23 (R u7 Z316 7) 23),(R u28 Z1343 28),(R u48 Z2342 48),Z3765⟩,⟨Z554,(R u34 Z1802 34),Z2656,Z3918⟩,⟨(R u32 Z780 32),(R (R Z2007 u71 71) u119 119),(R (R Z2938 u59 59) u61 61),Z4038⟩,⟨(R u29 Z1032 29),(R u98 Z2160 98),Z3489,(R u29 Z1032 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1121 82),Z2226,Z3595⟩,⟨(R u1 Z420 1),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R u63 Z2402 63),Z3829⟩,⟨(R Z616 u92 92),Z1874,(R (R Z2724 u55 55) u61 61),Z3949⟩,⟨(R u18 (R u1 Z836 1) 18),Z2056,(R Z3016 u126 126),Z4106⟩⟩,⟨⟨Z175,Z1224,Z2265,Z3642⟩,⟨Z488,(R u98 Z1739 98),(R Z2537 u97 97),Z3873⟩,⟨Z657,(R Z1904 u97 97),(R u62 Z2768 62),Z3974⟩,⟨(R u82 Z912 82),Z2094,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4126⟩⟩,⟨⟨(R u65 Z238 65),(R Z1286 u93 93),(R Z2324 u111 111),Z3722⟩,⟨Z533,Z1781,Z2623,Z3897⟩,⟨Z720,(R u98 Z1948 98),Z2904,Z4004⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),Z3424,Z4153⟩⟩,⟨⟨(R u23 (R u7 Z320 7) 23),(R u95 Z1384 95),Z2362,Z3786⟩,⟨Z558,(R u98 Z1826 98),Z2671,Z3923⟩,⟨(R u48 Z786 48),Z2011,Z2958,Z4043⟩,⟨Z1059,Z2170,Z3496,Z1059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u23 Z1151 23) u31 31) u55 55),Z2231,Z3615⟩,⟨(R u1 Z426 1),(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),(R u48 Z2453 48),Z3833⟩,⟨(R u29 Z628 29),Z1881,(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨(R u82 (R u65 Z862 65) 82),Z2065,(R u28 Z3091 28),Z4110⟩⟩,⟨⟨(R Z191 u66 66),Z1235,(R Z2275 u112 112),Z3670⟩,⟨(R Z510 u66 66),Z1746,(R u34 (R u18 Z2557 18) 34),Z3877⟩,⟨(R Z668 u93 93),(R u34 Z1911 34),Z2789,Z3978⟩,⟨(R u23 Z922 23),Z2102,Z3319,Z4130⟩⟩,⟨⟨Z276,(R u28 (R u18 Z1303 18) 28),Z2329,Z3739⟩,⟨Z542,Z1791,(R (R Z2641 u119 119) u123 123),Z3906⟩,⟨Z724,Z1958,(R (R Z2910 u119 119) u128 128),Z4008⟩,⟨(R u82 Z999 82),(R u34 Z2137 34),Z3447,Z4158⟩⟩,⟨⟨Z395,(R u32 (R u28 Z1400 28) 32),(R (R Z2378 u112 112) u126 126),Z3799⟩,⟨Z562,(R u98 Z1836 98),Z2680,Z3930⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2019 48),(R (R Z2964 u123 123) u125 125),Z4047⟩,⟨(R u18 Z1083 18),(R Z2195 u59 59),Z3539,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1108 82),Z2211,Z3561⟩,⟨(R Z402 u71 71),(R u32 (R u28 Z1411 28) 32),(R u63 (R u48 Z2390 48) 63),Z3806⟩,⟨Z598,(R u98 Z1841 98),Z2692,Z3936⟩,⟨Z804,(R u48 Z2031 48),(R u62 Z2977 62),Z4091⟩⟩,⟨⟨(R u65 Z117 65),(R u23 Z1189 23),(R u48 Z2242 48),Z3620⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),(R (R u48 Z2461 48) u64 64),Z3849⟩,⟨(R u29 Z638 29),Z1892,(R (R Z2752 u119 119) u125 125),Z3962⟩,⟨(R u82 Z901 82),Z2080,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4117⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u29 Z1254 29),(R Z2299 u61 61),Z3697⟩,⟨Z524,Z1765,(R u98 (R u82 Z2586 82) 98),Z3882⟩,⟨(R Z695 u30 30),(R u98 Z1932 98),Z2872,Z3993⟩,⟨Z941,(R Z2112 u97 97),Z3333,Z4144⟩⟩,⟨⟨(R u7 Z309 7),(R u82 Z1332 82),(R u62 Z2335 62),Z3762⟩,⟨Z547,Z1799,Z2652,Z3914⟩,⟨(R u95 Z762 95),Z1985,(R (R Z2933 u59 59) u61 61),Z4013⟩,⟨(R Z1021 u92 92),(R u98 Z2154 98),Z3465,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨Z406,(R u29 Z1464 29),(R u63 Z2398 63),Z3823⟩,⟨Z613,Z1866,Z2700,Z3942⟩,⟨(R (R Z826 u96 96) u112 112),Z2044,Z2995,Z4099⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1197 32),Z2257,Z3637⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),Z2512,Z3861⟩,⟨Z648,(R Z1900 u97 97),(R u62 Z2761 62),Z3970⟩,⟨(R u82 Z907 82),Z2089,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4121⟩⟩,⟨⟨(R u65 Z226 65),Z1271,Z2311,Z3716⟩,⟨Z530,Z1778,(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨Z711,(R u98 Z1942 98),(R (R Z2881 u55 55) u64 64),Z3997⟩,⟨Z963,Z2117,Z3341,Z4148⟩⟩,⟨⟨(R u23 (R u7 Z317 7) 23),(R u28 Z1344 28),(R u62 (R u48 Z2343 48) 62),Z3773⟩,⟨Z555,(R u34 Z1810 34),Z2664,Z3919⟩,⟨(R u48 Z781 48),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2946,Z4039⟩,⟨(R u29 (R u23 Z1037 23) 29),(R u98 Z2161 98),Z3491,(R u29 (R u23 Z1037 23) 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u23 Z1130 23),(R u48 Z2228 48),Z3596⟩,⟨(R u1 Z421 1),(R (R (R u29 Z1473 29) u31 31) u61 61),(R u48 Z2440 48),Z3830⟩,⟨(R Z617 u92 92),Z1875,(R (R Z2726 u55 55) u61 61),Z3950⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2058 u112 112),(R Z3017 u126 126),Z4107⟩⟩,⟨⟨Z176,Z1227,Z2269,Z3661⟩,⟨Z497,(R u98 Z1740 98),(R Z2538 u97 97),Z3874⟩,⟨Z659,Z1905,Z2776,Z3975⟩,⟨(R u82 Z914 82),Z2096,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4127⟩⟩,⟨⟨(R u65 Z239 65),(R u28 (R u18 Z1290 18) 28),(R (R Z2325 u111 111) u125 125),Z3726⟩,⟨Z536,Z1782,Z2624,Z3899⟩,⟨Z721,(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128),Z4005⟩,⟨(R u28 (R u18 Z981 18) 28),(R u34 Z2131 34),Z3427,Z4154⟩⟩,⟨⟨(R u7 Z322 7),(R (R Z1391 u92 92) u123 123),Z2364,Z3787⟩,⟨Z559,(R u98 Z1827 98),Z2673,Z3926⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2013 48),(R (R Z2959 u123 123) u125 125),Z4044⟩,⟨(R (R Z1070 u87 87) u93 93),Z2174,Z3498,(R (R Z1070 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1182,(R u48 Z2235 48),Z3616⟩,⟨(R u65 Z437 65),(R u32 (R u28 Z1623 28) 32),(R (R u48 Z2456 48) u64 64),Z3835⟩,⟨(R u29 Z630 29),Z1882,(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨(R u82 (R u65 Z864 65) 82),Z2067,(R (R Z3092 u59 59) u64 64),Z4111⟩⟩,⟨⟨Z194,(R u29 Z1236 29),Z2276,Z3680⟩,⟨Z512,Z1751,(R u34 (R u18 Z2560 18) 34),Z3878⟩,⟨(R Z669 u93 93),(R u34 Z1916 34),Z2795,Z3979⟩,⟨(R u23 Z924 23),Z2103,Z3323,Z4131⟩⟩,⟨⟨Z277,(R u82 Z1319 82),(R u48 Z2330 48),Z3756⟩,⟨Z543,Z1792,(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨(R u7 Z735 7),Z1959,Z2912,Z4009⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3456,Z4159⟩⟩,⟨⟨Z398,(R u32 (R u28 Z1401 28) 32),(R (R Z2379 u112 112) u126 126),Z3800⟩,⟨Z563,(R u98 Z1837 98),Z2681,Z3932⟩,⟨(R u32 Z794 32),(R u48 Z2020 48),Z2965,Z4048⟩,⟨(R u18 Z1088 18),(R Z2196 u59 59),Z3540,(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨(R Z403 u71 71),(R u32 (R u28 Z1412 28) 32),(R u63 (R u48 Z2392 48) 63),Z3809⟩,⟨Z600,Z1850,Z2696,Z3937⟩,⟨Z805,Z2040,(R u62 Z2978 62),Z4093⟩⟩,⟨⟨(R u65 Z118 65),(R u32 (R u23 Z1190 23) 32),Z2247,Z3632⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),Z2488,Z3854⟩,⟨Z640,Z1893,Z2753,Z3964⟩,⟨(R u82 Z902 82),Z2083,(R (R Z3121 u92 92) u123 123),Z4118⟩⟩,⟨⟨(R u1 Z211 1),Z1259,(R Z2300 u61 61),Z3703⟩,⟨Z525,Z1766,(R u98 (R u82 Z2587 82) 98),Z3883⟩,⟨Z702,(R u98 Z1936 98),Z2875,Z3994⟩,⟨Z951,(R Z2114 u97 97),Z3335,Z4145⟩⟩,⟨⟨(R u23 (R u7 Z310 7) 23),(R u82 Z1334 82),(R u62 Z2339 62),Z3763⟩,⟨Z548,(R u34 Z1800 34),Z2653,Z3915⟩,⟨(R (R Z772 u71 71) u111 111),(R (R Z2005 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z4014⟩,⟨Z1023,(R u98 Z2157 98),Z3467,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1119 82),Z2223,Z3591⟩,⟨(R u1 Z408 1),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R u63 Z2399 63),Z3826⟩,⟨(R Z614 u92 92),Z1867,(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨Z830,Z2047,Z3001,Z4103⟩⟩,⟨⟨(R Z139 u71 71),(R u32 Z1200 32),Z2258,Z3639⟩,⟨Z455,(R u98 Z1736 98),Z2513,Z3866⟩,⟨Z651,(R Z1901 u97 97),(R u62 Z2762 62),Z3971⟩,⟨(R u82 Z909 82),Z2091,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4122⟩⟩,⟨⟨(R u65 Z227 65),Z1277,Z2320,Z3718⟩,⟨Z531,Z1779,(R (R Z2619 u55 55) u59 59),Z3895⟩,⟨Z718,(R u98 Z1943 98),(R (R Z2883 u55 55) u64 64),Z3998⟩,⟨(R Z964 u87 87),(R u34 Z2119 34),Z3384,Z4149⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1367 u31 31) u59 59),(R u48 Z2344 48),Z3774⟩,⟨Z556,(R u34 Z1811 34),Z2665,Z3920⟩,⟨(R u32 Z783 32),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2947,Z4040⟩,⟨(R u29 (R u23 Z1038 23) 29),(R u98 Z2163 98),Z3493,(R u29 (R u23 Z1038 23) 29)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u23 (R u7 Z1132 7) 23),(R u48 Z2229 48),Z3613⟩,⟨(R u1 Z423 1),(R (R (R Z1548 u93 93) u96 96) u126 126),(R u48 Z2448 48),Z3831⟩,⟨Z618,Z1877,Z2732,Z3951⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2059 u112 112),Z3071,Z4108⟩⟩,⟨⟨Z184,(R (R Z1229 u87 87) u96 96),(R Z2270 u112 112),Z3665⟩,⟨Z498,(R u98 Z1742 98),(R Z2539 u97 97),Z3875⟩,⟨(R Z665 u93 93),(R u34 Z1906 34),Z2782,Z3976⟩,⟨(R u82 (R Z916 u66 66) 82),Z2097,Z3317,Z4128⟩⟩,⟨⟨(R Z244 u71 71),(R u18 Z1297 18),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨Z539,Z1789,Z2630,Z3901⟩,⟨Z722,(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128),Z4006⟩,⟨(R u28 (R u18 Z985 18) 28),(R u34 Z2132 34),Z3428,Z4155⟩⟩,⟨⟨Z353,(R u32 (R u28 Z1395 28) 32),(R (R Z2376 u112 112) u126 126),Z3789⟩,⟨Z560,(R u98 Z1828 98),Z2678,Z3928⟩,⟨(R u48 Z790 48),(R u48 Z2016 48),(R (R Z2960 u123 123) u125 125),Z4045⟩,⟨Z1076,(R Z2191 u59 59),Z3505,Z1076⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 (R u23 Z1184 23) 32),(R u48 Z2236 48),Z3617⟩,⟨(R u65 Z440 65),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u48 Z2458 48) u64 64),Z3837⟩,⟨(R u29 Z632 29),Z1886,(R Z2749 u119 119),Z3958⟩,⟨(R u82 (R u65 Z866 65) 82),Z2070,Z3111,Z4112⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u29 Z1242 29),Z2281,Z3682⟩,⟨Z518,Z1752,(R u34 (R u18 Z2561 18) 34),Z3879⟩,⟨(R Z670 u93 93),(R u34 Z1917 34),(R Z2804 u126 126),Z3983⟩,⟨(R u23 Z934 23),Z2106,Z3325,Z4141⟩⟩,⟨⟨Z287,(R u82 Z1322 82),(R u48 Z2331 48),Z3758⟩,⟨Z544,(R Z1794 u97 97),(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨(R Z747 u31 31),(R u7 Z1962 7),Z2921,Z4010⟩,⟨(R u82 Z1008 82),(R u98 Z2148 98),Z3460,Z4160⟩⟩,⟨⟨Z399,(R u28 Z1404 28),(R (R Z2381 u112 112) u126 126),Z3801⟩,⟨Z564,(R u98 Z1838 98),Z2682,Z3933⟩,⟨(R u48 Z795 48),Z2021,(R u62 Z2966 62),Z4079⟩,⟨(R u18 Z1089 18),Z2198,Z3543,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1113 82),(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨(R Z404 u71 71),(R u32 (R u28 Z1413 28) 32),(R u63 Z2394 63),Z3813⟩,⟨Z606,Z1852,Z2697,Z3938⟩,⟨Z808,Z2041,Z2989,Z4095⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R u23 Z1191 23) 32),Z2252,Z3633⟩,⟨(R u65 Z449 65),(R u34 Z1719 34),Z2499,Z3858⟩,⟨Z645,Z1894,(R u62 Z2755 62),Z3967⟩,⟨(R u82 Z903 82),Z2086,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4119⟩⟩,⟨⟨(R u1 Z212 1),Z1264,(R Z2302 u61 61),Z3704⟩,⟨Z528,Z1769,Z2594,Z3884⟩,⟨Z707,(R u98 Z1937 98),Z2878,Z3995⟩,⟨Z952,(R Z2115 u97 97),Z3337,Z4146⟩⟩,⟨⟨(R u23 (R u7 Z314 7) 23),Z1341,(R u62 (R u48 Z2341 48) 62),Z3764⟩,⟨Z551,(R u34 Z1801 34),Z2655,Z3916⟩,⟨Z777,(R (R Z2006 u71 71) u111 111),(R (R Z2935 u59 59) u61 61),Z4036⟩,⟨(R u29 (R u23 Z1025 23) 29),(R u98 Z2158 98),Z3488,(R u29 (R u23 Z1025 23) 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R u48 Z2224 48),Z3594⟩,⟨(R u1 Z417 1),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R u63 Z2401 63),Z3827⟩,⟨(R Z615 u92 92),Z1868,(R (R Z2722 u55 55) u61 61),Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),Z2053,Z3007,Z4104⟩⟩,⟨⟨Z172,(R u32 Z1202 32),Z2259,Z3641⟩,⟨Z486,(R u98 Z1737 98),Z2525,Z3868⟩,⟨Z653,(R Z1903 u97 97),(R u62 Z2767 62),Z3973⟩,⟨(R u82 Z910 82),Z2093,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4125⟩⟩,⟨⟨(R u65 Z237 65),(R Z1282 u93 93),(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨Z532,Z1780,(R (R Z2620 u55 55) u59 59),Z3896⟩,⟨Z719,(R u98 Z1944 98),(R (R Z2884 u55 55) u64 64),Z4003⟩,⟨(R Z966 u87 87),(R u34 Z2122 34),Z3388,Z4150⟩⟩,⟨⟨(R u23 (R u7 Z319 7) 23),(R u95 Z1379 95),(R u62 (R u48 Z2345 48) 62),Z3784⟩,⟨Z557,(R u34 Z1813 34),Z2670,Z3921⟩,⟨(R u48 Z784 48),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2948,Z4042⟩,⟨(R u29 Z1043 29),Z2166,Z3495,(R u29 Z1043 29)⟩⟩⟩,⟨⟨⟨Z88,(R u23 (R u7 Z1141 7) 23),(R u48 Z2230 48),Z3614⟩,⟨(R u1 Z424 1),(R u127 (R u95 Z1598 95) 127),(R u48 Z2450 48),Z3832⟩,⟨(R u29 Z621 29),Z1880,Z2736,Z3955⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,(R u28 Z3087 28),Z4109⟩⟩,⟨⟨Z185,(R (R Z1230 u87 87) u96 96),(R Z2271 u112 112),Z3668⟩,⟨(R Z509 u66 66),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2551 18) 34),Z3876⟩,⟨(R Z667 u93 93),(R u34 Z1910 34),Z2783,Z3977⟩,⟨Z917,Z2100,Z3318,Z4129⟩⟩,⟨⟨Z275,(R u28 (R u18 Z1302 18) 28),(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z541,Z1790,Z2636,Z3904⟩,⟨Z723,Z1955,(R (R Z2909 u119 119) u128 128),Z4007⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3441,Z4156⟩⟩,⟨⟨Z391,(R u32 (R u28 Z1399 28) 32),(R Z2377 u112 112),Z3794⟩,⟨Z561,(R u98 Z1829 98),Z2679,Z3929⟩,⟨(R u48 Z792 48),Z2017,(R (R Z2961 u123 123) u125 125),Z4046⟩,⟨(R u18 Z1077 18),(R Z2193 u59 59),Z3536,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u23 Z1186 23),(R u48 Z2240 48),Z3618⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1663 1) 34),(R (R u48 Z2459 48) u64 64),Z3847⟩,⟨(R u29 Z634 29),Z1887,(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨(R u18 Z894 18),Z2076,(R (R Z3118 u123 123) u128 128),Z4114⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u29 Z1247 29),Z2294,Z3684⟩,⟨Z519,Z1763,(R u98 (R u82 Z2577 82) 98),Z3880⟩,⟨Z671,(R u34 Z1918 34),(R Z2805 u126 126),Z3984⟩,⟨(R u23 Z935 23),Z2109,Z3327,Z4142⟩⟩,⟨⟨Z288,(R u82 Z1323 82),(R u62 (R u48 Z2332 48) 62),Z3759⟩,⟨Z545,(R Z1795 u97 97),(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨(R u95 Z753 95),(R u7 Z1965 7),Z2922,Z4011⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3462,Z4162⟩⟩,⟨⟨(R Z400 u71 71),(R u32 (R u28 Z1406 28) 32),(R u63 (R u48 Z2385 48) 63),Z3803⟩,⟨Z565,(R u98 Z1839 98),Z2690,Z3934⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2025 48),(R u62 Z2971 62),Z4081⟩,⟨(R u82 Z1103 82),Z2200,Z3553,(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
