import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443187381) (lf 130307900137643) (lf 131956025983066)) (node (lf 17044108140551) (lf 1441222253529727008) (lf 3195139) (lf 17044108140551)) (node (lf 88521223381137) (lf 13960339658) (lf 3490135) (lf 88521223381137)) (node (lf 4094042157) (lf 66526426882073) (lf 102264782405656) (lf 4094042157))) (node (node (lf 110511187435657) (lf 1515577) (lf 1974385) (lf 110511187435657)) (node (lf 118209782161559) (lf 118210990497927) (lf 3490079) (lf 118209782161559)) (node (lf 10846928735012546469894) (lf 14027432081) (lf 3539303) (lf 10846928735012546469894)) (node (lf 11745452199) (lf 6376087631) (lf 131951865233436) (lf 11745452199))) (node (node (lf 2080514055) (lf 1116994424628740248) (lf 1666395090623021106) (lf 2080514055)) (node (lf 828750302635278472) (lf 13490512009) (lf 3522863) (lf 828750302635278472)) (node (lf 7046832169) (lf 118211795902611) (lf 3342709) (lf 7046832169)) (node (lf 132503030833297) (lf 1892455) (lf 131953073193006) (lf 132503030833297))) (node (node (lf 1812127763) (lf 4094124061) (lf 136355885252788) (lf 1812127763)) (node (lf 1302559) (lf 981897982156300426) (lf 3440961) (lf 1302559)) (node (lf 32438747488267) (lf 2007253) (lf 85771570872336) (lf 32438747488267)) (node (lf 133602945179827) (lf 13282196222757367775272) (lf 131953878499386) (lf 133602945179827)))) (node (node (node (lf 9799024774) (lf 31339772796951) (lf 129758144315562) (lf 136354877866086)) (node (lf 30238650327059) (lf 1679561) (lf 3326211) (lf 30238650327059)) (node (lf 725166411895472272) (lf 62127843434513) (lf 3490139) (lf 725166411895472272)) (node (lf 15906218155) (lf 1558297154224275482) (lf 126454038577176) (lf 15906218155))) (node (node (lf 221195) (lf 3825655833) (lf 13577380161132188794928) (lf 221195)) (node (lf 118209782145159) (lf 127008023044231) (lf 3227941) (lf 118209782145159)) (node (lf 100616656707719) (lf 132505178546321) (lf 3457387) (lf 100616656707719)) (node (lf 3288719401) (lf 6375989279) (lf 102265185058846) (lf 3288719401))) (node (node (lf 3154370571) (lf 33539064487963) (lf 134156727894226) (lf 3154370571)) (node (lf 50031738724379) (lf 1044949476249747592) (lf 3309875) (lf 50031738724379)) (node (lf 15637749927) (lf 120410953375891) (lf 3449251) (lf 15637749927)) (node (lf 1080961229026295952) (lf 1612345298024710182) (lf 113261912113206) (lf 1080961229026295952))) (node (node (lf 5570256915) (lf 1532087) (lf 13872528070709319761976) (lf 5570256915)) (node (lf 10805829783) (lf 7315529805) (lf 3178821) (lf 10805829783)) (node (lf 10994736881380184383498) (lf 12617996333166656897094) (lf 102264245534736) (lf 10994736881380184383498)) (node (lf 837769598330101906) (lf 132506789404841) (lf 119860592590926) (lf 837769598330101906)))) (node (node (node (lf 2617434119) (lf 1396146124410372118) (lf 1639370194860736556) (lf 1917034)) (node (lf 47832447049751) (lf 1630279) (lf 3514795) (lf 47832447049751)) (node (lf 1482921) (lf 114912858316945) (lf 3162467) (lf 1482921)) (node (lf 1433647) (lf 120410617757850) (lf 86871887822876) (lf 1433647))) (node (node (lf 13624254603) (lf 8120639529) (lf 132506990739632) (lf 13624254603)) (node (lf 7896026205551422750854) (lf 1646665) (lf 3162407) (lf 7896026205551422750854)) (node (lf 127005875298439) (lf 50033618231379) (lf 3285391) (lf 127005875298439)) (node (lf 7583703085) (lf 63229100089443) (lf 126454441230366) (lf 7583703085))) (node (node (lf 5301854215) (lf 1414163272302936090) (lf 133605831098546) (lf 5301854215)) (node (lf 50029859659787) (lf 50033081278475) (lf 3506487) (lf 50029859659787)) (node (lf 12416524425) (lf 1089990970819895442) (lf 3359103) (lf 12416524425)) (node (lf 63225878454323) (lf 127558852821158) (lf 128655075131446) (lf 63225878454323))) (node (node (lf 14161240211) (lf 1499295) (lf 16712007864) (lf 14161240211)) (node (lf 2214846489) (lf 1712333) (lf 3211591) (lf 2214846489)) (node (lf 129205167055019) (lf 118211661586583) (lf 126453501706256) (lf 129205167055019)) (node (lf 1482805) (lf 136905372803241) (lf 133054732320846) (lf 1482805)))) (node (node (node (lf 11208417415) (lf 12416639143) (lf 130307900154029) (lf 2031736)) (node (lf 118207768879251) (lf 118211393167559) (lf 3522845) (lf 118207768879251)) (node (lf 30239724216359) (lf 16174948559) (lf 3359079) (lf 30239724216359)) (node (lf 1360113478899417126) (lf 1745053) (lf 117658213859356) (lf 1360113478899417126))) (node (node (lf 95117487743115) (lf 136901614297241) (lf 1990771) (lf 95117487743115)) (node (lf 101715631349897) (lf 7047094345) (lf 3244331) (lf 101715631349897)) (node (lf 1384489) (lf 63227757748243) (lf 3391859) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 133606435250403) (lf 1294366) (lf 91882494582086001678942224))) (node (node (lf 936845489248239752) (lf 846779546229620890) (lf 136905641320661) (lf 936845489248239752)) (node (lf 120407194820755) (lf 129207314800843) (lf 3506491) (lf 120407194820755)) (node (lf 1400875) (lf 7852466261) (lf 3473791) (lf 1400875)) (node (lf 63225610002451) (lf 1908841) (lf 113262180548666) (lf 63225610002451))) (node (node (lf 954848893111279762) (lf 4094107681) (lf 1056889) (lf 954848893111279762)) (node (lf 2214797329) (lf 5302214727) (lf 3342673) (lf 2214797329)) (node (lf 1053944578930204810) (lf 14430027926) (lf 1179664) (lf 1053944578930204810)) (node (lf 7852204085) (lf 1925227) (lf 131955757547606) (lf 7852204085))))) (node (node (node (node (lf 1138823) (lf 9002857885867424759956) (lf 129758144512202) (lf 136354072559706)) (node (lf 30238650343447) (lf 1441222253529661472) (lf 3227907) (lf 30238650343447)) (node (lf 10805813401) (lf 13960339654) (lf 3178841) (lf 10805813401)) (node (lf 7315267629) (lf 12691900403601361141784) (lf 113259898847256) (lf 7315267629))) (node (node (lf 756688309946753158) (lf 3825655861) (lf 62129722695729) (lf 756688309946753158)) (node (lf 118208171532435) (lf 127008023109831) (lf 3522847) (lf 118208171532435)) (node (lf 10847144907794660253702) (lf 132505178579089) (lf 3309929) (lf 10847144907794660253702)) (node (lf 96768768688294) (lf 6376087583) (lf 136349911810076) (lf 96768768688294))) (node (node (lf 3154370577) (lf 1116994424628641944) (lf 134706483716307) (lf 3154370577)) (node (lf 1269787) (lf 15638077641) (lf 3211569) (lf 1269787)) (node (lf 7046897705) (lf 133605361361107) (lf 3252619) (lf 7046897705)) (node (lf 132503030800529) (lf 1612345848116297798) (lf 136351119769646) (lf 132503030800529))) (node (node (lf 3422740499) (lf 4094074909) (lf 2039929) (lf 3422740499)) (node (lf 2214846491) (lf 1053962173263995018) (lf 3473729) (lf 2214846491)) (node (lf 58827831894059) (lf 1745045) (lf 86871082516496) (lf 58827831894059)) (node (lf 133603213615283) (lf 13282196226605859799080) (lf 136351925076026) (lf 133603213615283)))) (node (node (node (lf 188423) (lf 1396146674501828646) (lf 129207784521898) (lf 1884262)) (node (lf 47830836371475) (lf 1745097) (lf 3350935) (lf 47830836371475)) (node (lf 368681) (lf 12396576851988690042896) (lf 3539291) (lf 368681)) (node (lf 15906250925) (lf 1558297154224209946) (lf 131951596797976) (lf 15906250925))) (node (node (lf 352267) (lf 8120639543) (lf 13577380161131920359472) (lf 352267)) (node (lf 6715326495144419672198) (lf 963883583378350214) (lf 3260709) (lf 6715326495144419672198)) (node (lf 127005875314855) (lf 16174948497) (lf 3178861) (lf 127005875314855)) (node (lf 3288719377) (lf 1712289) (lf 113260301500446) (lf 3288719377))) (node (node (lf 5301854219) (lf 11584825526706189451290) (lf 134156727894194) (lf 5301854219)) (node (lf 32437673615379) (lf 1663051) (lf 3359031) (lf 32437673615379)) (node (lf 12416589993) (lf 133605092909203) (lf 3187075) (lf 12416589993)) (node (lf 1466419) (lf 128108608643271) (lf 117659958689846) (lf 1466419))) (node (node (lf 12013723795) (lf 1532079) (lf 16712106216) (lf 12013723795)) (node (lf 87971601793174) (lf 14027432139) (lf 3227973) (lf 87971601793174)) (node (lf 129204361732267) (lf 12617996333166656897046) (lf 113259361976336) (lf 129204361732267)) (node (lf 1089971177462849682) (lf 136904835915977) (lf 126457662455886) (lf 1089971177462849682)))) (node (node (node (lf 4765048839) (lf 12416639155) (lf 1639371844329504812) (lf 136355548954736)) (node (lf 47832446984199) (lf 56630687948871) (lf 3547567) (lf 47832446984199)) (node (lf 1482925) (lf 14027448521) (lf 3260771) (lf 1482925)) (node (lf 3288719403) (lf 1794261) (lf 100066027552796) (lf 3288719403))) (node (node (lf 11476885643) (lf 8120639513) (lf 132506990543024) (lf 11476885643)) (node (lf 1253401) (lf 5436416071) (lf 3211559) (lf 1253401)) (node (lf 819750800968704134) (lf 63227623530515) (lf 3375473) (lf 819750800968704134)) (node (lf 3288670225) (lf 194620672491619) (lf 128653464518686) (lf 3288670225))) (node (node (lf 5301985287) (lf 1414162721943142426) (lf 2007157) (lf 5301985287)) (node (lf 50031738740763) (lf 120410416455883) (lf 3522871) (lf 50031738740763)) (node (lf 15637881001) (lf 1744981) (lf 3383707) (lf 15637881001)) (node (lf 63225475784723) (lf 1044962122311188646) (lf 131953610063926) (lf 63225475784723))) (node (node (lf 14161436819) (lf 1433759) (lf 1056863) (lf 14161436819)) (node (lf 2214846481) (lf 15906513101) (lf 3293511) (lf 2214846481)) (node (lf 129204361715851) (lf 14430126278) (lf 128652524994576) (lf 129204361715851)) (node (lf 3825639475) (lf 1080992019110232232) (lf 136353267253326) (lf 3825639475)))) (node (node (node (lf 13355901063) (lf 12282388647) (lf 132507057627309) (lf 13355901063)) (node (lf 118208171548823) (lf 127007486189767) (lf 3359007) (lf 118208171548823)) (node (lf 56628540153895) (lf 14027448465) (lf 3424615) (lf 56628540153895)) (node (lf 97318524510375) (lf 1679517) (lf 119857237147676) (lf 97318524510375))) (node (node (lf 112710479126669) (lf 136901614280857) (lf 63228563054643) (lf 112710479126669)) (node (lf 720660063086346376) (lf 7047159881) (lf 3309867) (lf 720660063086346376)) (node (lf 3288670247) (lf 12470512453668838203410) (lf 3424627) (lf 3288670247)) (node (lf 132503030849709) (lf 15705358563) (lf 100067235512366) (lf 132503030849709))) (node (node (lf 936845490254913676) (lf 1548349) (lf 136905641320629) (lf 936845490254913676)) (node (lf 120407194820747) (lf 120410416439435) (lf 3522875) (lf 120407194820747)) (node (lf 32438747504683) (lf 1745107) (lf 3506559) (lf 32438747504683)) (node (lf 63225878437907) (lf 66528037642343) (lf 119859250413626) (lf 63225878437907))) (node (node (lf 954862087519248530) (lf 4094042145) (lf 1056881) (lf 954862087519248530)) (node (lf 10805829789) (lf 12322848423588720623686) (lf 3342675) (lf 10805829789)) (node (lf 1417261) (lf 118211594469526) (lf 85772107743256) (lf 1417261)) (node (lf 12416622771) (lf 1630362445917470794) (lf 133055269191766) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 129758144512170) (lf 1785946)) (node (lf 47830836387863) (lf 1441222253261226016) (lf 3285391) (lf 47830836387863)) (node (lf 10805813393) (lf 13893189830) (lf 3391835) (lf 10805813393)) (node (lf 7315365933) (lf 1794139) (lf 117657945423896) (lf 7315365933))) (node (node (lf 900812294115631238) (lf 66524279136309) (lf 13577380161132188991568) (lf 900812294115631238)) (node (lf 118209782145171) (lf 118211393151111) (lf 3178789) (lf 118209782145171)) (node (lf 10847144912192706764806) (lf 16174948553) (lf 3342697) (lf 10847144912192706764806)) (node (lf 1450033) (lf 6376054863) (lf 1277980) (lf 1450033))) (node (node (lf 5301854225) (lf 1531963) (lf 134706483716275) (lf 5301854225)) (node (lf 32437673631771) (lf 14027399305) (lf 3162419) (lf 32437673631771)) (node (lf 11879653543) (lf 133604958691475) (lf 3375481) (lf 11879653543)) (node (lf 797232803100295312) (lf 1612345848116297766) (lf 1425454) (lf 797232803100295312))) (node (node (lf 5570224147) (lf 103916332548252) (lf 13872528070710125199448) (lf 5570224147)) (node (lf 2080595991) (lf 5436448843) (lf 3522881) (lf 2080595991)) (node (lf 58827026554891) (lf 16443416725) (lf 95667175669776) (lf 58827026554891)) (node (lf 133602945163411) (lf 136905372803303) (lf 1523770) (lf 133602945163411)))) (node (node (node (lf 319495) (lf 1396146674501828630) (lf 1941613) (lf 131957099724906)) (node (lf 47832446984211) (lf 1745101) (lf 3449251) (lf 47832446984211)) (node (lf 160532187676712) (lf 14027448525) (lf 3318163) (lf 160532187676712)) (node (lf 15906349229) (lf 12765570287405265141786) (lf 136349643374616) (lf 15906349229))) (node (node (lf 614411) (lf 66524279136297) (lf 132507057856721) (lf 614411)) (node (lf 7895918115861830975622) (lf 1035941177416278150) (lf 3309861) (lf 7895918115861830975622)) (node (lf 127005875364007) (lf 8855378520966094717072) (lf 3244397) (lf 127005875364007)) (node (lf 7583703087) (lf 1704096) (lf 117658348077086) (lf 7583703087))) (node (node (lf 5301985291) (lf 1414163272303001642) (lf 134156727763122) (lf 5301985291)) (node (lf 50029859659795) (lf 50033081294923) (lf 3424567) (lf 50029859659795)) (node (lf 11879653513) (lf 133605361344659) (lf 3219847) (lf 11879653513)) (node (lf 32439284441139) (lf 128108608413863) (lf 119858981978166) (lf 32439284441139))) (node (node (lf 14161207443) (lf 1532063) (lf 136905574121656) (lf 14161207443)) (node (lf 1318945) (lf 1679563) (lf 3293509) (lf 1318945)) (node (lf 129205167038635) (lf 12617996333166656798742) (lf 117657408552976) (lf 129205167038635)) (node (lf 1089973376486105234) (lf 136904835915945) (lf 128656685744206) (lf 1089973376486105234)))) (node (node (node (lf 11208302727) (lf 101717107957927) (lf 132507057873101) (lf 1966192)) (node (lf 84023517546404981246148614) (lf 12027664488512367419398) (lf 3383707) (lf 84023517546404981246148614)) (node (lf 12081004712) (lf 132505178595529) (lf 3309923) (lf 12081004712)) (node (lf 3288719399) (lf 1794253) (lf 102265050841116) (lf 3288719399))) (node (node (lf 13624369291) (lf 136901614297269) (lf 132506722107568) (lf 13624369291)) (node (lf 48929945346069) (lf 5973286983) (lf 3309863) (lf 48929945346069)) (node (lf 1035923583082487942) (lf 63228026216531) (lf 3457393) (lf 1035923583082487942)) (node (lf 7583703081) (lf 194621209362531) (lf 131951999451166) (lf 7583703081))) (node (node (lf 5301985311) (lf 12550824107) (lf 1675403390463148084) (lf 5301985311)) (node (lf 50031738707987) (lf 129206509478091) (lf 3359035) (lf 50031738707987)) (node (lf 15637749897) (lf 5973385299) (lf 3408255) (lf 15637749897)) (node (lf 32439284424723) (lf 127558852591782) (lf 136351656640566) (lf 32439284424723))) (node (node (lf 86321931657363) (lf 102266796621982) (lf 25636634718) (lf 86321931657363)) (node (lf 2214830105) (lf 1941709) (lf 3342663) (lf 2214830105)) (node (lf 129205167022219) (lf 118211594469526) (lf 131951059927056) (lf 129205167022219)) (node (lf 4094074931) (lf 1117020816129196200) (lf 1687630) (lf 4094074931)))) (node (node (node (lf 13356032135) (lf 12282290327) (lf 130307833036972) (lf 13356032135)) (node (lf 100615582834823) (lf 113812943986823) (lf 3408159) (lf 100615582834823)) (node (lf 30239724199943) (lf 132505178595473) (lf 3457383) (lf 30239724199943)) (node (lf 11879702699) (lf 119860996178076) (lf 126454307012636) (lf 11879702699))) (node (node (lf 918828892453707914) (lf 136901614182553) (lf 1666395641519816754) (lf 918828892453707914)) (node (lf 828750302635278484) (lf 14027399367) (lf 3359023) (lf 828750302635278484)) (node (lf 3825541159) (lf 120410953392339) (lf 3178869) (lf 3825541159)) (node (lf 132503030849705) (lf 16242229475) (lf 113261375242286) (lf 132503030849705))) (node (node (lf 936845490254913672) (lf 4094124085) (lf 136355885498580) (lf 936845490254913672)) (node (lf 1286173) (lf 129206509461643) (lf 3350935) (lf 1286173)) (node (lf 58827026571307) (lf 16443416787) (lf 3539327) (lf 58827026571307)) (node (lf 11289920813158069854226) (lf 62129454243881) (lf 126456320278586) (lf 11289920813158069854226))) (node (node (lf 1237015) (lf 3825606689) (lf 3162371) (lf 1237015)) (node (lf 10805829785) (lf 114363102478534) (lf 3408215) (lf 10805829785)) (node (lf 3288703019) (lf 66526426882133) (lf 86871619387416) (lf 3288703019)) (node (lf 16443154611) (lf 1630362445917470762) (lf 1753174) (lf 16443154611))))) (node (node (node (node (lf 1204363) (lf 31339772796967) (lf 1062978719843958954) (lf 131956831289446)) (node (lf 47832447000599) (lf 178126521466952) (lf 3293443) (lf 47832447000599)) (node (lf 10805780625) (lf 1712209) (lf 3440987) (lf 10805780625)) (node (lf 11879686315) (lf 1558297154224275530) (lf 119856968712216) (lf 11879686315))) (node (node (lf 900812294652502150) (lf 3825655849) (lf 13577380161132188991536) (lf 900812294652502150)) (node (lf 118208171532423) (lf 127007486173319) (lf 3195173) (lf 118208171532423)) (node (lf 127005338443943) (lf 14027399313) (lf 3391851) (lf 127005338443943)) (node (lf 3288719405) (lf 6376054815) (lf 100066161770526) (lf 3288719405))) (node (node (lf 5301985297) (lf 33539064487979) (lf 134706483585203) (lf 5301985297)) (node (lf 50029859676187) (lf 15638012041) (lf 3277107) (lf 50029859676187)) (node (lf 12416524455) (lf 133605361377491) (lf 3424633) (lf 12416524455)) (node (lf 1080961229026328720) (lf 1612345848116068390) (lf 102266795671606) (lf 1080961229026328720))) (node (node (lf 3422773267) (lf 103916332482716) (lf 13872528070710125199416) (lf 3422773267)) (node (lf 10551960966121102983190) (lf 7315497035) (lf 3547567) (lf 10551960966121102983190)) (node (lf 10994736874783114616842) (lf 1761367) (lf 100065222246416) (lf 10994736874783114616842)) (node (lf 133603213598867) (lf 132506789404873) (lf 117661569302606) (lf 133603213598867)))) (node (node (node (lf 581639) (lf 1396146674501730326) (lf 62129722712141) (lf 136355146301546)) (node (lf 30238650327047) (lf 14228750536) (lf 3482023) (lf 30238650327047)) (node (lf 1417385) (lf 132505178595533) (lf 3514795) (lf 1417385)) (node (lf 15906218125) (lf 14698569931) (lf 1245208) (lf 15906218125))) (node (node (lf 2885902347) (lf 8120639541) (lf 132506990739664) (lf 2885902347)) (node (lf 7896026202252887867526) (lf 1035945575462789254) (lf 3326245) (lf 7896026202252887867526)) (node (lf 127005338427527) (lf 1728595) (lf 3342701) (lf 127005338427527)) (node (lf 3288702993) (lf 1859683) (lf 119857371365406) (lf 3288702993))) (node (node (lf 3154370567) (lf 1414163272303001626) (lf 1099011914909499570) (lf 3154370567)) (node (lf 32437673615371) (lf 58829979639883) (lf 3473719) (lf 32437673615371)) (node (lf 15637815465) (lf 981902380739747986) (lf 3416479) (lf 15637815465)) (node (lf 63225610018867) (lf 127558852821190) (lf 126456051843126) (lf 63225610018867))) (node (node (lf 12013756563) (lf 1499311) (lf 16712106168) (lf 12013756563)) (node (lf 2214846493) (lf 15906480331) (lf 3342661) (lf 2214846493)) (node (lf 129204227498123) (lf 12617996332616565440534) (lf 119856431841296) (lf 129204227498123)) (node (lf 1089973376620322962) (lf 136905372803273) (lf 131955220676686) (lf 1089973376620322962)))) (node (node (node (lf 13355786375) (lf 101717107957911) (lf 132507057873069) (lf 1982578)) (node (lf 87421443301523) (lf 12027736546106405347334) (lf 3211543) (lf 87421443301523)) (node (lf 1368103) (lf 114912858284177) (lf 3342691) (lf 1368103)) (node (lf 3154468903) (lf 1794205) (lf 113260167282716) (lf 3154468903))) (node (node (lf 13624500363) (lf 136901614297257) (lf 1085497268139327664) (lf 13624500363)) (node (lf 101715631349911) (lf 7047028807) (lf 3162411) (lf 101715631349911)) (node (lf 1035927981128999046) (lf 50033618214931) (lf 3482023) (lf 1035927981128999046)) (node (lf 7583703057) (lf 194621209395299) (lf 136350046027806) (lf 7583703057))) (node (node (lf 936836693155217544) (lf 12550824091) (lf 1675405039931916340) (lf 936836693155217544)) (node (lf 50031738707979) (lf 129207314784459) (lf 3391803) (lf 50031738707979)) (node (lf 8560118009301034123400) (lf 7852433491) (lf 3441023) (lf 8560118009301034123400)) (node (lf 63225878470707) (lf 127008761233574) (lf 1490998) (lf 63225878470707))) (node (node (lf 117108525703317) (lf 4094107697) (lf 8658034801) (lf 117108525703317)) (node (lf 2214830097) (lf 1695823) (lf 3440975) (lf 2214830097)) (node (lf 837765199746654346) (lf 14430126230) (lf 136349106503696) (lf 837765199746654346)) (node (lf 4094107701) (lf 1117024664621220008) (lf 119861129461846) (lf 4094107701)))) (node (node (node (lf 84122371432583) (lf 828762948696850582) (lf 131957301805228) (lf 84122371432583)) (node (lf 118207768879239) (lf 127008023060679) (lf 3440927) (lf 118207768879239)) (node (lf 56628540203047) (lf 16174948557) (lf 3506535) (lf 56628540203047)) (node (lf 11879702695) (lf 6376087639) (lf 128653330300956) (lf 11879702695))) (node (node (lf 2080514059) (lf 833265998702641304) (lf 1666395641519685682) (lf 2080514059)) (node (lf 828746454143238280) (lf 15638012103) (lf 3457327) (lf 828746454143238280)) (node (lf 3825606697) (lf 133605092925651) (lf 3277173) (lf 3825606697)) (node (lf 132503030849681) (lf 16242262243) (lf 119858445107246) (lf 132503030849681))) (node (node (lf 1204243) (lf 4094124077) (lf 134706416484532) (lf 1204243)) (node (lf 10478020867438799962132) (lf 129207314768011) (lf 3375425) (lf 10478020867438799962132)) (node (lf 58827831877675) (lf 14295916693) (lf 83572547584016) (lf 58827831877675)) (node (lf 11289920815357093109778) (lf 66527500754985) (lf 128655343566906) (lf 11289920815357093109778))) (node (node (lf 17044108140563) (lf 1441222253529727024) (lf 3187075) (lf 17044108140563)) (node (lf 10805829777) (lf 114363102478534) (lf 3424599) (lf 10805829777)) (node (lf 4094009387) (lf 66526426882121) (lf 100065759117336) (lf 4094009387)) (node (lf 12416622741) (lf 1630361895557480490) (lf 126458467762266) (lf 12416622741))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x159230dc34706e5 0xc022b2c1b7035a 0x15c230ec305057a 0x154c28c461f8086) (w 0x126e2a9849a8a33 0x154c26f462189be 0x189606980e68c47 0x1392313c3110601)) (q (w 0x15242a344e58926 0x6dc14244e189c2 0x18a61dc83ce8a8f 0x11d225ec5530979) (w 0x154224ac4950aa2 0x154c26a462b8aa6 0x18b6247851c89ab 0x18ac2a2462f8792))) (q (q (w 0x5241fb462b88ea 0x18ce17583028c63 0xc5e1888317051d 0x14b231ac4930945) (w 0x43420884a90a86 0x18de08f81988823 0x11d231cc1ad0509 0x124c2ae463b8ab6)) (q (w 0x1682251c4a308ea 0xa44181463d84c2 0xa04130859a8c7f 0x190e04f83788c83) (w 0x22322c2db0609 0xc6c18141e783ce 0x12942a584c48c8f 0x82a262c10d03ba)))) (q (q (q (w 0x80423046498456 0x193615e83788c97 0x137a327c1fb03d1 0xc641d644d589aa) (w 0x194e19283ac8ca3 0x16ba246c48d0999 0x124426c44cd873e 0x135e2a784d68cab)) (q (w 0x17f232ac6550a11 0xa3a32bc605073e 0xa8c17e46598626 0x19661ca86588cb7) (w 0x17da2abc55708e9 0x12fa32ec3a1074a 0xc3414744bf891e 0x16e41d385fc8cbf))) (q (q (w 0x16ac1d385e68cc3 0xea41d285ac8cc7 0x154c26546638cc6 0x83c2a9c4df0997) (w 0x83c24884d08ccb 0x152427f44d18942 0x127e246849e89ff 0x1282260c4930981)) (q (w 0x121426344918922 0x12ba242c4ab03be 0xdda245c10d0916 0xee420244a18692) (w 0x131e2a78504895f 0x19a61c4866789fa 0xc0a335c2a30605 0xc6430a466d8532))))) (q (q (q (q (w 0x16b2338c5f50cdf 0xe8c2fb44cd899a 0x1692266c4cd074e 0x188c2a8467384c2) (w 0x16ca2a8c4750506 0x106420346238762 0xdda0b5c2d502d6 0x143c2ad44078682)) (q (w 0x156e24785348833 0x90233ac2a70605 0x14ea120c2430222 0xa9418142438a92) (w 0x19de2a5847c8a77 0x19e60868001094a 0x14e233dc15d02ca 0x11f400045398a9e))) (q (q (w 0xaf4157447d88fe 0x19f600d830288ff 0x11fe182847f0601 0x19fe114822b0b19) (w 0xa3a340c4d504a1 0x124c26d4683862a 0x136e08f83c88927 0x102a267c48f099d)) (q (w 0x11a2019c033006a 0x123c271468587b6 0x154c106448f8a6a 0x14dc29445358502) (w 0x133e267851c8a53 0x149a28ec1d7049d 0x124c12645278a9e 0xf4e08b83d28a6f)))) (q (q (q (w 0xeb432cc3930cb1 0x151e23985468d0f 0x17062e081ab0ae9 0x1702344c191035a) (w 0x11cc34245658aca 0xe5430e828e8b83 0xa6c18146858726 0xde2346c3130d17)) (q (w 0xd6c147468f8532 0x1a4e34783770d23 0xa3a28dc5490a35 0xa3a2a4c2ff0532) (w 0xe4c1474695872a 0x10cc0a783f48d2f 0x19343484699885e 0x11c4100845e8d37))) (q (q (w 0xe4c34a469d88d6 0x72408781c68d3f 0xdcc1c782fe838f 0x133c10741c98532) (w 0xf6423842ff878e 0x1a860fd823e899f 0x11ac237815307e5 0x197e189865e87e7)) (q (w 0x13a2351c31905f9 0x13a614380010cee 0x7360e681d50cf1 0xa3a33bc35b06ed) (w 0xe842e446a5864a 0xe842c346a78b9a 0xbc41d646a98b06 0x17a41cf85e68d57)))))) (q (q (q (q (q (w 0xe942b5465d8cba 0xe942f746ad8ada 0xd418245f98bf2 0xd1c1bb403581d6) (w 0x1ac61b084488d5f 0x54c23746b38686 0x154c142415388d6 0x10c2b34553841a)) (q (w 0x1216242810c8d6b 0x1ade1d3808501cd 0x155224ec54f0939 0x11d41c3854f898e) (w 0xb3416884e88d73 0x1af617a841c8d77 0xb0600b82c1004d 0xf9421a46bf82a2))) (q (q (w 0x127624e85048d83 0x1416069838b0c4a 0xcde19b833109d1 0x10d2274c55908e9) (w 0xa1423481a507b2 0xc7c35245598466 0x10bc0c586bc8d4b 0x143c31d46bd886a)) (q (w 0x31407346c38a12 0x1b1e24f820c8d8b 0xf42364c4170229 0x1402095c12b07d2) (w 0x18921f4c4750832 0x155423a44198946 0x13be27782868aab 0x11ba251c4a301cd)))) (q (q (q (w 0xc6418046cb8c9e 0x1b3e216846a8d9b 0xeb2280c50f0a01 0x124c2ae46d1820e) (w 0x94e23a82530da7 0x1574269c4e709a5 0xc0a36ac475041a 0x6c1bb46d78632)) (q (w 0x8e423746d986e6 0x1b760fd846e8db7 0x1b7e36c82ad06e5 0xa3a11bc23708e1) (w 0x24407346e185ea 0x1b961ed83c28dc7 0xfb41e8814708e1 0x1b9e1ad834e828f))) (q (q (w 0xaaa275c4eb050d 0x1ba61e783d1003a 0xf5a375c2a707ad 0x11aa318c3cf0c62) (w 0xb7418046ed87ca 0x197c16a83008ddf 0xebc1e146f1851e 0x1bd6069838a8de7)) (q (w 0x1182143c4ed050d 0x13b6224845103fa 0xc02315c62b08d1 0x113237bc2d5061e) (w 0x143c28446dd8dba 0x143e36984748a13 0x93a369c0910419 0xdc170450f8a1e))))) (q (q (q (q (w 0xe2237cc4050806 0xa3a2a7c4750a9e 0xa8c1b946fb85da 0x1bfe1f2842e8dfb) (w 0x1892380c2290509 0x121c00046258746 0x12262448000890f 0x2240c4810001)) (q (w 0x129408640018906 0x1296253810c8907 0x432253c4a90219 0x12b408644a98956) (w 0x11d62ae8474821b 0x144224cc4e70931 0x152c25844ab8a96 0x12c62a584b6895b))) (q (q (w 0x1292240c54d0901 0x150c00044a58a9a 0x129e2a184a68003 0x144a25bc54309d5) (w 0x14c425444e78a62 0x13ae28684f28953 0xa1a243c50d090d 0x137424442878a1a)) (q (w 0x13761d386e28913 0xa1a279c3a30a09 0x1a42143c37f06fa 0xfd421a437d85da) (w 0xdfe20e818b021e 0xc0210bc2170c9d 0x141618683f585da 0x112a286c2610501)))) (q (q (q (w 0x10ca288c34f00e6 0x125426f451385ea 0x150e24384c88a63 0x152e13080c5049d) (w 0xc34169c2d30601 0x1576269820c8a9b 0x1142348c35b0d61 0x1072358c44b06ba)) (q (w 0x1b8e21784350316 0xa12381c4590dd9 0x122428b47058a62 0x13ee24484fa8e0f) (w 0xf0c1c385090a3d 0xa0228fc2cf0526 0xabc18145318a62 0x1c2e0c4841e8e13))) (q (q (w 0x1c3e201870d8816 0x1c3a388c0f90509 0x123c215470f85b2 0x31c1c4448f850a) (w 0x1ae616786b88e27 0x3aa38ac09b06ed 0xcbc1c347178186 0x1c6e245852e8e33)) (q (w 0xde41b9806d06a1 0x1c7e145829f0e3b 0xde2390c0e906ed 0xcfc1bb47238136) (w 0x13b61dc84ec8e4b 0x3aa393c02908f9 0xee420147298136 0x11a40fc84548e57))))))) (q (q (q (q (q (q (w 0xb5c20141f988ca 0xa7c1b94455882a 0xf5c15f83d088cb 0x1cac17686f888d3) (w 0xaa41bc472d8772 0x1cc626f82848e5f 0xb341688051066d 0xcde165871885a3)) (q (w 0x1c7238cc29306d1 0x1b8a399c28b057a 0x10aa39ac28907ce 0x1c2a184c309036e) (w 0x1c2e201840b05ea 0x59a236c45308d9 0x1cba253c4a70972 0x29c1bc472f814e))) (q (q (w 0xf3c00e81328e6f 0x884237473987a2 0x11c410c87388e77 0xdba10cc3d1028e) (w 0x100a39ec3390116 0xfbc147473f882a 0x1d0e1f583ce8e83 0x1bb43a2c3610d39)) (q (w 0xfbc34e474787ca 0x105421747498516 0xa2c161869c8e97 0x1d361ec83c68d3b) (w 0x8d4237474f88d6 0x7160c381c48ea3 0x1d2a38cc3350e31 0xfa438c474b8d4a)))) (q (q (q (w 0x1c6622d875087d3 0x11423a8c1470e71 0xee410c4753869a 0x84c12b81e88433) (w 0xa3a037c1fb00de 0x1444224425785e2 0x1d5616c83008a23 0xa3a3abc2a3079d)) (q (w 0x6240bb475985aa 0x6e425284c28eb7 0xf6431f83c28373 0x1d7616c870a8987) (w 0xabc00d8017017d 0xa2c14c871c802f 0x1d7e14d82fc8037 0x122a39fc2d50e7d))) (q (q (w 0xf123b0c1b1036a 0x131208dc3df0236 0xafc18143df83e6 0x1d8e22c8448898b) (w 0xb543134765867e 0x1d9e177842e8c4f 0x1b8a187c30f0d05 0x1a0e147831507de)) (q (w 0x8621a5c34b06ed 0x52c21a476987ca 0x1db61dd86908ed7 0xdfa3b7c0910c49) (w 0x1d9c371437f85de 0xdfe1bf86988ecf 0x1b8e18182bf0dc5 0x1baa3b8c31d0605))))) (q (q (q (q (w 0xa9c1ea47738262 0x1b437e42a78262 0x11c21eac2a306f2 0x1d0a3bac3ed047a) (w 0xa7418147438536 0xda619a8368853b 0xe1e1c3866706dd 0xe72333c65f0605)) (q (w 0x1954128477787ea 0x1de632f87548cab 0x1dee1a3829906e5 0x9423bec361051d) (w 0xfd4147477f8926 0x1e0e06483888f03 0x223c2c3b90c61 0xde23c3c01900da))) (q (q (w 0x12c40b44789854a 0x8cc2ea478b8906 0x1e3e1dc840a8f1b 0x120a3c8c0550b91) (w 0x121a3c9c1a70352 0xa3a068c0cd01a2 0x19a23cac39b0732 0xb821b4c369066a)) (q (w 0x19a6205840505de 0x15c02d814d0581 0x4de0a481368583 0x1c3639583b90e19) (w 0x78e0f1845b0895 0x10a23a2c74508d5 0x1e1c1bc4797881a 0x1a04141479986e6)))) (q (q (q (w 0x11cc11485348d03 0x8a42a9453584c2 0x1e6e33282848aa7 0x95a3cec06b0011) (w 0x7a212bc39106b6 0xe46228844903fa 0x1142332c6650501 0x7f4228479f868e)) (q (w 0x19e23d0c3470892 0x7a422847a382fe 0x154a3d2c3470f42 0x19fc332455388e6) (w 0x8a43cd466588e6 0xf5c0a481328f4f 0x1c1c1db4133879e 0x2c03181d70e0f))) (q (q (w 0x82c1e4816302c2 0x132c28c8199041e 0x11cc14284df097a 0x1d405e44cb823e) (w 0x6ac07c84ca80eb 0x1d6c20140bd8452 0xa8c1eb44cb8816 0x1d6e14883c88a33)) (q (w 0x4ca3d4c29f051d 0x75c21f47ab8546 0x10fe29c843e8f5b 0x82a3d7c4c10331) (w 0x6b438047b183ae 0x1ece15183788e03 0x1b8a3dac2bf06f1 0xe6432f46e3862a)))))) (q (q (q (q (q (w 0xeb23dcc3ad0f6f 0xe7c30247bb8636 0x14d60eb85348f7b 0x11fe00182dd08fd) (w 0x17023dfc31b0601 0x8cc1c0828509c2 0xfbc21744e188e6 0x1014177840a8b83)) (q (w 0x11c02a856285df 0x16ac021856a8f83 0x1f0e02c87c18f82 0x165a3e2c09106d5) (w 0x1f1e2ec85ab018a 0x17842da80c50b41 0x1f2e20b84048f93 0x5b41778691051d))) (q (q (w 0x11bc0fd81150c9e 0x112c224807302a6 0x9ac3e185c48f9b 0x193c288870f04da) (w 0x1c3e225844900e6 0xeb23e1c47b0c29 0xb0c3da823f016e 0xa2c16382c30e1e)) (q (w 0x10140c7818b0f9a 0x193c0b687cb05de 0x54c23781fb022a 0x112c224807308d6) (w 0x14de29b847483f7 0x192e22586b10c95 0x10c421a82f30839 0x9601280ba85e7)))) (q (q (q (w 0x10d21ebc3b907ad 0x11c2ec441d8d4a 0xd061a0828e8863 0x19a2387c6ab0739) (w 0xa2c1ce417182e2 0x1b6405546698512 0xc9c14746d986ee 0xf6c21343218642)) (q (w 0x7040e181148f9b 0x111622283bc8f9f 0x1cd614586a50e69 0xe2a3b5c3f10ed5) (w 0xca414747d1859e 0x1c7400282ac8653 0xfb41e842ad86a2 0x112c0f081fa87db))) (q (q (w 0x1d4613587508e3b 0x1f4e20a83e7051d 0x4b6096826902ed 0xde23eac3eb051d) (w 0x44c13347d7843a 0x18bc274426584ca 0xcd41c342678762 0x178c1c085808c5f)) (q (w 0x1f6e16183f68fb3 0xeb435582c30ef9 0x111c03981ec8fbb 0xafc36f407383fa) (w 0xcac3e0444786e6 0xa2437147df8632 0xbce1f882f28dc7 0x1bd23f0c37d0601))))) (q (q (q (q (w 0xc542e046f58746 0x1f161d387c48fc7 0x1cf2389c3a30e25 0xe841f443a7874e) (w 0x14d607a853487d3 0xe1a179c10f05e5 0x4b410f4387873e 0x147e1d2851e825b)) (q (w 0x1c022acc4790ab1 0xe8435c470188f6 0xda61cf83688d73 0x112a1cfc39f0c5d) (w 0x1efa225c6b108c2 0xec41e2462f85b2 0x1f9616c86848e7b 0x4de00e83cd026d))) (q (q (w 0x182a1e6c293078d 0xfda3f3c5f50526 0x18621fbc3d108d2 0x5da3f4c60b07b6) (w 0x1fae2028403006e 0x107a3f6c4b30241 0x9a3f7c40505de 0xd7422f42c7858e)) (q (w 0x119e1ed846688bf 0x11c23f8c3470891 0x12943f647f38586 0x1fd60eb820c8fdb) (w 0x11c23cdc4730f35 0x3142cd47f787e2 0x1fee1f287388ff3 0x15a2236c3d908d9)))) (q (q (q (w 0x34c3fc44318862 0x13ce16784f28ff3 0x161604880830b09 0xdda17fc11f05fd) (w 0x34c2c847fd80fa 0xe8c2d547ff8192 0x31c2ca48018742 0x15fc04285ca9007)) (q (w 0x20c2c445858b0a 0x1ebc23a4805823e 0x175408f86088f5f 0x202618e8434900f) (w 0x83a405c2bd0c35 0xac3d1480d8122 0x6b414147a38332 0x8a40788280901f))) (q (q (w 0x204e0ea82109023 0xc11d82350155 0xcd43d640ab800e 0x11bc3ee84708f5b) (w 0x162407885b08fbb 0x1c161158704902b 0xeb240bc06b06ed 0x19541c5481981fa)) (q (w 0x15b402185ac8cab 0x1bae09786ea8adb 0x4960cc800d0249 0x492008c0110245) (w 0xff2092c483095a 0xb6c3c3481b8a52 0x2076067847c8f0f 0xfb240fc2d90d99)))))))) (q (q (q (q (q (q (q (w 0x11d2093c3b9024e 0xb5420443ed8efe 0xe64190477f882a 0x3b41d64821875a) (w 0xb4c1c986829047 0xc6440c42d38632 0x1144358834e904b 0x20a638186a4904f)) (q (w 0x11f2415c3210759 0xd5c22b482d811e 0x115e256848286af 0x119a256c3ef0839) (w 0xadc1f1446788ee 0xeb21e4c3c50792 0x46410543e38656 0x32c40e422d845a))) (q (q (w 0x20b6044882c903b 0x110229bc1630a6d 0xecc1abc43d06ae 0x120c24584ab0a82) (w 0x13c0248486905f 0x20ce0ad81989063 0x10a421382b907c1 0x16b20c0c181030a)) (q (w 0x62c20442b98b0a 0x106c3a043e1830e 0xca220dc433086a 0xca620d83238646) (w 0x110220dc1630499 0x1c6c20944278762 0x16b617384128853 0x133238dc1ad0aa1)))) (q (q (q (w 0x4141d644cd84e2 0x1ee241ac31b0e83 0x7943a9483781f6 0xe6435283ac8ea7) (w 0x77e2a181de9073 0x17d22a1c0430b71 0x19c0ef483b80aa 0x77e0d9828480cf)) (q (w 0x1b1e04886c709b9 0x120a41ec29309b5 0x10c2ba483f8446 0x34602780d09083) (w 0xc741f881c30869 0x1e463c885a68387 0x1e3633f878d0afd 0xd9c2c280870af9))) (q (q (w 0x1f2e0b687ca86cf 0x210e2fa80550b71 0x21162bb822b0acd 0x1732423c0430ad1) (w 0xa5a2fbc5f70122 0x7f408a4297856a 0x25624b80949093 0x1c1224bc2610ac1)) (q (w 0x1c6a425c479035a 0x75c287471b88f6 0x8ec22d846e909b 0xf3608f83cc8477) (w 0x213e2fa80470af1 0x21462e4822b0be5 0x35606a80d7090d 0x53e0a781870229))))) (q (q (q (q (w 0x16e2429c11f0e79 0x158242ac579008a 0x15e242bc569018a 0x21042da45438a86) (w 0x1e3c0c4872a9083 0x216e02a85ea90b3 0x21762f280d30c09 0x15a201cc03900b1)) (q (w 0x39c021856f01a6 0x17940b1861090bf 0x1c7c3c3865a90c3 0x1d5c31887db0dfa) (w 0x102a1fbc3f70546 0x7f40f6417582ea 0x4d600e813483db 0x18c636286250b35))) (q (q (w 0xd9a0aac155058d 0x11ec18442c7840a 0xd9e23d86388613 0x12b231cc4770f99) (w 0x40441044ad8516 0x42e08581808cb7 0x1c120c0c3a10fa1 0x70419446c588f2)) (q (w 0x1c160c481148653 0x1c7e2bb83810abd 0x18aa3c3c0c90b49 0x6343f7462b8fd2) (w 0x1f4602285788f9b 0x1712315c62b0c29 0x202c1d647ef84de 0xd1c36f48638cd2)))) (q (q (q (w 0x1ecc0a483f690cb 0xc821fbc7570a32 0x119414746778cee 0x1b5e15186d688cb) (w 0x16ba3abc0450ad1 0x1282433c7ff0ff2 0x6b40cc44a1814a 0x21ae1b0844c90d3)) (q (w 0x109a01bc0370601 0x8c40ef4427866a 0x21b6187830283bf 0x1dc2437c31d0ddd) (w 0xa8434a48718522 0x2a41bb8379067a 0x16bc1d485e88d2b 0x13842c748019002))) (q (q (w 0xa7414748738c32 0x198c2a683930cbe 0x2a43c4466384e2 0x21de078858290eb) (w 0x1334331c6950cc5 0x18141d185b8899b 0x198c3c488008747 0x17aa054c4cd0152)) (q (w 0x2a2266c5ff0742 0xe842b740a984e2 0x106e339841a8bff 0xea62dc83a90be9) (w 0x199a17ec65f05f9 0xbf2331c33f06e2 0x123a17ec33f06e2 0x1a5623983db0466)))))) (q (q (q (q (q (w 0x197a43cc45907e5 0x125c2b4487b8e4a 0xdda24bc2810a8e 0x221a0c68f0682) (w 0x128633084a10152 0x2405285050681 0x198425088010152 0x198432f85488153)) (q (w 0xe4c1ca80a905b6 0xb7c38540a98752 0xd7e1af80ba85bf 0x160a054c0a90745) (w 0x9c405444a189c2 0x17ac25085f28153 0x11cc24b44a1874a 0xdfe1bf8300892f))) (q (q (w 0xe608a81c10071 0x13862fe83a50be9 0x141630283a10be9 0x16fa1eac3d50011) (w 0x15aa1d0c5bd0742 0x1a542e745478bfe 0x152605485d30afe 0x1c2a15cc2c70571)) (q (w 0x72414742c7877a 0x7261d48393072a 0xea22bfc77b051d 0x8fa0e4c1c90cb2) (w 0x11ac10080b902a2 0xa6c1f582c908e2 0xc0a05cc3ad0152 0x72433041518cb2)))) (q (q (q (w 0x1a443c041c98746 0xea617a84028747 0x160e1b0828f05da 0xd6c1b086fd07e5) (w 0x16f618c83130cbe 0x19cc2dfc26d0bc9 0x3dc2af45ff8392 0x1a5634f85048cc3)) (q (w 0x1582250c1b70941 0x7223bdc0f501f2 0x28c1a5480184e6 0x15ea43fc1c910fb) (w 0x1c841d646618cc2 0x1a543f0c7e10392 0x72405183408d2b 0x1a7c34a86568683))) (q (q (w 0xa7c07483788d2b 0x2f42ec48818392 0xe841bc8291008e 0x1a9c136827301d2) (w 0x3fc2a3865d0152 0x1aa444084cd0392 0x19740e48819075a 0x17f434a866d0d2a)) (q (w 0x201c3cd40bd8f7a 0xe8605485d50b86 0x1712266c0e90f69 0x11e2bc85f5008e) (w 0x72413981c901fe 0xdd615083748a8f 0x8a2a3c5470759 0x8e21a82c9029a))))) (q (q (q (q (w 0xb262cc83a50b2d 0x16662fd83a50be1 0x151a2e1c26d0391 0x1a522fdc6950cda) (w 0x17f232ec5470d16 0x3b40e58553010e 0x18540db88728d17 0x1b8c34a46a78c16)) (q (w 0x1a9c2fe46958a8e 0x3f407f80ed0af2 0x19743aa86950392 0xeb42fd8547017a) (w 0x3a435784e0817b 0x186a074c5050392 0xe942e445478f52 0x113a2e5c0a90b96))) (q (q (w 0x116419f846f0c9e 0x72407d80a90eee 0x3a433583bb10fe 0x1bbc004444f817a) (w 0x14ec2e1844f0bf7 0x1cda227c87f01d2 0x17f22e1c1c9054a 0x15fa227c7bd089e)) (q (w 0x175a2bfc393072a 0xeec1c784510d16 0x1a0c05c861d0aca 0x1d5407f80a90d3e) (w 0x163c1c983951002 0x15fc05e81c901fa 0x1a7a05cc0e9089e 0x7242828745099a)))) (q (q (q (w 0x3a605c80bd09c2 0xe9404385350bb1 0x1f821d2c5cb0bfa 0x17f405c80e90036) (w 0x131434f444f8f7a 0x3a422780b90e8a 0x51417940b9817a 0x2f63fd83e507a2)) (q (w 0x1b7a05cc0b90759 0xbce38180e9867e 0xf5401a837d05f9 0xc4c0e482a30dfa) (w 0xd605c85c30756 0xeec05c86910cbd 0x141217ec505006a 0x123a1e8c0b90cde))) (q (q (w 0x15e41eac1b70fd2 0x11cc3c6877b07a2 0x141418d83070152 0xfdc3ca80b30172) (w 0xc4c18c82fd077e 0x197a17ec5050172 0x163c38a83d186b6 0x141405c81c905fa)) (q (w 0xc1c23983d485fb 0x2a4059878d0172 0xbf432b40b381f2 0xf563db80b885fb) (w 0x2e428285bd05f9 0x202c34f42fd8cae 0x113e17e80b907ef 0x2e4247c3250d3d))))))) (q (q (q (q (q (q (w 0x133617e84c58c2a 0x163c33283d30165 0x3dc2ff872300fa 0xb0c15e864d0af2) (w 0xe5c34f83210b4a 0xbf405c81c90726 0x113c1df80a90bae 0x196405c40b3899a)) (q (w 0x202c34e43d385fa 0x2cc227c0b90d3e 0x2ce1e984e105fa 0x1dec2fe86290941) (w 0xb0c15e85f90d5a 0x1a7c35283211016 0xe4c2c780b30172 0x6642dd42fd872e))) (q (q (w 0x71c0ab81170f4e 0x80c400816f022a 0x7bc03c81590012 0xd2403e80a70812) (w 0x11cc1b9864d071e 0x1a9405981c90152 0x1a7c16282bd0586 0x2e41c983210ef6)) (q (w 0x166203cc58f072e 0x1e20abc2c9074a 0x6dc25e855b0f2e 0x125c2bc84df09c6) (w 0x11cc19084c50ef6 0x1e342c780b9060e 0xe5c13280a90482 0xbf40ab839308ba)))) (q (q (q (w 0x1e62c78505072e 0x1e4282844f09c1 0x152203cc1c904da 0x11341d081cb0aa6) (w 0x198c1b0807d0ef6 0x159432f887b07aa 0xc64183858f1002 0x1e401a80b90636)) (q (w 0x197a054c0a90f1a 0xc6401a80a910f2 0xd605c80790626 0x17f43de83930de1) (w 0x1e418980b3006a 0xb7416340358172 0x170c1ad80090dfa 0xc34059865f0682))) (q (q (w 0x1e4054c0b90632 0x1a7c3de85fd006a 0xd605c80790626 0x1a7a03cc35b0e29) (w 0x2e40e4809b0c9a 0x7fc03d40b3806a 0x138203dc0bb0182 0x2a2059c5050166)) (q (w 0xd42fe809b10f6 0xd605c80b30392 0x2cc01a86590f79 0x1dec33040358172) (w 0x2ce23b86148153 0x18442fa81810c09 0x3063c386048173 0x55e07980ef0ac1))))) (q (q (q (q (w 0x5be01a80d30711 0x1f420e3c1050fa1 0x71e0e383ad0642 0x19520e4c1050ead) (w 0x7be01a82cf0ffe 0x7fe2d780ef0b35 0x1e0a101c0f10af5 0x90636f832f0d86)) (q (w 0x9963ca80fb0ca5 0xee417a86910739 0x19cc32a42c38e5a 0x18140608861059e) (w 0x9cc2e285f50c22 0xb1e1328035048a 0x102421983f10389 0xbd4176874b0d32))) (q (q (w 0x1c3c1ce83ab01fe 0x19a416186df06b6 0x716163826504e6 0x68a163c16303dd) (w 0xcac0df86bd026e 0x1f42bc826f06f2 0x13cc02281590b8a 0x19cc07781ef058e)) (q (w 0x181430885a50b72 0x9d20f7c1c50bea 0x6742378115046a 0x10cc1f88443030e) (w 0x1d2c34c84030812 0xe741d582f505da 0xb0c36f835b0e1e 0x714122866903de)))) (q (q (q (w 0x41442a85f4830f 0x61c0e287950ca6 0x71622d86ec830f 0x10d421983f10d91) (w 0xb1e178851283df 0xb2617882f50d31 0x8da178c6c30171 0x1543f7423787e2)) (q (w 0x13b419b870c85fb 0xc9c1d6430d806a 0xe6c3ea846a8627 0x110c1e743378732) (w 0x85a1a0c3eb053e 0xf2c224421780d6 0xe261b0837308d6 0x11ec16180c105e1))) (q (q (w 0xb0e01a81870c2a 0x1ae4263830d0c21 0xcda178c0350aaa 0x119419782f10682) (w 0xb0c1cc839b0f2a 0x185423d86050bea 0x9042d242c3830e 0x185423d86050cd2)) (q (w 0x90601a82c3030e 0xc242bc81050625 0x17d43f484950a66 0xbc601a861508f6) (w 0x6dc2c784e50e21 0x15e4391822108ea 0xeb419082bd0fe6 0xe6430a847b01f6)))))) (q (q (q (q (q (w 0xb0c120879505e2 0x16e20c3c035030e 0x9041cc8187038e 0x3bc10141878bea) (w 0x80e19386d0838f 0x9062d580f30ad5 0x1252161c2a10c85 0x134407342f1806a)) (q (w 0x8bc2414309806a 0xc4e0d6827e861b 0x1542193c7ff049d 0x11e430c4337806a) (w 0xe6601a85308683 0x71c2be80f50b21 0x169407785b8838f 0xe861ad86de8737))) (q (q (w 0xe9642180ff109d 0x210a1e5c26b0bc9 0x61c1e585c50b7e 0x67442185c4830f) (w 0x15c408f8566833b 0xf4e40b86d88797 0xfca1eac35b10d5 0xd4362444386c2)) (q (w 0x164407b8562889f 0x117601a854e81ef 0xab207bc15701ed 0x55e0c386df0742) (w 0xe2a073c03501cd 0xd41b642ad806a 0xdbe01a836e86db 0xe321b5c03506d5)))) (q (q (q (w 0xd417d438b806a 0xe3601a86d485f7 0x155a1d0c03508e9 0xd42aa4465806a) (w 0x11d601a863a88e7 0x94a23bc03509d1 0xd42514253806a 0x125e01a8782892b)) (q (w 0x143a133c03504cd 0xd429b44a1806a 0x12f601a87ae8947 0x212a1f6c03507d9) (w 0xd438d44c5806a 0x134601a884c899b 0x18c2270c0350c55 0xd442f44e3806a))) (q (q (w 0xd601a841889d3 0x1f4285863501cd 0xb2c1768693055a 0x55e34f81568833) (w 0x169a1b6c50106d9 0xc0215cc5850572 0x116c08a44f38ece 0x52c08a45058a22)) (q (w 0x62c235847108b6 0x143e25685c107de 0xf8620b83e10865 0x2142eb82390b1d) (w 0x9cc2e245138122 0x6ec2a185c48a63 0x14d61dd85050652 0x11ac21784590dc1))))) (q (q (q (q (w 0x14842ae85d68a6f 0x88428981cb0426 0xebc237844d0786 0xf0e348845906b6) (w 0xb1c29a819d0811 0xf0c14782f505da 0x185c2fe85f50526 0xf0a0cec5b90c16)) (q (w 0xc04176839d0c7e 0x1e542fe85b9033a 0xf9430583f107b2 0x11320cec6170a6e) (w 0x11641ad846f0d42 0xa4c11482fe858f 0xa3c17683010bea 0x175c2e28087058e))) (q (q (w 0x3f413882730b1e 0xfc41f2860b033a 0x17f430b853707b2 0x67630b850f075a) (w 0x45217ac87d0bf5 0x11641ad83e10dba 0xfd4063839d0832 0x3b429d82f50b72)) (q (w 0x19a429b83f1075a 0x18140ce818701ba 0xeec1d142f58c2e 0x19a429b83e505ea) (w 0x185c0ce818701ba 0xfbc14c802281bb 0x8e3ca81050206 0xbd6351837d06e5)))) (q (q (q (w 0x14ec01180dd0b49 0x67430b8187075a 0x1a4428d86f28047 0x37616582fb09ee) (w 0x193c00280970049 0x84c12a85b9058e 0xd6c204844d0786 0x182c237815306c6)) (q (w 0x1db422c846b07b2 0x182c1ec829301ba 0x1c0c2fe846b0d9e 0x1a9417985f508b2) (w 0xc9419583190756 0x8e30b8023060e 0x17040a5818b0229 0x11c422d8325095a))) (q (q (w 0x8c34f83ef08d6 0x10b437c40238c2e 0x18944014025863e 0x10c2e2409781ce) (w 0x52e13585c481bb 0x1fba0a9c201047d 0x10c3f7419d901e 0x29605284068403)) (q (w 0x1b020ccc13d0331 0x4920c5c6ff0316 0x3b441041258332 0xb1e0b182528427) (w 0xe2a179c33508b9 0xec430742fb866a 0xe8e24e838a864b 0x1d121d5c3b10a3d))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c01183c38872 0x2141cf43e18682 0x16e4181858f0522 0x194401180ff020e) (w 0xfbc34f86050632 0xfd63e1834107c2 0x16e40848513002d 0xa3c1b187950ca2)) (q (w 0x1814148839f05da 0xfbc18082cb0d3e 0x1d1c18c85fd07c2 0x1f0c1a080230872) (w 0xd8e13885d6802f 0x5c412858f010e 0xb2c3028291073e 0xc6401183010d3e))) (q (q (w 0xd042fe83e107de 0xb2c1fa83030f86 0x1f0c2fe83190602 0xf8617682e0802f) (w 0x2442c780fd0b71 0xef41d443f5810e 0x1f0c01184390e8e 0x1b6c2c743a98682)) (q (w 0x14741b780b50bae 0x126424984ff01be 0x125c1b4850b0a0e 0xcd433985a50182) (w 0xd043e180230c0a 0x5c1d283ac816b 0x2d42f281710b8a 0xf841d4828f06c2)))) (q (q (q (w 0xa4c1de83ad01da 0x17d421c87470c16 0x8c2fe8669002e 0x1eb206fc3410f86) (w 0x5d42f280b508a6 0xdbc16584fd0a72 0xcd407683f5073e 0xd043e180230c0a)) (q (w 0x17942c180b482e3 0x37c0b885d704d2 0xef41d680ed0cd2 0x10e43a3860b0526) (w 0x17d41a087c30046 0x1a7a05ac5fd002e 0x8c21c80b50e92 0x1e5205ac3410f86))) (q (q (w 0x8c21c80b50e92 0x184205ac3410f86 0x1a7c30283350756 0x17f435e83d907de) (w 0x1d1c30580170bea 0xd043e180230872 0x1142fa40b5816a 0x2d41958579002e)) (q (w 0x9cc02340df8f86 0x5c06f85b9008f 0x5e3e180b50656 0x1f0c18c832b008d) (w 0xcac2bc80450b72 0x11e3e183190bea 0x11c1d6835b0e41 0x14ec00440b5802e))))) (q (q (q (q (w 0x10e43a4874702ae 0x5c1a087c30046 0x29411a8039008e 0xbd435f874507e2) (w 0x2d4084874702ae 0xeb41ad8377016e 0x11c3ca836108de 0x8c21c80170e92)) (q (w 0x16201cc7c30682 0x2ac2e2803d037e 0x175c11f82ff0226 0x1afc05a81090072) (w 0x11bc03e80b70442 0xa341ad836106ee 0xf643058795075a 0xbd4148874507e2))) (q (q (w 0x5c3a4874702ae 0x1f0c1a080230872 0x1d1c0ab8781008e 0x10e400b8749008e) (w 0x5e3e183410046 0x602011c76b08e1 0x75c10840398a12 0x11e223846a807b)) (q (w 0xdba055c2f10e61 0xbc426f40b5866a 0x138c04b85da816f 0x100c17586f8812f) (w 0x1ba415e83ce81bf 0x5d62ad847682e3 0x8d61c0808506d5 0x165a11fc50106dd)))) (q (q (q (w 0x10fc23942eb81de 0xbfe19a86b885eb 0x11d21a0c31d0865 0x1c40044369802e) (w 0xe7e110847080e3 0x54e235815308e1 0x83a1d2c52908ed 0xc6c36843a9832a)) (q (w 0x11ec0d680aa8757 0xf860fa8484879f 0xf221fac1031071 0x5c3204207840e) (w 0x2c0af8678880f 0x135c24a82510056 0x15142ac425188e6 0x5c19b441989be))) (q (q (w 0xa4c1b68474885b 0x6bc0d9830c86db 0x14320d7c2830502 0x5c239430d81de) (w 0xe961d283fe887f 0x178a1ffc0ef0b3d 0x5c05544478456 0x176c0ff840688d7)) (q (w 0x180406985e0880f 0x12660eb8252892f 0xdc0c4840102f1 0x5c25e40378346) (w 0x68e12e810c82f3 0xc041818137006d 0x9bc0df88090682 0x9742414037863a)))))) (q (q (q (q (q (w 0x4de072882d049e 0x12541c6881d107d 0xe8424981cd026e 0x5cc2054137802e) (w 0x14409b417385ba 0x97c11383418096 0xbc426f8283050a 0x109c2f3449d802e)) (q (w 0x17a42f885ed0bd6 0x2d614980b4895b 0xd76237835d06a1 0x15a2271c8290315) (w 0x18cc18244f78402 0x4d609a830289fb 0x141e021871f0ad9 0x10d2285c8770b55))) (q (q (w 0xa343a5450d87e2 0x144e23d880e8a1f 0x21e20efc47903bd 0xa2416444798516) (w 0x141e07085068593 0x13820cec47b0339 0x5c14140b38166 0x9618c802488f7)) (q (w 0x169a059c4630165 0xcac2bc44e18456 0x85e10b844c8a3f 0x10ba290c41f0df1) (w 0x105406f8433029e 0x20c2e640df85de 0x217405c414f8b0e 0x160411985e28173)))) (q (q (q (w 0x7ce0f98066885f 0x171a29ac4e10b6d 0x8ac3094447888e 0x1ffc1f645378ba6) (w 0x153e33985e48a93 0x100e20187050815 0x143c376868d0ef9 0x6f4286440b87ca)) (q (w 0x116e22d871c837b 0x159419b450d8806 0x129e0be84a68a1f 0x1546127824d005e) (w 0x1a7a2a9c29910d9 0xd6c33342038406 0x155e15186fd0aab 0x3b42acc7bb01ed))) (q (q (w 0x31c3ff85948ab7 0x165a2aec7f90bb6 0xe0420c456b84c2 0x10660b183ec8703) (w 0x16822b6c0f30add 0xfb22bdc5b501de 0x1d222bfc0c904c2 0x20cc24145838872)) (q (w 0x161611182270f26 0xfea2c8c08d1025 0x11ba172c2e505d2 0x11641a1844d00de) (w 0xb6418a830f04ae 0xa7c3cc846880df 0x115406f42578772 0xc560b1863681bf))))) (q (q (q (q (w 0x1a222cbc0170741 0x16d22ccc31b0632 0x157a2cdc57501e6 0x167e07880f307ea) (w 0x2aa0bac1750855 0x15b42d740ab834a 0x16bc21385b28adb 0x3c42db45af8b62)) (q (w 0x69425e458d8b1a 0xb5426545bb82b2 0x11bc1b2828e8b7b 0xa9a05fc0bf0fe6) (w 0x5d4420436587ca 0x9bc1ec85c50aca 0x9c415380170636 0x5d633a830706ca))) (q (q (w 0x5409a84fd017d 0x9bc10f8129003a 0x5611c809d02ea 0xeb408182ed0739) (w 0x7b43b1865f0602 0x11bc00a844500e6 0x560ba80050472 0x208200ec2cb0d99)) (q (w 0x217435b4073820a 0x124405fc58f0b72 0x4a600a85fd06d2 0x4a407687b9038d) (w 0x5643a8271002a 0x5c1418203038d 0xa0a094c3970a9e 0x4d61cb854f01ee)))) (q (q (q (w 0x17142cc829d0d2d 0x5c05b812882eb 0x9bc2a6817504e2 0x4d205bc269002a) (w 0x9c400b83a109ca 0x54137854d02ea 0xeb200ac0b704d2 0x1f3420240b78cee)) (q (w 0x4cc1b883908253 0x1eac00c8788826b 0x85c23741758a32 0x7b619f845906ee) (w 0xfc40114217851e 0x3a614580e88047 0x209a10fc389051d 0x10440e423983c2))) (q (q (w 0x123c1d6404181ce 0xa7600b82f08507 0x1941c542a789be 0x11d428480cd092a) (w 0x336174841080cb 0x20c24a82490419 0xe32174c3a109a6 0x5c24a83990492)) (q (w 0x74c199844085db 0x14ac296847d096e 0x50421184130852 0xadc016800f0306) (w 0x11dc316873d097a 0xe9417384730a72 0xfdc0c3400f8762 0x74e1eb86168307))))))) (q (q (q (q (q (q (w 0xb9e1f6827b0979 0xc4427e803b0581 0xc5c336828e8583 0xc463cf861685e3) (w 0xdfa199c0830b1d 0x31c18443658dc6 0xdfe22886168613 0xe2619783af0876)) (q (w 0x185a1d0c243105d 0x19c41d643d78e5a 0x10161fa833287ef 0xcda1a5c34b0c2d) (w 0x5c2f0863d0af6 0x1eec1018186866f 0x71c10180f68823 0x62c0e281148827))) (q (q (w 0x6f60de85c48317 0xc4a0e2c0f30ae1 0x3c42af4313802e 0x3cc2be44238ac6) (w 0x154207cc42301f2 0x108e09f81d70446 0x116a214c4af0c2d 0xd1c30b443b8772)) (q (w 0x7860f08616868f 0x185a222c4490c2d 0xee430b4449889a 0x79e0f386168773) (w 0xa121dfc439077d 0x5c13f4285802e 0x7ae21c81ea84ff 0x185a1a8c43906a1)))) (q (q (q (w 0xd0c30b433f867e 0xd161a286168687 0x10921a6c34d0c2d 0x116430b4425802e) (w 0x7960f28616889b 0x10aa140c0170501 0x10e41de442b802e 0x11463598616877b)) (q (w 0x185a1c6c0170719 0x1c0c30b445989da 0x11ce314861688b7 0x11da232c01708c9) (w 0x5c0fc4475802e 0x94e00b825283f3 0x185a23bc6910c2d 0x5c24a448f8d62))) (q (q (w 0x12be3b28616892b 0x185a25bc4390e8d 0x1cac30b44bd8ed2 0x13f630d861689db) (w 0x1cca10cc2190c2d 0x144430b45198872 0x14ae38c86168a23 0x185a1f4c01707d1)) (q (w 0x10e400d452d8f0a 0x14e63d286168037 0x185a2a6c7a10c2d 0x1c3430b41fb83f6) (w 0x78e0f186168aa3 0x185a133c01704cd 0x112c30b455f8c96 0x15963f886168897))))) (q (q (q (q (w 0x12821c8c3910c2d 0x5c40844a1802e 0x16fe35786168b33 0x185a251c0170945) (w 0x5c08545c1904e 0x170e3c786168217 0xfb2093c1270c2d 0x216430b43ed802e)) (q (w 0x134600b84d08b97 0x185a2f3c8650c2d 0x11e430b45e990c6 0x17b63a9861688f3) (w 0x185a01ac0170069 0x61c30b45f190f6 0x151e2a38616830f 0xbca22ec01708b9))) (q (q (w 0x141430b42f3802e 0x117e21c845e8a0b 0x1262186c0170619 0x5c1284499802e) (w 0x6be00b81ae84a3 0xbfa1b6c01706d9 0x5c1d242ff802e 0xd7621c835c874b)) (q (w 0x185a21cc4390959 0x5c17a44ad89c6 0x138e3b1861685eb 0x15fa287c0170a1d) (w 0x5c1cc457f802e 0xb1e00b82c68733 0x1522037c06f0c2d 0x143430b4549802e)))) (q (q (q (w 0x2ae00b80aa8a1b 0x185a12bc2570c2d 0x5c20c42398472 0x87e10f86168833) (w 0x16ea09ac1350c2d 0x7b430b45bb802e 0x17e6392861683db 0xba2074c0e90c2d)) (q (w 0x5c03242e9802e 0x17fe00b868080cb 0x185a007c017001d 0x60c30b43d587aa) (w 0x5e00b82e68307 0x185a10bc2170c2d 0x62c30b42e78822 0x8ee11d86168317))) (q (q (w 0x11ea208c43b0c2d 0x120c12f824b02fa 0x139411382230412 0x18f42f0424b8926) (w 0xe601c83688877 0x11aa300c2290731 0xec440d460f8f1a 0xf6c39e461788ea)) (q (w 0x18760eb838c8c37 0x9fa314c1d7058d 0xe5c0c3427f854e 0x18ae08187b8854f) (w 0xd5a318c62d08e9 0x122c29f8525040e 0x81e11182270952 0x3262d180c90c05)))))) (q (q (q (q (q (w 0x4610680110415 0x16fa254c11d0421 0x1ae29c831100d6 0x20ba06bc0d70931) (w 0x8ac140431184be 0x8fe11f83688a73 0x36606c80db0011 0x36e02180550615)) (q (w 0x15a427480d30745 0x2416d82690ade 0x3e419780430596 0x16e443a80a1060a) (w 0x2863f7807d00da 0x282182c3cf0bc1 0xc6c28340a18c8e 0x171423284ff06d6))) (q (q (w 0x5433e85fd04de 0x1b4197807d015a 0x22056c0a10b72 0x27603680ad013a) (w 0x191403680a10dcd 0x8fc2fe409d813a 0xdc4148807d065e 0x196433e409d813a)) (q (w 0x1b9c04e806d0162 0x6b4215409d80da 0x2b611582ec8143 0x274058c3710aa9) (w 0x1b440c80ae813b 0xf4404e80b10cfa 0x1b9a036c09d04e2 0x1b41b9409d871e)))) (q (q (q (w 0x2c61a88186815f 0xcea06fc73f01bd 0x8fc1aa806909f6 0xa4028829306da) (w 0xcac3a04069892a 0xcee0bf878a8617 0x1d521a1c34309c5 0x157c096406f80de)) (q (w 0x1f6a096c11303c2 0xb8433a865f089a 0x100c21482ef082e 0xe440fe8255022a) (w 0x11cc0a4844506fe 0x4c41dc80050006 0xee423b41e183a6 0x1f4c2dd843283fb))) (q (q (w 0xa3c29682ef063e 0x7840fe834f04ae 0x141dc8473022e 0x74c09785c50006) (w 0x143422686fa8007 0xee400181fb07d6 0x74c09884730292 0x45e2ab81868007)) (q (w 0x1f6c097c34509c5 0xb84181865f004a 0xd3a012c1490012 0x94003839103fa) (w 0x9ac0d085c305de 0xee4099847303a6 0xdfa012c1170006 0x4c60e983b90436))))) (q (q (q (q (w 0x74c1dc821b091d 0x1f5c1a741a1804a 0x940e981310342 0xdf41bf4131800e) (w 0xee41f5850d0436 0x4b422541498292 0xee40a4821d0436 0x4c4012847303a6)) (q (w 0x123c0f28008825b 0xbbc33382e08293 0x4c40a4812d0b86 0xe1dc8003004a) (w 0x11a410a847108b1 0x961dc82ef051e 0x941c8875108b1 0xb8400385c1069e))) (q (q (w 0xa3c14d82bf053e 0xc1dc82ef0b86 0x1d62012c3b908ee 0x13b400183d70536) (w 0x1b84096c3b908ee 0x1c0bb413183fa 0x212439c85c104d2 0x107428881450336)) (q (w 0x11a415f829f0aa2 0x100400183b90512 0x7f4012812d0312 0x188414040038262) (w 0x3cc235402581ce 0xb5c147412d836e 0x71c03980f88263 0x203401481f2828b)))) (q (q (q (w 0x18d426984dd0422 0x5de1dc844a8293 0xa0c4c0730af1 0x66e154837b068e) (w 0x18620d0c5bf0005 0x13423e41e1898a 0x1f43d941fd80a6 0x6540a442158bfa)) (q (w 0x2442cb846b009e 0x34606880e68293 0xe0c1c587270a05 0x127c07341958d76) (w 0xaa40e9420d841a 0xfb200cc19b0032 0x10ec2f083370326 0x1a7c14d81508337))) (q (q (w 0x74e1d8860c82a3 0x682075c0ed01d5 0x2641a540a38146 0x162c32d859a8437) (w 0x75c106421d81e2 0xdda12ac5e1092e 0x9ac01b40998132 0x95e070855c806f)) (q (w 0x1b9a135c0e10ab5 0xb6c34240b18162 0xaa62cf80f6853f 0x211215fc0c507d9) (w 0xb6e2168281036e 0x1842177c1d90421 0x18c439e425184a2 0xcde17b83f6863f)))))))) (q (q (q (q (q (q (q (w 0x175a1a2c0fd0505 0xf7a100c5b90402 0x15fc250813f02fa 0x153c216839900ca) (w 0xcdc16581050b4a 0x10842f282050d9a 0x3c4134885d0c0a 0x210c2dc83ab0b1e)) (q (w 0x9c410282010af2 0x1f240cd41058fde 0x934017824e82fb 0x16d410e857a805f) (w 0x128410484948337 0x95436382148403 0x82624b85e103ae 0x93210ec3b90721))) (q (q (w 0x123424987f504f2 0x9560eb84650b2e 0x14e2007c00f0c2d 0x25219bc51d09aa) (w 0x5840e640958902 0x124c12783ed02b6 0x20c4086424f8b2e 0xd461dc87388697)) (q (w 0xa9a1aac48109e1 0xdda153c7950a32 0x55a03dc07b06be 0x93a161c2c30e5e) (w 0xb0a1afc279044e 0xde2161c0a70f12 0x2a405387950542 0x29c07680b70586)))) (q (q (q (w 0x29c3ca80f6814f 0x71a05bc823058a 0x29c05b801f00e6 0x29e0538144803f) (w 0xe5c3ca80b106e9 0x208c00280770cbe 0x3b4053809f0176 0x29c04f807b003e)) (q (w 0x7e00f800501da 0x1dea03bc3970825 0x3b41d683930642 0xddc04d83970b1e) (w 0x7e00f80d880f7 0x3b4394882b0151 0x1ec19e801f072e 0x534013401f80ee))) (q (q (w 0x1aaa013c05700b6 0x1ee4153405781da 0x26c34d871480f7 0xeb4076807b0152) (w 0x15e00f80ed00ae 0x8a42d081ad04fd 0x163c19585d701ea 0x3b413888210a9e)) (q (w 0x1e402b82730b8a 0x15e41180570642 0x16a203cc86709a1 0xe6a04dc59501de) (w 0xcb204fc21300ae 0x9e430e40a78d56 0x3b403d40a989a2 0x15c04f80f7003e))))) (q (q (q (q (w 0xcfc2268448803f 0x7e00f882280af 0x175a01bc0370b89 0xbc204fc5c504de) (w 0x7ac12c40b18c4e 0x5143158558816f 0xe5c03d40bb81da 0x9b407683ad0736)) (q (w 0xa2c2a3401f803e 0x4fc0cc407b843e 0x8440e5838881b3 0x49207ac11f107a) (w 0x121c25a40f784be 0x108a091c123024b 0x6663fa814d84ee 0x127201ec0910079))) (q (q (w 0x17920ccc0910332 0x71e30285d70ede 0x7ae2e882ff0b99 0xaaa0ddc1bb0865) (w 0x2442eb42138512 0x9ce22b8010843f 0x19e0fa824900cd 0x129a144c3ef0f29)) (q (w 0x15241cc81d1027e 0x135c2a78327085a 0x10142eb413f887e 0x7ac119809483a3) (w 0x1e41cc81db07f2 0x7442a78327027e 0x1440258055006a 0x1864070843f09ae)))) (q (q (q (w 0x179402a85c504de 0x3b41f182a8812b 0x2560708095027f 0x74606981810c21) (w 0xc21f84c70bca 0xfd40a74095812a 0xfd42c3414f880e 0x7ae07081ff01e2)) (q (w 0x1734115814f05d9 0x139402a85c504de 0x176c30181eb0b2e 0x17f204ac0e1012a) (w 0x53e03e80910342 0x1ecc0f5c2f30bf9 0xa2e069803500fa 0x171200ec01d05f5))) (q (q (w 0x1602150c26f1076 0x8d42b482a78756 0xda428085e30086 0x8d4069801c846b) (w 0x17f419a843f098e 0xa8413785c50dae 0x165431587d8803b 0x175c38987c50ede)) (q (w 0x17d42ab85fd066a 0xda426384910a02 0x7604a801d087e 0x6bc0ef825f0345) (w 0x13220d1c47d090e 0x7d40d7c1dd1062 0xc741c082a683bb 0x77e14e80430ad2)))))) (q (q (q (q (q (w 0x6be0fa8063035d 0x4520fac0950be9 0x1c16e82390b96 0xf9c23942358772) (w 0x794247828f0536 0x1cfc2ab82350012 0x4ae1dc812b0ee6 0x9bc2e28771108d)) (q (w 0x17120f2c1f50546 0x7942fe826f03be 0x7d20efc1f50bc6 0x77420c41e58aae) (w 0xb2c06982c700ca 0x10c2bc831d0602 0x9bc2e28611040a 0x740fa812b03be))) (q (q (w 0x95c2a78024803b 0x941fa858e804b 0x126c11580910702 0xc6430c81c70bae) (w 0x740fa81e50bfa 0x962ab85f6803b 0xbaa00ec01d0c09 0x4ae070850b07ea)) (q (w 0xaa4095831d0759 0x38404a801d01da 0x2564168482803b 0x97c12e802b036a) (w 0x1284129849d006a 0x34c2ea861303ae 0x4de0da813683bb 0x1f020efc2fd0bb1)))) (q (q (q (w 0x15ac13785c500e6 0x3842cb84e5033a 0x6760ef82fd0bde 0x7430a41df803a) (w 0x175c09b844e83cb 0x13442eb413784be 0x7940258051026e 0x77c2f280d303ba)) (q (w 0x14630285f5003a 0x17141e783ab085d 0x4de2f084f704de 0x1441458051003a) (w 0x14dc10441dd8c0a 0x774028801d0ba6 0xcd4048838683eb 0x155c16582910bfa))) (q (q (w 0x15a418d87bf0606 0x7d42e38447025a 0x175a0fac05103ba 0x18d42ab85fd0ede) (w 0x1440fa82098b2e 0x2a2028c60503ba 0x34c17940a98122 0x14400f85fd0bca)) (q (w 0x15b432d858681a7 0x3c407080d303fe 0x7c0f5405180a2 0x77631580f881a7) (w 0xe34008808f0249 0x6c40da806507c2 0x113c29c84c5059e 0x178c2e384470bbe))))) (q (q (q (q (w 0x165c02584d309ca 0x17d41b4850903a2 0x79400181df0c0a 0x4dc008c0510782) (w 0x22c1a5404b803a 0x8c412f85570bfa 0xf3c2668035045e 0x12c30c826f0b8a)) (q (w 0x1814008801d0c2a 0x12e0288002806b 0x1942fe83e10da5 0x15a43df82cb0aae) (w 0x4b426981b1036a 0x17842cb844f0732 0x742f185c7088e 0x82401a801100a2))) (q (q (w 0xbb200ec0350022 0x180c2e6822b004a 0x4401a801d0bb6 0x163432d85768023) (w 0xda428480b8803b 0x7741cd40258096 0xc4171403581c2 0xb04180829b004e)) (q (w 0xc6c33a86470756 0xe6c076804b006a 0x46012801101c2 0x12ea012c44f0bad) (w 0xc60b38027890e 0x12740d881b50681 0x12e2ea8613006b 0x175c2d280c5066d)))) (q (q (q (w 0x1461cb854f0bca 0x1862032c0910159 0x44150805180a2 0x1c2c04e84588173) (w 0x107204ec3b90726 0xe4c1f38469033e 0xee422841258d3e 0xee40928274826f)) (q (w 0x59e1cb854e824b 0x67e00884470732 0x67c02580ad0bad 0x1ac2fe821f024a) (w 0x4405c82a10772 0x1d7a025c5f501c2 0x2b616c869f0cb2 0x1da025c0110096))) (q (q (w 0x12c00880b981c2 0x4960af824c8097 0x31413082010619 0x17f20afc29d09be) (w 0xe542a3419f8b7e 0x80c3e041d18726 0x77e39a869e83bb 0x676008804b033a)) (q (w 0x6720f2c3970b49 0x676070801100ee 0x77e02581df0021 0x59e30a81670999) (w 0x77c13785c50022 0x77c1cb826a83bf 0x16020cec19d0022 0x14400841df8c56))))))) (q (q (q (q (q (q (w 0x1f42df4051833a 0x8ac03282ed0bfa 0x1442f285d70c32 0x1862028c19d0022) (w 0x80c2c040658456 0x1dc028419d8ad2 0xafa008c0e10022 0x16b41d2405184c2)) (q (w 0x15041ab824707fa 0x97412f848b0a5e 0xc7a0f5c4650486 0x11ac0f581410276) (w 0x121a0a0c3b10732 0x12541d2800b005a 0xd5c0ed8249048e 0x97c245810d0a82))) (q (q (w 0x7d6232824304ba 0x7fe2ce83f50b11 0x20403f803f090d 0x43424181b90082) (w 0x1fe0d981888083 0x104021830b0af1 0x163c119846b00fe 0x153c12e825f07ea)) (q (w 0xda424885e50842 0x64c01584a68083 0x163c1fa85a500a2 0x10b411782330462) (w 0x1462f280410732 0x14203fc2d50d25 0x942028c61907f2 0x1694062854b03b6)))) (q (q (q (w 0x8cc118858f07ea 0x124c0208399045e 0x186402885e50b2e 0x10ac0c280cc8083) (w 0x8bc11882770c72 0x4b40c4405187b6 0xa74299854f00a2 0x1461fc86150c16)) (q (w 0x14429c84cd013d 0x4414e84df0c32 0x482028c0410c2a 0x12cc20782b301b6) (w 0x129431c842b09f2 0x8ac11882770916 0x184430a829d0a66 0x179412f825d0026))) (q (q (w 0xb9420784248103 0xd6415a84ee819b 0x11ac05984670ec2 0xa742a2825d0102) (w 0xec4372861b0bca 0x119428d860b0c22 0x6c43f640818c2a 0x14e4266822f0462)) (q (w 0x3340408399085a 0xec430d86e50026 0x18543f480510c22 0x14cc28d85270c16) (w 0xa74232843f09be 0x4e02086190022 0x792020c0e500d1 0x14642e85e5018a))))) (q (q (q (q (w 0x4b401f882d0495 0xa3a040c4950b2e 0x68a059c2990bf2 0xeac2c7403f807e) (w 0xf3c2bc8233018b 0xa8413785c501ba 0x4c30c81050c2a 0xec010828e819b)) (q (w 0x61c18b805b00ba 0x163c2bc85f90202 0x6942fe85a5007e 0x71c0af80890106) (w 0x1f406685d7004a 0x125400584df0922 0x4c30c829d06d2 0x15e2010c5e500a2))) (q (q (w 0x22c2c7803f0406 0x2c2df85fd010a 0xa7424a84df00fa 0x14400985e50c32) (w 0x1fc18040138042 0xd92010c07d0be2 0xe1402040258632 0xfe14c87588077)) (q (w 0xa3a020c0b306f1 0x196c40a40518d1e 0x38407781c50b3a 0x4a02dc0110026) (w 0x34c302405d81c6 0xaa203fc01300ba 0x7e2042c0e10756 0xab419882cd050e)))) (q (q (q (w 0x142414e854508ba 0x139c29f851506d2 0x72045c01f0bfa 0x4c070839b01e6) (w 0x2ce070813e803b 0x14240c0808b076d 0x17d43f386e506d2 0x7c2fe819b07b6)) (q (w 0x2cc232851b01c2 0x1fc02d801d00ba 0x15e200ec0110026 0x4c07880f3018a) (w 0x4a00ec605003a 0x62a009c01d0172 0x6d4142401d8046 0xfbc10b4023844e))) (q (q (w 0xc8c2198435082a 0x4f4091405b837e 0xd1c1ca807a80bb 0x32c02e821080f7) (w 0x11ba02ec1d70fea 0x1e741bf407f889a 0x1154147406d80da 0xc2045c3b9026e)) (q (w 0x1264044802b02fe 0x1d6a018c00b09a2 0x17e405840b3823e 0x10640d784948163) (w 0xd5414a40b9858e 0x23e048808f0112 0x13c0ec81cf0cf5 0x316232848d0422)))))) (q (q (q (q (q (w 0x13c10881f3041d 0x142065c029023e 0x1461478299015e 0x18d426980cb01cd) (w 0x1f410f819e815f 0x176c05a85d88197 0x11442b40b58bba 0x33607084950f8e)) (q (w 0x8fa04cc3490131 0x1644383809301ea 0x47c149883d009a 0x146c2cb84d307f2) (w 0xe5c2f440d388ca 0x64413a40db8bce 0x39e0b585c481bb 0x86207ac1910979))) (q (q (w 0x64439c41218322 0x4f60c884ca8247 0x1faa099c1910265 0x49c2e2416b8322) (w 0x2f60c880bc824f 0x143a0b9c1730b89 0x6440ba41818322 0x4d60c8813482eb)) (q (w 0x17120c2c1910b79 0x6ec2e241898dd6 0x6460c883508317 0x17f202dc05b0b89) (w 0x84c1704193803e 0x93a099c13d0266 0x1f4049819f8e2e 0x165c269811f041e)))) (q (q (q (w 0x68e115827f0352 0x1f404981a9033d 0x165c269820f04fe 0x4e00985b8833f) (w 0xe6c19583f501f1 0x14c400940f9875a 0x153a0d7c4c5034b 0x1854115839904ca)) (q (w 0x68a0d7c013035e 0x179438b8017048e 0x134c105820f00fa 0x3b4009811f0b2e) (w 0x8ac0d281af0326 0x1e8a00bc6190c16 0x47c10885910126 0x18dc015833a8347))) (q (q (w 0x68c41741a58bba 0x7dc0d281d704be 0x6b42668023079e 0x134c260829d09be) (w 0x68e23282430b2e 0x5fc0b48063004d 0x82c107802b0016 0x9e08f86370f62)) (q (w 0x1ec412e8119105d 0x9c2ee81d704be 0x692013c1ad0626 0x6b426680230446) (w 0xa7426f85e1060a 0x11f2031c5970982 0x47c2c882110016 0x9340ad882f0906))))) (q (q (q (q (w 0x9e41138223005e 0x9e0eb8193004e 0xcbc1e3846d05e9 0x1f41bc83770522) (w 0x146c2cb84d30422 0x6be2fe81a588ca 0x88430581a3023e 0x68e0eb8463079e)) (q (w 0xa7426f80270c29 0x165c24984d30982 0x3aa013c4650486 0x8a409641b180fa) (w 0x20d431585690b02 0x6dc08385688367 0x153c300842d0b02 0xc424a41b58392))) (q (q (w 0x1d74018c5b910ba 0x6e62f283bd07f2 0x6ee30a80350be9 0x14c42f281b90b72) (w 0x153c300858e8373 0x15a207dc0fb01fa 0x26c07980fd9042 0x2a204dc0ed0b52)) (q (w 0x2a60c985b910ba 0x6e40dfc09b00ee 0x68c30a41b98a62 0x5c0dc83f900c6) (w 0x68c01385e48347 0x5c23183f90372 0x1f40588578804f 0x71c24a80810bfa)))) (q (q (q (w 0x8142dc861510ba 0x2062cb8635004e 0x10b411481df0a9d 0x18bc2b481b7025a) (w 0x36c2fe40b18bc2 0x176406581b500d2 0x9c10283850162 0x17f2058c5e10bba)) (q (w 0x25a010c0910042 0x18d401380210366 0x17f2010c5e10b2e 0x4b604880db830e) (w 0x4b404b804501f9 0x2c401085d9036a 0x18d401385e10b52 0x1f940dd40218b2e))) (q (q (w 0x6ea058c5b90042 0x16e405880210102 0x13f41d780b28043 0x80c2c5408180d6) (w 0x153c26681810c02 0x2c60108531072e 0x153c0c080ff0f75 0x34c06d40b3906e)) (q (w 0x2cc298860b0bea 0x8429880630162 0x17d2010c02707f2 0x1bc2031c60b01a6) (w 0x20dc34386690886 0x5c01080ed0176 0x5bc16886f48163 0x1e542b682b10b72)))))))))) (q (q (q (q (q (w 0x26c4108241072e 0x14240c980ed0736 0x113441540b386d2 0x10c441e83af03f6) (w 0x64c07685dd0bb2 0x2cc29884650a36 0x5c10280210162 0x2cc2988063004e)) (q (w 0x840c980270162 0x11f40b080d68043 0x6942fe85910126 0x1ec410885850442) (w 0x13043058605023e 0x9e0eb859709a6 0x2c60f68553042d 0x190a059c1ed00a1))) (q (q (w 0x105c0c540d3854a 0x244248809681af 0x219c28e85b909b2 0x8343fe85fc812f) (w 0x8842f281d7012e 0x95c1b0835b08de 0x16e43ca828f0a9e 0x1bdc1d680ed0b06)) (q (w 0x5c010881f0632 0xa240a940978a62 0x35c08a40db8212 0x14c401b80db0476) (w 0x8140de83ad012e 0xde0108319002e 0xdc3f280270bc9 0x143654097802e)))) (q (q (q (w 0xe74157844d07aa 0x1d5441b86690606 0x25c37b80b301ba 0x841028319006e) (w 0x25e2fa8037802e 0x16e4305809100d1 0x8a4174859880d3 0xa7426f85b90b1e)) (q (w 0x16440fe85848167 0x17d4305811f0f62 0x35e2cb84d30982 0x814232851b0101) (w 0x177441e85d88103 0x3f62c1815681b7 0x165c24984d30331 0x153c06084d081ff))) (q (q (w 0x16e407d82831072 0x17d407e85fd01fe 0xdc00b83f90bca 0x35c2fe40c18042) (w 0x3042f2802101fa 0x332060c017006e 0x16c0c383970196 0xc2c2b4405b81d2)) (q (w 0x1374022803b04ae 0x14c42d4805b0bfa 0x18d42ec85dd040a 0x8406080370b2e) (w 0x2040c3403b802e 0x884055841c808b 0xf640fd8471089a 0x17f406d83cd075e))))) (q (q (q (q (w 0x119428d803b008a 0x8401b85dd0bb2 0xee0608205002e 0x16e298805b0b71) (w 0x17f41c28069012d 0x304298820500b6 0x1a600b8021006e 0x1a4040c1c70b71)) (q (w 0x165c31a805b0bfa 0x842988205006e 0x182a02dc0170182 0x18c2fe4045808a) (w 0x30401d805b008a 0x14c404d403b806e 0x14c403c40458076 0x3b414180450a9e))) (q (q (w 0x3b441c80210076 0x652022c0210076 0x23415d870f06a6 0xfa419a80870126) (w 0x176c05a8839079a 0x140423185dd0bb2 0x119428d83690a12 0x64c01b8045004e)) (q (w 0x8401d80ed0506 0x18c2f24017802e 0x5c41c839b0a62 0xdc01d80ed0326) (w 0x12c2dc40178042 0x9ca010c531002e 0x1ec412f825d0276 0x165c269839908d6)))) (w 0x2783ae 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(1,129208120197234),(7,34760565381062160053256230),(8,136354945515551),(9,16644522142),(10,136903090692231),(11,129208052826167),(12,1058472920454586482),(13,981902930159935603),(14,1121528813870252146),(15,1761313),(16,1117021912686845998),(17,1441214006856851488),(18,1117025214444388559),(19,34760380715454793553133600),(23,1414163272303001611),(24,4422025855047491417211568637984800),(25,129207784136843),(26,4169319977468205203487),(28,58829979639834),(30,93695994163116321102151711),(31,8670938105125499658439),(32,968387733029568626),(35,9187577553474702426318),(37,1117021915707818015),(40,118211728761036),(43,1121514519010885746),(46,421969244703354975981790823339307602886662),(50,16643465271),(51,4206132396422405898246),(53,8338914727845095194738),(54,8338860649461973041266),(55,9187564045424867795058),(56,116008879734918),(57,1286289),(58,6789122481387425939603),(59,14698135585),(61,1121523315506864242),(63,136903493353586),(64,86446239720631720208949280),(66,1085481319917690911),(69,8892389116448727433330),(71,23576710133417695275835402),(74,16624648679265192862998538),(76,120410952900755),(78,614090803705735660668745564274),(79,442414),(80,1657386792259289135),(81,8671010164365583343730),(82,118211795673235),(83,8855378520965825953936),(84,65893320069424676977696801),(86,129208120205519),(87,8782565639842110285384908540207126),(88,75264524570041927159201906),(89,711652307968122912),(91,465521978768795551508016021619),(92,282282669899700414925699801114),(93,13892829217),(94,75264524655623515695136815),(95,86446239720618525666762784),(98,2332742040212813377453618920415254),(100,9150566931048664883227),(102,62266542601589531305304086),(104,122414291183444772564230166),(105,118211392774279),(106,1824007880823758854),(108,1360118426701742121),(110,102266796490799),(111,1085496717980836020),(115,8670987641972487200814),(117,87421510402081),(122,9187564045425672339503),(123,50180425797706665224329715836525076522),(124,132501889859617),(125,837758052047708192),(130,132505782378610),(133,111234457600773039487164461),(134,222104838832168),(139,127008224501874),(141,13208413748962376736809),(144,9187537022178640674863),(145,8560329705972183662639),(146,11585037196439035723821),(147,9187537021624724111406),(148,1080993118353334442),(149,1085480765128712223),(151,1121520566324584562),(152,1058466323184050376),(153,319903810948424822068940415737287215726639),(154,38386042735230309766233806054984925231),(155,1058472920723660914),(158,8670987639222432776239),(159,132501754617887),(160,7342529416892083051269769405071392),(162,10604445729),(163,136904701657257),(164,282276625233717865230715060255),(165,1531950),(166,777461105199508220569635397678),(167,8671010108833265868823),(168,15503941839),(169,1121523862779265176),(170,128103306305670),(175,265742616732360733),(179,1080984319574794272),(181,8707921672960638025775),(184,8560329705974331482318),(185,1058470171138678830),(186,8523413693780991590447),(187,9150643533478043730034),(188,26391433527334),(190,8855274911783164182575),(193,118211527426162),(194,71032730763038616022237231),(195,119861197521010),(196,1040455772629164078),(200,71032952232041246001872943),(201,704545),(205,131951999451169),(206,986390576868032528),(207,3245579227813110470409175855128614),(208,1058472920454709362),(215,616549754395036704839307771942),(216,87421509443607),(223,837756399827476513),(225,1121528812259319953),(230,17833685210871661313736710),(232,127008291610738),(233,8855491060922825105507),(238,986401578696253487),(240,1116954833686224928),(241,1121520564580032626),(243,842271545871089778),(245,7342529416892083051267020760244264),(247,9187564045424129376432),(250,2434173910989617599618689995636767),(253,9187577556224219463794),(254,213860313587730),(255,1085493960878817304),(257,14698094737),(259,61484056204830836598152633370943086636),(266,127007485247511),(269,118207768846450),(270,71032915243979706371031154),(271,100061396852759),(278,11437526291494759424041),(283,136905372393641),(285,136901345615986),(289,3449203),(297,32438948806682),(298,4243016879570600337430),(306,16174538909),(307,517972787932479526),(319,4026990640),(320,175925887434784),(331,12027736552154121953286),(334,413),(335,14698537099),(340,1085454381278830623),(348,963870386419859479),(356,136355616964813),(361,1121528814071668943),(365,96723215973965198516518944),(367,1080993118353580171),(371,968361891083722866),(375,11437499269896189689875),(376,968390482010407057),(377,63228026216474),(378,63779392602162),(388,225322014140726817328243908630),(391,132505379938511),(392,61479228978963046655519744161149763624),(393,1441214007192518703),(394,91277847448039477437923375),(402,9150638968851158327395),(404,1121528812594897041),(409,83566574952471),(415,118211795902578),(417,1121520566727778418),(418,132505849290905),(422,120410684416114),(427,112443752355270242096021554),(430,9187460449436949430387),(431,17833759015864003459235846),(433,1302582),(435,1441214006924009504),(436,428),(439,1540278906820018198),(454,30790016974870),(460,4026990624),(461,10604478497),(463,16712007737),(464,8539191583507310222807736428888104),(466,58830449360938),(467,12618090908207934595091),(468,11437233557518913232918),(469,13892788369),(476,129208120270962),(478,15436898419),(479,15705333875),(481,16712007795),(484,891425031574052344718489354278),(485,8486322008206566809616),(487,62126165450784),(489,7933045807684426907800),(505,1121530463741853896),(506,16174522521),(511,1053928081825472543),(517,1121528814138876111),(520,1121525515335147634),(524,481918149437284378),(525,11585257898659300130863),(531,111829881547431942942285874),(534,4026925088),(540,7505070978810781986970028349177906),(543,416),(550,136905641074802),(551,66524144861216),(556,9150643533480191475826),(557,1121528813870293106),(559,134704335847539),(562,420),(565,3758489632),(569,1058473471284658290),(570,424),(571,15168348274),(572,1121528264047370354),(573,175925887369248),(574,213856219643910),(575,1058472370632253579),(577,213308745809960),(578,34456525915544702910005266),(579,222652312666118),(580,224851335921670),(581,224853617901608),(582,3449143),(584,3514655),(585,3547451),(586,17594266632214),(588,517946396431958042),(592,32989308665882),(593,481918149437308975),(596,11437229051170372370439),(597,3187043),(598,1121528813869965426),(599,1121520566459342962),(600,3186987),(603,136905372786803),(607,3481903),(608,3547439),(609,13208918209852317950050),(610,544997681010171936),(614,62126433886240),(615,16711614569),(617,3547447),(621,13208332681418425950255),(622,10551929453568162258970),(624,819742001720664094),(629,3318087),(633,1085496168627699919),(640,3514711),(642,616562451916671906465533198450),(646,9187537018878160076914),(649,1441214007192444960),(653,3449191),(655,16174948368),(656,72544220164525770350887084),(659,3416427),(660,3481963),(661,136901480063090),(664,1302574),(666,1116992773749678110),(668,1441218405239021600),(669,118211460325511),(673,10604380207),(678,1017933926738862194),(679,12483526717),(683,15503909071),(690,1099002568590942322),(703,50031738830877),(705,136905372541043),(706,117276946601783268303298598),(712,11437373171306787553299),(715,432),(727,7505070978810781734718419558088734),(736,8338910223695174844530),(758,1017933924591100018),(764,118211795402866),(765,1058460275534086278),(767,2213875027614258954266),(768,32989040082969),(775,1116992773346951200),(783,1035907085977903135),(785,8633787858466026315806),(786,10551947470165694996502),(787,129206509478033),(788,4243233054552609906714),(789,13892821145),(790,3481959),(794,3547423),(795,11142297321521979711530),(804,1396182408629731366),(813,10537345169),(815,14228791503),(828,1918659564040838266886),(829,32340684347767820887670790),(831,136349642858551),(836,131951059410991),(847,1794248),(850,16174973137),(858,819734300642893855),(873,11437373169657520209951),(881,132506856317129),(891,132506923425997),(896,11806425144171730042905),(898,130304208887976),(900,8486466158589753491590),(922,132506856513737),(925,16712106041),(929,1121523315976560841),(934,1612416766616059942),(935,13208990287230585585702),(942,1080993118353580239),(947,1085496168627699915),(952,132505044304017),(954,136904701190297),(956,129207314841807),(959,1085496716705767594),(964,118211392749703),(966,136351656902713),(968,927841589400092719),(969,213308745850927),(970,1638557),(977,6125438744705404038538038238920710),(984,11437499272096421175334),(989,13892845713),(992,113260302041135),(994,12617969311018801094687),(997,1085496717980688557),(999,132503232192657),(1002,1121524415823773900),(1006,16711614624),(1007,132505178193967),(1009,1121528814205788361),(1010,15772377295),(1017,136903225057464),(1019,136905372401833),(1026,69518842685763405895426071),(1030,11437373169657520111647),(1038,1751932692720738310),(1040,10738704529),(1045,14228390033),(1046,1751930493697449994),(1048,222654258995218),(1050,13892821137),(1051,13892837533),(1052,16174547101),(1053,13824811039),(1056,1080950781652107311),(1058,1116992772810154000),(1064,1117005969499996217),(1065,108203104088588605979025455),(1069,1035941170838364191),(1070,119859249930267),(1072,128655343083563),(1076,1360149213027319846),(1078,132505379922118),(1079,1085496716705276043),(1080,132505043869767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x65c24380290931 0x9743d8822d021a 0x134c049808d04be 0x165c1c6819304fe) (w 0x16a41e781ad03ae 0x8142db84e10b6a 0x178c26285e08053 0x97c1d040378042)) (q (w 0x133423282270446 0x185201dc613079e 0x75c01d8021098a 0x5c1e083f9006e) (w 0x65c24c40378042 0x1f43d880eb0186 0x75c2cb838d09a6 0xa411585e50077))) (q (q (w 0xdc00b804b0042 0x121c19c8440808b 0x844255811d0766 0x56c0d8810d0906) (w 0x1284126802f0186 0x88c26984930486 0x165c2328279044e 0x1142f181d70076)) (q (w 0xfe401480370326 0x8400b804b0782 0x16e407d88388053 0x5c02585390a9e) (w 0xa414e84df0c32 0xde04984a8805f 0x32201dc03b0b71 0x8ac1af834507ea)))) (q (q (q (w 0xdc01d867f0a6a 0x12c102859709a6 0x64c0148021002e 0x862f281d7005e) (w 0x640d080a30269 0x7a40bb40198772 0xf9c1a681230222 0xee409b808b08b2)) (q (w 0xa602585b90a62 0xa422c834d0139 0x14c400c8003026e 0x81400b804b0b72) (w 0x88c18840198042 0x18541e784cd0046 0x6dc0ce402183ae 0xe5c2a7842d0c02))) (q (q (w 0x124c0a640298bc2 0x153c2cb8027085a 0xf041fc8029072e 0xc42f24029802e) (w 0x81406e802907f2 0x137c12180208053 0x1794298829d08ca 0x118c1e083f90052)) (q (w 0x5c25b8019002e 0xa60df80218032 0x14c418383d90141 0xa7429983ad0786) (w 0xa2017c0ed0bc2 0x8843ee40318a62 0x38401780310076 0x8407680190052))))) (q (q (q (q (w 0x8600b8019096e 0x4bc28280e7051d 0x5cc004806d0342 0x1d0c3ae81270312) (w 0x53c06640298772 0xeb410185b90206 0x4840b881530a62 0x143416b828f07d6)) (q (w 0x4dc03d875d028e 0x5c00c83b90006 0xa3a017c021040a 0xc6003812f030a) (w 0xa3401bc41f02d5 0x17040f4834f0226 0x1d0c0148031043a 0x1da014c3b90eba))) (q (q (w 0xbc00180318a62 0xda01dc0170042 0xa3c1f58191021e 0x4dc16f813d05ae) (w 0x44c29040378772 0x17041a781e9051a 0x4ca022c3b9043a 0xee40228005000e)) (q (w 0x7c014803b006e 0x81400b8019005e 0xaf400e401f8042 0x11cc06f844d051e) (w 0x7c1f2841103f6 0x5c00c80210772 0xec41ab4017840a 0x33c02e82230a7a)))) (q (q (q (w 0x24426e86d3103a 0x75c2cb84d30c6a 0x181a00cc4650486 0x18ac2ce401f83a6) (w 0x16c4114815f0b12 0x1cec16d4021804e 0x18ac101854f0732 0x2cc14e84df040a)) (q (w 0x90c1d8843d08a6 0x8430a81d708ca 0x14c42f280170c22 0x16c401a85ea8053) (w 0x62017c01f0762 0x17f42dc803d001a 0xcbc2cb84d3008e 0xbc21e84530882))) (q (q (w 0x75c23282430c22 0x179400b801308c6 0xfca00cc5310052 0x109c22985fd0036) (w 0xec40098605087a 0x184423282430042 0x179400b801903ae 0xd42d7401b8a62)) (q (w 0x90c0eb85fd0872 0x11c009402188ca 0x110421e832f08a6 0x1194121802f0042) (w 0x6400d861103ae 0x185429885e5002e 0x3cc41085728033 0x6e07685b307fe)))))) (q (q (q (q (q (w 0x1792010c0310031 0x14c400c80210152 0xc5413b87b08033 0x182c0eb84a3023e) (w 0x64010c5e50c22 0x5c2cb84c109a6 0x33c006805c8033 0xf404884dd0053)) (q (w 0x442988534805f 0x461e08027040a 0x75c10880290929 0x1f42dc859709a6) (w 0x114c17a832f06ee 0x9c11081d708de 0x17f401785b88053 0xf042f280110052))) (q (q (w 0x165c26986350032 0x20842bc40118a62 0x3b42dc839b01e6 0x4629880110033) (w 0x47406a83970c09 0x18540118869021a 0x128c20d825d04be 0x75c30881630c52)) (q (w 0x130414e84df0bca 0x5c00885970926 0xbe00b86108053 0x30c07181b10b71) (w 0xbc0b1862904aa 0x4600885e50052 0x17f2014c0890f45 0xeb40c183970102)))) (q (q (q (w 0x57c2d2862b0206 0x18d42f28011040a 0x17942dc80b30b2e 0x1852018c531005f) (w 0x29a01ac03103c2 0x196c41b83ad0fe6 0x153c07d858f0442 0xbc2668701079e)) (q (w 0xc401a829d09be 0xc603f882a805f 0x64017c02f0c29 0x18412940358a62) (w 0xb40e6847d071a 0x120c28b83b5074a 0x21a400681190916 0x97412f8861062a))) (q (q (w 0x440d683130c22 0x130414e84df0bca 0x3601a80170b2e 0x1f72008c0650c2a) (w 0xbc006822101da 0x18da006c6150022 0x81a008c15d034e 0x124c1d881eb024a)) (q (w 0x10fc293851b0b2e 0x89c232824303ae 0x504013402d8c16 0x118c016843f0a4e) (w 0x184400684210026 0x6429880170bca 0x130401040278a62 0x9c00b859709a6))))) (q (q (q (q (w 0xa443a687668043 0x9e187886d0602 0x57c05983f50b49 0xb62dc85e5001a) (w 0x1614105402f8a62 0x13402981fd039a 0x17f401385910bea 0xeec102806b0686)) (q (w 0x119428d84d30042 0x6a4008811f001a 0x13042f28611062a 0xbc00b860b0b2e) (w 0x1e4c0fe85f48043 0x192412e81d5004a 0x186418a811f0a72 0x137c00686110c16))) (q (q (w 0x165c26984c1053a 0x9601785e5002e 0x994302857f0b49 0x5c00688610042) (w 0x94016802f0bca 0x9ec13e819e8043 0x3b43058315023e 0x14c407c40258326)) (q (w 0x9e01080ed001a 0xb607680f90019 0x94308402f8042 0x5c2f285970982) (w 0x8601780270042 0x14e4012c7950a9d 0x137c01087350c32 0x9e00b800d053a)))) (q (q (q (w 0xeb2016c531005a 0x9fa017c1ab0a3e 0x1cd4076802f004a 0xb41158027002e) (w 0x5e30c800d0042 0x960068021096e 0x9422d86a50039 0x360068021002e)) (q (w 0x27a00bc31909e5 0x342eb4021801a 0x160c052828e804b 0x941388012804f) (w 0x130412e80f68027 0x6b42cb84cd079e 0xb60068362804b 0xd72017c0dd0041))) (q (q (w 0x17f41788377014a 0x88403e82f30c4e 0x10c1e784950af2 0xbc30a885d0c0a) (w 0xd601087e50026 0x1d201bc5f905e1 0x11fc05f80090202 0x88431380370bfa)) (q (w 0xd9c2bc807d0a9e 0x181402186250a26 0xa7424884df0c2a 0xbc00a85b906d2) (w 0x153a01bc0210026 0x10c2168569106a 0x17842d4803b835a 0xd42dc403d8042))))))) (q (q (q (q (q (q (w 0x1160b38020806b 0xee2f0803b0041 0xd402280370079 0x2b401a8002806f) (w 0x2201ac0bb006e 0x4c00a829f0bda 0x2e430840378776 0x3640fa404590ba)) (q (w 0x165c26081630762 0x15d441a817c808f 0x182a025c0210086 0x13341e78611008e) (w 0x8401a801308c6 0x92026c04b007a 0x1341e0803d10c2 0x8401a800d0096))) (q (q (w 0x9401b802e804b 0x11401d4037806a 0xd40128021001a 0x20d42bc400d806e) (w 0x21842ff80430a9e 0x54401a802110ba 0x840d685e5001a 0x3605d85b90c2a)) (q (w 0x189c2fe80270011 0x10c2bc82f310de 0xbc00a885d0c0a 0x4c00680210fca) (w 0x50402384188013 0x118c010885d0c16 0x2c400640258026 0x160c34f40278026)))) (q (q (q (w 0xf9420584f2806b 0x149c0128610806f 0x3401a8421087e 0xdc2f280090026) (w 0x2600683190026 0x45420b87e30e11 0x1bdc01382370a56 0xc64009802f002a)) (q (w 0xb4c0824015801a 0x34009802f002a 0x4c004801d0012 0x2ec2dc800d0632) (w 0x8402a85f5005a 0x914004c02d0b72 0x4e0b68008801b 0x2200ac1e70011))) (q (q (w 0x340b4401d84b2 0x9613480088043 0x22013c14b0011 0x78c004402d84da) (w 0xd60068484805f 0x52201bc7cb0011 0x2dc004403b801a 0x3600680ae8013)) (q (w 0x15342b2847708c1 0x1161928608807b 0x11e1d884c309e5 0xe2025c21f0929) (w 0x17242e68593018e 0x14ea01cc5a70ba2 0x4a400e404d8636 0x2402f87a280a7))))) (q (q (q (q (w 0x10b202dc159032e 0x18dc305405d8f46 0x16c23a84bf035a 0x8c12d8223009e) (w 0x137c0d684cd079e 0x175c23a84bf053a 0x16e25880208047 0x22011c0230b71)) (q (w 0x17e3d1815900be 0x1860e782230415 0x8e01380230c29 0x1672029c15900a5) (w 0x9c08f83cb00e6 0x21a40e5805280c7 0x3bc07980630422 0x175c0c983bd0122))) (q (q (w 0x11942468475097e 0x14e0cd85b9004e 0x764027867b0035 0x1844348211044e) (w 0x3bc0798063101a 0x175c0c980270122 0x11942468475097e 0x6e0cd80530b72)) (q (w 0x8f43fb40238046 0x15c40e1885a80a7 0x19608a80638086 0x83c024882d0f25) (w 0x1864115844f00c2 0x9c08f8465091a 0x175c2dc860b00d3 0x73c112820a80d7)))) (q (q (q (w 0x57404a80c480db 0x99c08d800f02ca 0x11d431686110762 0x1194246811f00da) (w 0x1543b885f2801f 0x10c26d85770522 0x11d4316800f008a 0x88404881ae801f)) (q (w 0x123408f820b0422 0x2032022c02708ca 0xf2415b82950286 0x1b608f84db078a) (w 0xde422f82910e9d 0x1f404885fd06ee 0xf1a03ac027023e 0x1de23a862d099e))) (q (q (w 0x1e601387df0605 0x11f4113879300b9 0x76425f8049009e 0x1d41078045039e) (w 0x119424684750c5a 0x9c0328027023e 0xef4011806b006e 0x5e412d805e80bb)) (q (w 0x137c03081ab08f6 0x123423a84bf053a 0x4e40e1856308ca 0x1f3c3ef81ee80bf) (w 0x454005805f0f82 0x1742d8811f006e 0x9c1de802300d6 0x2c1cf820e8017)))))) (q (q (q (q (q (w 0x47c1f88465091a 0xdc02e85b1022a 0x8c03583bd004e 0x15cc43880768017) (w 0x148c27a806d0762 0x76411088310912 0x108403a8045041e 0x123423a862d08c6)) (q (w 0x154027811f08ca 0x17d401380430092 0xb8a02ec02700aa 0x1c0aa82af0132) (w 0x63c0048059000a 0x10cc146818d0e0a 0xca4180830309e6 0x454371831d0382))) (q (q (w 0x10c03185eb0ae2 0x16013805d00aa 0x11d431687df008d 0x1e2d885b3004e) (w 0xfec20687df086d 0x1f042d587cf05f2 0x214c26d83d9000e 0x142d885b30c46)) (q (w 0x2c23a862d0a52 0x16011806b004e 0x10c2b381c30f21 0x1e2d38037022a) (w 0x1e4435a831d008d 0x11d431680070ba2 0x1ac00285cf0b4e 0x1601183bd004e)))) (q (q (q (w 0x1e3402a80850255 0x244232848d041e 0x175c013811f0326 0xaa43b8812a800f) (w 0x1c02a80770522 0x1194246820f0442 0x175c0488027023e 0x1e01180050326)) (q (w 0x1c07780f103fd 0x162dc80050046 0x23a003c05b0905 0x23c0624009856e) (w 0xadc0b283dd00aa 0x99c23a862d10a6 0x124003400b823e 0x89c434817f0016))) (q (q (w 0xa7426f84cd06ce 0x1e08f8475097e 0x11ea005c11f02f1 0x1140e5801d04b6) (w 0xa7426f800b02b2 0x76433c401d804e 0x13c00281f1008a 0x740d381a90092)) (q (w 0xbba002c0270c16 0x14034401d8112 0x162eb85b90c16 0xec4010817f08f5) (w 0x12e427a852500da 0x13c02a80010912 0x118c08f8421003a 0x69c33c40018056))))) (q (q (q (q (w 0x7402780490352 0x47c232848d03e2 0x1409f85b8803b 0xdda002c0050036) (w 0x1f4019878900e2 0x1542fa80c3092a 0x125404885fd004e 0x16e41de80050186)) (q (w 0x241e2401b8bae 0x11d4316801f09b6 0xeac2c44009823e 0x10c02a85eb0ae2) (w 0x30c24a8083004e 0x74000800a803f 0xa7426f800f00ba 0x7c24684750c5a))) (q (q (w 0x14013801b08ca 0x2403080068003 0x12400f811f0002 0x140618055092a) (w 0x9c00d8465091a 0x432000c5d70b72 0x852002c5230216 0x165c31a849509ba)) (q (w 0xe9c14b87c4800f 0x1427588310672 0x89c11185010a66 0xf3c2668369053a) (w 0xea2002c4c5009e 0x165c307800989a6 0x20ec013400b8cfe 0x155c00dc5b9001f)))) (q (q (q (w 0xbdc002401d8002 0x155c2fe8615004e 0x16000801b0782 0x17f41b783350c09) (w 0x1e43f2801d0522 0xda4003850101ca 0x1e000801b000a 0x9c2bc83ab0015)) (q (w 0x24400280bd0086 0x1c1df81750bfa 0x16e401380010036 0xa02000c0250bae) (w 0x3a002c22f04c6 0xb42dc80010176 0x14341f581308003 0x9c1a181470322))) (q (q (w 0x2e0068596800f 0xf3a007c02d0035 0x40e8401b8452 0x7e0008186803b) (w 0x197c180803f0605 0x8e2ab800e8043 0x4015c2290075 0x11343ea4033804e)) (q (w 0xde000846f08e2 0x15f42d3801b0b69 0x175c019858e807f 0x9c01185fd007e) (w 0x5c0074023804a 0x9c01180f507ca 0x403740178002 0xce00585888047)))))))) (q (q (q (q (q (w 0x175c00080270036 0xcfc1e98056807f 0x10c2b3862705e2 0x1160008025004e) (w 0x6e2be801b0b4d 0x201404482270f45 0x130402785d703ee 0xfc2cb83cf099a)) (q (w 0x6c01381ad004a 0x5c01280270c2a 0x13c02480668037 0x8a43008495071a) (w 0x9c0198001004e 0x45201fc3330002 0x401784af0652 0xbc02283ba805f))) (q (q (w 0xfc02185670386 0x5c00d8025004e 0x9a007c5b9001e 0x9c01580010066) (w 0xae42dc80010bfa 0x5c00785d7004a 0x24235400f804a 0x1e342eb80270b2e)) (q (w 0x175a004c025001e 0x16e401280090666 0x17aa004c02d028a 0x42cb8055001a) (w 0x2c013400d804e 0x94003400b8002 0x32003c0010772 0x15a007c5fd0122)))) (q (q (q (w 0x34c02882dd002a 0x4c20b877f0812 0xa009c0010012 0x1f02003c001000e) (w 0x401384790ef2 0x560048203000e 0x9c00a80230f81 0x7a00ac0090406)) (q (w 0x1c00084790042 0x7c0098114802f 0x411d801700a6 0xeac30f40138012) (w 0x17f4048800d0016 0x2400380270026 0x22003c5d7002a 0x363f2802703ba))) (q (q (w 0x34001801f001d 0x3e01387910002 0xf2c42283090ac1 0x5602180138ade) (w 0x5e000821b0011 0x5c18d804d0bf5 0x6e2628576802f 0x9c30a80170086)) (q (w 0x1f4005861e802f 0x5c1d582c90082 0x40018009004e 0x5e003800d001e) (w 0x2102010c3ab0011 0x9c01080430036 0x5200dc007001e 0x24400d83f50756))))) (q (q (q (q (w 0x2401380170bfa 0x40068003000e 0x942dc85d7001e 0xa400540038032) (w 0x12fc027860b023e 0x133423a82270446 0x1e01381ad079e 0x17cc42883a9089d)) (q (w 0x36232848d00aa 0x2c01d822b0c11 0x9c2ab87c08017 0x10c422803a801f) (w 0x17f435a80270002 0x6a401a4015804e 0x1400880890c92 0xf2c2b98561089e))) (q (q (w 0x42bb85710026 0x1194246829d09be 0x10c0138475097e 0xe5401b4005804e) (w 0x4013803b0442 0x1ec10185fd0d6a 0x460048001004e 0x8842fe803b0071)) (q (w 0x1cc01887bb05ce 0xc0008027020e 0x4400780138012 0x15bc068810c801f) (w 0x10c07282270446 0x175c235804b0922 0x5ec256868906d2 0x4c00785fd022a)))) (q (q (q (w 0x9c11d87750022 0x22007c0010012 0x74008c0150406 0x5e0008117001e) (w 0x9c04883ab0019 0x3c00b85fd0012 0x3c00b80150bae 0x241018012801b)) (q (w 0x3c2a18026801f 0x401e8010801f 0x3400780030776 0x1e00386148023) (w 0x1c1fa83ab0009 0xc0088009003e 0xe2eb800d001e 0x401380910015))) (w 0x3c00185fd0bae 0x9400c85b9001a 0x5a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h62 h95 h97 h108 h110 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1329 82),Z2736,Z4129⟩,⟨Z517,(R u32 (R Z1629 u31 31) 32),Z3319,Z517⟩,⟨Z814,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3722,Z814⟩,⟨(R u18 Z1087 18),Z2233,Z3924,(R u18 Z1087 18)⟩⟩,⟨⟨Z185,Z1394,Z2859,Z185⟩,⟨Z548,Z1781,Z3465,Z548⟩,⟨(R Z938 u17 17),(R u112 Z2052 112),Z3792,(R Z938 u17 17)⟩,⟨(R u95 Z1166 95),(R u63 Z2396 63),Z3957,(R u95 Z1166 95)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1443 u96 96),(R (R Z2938 u59 59) u61 61),(R u7 Z305 7)⟩,⟨(R Z616 u108 108),(R u98 Z1829 98),Z3543,(R Z616 u108 108)⟩,⟨(R u18 Z983 18),Z2094,Z3849,(R u18 Z983 18)⟩,⟨Z1224,Z2594,Z4030,Z1224⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1503 32),(R (R Z3017 u114 114) u126 126),(R u1 Z417 1)⟩,⟨Z724,(R Z1900 u97 97),Z3616,Z724⟩,⟨Z1037,(R u110 (R u98 Z2160 98) 110),Z3896,Z1037⟩,⟨Z1265,(R Z2671 u50 50),Z4061,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1344,(R (R Z2750 u119 119) u125 125),Z4156⟩,⟨Z524,(R u98 Z1735 98),Z3327,Z524⟩,⟨(R Z824 u96 96),Z2021,Z3739,(R Z824 u96 96)⟩,⟨(R u82 Z1109 82),(R (R Z2299 u46 46) u61 61),Z3934,(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u32 Z1400 32),(R Z2883 u55 55),(R u7 (R u1 Z205 1) 7)⟩,⟨Z558,Z1792,Z3491,Z558⟩,⟨Z951,Z2056,Z3806,Z951⟩,⟨(R u32 Z1187 32),(R u63 Z2402 63),Z3965,(R u32 Z1187 32)⟩⟩,⟨⟨(R u7 Z314 7),Z1453,(R (R Z2959 u123 123) u125 125),(R u7 Z314 7)⟩,⟨Z628,(R Z1850 u108 108),Z3560,Z628⟩,⟨(R u82 Z1000 82),Z2103,Z3861,(R u82 Z1000 82)⟩,⟨(R Z1233 u96 96),(R (R Z2620 u55 55) u59 59),Z4038,(R Z1233 u96 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u127 (R u95 Z1592 95) 127),(R Z3096 u59 59),(R u1 Z424 1)⟩,⟨(R u95 Z756 95),(R u34 Z1917 34),Z3632,(R u95 Z756 95)⟩,⟨(R Z1048 u17 17),(R Z2191 u59 59),Z3902,(R Z1048 u17 17)⟩,⟨(R Z1282 u81 81),Z2680,Z4104,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1367 u31 31) u59 59),(R (R Z2778 u50 50) u62 62),(R (R Z4161 u62 62) u126 126)⟩,⟨Z531,Z1746,Z3337,Z531⟩,⟨(R u82 Z907 82),Z2041,Z3765,(R u82 Z907 82)⟩,⟨Z1129,(R (R Z2328 u111 111) u125 125),Z3940,Z1129⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1412 32),(R (R Z2907 u119 119) u128 128),(R u65 Z227 65)⟩,⟨Z564,Z1799,Z3498,Z564⟩,⟨Z963,Z2065,Z3823,Z963⟩,⟨(R u32 Z1197 32),Z2499,Z3975,(R u32 Z1197 32)⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1471 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R u7 Z318 7)⟩,⟨Z633,Z1867,Z3578,Z633⟩,⟨(R u82 Z1010 82),(R Z2115 u97 97),Z3880,(R u82 Z1010 82)⟩,⟨Z1242,(R (R Z2642 u119 119) u123 123),Z4045,Z1242⟩⟩,⟨⟨(R u65 Z450 65),(R u127 (R u95 Z1598 95) 127),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u65 Z450 65)⟩,⟨(R u32 Z783 32),(R u110 (R u98 Z1942 98) 110),Z3644,(R u32 Z783 32)⟩,⟨Z1064,Z2211,Z3912,Z1064⟩,⟨Z1288,Z2691,Z4111,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u95 Z1372 95),Z2789,(R (R Z4167 u62 62) u126 126)⟩,⟨Z542,Z1777,Z3458,Z542⟩,⟨Z922,(R u112 Z2045 112),Z3784,Z922⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 (R u110 Z2368 110) 112),Z3950,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z276,Z1430,Z2912,Z276⟩,⟨Z608,(R u34 Z1811 34),Z3521,Z608⟩,⟨Z970,Z2080,Z3835,Z970⟩,⟨Z1205,Z2525,(R (R Z3980 u62 62) u126 126),Z1205⟩⟩,⟨⟨(R Z402 u71 71),(R Z1498 u125 125),Z2994,(R Z402 u71 71)⟩,⟨Z657,Z1892,Z3595,Z657⟩,⟨Z1023,(R u34 Z2131 34),Z3884,Z1023⟩,⟨Z1251,Z2647,Z4053,Z1251⟩⟩,⟨⟨(R Z507 u66 66),(R u32 Z1618 32),(R u63 (R u32 Z3271 32) 63),(R Z507 u66 66)⟩,⟨(R u32 Z794 32),(R u7 Z1971 7),Z3696,(R u32 Z794 32)⟩,⟨(R Z1074 u81 81),(R (R (R Z2221 u108 108) u111 111) u123 123),(R (R Z3917 u62 62) u126 126),(R Z1074 u81 81)⟩,⟨(R u18 Z1303 18),Z2700,Z4120,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1337,(R (R Z2747 u119 119) u125 125),Z4131⟩,⟨Z518,(R u32 (R Z1630 u31 31) 32),Z3321,Z518⟩,⟨(R u112 Z816 112),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3725,(R u112 Z816 112)⟩,⟨(R u18 Z1089 18),(R Z2249 u48 48),Z3928,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z188 u66 66),(R u32 Z1395 32),Z2872,(R Z188 u66 66)⟩,⟨Z551,Z1789,Z3467,Z551⟩,⟨(R Z940 u17 17),Z2053,Z3799,(R Z940 u17 17)⟩,⟨(R (R Z1178 u71 71) u119 119),(R u63 Z2398 63),Z3959,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u7 Z308 7),(R Z1445 u96 96),Z2946,(R u7 Z308 7)⟩,⟨Z618,(R u98 Z1837 98),Z3546,Z618⟩,⟨(R u18 Z985 18),Z2096,Z3854,(R u18 Z985 18)⟩,⟨Z1227,(R (R Z2615 u55 55) u59 59),Z4032,Z1227⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1512 32),Z3071,(R u1 Z420 1)⟩,⟨(R u7 Z726 7),(R Z1903 u97 97),Z3617,(R u7 Z726 7)⟩,⟨Z1038,(R u110 (R u98 Z2161 98) 110),Z3897,Z1038⟩,⟨Z1268,(R Z2673 u50 50),Z4063,Z1268⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1363 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),(R (R Z4157 u62 62) u126 126)⟩,⟨Z525,(R u98 Z1736 98),Z3328,Z525⟩,⟨(R u18 Z890 18),(R Z2033 u48 48),Z3741,(R u18 Z890 18)⟩,⟨(R u82 Z1115 82),(R (R Z2300 u46 46) u61 61),Z3936,(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u32 Z1401 32),(R Z2884 u55 55),(R u7 (R u1 Z206 1) 7)⟩,⟨Z559,(R Z1794 u97 97),Z3493,Z559⟩,⟨Z952,(R u112 Z2057 112),Z3810,Z952⟩,⟨(R u32 Z1190 32),(R u112 (R u110 Z2476 110) 112),Z3969,(R u32 Z1190 32)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1468 u31 31),(R (R Z2960 u123 123) u125 125),(R u7 Z315 7)⟩,⟨Z630,Z1852,Z3572,Z630⟩,⟨(R u82 Z1007 82),Z2106,Z3866,(R u82 Z1007 82)⟩,⟨Z1235,Z2623,Z4039,Z1235⟩⟩,⟨⟨(R u65 Z446 65),(R u127 (R u95 Z1594 95) 127),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u65 Z446 65)⟩,⟨(R (R Z772 u71 71) u111 111),(R u98 Z1932 98),Z3635,(R (R Z772 u71 71) u111 111)⟩,⟨Z1053,(R Z2193 u59 59),Z3906,Z1053⟩,⟨(R Z1285 u81 81),Z2681,Z4108,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u95 Z1368 95),(R (R Z2779 u50 50) u62 62),Z4163⟩,⟨Z532,Z1763,Z3339,Z532⟩,⟨(R u82 Z910 82),(R u112 Z2042 112),Z3771,(R u82 Z910 82)⟩,⟨(R u7 Z1132 7),(R u112 (R u110 Z2356 110) 112),Z3944,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1413 32),(R (R Z2909 u119 119) u128 128),(R u65 Z237 65)⟩,⟨Z565,(R u34 Z1800 34),Z3500,Z565⟩,⟨(R Z964 u81 81),Z2074,Z3826,(R Z964 u81 81)⟩,⟨(R u32 Z1199 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3976,(R u32 Z1199 32)⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1473 u31 31) u61 61),Z2965,(R u7 Z319 7)⟩,⟨Z634,Z1880,Z3579,Z634⟩,⟨(R u82 Z1011 82),Z2117,Z3881,(R u82 Z1011 82)⟩,⟨Z1245,(R Z2643 u119 119),Z4046,Z1245⟩⟩,⟨⟨(R u65 Z452 65),(R u127 (R u95 Z1599 95) 127),(R u63 Z3235 63),(R u65 Z452 65)⟩,⟨(R u32 Z785 32),(R u98 Z1943 98),Z3649,(R u32 Z785 32)⟩,⟨Z1065,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3913,Z1065⟩,⟨(R u18 Z1290 18),(R Z2696 u114 114),Z4112,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u95 Z1378 95),Z2795,(R u65 Z129 65)⟩,⟨Z545,Z1778,Z3460,Z545⟩,⟨Z926,(R u112 Z2046 112),Z3787,Z926⟩,⟨Z1156,(R u112 (R u110 Z2370 110) 112),Z3951,Z1156⟩⟩,⟨⟨Z288,Z1436,Z2932,Z288⟩,⟨(R Z613 u108 108),(R u34 Z1813 34),Z3524,(R Z613 u108 108)⟩,⟨(R u18 Z971 18),(R Z2089 u33 33),Z3837,(R u18 Z971 18)⟩,⟨Z1212,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4017,Z1212⟩⟩,⟨⟨(R Z403 u71 71),Z1500,Z2995,(R Z403 u71 71)⟩,⟨Z659,Z1893,Z3596,Z659⟩,⟨Z1025,(R u110 (R u98 Z2148 98) 110),Z3885,Z1025⟩,⟨Z1254,Z2652,Z4055,Z1254⟩⟩,⟨⟨(R Z510 u66 66),(R u32 Z1620 32),(R u63 (R u32 Z3273 32) 63),(R Z510 u66 66)⟩,⟨(R u112 Z807 112),(R Z1979 u55 55),Z3706,(R u112 Z807 112)⟩,⟨Z1076,(R (R Z2222 u111 111) u123 123),Z3918,Z1076⟩,⟨(R u82 Z1316 82),(R (R Z2721 u55 55) u61 61),Z4121,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,(R (R Z2748 u119 119) u125 125),(R (R Z4132 u62 62) u126 126)⟩,⟨Z519,(R u32 (R Z1631 u31 31) 32),Z3324,Z519⟩,⟨(R u112 Z818 112),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3735,(R u112 Z818 112)⟩,⟨(R u18 Z1094 18),Z2276,Z3929,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1398,(R Z2880 u55 55),(R Z190 u66 66)⟩,⟨Z554,Z1790,Z3488,Z554⟩,⟨(R Z941 u17 17),(R u112 Z2054 112),Z3800,(R Z941 u17 17)⟩,⟨Z1182,(R u63 Z2399 63),(R (R Z3960 u62 62) u126 126),Z1182⟩⟩,⟨⟨(R u7 Z309 7),Z1447,Z2947,(R u7 Z309 7)⟩,⟨Z621,(R u98 Z1838 98),Z3553,Z621⟩,⟨(R u82 Z997 82),Z2100,Z3858,(R u82 Z997 82)⟩,⟨(R Z1229 u96 96),(R (R Z2616 u55 55) u59 59),(R (R Z4033 u62 62) u126 126),(R Z1229 u96 96)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1549 u96 96) u126 126),(R Z3092 u59 59),(R u1 Z421 1)⟩,⟨(R u7 Z735 7),(R u34 Z1906 34),Z3619,(R u7 Z735 7)⟩,⟨Z1039,(R u98 Z2163 98),Z3900,Z1039⟩,⟨Z1277,Z2678,(R (R Z4064 u62 62) u126 126),Z1277⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1364 u31 31) u59 59),Z2753,Z4158⟩,⟨Z528,(R u98 Z1739 98),Z3333,Z528⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u112 Z2039 112),Z3756,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1120 82),(R Z2302 u61 61),Z3938,(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1403,Z2897,(R u7 (R u1 Z207 1) 7)⟩,⟨Z560,(R Z1795 u97 97),Z3495,Z560⟩,⟨Z961,Z2060,Z3813,Z961⟩,⟨(R u32 Z1191 32),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3970,(R u32 Z1191 32)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1469 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),(R u7 Z316 7)⟩,⟨Z631,Z1854,Z3575,Z631⟩,⟨(R u82 Z1008 82),Z2109,Z3868,(R u82 Z1008 82)⟩,⟨Z1236,Z2630,Z4040,Z1236⟩⟩,⟨⟨(R u65 Z447 65),(R u127 (R u95 Z1595 95) 127),(R (R Z3119 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z777,(R u110 (R u98 Z1936 98) 110),Z3639,Z777⟩,⟨Z1058,(R Z2195 u59 59),Z3907,Z1058⟩,⟨(R Z1286 u81 81),Z2682,Z4109,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1369,Z2782,(R (R Z4164 u62 62) u126 126)⟩,⟨Z536,(R Z1768 u33 33),Z3341,Z536⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2043,Z3773,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u7 Z1135 7),(R u112 (R u110 Z2357 110) 112),Z3945,(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z238 65),Z1424,(R (R Z2910 u119 119) u128 128),(R u65 Z238 65)⟩,⟨Z569,(R u34 Z1801 34),Z3505,Z569⟩,⟨(R Z966 u81 81),Z2076,Z3829,(R Z966 u81 81)⟩,⟨(R u32 Z1200 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3977,(R u32 Z1200 32)⟩⟩,⟨⟨(R u7 Z320 7),(R u95 Z1484 95),(R (R Z2990 u50 50) u62 62),(R u7 Z320 7)⟩,⟨Z637,Z1881,Z3589,Z637⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3882,(R u82 Z1012 82)⟩,⟨Z1247,(R (R Z2645 u119 119) u123 123),Z4048,Z1247⟩⟩,⟨⟨Z486,(R (R u95 Z1600 95) u96 96),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z486⟩,⟨(R u32 Z789 32),(R u110 (R u98 Z1948 98) 110),Z3651,(R u32 Z789 32)⟩,⟨Z1069,(R (R Z2218 u108 108) u111 111),Z3914,Z1069⟩,⟨(R u18 Z1293 18),(R Z2697 u114 114),(R (R Z4113 u62 62) u126 126),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u95 Z1384 95),(R (R Z2804 u114 114) u126 126),(R u65 Z130 65)⟩,⟨Z546,Z1779,Z3462,Z546⟩,⟨Z934,Z2047,Z3789,Z934⟩,⟨(R u95 Z1157 95),(R (R u110 Z2380 110) u126 126),Z3955,(R u95 Z1157 95)⟩⟩,⟨⟨(R Z298 u66 66),Z1440,(R (R Z2934 u59 59) u61 61),(R Z298 u66 66)⟩,⟨(R Z614 u108 108),(R u98 Z1826 98),Z3536,(R Z614 u108 108)⟩,⟨(R u18 Z972 18),Z2091,Z3842,(R u18 Z972 18)⟩,⟨Z1215,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4022,Z1215⟩⟩,⟨⟨(R Z404 u71 71),(R u32 Z1501 32),(R (R Z3012 u114 114) u126 126),(R Z404 u71 71)⟩,⟨Z671,Z1894,Z3613,Z671⟩,⟨Z1027,(R u98 Z2151 98),Z3886,Z1027⟩,⟨(R Z1259 u17 17),Z2654,Z4059,(R Z1259 u17 17)⟩⟩,⟨⟨Z512,(R u32 Z1623 32),Z3317,Z512⟩,⟨(R u112 Z810 112),(R (R Z2005 u111 111) u119 119),Z3718,(R u112 Z810 112)⟩,⟨(R u18 Z1077 18),Z2226,Z3919,(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),(R (R Z2722 u55 55) u61 61),(R (R Z4123 u62 62) u126 126),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1343,(R Z2749 u119 119),Z4154⟩,⟨Z522,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3325,Z522⟩,⟨(R u112 Z821 112),Z2011,Z3737,(R u112 Z821 112)⟩,⟨(R u82 Z1103 82),(R (R Z2297 u46 46) u61 61),Z3930,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1399 32),(R Z2881 u55 55),(R Z191 u66 66)⟩,⟨Z556,Z1791,Z3489,Z556⟩,⟨Z950,(R u112 Z2055 112),Z3803,Z950⟩,⟨(R u32 Z1184 32),(R u63 Z2401 63),Z3964,(R u32 Z1184 32)⟩⟩,⟨⟨(R u7 Z310 7),Z1452,Z2948,(R u7 Z310 7)⟩,⟨Z622,(R u98 Z1841 98),Z3559,Z622⟩,⟨(R u82 Z998 82),Z2102,Z3860,(R u82 Z998 82)⟩,⟨(R Z1232 u96 96),(R (R Z2619 u55 55) u59 59),Z4034,(R Z1232 u96 96)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1550 u96 96) u126 126),(R Z3093 u59 59),(R u1 Z423 1)⟩,⟨(R Z747 u31 31),(R u34 Z1911 34),Z3620,(R Z747 u31 31)⟩,⟨(R Z1046 u17 17),Z2170,Z3901,(R Z1046 u17 17)⟩,⟨Z1280,Z2679,Z4103,Z1280⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1366 u31 31) u59 59),Z2756,Z4160⟩,⟨Z529,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3335,Z529⟩,⟨(R u82 Z906 82),Z2040,Z3763,(R u82 Z906 82)⟩,⟨(R u82 Z1121 82),(R u110 Z2307 110),(R (R Z3939 u62 62) u126 126),(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1407 32),(R (R Z2906 u119 119) u128 128),(R u1 Z211 1)⟩,⟨Z562,(R Z1796 u97 97),Z3496,Z562⟩,⟨Z962,Z2064,Z3817,Z962⟩,⟨(R u32 Z1196 32),Z2488,Z3971,(R u32 Z1196 32)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1470 u31 31) u61 61),(R Z2962 u123 123),(R u7 Z317 7)⟩,⟨Z632,Z1866,Z3577,Z632⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z3875,(R u82 Z1009 82)⟩,⟨Z1239,(R (R Z2641 u119 119) u123 123),Z4044,Z1239⟩⟩,⟨⟨(R u65 Z449 65),(R u127 (R u95 Z1597 95) 127),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u65 Z449 65)⟩,⟨(R u32 Z780 32),(R u98 Z1937 98),Z3641,(R u32 Z780 32)⟩,⟨Z1059,(R Z2196 u59 59),Z3908,Z1059⟩,⟨(R Z1287 u81 81),Z2690,Z4110,(R Z1287 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1370,Z2783,(R (R Z4166 u62 62) u126 126)⟩,⟨Z539,(R Z1769 u33 33),Z3424,Z539⟩,⟨Z917,Z2044,Z3774,Z917⟩,⟨(R u7 Z1141 7),(R u112 (R u110 Z2359 110) 112),Z3949,(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z239 65),Z1429,(R Z2911 u128 128),(R u65 Z239 65)⟩,⟨Z597,(R u34 Z1802 34),Z3517,Z597⟩,⟨(R Z967 u81 81),Z2077,Z3830,(R Z967 u81 81)⟩,⟨(R u32 Z1202 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3979,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z401 u71 71),(R u95 Z1485 95),(R (R Z2991 u50 50) u62 62),(R Z401 u71 71)⟩,⟨Z638,Z1886,Z3591,Z638⟩,⟨Z1021,(R u34 Z2125 34),Z3883,Z1021⟩,⟨Z1248,(R (R Z2646 u119 119) u123 123),(R (R Z4049 u62 62) u126 126),Z1248⟩⟩,⟨⟨Z498,(R u32 Z1617 32),(R u63 Z3269 63),Z498⟩,⟨(R u32 Z791 32),Z1958,Z3683,(R u32 Z791 32)⟩,⟨(R Z1070 u81 81),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3916,(R Z1070 u81 81)⟩,⟨(R u18 Z1299 18),(R Z2699 u114 114),Z4114,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨Z172,(R Z1391 u123 123),(R (R Z2805 u114 114) u126 126),Z172⟩,⟨Z547,Z1780,Z3463,Z547⟩,⟨Z935,(R u112 Z2051 112),Z3791,Z935⟩,⟨(R u95 Z1160 95),(R u63 Z2394 63),Z3956,(R u95 Z1160 95)⟩⟩,⟨⟨(R u7 Z302 7),(R Z1441 u96 96),(R (R Z2935 u59 59) u61 61),(R u7 Z302 7)⟩,⟨(R Z615 u108 108),(R u98 Z1828 98),Z3540,(R Z615 u108 108)⟩,⟨(R u18 Z981 18),Z2093,Z3847,(R u18 Z981 18)⟩,⟨Z1218,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4024,Z1218⟩⟩,⟨⟨Z406,(R u32 Z1502 32),(R (R Z3016 u114 114) u126 126),Z406⟩,⟨(R Z694 u46 46),Z1898,Z3614,(R Z694 u46 46)⟩,⟨Z1032,(R u98 Z2152 98),Z3895,Z1032⟩,⟨(R Z1260 u17 17),Z2656,Z4060,(R Z1260 u17 17)⟩⟩,⟨⟨Z513,(R u32 (R Z1628 u31 31) 32),Z3318,Z513⟩,⟨(R u112 Z812 112),(R (R Z2006 u71 71) u111 111),Z3719,(R u112 Z812 112)⟩,⟨(R u18 Z1081 18),Z2231,Z3923,(R u18 Z1081 18)⟩,⟨(R u82 Z1328 82),(R (R Z2726 u55 55) u61 61),Z4127,(R u82 Z1328 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
