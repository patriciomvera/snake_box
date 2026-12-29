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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12282388631) (lf 129758144315562) (lf 11677491246)) (node (lf 14161207443) (lf 5973352521) (lf 3187075) (lf 133057014022256)) (node (lf 10805813393) (lf 16174948553) (lf 3440987) (lf 10805813393)) (node (lf 11879686315) (lf 6376087631) (lf 136349106503696) (lf 11879686315))) (node (node (lf 13355901063) (lf 1116994424628740248) (lf 1657386792527724592) (lf 126456051843126)) (node (lf 30238650327047) (lf 120410416455883) (lf 3440927) (lf 30238650327047)) (node (lf 1482925) (lf 133604958691475) (lf 3342697) (lf 1482925)) (node (lf 3288719401) (lf 827491) (lf 1277987) (lf 3288719401))) (node (node (lf 909820593553113227) (lf 581699) (lf 134706483716307) (lf 14362001475)) (node (lf 1253401) (lf 1712333) (lf 3277107) (lf 1253401)) (node (lf 127005875298439) (lf 48934106488855) (lf 3424633) (lf 127005875298439)) (node (lf 1080961229026295952) (lf 127008761233574) (lf 95668115193886) (lf 1080961229026295952))) (node (node (lf 5301985311) (lf 127007486189767) (lf 134706416484532) (lf 133055269191766)) (node (lf 720662262378037388) (lf 1712209) (lf 3342661) (lf 720662262378037388)) (node (lf 15637881001) (lf 1558297154224275530) (lf 3539327) (lf 15637881001)) (node (lf 1098979476296319124) (lf 136904835915945) (lf 12215148598) (lf 1098979476296319124)))) (node (node (node (lf 1204363) (lf 3825655849) (lf 7315742797) (lf 11677769774)) (node (lf 99516339658901) (lf 15638012103) (lf 3293443) (lf 99516339658901)) (node (lf 352291) (lf 1728595) (lf 3514795) (lf 352291)) (node (lf 1062946280693907596) (lf 6375989279) (lf 95667712540696) (lf 1062946280693907596))) (node (node (lf 110511187435657) (lf 12550758555) (lf 132506990739632) (lf 136351656640566)) (node (lf 118207768879251) (lf 129206375243915) (lf 3195173) (lf 118207768879251)) (node (lf 56628003282983) (lf 133605361344659) (lf 3375473) (lf 56628003282983)) (node (lf 62125695688721) (lf 1892455) (lf 1278019) (lf 62125695688721))) (node (node (lf 918828892453707914) (lf 11953940565911115726914) (lf 134156727894194) (lf 119860592590926)) (node (lf 828746454143238280) (lf 15906480269) (lf 3424567) (lf 828746454143238280)) (node (lf 1384489) (lf 12617996332616565440534) (lf 3219847) (lf 1384489)) (node (lf 133602945179827) (lf 62129454243881) (lf 113260301500446) (lf 133602945179827))) (node (node (lf 936845490254913676) (lf 127007083520135) (lf 1693419988130267224) (lf 128657491050586)) (node (lf 2080595991) (lf 14027448525) (lf 3244363) (lf 2080595991)) (node (lf 58827026554891) (lf 14698569931) (lf 9663963152) (lf 58827026554891)) (node (lf 31339772698647) (lf 1080992019110232232) (lf 13825761358) (lf 31339772698647)))) (node (node (node (lf 73735) (lf 66524279136281) (lf 132507057627309) (lf 133052584837166)) (node (lf 47830433718291) (lf 15638012041) (lf 3482023) (lf 47830433718291)) (node (lf 1400995) (lf 63228026216531) (lf 3342691) (lf 1400995)) (node (lf 3288719399) (lf 63229100089443) (lf 117657945423896) (lf 3288719399))) (node (node (lf 614411) (lf 1532063) (lf 1990771) (lf 14631256154)) (node (lf 118208171532435) (lf 129207314768011) (lf 3309863) (lf 118208171532435)) (node (lf 56628003266567) (lf 1744981) (lf 3359091) (lf 56628003266567)) (node (lf 132503030849709) (lf 1612345848116068390) (lf 1278053) (lf 132503030849709))) (node (node (lf 5301854225) (lf 14228750536) (lf 8121131123) (lf 131955220676686)) (node (lf 1270064574753816586) (lf 12322848423588720623686) (lf 3375425) (lf 1270064574753816586)) (node (lf 3288670217) (lf 14430027926) (lf 3441021) (lf 3288670217)) (node (lf 133602945163411) (lf 66528037642281) (lf 126454441230366) (lf 133602945163411))) (node (node (lf 3422740499) (lf 127008023044231) (lf 16712106216) (lf 15435874405)) (node (lf 2214846489) (lf 132505178595529) (lf 3490127) (lf 2214846489)) (node (lf 129204361732267) (lf 1794253) (lf 113259361976336) (lf 129204361732267)) (node (lf 1396146674501730326) (lf 1630362445917470794) (lf 14631067738) (lf 1396146674501730326)))) (node (node (node (lf 2617434119) (lf 136901614297269) (lf 62129722695761) (lf 113261912113206)) (node (lf 47832447000599) (lf 58829979639883) (lf 3244303) (lf 47832447000599)) (node (lf 1417379) (lf 120410953392339) (lf 3539303) (lf 1417379)) (node (lf 11879702695) (lf 133606435250403) (lf 131951596797976) (lf 11879702695))) (node (node (lf 13624254603) (lf 102266796621982) (lf 1666395641519816786) (lf 16107651184)) (node (lf 118209782145159) (lf 1679437) (lf 3359023) (lf 118209782145159)) (node (lf 127005875314855) (lf 2007253) (lf 3539315) (lf 127005875314855)) (node (lf 132503030800529) (lf 127558852821190) (lf 16241623154) (lf 132503030800529))) (node (node (lf 5301985291) (lf 47834057990151) (lf 136905641320629) (lf 14362124374)) (node (lf 120407060603019) (lf 114363102478534) (lf 3547567) (lf 120407060603019)) (node (lf 12416524455) (lf 66526426882073) (lf 3408255) (lf 12416524455)) (node (lf 8929061901273685835922) (lf 136905372803303) (lf 136350046027806) (lf 8929061901273685835922))) (node (node (lf 12013707411) (lf 1035945575462789254) (lf 958573) (lf 131956831289446)) (node (lf 10805829785) (lf 132505178595473) (lf 3424599) (lf 10805829785)) (node (lf 129204361715851) (lf 1745053) (lf 126453501706256) (lf 129204361715851)) (node (lf 101717107957911) (lf 130307900334283) (lf 16107044899) (lf 101717107957911))))) (node (node (node (node (lf 1138823) (lf 12282290327) (lf 129207784521898) (lf 113261375242286)) (node (lf 12013756563) (lf 7047094345) (lf 3195139) (lf 136355548954736)) (node (lf 10805780625) (lf 14027399313) (lf 3473755) (lf 10805780625)) (node (lf 15906218155) (lf 6376087583) (lf 10470227992) (lf 15906218155))) (node (node (lf 13356032135) (lf 1116994424628641944) (lf 1657386792259289136) (lf 128655075131446)) (node (lf 47830836371463) (lf 129206509478091) (lf 3490079) (lf 47830836371463)) (node (lf 98967590600866) (lf 133605361377491) (lf 3391851) (lf 98967590600866)) (node (lf 62125695688745) (lf 860261) (lf 11678220334) (lf 62125695688745))) (node (node (lf 95117487743115) (lf 614467) (lf 134706483585203) (lf 14630469699)) (node (lf 84628054252200188107210772) (lf 15906513101) (lf 3309875) (lf 84628054252200188107210772)) (node (lf 6715398561535624495238) (lf 12617996333166656897094) (lf 3449251) (lf 6715398561535624495238)) (node (lf 1466419) (lf 1908841) (lf 100066161770526) (lf 1466419))) (node (node (lf 9961593105863934033926) (lf 113812943986823) (lf 136355885252788) (lf 136353804124246)) (node (lf 1302559) (lf 62127843434573) (lf 3211591) (lf 1302559)) (node (lf 15637749897) (lf 1558297154224275482) (lf 83572547584016) (lf 15637749897)) (node (lf 1499191) (lf 136905372803273) (lf 1523747) (lf 1499191)))) (node (node (node (lf 1335435) (lf 3825655833) (lf 7584194637) (lf 126455514972206)) (node (lf 954848893111279762) (lf 13490512009) (lf 3326211) (lf 954848893111279762)) (node (lf 417827) (lf 50033618231379) (lf 3162467) (lf 417827)) (node (lf 1433647) (lf 1712289) (lf 100065759117336) (lf 1433647))) (node (node (lf 900812294652502150) (lf 102816283967642) (lf 132506990543024) (lf 1523779)) (node (lf 118208171548823) (lf 129207314800843) (lf 3260709) (lf 118208171548823)) (node (lf 56628540153895) (lf 981902380739747986) (lf 3457393) (lf 56628540153895)) (node (lf 3288670225) (lf 57731273482311) (lf 13825704014) (lf 3288670225))) (node (node (lf 2080514059) (lf 1679561) (lf 134156727763122) (lf 13825253454)) (node (lf 1269787) (lf 1695823) (lf 3473719) (lf 1269787)) (node (lf 3825541159) (lf 118211661586583) (lf 3375485) (lf 3825541159)) (node (lf 133603213615283) (lf 66527500755017) (lf 117658348077086) (lf 133603213615283))) (node (node (lf 1204243) (lf 127008023109831) (lf 1693419988130267192) (lf 131956025983066)) (node (lf 10551960966121102983190) (lf 132505178595533) (lf 3342667) (lf 10551960966121102983190)) (node (lf 1342097980609806346) (lf 14698569883) (lf 95667175669776) (lf 1342097980609806346)) (node (lf 30239992635415) (lf 1117020816129196200) (lf 14362001443) (lf 30239992635415)))) (node (node (node (lf 188423) (lf 3825541145) (lf 130307833036972) (lf 136351119769646)) (node (lf 17044108140551) (lf 1044949476249747592) (lf 3514795) (lf 17044108140551)) (node (lf 1466531) (lf 50033618214931) (lf 3359079) (lf 1466531)) (node (lf 3154468903) (lf 106993846205060452603936802) (lf 119856968712216) (lf 3154468903))) (node (node (lf 5033385995) (lf 1499311) (lf 64329148555347) (lf 1523813)) (node (lf 118209782145171) (lf 981897982156300426) (lf 3162411) (lf 118209782145171)) (node (lf 56628540137479) (lf 5973385299) (lf 3391859) (lf 56628540137479)) (node (lf 132503030849705) (lf 1612345298024710182) (lf 15436316774) (lf 132503030849705))) (node (node (lf 5301985297) (lf 1630279) (lf 7852679253) (lf 133054732320846)) (node (lf 102814874558611) (lf 114912858300615) (lf 3440961) (lf 102814874558611)) (node (lf 7046832169) (lf 118211594469526) (lf 3539325) (lf 7046832169)) (node (lf 133603213598867) (lf 108807456308923179341512744) (lf 128653464518686) (lf 133603213598867))) (node (node (lf 5570224147) (lf 1035945575865450695) (lf 136905574121656) (lf 16107044965)) (node (lf 2214846481) (lf 114912858284177) (lf 3342675) (lf 2214846481)) (node (lf 129205167038635) (lf 1794205) (lf 117657408552976) (lf 129205167038635)) (node (lf 1396146124410372118) (lf 1630362445917470762) (lf 15435874339) (lf 1396146124410372118)))) (node (node (node (lf 11208302727) (lf 136901614280857) (lf 62129722695729) (lf 117659958689846)) (node (lf 30238650327059) (lf 50033081278475) (lf 3375385) (lf 30238650327059)) (node (lf 1482915) (lf 133605092925651) (lf 3178857) (lf 1482915)) (node (lf 11745452199) (lf 128658297348258) (lf 133051108442136) (lf 11745452199))) (node (node (lf 11476885643) (lf 466993) (lf 1666395641519816754) (lf 16241868914)) (node (lf 6715326495144419672198) (lf 14027432139) (lf 3457327) (lf 6715326495144419672198)) (node (lf 127004935774343) (lf 1761367) (lf 3252619) (lf 127004935774343)) (node (lf 797232803100295312) (lf 127558852821158) (lf 16644276344) (lf 797232803100295312))) (node (node (lf 3154370567) (lf 98530627489893313900199942) (lf 134706483601589) (lf 126458199326806)) (node (lf 120409073868947) (lf 13960339658) (lf 3178821) (lf 120409073868947)) (node (lf 15637749927) (lf 66526426865689) (lf 3441023) (lf 15637749927)) (node (lf 12416622771) (lf 132506789404873) (lf 11677319203) (lf 12416622771))) (node (node (lf 14161191059) (lf 1646665) (lf 25502318700) (lf 136354877866086)) (node (lf 10805829777) (lf 16174948557) (lf 3490135) (lf 10805829777)) (node (lf 129205167022219) (lf 1679517) (lf 128652524994576) (lf 129205167022219)) (node (lf 12416639143) (lf 130307900137643) (lf 16644333688) (lf 12416639143))))) (node (node (node (node (lf 1204359) (lf 828762948696850582) (lf 1941613) (lf 117659421818926)) (node (lf 14161240211) (lf 7047159881) (lf 3227907) (lf 14161240211)) (node (lf 725166411895472272) (lf 132505178546321) (lf 3490139) (lf 725166411895472272)) (node (lf 15906250925) (lf 6376054863) (lf 86871619387416) (lf 15906250925))) (node (node (lf 891803995751907463) (lf 12550824107) (lf 132507057856721) (lf 131953610063926)) (node (lf 47832447049751) (lf 113813212455051) (lf 3522847) (lf 47832447049751)) (node (lf 1368103) (lf 120410953375891) (lf 3457387) (lf 1368103)) (node (lf 3288719377) (lf 893029) (lf 12215091254) (lf 3288719377))) (node (node (lf 95118293082253) (lf 680003) (lf 133605898215603) (lf 15435874371)) (node (lf 84628054252200188107210760) (lf 14027432077) (lf 3359031) (lf 84628054252200188107210760)) (node (lf 8486322024707362447522) (lf 12617996333166656897046) (lf 3539321) (lf 8486322024707362447522)) (node (lf 63225610002451) (lf 66528037642343) (lf 12483543070) (lf 63225610002451))) (node (node (lf 792721505079361672) (lf 127008023060679) (lf 2039929) (lf 14630559834)) (node (lf 2214846491) (lf 62127843434569) (lf 3293511) (lf 2214846491)) (node (lf 8560118009301034123400) (lf 1558297154224209946) (lf 10470162448) (lf 8560118009301034123400)) (node (lf 31339772796967) (lf 136905372803241) (lf 1523875) (lf 31339772796967)))) (node (node (node (lf 1335443) (lf 8120639543) (lf 132507057873101) (lf 128654538260526)) (node (lf 1237015) (lf 15638077641) (lf 3350935) (lf 1237015)) (node (lf 811043) (lf 63227757764691) (lf 3260771) (lf 811043)) (node (lf 26941189349415) (lf 1704096) (lf 12483493912) (lf 26941189349415))) (node (node (lf 221195) (lf 1532087) (lf 132506722107568) (lf 13825949774)) (node (lf 118207768879239) (lf 120410416439435) (lf 3309861) (lf 118207768879239)) (node (lf 30239724199943) (lf 1089988771796639890) (lf 3482023) (lf 30239724199943)) (node (lf 7583703081) (lf 1612345848116297798) (lf 14362574934) (lf 7583703081))) (node (node (lf 2080514055) (lf 1745097) (lf 133605831098546) (lf 126457662455886)) (node (lf 50029859659795) (lf 44535523139655) (lf 3522871) (lf 50029859659795)) (node (lf 7046766631) (lf 14430126278) (lf 3391869) (lf 7046766631)) (node (lf 133602810945683) (lf 66527500754985) (lf 119857371365406) (lf 133602810945683))) (node (node (lf 1812111379) (lf 118211393151111) (lf 1693419988130136120) (lf 133055537627226)) (node (lf 87971601793174) (lf 114912858316945) (lf 3359055) (lf 87971601793174)) (node (lf 1342130965958639626) (lf 120410617757850) (lf 100065222246416) (lf 1342130965958639626)) (node (lf 1396146674501828646) (lf 1117024664621220008) (lf 14362632278) (lf 1396146674501828646)))) (node (node (node (lf 319495) (lf 8120639529) (lf 131957301805228) (lf 12483739702)) (node (lf 30238650343447) (lf 1663051) (lf 3547567) (lf 30238650343447)) (node (lf 1859747) (lf 63227757748243) (lf 3424615) (lf 1859747)) (node (lf 1360113478899417126) (lf 106994141352965631956762658) (lf 126454038577176) (lf 1360113478899417126))) (node (node (lf 5033517067) (lf 1499295) (lf 64329148424243) (lf 15436562534)) (node (lf 118208171532423) (lf 1053955576194228362) (lf 3244331) (lf 118208171532423)) (node (lf 88859811084653856798556166) (lf 1745107) (lf 3424627) (lf 88859811084653856798556166)) (node (lf 132503030849681) (lf 128108608643271) (lf 15704752234) (lf 132503030849681))) (node (node (lf 3154370571) (lf 47834058006599) (lf 8121131093) (lf 136353267253326)) (node (lf 120407060603027) (lf 114363102478534) (lf 3473729) (lf 120407060603027)) (node (lf 7046897705) (lf 66526426882133) (lf 3359103) (lf 7046897705)) (node (lf 6863008549520194945170) (lf 108807751456828358694338600) (lf 131951999451166) (lf 6863008549520194945170))) (node (node (lf 3422773267) (lf 963883583378350214) (lf 16712106168) (lf 16643981413)) (node (lf 2214797329) (lf 16174948559) (lf 3359063) (lf 2214797329)) (node (lf 129204227498123) (lf 14698586269) (lf 119856431841296) (lf 129204227498123)) (node (lf 12416639155) (lf 1630362445917274154) (lf 15436374118) (lf 12416639155)))) (node (node (node (lf 13355786375) (lf 136901614182553) (lf 1657386792527921232) (lf 119858981978166)) (node (lf 47830836371475) (lf 99740291179273090748661770) (lf 3244315) (lf 47830836371475)) (node (lf 1417385) (lf 118211795902611) (lf 3211625) (lf 1417385)) (node (lf 96768768688294) (lf 133056343859362) (lf 136349643374616) (lf 96768768688294))) (node (node (lf 13624369291) (lf 466977) (lf 1666395641519685682) (lf 16644522104)) (node (lf 7896026202252887867526) (lf 1679563) (lf 3522863) (lf 7896026202252887867526)) (node (lf 127005875364007) (lf 48934106587207) (lf 3375481) (lf 127005875364007)) (node (lf 1080961229026328744) (lf 1044962122311188646) (lf 10603487262) (lf 1080961229026328744))) (node (node (lf 5301854215) (lf 98531217785703672605851654) (lf 136905641074869) (lf 128657222615126)) (node (lf 120409073868939) (lf 13960339654) (lf 3227973) (lf 120409073868939)) (node (lf 12416589993) (lf 66526426767385) (lf 3473791) (lf 12416589993)) (node (lf 16443154611) (lf 132506789404841) (lf 11678277678) (lf 16443154611))) (node (node (lf 10403111059) (lf 5973286983) (lf 3129438) (lf 131957099724906)) (node (lf 88521223381137) (lf 14027432081) (lf 3359067) (lf 88521223381137)) (node (lf 6862972516324592599178) (lf 119860996178076) (lf 131951059927056) (lf 6862972516324592599178)) (node (lf 12416639127) (lf 129758144512202) (lf 100067235512366) (lf 12416639127))))) (node (node (node (node (lf 1335431) (lf 1515577) (lf 7584194667) (lf 119858445107246)) (node (lf 14161436819) (lf 14027399367) (lf 3285391) (lf 14161436819)) (node (lf 319523) (lf 16174948497) (lf 3318163) (lf 319523)) (node (lf 15906218125) (lf 6376054815) (lf 10200834072) (lf 15906218125))) (node (node (lf 84122371432583) (lf 12550824091) (lf 132506990739664) (lf 133053121708086)) (node (lf 47832446984199) (lf 129207314784459) (lf 3178789) (lf 47832446984199)) (node (lf 30239724216359) (lf 133605092909203) (lf 3285391) (lf 30239724216359)) (node (lf 7583703087) (lf 958565) (lf 1523868) (lf 7583703087))) (node (node (lf 112710479126669) (lf 811075) (lf 134156727894226) (lf 117661569302606)) (node (lf 101715631349911) (lf 1941709) (lf 3408183) (lf 101715631349911)) (node (lf 8486322021408760414342) (lf 12617996333166656798742) (lf 3187075) (lf 8486322021408760414342)) (node (lf 1378164161560985618) (lf 62129454243913) (lf 10603749406) (lf 1378164161560985618))) (node (node (lf 936845489248239752) (lf 118210990497927) (lf 66528306077785) (lf 126458467762266)) (node (lf 2214846487) (lf 62127843434513) (lf 3342663) (lf 2214846487)) (node (lf 1400875) (lf 12765570287405265141786) (lf 86871082516496) (lf 1400875)) (node (lf 31339772796951) (lf 136904835670185) (lf 13825064995) (lf 31339772796951)))) (node (node (node (lf 89070240874630) (lf 66524279136297) (lf 132507057873069) (lf 131953073193006)) (node (lf 17044108140563) (lf 14027399305) (lf 3449251) (lf 17044108140563)) (node (lf 1368227) (lf 63228026200147) (lf 3309923) (lf 1368227)) (node (lf 3288719403) (lf 1859683) (lf 113259898847256) (lf 3288719403))) (node (node (lf 352267) (lf 1532079) (lf 1085497268139327664) (lf 14362820694)) (node (lf 118209782161559) (lf 129206509461643) (lf 3326245) (lf 118209782161559)) (node (lf 56628540203047) (lf 1089990970819895442) (lf 3539313) (lf 56628540203047)) (node (lf 7583703057) (lf 1612345848116297766) (lf 14631010394) (lf 7583703057))) (node (node (lf 3154370577) (lf 1745101) (lf 2007157) (lf 128656685744206)) (node (lf 50029859659787) (lf 5302214727) (lf 3350935) (lf 50029859659787)) (node (lf 3825606697) (lf 14430126230) (lf 3416479) (lf 3825606697)) (node (lf 133603213631667) (lf 66528037642313) (lf 10604027934) (lf 133603213631667))) (node (node (lf 1812127763) (lf 127007486173319) (lf 1693419987324829752) (lf 136354072559706)) (node (lf 1318945) (lf 14027448521) (lf 3457359) (lf 1318945)) (node (lf 96218878664843) (lf 1794261) (lf 12483428368) (lf 96218878664843)) (node (lf 1396146674501828630) (lf 1925227) (lf 14630469667) (lf 1396146674501828630)))) (node (node (node (lf 581639) (lf 8120639513) (lf 1974385) (lf 12214362166)) (node (lf 47830836387863) (lf 50033081294923) (lf 3383707) (lf 47830836387863)) (node (lf 160535408869410) (lf 102158438020455122562727954) (lf 3457383) (lf 160535408869410)) (node (lf 97318524510375) (lf 106994141370980030466244642) (lf 128653061865496) (lf 97318524510375))) (node (node (lf 11476770955) (lf 1433759) (lf 63228563054643) (lf 15704997994)) (node (lf 118209782210711) (lf 1053962173263995018) (lf 3309867) (lf 118209782210711)) (node (lf 127005338443943) (lf 16443416787) (lf 3473779) (lf 127005338443943)) (node (lf 132503030833297) (lf 128108608413863) (lf 16107405424) (lf 132503030833297))) (node (node (lf 5301854219) (lf 56630687948871) (lf 136905641320661) (lf 119861129461846)) (node (lf 102814874558603) (lf 114363102478534) (lf 3522881) (lf 102814874558603)) (node (lf 11879653543) (lf 66526426882121) (lf 3383707) (lf 11879653543)) (node (lf 8929043885775664726162) (lf 108807751488355205353373736) (lf 133051511095326) (lf 8929043885775664726162))) (node (node (lf 5570256915) (lf 1035941177416278150) (lf 16712007864) (lf 128658296356966)) (node (lf 10805829789) (lf 14027448465) (lf 3408215) (lf 10805829789)) (node (lf 129205167055019) (lf 14698520733) (lf 9664503824) (lf 129205167055019)) (node (lf 101717107957927) (lf 1630361895557480490) (lf 15704342563) (lf 101717107957927)))) (node (node (node (lf 11208417415) (lf 833265998702641304) (lf 1657386792527921200) (lf 12214640694)) (node (lf 47832446984211) (lf 99740291233316286277107722) (lf 3359007) (lf 47832446984211)) (node (lf 1482921) (lf 133605361361107) (lf 3309929) (lf 1482921)) (node (lf 1450033) (lf 133056612294818) (lf 10604478494) (lf 1450033))) (node (node (lf 13624500363) (lf 175925618933792) (lf 1666395090623021106) (lf 13825065027)) (node (lf 7896026205551422750854) (lf 15906480331) (lf 3162419) (lf 7896026205551422750854)) (node (lf 127005338427527) (lf 48934106587159) (lf 3408249) (lf 127005338427527)) (node (lf 1080961229026328720) (lf 127558852591782) (lf 10940039198) (lf 1080961229026328720))) (node (node (lf 5301985287) (lf 118211393167559) (lf 136355885498580) (lf 131955757547606)) (node (lf 10805813403) (lf 13893189830) (lf 3293509) (lf 10805813403)) (node (lf 15637815465) (lf 1794139) (lf 3506559) (lf 15637815465)) (node (lf 16443187381) (lf 136904835915977) (lf 12214255651) (lf 16443187381))) (node (node (lf 12013723795) (lf 7047028807) (lf 3162371) (lf 136355146301546)) (node (lf 10805813401) (lf 132505178579089) (lf 3391835) (lf 10805813401)) (node (lf 8633913990596238000266) (lf 6376087639) (lf 133050571571216) (lf 8633913990596238000266)) (node (lf 12282388647) (lf 129758144512170) (lf 12483674158) (lf 12282388647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa342c3230699 0xeba343c1af034e 0xb6a344c107021a 0x108a345c2df050e) (w 0x13c2bc468d8d0e 0x1a462ab85128d1f 0x134424fc557093d 0x1a5617682da8d27)) (q (w 0x8fc26bc49509ad 0x15062a185408d2f 0x6bc11f44d389a6 0x1a6e1cc83b88d33) (w 0x11a225cc5570971 0x155423e469d878a 0x155c2aa469f892e 0x137c28384ac8d43))) (q (q (w 0x145a351c249022e 0x1a9e1d986a58922 0x11f4350c6a10a79 0x11aa34ec69d0d53) (w 0x56c1f646ab8a7a 0x1abe13682de8d5b 0x942358c5570a51 0x1292176c2ed05e6)) (q (w 0x4bc0ca42f3892a 0x1ad60d3823e8d67 0x158235bc55f08f9 0x1296252847d092a) (w 0xd4235cc25305b9 0xf1434640ad815a 0x44c0e9800e8d1b 0x12fe2a384be8d77)))) (q (q (q (w 0x118a35ec20d03d9 0xf4420f46bf83be 0xa1c1a841a38346 0x107435885128d83) (w 0x9dc17582508a27 0x76c0ea46b1850e 0x1b1617a838c8d87 0x152a363c5ed001d)) (q (w 0x14b427746c9892e 0x1b36180838c8d97 0x1322278c50909e1 0xdfc2e644c9891e) (w 0x35406c800e8d9f 0x3662ab84fc81ab 0x3a27ec5f1001d 0xbbc12845e58bca))) (q (q (w 0x1b4613582d48be3 0x11f22f8c3710be1 0x124425d46d38ab6 0x1b5617482508977) (w 0x1b5e2e483870c8d 0x1b5c1c483850b95 0x13162ab84c48daf 0x1b6e0f886d989a2)) (q (w 0x128436ec54309f1 0x13d62ab84f48943 0x178400746df8a7a 0x125624a84bc8bc3) (w 0x12f630d820d0cc5 0x128a370c54f0a99 0x121c26044938926 0x48a243c4ab038e))))) (q (q (q (q (w 0x123425744a38bda 0xc941a7448d822e 0x12be1cc83fe8957 0x13fa276c55709d9) (w 0x13de27b84ff8a9e 0xb722f6c26b05b9 0x14541d846e384be 0xf6432d448f891e)) (q (w 0xe242e046e58cbe 0x1b3c2e546e78c06 0xe1c1c186568d9f 0xc4433346578d9e) (w 0x17641c1866e8d9f 0x1bae1e283b08dd3 0x1bb62ec83890ca9 0x3a377c5dd001d))) (q (q (w 0xe442e945e98bd2 0x1ac6358842c8de3 0x1bce0ab815b0859 0x14aa2afc5090abd) (w 0x9bc16e46f58922 0x88c08f822084df 0x88e0d2823e8443 0x14c229ac5430a69)) (q (w 0x9b416e46f78aae 0x6ee0ae81ba8df3 0x1bee30e812f0ccd 0x131e299854f098d) (w 0x14fa298c6c90a61 0x14fe235847b0dc2 0x129c364c54708fd 0x5a437ec1170002)))) (q (q (q (w 0x1c0622885d88dff 0x19fa299c54f0a65 0x11fc0004703841a 0xa1c13c447f8902) (w 0x1c1601082dc8903 0xb6a383c4510879 0xab4240c2df0902 0x82c106859c8e13)) (q (w 0x51608781448e17 0x942386c20d0bf9 0x4bc1d9470f85e2 0xe7608a839c8e23) (w 0x100a389c4910995 0x8fa38ac03b007a 0xf142374717841a 0x14ac24884d48e33))) (q (q (w 0x36c192836c8923 0x149629685248e37 0x7b4389c7130a2d 0x153c291471d8766) (w 0xef609283bc8a47 0xe342f8c36f0be1 0x1c86155836c8e3f 0x1c8e30781a50af9)) (q (w 0x1c8a392c18b034e 0x1a2c12847238d0e 0xb72393c36f06e2 0x1cae177872984c2) (w 0x942396c25f06a1 0xc8c1b6472f866a 0x1cce20384208e63 0x94239ac5430a29)))))) (q (q (q (q (q (w 0x94239bc2d704be 0x2cc1a7473986e2 0x1cf612f82d48e77 0x109c215815f07d5) (w 0x1d06360872e8e7f 0x11c423b81df08c1 0x1d161b787388e87 0x6fe0e0811d037d)) (q (w 0x97c1a6836905ad 0xec438981f08383 0x1d261e184768e8f 0x11c423a816107d1) (w 0x1b5617786d48e97 0x125e24b85290841 0x92400086c909b5 0x1b26180825089b7))) (q (q (w 0x1d362c783810b25 0x15c23a7c2c10719 0x18123a8c573070a 0x19423a9c603070a) (w 0x18c23aac65f070a 0x181a3abc62f06fe 0x16223acc60506fe 0xb7a3adc5fd0416)) (q (w 0xd3a01ec0ed007a 0xce422340ed8646 0x11d23afc31f0ebb 0x8fa0b0c47102c2) (w 0x15b236cc1ef0db2 0x121c08b4761809e 0x1d8e15e836c890f 0x1d961c3809701d5)))) (q (q (q (w 0x114423e86a108d9 0x1d9e27f85588d43 0x136a3b4c47d06c2 0x111a14bc2970536) (w 0x101c1f8476b8732 0x1dbe1ec842c8edb 0xc2e189830b09b5 0x14b426dc55d08f9)) (q (w 0x10b228bc5170ee3 0x8fc237819f0786 0xbec3644773842e 0x1dd614a82da8d93) (w 0x1dde1e881ad083d 0x15aa3bcc1c30895 0x113c3bc477b80a2 0x1df620781228ef3))) (q (q (w 0x11d40b0874b03b6 0x1e061ee83ba8eff 0xd1c23e855f09f5 0x1e0e2ac847c8abf) (w 0x11f42a6854f0ab1 0x1384124454d88f6 0x105409d878089c3 0x8041a7413b8246)) (q (w 0x129625280ea8a9f 0x112a28bc5170759 0x1d2a2a7c3390a9e 0x15660e581610efa) (w 0x15662ac86c308e9 0x115c225834f00fe 0x144e28983ac8efb 0xb8417a860f078a))))) (q (q (q (q (w 0xe3c1a6825305b6 0x1df43098339088e 0x182c20285dd0a9e 0x153c13c82de8a9f) (w 0x115c3bf844a85bf 0x142427d454f8bba 0x157e052855e89f7 0x1df62e082310bfd)) (q (w 0x1df23bfc17b0d75 0x95c1c085fd0abe 0x17fa2afc60b0c06 0x73c2ff4781845a) (w 0x157a3c3c44b0f0b 0x9dc1a686050f02 0xe323c4c60705be 0x119c23d478b8206))) (q (q (w 0x150c2a58515075a 0x11f42aa855b0aae 0xce4223838f08cf 0x95c1c084050f12) (w 0xd34302854f0c26 0x181c16f860304ee 0x1442e042df8c16 0x3542d1454f8ad6)) (q (w 0x35616f836d0bba 0x35606a83f90eb9 0x158416fc4d90999 0xb72266c47d03de) (w 0x841a744d985ea 0xb8416a4021869a 0x1e1a3c6c2530f13 0x125c2aa47878672)))) (q (q (q (w 0xbdc307847d0e46 0x101416d82e105ea 0x1d643c3855f092f 0x35430380210c0a) (w 0x156423386128abf 0xe3c24b860304ae 0x177419c84470896 0x843028005080a)) (q (w 0x157c3c3860b01aa 0x119e06a80210eb2 0x170438680a50999 0x17740ea85fd0462) (w 0x18143ac87850386 0x116c22b80210c26 0x119c1fc8447089a 0x3561b780d5000a))) (q (q (w 0x35606a83990eb9 0x119e01082770699 0x35424bc2c704a1 0x14ae3b8852a81ab) (w 0x2940754559883a 0x354163872e8abf 0x1c361e283ac81ab 0x11da3acc1f508e9)) (q (w 0x5661f083bb02b2 0x1dc61f081390775 0x9223c2c3350655 0x8c13a44dd89ba) (w 0xf023c3c3b90776 0x11c2356c3b90d5a 0xabc16d478f87b2 0x1dd617087748f23))))))) (q (q (q (q (q (q (w 0x1e4e36a82a305b5 0x9423cac25108ce 0x113c3a547938f26 0xe3c1d6841908f6) (w 0x152c12b82bd07fa 0x150c28a85550aae 0x183c305847d0ab6 0x2943be441981aa)) (q (w 0xf1c099830b0692 0xff41c783ad0766 0x106416882950536 0x14b427c851509de) (w 0x11f42ad855d0a86 0xae430485db0c02 0x95c3a985fd04a2 0x1e5430287930c06))) (q (q (w 0xf1e30580d50c1e 0xf1c20cc3710c0d 0x3dc2a743c784a2 0xf1e3c083c689df) (w 0x92216cc25305b1 0xe3c223424989be 0x11340ee846289bf 0x1aa423744f9888e)) (q (w 0x180c12b851688df 0x184c1e2837f0f26 0x13e41c7860b0c1e 0x10643ca8605078e) (w 0xbac16d43c784a2 0x5341eb44198546 0x5f20a6c3ad0766 0xffc11282a90302)))) (q (q (q (w 0x145a154c44d07fa 0x181412b82a9071e 0x109c21583c308ce 0x1064301838105f6) (w 0x94430580d50bba 0x60421542a9878e 0x8a401d82c102fa 0xa9c20085dd0ec6)) (q (w 0x9441e382a90c0e 0x142428242a981aa 0x14161bc85a2878f 0x3741b642a98552) (w 0x142605281ee81bb 0xffc1fe803f0565 0x11f43b383628a2b 0x14b615e82508a2f))) (q (q (w 0xaa41cc83fd0eba 0x9ac1a642a981aa 0x153e1ec84268a87 0x50a1cdc1150735) (w 0x4541cf4143821e 0x75e08981d6873f 0x5fa0bec11102f9 0x43c0a3417f8222)) (q (w 0x76608981d8828f 0x1b0a0eac11303a9 0xe8c1e945558226 0xa7e121829e87a7) (w 0x5b214ec2430539 0xe8c1ea416d8212 0xf5e1d183d687ab 0xc5a0e3c10b038d))))) (q (q (q (q (w 0x4240b54317848a 0x4d6083813482d7 0x96a12ec24104b9 0x4341ca425b8482) (w 0xe4e0868392872b 0x1bfa1cbc10d072d 0x90c14b45578212 0xa5e122830a8487)) (q (w 0x209dc0070275 0x122c000430b8912 0x120e24180008913 0x45a000c4850001) (w 0x12a408b4485894e 0x45e25681168917 0x142a23ec56108f9 0x151c25944a78a8e))) (q (q (w 0x120e2a484828953 0x2245c5490915 0x14ec26e40018a76 0x12ce293850c895b) (w 0xc2a26ec50709c9 0x141c124430b8a0e 0x122626784888493 0x3a087c10f001d)) (q (w 0x454007411b8236 0x446088800e822b 0x3a089c113001d 0x16fc00741198232) (w 0x13962fa800e899f 0x48a007c5fb001d 0x2c0914007800e 0x3600681228017)))) (q (q (q (w 0xe4a091c2470729 0x91c1cb4393848e 0x48e1d08122872b 0xe521c9c3a10725) (w 0xe1c2af43958742 0xd5c1aa8248872f 0x142e1bd85a28a0f 0x1cba286c14103a9)) (q (w 0xfac2164527857a 0xfae2098185023a 0x7e42aa453b8e7e 0x151e11d846a83f3) (w 0x1a7c37a853d083e 0x1c089454989b6 0xa9416d455b8016 0x157615e82da854b))) (q (q (w 0x21c224455f85d2 0x85c11f45618656 0xf2c1e686a28b7f 0x177634f84d08797) (w 0x130a2fac52b0841 0x1b7c1a244c38616 0xa8416d45fb88da 0x1d72354c2e90543)) (q (w 0xcdc22646c3866a 0x6bc21046df8892 0x10b40c284128dff 0x149426d4753884e) (w 0x1d76306860f0eda 0x1e3a3b3c50504a1 0xc6c2a1478188ae 0x137e18484de8f2b)))))) (q (q (q (q (q (w 0x8fa285c50b0ecd 0x1d6e3ad87978bba 0x1bba279c48909e5 0x1bbe005800d000e) (w 0x1e661e18125077d 0x14522fac4070be9 0x2642fd479b880a 0x1e7620283fc8bf7)) (q (w 0x100c3cfc1830829 0x1a1a3d1c3fd0f43 0x8442fd47a58202 0x122c28e83d28bf7) (w 0x122e08084ee87a7 0x1e8a277c40b0d45 0x1244211451d8556 0x16fc2c446a3847e))) (q (q (w 0x40407780ff0d0e 0x1e9e1e184268b7f 0x1ea612983090699 0xd3a3b4c2990ed1) (w 0xc241b047ab8156 0xff414a83608f5b 0xaa41cc83090f5f 0x108c0a7846a8f63)) (q (w 0x101c23d414f87a2 0xd34040832e8f67 0x1ede13287b586a2 0x1ee61268515073a) (w 0xd423dbc24d0f6d 0x92c28a47bb815e 0xa2414384268f7b 0x1f0605583508f7f)))) (q (q (q (w 0x8fa3e1c31b069d 0x1ef43d847c5833e 0x13e23d8c35f0732 0xe641fe47bd8732) (w 0x1f2610a81168f8f 0x1f2e20682a707f9 0xa7e1688031053d 0xd323e6c48d0a41)) (q (w 0x93415447cf84ca 0x11443d942a98f7a 0x60c12584148f67 0xe643e3840301aa) (w 0xf0414483ba81ab 0x1e9e3d383ac8fa3 0xe643e382bd0a29 0x1f5622085148fa7))) (q (q (w 0xe323ebc4d1047d 0xa543d647d98916 0x35606a82a90f5b 0xaa615980090655) (w 0x168a3edc405085d 0x1f641be47dd86e6 0xc0412587dd0fb3 0x90a3efc50b049a)) (q (w 0x1b3428540a38146 0x122e245837c8fc3 0xd241b080cd0145 0x1e6c30640a386c6) (w 0x10e41c787b308f6 0x92c3ee86070622 0x14d430282cb0a16 0x183c3c186e10da6))))) (q (q (q (q (w 0x184c30884510fbe 0x1f96203860c8fc7 0x1a1c305842101aa 0xe3417083030d1a) (w 0x1bd43c184ff0c26 0x356285860f09b6 0x3523f3c69b0c15 0x1f7430387e30fbe)) (q (w 0x184c3ee837d0b7e 0x1f7c307847d09ae 0x356285824d0496 0x182c210869b0fc9) (w 0xa34143868d0d0e 0x16fe28582e10606 0x1072346c3030ef5 0x1ed23bdc2e30816))) (q (q (w 0x1f6a3efc24d050e 0x11ac23d819f0786 0x135c2a086e1047e 0x85c23e86d30f06) (w 0x9341be80ff0b12 0x3bc1c5850b0496 0x184c30884510fc2 0xdec3dc87668fb7)) (q (w 0x11ec30685a3080a 0x183c3c186e10f66 0x184422887dd0fb6 0x35606a86130596) (w 0x183c1c6852b0b7d 0x35428586130d9a 0x92c1ed875281ab 0x92c3ee848a8b7f)))) (q (q (q (w 0x35606a850b049a 0x108a245c3090879 0x142a3dcc2e7035e 0xdd4128468d8d1a) (w 0xf7c3a1437586ee 0x100c163879e86ef 0x113c239479f87fa 0x1f6e05a835088e7)) (q (w 0xeec1dc80230285 0x1f8e10384748fc3 0x56423b81fb0fc1 0x2741a441fb8776) (w 0x10341fe47e5862a 0x1fae1f182508fd3 0x1e3c3f6c3390e85 0xf8c3a147ef87b2))) (q (q (w 0x103421347f1849a 0x1fd60ae86ee8fe7 0x19a3fbc1c30409 0xa343a147f98092) (w 0x1f7430347fb849a 0x1214254816a8ffb 0x1b4c29a843882d7 0x11c41e183b08fff)) (q (w 0x1adc1e387ae9003 0x10343a183d9073a 0x3543f88767049e 0x1ebe3fe86110622) (w 0xb9416680a30ef9 0xc441b085db0c12 0x95400983488147 0x6b424284ef08fe)))))))) (q (q (q (q (q (q (q (w 0x1d40518423083a 0xe3c21c843f08a6 0x176c300860907fa 0xd8414a83630066) (w 0xddc3b382c70622 0x13ec3698535078e 0xf0c34f85290d6e 0x1ebc30785050e86)) (q (w 0x28e30887fd01aa 0x107422982e50485 0x1bc00c879d08f6 0xe7412b83490762) (w 0xd8414a80a30c16 0x13ec1e3873506c6 0x1adc36985290a96 0x1d0c30783c30d3e))) (q (q (w 0x3542ed86090f5e 0x1ff430883110a0a 0xaf41ce83fc80df 0xa243b383d9081a) (w 0xaf41da83fc8147 0x1ed41448767058e 0x14143a187fd06be 0x95606a806f0c0a)) (q (w 0x1d2c1f4811f08c1 0xa24051825506c7 0x1bc30287430f6a 0x141406a87fd06be) (w 0x1da4219847a80df 0x184434f875d0a96 0x183c20387fd0532 0x1d0c1ec806f0c1a)))) (q (q (q (w 0x1812051c50501aa 0x1e9c12982570f6a 0x148c36483f1080a 0x1b4c3c1875d0e6a) (w 0xd7c051860b0722 0x1bc30682990c22 0x1fca037c5050ffa 0x5643f040a38d92)) (q (w 0xdde194844c84ab 0x7520fdc39903f5 0x76c04181f5044e 0x89e160825083eb) (w 0xb0612982570fcd 0xa407e804500c9 0x87434386ef0b46 0x103c3fa4029833e))) (q (q (w 0xdf2022c427085a 0x111a032c38d0f4a 0x19421143e98ac2 0x14141af869f0a52) (w 0x142c14683c30496 0x4042d140658ffa 0x10ce173856b071a 0x196285828d00ca)) (q (w 0x92c16587d50699 0x158614387d888a7 0x11ec20284530a15 0x1bc227869f0a96) (w 0x183412585050ac2 0x1a7c2a5847b080e 0x142c0328471089e 0x244185445381aa))))) (q (q (q (q (w 0x162414b850f0692 0xeb40148015072a 0x180430484230762 0x8fa014c27b0bb6) (w 0x1a343be409181de 0xa420d8091071a 0x181416082d10536 0x18343d8860b08a6)) (q (w 0x11ec202840b080e 0x13c427d83c70e6a 0x1b4c26885290a96 0xb2c303869f0d6e) (w 0x11c422c844f0862 0x142c0328477040e 0xa63ee80d500de 0xa601482e10865))) (q (q (w 0x11dc22c80450ea5 0x183c36483e308e2 0x142c12585050052 0xb62014c0d500de) (w 0xa941284045852a 0x1be15582da80cb 0x112048c26b0771 0xa8c128404585c2)) (q (w 0xa960c1817c81ab 0xeb2160c45d08e9 0x1e7a16cc3c30d72 0x97c3da44338556) (w 0xa8c3f44453849a 0x15ae0d6848c8ac3 0x4ae1e6812b075d 0x1cea21ac43503dd)))) (q (q (q (w 0x115c22345db864e 0xdb2305c31b0c13 0x1a52306c32901b6 0xafc213460f8546) (w 0x1a36175870e8d0f 0xbc434ac3e30ea5 0xbc439e46ef84a2 0x1cee1ec81fa8e1f)) (q (w 0x10b239ec07f0aa9 0xe6c361415d82ba 0xfae15f83ea8ebb 0x1cfa343c6870ea5) (w 0xa243a943eb87d6 0xbe416e477d85ba 0xbae17582a08f3b 0x150a3d2c3c30ea5))) (q (q (w 0x1e9e13583510102 0x1ebe1f0821d08ed 0xb72394c72904a1 0xc441a247b184c6) (w 0x1f6618883428fab 0x180c28286d50719 0x1fa608087e78052 0x1fce12f83270699)) (q (w 0x13de1b084f70691 0x8aa3adc7230eb5 0x109c15783fb0d76 0x1844116875b0ea6) (w 0x25c2ff84f70622 0x97c14482630c0a 0xb6c16e829504a6 0xa430185050daa)))))) (q (q (q (q (q (w 0x3fc2e085890ece 0x1f9c07780df01ee 0x1fa41bd83730c0e 0x162636a82dc81bf) (w 0x141436a855d06f9 0x1f7406f80290c06 0x37e36a806e8053 0xc8c282c25f0699)) (q (w 0x180e19c82508bff 0x1ab23adc55d04a1 0x48420a47678732 0x20408747dd88c6) (w 0x9b41a847e7803e 0x1214254816c8fd3 0x1ff610b86288feb 0x13ba401c3990805))) (q (q (w 0x1cca1e8c3cf07a2 0x18430c44918922 0x201e0d08484900b 0x202606680cf0615) (w 0x202e1bd837904a1 0x1782406c1a1022d 0x16922f0c00d0016 0x1a5c2a9480f86f6)) (q (w 0x178600385e08d2f 0x51a408c0510c31 0xe643d0414782b6 0x116422447a18f8e) (w 0x137c3b648138396 0x1fb63f6847089bf 0x10821b1c3630e85 0x131c0f84815880a)))) (q (q (q (w 0x1f9c1a844c78872 0x1c4c1d94817869a 0x6341f9471383e2 0x149420f83af031b) (w 0x1b6240cc6f50d4a 0x1b6c11f46d98416 0x206e03f81128db7 0x89e1b68335044d)) (q (w 0x113422381dd03a9 0x207e191844c903b 0xc8c22381dd0899 0x20840ea844c9043) (w 0x4843fc48238646 0x209610586da8ff3 0xee41e0815b0285 0x20a607a8698904f))) (q (q (w 0xa9620182a507f9 0xeca415c26b0781 0x994128482d84a6 0x20c61358826905f) (w 0x1bf2419c2ab0805 0x10e2094c1310252 0x12a424241318722 0x20de0d38824906b)) (q (w 0x65221ec5330879 0x9ac1a84533892a 0x91c1d086fc9073 0x20f614483509077) (w 0x20fe0c181870081 0x1df2196c3350659 0xf641dd477d85e2 0x210e1bc86d49083))))) (q (q (q (q (w 0xbdc1c64845871a 0x195c1188756908f 0x21261cc86c28eaf 0x1c62425c2f705b5) (w 0x85c1ac823f09a6 0x1c661f1842689a7 0xafe1ff82bf0805 0x213602980610acd)) (q (w 0x21342e4804f0ae1 0xa2428c067109f 0x2941a248538dce 0x215e20783fe90ab) (w 0xafc42cc6c304a1 0x76c2ad855502e6 0x111c043816108ea 0x2144429485b8892))) (q (q (w 0xfa428e8231045e 0x112422380870aaa 0x87c063838c8a3b 0xa3428e828d107a) (w 0x61442d824d0522 0x215c15f83ff030e 0x76c2ad855502e6 0x21c238816108ea)) (q (w 0xcba0b0c449088e 0xdae1b581db866a 0x34003800b099d 0x112436f86be8a3b) (w 0x10b416184128aab 0xe641e044138852 0x216e364842c8853 0x48a42ec0530c59)))) (q (q (q (w 0xad242fc48d0a22 0x94215ac36d0ec6 0x1144329431d863a 0x21863a7837c8ec7) (w 0xdf2431c3910c41 0x174a432c24b049a 0x8405d4867880e 0xc0c1284869869e)) (q (w 0x60c28e42fd85fa 0x3bc170838c90d7 0x21be1e2841e90db 0x6e428e4871834e) (w 0x1b242df4873836e 0xf940ae45bf849a 0x21d614c836482bb 0x9da182c30504a1))) (q (q (w 0x9de19787b5000a 0x1122197c4070ab1 0x15661fc81610eb2 0xa923dac22d0b89) (w 0x4e409b81d50012 0x11643bf851d0273 0x21de1cc8447089a 0x1f1a43cc1590a39)) (q (w 0xeea43dc2a3058e 0x1dfc28e83dd0272 0x1f1c20187a10306 0x21ec42c41398732) (w 0x9d243dc39904c2 0x4dc3e8887d869e 0x21ec1cc851d02fa 0xa2443e4137807e))))))) (q (q (q (q (q (q (w 0x4dc08e81710fc2 0x21c0e681d100fe 0x4de43d8399000a 0x21f643d83fb0fa5) (w 0x9a443e82a710b1 0xfc1cc8137099e 0x141954137844a 0xc9c267487d84ea)) (q (w 0xa9c43e487f84e2 0xca4267488184a2 0x220412582690a2a 0x4dc22686df10fe) (w 0x21ec1cc83fb007e 0xca415884ce826f 0x13e4154c2a91107 0x21ec126826504d2))) (q (q (w 0x21641cc8137057e 0x4de1cc8137057e 0xc6c223845b0271 0x4e61cc824f0dbe) (w 0x21ec0018275092e 0x13e2442c1370f8e 0xe64138887f0272 0x21f427c4139826e)) (q (w 0x221409c88490732 0x116c09d484990f6 0x4ee127831f088e 0x13a41aa83570959) (w 0x13b427a829f0686 0x159c173841d0a52 0x13e40af830900ce 0xb2416185d507da)))) (q (q (q (w 0x4ec12882b90f96 0x1e1c13a83c3003a 0x173c2e385cb0dae 0x21ec2e4825307de) (w 0x1f1c0c184050bb2 0xd7c1cc81370806 0xec09c401d9092 0x100c424801d0e62)) (q (w 0x19a00ec399026e 0x4e60ca884f033e 0x170409c84bb09b5 0x100c0b38179006e) (w 0x1b5c1458287026e 0x1f44092826510f6 0x13e201bc399003a 0xd642fd41398652))) (q (q (w 0x4f411682a48277 0x16141ac85fb0b86 0xc243f3807b0192 0xfa422784f90d7e) (w 0x1b5c01b84cf0272 0x9a414587d10b96 0x4dc00e824d04ca 0x7643d83990bb2)) (q (w 0x1f1c201818310f1 0xe6412582690552 0x7422c845710f6 0x1f1c1f0886a806f) (w 0x9444408787057e 0x21ec1cc887f006e 0xde00e845908ae 0xf841dd802310ed))))) (q (q (q (q (w 0xe643e381830a3a 0x744267407b803a 0x3261dd87e10046 0x94415f82bd00f5) (w 0xe6400e845908ae 0x10142a5847a80f7 0x3240b883ff0d3e 0x1b5c43c8399023a)) (q (w 0x113403d83df04ca 0xe642278459006e 0x58201bc01d10f6 0xe6403dc4490392) (w 0x21c3ac81d48193 0x4de1cc84470892 0x32409b81cf02c1 0x741cc80370892))) (q (q (w 0xffc2ac8402806f 0xe6400e803702ea 0x1f440fb84768193 0x32422b825107be) (w 0x1dc428e8175057e 0xe6400e80370392 0x4de11782548193 0x1dfc15f825107be)) (q (w 0xe6422b845903aa 0x7401b80090006 0xe6406481610192 0x99415440c9803a) (w 0x21ec20182bf04a2 0x1b7c22680370006 0x21e209cc3990192 0x112422c813902ea)))) (q (q (q (w 0xe6400e80370192 0x10341ed8250803b 0xfb412587a0806f 0x1b7c22c80c9806e) (w 0x209c28e81c90892 0xfc0bc81750f8e 0xe641e0815b0006 0x133a09cc01d0d36)) (q (w 0x11240be8087027e 0x95622c8813088e 0x72c267813f02f9 0x72e2238449010e) (w 0x9540e5845b0191 0x56c0c183fb0a3a 0x7434d83990782 0x12fc24240c98272))) (q (q (w 0x4f4116817c84d3 0x12fc403819484eb 0x7c40f68071038e 0x11ac2a2849505be) (w 0x17042e785bd041a 0x49434d83c30862 0x170c2ec844f02ce 0x48412a81cb04ea)) (q (w 0xe6400e83c10272 0x1504106846a8517 0x173432b83610a02 0x4fc2678883064e) (w 0xc2413a85c30516 0x1764227845b09f2 0xf0409082550396 0x7434d83c30732)))))) (q (q (q (q (q (w 0x3243e382950272 0x143da88268397 0x14740b883370656 0xf0434d815b0396) (w 0x133a12ac399003a 0xa7e043828b8a1a 0x944153881704a9 0x112436f846307be)) (q (w 0x3243e38139053e 0x56c0e5851d02e6 0x7434d83990782 0x140e888268193) (w 0x113212ac3c10516 0x5c40b982550192 0x56c09c81cb0a3a 0x7434d83990782))) (q (q (w 0x4f411781d48193 0xabc42841398242 0x324201801d04aa 0x20d209ec5c10732) (w 0x7b4017816d041e 0x14bc24a82df032a 0x19c2b381a9083e 0x170409e81cf0b86)) (q (w 0x118c22481c30272 0xfb4126828d0522 0xfbc2e785bd0bb2 0xf040ad81250786) (w 0x1754202801d0d36 0x10540c381850242 0xe6406483ff057e 0x4e41ef88588273)))) (q (q (q (w 0x32415f801d0d36 0x1b0c01b41398732 0xffc00e869b0272 0x1b7a09cc3990192) (w 0x215c01b851d039a 0x7434d83c102b6 0x4e41cc80c907fe 0x93422b8766827b)) (q (w 0x6a61ef825082e3 0x21c223817109f2 0x32415f801d0d36 0x21e09e81390732) (w 0x1b7c12883df0fb9 0xafc09e80870892 0x7434d80c907fe 0x80c1a8401d8732))) (q (q (w 0xe4435384da810f 0x18a41ac858a8193 0x4f614683ec8273 0x5c61a6828908cd) (w 0x72e17a8307109d 0x1df20e6c01d0bad 0xf9420941cf8496 0xd34144847684ab)) (q (w 0x8b411a85c48517 0xa9629382da853f 0x1d5a154c8110ad9 0x2141b542b98676) (w 0xd0e006855a8587 0x1f521b5c38710a9 0xe1c3f243c186fe 0x116e086883a87c3))))) (q (q (q (q (w 0x13ba08ec11d04a9 0xdfc27b4255874a 0xf461d183d0895b 0xf2a094c1070251) (w 0x9d410243cb8746 0x9d61bf87d8840b 0x18a1bfc3810ed1 0x1122031c0010932)) (q (w 0xeba24cc6df08c6 0xaac39344e98722 0x8c1db814689db 0x51e12b83b08047) (w 0xede1dd87d107d9 0x1a2a1eac7cd07a9 0xafc20a43ed8556 0xf1433f44ef87fe))) (q (q (w 0x3400744f78cee 0x1982007c0070016 0xa641fb450188a2 0xae148802a8a1b) (w 0x452297c3690699 0x1516003800b001a 0x11822acc00d021d 0x4e430d4337866e)) (q (w 0xd8e19c83628273 0x111a230c3c508d5 0xc8c010455b8646 0x37615880dc8bf7) (w 0x1722131c26305ad 0x742e946a784ae 0xfc398401d8bae 0xdc4394403b8076)))) (q (q (q (w 0x160a394c36f0d7f 0x113c098475986e6 0x161407b85828ed3 0x1d642c9838d0706) (w 0x1df607b838c8ee3 0x1dc436a83790b05 0x1dc43ac874c8ee3 0x3400381108e9b)) (q (w 0x2c00385e88eb3 0x4bc30c4771801a 0xf9423b477f8c9a 0x1ed61ec87e08f0f) (w 0x15ba239c3c308e5 0x1cbc01047cd90ba 0x29404a85908e5f 0x1d1e09787468fab))) (q (q (w 0x1f661c083830b91 0x16342e280970c5d 0x162c04b861a8fcb 0x2542ca40978faa) (w 0x1c2724811825e 0x11f2272c00b001a 0x4bc33d45338a66 0x13c2eb483b8c52)) (q (w 0x13c2ec48498afe 0xbe421648518b02 0x2166143868490ab 0x1bf242ec0a503e1) (w 0x1052435c195005e 0x86405d42c98592 0x86600480030436 0x21de2ca80f10ba1))))))))) (q (q (q (q (q (q (q (q (w 0xd3a3cbc20d0f2d 0x3e41c6487980fe 0x15cc02785ca90f7 0x5b243fc60510fb) (w 0x1ae41d84881805e 0x220644081948d73 0x4d242fc45110bd 0x83c24640198032)) (q (w 0x83e03085ca826b 0x220e2358479083d 0xfca442c3f905b5 0xab43f348878a4a) (w 0x22261fd82da8fcf 0x1002445c21b08e9 0x10b2446c40d0546 0xde417e488f860e))) (q (q (w 0x15cc2d68891871a 0xe32449c0ef01e6 0x1b7c195489581de 0x1e043644897889a) (w 0x226e17e838c9133 0x12f244ec0a108fd 0xe4a44fc20708ea 0x113c24548a18a22)) (q (w 0x228e1f1885a8917 0xebc1d9827f07ad 0x2296183838c87af 0xc2a44ec09b1139) (w 0x172a453c05b00aa 0x14c2b948a9812e 0x22b617a842c9157 0x10ac21684110fd5)))) (q (q (q (w 0x104417f83048823 0x6e40db84a285ff 0x22be1c8843e860b 0xe443c1852307ed) (w 0x123429083d69163 0x22d611a86569167 0xbdc45bc1010719 0x22ee07b88449173)) (q (w 0x21ba1bbc1d106ed 0x1b5a2a3c3c50a8e 0x1b241c648bd846a 0x11442dc48bf86f2) (w 0x130e26181c69183 0x34238bc1a50e2d 0x130a068c001093a 0x8fa24ec10b00ea))) (q (q (w 0x1c420d5c2090356 0x11140b044c384ae 0x1842cf44438886 0x230e027857c888b) (w 0x2022462c04f0ac9 0x18432a48c780b6 0xf940dc842c9193 0x20142e148cb85f2)) (q (w 0x1c2c3fe858a900b 0x23362f780d08ffb 0xcec04b80990b09 0x215e0b988568677) (w 0x108a3acc00b0eb1 0x95c064452b8a56 0x8342b648cf825e 0x1842ea48d18b02))))) (q (q (q (q (w 0x235603085c491a7 0x13c2b748d78c5a 0x236e030862c91b3 0x11da46ac8d50051) (w 0x9f412e48dd87b2 0x9f635a85b684bb 0x229a46fc1dd0685 0xf7421648e180ea)) (q (w 0x238e0d3879687bb 0x86e10d845908e9 0x201a0a3c12f028d 0x101c32848e5894e) (w 0x83432a48e78c9e 0x6043ac48e98c32 0x4bc274415f82be 0x13a603085d28303))) (q (q (w 0x1732475c0610ba1 0x118431e48ed80c2 0x1942230c6350c72 0xd0c44b48ef91a6) (w 0x235646a862c91e3 0x23c2461c8c30ba9 0x1932006c00d0a8a 0x1f9c36848f180c2)) (q (w 0x1ab409e85430f6e 0xede1db826b0122 0x1e00580070ab1 0x1532295c3c50a55) (w 0x58c0154559880e 0x58e0c382c88057 0xf52164c1e30675 0x4240b5433b8746)))) (q (q (q (w 0xf56086885e82d7 0x2242356c24d1145 0x190c46647b781fa 0x1f9e1c288ce8c87) (w 0xf5242fc38110e9 0x6dc17f43d5874e 0x21d60c1875885ff 0xa2353c6a70ba1)) (q (w 0x1442be48a38466 0x219442c838c919b 0x95612a847a919f 0x20ac41c815b076d) (w 0x1f3c12840918122 0x1f3e46485d8876f 0x18b4464c0510add 0x23d608884ee91e7))) (q (q (w 0x652255c0b30955 0xfc16d48f7834e 0x12061558480807f 0x88a07ec0fd01c1) (w 0xc4445742238bba 0x46c08984988bbb 0xa543c44113822a 0x22be129879c8f13)) (q (w 0xd4418c82670e71 0x1922133c0b9069e 0x1ce63ec85cd0712 0x1ec412847d9846a) (w 0x1b5c354836f0daa 0xe2432646a9846a 0x3c42c747b18ba2 0x99e13386a891f3)))))) (q (q (q (q (q (w 0x1aa62ea83890ca1 0x22d247dc101109d 0xe0c2e848fd84ce 0x1fa439c48ff8cce) (w 0x8d447e80b904ce 0xe1c38484ce8173 0xddc05c822d0c5e 0x99e45e82350736)) (q (w 0x22f413380b90901 0xdde100844c84cf 0x1c26191834f0646 0x17a626783890bd1) (w 0x1004225828b0fb9 0xdbc128820103fa 0xd3c08a82b10076 0x1c241cd83710bb6))) (q (q (w 0xee05c82670646 0x99e267838309f9 0x133e33583830ba9 0x13f630383830b81) (w 0x16222e0c6d505a9 0xddc384c31b0696 0xec45a80b70e72 0xc6c1a585c086ef)) (q (w 0xf1410b86a28b83 0xce436a87908d47 0xabc2e082010896 0x99c39c83770736) (w 0x22d405b80b90166 0x115c3a540b78076 0xdde1c186308403 0x176c133831b00c9)))) (q (q (q (w 0x22d405b872d0172 0x22d405b834f0076 0x1f0c36a40658076 0x22d405b80650bb7) (w 0x15ba032c2350076 0x1943ec40b78d32 0xe1c14f403b8076 0xdb2032c22d0c5e)) (q (w 0xc741a7432d865a 0x1ea4098431d8e5a 0x152c34886f70e1a 0x8b42f2436d8722) (w 0x12ae03284ab0172 0x179633483830ba5 0x99c059855f0639 0x19425587390172))) (q (q (w 0x19436a87368167 0xdb61b687b284cf 0xdc405982ad04cd 0xe24329426786de) (w 0x174c1c4864e8957 0x12ae25585d68abf 0xdb218cc31908cd 0x1da423a436d88a2)) (q (w 0x1b9c40c81fd0a6e 0xec25583910d52 0x4c20fec7b10abe 0x102298c47b0a62) (w 0x864005804302de 0x14c42278475020a 0xb0c1b480af03fa 0x20f41f3838d0612))))) (q (q (q (q (w 0x1fb43fd83c302e2 0xdc41288373080e 0xdb4376836f0166 0x1aa42af803b0956) (w 0x2e13380650f62 0xe7400582b10f3d 0x175a005c0b30076 0x1ba2020c66d0706)) (q (w 0x133c47f806506da 0x2c2f2803b0082 0x5be1b1874a8087 0x19439c84530086) (w 0x1052021c03b0016 0x1c541fe82e9107e 0x1ce402182af0f22 0xec1ce80b30016))) (q (q (w 0xee269858e8017 0x1952005c2350015 0xee1c2864d0076 0xa841b781cf04a1) (w 0x2e4240865705ea 0x14ba021c6570016 0xdbc128870f04be 0x2e021800b06e2)) (q (w 0xa7a021c7090699 0x14ea032c22d06ee 0xb7412f873f058e 0x2e00580648167) (w 0x2a032c3eb05b5 0xa941a7400b846a 0x7f61c285aa8173 0x169a10cc22d0b4d)))) (q (q (q (w 0xa7e39c826786e6 0x18c2005c22d0016 0x2a150c62d0702 0x1ca432b400b846a) (w 0xac611a800b0dae 0x1e9c40b81151055 0x17b400542c384d6 0xdcc10c42b18562)) (q (w 0xefa10cc2b10fb2 0x944132828d010e 0x1b5c39c837106de 0x76a158c2190016) (w 0x2c3d385430be2 0x17c432b41db8432 0xac410c81db06c7 0x2c3ca86d483b7))) (q (q (w 0xd8c0ed82190562 0x2e11a82190562 0x2c2e183890c31 0x8661e183bc83b7) (w 0x7ba158c20d03b5 0x1a8c3104363811a 0xdde00586250b16 0x2c2e183830c39)) (q (w 0xabc37c82c28703 0xe0c2e243898da2 0x8341c043838c62 0x13f41178382877b) (w 0x22a21f5c12f0707 0x14c43d844818592 0xc2422783df080e 0xa2c23a84770d52))))))) (q (q (q (q (q (q (w 0x12ac15886ed0fe2 0x86423544d3840e 0x154416f854103e2 0xd443d9808d0aa6) (w 0x76c2df82650d52 0x1d4a10cc4510abe 0x11aa297c37102e2 0x4c437b853d0f4a)) (q (w 0xdb4354852f0612 0x157c3d8845106e2 0xdc41b782510432 0x6f4117829e8263) (w 0x87c090804900ce 0xdcc1b8800b020a 0x11d406380bb0006 0xc241928531089e))) (q (q (w 0xa441f384070f62 0x1aa41ef8171107a 0x4c437687f10e86 0xe7c255800b071a) (w 0xdbc128855f09a6 0xe743cf404986e2 0x11dc1b483df0263 0xac437687f10516)) (q (w 0x1241b7837104a2 0x6c0a141bd840e 0xefc14986f30332 0x11aa00dc3db085a) (w 0xb7c29e81f10f32 0xe3c21c85390dee 0xda4046801b0f3e 0x9941a683510612)))) (q (q (q (w 0x1a5c23d401b8016 0x1efc3588405033e 0x3bc1a6802102e2 0xf0c3e2842c8043) (w 0x154426b854108d6 0xff4202847b0aa6 0xe34077802106d2 0xdbc12884510036)) (q (w 0x214a010c1db06e2 0x1d1c0a1c29f045e 0xd3c1a6808d04a6 0xf140ed879f06d2) (w 0x1ec41ce80210d52 0xdc412881db0036 0x11440de804906de 0xda43cf401b8956))) (q (q (w 0x1d0c1ef8171073a 0x94400d86ed0fe2 0x6e024836f06e2 0xdbc1b881c104a1) (w 0x31c434401b8036 0x207c27c807f0516 0x944467834f0016 0xdcc191836f06e2)) (q (w 0x17a406e829e8043 0x1efc1fc873100fa 0x841cd85fb069e 0xdc4128868504ca) (w 0x12600d832306de 0x14f40f7877908d5 0x1c3428c869105be 0x1f60ed82b1078a))))) (q (q (q (q (w 0x81c389812f0285 0x1aa403e86ed0516 0x234010838f0092 0x1ec412981db069e) (w 0xdc4128868504ca 0x8600d832306de 0x6c01085ff04a1 0x86200dc36f06e2)) (q (w 0x131a010c4ab073e 0xefc3cf8125071e 0xd3418481db0042 0x157a010c4ab08a2) (w 0x1ec41ce836d0f3e 0x1bb41b4820d0042 0x1b043fd834d011a 0x1b2435481db0956))) (q (q (w 0xdc41288287051a 0x6c2f8801b06de 0x8442c82508043 0x6e1b783710036) (w 0xdcc2d683870b3d 0x17c416e401b8036 0xbd42f680b28043 0x12600d87390cae)) (q (w 0x133c048836d11fd 0x1ba42f2839f0092 0x6c32b87390082 0xb1c368873e80fb) (w 0xfac0f840b3857a 0x101423d855305be 0xef447f873f011a 0x94419a8389069e)))) (q (q (q (w 0xe0432b82f50166 0x6c39c86e908a2 0x50e15e879e81bb 0xe041de87470705) (w 0xd3404682530036 0x50c1288335069e 0xe2447f839d078a 0x1f406e84cf0dd2)) (q (w 0x10432b873908a6 0xb4c09841438036 0x1b5419a834d0a86 0x114c03e80dd0286) (w 0x6c02087390cae 0x113c152844680fb 0x179420383bd0a7e 0x17b447f83c50736))) (q (q (w 0x133c32b873900fa 0x1b8c00d86e90092 0x12600d87390cae 0x1b5418d85430eb9) (w 0x195c03e87390092 0x4bc27e40498036 0x94444286c281bb 0x1241c480b30e7e)) (q (w 0x6c32b873900fa 0x13e4293879e8167 0x135c35a41438d86 0xe0409783af0a32) (w 0x133c1e283bd01de 0x50c1c783830036 0x1ba41c488ff0166 0x1ce4024865700fa)))))) (q (q (q (q (q (w 0x1cb2059c38d0036 0x1f4059825f0086 0x10e00d87390cae 0x10040f9817901b9) (w 0x144c28c840505be 0x70c40d83c50e1a 0x112c47f825305a6 0x2341c78399069a)) (q (w 0x133c0a1831b0672 0xbbc36a85db0e5e 0x10c17082e905ea 0x195c374807d0092) (w 0x10e00d83810e72 0x11d4024c3390eb5 0x6c0218739040e 0x7c404680b880fb))) (q (q (w 0x4bc1d7851905be 0x6c32b83810e72 0x1041c8807d0706 0x1fb41e185e511fe) (w 0x195c39c80430bda 0x1b0c3ad40418036 0x1ce42f6839b0082 0xff2020c01b0cae)) (q (w 0xce412882bd058e 0x234129874680fb 0x94419a834f069a 0x1f423a82070aba) (w 0xe7447f838109fa 0xf0c39c80410712 0x6c32b80430fda 0x87c0da87f880fb)))) (q (q (q (w 0x2ec0158009020a 0xce41a78475018e 0x1f42ae8251066a 0xe3400587ed07ca) (w 0x10c39c86f91016 0x1c7203ec01b0cae 0xe3c12982070386 0x1b0c1a684750896)) (q (w 0x1574128831b0672 0x23fc1c084fd025e 0x195c39c80430712 0x2ce020807d0036) (w 0xd3c23a873d0895 0x8bc128831b0672 0x2c03e80b30aba 0x6c32b87390086))) (q (q (w 0x1f4024874a80fb 0x195c39c80410712 0x2192020c0430036 0x1be405d404981fe) (w 0x114c3f9872d0092 0x1ce4005838d0082 0x1d2a020c01b0cae 0x1b5419a83390a86)) (q (w 0x10403ec2f505de 0x6c32b87390086 0x20a417384908037 0x15942c185b5035e) (w 0xea020c5b70b56 0x3d42b2403b835e 0x2ce11b801a8087 0x16cc20383c50a7d))))) (q (q (q (q (w 0x2e646085b70b6a 0x37600d80b10639 0x18ba08cc11911e9 0x20ec36d41798462) (w 0x66600586290c26 0x6c0dec0f70b4d 0x4620e0c01b0462 0x7041c64115822a)) (q (w 0x18bc1c2862c8233 0x76e0fe85ac8383 0x1a120fec2310035 0x9b43ed4219905e) (w 0x1ee431242918036 0x472149c6190ada 0x1ed41ec83bb02ae 0xa7e0fe82a0823b))) (q (q (w 0xb840d784911051 0x149c2e042a58232 0x9ac2a182c3007a 0xa441c582ef0036) (w 0x1b0c36a403d8232 0xa7c01e839b0232 0xa7c17a85b68563 0x2e433f42bd8232)) (q (w 0x1ff415e8565054a 0xa7c17b82f50016 0x24440580c10232 0xbbc17a82b1073e) (w 0x1b52048c29f0232 0x1d343d580b9866a 0xa7c08c801b0122 0x210c08c40918eae)))) (q (q (q (w 0xa7c03e80908183 0x1d1203ec7570232 0xc043a2409190b2 0x16da158c119054b) (w 0x1f4158c2b106e6 0x1f043fe8040857b 0xdcc3a282fd050e 0x46400d800b06de)) (q (w 0x10615e841700fa 0xaf603e85f10231 0x21643fd40418082 0x104161c1190e8a) (w 0x1061b981db00fa 0x1f2163c2310c71 0xea020c2bd0082 0x1d44021862f0d36))) (q (q (w 0x216414682870eaa 0x4643a286c905fa 0xdcc1b7874d0082 0x20940ca85fc8077) (w 0x1d640df8165024a 0x4440f080b302ea 0x10040ec808b02ce 0xda4192808d016a)) (q (w 0x6c005834d0d82 0xa1c14686c90082 0xbf40218745051e 0x1d341b9811906de) (w 0x6bc25c86f5102a 0x2dc2b284d109aa 0xb8417e82b10086 0x8843fe874d0232)))))))) (q (q (q (q (q (q (q (w 0xdbc22f83730016 0xa841b9803b03b6 0xdcc16181da8077 0x6c118803b0542) (w 0x70c36c83768077 0x234021844b0332 0x176c06087090672 0x1d3405987230daa)) (q (w 0x46417b82f505c2 0x2c3fe803b007a 0x2c10086d48017 0xec17782f5007a) (w 0xdbc3c9400b8232 0x104005862f0572 0x2e08c803b05de 0x4542a182af0261))) (q (q (w 0x1b5406e8291066a 0x46417a82e90082 0x18bc005803b007b 0xec17787450572) (w 0x1d12005c1fd0232 0x46400d80ab0d82 0x7f414f81c10016 0x2ac2ed803c8077)) (q (w 0x6c00582310c5e 0xae2005c1190076 0x46401d800b0be2 0x6e02185828017) (w 0x174a01dc0f30ac9 0xf62e685c906fe 0x160a020c1011191 0x3dc366404381e2)))) (q (q (q (w 0x11643c7407d9016 0xf94207851c8117 0x228a059c42d0856 0x1e8205ac00b00c2) (w 0x2de00587bd0f5a 0x11c2060c3030719 0x3761bc837b0352 0xf7c13284410771)) (q (w 0xdec06e880b076e 0x44603f81f881bb 0x46623883b5088d 0xa2098c8670ba9) (w 0x4641a6416580c2 0xa643b641198672 0x6661e287b882eb 0x15c20dfc3030f15))) (q (q (w 0x5920e0c5c901e6 0x2c34f41658016 0xd4400f882683b3 0x76e1cc82650fa2) (w 0x167a0f0c7fd047d 0x113c26f40438086 0x1e0c2ac837f0a46 0xcd423341f98532)) (q (w 0x11f426b81e083fb 0x2c0fc42218016 0xa3e11888ec83f3 0x169a148c22f0b4d) (w 0x11142d5429f8462 0x2194148850b053e 0xa7e00587828523 0xa862bc812f0ad9))))) (q (q (q (q (w 0x18c2158c87910d1 0x16fc12842b9845e 0xaf6148837906f6 0xb0e316837f0c6d) (w 0x1b0c27c8309045e 0xba615e82d38736 0x202c03e88fb0d99 0x2c17482910052)) (q (w 0x202c364869485d3 0x18401e430186f6 0xa4418082e8807b 0xba615e839b0d86) (w 0x11ac0e383cd04d1 0x70c0388449089e 0x14f426486bd03e2 0x1a7c369820d025e))) (q (q (w 0x8bc303822d0c3a 0x17bc33284310cde 0xc0400586670c62 0xaf41cd86c305d2) (w 0x1ddc1ea42698522 0x14942a5817508f6 0xd8428180d90dea 0x36600584070532)) (q (w 0xaf61bc837b076d 0x18e431e80d90612 0x3661d4862d0c6e 0xba6471886d0be9) (w 0x193c3288619034e 0x13a2180c00b0caa 0x8c4180831d86fe 0x8b400583090052)))) (q (q (q (w 0xa4406c822f057a 0xde406e40d984d2 0x36614880d901bb 0x19bc11682e90c39) (w 0x8bc303800b034e 0x374318866b0cd2 0x366134829101b2 0x21c432640dd85a6)) (q (w 0xc7432a88e70ca2 0x374014869f0a52 0x13e418482c30462 0x9a406c839b0d86) (w 0x18430340dd8016 0x18c4118822f0b9a 0x37606e82bd8c92 0x18e431681f90c6d))) (q (q (w 0x81c1b1883c83f3 0x112423a84710386 0x1534369844f0992 0x239c116800b0c32) (w 0xa1c1c642c38736 0xac41a680ff05a7 0x8c401e8309089a 0xb0c1cd822f0052)) (q (w 0x36406e81f91016 0x8b4005829104d2 0xae401ec26903f2 0x18c4147864881b3) (w 0xf601e80d90c0e 0x8dc1c680410b89 0xa4431683790d92 0x15ac3bd84e081b3)))))) (q (q (q (q (q (w 0x115423c83c510de 0x14f405b84610c6a 0x1e0c34f84ff0a52 0x18cc2f18615041a) (w 0x2c31c863d0c56 0x202c13d8233016f 0xf4148837906f6 0x8e206cc62d01b2)) (q (w 0xdec1bc80b700fa 0x235a05bc80b04f6 0xf414880b7046a 0x2c06c862d0052) (w 0xa206cc22f016f 0x202c11886cd11f6 0x2c14880d9016e 0xe640ed814281bb))) (q (q (w 0x69c1e288828287 0x14a4328864d11d2 0x76e005869f0a7a 0x18843db83c50525) (w 0x14a426888e303c2 0x7e600581a70d3e 0x14ac2bc80f30ba1 0x3bc1c682e105fa)) (q (w 0x76c46981a703f2 0x2dc11887cf0016 0xf406e814306f2 0x2c06c80290522) (w 0x174205bc0b7045a 0x232206cc12f1022 0x1714020838d05fa 0x3042b740dd846e)))) (q (q (q (w 0xa446b805301ee 0xde4005862d01ba 0x6ea060c2911016 0x1ab423b8101081e) (w 0x1b241f186cd0e32 0x60c06b822a81bb 0x1e7c28a82b3082a 0xa1c238834d0882)) (q (w 0xdec47d838d051a 0x202c06e82310052 0xf4060822f06f2 0xb4a06ec00b0522) (w 0x110c158834d0092 0x304405823101ba 0xf6148803d016e 0xf411a823311a9))) (q (q (w 0xf601e822d0016 0x12633c812f0c49 0xaf205bc3390e95 0x2c3cb403d807a) (w 0x37600585168183 0xc1c01dc03b0b3d 0x9da0a1c0ef071a 0x6ee01e846703fa)) (q (w 0x3aa0edc7630ca9 0x2c1b240eb8016 0x7f6005836083f3 0xd2211cc00b068d) (w 0x2c1a242698016 0x9ee005836684ef 0x1a82146c00b05a1 0x2c266428f8016))))) (q (q (q (q (w 0xa4e00585488523 0x1b4a15cc00b08f9 0x2c35b42bd8016 0xb4600584da8587) (w 0x129209dc00b0275 0x2c01442d38016 0xba6005832e8053 0x1ffa064c00b0191)) (q (w 0x2c34e43018016 0xcbe005854c863b 0x22c21a2c00b0be9 0x2c29943478016) (w 0xd8600588e28693 0x11ba1b1c00b0ab1 0x2c11143658016 0x2e005852a8447))) (q (q (w 0x6ea1b3c2330051 0x13ec11c41bb8e8a 0x25c24085c286db 0xdde34382da812f) (w 0x9a211bc2370051 0x109428a43798942 0xa540fe437b85f6 0xe0e02780288703)) (q (w 0x16e21c2c22f0051 0x77c10f43878f6e 0xe260298236843f 0x1dba1b3c04f06cd) (w 0xcea0c2c54f030a 0x1b4075433b82aa 0x18ea036c08f0186 0x3cc2eb80c38462)))) (q (q (q (w 0x22421c5c3870afe 0x16e407a857f01de 0x175a1c5c38b0b36 0x37207dc06101f6) (w 0xe4433f43b98622 0xef621887ec8777 0x11da1c1c22f0705 0x7643eb415d82ba)) (q (w 0xf9e1888268877f 0x88a1f5c1d909a1 0xaec28a43f981ea 0x1bd416842bb87fa) (w 0x10960788764882b 0xa7a21cc4fb04d1 0xc441bf443d887a 0x9ec167826886ff))) (q (q (w 0x110e17c842a8883 0x83a222c29503f1 0x8c443e420f8462 0x18bc11885ca889f) (w 0x1a4c075445f9126 0x11f6030838488df 0x46a240c22f0c5d 0x1edc2c84491810a)) (q (w 0x129610384768943 0x87e238821f08ed 0x7c2255c52505a1 0xbdc3c544b98322) (w 0x16b410584a0898f 0x186c22f83bf0943 0x133e30281a7099b 0x1afa269c1a7077d))))))) (q (q (q (q (q (q (w 0x133c43e44d585da 0x21fa267c60502f2 0x121a26dc62f0462 0x13a60f884df80e2) (w 0xae40d682df03da 0x8bc26744f9877e 0x54c1e944cf8c5e 0x13f607f88be82a7)) (q (w 0x119425e81d90d55 0x5e60bc887c8a07 0x117c18382230ae5 0x120430284cf0cbe) (w 0x136a285c61b041a 0xf0c28144db8902 0x10b40cf84cc8a27 0x198c280850b0a26))) (q (q (w 0x142e26d84cf0cbe 0x186c22f84a1047d 0x144e26684da8943 0xf64289819f111d) (w 0xe74285c4db0a16 0x197a28ac4cf0cbe 0x191c45584cf060e 0x136a28bc4810c0a)) (q (w 0x133c32f851705f2 0x1406280850289b7 0x2342c880270049 0x1b1c0f681f30416) (w 0x15cc22d806b038a 0x16402f80530342 0x9cc0a28195075e 0x1b941ec83e3025e)))) (q (q (q (w 0xf0c280866307ca 0x1984267865f0c36 0x1a9415c82df092a 0x1204302864705a2) (w 0x9e26688aa804b 0x5ec012842d033e 0x133c32f862f02ce 0x136c32384810c0a)) (q (w 0x12040138604828b 0x1a4081802a82f7 0x94001803900ce 0x67c0d2842d0ae6) (w 0x191c240860502f6 0x100c267865f09b6 0x9a012c515028a 0x942408605031e))) (q (q (w 0x1b9433140258c8e 0x186c1e185010302 0x1a943028661099e 0x5ea013c48105a2) (w 0x1974013842d033e 0x133c32f8647004a 0x13340bc402589b6 0x197c216819f0c0a)) (q (w 0x9e24084db099e 0xe6267850b0cbd 0x1ae2034c7350579 0xf0c01282d10d4a) (w 0x196c30d812f004e 0x120430284db0072 0xe5425984c0804b 0x7c41d78071038e))))) (q (q (q (q (w 0x1c5a013c12f03da 0x16b43db857307d6 0x8bc302861b08be 0x238414840398c5e) (w 0x5160f0880d05a6 0x7c401680150939 0x127c26280eb03de 0xe404b814509a2)) (q (w 0x8c411785cb0c0a 0x117c32085eb0cb2 0x18bc01284310c36 0x8fa01cc4bd0cc6) (w 0x146425f84d7100e 0x7b40388027038e 0xe52013c12f03e2 0x13441d7823f11ca))) (q (q (w 0x9c26584c50d4a 0x4bc22f85eb0cb2 0xe437287e307de 0x133c01284310786) (w 0xb140c440278c36 0x9440b9840f0822 0x9c22c84570946 0xf8c1f2862f004a)) (q (w 0x9e26780390cbe 0x11240e1889f03d9 0x15ca0a2c0250c36 0x113a0bcc1a505fe) (w 0xf9425181790942 0x115c267862f0cbe 0xae426882df028a 0x9c1cd81d91026)))) (q (q (q (w 0x18bc012861b025e 0xe4372865f07b2 0x9e3178385099e 0x204c1c78069075d) (w 0x514182844e828b 0x1b941178605025e 0xf0c31780250c36 0xe4267865f004e)) (q (w 0x9e0cf8512804b 0x113c42a820f0c8d 0x9431784cf0cbe 0x8bc3024025804e) (w 0x1dca012c62f004a 0xb0a013c4d10a7a 0x1bf201cc25706da 0x8fc03681510022))) (q (q (w 0x11441974011818a 0x31625583f680db 0x5fa0a2c20d0c79 0x67401f818307f6) (w 0x110c16d82dd0046 0xbe411981b510aa 0xfe10581f08047 0xf9a0a8c1a70e65)) (q (w 0x69c328417984ae 0x5de0bb83fe82f7 0xcea0bfc8990309 0xd9c2b741898506) (w 0x67604c8238832b 0x10b20dac8f90b91 0x93c05141c787ca 0x78612682008147)))))) (q (q (q (q (q (w 0xdea0a9c3a302a5 0xb4068420185ea 0x83e10685c281a3 0x109a088c1110895) (w 0x103415d842b02be 0x85c31e415f857e 0x74c22642178b1a 0x39442f41d3864e)) (q (w 0x9ce10785d88473 0x1a0a0a2c1450c29 0x100a141c625041a 0x180a15dc3fd10ea) (w 0xf64051878f0e56 0xb1646c80288147 0x1ea0d9c1b3038d 0x71e15d807b88b2))) (q (q (w 0x1622182c1bf0e89 0x9ac2a18327866a 0xd9e423803a8677 0x167a09dc3110275) (w 0xe3c3cf436d9016 0x1a9414683ad052a 0xe44386437b8d96 0xd6401343ad84ae)) (q (w 0xf9e079856c804f 0x16ca1f5c0f30ae9 0xff62db85bb063a 0x1fc2206c2e70dfd) (w 0x52c1d744118862 0x7d423a414b82aa 0x89c22b831f0896 0x7d615582f10d1a)))) (q (q (q (w 0xe6413288170fa1 0x57e3e5815e85e3 0x109e31b83910c69 0x7c2216c8630c45) (w 0x144409a83650682 0xb4435283af072a 0x175209ac2b905be 0x170a1a0c57d01e6)) (q (w 0x13f42b1439587ce 0x108a1f3c0f101e6 0x67c1df4415882a 0xfae1f585cc8893) (w 0x113e2ce80f10bb1 0x11660b3819f0691 0x2364240c1011121 0x8cc01485c50b4e))) (q (q (w 0x1286116849f846a 0xdea251c0e503f1 0x1dac2d983c504ae 0x13fc25182990b6a) (w 0x167c2dd829f05a2 0xba42da437b8b6e 0x1d2c238876b0786 0xb8419c833506f6)) (q (w 0x6fc1c688610b56 0xec02180ef108e 0xdee0a185b70b5e 0x1234270845508f5) (w 0x107c1e781d90a96 0x95222ac1d90a52 0xf442354255842a 0x1b42a5825508a2))))) (q (q (q (q (w 0x11442d485a103b2 0x16b41b883b684ab 0xc24187830d0b5e 0xcc428883930602) (w 0x16c403683d1091a 0x11441b185a90b42 0xc74236846902aa 0x76429e430d88a2)) (q (w 0x114420b83fd061a 0x8ec211430d8b76 0x8ee1e7828108d6 0x121425381990725) (w 0x1b542b2814f0b56 0xe34430830505c2 0x168a0a7c5a10b62 0x159402785a702ee))) (q (q (w 0x53c07c81030b3e 0xccc2c18301071e 0x8ec12a833106b6 0x1b4294853d080a) (w 0xd8c2da830d03b2 0x20720a7c5bb08a2 0x21020bbc8270696 0x1fa2003c0070a8a)) (q (w 0x6664158831003e 0x115c1a7811108e9 0xf940ae41118636 0x46608c825082bb) (w 0x424086850d0bed 0x956152838c8477 0x18ea140c22f0c75 0xefa152c627045a)))) (q (q (w 0x2122109c1a10426 0xc3630880c38186 0x16e2152c20b0549 0xc3e362830d0202) (w 0xc3c32980fb0719 0x3ee1868611060e 0x184407d84d30d01 0xe1c2cd82a50716)) (w 0x61c6110186 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,9187564043223227007144),(5,544997684231667760),(6,8966099522201434030248),(7,1116991675178483832),(8,29233222134314316329596796922178171858345584148490),(12,10847144907794660253719),(13,85772108693537),(14,1040418382992457758),(16,14698537158),(17,1085481322133446801),(18,14362787926),(19,124528251687765581783891993),(20,1425454),(21,128103306305670),(27,8892398125847945208020),(28,463919145969901590),(29,86871888756769),(30,133605294268622),(31,1396146123604959254),(32,837758051913687071),(33,86871888822305),(34,113804889907271),(36,8855473083357954695207),(49,193138595101796551330933850118),(50,74962293200719307437891784),(52,359),(54,8121114732),(55,129207314809039),(61,1121529913650462901),(62,16174538909),(67,118210789040295),(69,1121529914053157045),(72,133605361377489),(75,963870386419859479),(81,1121528814138876111),(86,118210788794503),(89,616566986015657720641381187614),(90,12281569311),(91,1121528264047370440),(92,14161682639),(96,66524144861216),(97,16241770610),(98,58830449360938),(100,517972787932479526),(104,3320711189536635502598),(106,1058462474557808840),(108,69519064483545852848431127),(110,6107578394),(111,129207314841807),(117,1288047087694594070),(118,133605361377430),(126,5792971277609987088524),(135,91819019944070),(136,1121529912308179130),(137,1117026308049682566),(138,1080993112984207494),(139,222108060024866),(140,75264598429080214484648136),(141,99515601338502),(142,75264524655623515695136942),(145,194621209362531),(148,31133529501154859706105866),(149,13208413748962376736809),(152,1080992564033462302),(154,164715609238867092016240209026819557736482),(155,9187523510829667803318),(156,9150548930945954291766),(157,36574286205931623916429337),(158,1117024664621293736),(161,132501755625505),(162,136351925583929),(163,108202698242195238399959087),(165,1612345298024603689),(166,7302553858654636807934968194465862),(167,136349911769201),(168,1657386792460615727),(169,4132543606551738720290),(172,136904701657257),(174,136905372598441),(175,8892389113699075989684),(176,9187577560622870315190),(177,16108069005),(178,11677589535),(181,450385254390497290),(182,163834346430474),(183,1121529364230226120),(184,1049465171444646094),(186,13355951674954057736271),(187,40379986168199147558125788063388024966),(188,103367400792108542871592982),(189,1080977165501472815),(190,837765199746654346),(191,1121529914053157037),(192,108203104088588605979025455),(194,1121528813870252205),(196,4427691511731695591458),(198,109411771653782901061181479),(202,102266863484959),(204,8523413693780991590574),(206,12617969311017995788313),(209,13577348635934796931113),(212,1121524415823773900),(213,1441182120080048145),(217,1121528812326477993),(218,927828394858102817),(221,126458267287752),(222,12483567775),(223,13490135185),(224,927828394321231905),(227,9187573052624592257192),(229,132505178193967),(230,1058472916629209118),(231,132506856317129),(233,1094498968694907027),(234,837769598330101906),(235,1089971177462849682),(236,413),(237,1117025762320228430),(240,1121529913986040021),(250,75264598474127206478651599),(252,190221619118106),(253,9187573052624995147950),(254,190221619183690),(256,8892389117548708970705),(258,571983915489858026226276548746),(263,819742001720664094),(265,25841274978329),(267,136351925338169),(268,8966158071747718054092),(269,136905506594969),(271,1121523862779265176),(272,1116992773346951200),(273,30789479956497),(275,986403230916870298),(283,1302574),(284,12765628834200219295775),(285,1630431714076123171),(289,2028466290842674116885172300431366),(292,14942313105852063088706),(298,16175030432),(301,12027664488512367419398),(302,12027736552154121953286),(305,936862535504175239),(307,1794234),(308,1540278906820018198),(311,127007553347719),(313,1116992773749678110),(314,12618090910408166268998),(315,1540279456911474710),(317,1558295504352788506),(318,11806997156850347401248),(320,16241778802),(321,1117024661197946937),(325,1121514518809747640),(326,1504246261309063238),(327,66528171720760),(328,30790016974870),(329,544999334170427496),(331,2028466291749516060052333485178886),(334,12175328513094859710474),(335,416),(336,8486322008206566809616),(340,927841588460568607),(344,7933045807684426907800),(346,8634062630277010899082),(348,432),(349,1058470170803470504),(350,420),(351,129207784546474),(352,136903493353653),(353,428),(354,102266259505183),(355,16107430000),(356,711652309847171095),(360,424),(361,17594266632214),(364,13208918209852317950050),(367,3547447),(372,62129588469840),(373,132505849684173),(374,116562259992721),(376,8966176092743297212554),(377,3547423),(382,14228791441),(383,1121528812594897041),(384,63779392733266),(386,14698094737),(389,14942159955973048975366),(395,12470512453668838203410),(396,8486488680436583743688),(398,544999334170386520),(403,14161666246),(406,8929210537655118545042),(407,950380),(411,134706416476340),(413,15503909071),(416,1080950781652107297),(417,98968060395688),(418,62129588273200),(419,517972787932512298),(420,26391433527334),(432,544997681010171936),(434,66527433523256),(435,932333094400393249),(437,12617969311018801094687),(438,13423067166),(442,14698479773),(443,1085496168627699919),(444,1292580927314640918),(445,8966099491413497143329),(447,517972787127312463),(448,190229135450194),(449,12549611537),(450,1531950),(452,10670956561),(457,194620672491619),(458,819742003264143393),(459,10551929453568162258970),(461,15705358563),(462,16242229475),(463,16242262243),(470,886401642377635721902182555727),(476,63228026216474),(477,9150638968851158327395),(478,16712007795),(479,3758489632),(480,12618090910408166268950),(483,3514715),(485,36573880323514957749043234),(488,36574175498453280275054626),(489,33853797224887238302957602),(490,544999883187970088),(491,891425031574052344718489354278),(494,1085494517749383337),(496,12618090908207934595091),(499,1085453831523016735),(500,9003105606939157643476),(501,981871589849776161),(502,129207314800841),(508,30789479899153),(518,1657386792527716369),(520,136905372541043),(521,1085496168627437740),(522,62129386946608),(524,132506923425997),(530,1288077324264357913),(531,1053968769125081187),(532,1094503917571063974),(534,8634112154473641828406),(537,1080993118353580239),(538,93696068076206599713513494),(540,1932092074401251350),(542,63779392602162),(544,856757873700759480692629520406),(545,1085497266461343889),(546,190229135450138),(548,11878727712),(551,1116979579208007713),(553,1089990971021189321),(554,2454451369135417437959333020500002),(556,97318255058982),(557,445878354550276102),(559,14362001441),(560,113648177709826069249294392),(563,1035946125889749192),(567,1445673074652561430),(569,136901546647657),(574,12550004767),(575,14351864145614343323654),(576,1286289),(577,14499438098204019736582),(578,213311967002658),(579,4206308036808745959442),(580,15089733908562725388294),(581,1666466566462398514),(582,224856839094306),(583,1896072624640409638),(584,950359037580492934),(585,3514655),(586,3547439),(587,15906537672),(588,1117026313418735794),(590,4206154914420542750726),(591,1523895),(592,183),(594,16712007737),(596,3186987),(598,3357699279667662995478),(599,1094504467595583658),(604,11437233557518913232918),(605,3481903),(609,108202661326189092844003375),(611,13892788369),(612,3449143),(617,62126165450784),(618,1040451924674601105),(619,3547457),(620,16174932166),(622,3318087),(623,4206308036808745959447),(626,1035926881885814886),(628,6287829257686186671554329472974882),(630,15772377295),(631,1080993118353195178),(632,3514703),(633,12507189738243388162054),(634,3383639),(635,9150639029324163661929),(636,282284484801071862511349022752),(637,3514711),(638,16174522521),(642,118211594543305),(643,122408203798455938494070850),(644,11437373169657520209951),(654,810742502202261534),(657,3416427),(658,3481963),(659,14161633480),(662,14228742344),(666,3449203),(672,3449209),(674,124806650757288),(675,113652604392412726822797415),(682,1117026313418776754),(683,264949393987743655112111964166),(685,1099011914909573335),(688,1085496717980852429),(708,14228775110),(735,132506856513737),(750,111829881547431942942285874),(752,819754099772031030),(760,14698553551),(772,1121529913046376658),(773,1121529913046393045),(774,1094495119531794579),(775,129206509478033),(801,8043185754948442865670),(834,133605361377478),(835,1085496168627699915),(836,196819561537571),(837,13893189833),(839,1035907085977903135),(845,1094503917638443206),(850,3481959),(851,8486430102296889712670),(855,118211393175687),(857,11142297321521979711530),(858,1441214006924009504),(861,1094477525801844870),(862,1396182408629731366),(865,16309305557),(866,16174932128),(868,16174973137),(870,16174882976),(871,8486484121853924925523),(874,14228791503),(878,3449175),(879,133605831123122),(880,3416445),(881,118211460325577),(885,13208413754460270542886),(887,9187564044874642219212),(888,8633787858466026315806),(892,118211460325511),(893,8486484158686758821927),(896,1116979576859156510),(897,1117021357562339383),(898,114363102060679),(899,1666398390298755122),(901,136349642858551),(904,13208332681418425950255),(906,129207784136843),(907,11806461172968749006865),(909,986406529451647123),(911,14698537120),(912,1058466323049865370),(914,131951059410991),(915,14698537162),(917,15503843529),(918,118211393167510),(922,3449191),(925,9187573055923731357870),(928,968389932388810902),(930,1794248),(932,16711614569),(933,1121530463741853896),(935,1679520),(940,98967590625448),(943,133605831172309),(944,819734300642893855),(947,74962367014719950362837190),(950,1630365194696540234),(952,927840490828922958),(954,13892198475),(957,1657386792259280973),(958,13959946397),(959,8486430115490425069607),(960,1121529914053157077),(962,119861130453138),(963,136905372401833),(964,113812741693515),(966,113813010128967),(967,136905574195431),(969,129206845038792),(973,8670987648019868516461),(974,132505044304017),(975,131957167767754),(976,8966198612941531087050),(977,1080993118353457354),(981,118211594150041),(983,136904701190297),(985,1711434386572714091),(987,10537345169),(989,118210789040281),(990,9150679564477508780242),(995,1094504467595583690),(996,1819520776622514210),(997,1085496717980950733),(998,113262181089327),(1000,127008761258150),(1001,8966180598543021719758),(1002,963853886832238615),(1007,1089990971021205705),(1008,8560329705972183711912),(1010,963872585443115031),(1011,34760565381070958293868591),(1012,118211392749703),(1013,1121528814004502732),(1015,136905439977703),(1017,1094492920844198035),(1018,3911160127231346622474),(1019,828762947891413043),(1021,136905439715529),(1022,136351656902713),(1024,13208990287230585585702),(1025,1094503917571096746),(1026,927841589400092719),(1027,1747451634289860642),(1028,122407096840658888262115334),(1029,1638557),(1030,1819509228327788578),(1031,13758808118),(1032,69518842685763405895426071),(1033,1121529913046163637),(1038,8966135548799832473746),(1039,1094498968963571890),(1040,1094498968963571893),(1041,73450582456316567458594962),(1043,8523413684433464967302),(1046,1612398074918617126),(1049,1058470171944542378),(1050,164383699566626),(1051,34154183757651457591156758),(1052,127008023109782),(1053,9150620988537844391975),(1058,13892845725),(1059,13892845713),(1061,13893189777),(1062,86871082917935),(1063,113260302041135),(1064,1116979578671136815),(1066,1085495067438088337),(1067,1085496717980688557),(1069,132506722140336),(1070,11437373169657520111647),(1072,119860995817628),(1074,14631379100),(1076,7933045807683017572498),(1077,50180385245263533398840790894287929350),(1078,663585),(1079,13577348635934797389872),(1081,8892141388778314014750),(1082,130304208887976),(1083,1035914785915191329),(1085,13959946393),(1088,11143175551486863466534),(1091,1914089222441812010),(1092,1067482318263410859),(1093,136905573703833),(1094,1085496716705767594),(1096,10738704529),(1098,1703969),(1099,8966135553199758000274),(1101,14228390033),(1102,117570471175457090184601610),(1104,224307486441571),(1106,16174547089),(1107,14942159963120948469778),(1110,132506722099376),(1111,132505043869767),(1113,7261399777570449931941734301089826),(1115,13959930001),(1116,13892821137),(1117,13892837533),(1119,16174547101),(1121,1080950781652107311),(1122,85771571027999),(1123,122407096840666035289055259),(1125,1121528812259319953),(1126,1080943082922958879),(1128,1116992772810154000),(1132,102264245444639),(1133,113262180294687),(1134,136905372786872),(1135,134702188298408),(1139,1080992567254687822),(1140,1117005969499996217),(1141,1035914782559559727),(1143,1080977170870698031),(1144,1035941170838364191),(1145,113262181089311),(1147,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x334169807304f5 0x30a07dc2c3078e 0x8440f840c38502 0x6761ac819c8423) (w 0xa06189809d0881 0x1632068c0d101d5 0xe0413142a58462 0x2ec18482c3078e)) (q (w 0x1fcc396822d069a 0x164c01e825f05de 0x163415283731016 0x98e23e858e8177) (w 0x98a05dc0bb0b05 0xdcc40580bb08a6 0x163415285850b06 0x246048803c8177))) (q (q (w 0x942131c4290185 0x30a152c2ed0dc6 0x25405d42ed903e 0x1960e780648177) (w 0x10dc186c44d0185 0x30a187c309071e 0x2ec3ea43138fa6 0x211c182803c86b3)) (q (w 0x10c182803a86b7 0x614045800686c7 0x10c182837a8117 0x3bc1ad845f0076) (w 0xdb21bdc0430076 0x6cc01443818d9a 0xe1e07985788367 0xe2e2b380f10ac5)))) (q (q (q (w 0xe2c07a80f30b09 0xede27b867c8717 0xf3e18884510601 0x9ea197c40b065d) (w 0xa0213dc0cf0536 0x12bc0614281819a 0x1ee1cc807a87fb 0x30a191c3230185)) (q (w 0x111c06141c98392 0x10de22580c28853 0x30a1ccc3990185 0x10c41cf44418d76) (w 0x75e21881d6873f 0x30a18dc31b0185 0xc84061431f863e 0xca619480c28643))) (q (q (w 0x30a223c4570185 0x10c41ce41d183a2 0x112e3af80c2873b 0x30a226c7bd0185) (w 0x1a6c06144538f02 0x11a636180c288af 0x30a23dc6df0185 0x10c43f744a38c16)) (q (w 0x12ae39d80c2894f 0x30a257c7c70185 0x7ec06144b38d0a 0x12f621887fa83f7) (w 0x30a25fc4310fbd 0x183406143e987d2 0x13163b380c28983 0x30a265c8230185))))) (q (q (q (q (w 0x58406144cd9042 0x133e3d080c282c3 0x30a26dc8130185 0x126406144e18aaa) (w 0x13de2ad80c28933 0x30a27fc81d0185 0x225c06140ed81da 0x140e40180c28a03)) (q (w 0x30a0f0c1e10185 0xf406141138226 0x86610c80c2807b 0x76a0b7c43102dd) (w 0x3406141db8862 0xcde2188336801b 0x30a0bfc17f0185 0x10c4196450b8c12))) (q (q (w 0x7d60fa80c2865b 0x30a0e9c1d30185 0xbc406141c7838e 0x46608c80c285e3) (w 0x30a0bbc1770185 0x24406141118222 0xd6e1ad80c28123 0x30a045c08b0185)) (q (w 0xdec061421b8436 0x1ee03d80c286f7 0x221a061c45108d5 0x18d2218c2d10722) (w 0x107a286c6370192 0x18520c4c4210312 0x144e31b86350302 0x15b228ac6dd0579)))) (q (q (q (w 0xe2430c45178712 0x14663db85a48713 0x202c43d82ef0711 0x14642b685a5072a) (w 0xc0c07a856c8713 0x1694077838d1016 0x17f207ac3890b16 0x15b407a822f0446)) (q (w 0xc0e24087fd0c2a 0xbbc30c84810a2d 0xbbe07b838d1016 0x170c24088450551) (w 0x8bc30a438985de 0x4042b6804f0bfa 0xe2617785c30712 0x21121cac3730079))) (q (q (w 0xaa418180ff81fe 0xaa624082ef0b86 0x22ca177c1e50875 0x640f643038342) (w 0xb7c15c401983de 0xbb403f80ec83df 0xe242d2407f8996 0x1e3c0ef80068997)) (q (w 0x10e4161400791ba 0x10e6188843c83bf 0x9da218c4070861 0x17c438245178a2a) (w 0x1e142508081017e 0x69c21140bf8102 0x1466117862a8847 0x2fc193c34b064d)))))) (q (q (q (q (q (w 0x175413984d2817f 0x20443d80bc8697 0x2e405f83270e0a 0x1e12040c0bf046a) (w 0x4bc41b40b986d2 0x2fe10583be817b 0xd3211ac0810a09 0x7bc0f840818102)) (q (w 0x57e2b0815e83df 0xc5a108c0990421 0x77c199807709e6 0xb402e82570072) (w 0x7a41df431785a6 0x13ce19d8640864f 0x18fa282c307116d 0x2940ef452b80c2))) (q (q (w 0x14ac27982450482 0x18aa0efc5190c02 0x77e0ef85c70462 0x180409780690765) (w 0x191412382410a32 0x111c128406983be 0x906165803c83bf 0x1a430b822d0c55)) (q (w 0x91618f850a80d3 0x8120fac1f500dd 0x72609081c909c2 0x9bc36a84470279) (w 0xff415f840f0566 0x77411283430576 0x56c214830d09fe 0xe64002800308ae)))) (q (q (q (w 0x11a20eec2630282 0x116421542058732 0x131415f82fb006e 0x81419582f104a2) (w 0xe6422b812503ba 0x4fc0148003000a 0x111c296400384c6 0xc0b083df038e)) (q (w 0x50422b815b0732 0xcec01e400384c6 0x4f4190850a806f 0xacc16e86d50402) (w 0xcaa09ec15b021e 0x4f400484ff040a 0x8bc0cd8503057e 0xe64413845704c6))) (q (q (w 0xc3209ec0370006 0x4fe131839903fe 0x98c1cc81ff08f5 0x21c1954141827a) (w 0x4f4131813f0282 0x149c18640878012 0xe641ef81c703fe 0x72424c413f82b6)) (q (w 0xe6409f820303fe 0x21c09e845704c6 0x11ec0e8810e827f 0xafc2c482b2821f) (w 0x21c087813f0a06 0xe641318003027a 0x7dc23b844c8007 0xe6415f82510fa2))))) (q (q (q (q (w 0x13fc09b844c810f 0x24280832b010e 0x98414482650566 0xe6415f850304a2) (w 0x21e1cc84690006 0xc189826101a9 0x43e1cc8469095e 0x5f209bc205092e)) (q (w 0x1f84280822d0012 0xfa40ab819711be 0xa2413284cf10b6 0xc1cc824b0fa2) (w 0x21c087818307f6 0x191a001c137040a 0xefa043c58f084a 0x942087c1af01e6))) (q (q (w 0xa9c128413788ba 0x4fe475877e827b 0x50602184810715 0x12720abc2f90df1) (w 0xb7c1cb81f3005a 0x12620adc06905e6 0xc8c001417d8732 0xa0c1c27106a6)) (q (w 0x23a4269419781da 0x203c1be419b8ca2 0x92419883050552 0x2c08b82e305ca) (w 0x187c3148621042a 0x1a43fe81a70bbe 0xd84118863c8017 0x9cc02988d10016)))) (q (q (q (w 0x2e0cd84d300c2 0x1a402f805908fd 0x304038880700a7 0x1a0c14181f103da) (w 0x19cc2fc86250092 0xaf4264819b0016 0x7c444e84848017 0x13240d0819100aa)) (q (w 0x17e433982bd0182 0x1a414186830c4a 0x9404688388337 0x16c0c8815a835f) (w 0x72605282b9077e 0x74603488c701d5 0x23ba0eec24303f9 0x98a0fbc0290462))) (q (q (w 0x7e0c1801f04e2 0x7da06dc0db0c71 0xca431c822f0e42 0x1354461418381b6) (w 0xce41cd822f0052 0xc340c182b5086e 0x2431c84410652 0x18e411880db000a)) (q (w 0x11e02380fc8307 0x3f63a282610041 0x1c9a010c2530041 0x8bc31c41fd86d2) (w 0x12401080c883ff 0x8b433e80fd0cf2 0x1c840ff80290c72 0x7dc0c180db03fa))))))) (q (q (q (q (q (q (w 0xe4433e4021845e 0x2c6058819681b7 0x211432884811199 0x15f20c1c2c70baa) (w 0x17540c181010706 0xd020c1c639058e 0x7de07885990f6e 0xd3a0c1c1830b6d)) (q (w 0x1a42ab40a98152 0x7fe034850683fb 0xc2a000c0690001 0x1a4244420180d2) (w 0x816034847e8407 0xf42112c0690905 0x1a4404422d80d2 0x4a603481288487))) (q (q (w 0x21aa123c0690795 0x1a4453424980d2 0x986034889c8497 0x42131c0690939) (w 0x1a4031401180d2 0x996034845480c7 0xc5a068c06901a1 0x1240f7406980d2)) (q (w 0x8a0f7c6250052 0xab43934023845e 0x9be1f3803a845f 0x9c60528379072d) (w 0x11b2144c1c503e5 0x952154c20d086a 0x85424242ad81f2 0x7dc2db42b5877e)))) (q (q (q (w 0x81424241f78baa 0x6e60dc83dc8577 0x1f82163c3c30829 0x89427142e58732) (w 0x202c25f8394844b 0x53e0a785b685e3 0x1d3a17dc37306c5 0x2114178430b81de)) (q (w 0x2ac3a087aa85e3 0xe3407782f10036 0x6e13380ef0616 0x3bc055c8910b4d) (w 0xbc200dc01b0617 0xc2c01d826701de 0x111c21b401b8036 0x8d4396430b8636))) (q (q (w 0x6e00d8894846b 0x202a011c0230051 0x75c115430d846a 0x50407f836683af) (w 0x1e6c20e431381de 0xd341e183b50b6a 0x14a43a584710472 0xb0c0ec814f078e)) (q (w 0x16bc19a83390b56 0x6fc18282fd06da 0x1d3c01d81430b6e 0x5041c6809105c2) (w 0xbc20a1c31301de 0x3bc1c6814306e6 0xaf200dc01b0462 0x86209ac135091e))))) (q (q (q (q (w 0xb4a08cc119049a 0x5c0644143819a 0x70c1874239802a 0x93609784c303e6) (w 0x9da178c3c10cdd 0x150426486dd0552 0x77e15181de84ef 0xbc2151c2010961)) (q (w 0x10aa13bc6dd04ee 0x29426541b18362 0xbc61f1880a8553 0xa3c235835d02a5) (w 0x178c2c68217077e 0x18f422881d90a7a 0xbf627e85a682a7 0x54e20b83a902a6))) (q (q (w 0xc3e07788a504dd 0x98a0a9c0e302a6 0xd64169829100ba 0x13f410b82330c2a) (w 0x54c0b280570b4e 0xa20a9c0e3061e 0x16320b2c23311b6 0xc7e2b78317898e)) (q (w 0x15bc17c8027062d 0x98a18bc1d9009e 0xb4c148804b009a 0xc860a9862c809b) (w 0x8cc014879d11b1 0x1632195c32104d6 0xc5c0144331804e 0x18f4195862f0466)))) (q (q (q (w 0xcec19043178642 0x9c27a819c8657 0x94c2d384fd0b1a 0x18f430a82f509b2) (w 0xcac18b862f0642 0x6d427e85aa804f 0xbe41c6419d81c6 0x9c077826f033a)) (q (w 0x3ea013c0e302a6 0x12044274153853a 0x11ac20d806c836b 0x3040ec853d08a2) (w 0x18f430a81450c72 0x85a14ec02702ca 0x8cc01484d3098e 0x9c0cac639032a))) (q (q (w 0x9c31c4317853a 0xc4405284ac8643 0xcec14a82530c5e 0x15bc17b884b05ba) (w 0xc8430a8145021e 0xa76318829d062e 0x9c18bc0e303ed 0x96413a432b853a)) (q (w 0xe4c28781ff0402 0xf3c197828104f6 0x13ec1e3845106fe 0x178c316863d0586) (w 0x117c19583110c66 0x9661d4829d0036 0x16bc1f587b70b25 0xa7407880e304b2)))))) (q (q (q (q (q (w 0x6c1dc845e84b3 0x3c418f825884eb 0xa8a12cc29d01e6 0x121c14880190142) (w 0xd8414c81ad01f6 0x18540a286370182 0x15c16f86330c7a 0xa7c291823b0572)) (q (w 0xc0b286310c5a 0x6612c83a90642 0x107a02bc027032a 0x14220b2c3a3074a) (w 0xcec07d862f090e 0x6b42b7884b052a 0xae4060810f05be 0x18f430a81450c72))) (q (q (w 0x96401386330bc6 0x6631880570032 0xdec2b787b70b19 0x3c4079825901c6) (w 0x1edc2c040198032 0x80425b4027889e 0x66133801880af 0xdbc3cf80b90899)) (q (w 0xe6422540b98732 0x8ee07182fa832b 0x96608388f70bf1 0x8661b783710431) (w 0x1d1213dc305109d 0x68c13242818b7e 0xdcc0a741a385c6 0xa8e07f858c853b)))) (q (q (q (w 0x18e016807500c5 0xb8e2d984fd0b29 0xf0c24088ad11e5 0xefc23585a7033e) (w 0x764228853d042e 0x85a17dc63d05fa 0x1024036432185fa 0xa3c2358333048e)) (q (w 0x764180853d0642 0x178c31a8637084e 0x4943fb406d88a2 0x94c18486eb0e0e) (w 0x18bc05787bb069e 0x854205811703fe 0xa4c1038145042e 0x14f439a853508d6))) (q (q (w 0xc740ec82bd078a 0x18cc2f186350c72 0x6417d863d08a2 0x18b418685a6815f) (w 0xcc2092c0af0482 0x1f2210ac4fd05ea 0x8cc01484d30496 0x18e406685e30c66)) (q (w 0x7643178631042a 0x18f405a862d0b4e 0x131c16240cd824a 0x1f9405a862d0466) (w 0x49406682d301c6 0x33c0998262816b 0x5141cb885d0a12 0x6431a86310c2a))))) (q (q (q (q (w 0x124c26480b5015e 0x49431782c3057a 0x19617a8064815f 0xad2057c267015d) (w 0x1541258205101a 0x33612f80d4816b 0x18c2067c72d04a1 0x356316863502f2)) (q (w 0x16cc092c7b710ed 0x85607280ae82f3 0x2bc10a82750c61 0x38c263826e842f) (w 0xa5c00a86ea8467 0xe1a00ac357067a 0x85c1bd8019024a 0x9a092c0af01c6))) (q (q (w 0x38c10b837b01e6 0x39c01c4027815e 0xc3a01cc01b08be 0x39e057831701c6) (w 0x1dec14d80150071 0x764294801b08be 0xaf439a83c50d12 0xb0c1e381f901ba)) (q (w 0x7043db8086802b 0x124c071837b002a 0x49401382150586 0x39c057801b042e) (w 0xe9c1d28546802b 0x14f429480e7002a 0x56092802703b2 0x5407880f3063d)))) (q (q (q (w 0x2ba00ac631015e 0x1a00ac0150476 0x22a003c1850372 0x6b411f402782ba) (w 0xdc408c40398412 0x111c23a40878646 0x2be07786c48117 0xe640ca87cb04a1)) (q (w 0x38e14a834681bb 0x39e030877f03e5 0x96a08cc12f1059 0x294050809b044a) (w 0x16c0e281fc8143 0x49615e84c903e6 0x4bc02d826303e5 0x204067415d805a))) (q (q (w 0x3aa040c25104be 0x33e17982df02ba 0x18f20aec51501a9 0x616097858d0422) (w 0xf0c129868705a9 0x109c28986350e22 0x2a619280a8835b 0x2662c6809901a9)) (q (w 0x18e431e83c50269 0x35609786330bc6 0x18b42b782e705d1 0xeac173828c826b) (w 0x4d42b7829902ea 0x18e4318862d0c6e 0xa3c0f383c0826b 0x10e41c9850f03fe)))))))) (q (q (q (q (q (q (q (w 0x18c422883cf065e 0xb0c27d86390c7a 0x6e60c584aa82eb 0x1f820f3c18b03f5) (w 0x62c08e41fb8316 0x6660c58198823b 0x7ba0bbc18b02ed 0x6c401441ef8316)) (q (w 0x62e0c582e48053 0x1af20d8c01b08bd 0xa3c16f83cd09d2 0x18d409782b906ca) (w 0x7fe10685e30c66 0x8dc108c0150b89 0x169a10bc361042b 0x85c31c807d80fa))) (q (q (w 0x114423042178422 0x83406a81d90a7a 0x85c0d8821507de 0x85c05780d58c6a) (w 0xb7c1568184815f 0xcfc0ee41858572 0x18b4318835506ae 0x614053863303fe)) (q (w 0x7c40858071015e 0xb0c16f83c703da 0x6c4108812f0572 0x83406a8215042e) (w 0x5c2053c63d0c6a 0x2be23b84750916 0xe5c284813300c5 0x171431a8639021e)))) (q (q (q (w 0x41c15c82df05e6 0x178c319863909f2 0x35601787f480c7 0x41e2f186350d66) (w 0x4240b6807100ad 0x7b40f8802f0026 0x15e0d3812f0d66 0x41a0b8c2370b89)) (q (w 0x18cc31c81a70072 0xae424a81d909a2 0x81c0578024820f 0xec4239843c815f) (w 0xd441a782530612 0xae416f81f3011a 0x61601282bd0e6a 0x15bc2c6820b021d))) (q (q (w 0x18e42d388b901fe 0xe3425e816e83bb 0x10602085a682df 0x17140ee862d02de) (w 0x15ba0b7c237014e 0x169c07981ff9122 0x211210ac0ef0b8a 0x41c0b7421781de)) (q (w 0x8f402b422587de 0xb7c24a86350c72 0xfbc0b782250572 0x82c15185a682df) (w 0x7fa087c10f044b 0x7fe02085a700a2 0x7762e281dd0c5a 0x1fc259838f0231))))) (q (q (q (q (w 0x77408382368233 0x85c1bd410787de 0x219405b8792842f 0x5bc10b88bb0e3e) (w 0x2de053810701de 0xe3c0b084471135 0x18d431687cd0986 0xaf439a81b101de)) (q (w 0x41c05b8215046e 0x2de0b780a703c6 0x2b2083c1110101 0x103c01440ad84da) (w 0x22c3f584768053 0x5be40585a68223 0x85e05380b70822 0x8ee08282f1043d))) (q (q (w 0x8ec10d80290019 0x8dc083802309da 0x10640d9838d042e 0x2dc17a80a703c6) (w 0xd6401f858c8047 0xae42b782df098e 0x18d42e2812f009e 0x22ec2d340238046)) (q (w 0x942011c0230053 0x46201fc4110632 0x41e0f182bd0e6a 0x46631a84c30c59) (w 0x3420d9c4110375 0xbcc052805d07c2 0x178c16184fb0572 0x6f42e2405d86be)))) (q (q (q (w 0x26202ec25500ba 0x9412b805d05fa 0x78c31a862d0366 0x8c16184fb016e) (w 0x14142b7405d814e 0x8dc2e280510b4e 0x14605b80230c5a 0x216a04cc1070079)) (q (w 0x11dc22382070892 0x51c1c783c302c2 0x14404c80250232 0x18d431682bd0e6a) (w 0x78c05380b70046 0x22fc2d3402380ba 0x2dc01180ef00a3 0x8c00c85c48047))) (q (q (w 0x3bc1c0405d846e 0x18f41b086388133 0xdcc0ba405d80ba 0x8c1d483ef0b4e) (w 0x176319805d0362 0x8c00c807d0b89 0x2c40bb405d80ba 0x7e1cc801f032e)) (q (w 0x7ec08f81d502f9 0x37422683db0652 0x73411b8399032a 0xca405c40a78032) (w 0xc0ca80a7089a 0x640e68237003e 0x6602e81e30046 0xbba00fc1a7083d)))))) (q (q (q (q (q (w 0x12a40c4888108f2 0x121429484950a6a 0x8240ec82b9057a 0x18cc31c84d3034e) (w 0x8c1d483ef0bc6 0x5ba02ec01908ca 0x852053c0230e56 0x2ac2b740298052)) (q (w 0x18b40ff85c48157 0x172053c237014e 0xe4053848d1142 0x18cc31c81d909a2) (w 0x8c1d483ef0bc6 0x17600c8023094e 0xf0c21140a7842a 0xe341de823705c2))) (q (q (w 0x3bc31c81d90a52 0x129c02e8019014e 0x71a02ec0230032 0x72053c16103be) (w 0x87c11b830511e6 0xa9c12883df03ce 0x6542198159038e 0x641cc83ef0006)) (q (w 0x2c602e81e30046 0x111c1288287004d 0x1ec0b0845702be 0x1741cc80b107b2) (w 0x660f180230032 0x10c43b6803502d5 0x109c31b86390072 0x76426886330c6a)))) (q (q (q (w 0x8e00c829f0a46 0x143201ac0db0cf1 0x18b412b85dd03d6 0x18d431b863102ba) (w 0x1034055405d8032 0x101c014862d00f7 0x76429486370c72 0x8e01180ef0032)) (q (w 0x15ea014c2370625 0x174c2da80f31122 0xb5c31640ab81de 0x94c14a82cf05c2) (w 0x18e4388876d02a2 0x14a431a84270c6e 0x148c15e873503b2 0x8e0118019053e))) (q (q (w 0xcec316804100f5 0x18dc20381d90a52 0x8dc0ee40418032 0x2c6084825880f7) (w 0xd8405bc4070311 0x18dc31c81a70d6a 0x134401183a90bc6 0x6403d81d90a52)) (q (w 0x18e443681508047 0x8c0ec85290c6e 0x4d2011c07b0032 0x120403f856f021e) (w 0x18e416184f103c6 0xe6c011829f0a46 0x18a03fc6350032 0x1fc01282cb044a))))) (q (q (q (q (w 0x78c01185a70b8a 0x18b414c806880c7 0xb40b583f500c6 0x1fc01280a5072e) (w 0xb0c24984070c6a 0x134401c829f0a46 0x178c2d381e303b2 0x18dc01186390c66)) (q (w 0x5aa016c5c50032 0x1db41f983970066 0xea40208123004a 0x124c20385c5005a) (w 0x78c14f85230586 0x18dc011848d0a22 0x134401c85e30c66 0xb631c801903b2))) (q (q (w 0x18b4448840d0add 0x169c01688bb01ee 0x18e420381d90a52 0x922016c0190c6e) (w 0x125402d80338136 0xae409780cf0412 0x18cc2f1863509a6 0x14a40c44041834e)) (q (w 0xd840d384d303b2 0x169a034c3a900c7 0xd142e282e10efa 0x640d386370082) (w 0x8c016840700d2 0x18e400c86370bc6 0x69c43683448047 0x18dc31c802300f6)))) (q (q (q (w 0x22c44d40238032 0x9840e28290805b 0x14841eb81330402 0x1cd42468117090a) (w 0xc0c1df4041857a 0x22ca034c2bd0e6a 0x4bc034c0690412 0x178c31984270c6a)) (q (w 0xaf439a8023082e 0x12c020407b8032 0x22fc080856f0356 0x134401184170b4e) (w 0x119431985e303b2 0xbf42c64015802a 0x171400a80418416 0x18d400c84270046))) (q (q (w 0x95402e4015846e 0xa40d880ef0046 0x5615e8535002a 0x8c03d846500d9) (w 0x6b2014c0150032 0x78c213811905ea 0x6415e87350046 0x5601481b1002a)) (q (w 0x4041ac804d0add 0x8c2d388bf09fa 0x660118041002a 0x68426f402982e2) (w 0xb7c1df81ed03e2 0x3e42e240418572 0x51408880190e9e 0x104103820b0b1a))))))) (q (q (q (q (q (q (w 0x18cc31a8029025e 0x5401181e30bc6 0x112c17586ee802b 0x3bc02880228033) (w 0x1f40114015802a 0x5425380298422 0x1b24013404b8046 0x54014804b08a6)) (q (w 0xbd41bb40158046 0x5600a84ca8047 0x942013c0ff0b3d 0x62014c4110582) (w 0x8d41b640198736 0x76c47382928097 0xb4435283c5075a 0x1460df836c809b))) (q (q (w 0x38200ac49f0029 0xe0202ec08300f2 0x1840ce406d8206 0x1ee218867a80f3) (w 0x19fc1db87030185 0x1f60ec853d0c46 0xcb203dc07b0d05 0x54010867901c6)) (q (w 0x1fe0b980148043 0x52041c4410029 0x34c00a408b81ae 0x30e11580148173) (w 0x52068c3850029 0x8a400a40d38462 0x36e260801481af 0x5206ec4db0029)))) (q (q (q (w 0x74c00a40e190ae 0x3de38d801481c7 0x5207cc47d0029 0x10b421f401583ae) (w 0x1c604d807100e6 0x133427b846908c5 0x41e1dd867a8203 0x170a087c4310c41)) (q (w 0x146c0a641118182 0x46a08cc2610142 0xdda045c08b0172 0x46e1c880b985b2) (w 0x47e2e884310ba5 0x1892091c1110bb1 0x1752087c623021e 0xaa4169411f823e))) (q (q (w 0xc8c14584668267 0xe3406382b0826b 0x3b417681350122 0x4c16940918646) (w 0x7b406c8290818f 0x34206cc2bd0992 0xa0c42e40ed8016 0x4fa09ac5d50092)) (q (w 0x4fe0d388f70d66 0x3b425d80f511de 0x3441ce843305a2 0x92c197815281db) (w 0x45c02a845109d6 0x59441d86fb091a 0x14a405881a711ee 0x66c16884bb03b2))))) (q (q (q (q (w 0x2e1a5800b0596 0x1bec2e880e50771 0x12ec0d388f70d66 0x34407a81b105a2) (w 0x6c407a813501cb 0x3b415e84c90016 0xfbc03f87590292 0x66a005c16701a2)) (q (w 0x1ec08f810f06c2 0x5e42bc407b80fa 0x47c010804f0862 0x34403d801b00fa) (w 0x39414181ee8037 0x1ec0d880a50036 0x344005810f023e 0x55400f400b82ce))) (q (q (w 0xffc20281170037 0x7f2010c1a702ca 0x1f403d84070036 0x16c035824b0042) (w 0x69c0588165002a 0xd2c29484bb09a6 0x3441ce81d905a2 0x3441a5819b0016)) (q (w 0x5402e80c28037 0x30a010c3ff02c6 0x840a7405d8386 0x2142010c0ef073a) (w 0x344437844f098e 0x3943d9867a81cb 0x101c0d3829f0dc2 0x3960ec852901a2)))) (q (q (q (w 0x1363f3804d0ca9 0x13433d81a30c99 0x1f4203815101ca 0x69c05881650042) (w 0x6c0d880f5026a 0xaf429484bb0992 0x34400581d905a2 0x5403582488017)) (q (w 0x220200dc1670326 0x90c08b4021906a 0x10cc169804d8cce 0xd24359813f064e) (w 0x59402d84d10072 0x2c40ec8529034e 0x6c072c2d10976 0x2c401c816500b6))) (q (q (w 0x14a4268839d034e 0x132c16884bb03b2 0xe406a88f68037 0x170c08fc12f01db) (w 0x6c2de85cf0ba2 0x76416884d10976 0x2dc33b401b87de 0x59c0358014826b)) (q (w 0x4bc359806b8492 0xe40b2805b026a 0x13440d384d30162 0xb4425d81d90a52) (w 0x3240228804827f 0x188c0a8876d0326 0x1884022c42d021e 0x14a414f8523027e)))))) (q (q (q (q (q (w 0xb5c2e4413f83b2 0x51617082cd052a 0x3240a8876d04a6 0x170c2e9812f0de2) (w 0x148c294813f0ba2 0x119400d829f03b2 0x12d440688808037 0xa5407d80010496)) (q (w 0x10cc307866b0f46 0xfbc477805b00aa 0x17542fc804f0afa 0x4fe16884bb0ce6) (w 0x4fc034c03500d1 0x19e402482d10d4a 0x6c2fc86730c4a 0x2c23280d1073a))) (q (q (w 0x6e0b380c28017 0x4bc15084810b65 0x70c00d404981a2 0x3cc02481f311ee) (w 0x12ec07a81b1014a 0x34415e84c905a2 0x23dc10480d48037 0x173c2e8812f00ae)) (q (w 0x3d41f7801b0b7a 0x132416884bb03ee 0x2aa00dc0d1057a 0x8240e2805b03fa) (w 0x12442e88f703e6 0x2940d380f302ca 0x14a407a81b101a2 0x132416884bb03b2)))) (q (q (q (w 0x1e243534049857a 0x3240a8876d04a6 0x17442e986f1025e 0x148c294801b0092) (w 0x6c4068829f03b2 0x2e00581f701ea 0x1e1a02bc1910181 0x232c47840ab843a)) (q (w 0x1394061c04f0af2 0x42c1d180b481ab 0x7c40f6846b0136 0x4bc02d853d041a) (w 0x3440ec82bd0992 0x201c13081f081e7 0x23a432585e70182 0x15403082bd0992))) (q (q (w 0x3ce22880f2828f 0x94c07d845b0765 0x19bc16d82dd052a 0x16040a484ed05f2) (w 0x13c079800f0caa 0x4bc02d806100aa 0x2c1ce80e101a2 0xf4a007c2d10d4a)) (q (w 0xa3c23580f3850a 0x1394228820d0292 0x3c2f986710cf6 0x38420b81d90a7a) (w 0x11b2007c39d0016 0x83429e846b01e6 0x215402985c881e7 0x1af41e181c5029b))))) (q (q (q (q (w 0x14f4264848508d6 0x76415e819f0ace 0x4bc08882230292 0x1c042ec820f0a3a) (w 0x3c2de85cf0ba2 0xe7400580e101a2 0xb6c14a80fa801f 0x2d427682f90c3a)) (q (w 0x13c2b6805b100a 0x177c30f85c30c52 0x3e00580d1001e 0x83405a83a308d5) (w 0x14d40ec853d00e2 0x42c02d8451057a 0x132410681f103da 0x1952038c12f057a))) (q (q (w 0x160412980610f3a 0x1c4083804f0e22 0x3ca038c2d10d4a 0x19ec22880c10342) (w 0x105c03885f30ce2 0xaea083c0d103b2 0xc606282390062 0x714018801703f9)) (q (w 0x1bc409587110876 0x174438085d90ba6 0x1a9408385bd0b9e 0x34415e853505a2) (w 0x5c0328804802f 0x3e00580d1001e 0x7cc10380a50309 0xaf4264812f03da)))) (q (q (q (w 0x55442e40c581a2 0xebc1eb827f04b6 0x2002083c12f0e22 0xd3c1a8833704a6) (w 0x4bc04680a5004a 0x1d241d8411181a2 0xb72095c2d10d4a 0x54e068814f8396)) (q (w 0xe8410488070491 0x81428f84e7020e 0x119420b824b0406 0x18425d805500b6) (w 0x4440f880c5038a 0xaf426482d10d4a 0x31408580d1025e 0x3c07080d101aa))) (q (q (w 0xd2206ac39d0016 0xb4425d81a500d6 0x173c2de88cb0ace 0x72c059406b8292) (w 0x4c035884f10e6 0x174409780e10a3a 0xe74005800f01aa 0x12940f8401381a2)) (q (w 0xf9415e84c90026 0x3542e8851d025e 0x3c1ce80d101c2 0x22bc09540138016) (w 0x139c08383910af6 0x81c12582030a3e 0x3140f8810b038a 0x1a9423284170222))))))))) (q (q (q (q (q (q (q (q (w 0x4bc15e84c905a2 0x13c02a806100b6 0x7f4018406b81a2 0x7c40f980750296) (w 0x32413f811905a6 0x192c2f383910302 0x18402a806b0c9e 0x119420b812f00b6)) (q (w 0xaf426482d10d4a 0x2a415b403181a2 0x14004802b04f2 0x21d40c3801500ce) (w 0xb741bb842b049e 0xbe40db82ff05b6 0x19342bc84e5039e 0xc4030804f0186))) (q (q (w 0x72c08d400581a2 0x174c06882d10d4a 0x72c21740098ba2 0x21cc16783f1080a) (w 0xf0c004884f0b92 0x174c37881810e22 0x1a9429280050ba2 0x3c068801305a2)) (q (w 0x232c40240058016 0x3842f0804f0ada 0xbe408d40098b86 0x2431188050ec2) (w 0x18842e182d10d4a 0xe74068800f000a 0x8cc0ce40058016 0x13240f887fd00c2)))) (q (q (q (w 0x4bc0d880a5057a 0x672004c0f501a2 0x4ac129826f0f3a 0x7c4103800900c2) (w 0x34409782bd0992 0x140d880f5014a 0x3c417140098016 0x264002800b0012)) (q (w 0x13ba002c00b000a 0xe7407240098242 0x19e4097813e8017 0xe7400481670016) (w 0x1752005c0d1000a 0x16f42e785d1023e 0x764268800b001f 0xfbc06882d10976))) (q (q (w 0x23dc07d81288017 0x243d18167052a 0x1d84276860f0c3a 0x170c3128055100a) (w 0xe74005861f0c42 0x34416884bb000a 0x2e13f80a08013 0xf2403080a10249)) (q (w 0x9fc1d181690212 0x32416886a50302 0x1ec0cd8013825e 0x1543fa401580fa) (w 0x82447b81650026 0x13440d386b50162 0xb4425d81d90a52 0x19cc0344013825e))))) (q (q (q (q (w 0x5423280130bf2 0x5616886a5025e 0x69c35a820d0269 0x134400a85f30cf2) (w 0x10fa00ac1d90a52 0x7f40e281f300e6 0x6041e488f70472 0x17542e986f1025e)) (q (w 0x12ec00a85cf0ba2 0x14d426482d10d4a 0x1143124015857a 0x149400480150c42) (w 0x3440ec82d10a52 0x5609783488013 0x132015c411026d 0xc9c32680eb09da))) (q (q (w 0x184249812d024e 0x17cc06882c30692 0xa22022c5d10ce2 0x64402a824b04c2) (w 0x203440382bd0992 0x19c42f980d1008a 0xac44540458ba2 0x16540c780be8057)) (q (w 0x1140b382bf0056 0x24002839d01a2 0x114060867a808b 0x6840ec80f2809b) (w 0x105c0688451009a 0x19ec33885f30012 0x1740624045808a 0x136068801502ce)))) (q (q (q (w 0x94c0e2845b0e21 0x15402d8153018a 0x13416886a50342 0x19e0688009008a) (w 0x92c13081c501cd 0x179c325880d100e 0xaf4264804d00ce 0x344022805500c2)) (q (w 0x82433a8020809b 0x5408483bf0182 0xfbc16884bb025e 0x26c144402181a2) (w 0x54c0a3865480cf 0x19c22d83b304a6 0x15402680210342 0x4bc004805b00c2))) (q (q (w 0xaf426482d10d4a 0x1612010c0d1008a 0x59c10582bf0056 0x1360688015077e) (w 0x1614105805d01b1 0xe7406882bf0056 0x110c17c888880bb 0x7b404f80ae80d3)) (q (w 0x172402981c503e6 0x201c2b3805d00d2 0xe74026819f034a 0x13240978009000a) (w 0x34402282bd0a6a 0x13601085cf0b7a 0x7142b383c30299 0x1c5c235819f100e)))))) (q (q (q (q (q (w 0x9cc38081230d7a 0x16f42e7804d0bb2 0x134409780090042 0xaf426481d90a7a) (w 0x8626580d1008a 0x165404480470051 0xefc103820b0b66 0xa6068804f0af2)) (q (w 0x20340c880670495 0x2400280170052 0x17cc06882bd0992 0xa601085d10ce2) (w 0x1484083839102d9 0x410184b509ce 0x105c033805b00c2 0xbc0848465025e))) (q (q (w 0xbe25283be8003 0x42e981810786 0x132416886a5002a 0x5c0688029057a) (w 0x104a022c0090042 0x68422d83af0786 0x484033805b00aa 0xaf426482d10d4a)) (q (w 0xc0a023c19f025e 0x11c2de85cf0de2 0x1400b8465008a 0xb443528009082e) (w 0x344014812f0042 0xfdc0c980c8800b 0xb6c16e829504a6 0x1494402876105f2)))) (q (q (q (w 0x10b42e1862105a2 0x2401080050c46 0xc3c04c400581a2 0x6c0024009800a) (w 0x12433c40178012 0x1400480170ba2 0x5c02480048037 0x5443ba85c88043)) (q (w 0x174c37887e70eda 0x76429481f70042 0x6c400482d10a4a 0x3d406880170036) (w 0x1b3c1384005800a 0x55c04585b28013 0xb741298009004a 0x13c2bc82f900de))) (q (q (w 0x32c06880610c9a 0x11440794009800a 0x30c33d81d9002f 0x19c400484e50292) (w 0xe7407084170be6 0x12441a7400981a2 0x2d42c0401b8fd2 0x8602785690aee)) (q (w 0xb4c04687150035 0x35c15f401b8196 0x179c05a86550056 0x18400d864b0b1e) (w 0xb4c04d8095018e 0x167200dc0cb01a2 0x4341d080b5098e 0xbe416e82530e22))))) (q (q (q (q (w 0x1a9406381110042 0xb4c04d809505a2 0x2ac32a402981a2 0x163c2f38771016a) (w 0x9400d80290c96 0x31c05280950136 0x344030800905a6 0xe7407080050196)) (q (w 0xa540fc85cc8013 0x1406584031066 0x1a42b3401b873a 0x59c00a819f034a) (w 0x6e2e880d10036 0xb22014c24d04d1 0x1744353802900da 0xfc15940298b92))) (q (q (w 0x1c5406b82bf0806 0x714100402b873a 0x48c139880d03da 0x17c01480250056) (w 0x6c2e4884d00b2 0x13ec1e386a50992 0x4bc16182d1057a 0x242de85cf0ba2)) (q (w 0x1872004c00501a2 0xbe403782db088a 0xb0c30c856d078e 0x242e18061009e) (w 0x2600280cb01a2 0x19e407280390fe9 0x13441f785f30ce2 0x2141a7401b83b2)))) (q (q (q (w 0x23438a87e9022a 0x124c1cb802505a6 0x922014c0cb0586 0x192c2f381a70072) (w 0x6c097802911de 0xb4c063809b00aa 0x14065839d00c2 0xb4425d81d909a2)) (q (w 0xfbc00780d10012 0xb4425d81d909a2 0x2626580d10012 0x3e01c81e90491) (w 0xd4388800b075d 0x4bc16886a50bf2 0x15e426385948017 0x34402780610c9a))) (q (q (w 0x6e06582d3012a 0xc402380010029 0x132416886a500e2 0x34400482bd0036) (w 0x4c0054001800a 0xb4c02a801b0002 0x2400280cb00c2 0xbc091400181a2)) (q (w 0x172416783f7031e 0xf0c378852509b2 0x94c16886a50302 0x174409785d30192) (w 0x1db40a28150800b 0x32412980050baa 0x17442e986f1025e 0x14940ec85290002))))))) (q (q (q (q (q (q (w 0x6068800905a2 0x108414a878d0765 0x101c3b68193031e 0x7642948625021e) (w 0xa7c29182bd0e6a 0x163118621085a 0x186400282f90171 0x188402780610ada)) (q (w 0x1cd4000842d0b86 0x60688009057a 0x19440bd800f0d69 0x26c01288390c96) (w 0x16c1698397011a 0xbcc0ec84d100c2 0x1615c84950162 0xbcc1698397035d))) (q (q (w 0x15c0a340098572 0xdaa005c0610caa 0x92c18a83e104ba 0x2c40b2811709ba) (w 0x82427d84950a52 0x134c16182b903b2 0x12e2007c05b034e 0xae4110801385be)) (q (w 0x68400b40158e16 0x6e240859e802f 0x34410583f90ace 0x5c09140298b0a) (w 0x17640ec85cf0b7a 0x79403b843c802f 0x11e408b80ed0496 0x134c26b84950412)))) (q (q (q (w 0x23bc15c800500c6 0x1842f3864b0752 0x40e58006800b 0xfbc00280d1109e) (w 0x344005800101a2 0x34400d884e800b 0x239c0314005800a 0xea403088ef0bce)) (q (w 0x1e00280d10002 0x4003811d0015 0x1e00280d1073e 0xea42ea813100c5) (w 0x16f400280010017 0x5a00dc0d1000e 0x6c00bc417023a 0x344002839f000e))) (q (q (w 0xcec002c0010752 0xb2c00740078002 0x12042db400f81a2 0x1c012800f1186) (w 0x400283a901a2 0x9a41888642801f 0x1c129802507c2 0x13ec074815309da)) (q (w 0x1400782c30012 0x34402d80550002 0x15d40a180208013 0xa0436280150206) (w 0x3c08e805b009e 0xe7c0cc8025014a 0x34400080050012 0x167c34583748013))))) (q (q (q (q (w 0x3e00282ab0012 0x11e407681e50871 0x125426b806309a6 0x172c00785cd0572) (w 0xea406885d50676 0x42e785bd000a 0x167a00ac3ef0012 0x176409d858509fa)) (q (w 0x1c2e580a30e02 0x1400a800f0b9a 0x2a002c0090002 0x2400280010b7a) (w 0x141cf801701a2 0x41d480d10012 0x2d2000c4a10996 0x7c339400580b6))) (q (q (w 0x50a003c3a3074a 0x12042bd4009813a 0x134c0d380b70b6a 0x3440ec852908ca) (w 0xef417082c68017 0x3bc0fb81a7071a 0xa74007c0d10002 0x49c1168264802b)) (q (w 0x2174197846b06aa 0x5ec32881db0caa 0x2c400380f911d2 0xb7c294853d04ee) (w 0xae40ec82bd092a 0x3d4052800f002a 0x1e406880010362 0xc4c250800101a2)))) (q (q (q (w 0x14401d400f8002 0x406881b50086 0x60008313001e 0x3e13e820b0b05) (w 0x200ac2ab01ed 0xf7c09e400181a6 0x9140ac818b038e 0x33c15c401781a2)) (q (w 0x7e09780408037 0x13c2b884810b55 0x170a010c0d100c2 0x34c25080210052) (w 0xa610584d28043 0xf2015c0010431 0x33416e402f8002 0x82018c6d505b6))) (q (q (w 0x72406840358676 0x82c0e440398002 0xf606880010077 0x11d423b84470351) (w 0xa42ea403f8002 0x18a021c5850b86 0x161c2cb8599080e 0x8201ec0d1007a)) (q (w 0x116000800301fa 0x13c01e800b0c49 0xae424a80b10086 0x34401a8025008a) (w 0x82005c3a90942 0x2c0dc83d90046 0x11ba005c00101a2 0xdd4113800f0196)))))) (q (q (q (q (q (w 0xfb4155806f01a2 0xe24082400f8042 0x1bc007871f05ee 0x36c08a86af012e) (w 0x425082ab045e 0x2f42e8400f8042 0x3c2c285c30baa 0x36c08a86af012e)) (q (w 0x8bc00084a10556 0x3e00580d10042 0x128419180e310d1 0x6c01e40238002) (w 0x10c265800101a2 0xe6c0118025012e 0x2c25080d1001e 0x8e00081f4801f))) (q (q (w 0x84000800f0032 0x6c2ca400f8016 0x406880290033 0x1540948248806b) (w 0x84c0a1849500b6 0x162c310861d0572 0x69c01a85df0c3e 0xac4185403581a2)) (q (w 0x15b430782a50636 0x425080d1009e 0x161401485c2807b 0x26c10482488053) (w 0x1c05884cb1022 0x134c294849500b6 0x128401a81d90572 0x60c01480d1034e)))) (q (q (q (w 0x3c00584a101a2 0x16c02a8262801f 0x34410582d30522 0x406880190002) (w 0xbfc2f040298176 0xd600080dd0946 0x232c01a803d0735 0x344014804f0ada)) (q (w 0x84005800f0942 0x342007c0210096 0x34401d80010032 0x6600084a1004a) (w 0x16142e8820b003d 0x34400c85bd0b9e 0x132c00084a1012e 0x2e250800b001e))) (q (q (w 0x9ac269814f0305 0x154008400f81a2 0x4e4268849b05e6 0xae42ef861f0b16) (w 0x9404b81c903b2 0x2c3fe80d1001e 0x3e00080210942 0x10423c83d50319)) (q (w 0xd8414f80f30a46 0x1764091821303b2 0x173c2c285c3003a 0x3441d4800f0b7a) (w 0x4250800b0ffa 0x543578112801f 0x84000822f0556 0xae400983be8023))))) (q (q (q (q (w 0x50c002401381a2 0x177c30f861d0c52 0x1ff406880110026 0x2d2008c4a10016) (w 0x162c3148093011e 0x4405d85df0c3e 0x46250800b01a2 0x34426980650335)) (q (w 0x3c3fe80110942 0x4601084a10016 0x145c02d80770169 0x187c314813905a6) (w 0x9404b80390bbe 0x2c3fe80d10022 0x16f402040118942 0x170c00080d10b9e))) (q (q (w 0x442e185d1025e 0x34400587fd001e 0x2e06981410942 0xae403080cf0c99) (w 0x342007c0d10002 0x5a008c0010036 0x4e00083990942 0x5601280a5001d)) (q (w 0x20415780830615 0x103c4468401015a 0x5e000800b00fe 0x4e00080130005) (w 0x2c182868f01a1 0x78406f884e8033 0xc14009800101a2 0x8c427401b8016)))) (q (q (q (w 0x2c18280d10036 0x784018802e8037 0x151200ec0130002 0xbc43280a7002e) (w 0x86c00e84fd0156 0x1a3a00bc00b0002 0x2940078011098e 0x4c0688017004a)) (q (w 0x782007c01b0016 0x40c430838d060e 0x3c1c4804f0ada 0x406880130036) (w 0x9ec005400f8016 0x52009c4ed01a2 0x40098003005e 0x1602001c0d1100a))) (q (q (w 0x131c005401386c2 0x13c00988c2802b 0x3c00180d1002a 0x13f426388c4801f) (w 0xc00580d1001e 0xf8c1b640038996 0x9cc07684770baa 0x10426884bb040e)) (q (w 0x174409781d905a2 0x16f42e785c3039a 0xfbc00080d10006 0x21340e040038942) (w 0x3bc06883131122 0x4001800f86f6 0x4bc01980108007 0x16c00380b1026a)))))))) (q (q (q (q (w 0xb4410485290976 0x3440d384d303b2 0x23a425c80c08027 0xaf426480610caa) (w 0x724106867a802b 0xcec42740178022 0x23440e4401b81a2 0x1d840688001009e)) (q (w 0x34200ec0d1004a 0xdc401f401f918a 0x406881c9040e 0x21c18280250ec2) (w 0x86005800101a2 0x81c01281c90b49 0x40c240802d06b6 0x8e005800101a2))) (q (q (w 0x74408b401b8036 0x82400380b10aea 0x12ec249804f01d2 0x132c1df81330a52) (w 0x1c940ec82d10586 0x6c012800d02fe 0x86c3d780210046 0x1e000800b01a2)) (q (w 0x3600e83050015 0x401b80070056 0x29426380148037 0x6c012800b01a2) (w 0x6c00e84cb000e 0x2040484007800e 0x56000824506e2 0x1d8405280110031)))) (q (q (q (w 0x1c1cd8015004a 0x46011800301a2 0x2c06880ff1189 0x460088023005e) (w 0x16c15080a502b5 0x44012804f0ec2 0x1c00080230572 0x404006401181a2)) (q (w 0x44001839b0002 0xd84009400d800e 0x7a009c0d10306 0xbc00984fd098e) (w 0x1c001800d0016 0x29400b40038996 0x12009c00101a2 0x187c314861d0012))) (q (w 0xc01280130bbe 0x3440038011001a 0x144013884e8007 0x3c00580d10006) (w 0x6984a10002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h7 h30 h32 h55 h59 h61 h62 h95 h97 h108 h110 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1379 95),(R (R Z2750 u119 119) u125 125),Z4020⟩,⟨(R u65 Z447 65),(R u34 Z1810 34),Z3318,Z4162⟩,⟨(R u112 Z818 112),(R u112 Z2054 112),Z3737,(R u112 Z818 112)⟩,⟨(R u82 Z1103 82),(R u63 Z2396 63),Z3916,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1443 u96 96),(R (R Z2883 u55 55) u64 64),Z4044⟩,⟨Z529,Z1880,Z3463,Z529⟩,⟨(R u82 Z910 82),Z2100,Z3800,(R u82 Z910 82)⟩,⟨(R u32 Z1187 32),(R u34 (R u18 Z2551 18) 34),(R Z3941 u14 14),(R u32 Z1187 32)⟩⟩,⟨⟨(R Z244 u71 71),(R u34 (R u1 Z1663 1) 34),Z2946,Z4081⟩,⟨Z565,(R u110 (R u98 Z1942 98) 110),Z3559,Z565⟩,⟨Z963,Z2179,Z3860,Z963⟩,⟨(R Z1233 u96 96),(R (R Z2646 u119 119) u123 123),Z3963,(R Z1233 u96 96)⟩⟩,⟨⟨(R u7 Z320 7),Z1778,(R (R Z3016 u114 114) u126 126),Z4121⟩,⟨(R Z718 u94 94),Z2011,Z3641,(R Z718 u94 94)⟩,⟨(R u82 Z1011 82),(R (R Z2297 u46 46) u61 61),Z3886,(R u82 Z1011 82)⟩,⟨(R Z1337 u94 94),Z2682,Z3984,(R Z1337 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1399 32),(R u62 Z2761 62),Z4026⟩,⟨Z497,(R u98 Z1828 98),Z3325,Z497⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3763,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1126 u94 94),(R u63 Z2402 63),Z3922,(R Z1126 u94 94)⟩⟩,⟨⟨Z185,(R u95 Z1487 95),(R (R Z2907 u119 119) u128 128),Z4048⟩,⟨Z542,Z1888,Z3489,Z542⟩,⟨Z924,Z2109,Z3826,Z924⟩,⟨Z1192,Z2594,(R Z3947 u14 14),Z1192⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z4104⟩,⟨(R Z615 u108 108),(R u98 Z1950 98),Z3575,(R Z615 u108 108)⟩,⟨Z970,(R Z2196 u59 59),Z3868,Z970⟩,⟨Z1265,Z2654,Z3969,Z1265⟩⟩,⟨⟨(R Z403 u71 71),Z1782,(R (R Z3092 u59 59) u64 64),Z4128⟩,⟨(R u7 Z735 7),(R u112 Z2039 112),Z3665,(R u7 Z735 7)⟩,⟨Z1039,(R u110 Z2307 110),Z3898,Z1039⟩,⟨Z1349,(R Z2696 u114 114),Z3994,Z1349⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1404,Z2795,Z4031⟩,⟨Z516,(R u98 Z1841 98),Z3335,Z516⟩,⟨(R u82 (R u65 Z862 65) 82),Z2076,Z3774,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u7 Z1135 7),Z2499,Z3929,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u127 (R u95 Z1595 95) 127),Z2912,(R Z4055 u29 29)⟩,⟨Z551,Z1898,Z3505,Z551⟩,⟨Z936,Z2117,Z3833,Z936⟩,⟨Z1212,(R (R Z2619 u55 55) u59 59),(R Z3953 u14 14),Z1212⟩⟩,⟨⟨(R u7 Z309 7),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2966 62),Z4110⟩,⟨(R (R Z643 u14 14) u29 29),(R Z1979 u55 55),Z3614,(R (R Z643 u14 14) u29 29)⟩,⟨(R u18 Z982 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3876,(R u18 Z982 18)⟩,⟨Z1277,Z2665,Z3975,Z1277⟩⟩,⟨⟨(R u1 Z420 1),Z1792,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4141⟩,⟨(R u32 Z783 32),Z2043,Z3686,(R u32 Z783 32)⟩,⟨Z1053,(R u112 (R u110 Z2357 110) 112),Z3906,Z1053⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2721 u55 55) u61 61),Z3998,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1424,Z2871,Z4038⟩,⟨Z522,Z1866,Z3385,Z522⟩,⟨(R u82 Z902 82),Z2091,Z3792,(R u82 Z902 82)⟩,⟨(R u95 Z1160 95),Z2525,Z3936,(R u95 Z1160 95)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u95 Z1600 95) u96 96),(R (R Z2933 u59 59) u61 61),(R Z4061 u29 29)⟩,⟨Z558,Z1905,Z3536,Z558⟩,⟨Z952,(R u110 (R u98 Z2160 98) 110),Z3841,Z952⟩,⟨Z1227,(R (R Z2641 u119 119) u123 123),(R Z3958 u14 14),Z1227⟩⟩,⟨⟨(R u7 Z316 7),Z1764,Z2995,Z4116⟩,⟨Z653,(R (R Z2007 u71 71) u119 119),Z3620,Z653⟩,⟨(R u82 Z998 82),Z2233,Z3882,(R u82 Z998 82)⟩,⟨Z1287,Z2678,Z3979,Z1287⟩⟩,⟨⟨(R u65 Z440 65),(R Z1796 u97 97),(R u62 (R u30 Z3195 30) 62),Z4154⟩,⟨(R u112 Z810 112),Z2047,Z3719,(R u112 Z810 112)⟩,⟨Z1065,(R u112 (R u110 Z2368 110) 112),Z3912,Z1065⟩,⟨Z1370,Z2732,Z4009,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1384 95),(R (R Z2752 u119 119) u125 125),Z4022⟩,⟨(R u65 Z449 65),(R u34 Z1811 34),Z3319,Z4163⟩,⟨(R u112 Z821 112),(R u112 Z2055 112),Z3738,(R u112 Z821 112)⟩,⟨(R u82 Z1109 82),(R u63 Z2398 63),(R Z3918 u14 14),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1445 u96 96),(R (R Z2884 u55 55) u64 64),Z4045⟩,⟨Z530,Z1881,Z3465,Z530⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2102,Z3803,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1189,(R u34 (R u18 Z2557 18) 34),(R Z3943 u14 14),Z1189⟩⟩,⟨⟨Z276,(R u34 (R u1 Z1666 1) 34),Z2948,Z4083⟩,⟨Z588,(R u98 Z1943 98),Z3560,Z588⟩,⟨Z964,(R Z2191 u59 59),Z3861,Z964⟩,⟨Z1235,Z2647,Z3964,Z1235⟩⟩,⟨⟨(R u7 Z323 7),Z1779,(R (R Z3017 u114 114) u126 126),Z4122⟩,⟨Z724,Z2014,Z3644,Z724⟩,⟨(R u82 Z1012 82),(R (R Z2299 u46 46) u61 61),Z3895,(R u82 Z1012 82)⟩,⟨Z1341,Z2690,(R Z3985 u29 29),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1400 32),(R u62 Z2767 62),Z4028⟩,⟨(R Z507 u66 66),(R u98 Z1829 98),Z3327,(R Z507 u66 66)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2065,Z3765,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,(R u112 (R u110 Z2476 110) 112),Z3923,Z1129⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1498 u94 94) u125 125),(R (R Z2909 u119 119) u128 128),(R Z4051 u29 29)⟩,⟨Z545,Z1892,Z3493,Z545⟩,⟨Z926,(R Z2112 u97 97),Z3829,Z926⟩,⟨(R u32 Z1199 32),Z2597,(R Z3949 u14 14),(R u32 Z1199 32)⟩⟩,⟨⟨(R u7 Z302 7),(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z4106⟩,⟨Z618,Z1958,Z3577,Z618⟩,⟨(R u18 Z972 18),Z2211,Z3873,(R u18 Z972 18)⟩,⟨Z1268,Z2655,Z3970,Z1268⟩⟩,⟨⟨Z406,Z1789,(R (R Z3093 u59 59) u64 64),Z4129⟩,⟨(R Z747 u31 31),Z2040,Z3670,(R Z747 u31 31)⟩,⟨(R (R Z1044 u22 22) u29 29),(R u110 Z2309 110),Z3900,(R (R Z1044 u22 22) u29 29)⟩,⟨Z1355,(R Z2697 u114 114),Z3995,Z1355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1411 32),(R (R Z2804 u114 114) u126 126),Z4032⟩,⟨Z517,(R Z1850 u108 108),Z3337,Z517⟩,⟨(R u82 (R u65 Z864 65) 82),Z2077,Z3784,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u7 Z1141 7),Z2511,Z3930,(R u7 Z1141 7)⟩⟩,⟨⟨(R u1 Z212 1),(R u127 (R u95 Z1597 95) 127),Z2920,(R Z4057 u29 29)⟩,⟨Z554,(R Z1900 u97 97),Z3517,Z554⟩,⟨Z937,(R u34 Z2119 34),Z3835,Z937⟩,⟨Z1215,(R (R Z2620 u55 55) u59 59),(R Z3955 u14 14),Z1215⟩⟩,⟨⟨(R u7 Z310 7),Z1746,(R u62 Z2971 62),Z4111⟩,⟨Z650,Z1985,Z3616,Z650⟩,⟨(R u18 Z983 18),(R (R Z2222 u111 111) u123 123),Z3879,(R u18 Z983 18)⟩,⟨Z1280,Z2670,Z3976,Z1280⟩⟩,⟨⟨(R u1 Z421 1),(R Z1793 u97 97),(R (R Z3119 u123 123) u128 128),Z4145⟩,⟨(R u32 Z785 32),Z2044,Z3706,(R u32 Z785 32)⟩,⟨Z1058,(R u112 (R u110 Z2359 110) 112),Z3907,Z1058⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2722 u55 55) u61 61),Z4005,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1436,Z2872,Z4039⟩,⟨Z524,Z1867,Z3432,Z524⟩,⟨(R u82 Z903 82),Z2093,Z3793,(R u82 Z903 82)⟩,⟨(R u95 Z1166 95),(R (R Z2537 u97 97) u114 114),Z3937,(R u95 Z1166 95)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 (R u30 Z1617 30) 32),(R (R Z2934 u59 59) u61 61),(R Z4062 u29 29)⟩,⟨Z559,(R u98 Z1932 98),Z3540,Z559⟩,⟨Z953,Z2170,Z3854,Z953⟩,⟨(R Z1229 u96 96),(R (R Z2642 u119 119) u123 123),(R Z3959 u14 14),(R Z1229 u96 96)⟩⟩,⟨⟨(R u7 Z317 7),Z1768,Z3001,Z4118⟩,⟨Z663,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3632,Z663⟩,⟨(R u82 Z1000 82),Z2239,Z3883,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2679,Z3981,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z441 65),Z1799,(R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64),Z4156⟩,⟨(R u112 Z812 112),(R u112 Z2051 112),Z3722,(R u112 Z812 112)⟩,⟨Z1069,(R u112 (R u110 Z2370 110) 112),Z3913,Z1069⟩,⟨(R u95 Z1372 95),Z2736,Z4014,(R u95 Z1372 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1391 u123 123),Z2753,Z4023⟩,⟨(R u65 Z450 65),(R u34 Z1813 34),Z3321,(R u65 Z450 65)⟩,⟨(R Z824 u96 96),Z2056,Z3739,(R Z824 u96 96)⟩,⟨(R u82 Z1115 82),(R u63 Z2399 63),Z3919,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z139 u71 71),(R u95 Z1484 95),Z2897,Z4046⟩,⟨Z531,Z1882,Z3467,Z531⟩,⟨Z917,Z2103,Z3806,Z917⟩,⟨(R u32 Z1190 32),(R u34 (R u18 Z2560 18) 34),(R Z3944 u14 14),(R u32 Z1190 32)⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1668 1) 34),Z2958,Z4091⟩,⟨Z590,(R u98 Z1944 98),Z3572,Z590⟩,⟨Z965,(R Z2193 u59 59),Z3864,Z965⟩,⟨Z1251,Z2652,(R Z3965 u29 29),Z1251⟩⟩,⟨⟨(R Z400 u71 71),Z1780,Z3071,Z4125⟩,⟨(R u7 Z726 7),Z2017,Z3649,(R u7 Z726 7)⟩,⟨Z1021,(R (R Z2300 u46 46) u61 61),(R Z3896 u14 14),Z1021⟩,⟨Z1343,Z2691,(R Z3986 u29 29),Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1401 32),Z2782,Z4029⟩,⟨Z512,(R u98 Z1837 98),Z3328,Z512⟩,⟨(R u18 (R u1 Z840 1) 18),Z2067,Z3771,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1130,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),(R Z3924 u29 29),Z1130⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u127 (R u95 Z1592 95) 127),(R (R Z2910 u119 119) u128 128),(R Z4053 u29 29)⟩,⟨Z547,Z1893,Z3495,Z547⟩,⟨Z934,(R Z2114 u97 97),Z3830,Z934⟩,⟨(R u32 Z1200 32),(R (R Z2615 u55 55) u59 59),(R Z3950 u14 14),(R u32 Z1200 32)⟩⟩,⟨⟨(R u7 Z305 7),(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4108⟩,⟨Z631,Z1959,Z3579,Z631⟩,⟨(R u18 Z974 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3874,(R u18 Z974 18)⟩,⟨Z1271,Z2656,Z3971,Z1271⟩⟩,⟨⟨(R u1 Z411 1),Z1790,(R (R Z3094 u59 59) u64 64),Z4130⟩,⟨(R (R Z772 u71 71) u111 111),Z2041,Z3680,(R (R Z772 u71 71) u111 111)⟩,⟨(R (R Z1048 u22 22) u29 29),(R (R Z2328 u111 111) u125 125),Z3901,(R (R Z1048 u22 22) u29 29)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2699 u114 114),Z3996,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1412 32),(R (R Z2805 u114 114) u126 126),(R Z4034 u29 29)⟩,⟨Z518,Z1852,Z3339,Z518⟩,⟨(R u82 (R u65 Z866 65) 82),Z2080,Z3787,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2512,Z3934,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z213 1),(R u127 (R u95 Z1598 95) 127),Z2922,(R Z4059 u29 29)⟩,⟨Z556,(R Z1901 u97 97),Z3521,Z556⟩,⟨Z940,(R u110 (R u98 Z2148 98) 110),Z3837,Z940⟩,⟨Z1218,Z2623,(R Z3956 u14 14),Z1218⟩⟩,⟨⟨(R u7 Z314 7),Z1751,(R u62 Z2977 62),Z4112⟩,⟨Z651,(R (R Z2005 u111 111) u119 119),Z3617,Z651⟩,⟨(R u18 Z985 18),Z2226,Z3880,(R u18 Z985 18)⟩,⟨Z1282,Z2671,Z3977,Z1282⟩⟩,⟨⟨(R u1 Z423 1),(R Z1794 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4149⟩,⟨(R u32 Z794 32),(R u112 Z2045 112),Z3716,(R u32 Z794 32)⟩,⟨Z1059,(R u110 Z2362 110),Z3908,Z1059⟩,⟨(R u95 Z1368 95),(R (R Z2724 u55 55) u61 61),Z4006,(R u95 Z1368 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1440,(R (R Z2880 u55 55) u64 64),Z4040⟩,⟨Z525,Z1875,Z3445,Z525⟩,⟨(R u82 Z906 82),Z2094,Z3794,(R u82 Z906 82)⟩,⟨(R (R Z1178 u71 71) u119 119),(R (R Z2538 u97 97) u114 114),Z3938,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 (R u30 Z1618 30) 32),(R (R Z2935 u59 59) u61 61),(R Z4063 u29 29)⟩,⟨Z562,(R u110 (R u98 Z1936 98) 110),Z3543,Z562⟩,⟨Z961,Z2172,Z3858,Z961⟩,⟨(R Z1230 u96 96),(R Z2643 u119 119),Z3961,(R Z1230 u96 96)⟩⟩,⟨⟨(R u7 Z318 7),Z1769,Z3007,Z4119⟩,⟨Z664,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3635,Z664⟩,⟨(R u82 Z1007 82),Z2243,Z3884,(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),Z2680,Z3982,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1801 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4158⟩,⟨Z814,(R u112 Z2052 112),Z3733,Z814⟩,⟨Z1070,(R (R u110 Z2380 110) u126 126),Z3914,Z1070⟩,⟨(R u95 Z1373 95),(R (R Z2747 u119 119) u125 125),Z4017,(R u95 Z1373 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1394,(R u62 Z2755 62),Z4024⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),Z3324,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2057 112),Z3756,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1121 82),(R u63 Z2401 63),Z3920,(R u82 Z1121 82)⟩⟩,⟨⟨Z172,(R u95 Z1485 95),(R (R Z2906 u119 119) u128 128),Z4047⟩,⟨Z532,Z1886,Z3488,Z532⟩,⟨Z922,Z2106,Z3823,Z922⟩,⟨(R u32 Z1191 32),(R u34 (R u18 Z2561 18) 34),(R (R Z3945 u14 14) u29 29),(R u32 Z1191 32)⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1669 1) 34),(R (R Z2959 u123 123) u125 125),Z4103⟩,⟨Z597,(R u110 (R u98 Z1948 98) 110),Z3574,Z597⟩,⟨Z967,(R Z2195 u59 59),Z3866,Z967⟩,⟨(R (R Z1260 u26 26) u29 29),Z2653,Z3967,(R (R Z1260 u26 26) u29 29)⟩⟩,⟨⟨(R Z402 u71 71),Z1781,Z3085,Z4127⟩,⟨(R u7 Z729 7),Z2021,Z3651,(R u7 Z729 7)⟩,⟨Z1023,(R Z2302 u61 61),Z3897,Z1023⟩,⟨Z1344,Z2693,Z3993,Z1344⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1403,Z2783,Z4030⟩,⟨Z513,(R u98 Z1838 98),Z3333,Z513⟩,⟨(R u82 (R u65 Z859 65) 82),Z2070,Z3773,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u7 Z1132 7),Z2488,Z3928,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u127 (R u95 Z1594 95) 127),(R Z2911 u128 128),(R Z4054 u29 29)⟩,⟨Z548,Z1894,Z3496,Z548⟩,⟨Z935,(R Z2115 u97 97),Z3832,Z935⟩,⟨(R u32 Z1202 32),(R (R Z2616 u55 55) u59 59),(R Z3951 u14 14),(R u32 Z1202 32)⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z1739 98),Z2965,Z4109⟩,⟨Z633,(R u7 Z1971 7),Z3613,Z633⟩,⟨(R u18 Z981 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3875,(R u18 Z981 18)⟩,⟨Z1274,Z2664,Z3973,Z1274⟩⟩,⟨⟨(R u1 Z417 1),Z1791,(R (R Z3096 u59 59) u64 64),Z4131⟩,⟨Z777,(R u112 Z2042 112),Z3684,Z777⟩,⟨Z1052,(R u112 (R u110 Z2356 110) 112),(R Z3902 u29 29),Z1052⟩,⟨(R (R Z1364 u31 31) u59 59),Z2700,Z3997,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1413 32),Z2859,Z4036⟩,⟨Z519,Z1854,Z3341,Z519⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),Z2089,Z3789,(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26)⟩,⟨Z1156,Z2513,Z3935,Z1156⟩⟩,⟨⟨(R u65 Z226 65),(R u127 (R u95 Z1599 95) 127),Z2932,(R Z4060 u29 29)⟩,⟨Z557,(R Z1903 u97 97),Z3524,Z557⟩,⟨Z950,(R u98 Z2151 98),Z3839,Z950⟩,⟨Z1224,Z2630,(R Z3957 u14 14),Z1224⟩⟩,⟨⟨(R u7 Z315 7),Z1763,Z2994,Z4114⟩,⟨Z652,(R (R Z2006 u71 71) u111 111),Z3619,Z652⟩,⟨(R u82 Z997 82),Z2231,Z3881,(R u82 Z997 82)⟩,⟨Z1285,Z2673,Z3978,Z1285⟩⟩,⟨⟨(R u1 Z424 1),(R Z1795 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4153⟩,⟨(R u112 Z807 112),(R u112 Z2046 112),Z3718,(R u112 Z807 112)⟩,⟨Z1064,(R u110 Z2364 110),Z3910,Z1064⟩,⟨Z1369,(R (R Z2726 u55 55) u61 61),Z4007,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1441 u96 96),(R (R Z2881 u55 55) u64 64),Z4042⟩,⟨Z528,Z1877,Z3460,Z528⟩,⟨(R u82 Z907 82),Z2096,Z3799,(R u82 Z907 82)⟩,⟨Z1182,(R (R Z2539 u97 97) u114 114),(R Z3940 u14 14),Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2938 u59 59) u61 61),Z4079⟩,⟨Z564,(R u98 Z1937 98),Z3553,Z564⟩,⟨Z962,Z2174,Z3859,Z962⟩,⟨(R Z1232 u96 96),(R (R Z2645 u119 119) u123 123),Z3962,(R Z1232 u96 96)⟩⟩,⟨⟨(R u7 Z319 7),Z1777,(R (R Z3012 u114 114) u126 126),Z4120⟩,⟨(R u110 Z701 110),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3639,(R u110 Z701 110)⟩,⟨(R u82 Z1009 82),Z2276,Z3885,(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),Z2681,Z3983,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1802 34),Z3317,Z4160⟩,⟨(R u112 Z816 112),Z2053,Z3735,(R u112 Z816 112)⟩,⟨Z1074,(R u63 Z2394 63),Z3915,Z1074⟩,⟨(R u95 Z1378 95),(R (R Z2748 u119 119) u125 125),(R Z4018 u29 29),(R u95 Z1378 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
