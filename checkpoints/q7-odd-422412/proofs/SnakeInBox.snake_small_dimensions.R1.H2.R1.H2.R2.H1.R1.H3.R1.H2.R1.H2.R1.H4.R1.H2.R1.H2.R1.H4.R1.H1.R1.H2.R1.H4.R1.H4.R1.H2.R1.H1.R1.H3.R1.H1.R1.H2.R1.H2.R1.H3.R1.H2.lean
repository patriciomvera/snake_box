import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s1872407 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 118761685926086) (lf 1597614) (lf 9518817198302440800262)) (node (lf 18143888220177) (lf 1925227) (lf 136353804124246) (lf 18143888220177)) (node (lf 132503030849709) (lf 3309867) (lf 132503030849709) (lf 132503030849709)) (node (lf 11953940565911115726914) (lf 3187075) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 1204243) (lf 1558296054712647754) (lf 1876150) (lf 1204243)) (node (lf 1368227) (lf 1657386792259289136) (lf 1368227) (lf 1368227)) (node (lf 7852171285) (lf 3342675) (lf 7852171285) (lf 7852171285)) (node (lf 14027399367) (lf 123154966773776) (lf 14027399367) (lf 14027399367))) (node (node (lf 12282175639) (lf 1843297) (lf 16241868914) (lf 12282175639)) (node (lf 3825541159) (lf 1117027413064843444) (lf 3825541159) (lf 3825541159)) (node (lf 8120639529) (lf 3440993) (lf 8120639529) (lf 8120639529)) (node (lf 1695823) (lf 136349643374616) (lf 1695823) (lf 1695823))) (node (node (lf 12550643867) (lf 1908965) (lf 16107044931) (lf 12550643867)) (node (lf 7315234829) (lf 3227907) (lf 7315234829) (lf 7315234829)) (node (lf 1548349) (lf 3457393) (lf 1548349) (lf 1548349)) (node (lf 133605361377491) (lf 1335363) (lf 133605361377491) (lf 133605361377491)))) (node (node (node (lf 188423) (lf 1777753) (lf 1876142) (lf 188423)) (node (lf 6509830169) (lf 1630361895557480490) (lf 131956428636256) (lf 6509830169)) (node (lf 1466419) (lf 3350935) (lf 1466419) (lf 1466419)) (node (lf 1876173) (lf 3416479) (lf 1876173) (lf 1876173))) (node (node (lf 14161207443) (lf 121510733439179) (lf 16644489336) (lf 14161207443)) (node (lf 10773348927599370633250) (lf 1666395641519816786) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 16443187381) (lf 3473751) (lf 16443187381) (lf 16443187381)) (node (lf 1663051) (lf 136349106503696) (lf 1663051) (lf 1663051))) (node (node (lf 14429642899) (lf 15101272225) (lf 14362001475) (lf 14429642899)) (node (lf 15637815465) (lf 1693419987324829752) (lf 15637815465) (lf 15637815465)) (node (lf 136901614297269) (lf 3539297) (lf 136901614297269) (lf 136901614297269)) (node (lf 13893189830) (lf 12483526684) (lf 13893189830) (lf 13893189830))) (node (node (lf 14698111123) (lf 1612345848116297798) (lf 16644595832) (lf 14698111123)) (node (lf 12685025453) (lf 3449251) (lf 12685025453) (lf 12685025453)) (node (lf 499769) (lf 3359091) (lf 499769) (lf 499769)) (node (lf 8043744303020015894674) (lf 14631067738) (lf 8043744303020015894674) (lf 8043744303020015894674)))) (node (node (node (lf 614411) (lf 66526963769369) (lf 16241770610) (lf 614411)) (node (lf 15100813469) (lf 1941613) (lf 16108003440) (lf 15100813469)) (node (lf 133602945179827) (lf 3547567) (lf 133602945179827) (lf 133602945179827)) (node (lf 56630687948871) (lf 3539325) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 15944596496403) (lf 120410617757850) (lf 14362820694) (lf 15944596496403)) (node (lf 1482925) (lf 134156727894194) (lf 1482925) (lf 1482925)) (node (lf 100617327796375) (lf 3391835) (lf 100617327796375) (lf 100617327796375)) (node (lf 129207314800843) (lf 12483493912) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 1253401) (lf 133606435250403) (lf 15033172035) (lf 1253401)) (node (lf 102816082665643) (lf 208914994790460) (lf 102816082665643) (lf 102816082665643)) (node (lf 833265998702641304) (lf 3359083) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 62127843434513) (lf 117658213859356) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 85837127663781805736280084) (lf 127558852821158) (lf 136353267253326) (lf 85837127663781805736280084)) (node (lf 96768768688294) (lf 3244303) (lf 96768768688294) (lf 96768768688294)) (node (lf 614467) (lf 3506547) (lf 614467) (lf 614467)) (node (lf 16443416787) (lf 15436374118) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 148435143573510) (lf 136904298930391) (lf 1597622) (lf 148435143573510)) (node (lf 1008894837687255184) (lf 110016382146554406048989228) (lf 133057014022256) (lf 1008894837687255184)) (node (lf 133603213598867) (lf 3359055) (lf 133603213598867) (lf 133603213598867)) (node (lf 1035941177416278210) (lf 12483428368) (lf 1035941177416278210) (lf 1035941177416278210))) (node (node (lf 47830433718279) (lf 6241869853) (lf 1876154) (lf 47830433718279)) (node (lf 1368103) (lf 2007157) (lf 1368103) (lf 1368103)) (node (lf 100617260679318) (lf 3539291) (lf 100617260679318) (lf 100617260679318)) (node (lf 7315496973) (lf 123155503644696) (lf 7315496973) (lf 7315496973))) (node (node (lf 50029725442067) (lf 860261) (lf 15435874371) (lf 50029725442067)) (node (lf 1053937981860438178) (lf 2040033) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 103366643826858) (lf 3309933) (lf 103366643826858) (lf 103366643826858)) (node (lf 1728595) (lf 1491107) (lf 1728595) (lf 1728595))) (node (node (lf 1310874) (lf 62129454243881) (lf 126458199326806) (lf 1310874)) (node (lf 1450033) (lf 3522845) (lf 1450033) (lf 1450033)) (node (lf 1663171) (lf 3375481) (lf 1663171) (lf 1663171)) (node (lf 1540279456911474758) (lf 16644333688) (lf 1540279456911474758) (lf 1540279456911474758))))) (node (node (node (node (lf 1335443) (lf 118761685926038) (lf 14362722390) (lf 1335443)) (node (lf 2214830105) (lf 1630362445917470794) (lf 15369715802) (lf 2214830105)) (node (lf 97318524493969) (lf 3162419) (lf 97318524493969) (lf 97318524493969)) (node (lf 1646787) (lf 3219847) (lf 1646787) (lf 1646787))) (node (node (lf 5570224147) (lf 1558296054712647706) (lf 15704965226) (lf 5570224147)) (node (lf 1400995) (lf 16175177905) (lf 1400995) (lf 1400995)) (node (lf 12416622771) (lf 3359063) (lf 12416622771) (lf 12416622771)) (node (lf 14564270279) (lf 128652524994576) (lf 14564270279) (lf 14564270279))) (node (node (lf 14429659287) (lf 1585320401323098144) (lf 16644522104) (lf 14429659287)) (node (lf 7046897705) (lf 2039929) (lf 7046897705) (lf 7046897705)) (node (lf 8120639513) (lf 3473761) (lf 8120639513) (lf 8120639513)) (node (lf 1504246261309063238) (lf 10940022812) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 14698127515) (lf 1941733) (lf 16107724912) (lf 14698127515)) (node (lf 11879686315) (lf 3260675) (lf 11879686315) (lf 11879686315)) (node (lf 499741) (lf 3482023) (lf 499741) (lf 499741)) (node (lf 120410953375891) (lf 1597603) (lf 120410953375891) (lf 120410953375891)))) (node (node (node (lf 581639) (lf 66526963769431) (lf 15436464230) (lf 581639)) (node (lf 6509830161) (lf 129758144512170) (lf 136354475212896) (lf 6509830161)) (node (lf 1378130076700524562) (lf 3440961) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 1876181) (lf 3441021) (lf 1876181) (lf 1876181))) (node (node (lf 12013756563) (lf 120960977617098) (lf 1523779) (lf 12013756563)) (node (lf 1384611) (lf 1666395641519816754) (lf 1384611) (lf 1384611)) (node (lf 16443220149) (lf 3490135) (lf 16443220149) (lf 16443220149)) (node (lf 58829979639883) (lf 10939990040) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 118209782145171) (lf 15101206689) (lf 14362894422) (lf 118209782145171)) (node (lf 12416524425) (lf 16712114361) (lf 12416524425) (lf 12416524425)) (node (lf 101717107875993) (lf 3359079) (lf 101717107875993) (lf 101717107875993)) (node (lf 1712209) (lf 10469531676) (lf 1712209) (lf 1712209))) (node (node (lf 14698373275) (lf 1612345848116297766) (lf 117661569302606) (lf 14698373275)) (node (lf 15906250925) (lf 3482023) (lf 15906250925) (lf 15906250925)) (node (lf 1441184869865881632) (lf 3391859) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8929188018558074372242) (lf 15033720928) (lf 8929188018558074372242) (lf 8929188018558074372242)))) (node (node (node (lf 15944059559947) (lf 123709622509781) (lf 16644423800) (lf 15944059559947)) (node (lf 10805780625) (lf 7584194667) (lf 16242221170) (lf 10805780625)) (node (lf 102816619585683) (lf 3293509) (lf 102816619585683) (lf 102816619585683)) (node (lf 47834057990151) (lf 3383707) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 29139004497941) (lf 1810525) (lf 14631256154) (lf 29139004497941)) (node (lf 1876141) (lf 134156727763122) (lf 1876141) (lf 1876141)) (node (lf 101167352135846) (lf 3440987) (lf 101167352135846) (lf 101167352135846)) (node (lf 981897982156300482) (lf 10201096216) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 101715631349911) (lf 8634112179769926238370) (lf 15033983072) (lf 101715631349911)) (node (lf 129204361732267) (lf 208914994659388) (lf 129204361732267) (lf 129204361732267)) (node (lf 1116994424494424216) (lf 3391851) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 62128917192721) (lf 136349911810076) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 85837127663781805736280076) (lf 127008761233574) (lf 119861129461846) (lf 85837127663781805736280076)) (node (lf 11812593834) (lf 3277079) (lf 11812593834) (lf 11812593834)) (node (lf 680003) (lf 3539315) (lf 680003) (lf 680003)) (node (lf 14832836821) (lf 15704809578) (lf 14832836821) (lf 14832836821)))) (node (node (node (lf 1187857) (lf 136903762043081) (lf 14362787926) (lf 1187857)) (node (lf 1335331) (lf 1080994217999302828) (lf 136355683172466) (lf 1335331)) (node (lf 8929061900174174208146) (lf 3408207) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1035945575462789314) (lf 9664225296) (lf 1035945575462789314) (lf 1035945575462789314))) (node (node (lf 1252013892092182534) (lf 6510321749) (lf 15436562534) (lf 1252013892092182534)) (node (lf 100617059377319) (lf 8121131123) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515577) (lf 3318163) (lf 1515577) (lf 1515577)) (node (lf 14027432139) (lf 15369175064) (lf 14027432139) (lf 14027432139))) (node (node (lf 50029725442059) (lf 893029) (lf 15436636262) (lf 50029725442059)) (node (lf 1053944578930204834) (lf 1974497) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 103366643826842) (lf 3285391) (lf 103366643826842) (lf 103366643826842)) (node (lf 63228026216531) (lf 1523747) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 1310870) (lf 66527500755017) (lf 128657222615126) (lf 1310870)) (node (lf 3288670225) (lf 3178789) (lf 3288670225) (lf 3288670225)) (node (lf 1728707) (lf 3408249) (lf 1728707) (lf 1728707)) (node (lf 1540279456911474710) (lf 1491118) (lf 1540279456911474710) (lf 1540279456911474710))))) (node (node (node (node (lf 1597587) (lf 118761685827734) (lf 14631157850) (lf 1597587)) (node (lf 2214830097) (lf 1630362445917470762) (lf 15369764960) (lf 2214830097)) (node (lf 132503030849705) (lf 3277107) (lf 132503030849705) (lf 132503030849705)) (node (lf 1745091) (lf 3375485) (lf 1745091) (lf 1745091))) (node (node (lf 10403111059) (lf 1558296054712582170) (lf 16107618416) (lf 10403111059)) (node (lf 1466531) (lf 16175145137) (lf 1466531) (lf 1466531)) (node (lf 16443154611) (lf 3408215) (lf 16443154611) (lf 16443154611)) (node (lf 15638012103) (lf 131951059927056) (lf 15638012103) (lf 15638012103))) (node (node (lf 118209782161559) (lf 1585320401323032608) (lf 13825065027) (lf 118209782161559)) (node (lf 12416524455) (lf 1693419988130267192) (lf 12416524455) (lf 12416524455)) (node (lf 11511308765289616048152) (lf 3490145) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 13960339658) (lf 11678220316) (lf 13960339658) (lf 13960339658))) (node (node (lf 120409073885339) (lf 2007269) (lf 16241942642) (lf 120409073885339)) (node (lf 12684992683) (lf 3293443) (lf 12684992683) (lf 12684992683)) (node (lf 103916399599773) (lf 3506545) (lf 103916399599773) (lf 103916399599773)) (node (lf 133605092909203) (lf 13825761358) (lf 133605092909203) (lf 133605092909203)))) (node (node (node (lf 109962438312073) (lf 53332287348761) (lf 15704899690) (lf 109962438312073)) (node (lf 10805813401) (lf 129758144315562) (lf 15436914790) (lf 10805813401)) (node (lf 102816619602099) (lf 3506497) (lf 102816619602099) (lf 102816619602099)) (node (lf 1026937276964864194) (lf 3473789) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 14161240211) (lf 120960977617050) (lf 1597626) (lf 14161240211)) (node (lf 1482915) (lf 1666395090623021106) (lf 1482915) (lf 1482915)) (node (lf 101717107957927) (lf 3539287) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033081278475) (lf 11678187544) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 14429905047) (lf 1859683) (lf 14630469699) (lf 14429905047)) (node (lf 1400875) (lf 16712016057) (lf 1400875) (lf 1400875)) (node (lf 136901614297257) (lf 3408231) (lf 136901614297257) (lf 136901614297257)) (node (lf 62128917192783) (lf 13087506460) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 981886983818403986) (lf 1612345848116068390) (lf 123159127523406) (lf 981886983818403986)) (node (lf 97318524510375) (lf 3547567) (lf 97318524510375) (lf 97318524510375)) (node (lf 1597507) (lf 3424627) (lf 1597507) (lf 1597507)) (node (lf 7852433491) (lf 1335397) (lf 7852433491) (lf 7852433491)))) (node (node (node (lf 24740957921293) (lf 136903762043093) (lf 1523894) (lf 24740957921293)) (node (lf 15100813465) (lf 7584194637) (lf 16644874360) (lf 15100813465)) (node (lf 133603213631667) (lf 3342661) (lf 133603213631667) (lf 133603213631667)) (node (lf 127008023109831) (lf 85771570872336) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1237015) (lf 6510321755) (lf 15033909344) (lf 1237015)) (node (lf 1876149) (lf 1099011914909499570) (lf 1876149) (lf 1876149)) (node (lf 101167352135830) (lf 3473755) (lf 101167352135830) (lf 101167352135830)) (node (lf 1053955576194228418) (lf 13087473688) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 119309428072601) (lf 8929260084949279064226) (lf 1597541) (lf 119309428072601)) (node (lf 129205167038635) (lf 208914457788476) (lf 129205167038635) (lf 129205167038635)) (node (lf 103916399648939) (lf 3441003) (lf 103916399648939) (lf 103916399648939)) (node (lf 114912858316945) (lf 1425443) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 10805797015) (lf 66528037642343) (lf 123159664394326) (lf 10805797015)) (node (lf 11812593830) (lf 3244315) (lf 11812593830) (lf 11812593830)) (node (lf 811075) (lf 3309941) (lf 811075) (lf 811075)) (node (lf 16443482325) (lf 16107462768) (lf 16443482325) (lf 16443482325)))) (node (node (node (lf 114910844690577) (lf 9150593986187708924056) (lf 14631223386) (lf 114910844690577)) (node (lf 352291) (lf 1974385) (lf 352291) (lf 352291)) (node (lf 7852171315) (lf 3440975) (lf 7852171315) (lf 7852171315)) (node (lf 1646665) (lf 113259361976336) (lf 1646665) (lf 1646665))) (node (node (lf 10268893331) (lf 6510321693) (lf 15704997994) (lf 10268893331)) (node (lf 127005875364007) (lf 7852433461) (lf 127005875364007) (lf 127005875364007)) (node (lf 3825639449) (lf 3375457) (lf 3825639449) (lf 3825639449)) (node (lf 14832738507) (lf 126454038577176) (lf 14832738507) (lf 14832738507))) (node (node (lf 1270030489893355530) (lf 958565) (lf 15704342595) (lf 1270030489893355530)) (node (lf 3288703019) (lf 16644964576) (lf 3288703019) (lf 3288703019)) (node (lf 103366643761306) (lf 3375473) (lf 103366643761306) (lf 103366643761306)) (node (lf 63227757748243) (lf 1523875) (lf 63227757748243) (lf 63227757748243))) (node (node (lf 1261718) (lf 66527500754985) (lf 131955757547606) (lf 1261718)) (node (lf 7583703057) (lf 3195173) (lf 7583703057) (lf 7583703057)) (node (lf 1859779) (lf 3424633) (lf 1859779) (lf 1859779)) (node (lf 1540279456911376406) (lf 1523886) (lf 1540279456911376406) (lf 1540279456911376406))))) (node (node (node (node (lf 13020446866) (lf 118211594469526) (lf 15033811040) (lf 13020446866)) (node (lf 6509830173) (lf 1630362445917274154) (lf 126458870415456) (lf 6509830173)) (node (lf 132503030849681) (lf 3211577) (lf 132503030849681) (lf 132503030849681)) (node (lf 1679561) (lf 3391869) (lf 1679561) (lf 1679561))) (node (node (lf 12013723795) (lf 1558295504352788506) (lf 16241836146) (lf 12013723795)) (node (lf 1859747) (lf 1990771) (lf 1859747) (lf 1859747)) (node (lf 12685090997) (lf 3424599) (lf 12685090997) (lf 12685090997)) (node (lf 13490512009) (lf 133050571571216) (lf 13490512009) (lf 13490512009))) (node (node (lf 12282159251) (lf 1585320401054597152) (lf 13826023502) (lf 12282159251)) (node (lf 12416589993) (lf 1693419988130136120) (lf 12416589993) (lf 12416589993)) (node (lf 101717107974297) (lf 3514795) (lf 101717107974297) (lf 101717107974297)) (node (lf 13960339654) (lf 12215091228) (lf 13960339654) (lf 13960339654))) (node (node (lf 12550627475) (lf 1892455) (lf 16643981379) (lf 12550627475)) (node (lf 11611234445) (lf 3326211) (lf 11611234445) (lf 11611234445)) (node (lf 103915929829532) (lf 3539313) (lf 103915929829532) (lf 103915929829532)) (node (lf 133605361344659) (lf 14362632278) (lf 133605361344659) (lf 133605361344659)))) (node (node (node (lf 352267) (lf 66526426882073) (lf 16107552880) (lf 352267)) (node (lf 10805813393) (lf 129207784521898) (lf 15705350250) (lf 10805813393)) (node (lf 100617462112403) (lf 3522881) (lf 100617462112403) (lf 100617462112403)) (node (lf 1630279) (lf 3506557) (lf 1630279) (lf 1630279))) (node (node (lf 14161436819) (lf 120960977551514) (lf 13825949774) (lf 14161436819)) (node (lf 1876137) (lf 134156727894226) (lf 1876137) (lf 1876137)) (node (lf 101717107859607) (lf 3359067) (lf 101717107859607) (lf 101717107859607)) (node (lf 99740291233316286277107722) (lf 12215058456) (lf 99740291233316286277107722) (lf 99740291233316286277107722))) (node (node (lf 963870386017198226) (lf 63229100089443) (lf 14631329882) (lf 963870386017198226)) (node (lf 1342096881098178570) (lf 208914994790492) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 136901614297241) (lf 3457383) (lf 136901614297241) (lf 136901614297241)) (node (lf 53331750412305) (lf 113260167282716) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 1286173) (lf 1612345298024710182) (lf 131955220676686) (lf 1286173)) (node (lf 96768768688294) (lf 3383707) (lf 96768768688294) (lf 96768768688294)) (node (lf 581699) (lf 3473779) (lf 581699) (lf 581699)) (node (lf 7852433429) (lf 15435874339) (lf 7852433429) (lf 7852433429)))) (node (node (node (lf 5301739527) (lf 123709622509769) (lf 1491011) (lf 5301739527)) (node (lf 15100813457) (lf 7584194605) (lf 133056342933606) (lf 15100813457)) (node (lf 133602945163411) (lf 3342667) (lf 133602945163411) (lf 133602945163411)) (node (lf 963883583378350274) (lf 12214992912) (lf 963883583378350274) (lf 963883583378350274))) (node (node (lf 47830433718291) (lf 53332555816989) (lf 1523813) (lf 47830433718291)) (node (lf 1026919682631073954) (lf 133605831098546) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 101167352037526) (lf 3490139) (lf 101167352037526) (lf 101167352037526)) (node (lf 1053962173263995074) (lf 117657945423896) (lf 1053962173263995074) (lf 1053962173263995074))) (node (node (lf 1269787) (lf 8929278099347788546210) (lf 1876163) (lf 1269787)) (node (lf 129205167055019) (lf 2040049) (lf 129205167055019) (lf 129205167055019)) (node (lf 102816351084699) (lf 3457387) (lf 102816351084699) (lf 102816351084699)) (node (lf 132505178595529) (lf 1425571) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 10738679958) (lf 62129454243913) (lf 15369683030) (lf 10738679958)) (node (lf 11745444006) (lf 3490077) (lf 11745444006) (lf 11745444006)) (node (lf 1630403) (lf 3252619) (lf 1630403) (lf 1630403)) (node (lf 1761367) (lf 16241680498) (lf 1761367) (lf 1761367)))) (node (node (node (lf 936845489248239752) (lf 1794139) (lf 15033876576) (lf 936845489248239752)) (node (lf 417827) (lf 1657386792527724592) (lf 417827) (lf 417827)) (node (lf 7852204085) (lf 3457359) (lf 7852204085) (lf 7852204085)) (node (lf 7047094345) (lf 117657408552976) (lf 7047094345) (lf 7047094345))) (node (node (lf 100615582834835) (lf 123709890977949) (lf 16107651184) (lf 100615582834835)) (node (lf 1035923583082487970) (lf 112434528969722038816768052) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 3825541145) (lf 3408225) (lf 3825541145) (lf 3825541145)) (node (lf 15906480331) (lf 133051108442136) (lf 15906480331) (lf 15906480331))) (node (node (lf 10537361555) (lf 1876195) (lf 15705071722) (lf 10537361555)) (node (lf 7315234859) (lf 3162371) (lf 7315234859) (lf 7315234859)) (node (lf 102816283967642) (lf 3441009) (lf 102816283967642) (lf 102816283967642)) (node (lf 102158438020455122562727954) (lf 1597475) (lf 102158438020455122562727954) (lf 102158438020455122562727954))) (node (node (lf 1318945) (lf 9150666052578913616040) (lf 133055269191766) (lf 1318945)) (node (lf 97318524526737) (lf 3309861) (lf 97318524526737) (lf 97318524526737)) (node (lf 696397) (lf 3449251) (lf 696397) (lf 696397)) (node (lf 1540278906820018198) (lf 1425475) (lf 1540278906820018198) (lf 1540278906820018198))))))
set_option maxRecDepth 65536 in
private def p1872407 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71224ec1cd0385 0xd2a24fc1c90342 0xbb4187434b8726 0xc3e1bf837c85db) (w 0xd7e1be837f06bd 0xdf4250c37f0681 0xde2252c2470947 0xcec17f44a78696)) (q (w 0x12a60c080a90626 0x9bc1a7c2eb069d 0x12b606b80f68957 0x12be08c806702b5) (w 0x1a258c0690459 0x1ea08cc0a50232 0xe0418144b3812e 0x12d6026807c8607))) (q (q (w 0x3ca25bc1290581 0x9c225cc0d30202 0xe2419f44bb817a 0xf9c00344bd870e) (w 0xbbc1c244bf8896 0x130e1a383448983 0xcba18fc363063d 0x131e19e84c58726)) (q (w 0xfa622783e9000d 0xfae1f58453000d 0xf7621683dd000d 0x5ec115445380be) (w 0xdfc19344c982f2 0xc8e1c983228997 0xf6620c83d9000d 0x4e2266c4cb0639)))) (q (q (q (w 0xc8c19e44cf817a 0xe1e1c4838689a3 0x2a4183838305f9 0x11dc1f380b685fb) (w 0xe0e13282b0860f 0x80a1f3c06b00f9 0x29409c41e383c6 0x19c1f444d38142)) (q (w 0x5ec10344d580d6 0x19c1ec44d782ee 0x136e026807a89b3 0xc6226ec0bd01e9) (w 0x137e19e83198726 0xc9619283890661 0x66a198c34f0651 0x2f407b419b82ee))) (q (q (w 0x138e0b183c489c3 0x13960bb817d04e5 0x512273c27504d9 0x1004003414585fa) (w 0x134c00342fd87ae 0x1a269c4d707af 0xaba1f2c44707ca 0x2fa274c25f04ca)) (q (w 0x44c09a40bf8142 0xd82276c03f09d7 0xe4c1a842eb85d6 0xd861bf836c86a3) (w 0x1da1b6c39306d1 0x13041b4437f811a 0xe4e1bc82c886d3 0xdf416982e90715))))) (q (q (q (q (w 0x48c093815a85d3 0xdee1c3837a86fb 0x417d838105bd 0xdb41bc42df8152) (w 0xdac1c4834c8703 0x66a1b5c2ad04de 0x6860e481c50342 0x1f206dc0e301b5)) (q (w 0x11c03e40e38092 0x29c12f82548717 0x1306014807c84ab 0x3ca277c36306ad) (w 0xd4a074c0e501d2 0x5ec11843538712 0xae4163438982f2 0x13ce0d8823089e3))) (q (q (w 0xb5227ac06907b9 0xa4c14f44f78526 0x7ce0f9818c89f3 0x632125c24b00f5) (w 0xb1a109c213042e 0x83c16342178702 0x13ee0bb81c88703 0x2fe09a80c5017d)) (q (w 0xeac00344fd8272 0x5e427d43ab876a 0xbbc1c282d4876b 0x13ee09582c085df) (w 0x4e2055c0ab000d 0x4540af44ff822a 0x94e12f82528a03 0x8b21b2c34706c9)))) (q (q (q (w 0xada0dec231037a 0x43c09a4503822a 0x8ae0da822a8a0b 0xcba283c06b02b5) (w 0xa0a177c22105de 0x69c00642838526 0x1344123400d8196 0xd8c19a40cb83fa)) (q (w 0x69e144822106ae 0x9d410884a50591 0x88c2638242865f 0xd8e049807a86af) (w 0xac21a2c3650689 0x18403c4365822a 0x91c26f81c2894b 0xc9c250824289bf))) (q (q (w 0x12861088242864f 0xcba18ac3150301 0xd1c195432f8286 0x142603f80788657) (w 0x9a2285c07f00f5 0x4ac0ad426984ea 0x81c022821c8a1b 0xc4c0c042018402)) (q (w 0xadc09282c08303 0xd1c19b4125855e 0xabe04a807a843b 0x1f2189c04100f5) (w 0x6440e1433780ae 0x9560be82548a1f 0x46a129c0a704a5 0x5ec0f4411b814a)))))) (q (q (q (q (q (w 0x95e053825683d3 0x3620cbc177032d 0x5e40d940d98146 0x7ae0bd81ea8367) (w 0x12da0ccc1770331 0x99416044b784ca 0x6de0bc81b68583 0x9fa0dac1790369)) (q (w 0x98c14d427f84c2 0x36e05180da8537 0x6ba27dc1f509f5 0x97415f41af82e2) (w 0x27e04f810a857f 0x77a085c25b0531 0x27406741df82e6 0x28e0518006819f))) (q (q (w 0x214cc2e50001 0xb8400042e585ce 0x6171800085c3 0x2a2171c2fb0151) (w 0xd1c17b40a985fe 0xbde18882f885cf 0x2170c37705c1 0xcec14c400186b6)) (q (w 0x60619d81808533 0x1a172c30905c9 0x2b400340a18142 0x29e0538006815b) (w 0x1a04dc09b000d 0xf8400340a5814a 0xbee1f6800685f3 0x1a17fc3f1000d)))) (q (q (q (w 0xfd4003430987ee 0xcee1e180068623 0x1a1a3c3f9000d 0xc05b400787e6) (w 0x2de1f180b68007 0x95a129c17d04a5 0x99427d425784be 0x29e0be80a686b7)) (q (w 0xbe204dc3df0135 0x115417d42f982da 0x2de22b80b685f7 0xc2217fc45b05fd) (w 0x118c188430988ca 0xcee1e6833a8623 0x1a1a3c469068d 0x6ac287400788be))) (q (q (w 0x9ec13e84a886ef 0x56c07280d884f7 0x7c415b40d982be 0x11c05341f18562) (w 0xf0e00182fc84fb 0xf3608b80470269 0xbba1efc3870699 0xbf21f0c2930356)) (q (w 0xd403d43e3808e 0xba617482c687db 0xfc615d823902c6 0x42e085818106b1) (w 0x12a21acc0410269 0xf0a1f9c297052a 0x10c10143c38812 0xb3e14982ce8087))))) (q (q (q (q (w 0x70c008800905c9 0x7f401181df0642 0x12f412141df83f2 0x9c21fac2d30643) (w 0xb4a0d2c273034a 0x6d411743f782c2 0x7ae11581eb005a 0x1e2115c1150265)) (q (w 0x8540c643f9811e 0x44c17e418d8436 0x90c2638224842b 0x10260f382b68437) (w 0x56a1a2c3450489 0x6c40e24455822a 0x12a625e82d288d3 0xb4a25ec32303f1))) (q (q (w 0x128c12144fb8576 0x6041ba82be8947 0xafe15c83f68303 0xaca182c305013d) (w 0x91a15fc15b057e 0xcac1b843758416 0x7ee0ed81fa87ef 0x1da287c1db03f1)) (q (w 0xc940ff4511808e 0x8f41fa45138442 0xba615d82e88a2b 0x28228bc20d0805) (w 0xacc21345198052 0x5840ad84148a37 0x147e06b815e8a3b 0x14861ec80670829)))) (q (q (q (w 0x146e15c82bb0a35 0xb1a291c04907b1 0x83c01480270a36 0xc3c03e841b009e) (w 0x10a40a1816b0616 0x3f404a83af05b2 0x25c1cb82db084a 0x2441e3816300fe)) (q (w 0x1f4291852100f2 0x12c420e404f8a42 0x13c20f8233046a 0xc2e290807d0052) (w 0xafe29082bf0829 0x106a1e3c5210a39 0xf402483af041a 0xfec28f84148093))) (q (q (w 0x1076290807d004e 0xf1c20e84f70845 0x90c19f8387004e 0x1fc03e80490616) (w 0x13c20f852100f2 0xba415f8426883b 0x109416b84290286 0x90c19f8387083a)) (q (w 0x1241d7830b078e 0x1f401e8029004e 0x107c290807900fe 0xf6201ec3d9009e) (w 0xaa2024c4210006 0x41c079404f8576 0x3d406d80f6857f 0xba615d84a881b7))))))) (q (q (q (q (q (q (w 0x1e2185c10701e9 0xe4a1d7c0610122 0x6ec0db43938646 0x90c26382208377) (w 0xa2c0df81b2878f 0x129c13641b3851e 0x10760a182750592 0x4d2013c0270149)) (q (w 0x6ec0e3441f829e 0x68c0cc41bb8392 0x4da210c2070406 0x11c25f4423817a) (w 0x3da214c04d084b 0x262253c0a30142 0xf7c16944a980aa 0xacc12682b904de))) (q (q (w 0x1a426043df856e 0x1096212807c8983 0x4ca263c23309ed 0xb4228dc137004e) (w 0xa4159437b86f6 0x75e0eb819a8a3b 0x4d4291c02b00f9 0x149e26a807c8a4b)) (q (w 0x4e009801505bd 0x5602c803100e1 0x6fe14581bf051d 0xc0216fc1d10541) (w 0x57a067c0cf0532 0x82c1ab430180d6 0x14ae00183dc8a53 0xa4c13a837b0589)))) (q (q (q (w 0xac40f884b6858b 0x31c06280f486f7 0x14be033807c8a5b 0x3d2298c02b0271) (w 0x15403d45338202 0x128c16340438086 0x65e0d2819680ab 0x3c2163c12702b1)) (q (w 0x14a2251c0c7018a 0x12ac19a452983b6 0x3dc06980da8957 0x12f60c884bc8a6b) (w 0x14e03e805300f1 0x14a163c123058d 0x74c23745218a42 0x19c1f5446f839e))) (q (q (w 0xd141504537886a 0x9d40e9808b046e 0x10ec1cc83c90866 0x17c0348443087e) (w 0x14dc0ac83dd00ce 0x3fc09680bd055e 0x3dc07480f90202 0x1040a7805301e6)) (q (w 0x10402141598a42 0x74e03382fc8087 0x14c0ac82a187fa 0x10c01684d282b3) (w 0x19c21c80028087 0x56405b83d7068b 0x1040a5814700a6 0xd1405141598a42))))) (q (q (q (q (w 0x13c415a43d7816e 0x94c1a08441061e 0x21c05e82430a52 0x14dc29a820b046e) (w 0x10402b813b055e 0xff406984310886 0x51c0a7814b07ae 0xf24016802b0a42)) (q (w 0xf74034843300be 0xbf20a7c05302b2 0xf5c0a7806701a2 0x564290814b028e) (w 0x1484020804300a6 0x8640a9404380a6 0x1ec06280538132 0x51e058804d0272))) (q (q (w 0x7c0a981d50319 0x2c405980e7028e 0x3b400680c509ae 0x13409c80bd0332) (w 0xf7c220400d8346 0x110c0b1823907e2 0x34001843b0292 0x10e41e48433017a)) (q (w 0x17c021813b07fa 0x4e406280b900d2 0x63c10182090056 0x134269802d040e) (w 0x41c12484a8801b 0x524221841d087e 0x10c1d8843b068a 0x82406280b900be)))) (q (q (q (w 0x4e405e807b031e 0xb410382030056 0x3fc029401f809a 0x10c079801f0162) (w 0xac09c80c500be 0x34269802d0406 0x12d41fe804d00f6 0x7e0d581c2801b)) (q (w 0x1e2006c00d0829 0x6f40da405389b2 0x19c07140b18462 0x38e07180a281cf) (w 0x1064076c04d09a5 0x1362071c0e3000a 0x1d4083c06709a6 0x14a03ac00d01c6))) (q (q (w 0x14e006807509b6 0x14c25182c702a1 0x39c0768043001a 0x14bc0764053801a) (w 0x341fd8075809a 0xc9c0fd400d80a6 0x38e06b81b280a7 0x912073c0d7051d)) (q (w 0x13340e14147839a 0x6ac112414b83f2 0x546032822c829f 0x144a0acc30305c5) (w 0x83c1d8418d83b6 0x83c1a341998886 0x83c1dc41b38756 0x83424541b58416)))))) (q (q (q (q (q (w 0xeda0dac1b50782 0x14420e1c4750422 0x46a0eac0470a62 0x1a4050411b805e) (w 0x6d40e184808433 0x70e26984be836b 0xada118c36905a1 0xfdc156424984a6)) (q (w 0x127a0fdc1db03f6 0x13aa0c3c187036e 0x64406541b7808e 0x93c25582268197) (w 0x38c22f42af8356 0xbfc0ed8191055e 0x136428180bd08ca 0x12fc0bd83b5088e))) (q (q (w 0x19c08380a1014e 0x2e402b806b09aa 0x95a168c07d020f 0x5ec28c425782fa) (w 0xc0e00180a485c7 0x492187c4b50849 0x9740c0412589d2 0x27604e80ce8303)) (q (w 0x9ea067c25b07e5 0x13240f5425984b2 0x97605b830283d7 0xac213dc4390a55) (w 0xf3a158c1f10582 0x1412160c395039e 0x8d42944303808e 0x7140eb81c8864f)))) (q (q (q (w 0x134c01784208393 0x4e2017c00d026a 0xad20ebc047022e 0x66a15ac1d9049a) (w 0x9fa0c3c1bb030e 0x7f20d2c271034a 0x6ee0c882750726 0xa138c1cd0195)) (q (w 0x10403b427f8606 0xd06050851a8607 0x129a10dc2370435 0x7442364237808e) (w 0x6fc14d43458742 0xc25341bf8516 0x65e0cb82728537 0xed41a082370a49))) (q (q (w 0xda615d847e84e7 0x4d21c9c1ab0511 0xc9c18443b9801a 0xdee08a837a864f) (w 0x29a1e0c2150269 0x9721e7c25f0006 0xcc00943d7821a 0x4e03980710062)) (q (w 0xf5a018c16309ed 0xce0af815d02ca 0x81c26b81a303e5 0x3ac14541658406) (w 0x3240d240eb837e 0x68e05d80f48193 0x4ca0d2c04b0269 0xba412141bf817a))))) (q (q (q (q (w 0x77e0c881de83e7 0xaaa174c04d0845 0x5341e742318462 0x14341b2414d8292) (w 0xfc602383aa87bf 0xbfa1f9c0030145 0x8b21fbc48d0006 0x5960f081bd02ca)) (q (w 0xb2e1bd82cb06c9 0x3ae14582a301d5 0xd02151c0270a39 0x6140924419808e) (w 0xaca092c17d02f6 0x6dc1a0441d822a 0x72c0e2846a8847 0x35c07580f28397))) (q (q (w 0x21c25283d081d7 0x1ac0f4442580fe 0xac2235c4af02b6 0x140c0f8846b0256) (w 0x10c420d8365022a 0x11fc16584228257 0x100c075847b049e 0x934225841b0862)) (q (w 0x2f415280f48597 0x2f406442a58976 0x146a064c4dd0976 0x100c25d80bd059a) (w 0x11e4126844b0836 0x32420142cd8596 0xb2c23c824d0836 0x100a14ec29d059a)))) (q (q (q (w 0xa7423e841b054a 0xa7612682cb08f2 0x50c09a8041076d 0x56404f42a58276) (w 0x566069814c813f 0x12fa152c2a50835 0x10c408a851f00ce 0x106a165c4030836)) (q (w 0x100c21880d709c2 0xb3412a80ea859b 0x3ae20184310596 0x94c05e842909fd) (w 0x100c20d84310256 0xb2e02183588257 0xaac1218109036a 0xe141c7836d0986))) (q (q (w 0x3ca155c24109f6 0xa240668033020a 0x6a4154836f09de 0x1940a8822f03b2) (w 0x8d411e847307a2 0x11fc1b482ab0466 0x11dc16b84810256 0x11ec201841b053a)) (q (w 0xce218842501d6 0x9140a381a90395 0xe3c1a884c30506 0x11ec14e84f7070a) (w 0x11f4218842501d6 0x19418740338066 0x8d411e847307a2 0xce20d84310066)))))))) (q (q (q (q (q (q (q (w 0x11e408482a50589 0x95c1b480c90462 0x1204095829308fe 0x11d416d82d908fa) (w 0x100c075847b0066 0xc3a019c29d0836 0x10c40b183d100c2 0xb7a019c41b0066)) (q (w 0x7c40f4406581fa 0x93c15640eb856e 0xfe01f84be8257 0x11c20e5c1170811) (w 0x90c122820b039e 0x57c072816683d3 0x5cc0ff41f182b6 0x8d4169423182de))) (q (q (w 0x3fe07f80f2853b 0xea2079c15501e5 0x7a60f482430416 0x8f41e982c106e9) (w 0x7341d241e983d2 0x2a2152c46f073a 0x40c0d142ab827e 0x2de05b83f28207)) (q (w 0x17617082f500b9 0x22e043808b0729 0x68e18c832303bd 0xdaa001c0030621) (w 0xa0efc191049e 0x83421840038922 0x14c1f442c18762 0x11c01a83090852)))) (q (q (q (w 0xb3602683b8858b 0xf7a17ac04107e1 0x1340174359821a 0x42e12d810a805f) (w 0xa8a009c0810025 0x11c0514005800a 0x108212dc07d0103 0x10c208dc1350236)) (q (w 0x8e41e441998332 0x8c422442a38866 0x10c410584348463 0xc16000830486d3) (w 0x5de0bb81850401 0x110a077c0bb01dd 0x44c0d2418586d2 0x34606880b68403))) (q (q (w 0x5de0c1817b02ed 0x78a0c1c1170349 0xd6415841a58096 0x2fc27f41e384a6) (w 0x23c28840bf822a 0x44c02584fc86b3 0x70e02281c286d3 0x494053837b0681)) (q (w 0x8d4190829c86d7 0xb7612082dc853b 0x6d402181b7097d 0x6d603a82410416) (w 0x5740ad81130145 0xfe022803e8147 0x11603380610675 0x82410582030065))))) (q (q (q (q (w 0xac01284fc8407 0x1a421484d28643 0x9401f83aa86df 0x9402083aa807f) (w 0xeaa1bac0890a16 0x44c0af41c38386 0x1440a9437b81ae 0x70c1a080ab015a)) (q (w 0xd1a0bbc1f702ee 0x234181434780ce 0xda61b48176811b 0x1f2095c1db0255) (w 0xb160da8235058a 0x57c14781790149 0x78a147c37b01ae 0x78e08a815f01ae))) (q (q (w 0xcc15c820b0539 0x2fc1b4836b000a 0x4540ad816103c6 0xfa2002c241058a) (w 0xc3a002c0050716 0x29415840bf8416 0x1520f1c0a7015a 0x8d414e805582d2)) (q (w 0xf720b4c4410576 0x16002829d8716 0x28a077c10501dd 0x50c10b42b18712) (w 0x7641d682a9042f 0xf141198151011a 0x93c15d851507ea 0x546208840d0816)))) (q (q (q (w 0x5840a8823700f9 0x54600283890562 0x8cc11684c105f9 0xac415d816107ea) (w 0x9540a8828f0822 0x7ca0a8c1b5000a 0xec202ac2bb00aa 0x76404682a9042e)) (q (w 0x8cc11e822d0792 0x10f415d824f00aa 0xe620dac43b0882 0xcc0c884df039e) (w 0xf74017842f06b2 0x8bc1e481a90362 0x110402a8233047a 0x140a881b50876))) (q (q (w 0x12f42174055817e 0x8a412181c9067a 0x2fe0ec843b0466 0x79c0a8c36b07b9) (w 0x6c60028055045a 0x56c0f3835b0839 0x12da0adc11506d6 0x45c1e682b303ea)) (q (w 0xca0dac15b07ba 0x6d40f08185017e 0x140ad82dd0482 0x12fa002c0550362) (w 0x15c03383e9064e 0x154033817680ab 0x10ca02ac0050482 0x80a02ac05502d2)))))) (q (q (q (q (q (w 0xcc0e1803f005a 0x1402a820b0422 0xfc03584f4807f 0x7dc1b7403f800a) (w 0xac01682b680ab 0x141298151017f 0xdac1fe4151807e 0x56e0028321007e)) (q (w 0x4a405d84b9079d 0x2fc09a81390566 0x78c0158025005a 0xb74002815b024a) (w 0x1424002c03f02a2 0x941ba8004804b 0x3dc06380d0800b 0x58c1e4402581ea))) (q (q (w 0x2fe0268420807f 0xd0409c804102a5 0x2b405580a1014a 0x2b60f384b08157) (w 0xf22063c0670621 0x110a068c3b10106 0x46406c412585ae 0x4a609e82aa8233)) (q (w 0x8920a8c06100f9 0x13b41a0415b80b6 0x73c12241698086 0x5860b084c682ef) (w 0x4dc09a81130141 0x59e11f81668363 0xab4154811d013d 0x6d615d8380813f)))) (q (q (q (w 0xa6a0e1c1db044d 0x76c0ff41c98972 0x79e07e829e83c7 0x91a069c0d301fd) (w 0x4fc00940ff839a 0x4fe11c816302d6 0xf5c00181270269 0xe07480bb0922)) (q (w 0x31c00184630145 0x92063c1370007 0x1244063810d0006 0x92001c0030272) (w 0x31e001812f0922 0x118c0638081058d 0x118c20c40c78006 0x972001c0c70006))) (q (q (w 0x3bc07880c78202 0x8340fd40e9821a 0xb641c483eb07d2 0x42427282ff049e) (w 0xc240528131006a 0x3dc0ab81150226 0x12b4003842905ea 0x2960898131042a)) (q (w 0xa32077c19103c5 0x145c20340d581aa 0xd1424440f7875a 0x35c1454101854a) (w 0x3141be80b683c7 0x7ce16c8434816f 0xfea0fac2d7087d 0xa8403e81f787c6))))) (q (q (q (q (w 0x8461da82368407 0xa10ac2db087d 0xe14018821505b6 0x1f402b8225098a) (w 0x85e0e281a90422 0x149c06d82190865 0x89e11b83b500fa 0x85e1da8281042e)) (q (w 0x10ca113c3b5044d 0x89c23482370a4e 0xb442564227876a 0x110c0a0816a8453) (w 0x42c16c80fd019e 0xb34267819b033a 0xf6c215806d0056 0x6e409081ef0452))) (q (q (w 0x1c416982d501c2 0xbb417b838500e6 0x15c1128339098a 0x1bc1da823700fa) (w 0x7140d481c702c6 0x129a036c085043e 0x84403e808580ce 0x89c1da806d087a)) (q (w 0x8dc114406d842e 0x85c03683a30732 0x844125406d876a 0xac1668186819f) (w 0x8dc03e84a700d2 0xac2674069876a 0x8dc03e84a700d2 0x33c0364069876a)))) (q (q (q (w 0x89a036c203007a 0x1b411c82110496 0xf2036c203007a 0x1a2067c2030422) (w 0x1ec04883c90452 0x80c01e806d019e 0xed402f84a680d3 0x10c139406d80fa)) (q (w 0x33c03d806d0132 0x1a60348203007a 0xac10d82cd0581 0x86429b83c90866) (w 0x1b602b82d10142 0x6a40368531094d 0xed403e807b00fe 0xd8c259801d038a))) (q (q (w 0x76108807b011e 0xac0d482cd0341 0x3d405e80a100da 0x1ec03f808f003a) (w 0x84403e84b306c6 0xf410183b500d2 0x10bc2238084803b 0xae03e801d0406)) (q (w 0x74015804707c9 0x29409b402b807a 0x794025820680d3 0x19c08c404b832a) (w 0x2dc1e7838280db 0x31408a850101ca 0x4d409c8455024e 0x82c121407b822a))))))) (q (q (q (q (q (q (w 0x1a60348132810b 0xaa047c0cb0055 0x9c401540a18376 0x32e157802a818b) (w 0x12067c083027d 0x18c1bf40058586 0xec40a184428217 0x31e08280c68233)) (q (w 0x133a082c19103f1 0x93412a82ad0212 0x13440824127854e 0x12c124413f81fe) (w 0x79a025c11703ca 0x37404e411783a2 0x13e4005805b00b2 0xbac00f814f050e))) (q (q (w 0xd0c18c84c506a2 0x4041498147067a 0x8f40e0839b074a 0x7a2005c1ab0742) (w 0xe6403a839f05ae 0xae420e83a6803f 0x88416981d903b6 0xcf419f84c5070e)) (q (w 0x22c00f800a80b3 0x16403781c10482 0xe5c1cc8075073e 0x2e0d5823902c6) (w 0xe9c141824d0a05 0xe140ec81db06a2 0xb6c1d2803107c2 0x1d41cf800b0742)))) (q (q (q (w 0x8e40d583970732 0x304135400b82c6 0x3ec009401f8186 0x4e11c8163019e) (w 0x1ea018c20b03f1 0x140c075802d0052 0x11403e4029822a 0x116023833a805b)) (q (w 0x65a02cc37d03e1 0x75c053408b817a 0x110204ec0bd04ae 0x2f404e8251095a) (w 0x1b417e409d807a 0x2741fe841104a2 0xb34014406d82fa 0x2761fe8411022a))) (q (q (w 0x30601581c1032d 0x3417440c3817a 0x37605e8197019f 0x87c01e806d013a) (w 0x372036c02b0382 0x16204ec02b0382 0x16609682fd00ce 0x30604e83fd0182)) (q (w 0x30406ec3e30781 0xff403a809d07fa 0x8041a040c1813a 0x4060be80eb801a) (w 0x53202cc05907f9 0x6a4209829101aa 0xe1411081b505aa 0xdc41b6821d06f2))))) (q (q (q (q (w 0x16409c8109055a 0x37409d8043075a 0xf1411c84e3049a 0x40420181db04ae) (w 0x1b415380c107fa 0x564078405987c6 0x5ac0da80f90886 0xdcc1b682ed06f2)) (q (w 0x3441d881db024e 0x10c09d803f0066 0x12b4153825704fa 0x16405e80cf0a36) (w 0xa9c060817d04ae 0x27202cc03d00da 0x204280406d84ae 0x184256806d09fe))) (q (q (w 0x36a040c0bd09ca 0x94406140c1817a 0x64c01c81fe8187 0x88411181ad00ba) (w 0x841b8832b043a 0x76c13e80a7024e 0xec40618441013a 0xcc060851b0086)) (q (w 0x139404083db0856 0x1bc01580bd019e 0xe40d6805c8043 0x14c1e38357006e) (w 0x101c07b803983b6 0x1dc208807f0122 0xffc037802b00f6 0x18404683ad07aa)))) (q (q (q (w 0x3ac1f1840307fa 0x164010840107fa 0xebc2034021807a 0x7541ee405387fa) (w 0x2f404084350122 0xf4010823500a6 0x114c14e402180b2 0x83401c4053882a)) (q (w 0x1660a880528073 0x63411a83af07d5 0x64400383090356 0x9f421480e30052) (w 0x70402c8035008e 0x87c02980750056 0x22401c830880b3 0xbe41f58029046a))) (q (q (w 0x9f417a84290136 0x176015821f008e 0x22401c807b092d 0xac243805d046a) (w 0x841f7845908f2 0x16404683bd075e 0x14c030803d00ea 0x5aa01cc02100de)) (q (w 0x5404f801f01f6 0xbdc1a783610016 0xcd419982bf05da 0xc06680df0672) (w 0xf840d3822105de 0x93c04181630472 0xc0a005c02b0356 0x41c09c401f812a)))))) (q (q (q (q (q (w 0xc240ed800a80a7 0xbec0718029000e 0x9f421482f50136 0xac0e0821f05fe) (w 0x11402380750042 0x874110400b8072 0x4ac0ed81ab06e2 0xbfc25f8309000e)) (q (w 0x38c02981090226 0x19c08380a709fe 0xac0e0821f00fa 0x8e400580750042) (w 0x2e01e800b005a 0xb621682370829 0x602022c2d90231 0x3840cf824f04b2))) (q (q (w 0xb4c0f781210372 0xddc137826d05aa 0xd3c1c2807100e6 0xcd426282f7063e) (w 0xac0c8814f0672 0x2e40178033066e 0xf6c21d81c101b6 0xb4140802b0856)) (q (w 0x87c15183c9082a 0x1fc01c800b007e 0x16c14c402d8042 0xa5c009813d0152) (w 0x5400b816b04f2 0xec407e82df022e 0x10d404b80950732 0xbdc17584c3028e)))) (q (q (q (w 0xe441c6838f05da 0x10ac21b83db0056 0xaf4054401380fe 0x16613b8279062a) (w 0xd9c176812902d5 0xa64172805900ca 0x56a02cc0fd0056 0x5400b8059035a)) (q (w 0x5601582e7043a 0x54186804502d5 0x2541cc83b101fa 0x10ac21b83db012e) (w 0xb5414b829500fe 0x51200ac01305a6 0x5ac13a8279023e 0x26407e82df00a2))) (q (q (w 0x10dc1ed802b0732 0x9fc1a0401780fe 0xec419784430292 0x34c049810304f6) (w 0xd0c17682eb002e 0x10d40a381cd0692 0xb541698297002a 0x8421d802b0026)) (q (w 0xf242168439082a 0xe401f821f0546 0x2c016843d00fe 0x9bc15a84408027) (w 0xc8c1a5850f03f2 0x43c0c88243067a 0xbc1ee80330582 0x40c21a827b0172))))) (q (q (q (q (w 0x25c069830b0126 0x1fc21d802b0382 0x2c0098214802b 0x110408881c8802f) (w 0x2ec16b84430576 0x10b421c82cb026e 0x5c04c80410086 0x105401082b9002a)) (q (w 0x10f410f80390546 0x2c009843f005a 0x5e04a8198802b 0x24c21a81770731) (w 0x10d2016c07f012a 0xa8c22184a105b6 0x130c01682d70762 0x10fc00a82d3071e))) (q (q (w 0xa8c015807f0026 0xe4005803f043e 0xc8c1f681fc8027 0xa8c0688243067a) (w 0xcc0c8821f0072 0xb0401580210876 0x2c20a801309b6 0x10fc1f680a0802b)) (q (w 0x110c0cc811905b6 0x105400984db0066 0x5421a80210876 0x5421a82d90016) (w 0xc4c20a40158016 0x2e0058013002a 0xff40e9807d03ee 0x19c184400b8016)))) (q (q (q (w 0x109c23280a28027 0x50c10780a0802b 0x119412d84268043 0x1102016c44102be) (w 0x841df402f802a 0x10405284970936 0x11fc03e84e1006a 0x10440aa842700ea)) (q (w 0xbe0168441005e 0xbc01cc0130881 0x1104009802c805f 0x31c07980148027) (w 0x4c2208493021a 0x109c01784990072 0x2f400240138822 0x8bc0b0815c802b))) (q (q (w 0xa0c14281a9019a 0x5e4073402d8526 0x784009402f82fa 0x11608880128073) (w 0x4a02cc2510025 0xa9c12a405b822a 0x1be281801280bb 0x4a038c4ff0025)) (q (w 0xa9c0f54073879a 0x1ee1b2801280ef 0x4a040c22b0025 0xa9c08d408382ca) (w 0x24e0e58012811b 0x4a04ec1830025 0x12c009409f815a 0x1b6153806c8097))))))))) (q (q (q (q (q (q (w 0x4e2009c0290025 0xf62014c0470a46 0x2c202404781da 0x29600584328143) (w 0xc12054c1cd09bd 0x7b408240ad823a 0x30619181cd0346 0x70c00381ab07c9)) (q (w 0x30e02b806709aa 0x28e03b81670145 0xb2063c00b0905 0xcfc2488351070e) (w 0x83412182d7067a 0x8cc1dd84950112 0x1ac03b8169000a 0x62c0c48485018e))) (q (q (w 0xc1c01581c108ae 0x78c247824f00ea 0x10e4132807b04c6 0x97c13084bb07ee) (w 0xb605a80af0166 0x62c0c4806b0145 0x1ec01581c108ae 0x97c0f1807504ca)) (q (w 0xf0c016843904c6 0x2cc05a80af0092 0x126109802d818e 0x9203bc02d0105) (w 0xb40744025805a 0xb601680b680f7 0x13e0b98175009d 0xc2041c2d708cd)))) (q (q (q (w 0x1172018c17302de 0x1540de40a38506 0x105c01c816d0092 0x1240d282f88093) (w 0x24c17c4049882e 0x119a049c41700b2 0x1ac06c40af85b2 0x24c20b842b00b6)) (q (w 0x10ac01a80708167 0xa0c1aa84cb0462 0xb64064805908ba 0x2cc05e82db08c2) (w 0x105c0ba81710092 0xd341a982828093 0x5d40b8816f04d2 0x117405782db08c2))) (q (q (w 0xc02024c04908b2 0x12421580d700b6 0x107a024c3ff082e 0x8c41d98467006a) (w 0x52c265820d0416 0x5bc24e81cd063a 0x112420b817302e2 0x114420b805b0056)) (q (w 0x166230842b0092 0x16420b8039017d 0x24c05140718382 0xc6c1a9817500e2) (w 0x5c40248451093a 0x13ca038c16f08c2 0x16401c841700aa 0xbe201cc071088a))))) (q (q (q (q (w 0x1c422280390096 0x1da01cc41700b2 0x12e20b804d00aa 0x5b416b809f0155) (w 0x42a02ac039082e 0x2241e583b30082 0x21202cc417010e 0x164041803109a2)) (q (w 0x12422880550466 0xc602584490072 0xc6018800b0899 0x105c25a805f05f1) (w 0x8340b483b28073 0x12620b842b02da 0x52c0e783f90735 0x111421580610092))) (q (q (w 0x5bc01c8449003a 0x76228817302e2 0x33406b828908b9 0x11841cd84ef057e) (w 0x7e405481cf0652 0x1d422480490296 0x5bc015842b07fe 0x105c0b9817502e2)) (q (w 0x114400e83cb010e 0x7e410783b2803b 0xdc4035832b003e 0x5bc005804f089a) (w 0x112400e803102e6 0x119c20b842b00ea 0x10fa005c01d05b2 0x1e2001c40f0006)))) (q (q (q (w 0x29200ec0a509ea 0x54092401f843e 0x91c0e783990616 0x10540158323067a) (w 0x13d403e401587fa 0x540fe80350063 0x10ec0c8807f086a 0xfc0b540158056)) (q (w 0x5201cc32d05da 0x19200ac43305b6 0x46413a82c906be 0xb6401fc02b0886) (w 0x10ec04b80950732 0x7400f80150006 0x14404c4049882a 0x18c00c803b0036))) (q (q (w 0x403e82f105e6 0xd4004801105c2 0x4fc06280a903ba 0x540018049086a) (w 0xac0c8801f0866 0x7403f83db082a 0x11a000c00b0876 0xb34006808d021e)) (q (w 0x105401581c1009a 0x5e00b8184802b 0xc402082c103e5 0x540198001002e) (w 0x60528415003a 0x8ec18b82cf035d 0x68c1c382e502fe 0x4401180090182)))))) (q (q (q (q (q (w 0x2a4047833d067e 0x6440e6813f01fe 0xcc160800b0056 0x7d4052821f07b6) (w 0x3404e80468023 0x29200ac4150002 0x10400840198062 0x10ec00e807f0032)) (q (w 0x10d420a80150002 0x4400284428023 0x7f2002c415086a 0x3d401a80f90072) (w 0xcc00b81390322 0xac00681530246 0x24421d807f07fa 0x7400280950232))) (q (q (w 0x14cc21f4011882a 0x114019827b0042 0x4dc0998035009a 0x421d83fd0022) (w 0x1404a83b1082a 0x139a000c443003a 0x1341a58205031e 0x194104801706ba)) (q (w 0x405c8275007e 0x25421d802b0886 0xc00e80970732 0xb6420a800505b6) (w 0xa41ee4001800a 0xff420a8001017a 0x10b4296851a8003 0x41fe84150176)))) (q (q (q (w 0x408983408003 0xf8c09a40058802 0x12b40364005800a 0x160008005017a) (w 0x16c03981bf05f9 0x2002c001000a 0xf9c000401180ea 0x113a00ac3e30142)) (q (w 0x41c05881df03b6 0x2e4084805b000e 0x5ec225845b005e 0x7040d88137026a) (w 0x6dc00880050056 0x3ba008c001002a 0x93c227826f0662 0x1c03780b10322))) (q (q (w 0xb8c21482ff0682 0xd40db802b0382 0x5428f82530172 0x1400881310002) (w 0x76c065845e802f 0xd04071806f0322 0x9f4171842905fe 0x5c02b806b09aa)) (q (w 0x1401581c10172 0x440008015036e 0x1ec0108002802f 0xd1c21482f505fe) (w 0x540db800502ae 0x40348011006a 0x113a001c0170266 0x117c058824f03f6))))) (q (q (q (q (w 0xbfc14781b302f6 0xac0e080270852 0x10401a8015036e 0x20402e80690022) (w 0x4cc08480050002 0x30a001c003002e 0x12b400980ef064a 0xd4097827d09aa)) (q (w 0xc006802b0382 0x2b2002c00100d6 0xaa4004800f006e 0xd841c981ff0256) (w 0xcd419984ef0996 0x1c06181db049e 0x70426a809b0756 0xac0c8800100ce))) (q (q (w 0x70402e80e30016 0x403580030086 0x14a003c02b04ce 0x4002800700b6) (w 0x16000806b0142 0x704053808b05fd 0x19c001800d0056 0xcc00282a10002)) (q (w 0x2002c003001a 0x94002800306fa 0x1e00a80030002 0xb42004c15f0001) (w 0x40018007025e 0x141c072802c8017 0x4b400580090142 0x40018005000e)))) (w 0x7a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872407 : (runProg 5 (evenMask 217) (s1872407,get4 s1872407 0) p1872407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h32 h55 h59 h61 h62 h67 h69 h79 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872407 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z2217 u111 111) u123 123),(R Z4021 u23 23),(R (R u1 Z18 1) u2 2)⟩,⟨Z788,Z2700,Z4122,Z788⟩,⟨Z1212,Z3524,Z1212,Z1212⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3866,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z406,(R (R Z2297 u47 47) u61 61),(R Z4043 u27 27),Z406⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2884 u55 55) u64 64),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1308 18),Z3706,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u98 Z1826 98),Z3909,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u79 Z544 79),Z2435,(R Z4062 u29 29),(R u79 Z544 79)⟩,⟨(R u18 Z972 18),(R Z3017 u126 126),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u32 Z1412 32),Z3760,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z1958,Z3938,Z1958,Z1958⟩⟩,⟨⟨(R u79 Z647 79),(R u98 (R u82 Z2583 82) 98),Z4095,(R u79 Z647 79)⟩,⟨(R u18 Z1095 18),Z3321,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1500,Z3829,Z1500,Z1500⟩,⟨Z2102,Z3991,Z2102,Z2102⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2223,(R Z4027 u23 23),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z796 32),(R (R Z2726 u55 55) u61 61),Z4137,(R u32 Z796 32)⟩,⟨Z1235,Z3613,Z1235,Z1235⟩,⟨(R u98 Z1740 98),Z3875,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2307,(R Z4048 u27 27),(R u65 Z447 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2933 u59 59) u61 61),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1329 82),Z3721,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1852,Z3916,Z1852,Z1852⟩⟩,⟨⟨(R u79 Z551 79),(R u128 Z2480 128),Z4081,(R u79 Z551 79)⟩,⟨(R u82 Z1009 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1424,Z3764,Z1424,Z1424⟩,⟨(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z3945 u29 29),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R (R Z2010 u71 71) u111 111) u119 119)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z2615 u55 55) u59 59),Z4100,(R u79 Z657 79)⟩,⟨(R u82 Z1113 82),Z3333,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3833,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2112,Z3998,Z2112,Z2112⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z2242,(R Z4031 u23 23),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u79 Z807 79),Z2753,Z4146,(R u79 Z807 79)⟩,⟨Z1265,Z3620,Z1265,Z1265⟩,⟨Z1763,Z3879,Z1763,Z1763⟩⟩,⟨⟨Z460,(R (R Z2328 u111 111) u125 125),(R Z4054 u29 29),Z460⟩,⟨(R u82 Z910 82),(R (R Z2960 u123 123) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1381,Z3735,Z1381,Z1381⟩,⟨Z1892,(R Z3924 u29 29),Z1892,Z1892⟩⟩,⟨⟨Z565,Z2525,Z4085,Z565⟩,⟨Z1051,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z1051,Z1051⟩,⟨(R Z1441 u96 96),Z3801,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2021,Z3950,Z2021,Z2021⟩⟩,⟨⟨Z694,(R (R Z2642 u119 119) u123 123),Z4112,Z694⟩,⟨(R (R Z1177 u95 95) u119 119),Z3385,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3840,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R u98 Z2151 98),Z4006,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R (R (R u7 Z321 7) u15 15) u23 23),Z2255,(R Z4037 u27 27),(R (R (R u7 Z321 7) u15 15) u23 23)⟩,⟨(R Z829 u96 96),Z2776,Z4162,(R Z829 u96 96)⟩,⟨Z1280,Z3680,Z1280,Z1280⟩,⟨(R Z1795 u67 67),(R Z3902 u29 29),(R Z1795 u67 67),(R Z1795 u67 67)⟩⟩,⟨⟨Z521,(R u62 Z2339 62),(R Z4058 u29 29),Z521⟩,⟨Z917,Z2965,Z917,Z917⟩,⟨(R (R Z1393 u95 95) u123 123),Z3741,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u34 Z1924 34),Z3931,(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩,⟨⟨Z625,(R u34 (R u18 Z2557 18) 34),Z4091,Z625⟩,⟨(R Z1072 u69 69),(R u128 (R u127 Z3296 127) 128),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3816,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2064,(R Z3984 u27 27),Z2064,Z2064⟩⟩,⟨⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),Z2654,Z4118,(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111)⟩,⟨Z1182,Z3458,Z1182,Z1182⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3858,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2191 u47 47) u59 59),Z4014,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2219 u111 111) u123 123),(R Z4023 u23 23),(R u65 Z31 65)⟩,⟨(R u32 Z789 32),(R (R Z2721 u55 55) u61 61),Z4126,(R u32 Z789 32)⟩,⟨Z1214,Z3553,Z1214,Z1214⟩,⟨(R u98 Z1730 98),Z3868,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2299 u47 47) u61 61),(R Z4045 u27 27),(R u1 Z421 1)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u128 Z2900 128),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1316 82),Z3716,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1827 98),Z3913,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z2458 u47 47) u64 64),(R Z4063 u29 29),(R u79 Z545 79)⟩,⟨(R u18 Z985 18),Z3071,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u32 Z1413 32),Z3761,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3942,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R u79 Z648 79),(R u98 (R u82 Z2586 82) 98),Z4096,(R u79 Z648 79)⟩,⟨(R u82 Z1103 82),Z3323,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3830,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2103,Z3992,Z2103,Z2103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2229,(R Z4028 u23 23),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u32 Z797 32),(R (R Z2748 u119 119) u125 125),Z4139,(R u32 Z797 32)⟩,⟨(R (R Z1256 u27 27) u29 29),Z3616,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 Z1742 98),Z3876,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2323 u111 111) u125 125),(R Z4051 u29 29),(R u65 Z449 65)⟩,⟨(R u82 Z901 82),(R (R Z2934 u59 59) u61 61),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u82 Z1332 82),Z3722,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1866,Z3921,Z1866,Z1866⟩⟩,⟨⟨Z554,(R u128 Z2481 128),Z4082,Z554⟩,⟨(R u82 Z1010 82),(R u128 Z3110 128),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1428,Z3784,Z1428,Z1428⟩,⟨Z2011,Z3947,Z2011,Z2011⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z2616 u55 55) u59 59),Z4103,(R u79 Z660 79)⟩,⟨(R u82 Z1115 82),Z3335,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3835,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2114,Z4000,Z2114,Z2114⟩⟩⟩,⟨⟨⟨Z249,Z2250,(R Z4032 u23 23),Z249⟩,⟨(R u79 Z808 79),(R u62 Z2755 62),Z4148,(R u79 Z808 79)⟩,⟨Z1273,Z3639,Z1273,Z1273⟩,⟨Z1764,Z3881,Z1764,Z1764⟩⟩,⟨⟨Z471,Z2329,(R Z4055 u29 29),Z471⟩,⟨(R u82 Z912 82),(R (R Z2961 u123 123) u125 125),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3737,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1900 u69 69),Z3926,(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩,⟨⟨Z597,Z2537,Z4086,Z597⟩,⟨Z1053,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z1053,Z1053⟩,⟨(R Z1446 u96 96),Z3803,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2031,Z3959,Z2031,Z2031⟩⟩,⟨⟨Z695,(R (R Z2646 u119 119) u123 123),Z4114,Z695⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z3427,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3841,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R u98 Z2154 98),Z4008,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩,⟨⟨⟨Z353,Z2257,(R Z4039 u27 27),Z353⟩,⟨Z830,(R Z2805 u126 126),Z4165,Z830⟩,⟨Z1286,Z3682,Z1286,Z1286⟩,⟨(R Z1796 u67 67),Z3904,(R Z1796 u67 67),(R Z1796 u67 67)⟩⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R u62 Z2341 62),(R Z4059 u29 29),(R (R Z533 u15 15) u27 27)⟩,⟨Z948,(R u62 Z2966 62),Z948,Z948⟩,⟨Z1394,Z3756,Z1394,Z1394⟩,⟨(R u98 Z1932 98),Z3933,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z627,(R u34 (R u18 Z2560 18) 34),Z4092,Z627⟩,⟨(R Z1074 u69 69),(R u128 (R u127 Z3298 127) 128),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3823,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2076,(R Z3985 u29 29),Z2076,Z2076⟩⟩,⟨⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z2655,Z4119,(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111)⟩,⟨(R u32 Z1199 32),Z3488,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3859,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2193 u47 47) u59 59),(R (R Z4017 u23 23) u27 27),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2221 u111 111) u123 123),(R Z4024 u23 23),(R u65 Z32 65)⟩,⟨(R u32 Z791 32),(R (R Z2722 u55 55) u61 61),Z4134,(R u32 Z791 32)⟩,⟨Z1215,Z3559,Z1215,Z1215⟩,⟨(R u98 Z1732 98),Z3873,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2300 u47 47) u61 61),(R Z4046 u27 27),(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u128 Z2903 128),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1323 82),Z3718,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1828 98),Z3914,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z548,(R (R Z2459 u47 47) u64 64),Z4079,Z548⟩,⟨(R u82 Z998 82),(R (R Z3093 u59 59) u64 64),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1418 u27 27),Z3762,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3943 u23 23),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R (R Z2008 u71 71) u111 111) u119 119)⟩⟩,⟨⟨Z654,(R u98 (R u82 Z2587 82) 98),Z4098,Z654⟩,⟨(R u82 Z1107 82),Z3325,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1534,Z3831,Z1534,Z1534⟩,⟨Z2106,Z3994,Z2106,Z2106⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z2230,(R Z4029 u23 23),(R (R Z191 u66 66) u67 67)⟩,⟨(R u79 Z804 79),(R (R Z2750 u119 119) u125 125),Z4142,(R u79 Z804 79)⟩,⟨Z1262,Z3618,Z1262,Z1262⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3877,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2325 u111 111) u125 125),(R Z4052 u29 29),(R u65 Z450 65)⟩,⟨(R u82 Z903 82),(R (R Z2938 u59 59) u61 61),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1369,Z3724,Z1369,Z1369⟩,⟨Z1867,(R Z3922 u23 23),Z1867,Z1867⟩⟩,⟨⟨(R u79 Z557 79),Z2488,Z4083,(R u79 Z557 79)⟩,⟨Z1023,(R u128 Z3115 128),Z1023,Z1023⟩,⟨Z1429,Z3786,Z1429,Z1429⟩,⟨Z2019,Z3948,Z2019,Z2019⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z2619 u55 55) u59 59),Z4105,(R Z669 u69 69)⟩,⟨Z1156,Z3339,Z1156,Z1156⟩,⟨Z1659,Z3837,Z1659,Z1659⟩,⟨(R u34 Z2125 34),Z4003,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩,⟨⟨⟨Z261,Z2252,(R (R Z4034 u27 27) u29 29),Z261⟩,⟨(R u79 Z810 79),(R u62 Z2767 62),Z4150,(R u79 Z810 79)⟩,⟨Z1274,Z3641,Z1274,Z1274⟩,⟨Z1789,Z3896,Z1789,Z1789⟩⟩,⟨⟨Z512,(R u62 Z2332 62),(R Z4056 u29 29),Z512⟩,⟨(R u82 Z914 82),(R Z2962 u123 123),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3738,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z1901 u69 69),Z3927,(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩,⟨⟨Z610,Z2538,Z4089,Z610⟩,⟨Z1058,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z1058,Z1058⟩,⟨Z1478,Z3805,Z1478,Z1478⟩,⟨Z2041,(R Z3981 u23 23),Z2041,Z2041⟩⟩,⟨⟨(R u79 Z751 79),Z2652,Z4115,(R u79 Z751 79)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z3445,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3848,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R u98 Z2160 98),Z4010,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩,⟨⟨⟨Z399,Z2275,(R Z4040 u27 27),Z399⟩,⟨(R u18 (R u1 Z836 1) 18),Z2859,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1297 18),Z3683,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1799,Z3906,Z1799,Z1799⟩⟩,⟨⟨(R u79 Z539 79),(R u62 Z2345 62),(R Z4060 u29 29),(R u79 Z539 79)⟩,⟨Z961,(R u62 Z2984 62),Z961,Z961⟩,⟨(R u32 Z1406 32),Z3758,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u98 Z1936 98),Z3934,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R (R Z639 u15 15) u29 29),(R u34 (R u18 Z2561 18) 34),Z4093,(R (R Z639 u15 15) u29 29)⟩,⟨(R u18 Z1077 18),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3826,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2080,(R Z3986 u29 29),Z2080,Z2080⟩⟩,⟨⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z2656,Z4120,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨(R u32 Z1202 32),Z3489,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3860,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2195 u47 47) u59 59),(R (R Z4018 u23 23) u29 29),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z2222 u111 111) u123 123),(R Z4025 u23 23),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u32 Z793 32),(R (R Z2724 u55 55) u61 61),Z4135,(R u32 Z793 32)⟩,⟨Z1218,Z3582,Z1218,Z1218⟩,⟨(R u98 Z1735 98),Z3874,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2302 u47 47) u61 61),(R Z4047 u27 27),(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2912,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1325 82),Z3719,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1829 98),Z3915,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2460 u47 47) u64 64),Z4080,(R u79 Z550 79)⟩,⟨(R u82 Z1007 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1423,Z3763,Z1423,Z1423⟩,⟨(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z3944 u27 27),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R (R Z2009 u71 71) u111 111) u119 119)⟩⟩,⟨⟨(R u79 Z656 79),Z2594,Z4099,(R u79 Z656 79)⟩,⟨(R u82 Z1108 82),Z3327,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1552 u96 96) u126 126),Z3832,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨Z2109,Z3996,Z2109,Z2109⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z2233,(R Z4030 u23 23),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u79 Z805 79),(R (R Z2752 u119 119) u125 125),Z4144,(R u79 Z805 79)⟩,⟨Z1264,Z3619,Z1264,Z1264⟩,⟨Z1746,Z3878,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2326 u111 111) u125 125),(R Z4053 u29 29),(R u65 Z452 65)⟩,⟨(R u82 Z909 82),(R (R Z2959 u123 123) u125 125),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1375,Z3733,Z1375,Z1375⟩,⟨Z1877,(R Z3923 u27 27),Z1877,Z1877⟩⟩,⟨⟨(R Z562 u67 67),Z2499,Z4084,(R Z562 u67 67)⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1430,Z3789,Z1430,Z1430⟩,⟨Z2020,Z3949,Z2020,Z2020⟩⟩,⟨⟨Z671,(R (R Z2620 u55 55) u59 59),Z4110,Z671⟩,⟨(R (R Z1176 u71 71) u95 95),Z3341,(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3839,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R u34 Z2137 34),Z4005,(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩⟩,⟨⟨⟨(R u7 Z307 7),Z2254,(R Z4036 u27 27),(R u7 Z307 7)⟩,⟨(R u79 Z812 79),(R u62 Z2768 62),Z4155,(R u79 Z812 79)⟩,⟨Z1277,Z3670,Z1277,Z1277⟩,⟨(R Z1794 u67 67),(R Z3901 u27 27),(R Z1794 u67 67),(R Z1794 u67 67)⟩⟩,⟨⟨Z516,Z2333,(R Z4057 u29 29),Z516⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2964 u123 123) u125 125),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3739,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R Z1903 u69 69),Z3929,(R Z1903 u69 69),(R Z1903 u69 69)⟩⟩,⟨⟨Z618,Z2539,Z4090,Z618⟩,⟨Z1064,(R u128 (R u127 Z3295 127) 128),Z1064,Z1064⟩,⟨Z1490,Z3806,Z1490,Z1490⟩,⟨Z2043,(R Z3982 u23 23),Z2043,Z2043⟩⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2653,Z4117,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z3456,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3854,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2170,Z4012,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R Z402 u71 71),Z2276,(R Z4041 u27 27),(R Z402 u71 71)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2883 u55 55) u64 64),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1303 18),Z3684,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u34 Z1811 34),Z3907,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z541,Z2359,(R Z4061 u29 29),Z541⟩,⟨(R Z966 u67 67),Z2989,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u32 Z1411 32),Z3759,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u98 Z1937 98),Z3937,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u79 Z645 79),(R u98 (R u82 Z2577 82) 98),Z4094,(R u79 Z645 79)⟩,⟨(R u18 Z1083 18),Z3317,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3828,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2089,Z3990,Z2089,Z2089⟩⟩,⟨⟨Z777,Z2699,Z4121,Z777⟩,⟨Z1211,Z3495,Z1211,Z1211⟩,⟨(R u34 Z1723 34),Z3861,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R Z2196 u47 47) u59 59),(R Z4020 u23 23),(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872407 ok1872407)
