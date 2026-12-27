import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 50033081278475) (lf 2072801) (lf 17314234378)) (node (lf 102265185861787) (lf 50033618214931) (lf 3244369) (lf 102265185861787)) (node (lf 102266259734699) (lf 68725718605909) (lf 128652524994576) (lf 102266259734699)) (node (lf 1414163272303001642) (lf 15638003880) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 112161729937549) (lf 7315497035) (lf 3244303) (lf 112161729937549)) (node (lf 88521357615247) (lf 14564368595) (lf 3162467) (lf 88521357615247)) (node (lf 1433647) (lf 139103322218653) (lf 102265050841116) (lf 1433647)) (node (lf 8389107757) (lf 8389501035) (lf 8389107757) (lf 8389107757))) (node (node (lf 13892968591) (lf 12322848423588720623686) (lf 3359023) (lf 13892968591)) (node (lf 123705863954577) (lf 118761685926038) (lf 3457393) (lf 123705863954577)) (node (lf 3288719405) (lf 12986944728738600517712) (lf 133051511095326) (lf 3288719405)) (node (lf 14228750536) (lf 202317119488048) (lf 14228750536) (lf 14228750536))) (node (node (lf 1761431) (lf 6510223437) (lf 3178821) (lf 1761431)) (node (lf 1892519) (lf 51133398212635) (lf 3383707) (lf 1892519)) (node (lf 16308936883) (lf 16242229475) (lf 133054732320846) (lf 16308936883)) (node (lf 15503843527) (lf 1675407238955417684) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 1368207) (lf 12175328513094859710474) (lf 3195139) (lf 1368207)) (node (lf 85837127663781805736280084) (lf 120410953392339) (lf 3490135) (lf 85837127663781805736280084)) (node (lf 1417261) (lf 105180088500219139439820828) (lf 1294366) (lf 1417261)) (node (lf 103916399583387) (lf 1630362445917470794) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 43432789811215) (lf 14027432139) (lf 3408159) (lf 43432789811215)) (node (lf 87421510402190) (lf 14832836821) (lf 3408231) (lf 87421510402190)) (node (lf 25841409253391) (lf 6510338139) (lf 123155772080156) (lf 25841409253391)) (node (lf 103916399599773) (lf 8389500973) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 5570207763) (lf 113813078204559) (lf 3522863) (lf 5570207763)) (node (lf 1417385) (lf 53332287348821) (lf 3277173) (lf 1417385)) (node (lf 3288702993) (lf 15101305049) (lf 113262180548666) (lf 3288702993)) (node (lf 56630687899719) (lf 1666395641519685682) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 50031738724379) (lf 123709085573325) (lf 3342661) (lf 50031738724379)) (node (lf 1400875) (lf 12765570287405265141786) (lf 3506559) (lf 1400875)) (node (lf 16443220149) (lf 1612345848116297766) (lf 128657222615126) (lf 16443220149)) (node (lf 5973286983) (lf 958553) (lf 5973286983) (lf 5973286983)))) (node (node (node (lf 1630375) (lf 129207314784459) (lf 3326211) (lf 1630375)) (node (lf 18144022454295) (lf 119861130461395) (lf 3178845) (lf 18144022454295)) (node (lf 4094042157) (lf 123709890977997) (lf 1753174) (lf 4094042157)) (node (lf 102816283967642) (lf 130307900334283) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9961593105863934074890) (lf 15906513101) (lf 3178789) (lf 9961593105863934074890)) (node (lf 53328528793629) (lf 12617996333166656897094) (lf 3391851) (lf 53328528793629)) (node (lf 1360112928808026126) (lf 6376087639) (lf 95668115193886) (lf 1360112928808026126)) (node (lf 4094042145) (lf 130307900154029) (lf 4094042145) (lf 4094042145))) (node (node (lf 3422773267) (lf 114363102445710) (lf 3391803) (lf 3422773267)) (node (lf 19730841639) (lf 5973401673) (lf 3424633) (lf 19730841639)) (node (lf 97318524493969) (lf 1013430876934635680) (lf 126456320278586) (lf 97318524493969)) (node (lf 1468229559387750471) (lf 134156727894194) (lf 1468229559387750471) (lf 1468229559387750471))) (node (node (lf 50029859659787) (lf 123709085556881) (lf 3162443) (lf 50029859659787)) (node (lf 58827026554891) (lf 120960977617050) (lf 86871082516496) (lf 58827026554891)) (node (lf 11946737814) (lf 127558852821158) (lf 138553095848026) (lf 11946737814)) (node (lf 14564270279) (lf 68727329366109) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 2885902347) (lf 128657491853515) (lf 3482023) (lf 2885902347)) (node (lf 10551960966121102983190) (lf 1744981) (lf 3375457) (lf 10551960966121102983190)) (node (lf 15906218155) (lf 139103053766861) (lf 1917034) (lf 15906218155)) (node (lf 8389107771) (lf 129758144512170) (lf 8389107771) (lf 8389107771))) (node (node (lf 96217938927759) (lf 52232104534087) (lf 3162407) (lf 96217938927759)) (node (lf 6509830173) (lf 119311441748167) (lf 3342701) (lf 6509830173)) (node (lf 96768768688270) (lf 6376054815) (lf 119857371365406) (lf 96768768688270)) (node (lf 178126521466952) (lf 7315529777) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 152837887811602) (lf 53331750412361) (lf 3375425) (lf 152837887811602)) (node (lf 15503532199) (lf 123709622509769) (lf 3375485) (lf 15503532199)) (node (lf 63225878437907) (lf 194621209362531) (lf 119860592590926) (lf 63225878437907)) (node (lf 127008023060679) (lf 8389566579) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 102815008792731) (lf 50033618231379) (lf 3359055) (lf 102815008792731)) (node (lf 102816082665643) (lf 53332555817045) (lf 117657408552976) (lf 102816082665643)) (node (lf 33539064487979) (lf 860263) (lf 138553498501216) (lf 33539064487979)) (node (lf 15638143177) (lf 1711436585126035516) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 1237129) (lf 58829174300683) (lf 2064608) (lf 1237129)) (node (lf 119859250954395) (lf 63227757748243) (lf 3342675) (lf 119859250954395)) (node (lf 128654538801323) (lf 68725718605901) (lf 133050571571216) (lf 128654538801323)) (node (lf 1414163272303001626) (lf 1925227) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 1171471) (lf 6241787981) (lf 3211543) (lf 1171471)) (node (lf 87421577519247) (lf 14832804051) (lf 3260771) (lf 87421577519247)) (node (lf 26941189349415) (lf 139103053717661) (lf 113260167282716) (lf 26941189349415)) (node (lf 8389107741) (lf 7315742765) (lf 8389107741) (lf 8389107741))) (node (node (lf 113811198828687) (lf 12322848423588720623630) (lf 3408175) (lf 113811198828687)) (node (lf 123705863938193) (lf 118761685827734) (lf 3482023) (lf 123705863938193)) (node (lf 3288719377) (lf 12986944728738600517664) (lf 138549069316126) (lf 3288719377)) (node (lf 1630279) (lf 1990771) (lf 1630279) (lf 1630279))) (node (node (lf 1269787) (lf 6510223433) (lf 3195205) (lf 1269787)) (node (lf 15637749927) (lf 12765570287955625001034) (lf 3408255) (lf 15637749927)) (node (lf 16308986035) (lf 16242262243) (lf 138552290541646) (lf 16308986035)) (node (lf 15503909063) (lf 139104664576213) (lf 15503909063) (lf 15503909063)))) (node (node (node (lf 1630351) (lf 12175328519691929477130) (lf 3227907) (lf 1630351)) (node (lf 8117288054694580748428) (lf 133605092925651) (lf 3359067) (lf 8117288054694580748428)) (node (lf 3288703019) (lf 105181121517887267174711324) (lf 1425454) (lf 3288703019)) (node (lf 102816351084699) (lf 1630362445917470762) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 25840603750411) (lf 14832738507) (lf 3440927) (lf 25840603750411)) (node (lf 1318945) (lf 16443482325) (lf 3424615) (lf 1318945)) (node (lf 1360113478899417126) (lf 6510338135) (lf 126454307012636) (lf 1360113478899417126)) (node (lf 139100906021037) (lf 13429788191944845393964) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 1812127763) (lf 114363102478534) (lf 3162419) (lf 1812127763)) (node (lf 1482921) (lf 5973401685) (lf 3309941) (lf 1482921)) (node (lf 401453) (lf 15101272273) (lf 117660227125306) (lf 401453)) (node (lf 56630687948871) (lf 1666395090623021106) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 32437673615379) (lf 114912858316945) (lf 3162439) (lf 32437673615379)) (node (lf 58827026571307) (lf 120410684874907) (lf 3539327) (lf 58827026571307)) (node (lf 11946737814) (lf 1612345848116068390) (lf 123159932829786) (lf 11946737814)) (node (lf 5973352521) (lf 860249) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 1812062219) (lf 129207314800843) (lf 3350935) (lf 1812062219)) (node (lf 18144022454287) (lf 133055269994707) (lf 3244381) (lf 18144022454287)) (node (lf 7315267629) (lf 139103322218715) (lf 1785946) (lf 7315267629)) (node (lf 1548349) (lf 130307900137643) (lf 1548349) (lf 1548349))) (node (node (lf 10671497359) (lf 15906611405) (lf 3227941) (lf 10671497359)) (node (lf 2214846481) (lf 12617996333166656897046) (lf 3457387) (lf 2214846481)) (node (lf 792729753094504590) (lf 6376087631) (lf 102265185058846) (lf 792729753094504590)) (node (lf 401441) (lf 138554371571884) (lf 401441) (lf 401441))) (node (node (lf 5570256915) (lf 113813011087502) (lf 3473723) (lf 5570256915)) (node (lf 11745435815) (lf 6510288981) (lf 3449251) (lf 11745435815)) (node (lf 97318457409680) (lf 1859683) (lf 128655343566906) (lf 97318457409680)) (node (lf 118211393167559) (lf 134156727763122) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 50031738740763) (lf 123709085524113) (lf 3244363) (lf 50031738740763)) (node (lf 58827831861259) (lf 120960977551514) (lf 95667175669776) (lf 58827831861259)) (node (lf 1360022) (lf 127558852591782) (lf 126458870415456) (lf 1360022)) (node (lf 15638012103) (lf 1711436585663037532) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 5033385995) (lf 1679437) (lf 3514795) (lf 5033385995)) (node (lf 10551960966121102983182) (lf 5973385299) (lf 3440993) (lf 10551960966121102983182)) (node (lf 15906250925) (lf 139103053766813) (lf 1982578) (lf 15906250925)) (node (lf 68723570860077) (lf 129758144315562) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 113811198713999) (lf 43435743043599) (lf 3309863) (lf 113811198713999)) (node (lf 6509830161) (lf 119311441748119) (lf 3285391) (lf 6509830161)) (node (lf 96768768655502) (lf 6375989279) (lf 123155906297886) (lf 96768768655502)) (node (lf 1679561) (lf 202317388120144) (lf 1679561) (lf 1679561))) (node (node (lf 1302679) (lf 5436465225) (lf 3408193) (lf 1302679)) (node (lf 1433767) (lf 123159866671304) (lf 3391869) (lf 1433767)) (node (lf 168229171781650) (lf 194621209395299) (lf 123159127523406) (lf 168229171781650)) (node (lf 14430052551) (lf 7852679253) (lf 14430052551) (lf 14430052551))) (node (node (lf 120407194837147) (lf 63227757764691) (lf 3457359) (lf 120407194837147)) (node (lf 129204361732267) (lf 53332555817037) (lf 119856431841296) (lf 129204361732267)) (node (lf 33539064487963) (lf 7047274569) (lf 128658296356966) (lf 33539064487963)) (node (lf 1663051) (lf 16980484317) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 1630345) (lf 58829979607051) (lf 3162371) (lf 1630345)) (node (lf 119859250970779) (lf 63228026183699) (lf 3359063) (lf 119859250970779)) (node (lf 128655344107691) (lf 68725718605853) (lf 138548129792016) (lf 128655344107691)) (node (lf 1414163272302936090) (lf 59930564976683) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 17043571204107) (lf 7315529805) (lf 3391773) (lf 17043571204107)) (node (lf 87971601793174) (lf 16443416787) (lf 3309923) (lf 87971601793174)) (node (lf 26941189349391) (lf 139103053652125) (lf 117658213859356) (lf 26941189349391)) (node (lf 103916399665309) (lf 68726792478765) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 1187857) (lf 12322848423588720590862) (lf 3440943) (lf 1187857)) (node (lf 123156108132496) (lf 118211594469526) (lf 3391859) (lf 123156108132496)) (node (lf 401455) (lf 12986944728738600452128) (lf 113261375242286) (lf 401455)) (node (lf 47834058006599) (lf 1666395641519816786) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 32437673631771) (lf 6510223377) (lf 3227973) (lf 32437673631771)) (node (lf 15637815465) (lf 12765570287955625000986) (lf 3441023) (lf 15637815465)) (node (lf 133053390684339) (lf 1892455) (lf 119861129461846) (lf 133053390684339)) (node (lf 1646665) (lf 138554908508340) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1368215) (lf 120410416455883) (lf 3260675) (lf 1368215)) (node (lf 8117414157133615939732) (lf 133605361361107) (lf 3391835) (lf 8117414157133615939732)) (node (lf 4094009387) (lf 105181121531399715324264476) (lf 1523770) (lf 4094009387)) (node (lf 103366643826858) (lf 1630362445917274154) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 43432789794827) (lf 15906480331) (lf 3490079) (lf 43432789794827)) (node (lf 18144022470673) (lf 1761367) (lf 3457383) (lf 18144022470673)) (node (lf 1360113478899417102) (lf 6510338127) (lf 128653330300956) (lf 1360113478899417102)) (node (lf 499761) (lf 139104127639757) (lf 499761) (lf 499761))) (node (node (lf 3422740499) (lf 936862535504150670) (lf 3277107) (lf 3422740499)) (node (lf 12081004712) (lf 53332287348809) (lf 3252619) (lf 12081004712)) (node (lf 401425) (lf 15101272225) (lf 119859250413626) (lf 401425)) (node (lf 1468220762757857351) (lf 133605898215603) (lf 1468220762757857351) (lf 1468220762757857351))) (node (node (lf 50029859659795) (lf 123709085573321) (lf 3211591) (lf 50029859659795)) (node (lf 58827831877675) (lf 120960977617098) (lf 1179664) (lf 58827831877675)) (node (lf 1458342) (lf 1612345298024710182) (lf 126458467762266) (lf 1458342)) (node (lf 7047094345) (lf 206715971502168) (lf 7047094345) (lf 7047094345)))) (node (node (node (lf 2885804043) (lf 119860593524939) (lf 3416479) (lf 2885804043)) (node (lf 18144022421519) (lf 133055538430163) (lf 3293533) (lf 18144022421519)) (node (lf 7315365933) (lf 123709890977949) (lf 1835104) (lf 7315365933)) (node (lf 4094124077) (lf 129207851638955) (lf 4094124077) (lf 4094124077))) (node (node (lf 11745239183) (lf 1695823) (lf 3309861) (lf 11745239183)) (node (lf 6509830175) (lf 12617996333166656798742) (lf 3178861) (lf 6509830175)) (node (lf 96768768688294) (lf 6376087583) (lf 113260301500446) (lf 96768768688294)) (node (lf 175925887369248) (lf 7315726417) (lf 175925887369248) (lf 175925887369248))) (node (node (lf 1237015) (lf 1712209) (lf 3522875) (lf 1237015)) (node (lf 11745435815) (lf 6510288969) (lf 3187075) (lf 11745435815)) (node (lf 97318457376912) (lf 63229100089443) (lf 138550948364346) (lf 97318457376912)) (node (lf 127007486189767) (lf 133605831098546) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 50031738707987) (lf 1008921229187940496) (lf 3293515) (lf 50031738707987)) (node (lf 10994520702001000833034) (lf 120410617757850) (lf 102264245534736) (lf 10994520702001000833034)) (node (lf 11946737814) (lf 127008761233574) (lf 128657893703776) (lf 11946737814)) (node (lf 14564335817) (lf 1711436585663037500) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 5033517067) (lf 5436448843) (lf 3547567) (lf 5033517067)) (node (lf 10551960966121102950414) (lf 6241820755) (lf 3490145) (lf 10551960966121102950414)) (node (lf 12684992653) (lf 123709890928797) (lf 2064508) (lf 12684992653)) (node (lf 68723570860061) (lf 129207784521898) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 11745353871) (lf 52232104534031) (lf 3244331) (lf 11745353871)) (node (lf 88521357631633) (lf 118761685926086) (lf 3375473) (lf 88521357631633)) (node (lf 96218677297294) (lf 1843297) (lf 126454441230366) (lf 96218677297294)) (node (lf 1745097) (lf 202317388120112) (lf 1745097) (lf 1745097))) (node (node (lf 14429708439) (lf 6510223439) (lf 3473729) (lf 14429708439)) (node (lf 15503581351) (lf 1794139) (lf 3416479) (lf 15503581351)) (node (lf 168232929878034) (lf 133606435250403) (lf 126457662455886) (lf 168232929878034)) (node (lf 127008023109831) (lf 68727329415253) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 120409073885339) (lf 63228026200147) (lf 3490127) (lf 120409073885339)) (node (lf 129205167038635) (lf 68725987057755) (lf 123154966773776) (lf 129205167038635)) (node (lf 33539064422427) (lf 860233) (lf 138553901154406) (lf 33539064422427)) (node (lf 50033081294923) (lf 1139544861982818492) (lf 50033081294923) (lf 50033081294923))))) (node (node (node (node (lf 1237135) (lf 12175256455500821782538) (lf 3187075) (lf 1237135)) (node (lf 1286173) (lf 12470512453668838203410) (lf 3424599) (lf 1286173)) (node (lf 128655344124075) (lf 68725987057693) (lf 1277980) (lf 128655344124075)) (node (lf 1414162721943142426) (lf 58830516477995) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 25840603766799) (lf 7315628109) (lf 3359007) (lf 25840603766799)) (node (lf 87971601760398) (lf 14295916693) (lf 3342691) (lf 87971601760398)) (node (lf 26941189316623) (lf 8265136760400524181660) (lf 119857237147676) (lf 26941189316623)) (node (lf 139100906021045) (lf 8389501005) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7674566190327676371080) (lf 12322848423038629232654) (lf 3457327) (lf 7674566190327676371080)) (node (lf 2392108) (lf 1777753) (lf 3424627) (lf 2392108)) (node (lf 3288719377) (lf 12986944728738332016672) (lf 123156980039726) (lf 3288719377)) (node (lf 56630151028807) (lf 1666395641519816754) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 50029859676187) (lf 101553310987325458780586000) (lf 3293509) (lf 50029859676187)) (node (lf 1044931881915957384) (lf 12765570287955624935450) (lf 3473791) (lf 1044931881915957384)) (node (lf 16443154611) (lf 1612345848116297798) (lf 123159664394326) (lf 16443154611)) (node (lf 5436416071) (lf 958569) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 1630359) (lf 129206509478091) (lf 3293443) (lf 1630359)) (node (lf 1302559) (lf 133605361377491) (lf 3490139) (lf 1302559)) (node (lf 7315234859) (lf 123709890978005) (lf 1687630) (lf 7315234859)) (node (lf 103366643761306) (lf 1630361895557480490) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 43433863667727) (lf 14832771277) (lf 3522847) (lf 43433863667727)) (node (lf 2214846493) (lf 47834326425623) (lf 3359083) (lf 2214846493)) (node (lf 1360113478899384334) (lf 6510338079) (lf 138548935098396) (lf 1360113478899384334)) (node (lf 499745) (lf 139104127639725) (lf 499745) (lf 499745))) (node (node (lf 5570224147) (lf 114363102478478) (lf 3359035) (lf 5570224147)) (node (lf 1368103) (lf 6510288983) (lf 3375481) (lf 1368103)) (node (lf 97318524526737) (lf 15101206689) (lf 123157785346106) (lf 97318524526737)) (node (lf 1468229558850879559) (lf 134156727894226) (lf 1468229558850879559) (lf 1468229558850879559))) (node (node (lf 32437673615371) (lf 123709085573265) (lf 3342663) (lf 32437673615371)) (node (lf 58827831894059) (lf 990912328639266970) (lf 85771570872336) (lf 58827831894059)) (node (lf 1458326) (lf 127558852821190) (lf 128657491050586) (lf 1458326)) (node (lf 14027399367) (lf 2072701) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 5033287691) (lf 128656686547147) (lf 3449251) (lf 5033287691)) (node (lf 17044242358287) (lf 133055538446547) (lf 3318163) (lf 17044242358287)) (node (lf 11879686315) (lf 139103053766869) (lf 1884262) (lf 11879686315)) (node (lf 4094124061) (lf 129758144512202) (lf 4094124061) (lf 4094124061))) (node (node (lf 13892722831) (lf 44535523106831) (lf 3326245) (lf 13892722831)) (node (lf 2214830097) (lf 12617996332616565440534) (lf 3244397) (lf 2214830097)) (node (lf 792729753094504590) (lf 6376054863) (lf 117658348077086) (lf 792729753094504590)) (node (lf 630857) (lf 7315726385) (lf 630857) (lf 630857))) (node (node (lf 47830836371475) (lf 5436465229) (lf 3350935) (lf 47830836371475)) (node (lf 1384615) (lf 123709622509781) (lf 3219847) (lf 1384615)) (node (lf 1466419) (lf 194620672491619) (lf 117661569302606) (lf 1466419)) (node (lf 13893181639) (lf 2007157) (lf 13893181639) (lf 13893181639))) (node (node (lf 50031738707979) (lf 1728595) (lf 3342667) (lf 50031738707979)) (node (lf 10994736874783114616842) (lf 1810525) (lf 113259361976336) (lf 10994736874783114616842)) (node (lf 1531963) (lf 1908841) (lf 133055940280416) (lf 1531963)) (node (lf 15638077641) (lf 1711436585662906428) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 112710479126669) (lf 6241755211) (lf 3383707) (lf 112710479126669)) (node (lf 10551960965571011592206) (lf 7852499029) (lf 3514795) (lf 10551960965571011592206)) (node (lf 15906349229) (lf 123709890863261) (lf 86871887822876) (lf 15906349229)) (node (lf 4094009373) (lf 1941613) (lf 4094009373) (lf 4094009373))) (node (node (lf 13892837519) (lf 52232104501263) (lf 3309867) (lf 13892837519)) (node (lf 123705863954589) (lf 972895731106496662) (lf 3441009) (lf 123705863954589)) (node (lf 1450033) (lf 53332555800657) (lf 128653464518686) (lf 1450033)) (node (lf 1745101) (lf 202317387923504) (lf 1745101) (lf 1745101))) (node (node (lf 14429708439) (lf 5436465169) (lf 3522881) (lf 14429708439)) (node (lf 15503581351) (lf 51133398278219) (lf 3359103) (lf 15503581351)) (node (lf 12550840499) (lf 15705358563) (lf 128656685744206) (lf 12550840499)) (node (lf 14430101703) (lf 8389566549) (lf 14430101703) (lf 14430101703))) (node (node (lf 120409073901723) (lf 63228026216531) (lf 3539279) (lf 120409073901723)) (node (lf 129205167055019) (lf 53332555816989) (lf 126453501706256) (lf 129205167055019)) (node (lf 32439015923739) (lf 15638249672) (lf 138554169589866) (lf 32439015923739)) (node (lf 58829979639883) (lf 3129438) (lf 58829979639883) (lf 58829979639883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ca2c0c28f0579 0x702279c14d028a 0x7bc12741f583ea 0x1384213458384a6) (w 0x16161bc8572884f 0x2622c3c4e108b1 0x107422f458980e6 0x162e26984d088bf)) (q (w 0x12fe26884d3097d 0x16360ef80610585 0xdba2c7c0730a9d 0x1c161459186ba) (w 0x165620085148b27 0x126a2cbc4e10881 0xfb224dc4d109a6 0x13a41ff44d186f2))) (q (q (w 0x10b42cdc41b0b33 0xffa2cfc09d0b3b 0x133c2d0c41f09be 0x126427084de8b47) (w 0x169e1a385a587fe 0x12b2227c4e1089d 0x168c26844ad8832 0x11062c384408b47)) (q (w 0xe022d4c21305d9 0x38c1c045ab83ee 0x16b614782ec81c7 0x9440fac22903e9) (w 0x137c27084bc8b5f 0xde41ff83c10b63 0x10be20e842e8b67 0x10cc25bc4cd096d)))) (q (q (q (w 0x11922dac0c70756 0x12de0dc83ab096e 0x36c2dbc0ff0279 0x16ee0b1816e8b73) (w 0x16e22dec0db02e5 0x165c25e45b98082 0x16fe0b1818c8b2f 0x15922e0c05502dd)) (q (w 0x15aa2e1c3290656 0x170e2e185670662 0x94a2e2c0730135 0x3640b645af8b5e) (w 0x1726077812c8b8f 0x172e05a80b309f9 0x152c2a782cf0b4d 0x173e16785108b9b))) (q (q (w 0xd1c2e8c3eb0781 0xdca2e9c499097a 0x9bc12845d581be 0x176606080a68baf) (w 0x57421884d50895 0x17c054444b818e 0x177622784588bb7 0x11920fac2a103e9)) (q (w 0x6e424985df899a 0x3741b845e18612 0x1796200851c8bc7 0x11ea24ec49f0939) (w 0x127c23e447b8986 0x136c26e845a88fb 0x179e26e845088b7 0x92a2f4c26d0381))))) (q (q (q (q (w 0xc442f445eb83ba 0x139627283fe8bd3 0x17b618c820d05e5 0x159a223c419088d) (w 0x7022f7c32d066e 0x55c0c145f184d2 0x121e26984868be7 0x1384242442b8856)) (q (w 0x112620e8448890b 0x7022fac0dd02e9 0x137426d43198632 0x106e20d842c8bef) (w 0x10da216c4610371 0x11a4209c0c70826 0xcac2a544378372 0xd741cc45f98a9e))) (q (q (w 0x17f618982f08bf7 0x11e624c84e108f1 0x14c2246c4dd0919 0x4f2298c5450676) (w 0x9fc2b645ff81ba 0x6640cb852e8c03 0x6d42c384de8c07 0x18160d1858787fe)) (q (w 0x181e2a881970a55 0x14fa1b5c37906d5 0x182e2a0860986aa 0x14aa306c3550ae9) (w 0x183e2a8853d00ca 0x1302274c49f09d1 0xc142b546118832 0x12ba309c5290af2)))) (q (q (q (w 0x78412844af89c2 0x131e26984c68c2b 0x85a30bc2290431 0x186617882f50456) (w 0x186e2ad83330ad5 0x10c430ec4d50809 0x3c430fc0c70002 0x137426240eb81d6)) (q (w 0x13161ec854281e3 0x2310c15702d5 0x942202c407080a 0xf641e44407801e) (w 0x41608b81048c47 0x158208bc5dd0309 0x15622eec577065a 0x186e30d8329065a))) (q (q (w 0x115215fc1c3057d 0xfc053441d883a 0x1896109825288ab 0x189e2ad832b0aad) (w 0x18a62f785c30426 0x4e220cc41908b9 0x1064260462b81fe 0x142419785148833)) (q (w 0xc5e18b83188983 0x17bc313431985da 0x12ce26184b28bdf 0x114e1c6818508a6) (w 0x602261c4dd0961 0x165c0964627883a 0x15cc196855c8b2f 0x11c626a84708c5b)))))) (q (q (q (q (q (w 0x17a2317c3d90ac5 0xe841fc45e9861e 0x18ce1a782508c63 0x18d601f800d0151) (w 0x12ac1c7823906d9 0x111420a84170962 0xd5407781310886 0x8e61a680a68263)) (q (w 0x94a20ac4d30955 0xc44179441783ba 0x111618881c08887 0xb12188c31105d9) (w 0xb0a255c00d0022 0x8ac17844b18022 0x7d60fa82c289a7 0x18de16b82d90381))) (q (q (w 0x111231cc1df0589 0x3240a9430f861e 0x9b42f8415382aa 0x165e2cb83be82ab) (w 0xfe22f8c04304a5 0x118220fc41f09b2 0x11860dc80010c3a 0x187628783330a25)) (q (w 0x144a31dc1630321 0x15d231ec5110662 0x151a31fc55f065a 0xd1a2a2c545065a) (w 0xaac1e7454784ca 0x13ca146c28d05e2 0xbd2155c13f0272 0x16941a144d389a6)))) (q (q (q (w 0x190e24684e28c83 0x1182322c3ff05c6 0xbb2323c1fd0402 0x5fc1e54649842e) (w 0x107c245417f871e 0xe841c4441f85c6 0x6e42ef84808917 0x9e4230426784ce)) (q (w 0x166c24744818502 0x177e03280988b37 0x192e0e082890429 0x2b627680ad0a0d) (w 0x11da326c1dd0589 0x4104841108ae 0xeb61d6839688ef 0x10da21ac435018d))) (q (q (w 0x16c054464f8342 0x194e0ab83d28ca3 0xd1a32ac25d0775 0x9741a3465784b2) (w 0xffc26f84e10932 0xffc274848889bf 0x13a62ce858889c3 0x190232cc4e307fd)) (q (w 0x1374271465b85fa 0xfcc26dc3ff09b6 0x11a623481b889c7 0x1222273c4e707fd) (w 0x10742754489893e 0xb020c3c3ff030e 0x92a32ec2bd001e 0xd0232fc24f0016))))) (q (q (q (q (w 0x16c41ff46618b4a 0x198e26e86588b63 0x44332c00f02e5 0x19a60b383e48ccf) (w 0x19ae0b6800d02dd 0x19a61e7866907a9 0xcc053466d86ba 0x19c62d883ba8cdf)) (q (w 0x6e2339c37906cd 0x7841ba446588ca 0xdbc07183748ceb 0x1146331845081c7) (w 0x83c32f4663830a 0xc4610883108cef 0x6e233cc07305cd 0x44c25b446788ce))) (q (q (w 0x126e24d83ec896f 0x292247c49f091d 0x19ee05f849f80b6 0x60a33ec215072d) (w 0x190c172445188a2 0x19fe034864387fe 0x26a340c1dd0579 0xcd42c446838052)) (q (w 0x196e194865a8b13 0x2207c40f0001 0x102400044118822 0x102e20580008813) (w 0x31a000c40d0001 0x10cc063440d8862 0x6e623181b8818f 0x10921ffc4eb07fd)))) (q (q (q (w 0x1354250442589ba 0x10ce26a846a8863 0x102221cc4d50871 0x135c0dc440989ae) (w 0x102e266840a8373 0x1192063c4cd018d 0x12ec2514463899a 0x625d800088cb)) (q (w 0x1252235c49708e9 0x125c2074475892e 0x119e24b8466881f 0x1732208c4570821) (w 0xb2c23344578bf2 0x25c123449585a2 0x121c23d82e9056e 0x196427284e7091a))) (q (q (w 0x12860f18290892f 0x10da251c1ff0c89 0x10641df41eb83d6 0xf4415283d48833) (w 0x12ee02b8410854b 0x38a266c3e707e9 0x10640da44d586a6 0x120e20884828833)) (q (w 0x26226bc27707a5 0x78c16244dd8b3a 0x1736142864689d7 0x107e1d081ff083d) (w 0xe74322c1190765 0x1702343c3970d0b 0x174053468982ae 0x1a3602d80a68d17))))))) (q (q (q (q (q (q (w 0x1a3e1d483a7086d 0xeea348c36301c5 0x11bc0e746938742 0x84c343446f8822) (w 0x1a560cc85868d0f 0x198234bc00b0589 0xc940e0466184ba 0xe841f943238646)) (q (w 0x1a6614a82bc864b 0x90234dc353078d 0xd741cb41d183a2 0xf861f083ec8d3b) (w 0x1a7e111821f0481 0xc2a34dc1570d35 0x82a185c4630926 0x82e1228241002e))) (q (q (w 0x12da231c06109d5 0xeec1e08493844e 0x87c1c444eb86f2 0xa3c32e46a1844e) (w 0xc961ec83248d47 0x384352c05b02e5 0xdd40f983708d4f 0x5a60b483e483e7)) (q (w 0xd7434e822b0cf9 0x1aa60f182c28457 0x17ca355c1db0381 0x17ce17883d300c6) (w 0xac2356c3e70779 0xf7c34746af8396 0xeca358c3f907ee 0x1ace1ce839701fa)))) (q (q (q (w 0x1ad612b83a70775 0xf1235bc1fb05e5 0x85c17946b986ae 0x1aee0b1816c842f) (w 0xe5c1ce82330c89 0x31c21e80f68467 0x76c02e82c28c8b 0x16962d2834483b7)) (q (w 0x5641e446bd84ba 0x1b0612e83448d7f 0x1b0e1418057056d 0xe5c1ce83b10201) (w 0x1b1e03086a88d8b 0x6d2364c29305d9 0x8441d646cb8332 0x139426383c4875b))) (q (q (w 0x173613e85cc8d9b 0x1386270827f0d5d 0x702357c2bb02dd 0x12b41b3422f845e) (w 0x1b460b1866a8d9f 0x1a1c11981bf0d91 0x46608c81008da7 0x1b5621684710411)) (q (w 0xac2369c2130da5 0x74c34c46d7839e 0x7541254699837a 0x1b6e1ec83f68db3) (w 0xc9a0dcc1b908d9 0x52c209446d837a 0x1b7e01f80a88dbb 0x56a370c20f0495))))) (q (q (q (q (w 0x119c265415b889a 0x3ce079838e8997 0xdca371c0e10ce9 0xa52372c0e103c2) (w 0x7e407146e78542 0x126c1a3436f86de 0x1ba600682c28937 0xac2375c27f0565)) (q (w 0x74c2c046ed84fe 0x1bc60ab816c8ddf 0x38a379c06905c9 0x65c2c346f586ba) (w 0x1be608a84348def 0xe7237dc00d0275 0xa842d746fd86ba 0x1bfe31c81df0586))) (q (q (w 0x1042380c37d0d1d 0x1032381c06b00de 0x1c420747058282 0xc740e0470780da) (w 0x50421a431d863e 0xc7e01a813a8283 0x1112384c01708ed 0x41409e44458552)) (q (w 0x8b410a41058276 0x1c2e1ce82158732 0x11a265c4cb07c1 0xd743424005800a) (w 0x47401040478d3a 0xf02046c08b011a 0xc5c178411d86f2 0x70415482f0862f)))) (q (q (q (w 0x31e06384728d0b 0x7c4239c4d30d09 0x1302269c2c50582 0x45c0da4685807a) (w 0x4fc0748197022f 0x36c055813b027a 0x14a402e80a70d3b 0x18c03f807b0a9e)) (q (w 0x1304342861b0bde 0x130434285ef0bb6 0x1a1403f86508e1b 0x1302387c4c10a9e) (w 0x170c388c6ff00ba 0x1c3e38686850e1e 0x8ba389c6e70585 0x7bc17a82f30546))) (q (q (w 0x17c4314810483df 0x130402e800f001a 0x5dc3868685045f 0x1a7429446298e1e) (w 0x2a4053806300f6 0x1c3c34284c10c52 0x185e30b82508c53 0x17c40fac1f504a1)) (q (w 0x130438ac1df0c72 0x18a42e1870d0d0a 0xe961d283f48b87 0x1c3c0bb822f0b85) (w 0x13022e1c6850e1a 0x130401e85ef0d16 0xf3c0b383d48bdf 0x43430f4167851e)))))) (q (q (q (q (q (w 0x152434e85228c53 0x18c03f807b0142 0x186c2e1832d0982 0xf42ed40a18bde) (w 0xcb42ab84c10142 0x5ca050c5c30656 0x10c32845ef81ba 0x1492328c4c10142)) (q (w 0x170c19585f90d3a 0x8bc053807b00c6 0x284021865100fe 0xbac2f845258982) (w 0x8bc29281df0c72 0x284021865100fe 0x17438a422f8982 0x28411785650086))) (q (q (w 0x13042e1832b0652 0x18e415082c28087 0xfc34640a183be 0x149601f8614845f) (w 0xe5a2e1c6210305 0x5ca08cc39d0232 0x130405185f18012 0x28c05284c08147)) (q (w 0x29c26040a3800e 0x7bc12740a38146 0x16c26040a584a6 0x51409540a38146) (w 0x6e60dc81cc83df 0x4aa0e6c0f10791 0x7d432643c98892 0x16ba0fac1dd082e)))) (q (q (q (w 0x4aa20bc2a10572 0x130c25444418882 0x8fc11e836d071e 0xa3c2ee813106aa) (w 0x151430d80cf0956 0x10c08c41318086 0x384255828f06c2 0x4c211ec61b02e6)) (q (w 0xbac11e863f01de 0x5cc07084ab0c5a 0x10c2a2854f0ab6 0x186c26080a900fe) (w 0x51408b41318e22 0x2ac31f80ef032e 0x46402185450146 0x12ac14783610086))) (q (q (w 0xcb42a4817301c2 0x5cc25582eb0c36 0xcb4291807f00c6 0x186c054807b0262) (w 0x1452021c4c10e22 0x10a051c50f065a 0x188a021c4c100ba 0xfc051411782ae)) (q (w 0xcac28884c10086 0xa8c14940438a2a 0x4c631a86a48147 0x10a11ec36306e9) (w 0x8b41ce423f8802 0x72c122422d8732 0xcae12e84f685d7 0x167a1b6c25f0781))))) (q (q (q (q (w 0x68c29444a9805e 0x84422144c18af2 0x151612e82428887 0x6642eec62707fd) (w 0x3d4207843e8bf3 0x10fe01e80a681eb 0x186e09c80090269 0xa42310c35d06e9)) (q (w 0x3ec08246278546 0xebc1cc462d827a 0xbfc29740fb81f6 0x129c1ac43af85fa) (w 0x7fc120452f8826 0x12ac00887128c6b 0x194606d81748c7f 0xebc29383070ae1))) (q (q (w 0x1a163178560875f 0x1a7610081fd0901 0x135a385c0ff0e15 0xebc30944d787ae) (w 0x184e1d0853e875f 0xc7a386c0df0275 0xd4099431f81aa 0x70206ac15101aa)) (q (w 0x1bea099c27104e6 0x88c0f546fb800e 0xfd41f983bb0222 0xde41de4111877a) (w 0xe2a1f9c14503d7 0xb9a387c6590986 0x1f4178471183fe 0x19c61d086708e27)))) (q (q (q (w 0x14e238ac0ef0715 0x7c42c8471785fa 0x84c12741f183f2 0x1646167851483f3) (w 0x7fc2bf47198a22 0x1c760b2816c8e37 0x172c27880bb0a75 0x111616c84448b97)) (q (w 0x1baa33cc3350cf1 0x18432846eb8662 0x1a0e19d86828ca3 0x1b0a2e2c3350b89) (w 0xcbc2cc46c38672 0x138619984e0865f 0x1bb224bc33b092d 0xcb42a246ed8662))) (q (q (w 0x1b0619686c08a8b 0x128a330c32d0cc1 0x108401844a38666 0x1c34b40318816) (w 0x1a5e17b82f08843 0x29238fc35506d1 0x129c1ad40a58426 0x158c0e5857c8e43)) (q (w 0x1c9600381728e47 0xdc61b881f30701 0x1a92080c1010731 0x97c2ad46a581b6) (w 0xe42ec44fd89fa 0x1c9e02084068bb3 0x1ca61cc822d0765 0x159a395c3790af5)))))))) (q (q (q (q (q (q (q (w 0x15de2bb856b0dd6 0x332396c1ff071d 0xa3c1e7415f82be 0x1cc603e82f28e5f) (w 0x3406b815f02dd 0x1cd636e84688e67 0x1c9239bc0410279 0x75c12647258012)) (q (w 0x1cee07883c68e73 0x46e394811b0731 0x57a34bc2770d2d 0x1cf60b7817301b2) (w 0xfda36dc4db0db5 0x123c26c82e509ae 0x197a26bc5990b42 0xb441f6473f8426))) (q (q (w 0x91a3a0c68f0e02 0xfe23a1c59908fa 0x14923a2c3a10346 0x3bc229452584aa) (w 0x156c0ff856a88a7 0xccc19a85348e8f 0x1d2e03385208e93 0x134a1e4c3c907fd)) (q (w 0x5431444d3851e 0x6d23a6c12f0256 0x1ccc0b9474f828a 0x60c00c80f68ea3) (w 0xbc2ad40f78302 0x15de24485768ea7 0x90c0e581ff0af5 0x58c1e94755848a)))) (q (q (q (w 0x1d6601385368eaf 0x46e07f811b0c35 0x5d224fc079093d 0xb5432b475b80b6) (w 0x14be1ec852e8caf 0x17ba06fc0df0ce9 0x34409546758df6 0xdc407286748257)) (q (w 0xdd22f1c5e301ba 0x13341de46658cca 0x103421c812a899b 0x10e602a81748257) (w 0x41237dc0370c29 0x1d7606e803b8076 0x1a3a3afc4b30715 0x4123b0c2d305aa))) (q (q (w 0x37437847638082 0x1d9e06d813a8ecb 0x1c943b347698082 0x1dae03784048ecf) (w 0xdb2387c3a10e1d 0xa94148476d829a 0xe1417343d587aa 0x3a409b438587f2)) (q (w 0x1cd61308734826f 0x1a0a3b7c2ff0de5 0x51434a459d8b3a 0x1dae035876a8d07) (w 0x17721a0c2d50681 0xac20745dd81de 0x1dce07781808ee3 0x6140c080510895))))) (q (q (q (q (w 0x1dd61aa83ca80a3 0xd5432c84c3071d 0x1de601785c48eef 0x33c093813b0a15) (w 0x1c32093c13f0046 0xec41cd470d8082 0xec60d185228737 0xcaa3bdc0fd0735)) (q (w 0x53c09c432b84ca 0x34c09d413981f2 0x5142c3477d82a2 0x11de10f84768eff) (w 0x114238bc7170a85 0x36438e478182ae 0x106c09285c481b3 0x6642cc86950cc6))) (q (q (w 0x33c0b9412580e6 0x11823c1c12f0e3b 0x874173478580da 0xbec32c85a5091a) (w 0x3f607e8398843b 0xd0202cc42300b1 0x1734172434184b2 0xe842af42e585ce)) (q (w 0x173605c86f68847 0xbf62bf82fd0add 0xba23c3c27b08c1 0x150a102c071040a) (w 0x14ca3c4c5550b8a 0x165a3c5c549005e 0x14222cbc0e9073e 0x2c4283478d816a)))) (q (q (q (w 0x97428740b18a12 0x108c2b1478f868a 0x158c21183f88f23 0x1e5610981188f27) (w 0x88c2c5829f0995 0x13941bc85a304c6 0x15c22c5c5a70c82 0x1cc2b847898f12)) (q (w 0x1cc27a47978aaa 0x27404c802709f6 0x1554077857e8f33 0x1e762d582508f37) (w 0xb0a06cc0cb01b1 0x16c41b6479f83ba 0x16242934147828e 0xc1c192436d8bbe))) (q (q (w 0x84411986c8864b 0x16c3374233837e 0xce019868a8b63 0xbaa210c28f0841) (w 0xccc31a42eb866e 0xca6194876e8bbf 0x195a102c3350409 0xcc43aa4335865a)) (q (w 0x12a619d84a88663 0x167231ac3330e85 0xcb41a0459d8676 0xd061998710865b) (w 0x85a172c33305c9 0x186414982a3037e 0x17c03f863e842f 0x18fe067816a8667)))))) (q (q (q (q (q (w 0x195e02f8725014d 0x1422337c7250c29 0x72c2b640ad815a 0x47e08f87288d17) (w 0x12fe0f584bf09a1 0x153a364c0dd06e1 0x56a2a5c54b059e 0xf6428e415b8002)) (q (w 0x1d0e1ef84688e23 0x19723aac3550afd 0x1dbe14783110c6e 0x19ca088c68f0221) (w 0x7023d0c24b0386 0xf522f6c1d30bda 0x11040da43d582c6 0x1e8e05a85348883))) (q (q (w 0x1dd23d2c31b05e1 0x2ec276477584fe 0x1e9e1aa872c8177 0x16c23c3c2830f0d) (w 0x1eae02187a98182 0x2143d6c0bf014d 0x1dca3d7c0430106 0x11640ba844f02ae)) (q (w 0x3bc22081b5019e 0x14e419d85588883 0xcdc287444f8e92 0xd3c0fc43378a22) (w 0x65c28347498086 0x146428684410ee7 0x142c054807f0556 0x2ac3d58749020e)))) (q (q (q (w 0x2a403f8455017e 0x10c02d8337007e 0xce428441078d4a 0xd82083c1070a22) (w 0x84c312811903c2 0xcde0b185c68557 0x189219cc4010d0d 0xf92220c1e10e4a)) (q (w 0x59c39782d70802 0x59e08380430d46 0x93610685f10499 0x9321f2c6370085) (w 0xb0c02183e504d2 0x936083806103be 0x1aaa134c0db0ec5 0x18dc32e82c30512))) (q (q (w 0x51425f43e58086 0x157c34285630742 0x157222ac5090676 0x115219dc53d0676) (w 0x5cc00882c3058e 0x16f419d80610a62 0x41c030823f049a 0x16f20b3c35f02ce)) (q (w 0x17c411c423f80c2 0x12c408380610086 0x41c030816702e6 0x78c147823c82cf) (w 0x41c0b380e108c6 0xa3c18883e482cf 0x84436242398086 0x59c11c836107ca))))) (q (q (q (q (w 0xe6a11ec10700c2 0x1840b787330316 0x5d40c58728849b 0x844200824d0ef6) (w 0x10c11e83e50886 0x1840b3823906c2 0x41c03085bd020e 0x5c439e8164847b)) (q (w 0xb641c080cb0192 0x38436381e306e6 0x1840b38239047a 0x18f4021c043020e) (w 0x41c0308172820f 0x59c004841682cf 0x1840ef82c30c72 0x26021844f020e))) (q (q (w 0xfc2ed86d10f5d 0x59e08380610086 0x240b380430c39 0x28414a86388013) (w 0x41c030861d0143 0x1a42004c0090086 0x5141de40438572 0x59e37481f2820f)) (q (w 0x7ce28380b709d9 0xe5a03dc07b0cf5 0x242d042318462 0x8f6318856e8473) (w 0x156a005c00b0b25 0x2d42ba424d8f46 0xcee05a8538852b 0x166a14ac2950a7d)))) (q (q (q (w 0x18c21c0c3410012 0x13641c6834102fa 0x16642d084b3091e 0x7fc00483a109ce) (w 0x8f60cc823c8737 0xf96004878109ad 0x1452227c0090d29 0x6641f240bb8176)) (q (w 0x12c605a851488ab 0xca25fc1990f25 0xe6c29640338182 0xe6e0a685008183) (w 0x13b220fc009083d 0x79435844d78166 0x12fc0608199063a 0x196422a85f700d2))) (q (q (w 0x8f2060c00905ee 0x2417b80c109b6 0x15d419686b08183 0x12fc0cc83f90742) (w 0x19642cc85f7093a 0x30606082f70012 0x1dc03a83a90c3d 0xbdc0cc83e507f2)) (q (w 0x1d600486590bee 0x15b423581c70415 0xe7c1d4822b086a 0x1ac41fc81b704b6) (w 0x19642cc85f708fa 0x6642ac838305ee 0x147403a80c10012 0x1de00485a480eb))))))) (q (q (q (q (q (q (w 0x195a060c0af0a0d 0x9742ac41b78156 0x8f60ff848a8417 0xf962b587790a75) (w 0x13da160c05f0581 0x1d222ac5350166 0x128c28c44bf8802 0x148a26dc51305ee)) (q (w 0xca62ad85590652 0xb0413b84db0a1d 0x14a4057853a8583 0x19e429d40b18162) (w 0x12743c785750e8e 0x2432c8599091a 0x1e3428a44db85ee 0xb0425f84db0a63))) (q (q (w 0x15ac19d86bc89b7 0x12fc16084db0ab2 0x8aa160c00905ee 0x124225422b87f6) (w 0x123408580890de6 0x11443318587084a 0x14a403481970cb2 0x241e182f7097e)) (q (w 0x22619085148093 0x15aa024c04900ea 0x1d402483218802 0x6ee0dd846c8093) (w 0xbdc2cc849d0f1d 0x14d2024c0490012 0x19fc294433b84ba 0x197413b84010012)))) (q (q (q (w 0x1d4044807505ee 0xf02190c0750642 0xde41698655096e 0x14ac196825d0cc2) (w 0x12f424786f30652 0xcf42d085990932 0x2e429343298012 0xa8c193821b0652)) (q (w 0xbdc115865d04ee 0xb04024838307de 0x8ae190833d00ea 0x1d411581db0645) (w 0x12602483210f1a 0xaa41a481bb05b5 0x1d603a80890092 0xbdc16386610a1d))) (q (q (w 0x8f2024c0750092 0x12bc334807586a6 0x30606085088113 0x14320ddc3b10ac5) (w 0x58c32840498092 0x8ae13b82be83b7 0x158c2af84230715 0xaa600486bc8547)) (q (w 0x12215fc0090c85 0x2404c40498da2 0x276004809c8133 0xd1a158c0090561) (w 0x241a142c18012 0x26e004809a85b7 0xb9a04fc009013d 0x2417142e78012))))) (q (q (q (q (w 0xc86004834485c7 0xada15ac0090569 0x2415942b78012 0xba600482e88567) (w 0x90a191c0090ba5 0x2412242438012 0x9060048240848b 0x167a123c009048d)) (q (w 0x2430243278012 0xcb600486408653 0xffa1a1c0090a8d 0x2427243458012) (w 0xec60048658868f 0x139a1fdc0090b31 0x240e843ff8012 0x61e004818683a3))) (q (q (w 0x1a7a211c00909b9 0x2436b44258012 0x12be00485a688db 0x19c225bc0090bf1) (w 0x2436644bf8012 0x126e004849a89b7 0x168a26ec0090ded 0x2427144e58012)) (q (w 0x139e00486da89c7 0x1c3a228c00908a1 0x241c245278012 0x151e00485dc870b) (w 0x161a2c9c0090d05 0x243bb45878012 0xf2600483c88b33 0x198a10ec0090439)))) (q (q (q (w 0x242e6459b8012 0x49600481248b3f 0x162a2d0c0090efd 0x240a3458b8012) (w 0xdb6004836c828f 0x137a2d1c0090f31 0x242d944df8012 0x2600484e88b4b)) (q (w 0x15a2274c4890569 0x1d2a198c1ff0662 0xb8a04cc0990b12 0x1d6427c456983f6) (w 0x4fc33a850a8b4f 0xefa2d9c1b50e9e 0x126425e8321044e 0x19404d45c784c2))) (q (q (w 0xa7402984608b9b 0x12c00c86288ba7 0x112404e809b025a 0x11e4190404b885e) (w 0x3bc36583aa813b 0x117c02581b488f3 0x176e22487828097 0xec22eec42f0689)) (q (w 0x3bc0c345f18bee 0x181624682e88bf3 0xdd230bc61704a5 0xccc0b9437581ba) (w 0xafa199c05d0da2 0x1224376461d84fe 0x18e612a82408c53 0x26a31ec27f05d1)))))) (q (q (q (q (q (w 0x61223fc47f085e 0x90a320c115021e 0x9fc15b447f88fe 0xdb404c854c8c87) (w 0xc8617b83208133 0xdb61e082390979 0x174232cc1c906cd 0xfea2e8c3ff0c22)) (q (w 0x17c41fa46618912 0x27c15782468cc7 0xcc412142af88fa 0x7360e683b08663) (w 0xc0417482050f09 0x128c0e2848d0606 0x9fc0ff84970762 0x1236017809e838b))) (q (q (w 0xba404f823b056d 0x19c62f88630892f 0x198a33ac4b307fd 0x97416046638742) (w 0x19ee23e83fa8cf3 0xfe233fc1ff05d1 0xb3423446838be2 0xc1c03b42c98592)) (q (w 0x2de05b84dc860f 0x72c274c4e907f5 0x1a460a6844e8d0b 0x138a341c1990d05) (w 0x52420644e387b2 0x19d41c74149836a 0x160e10985828ceb 0x155a34ac3610d65)))) (q (q (q (w 0x15842af855d0eea 0x18342b945618ab2 0xcb434b82b28c1b 0xef234bc347090e) (w 0x190a309c5430c26 0x1c5c29d46438396 0xcae19584fc8d3f 0xec227ec69f00ed)) (q (w 0x150429e860b0e76 0x1aae07f83988c17 0x1712358c2a70525 0x7ec24545c58bba) (w 0x94c11482508d67 0x1af601384ec8453 0x1b16211868908a1 0x186a365c2770561))) (q (q (w 0xb3c16d41898312 0xb0616782c085b7 0x1b360de8289062d 0x192236bc1cb0d95) (w 0xa26099826f0512 0x11e2119c3ad0465 0xc07343ad821e 0x6ac0d380cc8007)) (q (w 0x394020879c81cf 0x3960f085d50e1a 0x18e20d3c19b0749 0x1a2c2b241ab83f6) (w 0x188a122c331048a 0x19ec122433184fe 0x15640398548848b 0x1cc33f43a58a6a))))) (q (q (q (q (w 0x17562ee809a88f3 0x161a31cc71b0ae1 0x34c35d4649829a 0x1a2e3a9853a8cff) (w 0x180c29081a30aa9 0x180e0e582b08a43 0xbd205ec0bd0b61 0x17d2051c2f30146)) (q (w 0xd4c1b083cb02ae 0x8c12346db8786 0xacc21580988de7 0x10ae27985868133) (w 0x60400c810b0c89 0x17c28441818306 0x100429844f382de 0x18ae01a862a8def))) (q (q (w 0x1b3e1a986cf07fd 0x1c360e583550ce5 0x157a387c1970a45 0x106c157471781de) (w 0x1c6e077859a855f 0x1ca61ff84b30711 0xec41fd82af0c09 0xefa157c02f03fe)) (q (w 0x1c342b64605828a 0xd9a2b2c56f0aca 0x7c40b341b98372 0x14520b3c35d03b2) (w 0x154205cc5070172 0x12ba0ecc55306aa 0x198415b41f1859e 0xe5c2cb839c8e5f)))) (q (q (q (w 0x2ac11785308b2f 0x9fc03982e88e67 0x62c007816a8e77 0x10436880a304a6) (w 0x145a0b5c0db0e6e 0x9541e0872b0b32 0x8e425e87510e4e 0x4fc39b80f901d2)) (q (w 0xd8c37180410276 0x146c06d86d10b72 0x5ae368816b03f6 0x88408a80c7040d) (w 0x4ac0cf852a818f 0x5c063838b06aa 0x12cc1a28449025a 0xa0c075420787fe))) (q (q (w 0x3ae0c681570796 0x3c410380e9070e 0x81e2c381930762 0x140c110c0270095) (w 0xd1410382838a82 0x3a40754207815a 0xec407883550b32 0x3ac110853c81d7)) (q (w 0xe1e2c38193068a 0xa0c1c380eb09fd 0x161c0c98511068a 0x1fc28880ad040e) (w 0xa0a103c2dd00fa 0x4242d3812b01d6 0x63c0748103025a 0x112428585870326))))))))) (q (q (q (q (q (q (q (q (w 0x1ac404640eb868a 0x172c056831505e2 0x7ec10680eb0156 0x1b8c10380a30262) (w 0x1b440b5850b06c6 0x5ac2858145046a 0x3ae0a18220811b 0x3aa081c07f0261)) (q (w 0x234280853f0166 0x5ac2858103068a 0x10ac0cf861e811b 0x15c013802b09de) (w 0x108c20d85110136 0x2b4031850b07f6 0x9e10980a300fa 0x8c2c1833904e9))) (q (q (w 0x9c27881430b2e 0x95422083610466 0x142c04682130cbe 0x9e08186d102d6) (w 0x1ccc2c884af0a29 0x23613782550a22 0x23401b866704a1 0x5141b64027804e)) (q (w 0x142c337837704aa 0x1b9437183630b72 0xcc4282408d8da2 0x7dc1bf40ad89f6) (w 0x234392866704a2 0x3f41cf86048207 0x94412a836102be 0x1b4411c84bd0a16)))) (q (q (q (w 0x8a410c85b90cd6 0x1c943338253004e 0xc3a8408d811a 0x54c04680c901ae) (w 0x8a410c85b90206 0x1c943338253004e 0xfec25785768007 0x98c23386f8811b)) (q (w 0x144c17c85a107e6 0x1454257832d0446 0x1ccc0138239097a 0x99a06bc5170e32) (w 0x13440e4822507b6 0x1bb40a285a507e6 0x11428985110a36 0x133c25e83fb0912))) (q (q (w 0xc06b833d0472 0x3f611a80270a2e 0x16941f9822504cd 0x144416882cb028a) (w 0x12f4022851701fa 0x35c19e82350472 0x116368850b0006 0x1ccc38c83370119)) (q (w 0x9c12a826f0b56 0x3840b980550dca 0x11430a8003008a 0x5b2013c003006e) (w 0x36c3be813902be 0xe0018037004e 0x101a013c0eb0689 0xee43414045800e))))) (q (q (q (q (w 0x12ba06bc44f00ee 0x442075c1450ba2 0x47c1cc40fd87d6 0xf741ab84da8207) (w 0x7fc2078647094a 0xe042ad41118402 0x1d8424d411f8aea 0x14ba098c3b70772)) (q (w 0x2cc2ce413981da 0x108c02782e882a7 0x5ae1fd848f00da 0x7ec17b809d0485) (w 0xbb204ec2f505e2 0x109c0fd84990642 0x274031809b08fe 0x63e11285b4813b))) (q (q (w 0x125a0cfc25d060d 0x94a0e4c28100ae 0x77e10981df0082 0x1f438984430085) (w 0x64c1fe404385b2 0xbcc0fd817e83ef 0x5fe3d2831b04ee 0x81e200871109c9)) (q (w 0x17941f786cf0cd1 0x145c1bc82070a36 0x1b842f581c30572 0xb5c31b82c7041e) (w 0x9a4285420d8a1e 0xdac09186d10443 0x42c21a846703ce 0x12fc1de838d07be)))) (q (q (q (w 0xb1c1bc83a109ca 0x12b411c84bd0436 0x7ec28c83ff0966 0x147428b86370a1e) (w 0xae433442338802 0x1004119824b05ae 0xd7c16b850f02aa 0xffc25687a08467)) (q (w 0x92e16b850f02aa 0x48c129c1350a15 0x33c0f3811d027e 0x19d41b4867301d2) (w 0x7ec25e84ad0372 0x92c11c83ff07b6 0x146c1aa837909ca 0xb1c15685170466))) (q (q (w 0x47628c86370436 0xdbc1a9848b0bc9 0x77428c83ff0966 0x55408e85eb03f6) (w 0x554106850f05ae 0x146a08ec2d70a1e 0xaec3ab4123840e 0x1abc1e941558b76)) (q (w 0x1cc0cc818302ae 0x195c28481550a1a 0xd14272841d07ae 0x144c200834d0a3a) (w 0x145c16381230ede 0x9f421886b88247 0xf6408a8701081a 0x138c180864e82ab)))))) (q (q (q (q (q (w 0xdf41a384c702aa 0xfd4180870082ab 0x13641ec815507ee 0xd4c1b741558472) (w 0xc4413b82b9078a 0x131c1f681550a26 0xf6411c8347099e 0x18dc10d82c70a36)) (q (w 0x6e609183650706 0x6e437a82b90cd9 0x48c16b82d907de 0xa3c2f941238bca) (w 0x70c23d85de8373 0x38e12f80e307fe 0xffc07184b300e9 0x70c379800480eb))) (q (q (w 0x12cc11e835306de 0x7c1ff81ff08f6 0x22428d40e38a3a 0x107c27184d904ee) (w 0xe8418281a30e8a 0x38c03a84ec8113 0x18dc16c80890a0e 0xd341a5811d05ae)) (q (w 0x48c28c84010a3a 0x1c4c147804280eb 0x226082850a8087 0x18c255842108a6) (w 0x16b414781fb08e6 0x198a071c50d0a32 0x38c28d820787b2 0xb64021850d0332)))) (q (q (q (w 0x14741d083490c6e 0x144c09185190802 0xd4c394404380ea 0x16b414781fb0cd2) (w 0x141c0d182070a36 0xe8403a85130086 0xb5c20083490a3a 0x7aa021c1230a32)) (q (w 0x12f41ef84690dba 0x12fc11c84e504b6 0x18dc10d82c70742 0xde4091811d0a32) (w 0x10e2f280430a2e 0x2a203ac67b0bbd 0x17402183330016 0x29c05f850681c7))) (q (q (w 0x38c02e850d016e 0x2c01984ed029a 0x2cc22740338086 0x4fc3b3405d829a) (w 0x6642d085870a16 0x38e0d983c0816f 0xde41be81550bc1 0x954099829901c6)) (q (w 0x2dc05580af06a2 0x136417b83f5074e 0x8e4273861109da 0x81c1ec83ff00ba) (w 0x146c200851d0332 0xcc2848043067a 0xf340b6405d8a1a 0x70c1b482bd019e))))) (q (q (q (q (w 0xd6c28b867306f2 0x3a425385fb0732 0x14641e180510826 0x6cc266839f0752) (w 0xffc25686110332 0xec42fb85e700ba 0x10c200851d0a1a 0xa2c329845080a3)) (q (w 0xd44289813300e6 0x18c41eb82f70372 0x179c2fb80510cc6 0x664055805d0762) (w 0x2cc27684010a3a 0x143401980430a12 0x144c02a800880a3 0x17402886a30d52))) (q (q (w 0x10c01985090a1a 0x476021858c816f 0x96c33186dd0e85 0x113c34986b50332) (w 0x143420083790a3a 0x12f405b851700a2 0x2de11c811d0a1e 0x52c01686450309)) (q (w 0x113c2e281990bce 0x100428e85930762 0x1cc08e850f00a2 0x17405b86a30a26) (w 0x143401985090086 0x17602186a280a3 0x144c15f82770cb9 0x17617b804300ba)))) (q (q (q (w 0x146c28e82f709cd 0x1ce202ec05d016f 0xfec005848f0ad2 0x74c13682bd04ee) (w 0xc5418e85130092 0x144a005c2f70086 0x142428380670d46 0x2dc00580430066)) (q (w 0x2c283404980ba 0x2e28e80490346 0x123c21a870705c9 0x146c34c850f07f6) (w 0xc7428981e50016 0x68c0d08507062a 0x1424021851d0092 0x2e20082f70066))) (q (q (w 0x70c28b86e906e5 0x12fc03a837706f2 0x9c428782890a26 0xe0c021800b04de) (w 0x142a024c4010a3a 0x81c0a2851b03b6 0x30c28381a30832 0xe8402483510156)) (q (w 0x2c200851d00a2 0x18ac28540498086 0x68c2c3813f028a 0x2ac061850700bb) (w 0x1464200851d00a2 0x192c34a40678092 0x9c432e86c70516 0xd44137813304e6))))))) (q (q (q (q (q (q (w 0x10c024851900ce 0x126200800b00a2 0x1ab202ec05d0a39 0x17c422e83f50c22) (w 0x19442854067836a 0x58c0338145016f 0x14641d082070a36 0x30c28381a300ba)) (q (w 0x12412a83510156 0x2c200851d00a2 0x8fc285400b8086 0x13b405980270087) (w 0x2e01985090016 0xf22019c6210a35 0x10b2024c59b0362 0x12028c2f905f6))) (q (q (w 0x161358229003e 0x144a00fc4af0a75 0x136a02ec2b704fe 0x12cc1c484a307e2) (w 0x19d2033c1ff07fe 0x1332061c1ff01ea 0x47623486dd0d1e 0x1422091c02f0ba9)) (q (w 0x54a099c4ed0166 0x54e2b185050f2e 0x55613f83d909b5 0x60e03981990305) (w 0x146a0d1c06d0391 0xa3c28d41b18bf6 0x5961e181648373 0x146a0b0c1610a35)))) (q (q (q (w 0xf3c28d41c987a2 0x76e1e9851a83a7 0xd8a0f2c35d0a35 0xf3428d42078786) (w 0x86e1f1851a841b 0xa5a114c3c30525 0x58c28d42338786 0x92e1e1836082c7)) (q (w 0x146a135c28d0a35 0x19b428d42718cd2 0xa0e152851a84eb 0x146a144c5810a35) (w 0x1bd428d428b8da2 0xa3e377851a851b 0x146a149c3c30da5 0x16fc28d4047808e))) (q (q (w 0xa9635d851a852f 0x146a156c4d30a35 0xf0c05042b98dfa 0xaae1e182aa8143) (w 0x146a06cc3c301b1 0xf0c10b42bd8c76 0xb661e18560842f 0x182a172c3c30dcd)) (q (w 0xf0c05142f58786 0xbee33f851a8147 0x146a0b3c1670a35 0xf0c046430787aa) (w 0x15bc07781ee811b 0xe140c243118a9a 0x1a60348305033a 0x6161ff83550ebd))))) (q (q (q (q (w 0x1c7a0cec55d0abe 0xc44285430586f2 0x1cd2188c0cf01ba 0x1984375431d84c6) (w 0x26c00b863c8643 0x79c028840500e2 0xc8402b84af065a 0xcc61fd848f0836)) (q (w 0x9ee13d829f09b5 0x11b20f6c1ed0cb1 0x1542ed433784fe 0xd2613f81cc8673) (w 0x142a0c2c3a10309 0xc54389434b8d56 0x28603080a0869b 0x1c6215dc2bb0b19))) (q (q (w 0x121c15986bd04de 0x9a42858327068e 0x1c02285110c4a 0x142413b80550006) (w 0x175c38c40458576 0x121c20d82b30b46 0x142c288834707f6 0x1c64045809886bb)) (q (w 0x161a04cc511018a 0x18cc200808b0a42 0x5b2010c0210132 0x843be80cd02c2) (w 0xd7409d862d027e 0x1540018007010a 0x189c006850904ee 0x8cc14882a7037e)))) (q (q (q (w 0x175a006c2bb008a 0x342988133000e 0xa1a003c05b001e 0x1cbc14d80530906) (w 0x108c00981cb0d0a 0x1c3cf400d864e 0x6e4231400f8d02 0x11633d82468043)) (q (w 0x77400782d70b5d 0x6f4148827480a7 0x7941b7828d0dd2 0xdc2042c4010066) (w 0x7941d980c90022 0x21411681b10023 0x702045c40103ca 0x9d204cc1d5041e))) (q (q (w 0x31620080850942 0x3140df81e10cf9 0x11a042c08503ca 0x2141c98401037e) (w 0x26a023c0c50116 0xf2a038c02d00e2 0xd42042c3670456 0x8c439f408b862a)) (q (w 0x153a062c6870426 0x8c37f413b8802 0x6f601f86fe8363 0xa320dfc5d30565) (w 0x82a0b3c1e302ce 0x75619684af05fe 0xb34009806d08dd 0xc8419384230e5e)))))) (q (q (q (q (q (w 0x7a41f641dd84fe 0x11820f1c37b06ce 0xb8c1748013084a 0xb4416586470c6a) (w 0x7a403a420f84fe 0x12ba115c33f00a2 0x4d2116c4e9046e 0x9240824135872a)) (q (w 0x142a118c37501ba 0x5940b842338b7a 0x1732065c5ab0196 0x9c27741658bba) (w 0x59401384f482e3 0x50c26e402782e2 0x9c27885330a3e 0x4b2013c50b0182))) (q (q (w 0x26c0a1c1b502fa 0xd1420d845f0892 0x4fc2c3416587f6 0x91e0dc82f082e3) (w 0x1cb41c4810f01e9 0x88c2e940f583fe 0x684206410f83ce 0x1bc425b42498b0e)) (q (w 0x4f4074850d0a3a 0x100406d87250b6e 0xa1e03086fe84eb 0x9d428580c10b41) (w 0xd3c0fc80828523 0xa4402d80a70152 0xfc01b8026814f 0x9e13a80a70046)))) (q (q (q (w 0xfe2053c20301e5 0x14ca079c19b0c82 0x72c022419b816a 0x1c4004815a808b) (w 0x1420adc3fb0836 0xb8412081e9080a 0x1620fcc07100da 0x48c28540598812)) (q (w 0x12e02583448407 0x10d2120c00b0a29 0xb9416242918ee2 0x66c2a7429b8586) (w 0x6dc00585308337 0x14240598500836f 0x50c009861e854f 0xd14224823908b2))) (q (q (w 0x12e0a2804a8577 0xb0e16184170589 0x73a162c00304d1 0x19d20e7c42d0866) (w 0x142a00cc0190036 0x8b419340f981f2 0xb360ca812a845b 0x7b216bc31b0a51)) (q (w 0xb8634e84110e42 0xb8e19783310c51 0x79c0098223037d 0x108c193832d0912) (w 0x2342b583fb09d2 0x43c257408d8642 0x108c1938013065a 0xad41fd84890566))))) (q (q (q (q (w 0xfec34284890ab6 0x157411685728027 0x10cc02840138026 0x122437681e7066e) (w 0x43e1fd832d095e 0xb404d801b0089 0x109412c86030f0e 0x12bc217848708f6)) (q (w 0xd141a383ff065a 0x163c2b541bf8396 0x36606c86c883cf 0xb8a116c2cf09bd) (w 0x152c0df4259859e 0x6fe28885330a92 0x77410e84bb0591 0x123c10241dd821e))) (q (q (w 0x1572102c3fb03ba 0x1cc10242c989be 0x15b4300857b0aa2 0xb8c2b742058a7a) (w 0x9ec0f6843685cb 0xd1c20a82e506aa 0x7b619684af0446 0x12ba087c10f0ad9)) (q (w 0x9fc03342ff84c6 0x182429c85430a7e 0xb3c2c540678a6e 0x150c34f80d6865f) (w 0x4e167801281af 0x17ba097c145025d 0xcde211833180aa 0x60a19fc16b0809)))) (q (q (q (w 0x162421485e70eca 0x11dc31e434f8662 0x7d4288861d00ae 0x123c02a80230056) (w 0x1cc1fd80090b8a 0x14442a582e286bb 0x5240ca843486c3 0x142a0a4c405081e)) (q (w 0xcda092c125069e 0x106c23e850b03f2 0x137c1fd80eb00ee 0x15241a7c54f04ba) (w 0x1cc19b43638a9a 0x80e039820306cf 0x17ba1b4c0550be9 0x8240b5436f80c2))) (q (q (w 0x164238820981de 0x11240ee840d0256 0xd1410e802b032a 0x51402585a10012) (w 0xd9410183670a16 0xcdc285405980e6 0x1642ad81dd8246 0x1661b1851300e6)) (q (w 0x142c1e3835301b1 0x77403684a902b6 0x36434d85f480db 0x15404b804b0a16) (w 0x10042aa83d900da 0x15241d880f103ba 0x10042b1406d80b2 0x80c092c12502b7)))))))) (q (q (q (q (q (q (q (w 0x15c2036c05900da 0xd8e2d981990802 0xd9e1a2845f0a9a 0xc8a02cc05900da) (w 0x152a036c14d04ca 0x17fa132c2c7001e 0x3bc0954323872a 0x5141ae819506e7)) (q (w 0x117c224850b0e9e 0x8d41b28345066e 0x3c288435d80e6 0x162007c2c7059e) (w 0x2321aec50d06ba 0xf1c02a851107d2 0xd4c0bd85ef06de 0x262046c0d9066e))) (q (q (w 0x10dc2b780998532 0x98c0778251049e 0x8c09585c704aa 0x142c025814501d6) (w 0x3c42d98195011a 0x8e41d8845f0892 0x143402c8365068a 0xd8a02cc35d0ad6)) (q (w 0xd74046c34508be 0xc3202cc50d00b2 0x129c1ab815504f6 0xa6620284110922) (w 0x27c24880170809 0xf2c02a830d02b2 0xd4c36d815504f6 0x87c1a2842f01b2)))) (q (q (q (w 0x9fc1fd848f05d2 0x73a00bc0730c3a 0x1cbc19081e90596 0x87c1a2842f091a) (w 0x9fc1fd848f05d2 0x7414c409f8c3a 0x25402b812d0b92 0x5c2858145013e)) (q (w 0x123c07882e9043e 0xfec1d8861d0892 0x9fc05780b5068a 0x6dc288850d00e6) (w 0x5e289836500b2 0x178a00ec5ef0a15 0x80c1a7405983ca 0x11ac1048770839f))) (q (q (w 0xac0ca84350256 0x142c22485a1028a 0x171419b8345043a 0x73c2a483a50ab6) (w 0x73e2898365011e 0x129c21886dd0491 0x10042aa848b06b2 0x774039855303fe)) (q (w 0x1522101c04706ca 0xec42618203024a 0x73c1b38017039e 0x14436a833e824b) (w 0xac130826305f2 0x142c02580eb065a 0x8d42a7826500b2 0x15c30f40518706))))) (q (q (q (q (w 0xac0b381cf8a22 0x16842e28009032a 0x14602880590a16 0xed41ac810d0715) (w 0x132c2d984310826 0x133c261842d08d2 0x98413182f908be 0xd1411c83b10cb6)) (q (w 0x9942a984af065a 0x73a086c3650a9e 0x654011805503ea 0x5140b2802b0012) (w 0x1cc19b850b0b42 0x49400b8051021a 0x144402b829080a3 0x240ca802300a6))) (q (q (w 0x142c2d0814502ca 0x1442868073066e 0x26421b4051824a 0x9841318251049e) (w 0x3ac0ca802304aa 0x142c2d0814502ca 0x5141b9405380b2 0x65401d80998a16)) (q (w 0x1b42d9831109f6 0xd1411c845f0892 0x5c1b280530ade 0xee028854d024a) (w 0x153401d808d0ad5 0x85415c403b80a2 0xd14224812d01d2 0x9342858145005e)))) (q (q (q (w 0x23c02381e500b2 0x166c09c866280a3 0x11540a98199047a 0x23c1d884c300e6) (w 0x23606e810480a7 0x14640298035806a 0x14425883650802 0x14e01d80170a1a)) (q (w 0x142c28c82af0a1d 0x1434039805100a6 0xec00b81b70a22 0x4fc09b40518a26) (w 0x23c023853080a7 0x1c6a00bc03b002e 0xa543ae850b035e 0x23c0cd85cb03ce))) (q (q (w 0x5c028803b016a 0x1410c824e808f 0x112428c85c90046 0x9bc2858145068a) (w 0x11c28684d70eba 0x23c06080ab002e 0x142a002c0510076 0x137c075854b06de)) (q (w 0x5e2a4854f04ba 0xbc285832301b1 0x4d4179403b8046 0x18c09f80d901ba) (w 0x7742e8850b05ee 0x97426f80eb00ee 0xf6c35f4047800a 0x10142348423009e)))))) (q (q (q (q (q (w 0x3c420684130ed6 0x984131802b032a 0x3ac02585a10762 0x11e023850e809f) (w 0x142a028c25d01d5 0xec1a9804b01b2 0xc6c13b82f30796 0x5ec2bc85290f4a)) (q (w 0x7740cc819700c6 0x3c411c84590b66 0x5c023855b0762 0x18c0ee4017800a) (w 0x1de1168510808f 0x594075c76b0e09 0x12a078c02f0246 0x5c02c850b005e))) (q (q (w 0x8c15540178a1e 0x5c072850b0096 0x37c3ca40e5800a 0x1400b80e503ca) (w 0x14842738554802f 0x37e17b83150626 0x152406f804705e5 0x141c03281dc808f)) (q (w 0x16cc22d83f681bf 0x148406f862f0ac6 0x1417b83150626 0x142c091850e81bf) (w 0x37c179806304ea 0x11e0028017008e 0x12c19383310a15 0x37e02385490076)))) (q (q (q (w 0x142c072c14502c9 0x11c00b803b04ea 0x164c0ad404781be 0x11c13a850b021b) (w 0x402023c01701be 0xcc1b880110192 0x79408c821101c2 0x5c008c40100b2)) (q (w 0x1b62019c047000a 0x1cfa023c30f0bd2 0x1b942d480070196 0x1e109804701c2) (w 0x1cfc13681e1051a 0x5e00280170066 0x1004019c08f0a62 0xf6413d8740808f))) (q (q (w 0x4b202cc239099e 0x142c01d80e9028a 0xd4c06c83970732 0x11241fa839f00b2) (w 0x139c11c834509b2 0x144428e819907b2 0x14342878017036e 0x140198007008e)) (q (w 0x140088032800f 0xaa42a74007800e 0x1442a740118a92 0x1a2c02540178a92) (w 0x142c00b804f0067 0x1c103808f01b2 0x34201dc08f0a62 0x161c3b8874d0876))))) (q (q (q (q (w 0x1b2c177404782ca 0xcdc11881c300c6 0x1661fd848906ea 0x1c10386e30075) (w 0x6e4030864c8077 0x1e2c046850a8193 0x23c0dc809d0046 0x153c12e84570a92)) (q (w 0x1401d80070a92 0x1a5c1068368811b 0xcdc17b806305e2 0x1444167809d865a) (w 0x1682065c5e30042 0x11240778145059a 0x144411683450abe 0xd94065850b0042))) (q (q (w 0x23401d8007000a 0xc6c35b86748043 0x1942d9852902fa 0x8e419b845900c6) (w 0x32e2ba85e306a6 0x100a019c08f0065 0x84019850b0196 0x14c40038005011a)) (q (w 0x18c34b4021811e 0x1bec27a408d8846 0x12640f882550686 0x32428882cf0472) (w 0xbdc04e805881a3 0x5140234059865a 0x142c023c3450892 0x23402b80d100b2)))) (q (q (q (w 0xd940648511059e 0xec0108005000e 0x15e406580988043 0x11242d981950332) (w 0x153c11c834508b2 0x1c1b280210aea 0x860478531000a 0x12a01dc7030845)) (q (w 0x50a02cc08f0f16 0x82046c09b01d6 0x164c2b140998802 0x264046809d805e) (w 0x112406c850b00b2 0xfec1a284590836 0x32600382070472 0x116418a85210b65))) (q (q (w 0x15419340cb8472 0x41410680230bea 0xcdc2f1806305e2 0x27407240d181ba) (w 0x32c068850b00b2 0x32401080070132 0x1e2c0974059800a 0xbc38b8048813b)) (q (w 0x23c04e812f0126 0x10d2024c3450892 0xa7c18480ed08ea 0x198c33885270d42) (w 0xa9c27a83530332 0xb7401a85e30a0a 0xec426180c1010e 0x5140d784cc806b))))))) (q (q (q (q (q (q (w 0x12f42a985550742 0x146204ec23909b2 0x5141a284490b92 0xbc09482a28193) (w 0x2741d884c30192 0xcf401a850b0092 0x1404784010166 0x27600380590042)) (q (w 0x33c04e83530cc9 0x2cc01a850b0092 0x8402c8401067a 0x126003808f000a) (w 0x1c02482070dc5 0x14041d0850480b3 0x27612a826f0c0a 0x26400280cb0041))) (q (q (w 0x6543cd812a8193 0x16cc0a2850d0b26 0x34422c84490a16 0x3241b28239068a) (w 0x2640028059000e 0x142c04e866e80b3 0xcf411c8035097a 0x12402c80b30802)) (q (w 0x840038005011e 0xbcc1ac86b2800b 0x108c01d8063094e 0x8608f856a800f) (w 0xd62b587470c79 0x18c032817f0a51 0xbe424985d08077 0x19e432a833504ba)))) (q (q (q (w 0x12642a785490022 0x153a008c239097a 0xdc143404986c2 0x1b427a80110092) (w 0x15442a683790472 0xe0c1f780050a9e 0xb3c171820a8023 0x8fc01bc51103e2)) (q (w 0x83a02cc04f0a16 0x15c13f86030396 0x1b411f851080db 0x156c1f280090a16) (w 0x23c02c856b0ae6 0x123c244847d0836 0xc2a02cc00507f6 0x7ec18e873b0b3e))) (q (q (w 0x134432f826307b6 0xb6c12a8223021e 0x28428881f1059e 0x123c11c84cf0932) (w 0x266002823507f6 0xb0c0e1871d06d5 0x2760118347082a 0x1cec02b821f0e11)) (q (w 0x27428840c98c3a 0x171400480550192 0x2642b581e70ae6 0xfec2478059046a) (w 0x441c183ef000a 0x8fc03b850e8013 0xcd416984ea8023 0x16612e84df0d82))))) (q (q (q (q (w 0x143402780110a15 0x144412a81f08023 0x92c3ca823f0e7e 0x26612a873e80ef) (w 0x1dc008409d8776 0x112008c0050012 0x9dc0fd872f012e 0x14a418d87a505e6)) (q (w 0x1de0e5806300ca 0x65425a82570755 0x170c202836d03d6 0x26c02a802d024e) (w 0xdac06780770846 0x8fc28881cb0d86 0x15cc1bc838307de 0x106c2a78239097a))) (q (q (w 0xd1c20a83fb0912 0x142c2ad8345083a 0x1400880090066 0xe5c1cf809c8193) (w 0xde425e80c90426 0x92c00885730472 0x5a004c009000a 0xdc11f850b009e)) (q (w 0xde024854c8023 0xdc38a83a303d9 0x8142e782e506aa 0x9a4050850b0a22) (w 0x2404783b10986 0x460088235000a 0x5ac202827d0859 0x29c23c81c70d42)))) (q (q (q (w 0x123c2ad80210e8e 0x185c2ba856b07f6 0x19cc2e281c30046 0x15ac0f3854f0ae6) (w 0xd1c20a80110c1a 0x1400483b10986 0x5c02181be8023 0xf6c18540178aa2)) (q (w 0x98c16484d1010e 0x7c416780810446 0x8fc288821705b6 0x23c00b804f0a16) (w 0x8e4267849907de 0x4416e80050012 0x4a40638674802f 0xfcc18285a10056))) (q (q (w 0x154c2a881d90096 0xd1c20a8239097a 0xdcc2bd4021800a 0xeb40ac8186806f) (w 0x103425c876b080a 0xac01b83f30826 0x5140ca81650b8e 0x9a428580210b42)) (q (w 0x112411c84bd08b2 0x8d416e8005068a 0x19d401580c68043 0x240108016806f) (w 0x14c1c740178022 0x8dc11d850b0782 0x8e425e855b0066 0xdc2d040218046)))))) (q (q (q (q (q (w 0x8e425e83f301de 0x8c01082350112 0xc142c2809b019e 0x153c2b9803b0ce6) (w 0xb7400b860d0aea 0x105426384c30022 0xfec1a383b10836 0x1442004c0050012)) (q (w 0x1e2412c8023050e 0xfec20d808f0ae2 0xb4c16a80fc8023 0x8e427284bd09b2) (w 0x5e2aa855107b2 0x4414981df0f29 0x126425e80590ac6 0xe0c125857d0472))) (q (q (w 0xee40f885108023 0x136428583f5047e 0x66411c844f0b26 0x1400b801107b2) (w 0xfd2008c5150012 0x66422783d90262 0x5c11c84d90a3a 0x10da00bc009000a)) (q (w 0x78c0d386a1053a 0x136420a84c309ce 0xec40cc84db099e 0x15e41ec8239068e) (w 0x18342ba854f0ae6 0x140048011002e 0xf0408a818e8013 0x461bc81ad03d6)))) (q (q (q (w 0x145a00bc4010011 0x12f400840218022 0x5c28e40338472 0xde13a850a802f) (w 0x134421a84950a21 0x89c08985170016 0x139c26784d907ea 0x6641ec8239089e)) (q (w 0x5c00280090a1a 0x9740fc86c08013 0x2c2c685488017 0xcf42c582c70a96) (w 0x8e424c854d0aa2 0x241fd847d0836 0x2e3cb813b000a 0x168200bc0730a25))) (q (q (w 0x5c005403b8022 0x17b436085488017 0x91c14486cd05ee 0xcf42c582c70a96) (w 0x8e424c813b0aaa 0x2400285550aa2 0x13e0ca82ba8093 0x14e2fe87a50a51)) (q (w 0x148a040c31305ad 0xcb436082c7051e 0x91c3d2831705ee 0x21e11c84990372) (w 0x15404b808d0465 0x21c28882cf0d2e 0x106c11c845900ca 0x1241a2844907f6))))) (q (q (q (q (w 0x21e004800b00c6 0x142c2d08145009d 0x1dc2ad8213058a 0x204179806b0ae6) (w 0x14200806300ca 0x14c00481b90a22 0x124043806300ca 0x2e28e800b00c6)) (q (w 0x187a024c0610559 0x17e40158195009a 0x106c2af809b0e36 0x13e1fd84230246) (w 0x1572012c0250291 0x1164091874f0022 0xe0c1198239097a 0x8ca029c42300aa))) (q (q (w 0x108c02a8053009e 0x13e005850d000a 0x55c1c881f708a1 0x9dc10d81db03a6) (w 0x70c0eb82b10382 0x95433b865f04a2 0xb3c16d82c105ee 0x8e424c82870a22)) (q (w 0x1bfa029c3fb0912 0x26c011842300aa 0x11a03bc3fb0836 0x144402b82cf0b16) (w 0x14c134850b00ee 0x106c04d80230846 0x24286804f07f6 0x2e28e85950016)))) (q (q (q (w 0x1b12023c0990581 0x1c1c21a404f8332 0x52c0d0858680a7 0x142a029c54d00a6) (w 0x5c02940578ed2 0x13c28640538016 0x9a027c00b00a6 0x50412440278a42)) (q (w 0xae0158771080a 0x15ca024c0630091 0x3da009c00d0026 0x57425b810b0b26) (w 0x102c000843d089a 0x6641a2841d089e 0x1ac037838300a7 0x5742a3823280ef))) (w 0x4c02a8001089a 0x628780530332 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2564890625061939297079443969086076277309456394),(1,14362992827),(2,15503671327),(3,492765425513560202949342375816835948077078),(4,102262299164703),(5,102262903144479),(6,282281462117727569246406565910),(7,127007485337689),(8,1657392839707648061),(11,119850727104539),(12,58830448975883),(14,15503376430),(15,8264852962146884255774),(16,1657451115031904317),(18,96716242429103263417769999),(19,9298217482770997264540),(21,4611897705204140883983),(24,2877899250978227609610),(25,68176835305533),(26,7018268385895135562577349572223002),(27,15772426286),(29,13577362142885052801056),(33,1761326),(34,463918595677175822),(35,106394143082204135221288992),(36,120410952581147),(37,25840670990350),(39,119859249938463),(40,53331615932448),(43,13892976686),(44,911230258961435938164958683168),(46,12618554794363857715222),(51,5111746641952959591896167779786782),(52,940939013525403961419945697309),(54,57496048228760767034761744122768515095),(56,10551947481160811274251),(58,481935193277063238),(59,71029004101820686662885403),(61,123709756268701),(66,61484056442545548688442607980019204146),(69,8302021240248908120221),(70,792372909593827628818679193614),(77,1288047087694594062),(79,284757040001736896694077046806),(80,119861197529203),(81,986405979695562867),(82,1058466322848104590),(86,916151799441246122774821748752),(88,123155906789409),(91,14429863982),(92,15033663521),(93,15033565217),(94,10671595665),(96,10604478497),(97,2170460491344405912926766057537546),(98,1135036313882026191),(106,96218677321873),(107,623989487689222115991704829982),(113,202317119488033),(115,139100906021032),(120,355816809309667359),(121,114859537981668596111482906),(122,7342497225312352008643822783447050),(124,102815948431406),(125,1139539913509036205),(129,1135036313881780394),(131,202317388120111),(134,8301962617577449840672),(136,2535585957496460517389697490157586),(139,1666430276807319634),(141,1135036313881764015),(142,114861530230024159837618236),(149,11142292814073994510378),(153,10604380193),(163,57179906629649),(170,563013181917323351),(175,102816351092904),(176,12148170866),(177,12550824050),(180,138554908508349),(181,409868250168680467),(184,11878760480),(192,94904587819740433230471214),(193,11585118278274758623263),(194,563013182521401386),(196,851283145722814619),(206,70730646877534465519370282),(207,563003285037121565),(209,856757880895007686586643243027),(213,1504317188130594886),(216,118211392749583),(219,1761313),(220,120410953375858),(221,1135020366264647741),(222,118211392823446),(226,37783175096029308653264927),(228,134155586650226),(230,63779392602162),(232,827042477460455760500823244872),(234,8043708210992822616093),(242,129208120270962),(245,202317388111920),(247,166029410254886),(249,10470162465),(259,15705333875),(263,7018540701569695622919586365095954),(267,8634062632476034154611),(272,128656753508398),(276,117661972979827),(277,117269752542751101043810383),(279,13892845727),(284,413),(288,1761376),(289,1504246261309063182),(290,70730646931632084994351118),(291,990912328974418034),(293,15436898419),(294,1008919576832491553),(297,96768433111086),(300,4243188036150669606943),(307,29017319088589939268976656),(309,1017933926604423282),(312,1135031365140103282),(321,124259109585010),(323,14430101646),(325,1532018),(331,103366643761266),(333,981902929555538035),(338,12550717554),(345,1540279456911474710),(346,1540279456911376406),(347,1540278906820018198),(350,102815746965618),(351,50583642456090),(354,128657223442607),(356,8486430071511235362848),(358,91277662791447555523076138),(364,7505070978810781986970028349177906),(368,3991988576910657747944928656694335169007599626),(371,1558296054712582170),(372,1558295504352788506),(373,12322888959833724805134),(378,70730646661362233630933022),(381,102816082632818),(382,9298212975316300472413),(383,53332220125216),(387,1017933376915988594),(396,1139531116342493384),(399,96768768680081),(402,14020088509201780580381),(403,17594266599438),(404,68722698223645),(405,123159127916625),(407,4575305997268848140320),(409,118210050646171),(412,1950085030084796430),(413,927828391167139870),(416,12765628834750780792858),(418,432),(419,420),(420,522480784801194034),(421,1062978719843835950),(422,1013430326775996573),(438,6979977264),(461,128652524994609),(470,7383589410300383433029353218596896),(471,1135030266030686301),(472,416),(496,113652751979875015265550420),(509,428),(511,424),(518,3178540),(521,3350572),(522,3449191),(525,3514655),(526,3547451),(529,17594266632214),(530,1504253408134668358),(533,95667175784480),(535,3547423),(537,3187015),(540,11946737687),(543,96218006151318),(546,1013431426891849943),(547,3481903),(548,3547439),(549,62675585695762),(551,68723436552224),(552,32989308665882),(554,927828394321231905),(559,3547457),(562,3285347),(574,3514703),(576,3357699280217553043466),(578,3383639),(580,3514711),(583,3514715),(586,222657078026316),(590,3514721),(591,102815075917981),(596,355810211233259542),(598,3481959),(599,53332220182560),(600,15032655903),(601,3481963),(608,1135030261869445181),(609,3416427),(610,1134993975368638494),(611,3449203),(616,206715971493976),(618,127007016403043),(623,53332220174368),(624,4243215057748501389391),(633,14429863966),(638,623989487689222115993114116126),(656,138550948626493),(658,127007485845585),(664,15033679905),(674,1504255607157899278),(690,886435798775263908915116195919),(705,1058466322848489614),(707,4026925088),(713,68723436544032),(717,32989308600346),(720,4026916896),(728,10738720913),(731,1058448728514674830),(736,1458199),(748,1013406134097330321),(749,1950141105245118478),(752,29017651170518961222123548),(753,15503999151),(754,1843324),(764,481917599077490714),(769,12618036865563303231567),(771,1035930179346415677),(772,8633787858466026315806),(774,8634112177563386011744),(775,8486340030308973068315),(776,3481969),(777,111230473617488214889988126),(780,1053962723422486682),(781,11812593834),(785,1666400589322010674),(786,1058466322848465038),(791,1135020363647705166),(792,1711436585058926652),(796,9298212975317508284491),(798,12765664862997775466522),(799,11946606631),(801,103367400792108542871592982),(803,3357685767219580567570),(804,4026794001),(814,14497276114),(815,13960339658),(825,196819494387782),(834,463919145969901590),(836,417815),(838,10738720910),(840,68723436421137),(850,1433759),(851,1892511),(858,1657393389329047629),(864,1585320401323024416),(869,1540347076943732806),(875,12618523262569463603279),(879,113810125045910),(881,15503999183),(891,16979836961),(901,8670987648019868377263),(902,13208386729563971575887),(903,927827290380279867),(908,15034138713),(913,9298194954321929101383),(914,143),(919,47834259308566),(920,990912328102273181),(921,15034081313),(927,129207314809039),(931,8265123242997524987979),(935,175925887361056),(938,9298212923639857995875),(941,11946737823),(949,213858971279387),(950,202317119479825),(953,10469482555),(968,1135035762783133774),(979,109412029908202684592807978),(980,15100797073),(982,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xc9c012802b0061 0x142a009c23908b2 0x4c04b808d058a 0xb7403b8001046a) (w 0x1164288806b00de 0x11241fd841b0472 0x145a000c049068a 0x1a240c04013801a)) (q (w 0x4e1a2841d0026 0x343078315000d 0x332003c2dd011e 0x34c0b0840d0212) (w 0x1540b9816f0ed6 0x3c42858013000e 0xec4261844f05ba 0x89c2f040078332))) (q (q (w 0xb2c1f483f507ee 0x9dc39782b303d2 0x2941af826b04e2 0xb741f783270046) (w 0x8e426c83fb0912 0x25c0468056801b 0xcf4003850f001a 0x116420d84490002)) (q (w 0x8e41fd8345027e 0x1940248511089e 0x13c004800500c6 0x6005850d0332) (w 0x166c026810b0895 0x664227842308a2 0x2c004850d0002 0x1e02082868003)))) (q (q (q (w 0x13840e581a3041d 0x123c244847d0836 0x12c4000400987f6 0x3600285168017) (w 0x144400680090a25 0x4e2878001036e 0x197a00bc0170a19 0x7ec047813304de)) (q (w 0x123c0db85110c7a 0x4c00b851307f6 0x1432009c00b0002 0xb44240401780e6) (w 0x2540168685004b 0x6dc28882e9008a 0x180c16886468057 0xc0c180802b05be))) (q (q (w 0x123c20d84890346 0xc60db851107f6 0x9e40fe849507c1 0x8e426782bf05ce) (w 0x132425283fb091e 0xb7c301404188ca 0x104212802b092a 0x123c244847d094a)) (q (w 0x6dc28881cb07f6 0x7fc212802a8083 0x6dc28881cb0682 0xfc40d981ea8057) (w 0xb84175404989a2 0xac3428201012a 0x10541fd848f08fa 0x6dc2888281068e))))) (q (q (q (q (w 0xac020835a809b 0x19cc1fd848f08fa 0xde420085630e46 0xd1c20a81b70a22) (w 0x804012804c8057 0x12f40db85110d6a 0xb9c15f83790472 0xac28783fb091e)) (q (w 0x4c005800d002e 0x472012c0050002 0x1242a482d10332 0x9418183010062) (w 0x136426784bd0a22 0x2c00b802b0472 0x40db800d0026 0x17940054025800a))) (q (q (w 0x60c079844a8057 0x136415f82810a1a 0xc61a2841d0472 0x124168826701c5) (w 0x144401883030602 0x133c25e80b50166 0xde411a81b70472 0x4c00b80250056)) (q (w 0x4e2898001001a 0x9dc04581ab05d9 0xc5415a82b7058e 0xbb416386d6802f) (w 0x11412a81fb0116 0x72c00b809505d6 0x11f40db85110156 0x143c18a83fb0912)))) (q (q (q (w 0x2c04780c1001a 0x18c2006c0130002 0x146428e81990092 0x22c39f82c70a1a) (w 0x145c200813304de 0x136400580c1001a 0x23c11c84bd099e 0x4c00080050156)) (q (w 0x1616a82fe8003 0xb404d801b0a89 0x3638c84de8017 0x742009c33b09f9) (w 0x7a00bc22b0866 0x1a427d401b8676 0x1d200fc50509de 0x158c391857104be))) (q (q (w 0x3fc28540258a0a 0xb606d850a8057 0x142a018c03d0a15 0x374285403d827a) (w 0xe601c850a8083 0x142a024c1510a15 0x186c285404d829e 0x14e06a850a809f)) (q (w 0x142a032c70b0a15 0x1a9428540698b6e 0x1be2ec850a80d7 0x142a039c5e30a15) (w 0x624285407581f6 0x206090842a80ef 0x142a043c31f0a15 0x46c285408985f6)))))) (q (q (q (q (q (w 0x23e21f850a811b 0x1442003c0070a15 0x12143654097836e 0x189424c83190386) (w 0xb3c10980470b06 0x2660c98586808f 0x15ea04ec0d70a75 0x12642ba855f00b2)) (q (w 0x13fa02cc239097a 0xff2052c57d0d22 0x90c17b83b90132 0x30c00c80150682) (w 0xf2c1e3828507ae 0x131c1fd848f08fa 0xe8c1cf87a7068e 0xec426181ff0712))) (q (q (w 0x663b684ec802b 0x15fa01cc0390175 0x442c340998b26 0x8e402b84bd027e) (w 0xfbc03580010a7a 0x27429940578706 0x402b80c500d6 0xcba02bc2210496)) (q (w 0x1c201851107de 0x15c000853d0a76 0x4284405780d6 0x27402d801c813b) (w 0xe6c227401d80ae 0xe434640578afe 0xdc00e80ab0a62 0x1004309401d8442)))) (q (q (q (w 0x164c01985a08073 0xce00085330a7a 0x15cc053c5930075 0x2ce11c84bd0a9e) (w 0x2cc20180470a21 0xe0c019805b037a 0x840404047803a 0xfbc0238083017a)) (q (w 0x8e425e86df0806 0x741c1803300b6 0x10043d680268043 0xe0c019805b0042) (w 0x74019803f003a 0x8bc04e40218706 0x8601080278156 0x12f42a980a70af5))) (q (q (w 0x18fc0f740338472 0x143407785f902ae 0x16c01983450892 0x27402d86df00c6) (w 0xe2019c021003a 0x14f40a2873306f2 0x2ac1178239097a 0x400e80210066)) (q (w 0xdb411283ac8003 0xd5c1e383e7020e 0x104c0bc84a70972 0x12f422484c70256) (w 0xd141a3819508b2 0x860a285a10472 0xd142d084490599 0xe0c0104033828a))))) (q (q (q (q (w 0x14340008365003a 0x40f286e28043 0x3bc01940218042 0x12ba01cc5750067) (w 0x4007809d0a4a 0xd9400e850d0072 0x262007c0210002 0xd9400e850d0066)) (q (w 0x3c00084010042 0x3e2878001804e 0x3628a8043001a 0x360068051001d) (w 0x3e01181450bb5 0x3428a401d80be 0x86035809c801b 0x32013c6a70139))) (q (q (w 0x16c0374033806e 0x143c0e585168073 0x181c2c3403f80ba 0x1c3c3244047829a) (w 0x62028c00109ee 0x14400cc61106f2 0x1ec01c850d07fe 0x13fa028c00d013a)) (q (w 0xe403d8051008e 0x23a023c09d001a 0x7a028c0bf00b6 0x148402b81b5029a) (w 0x13641a2841d08be 0xe41fd848f0472 0x11c019850d0802 0x7e006809d00a2)))) (q (q (q (w 0xce00687a90139 0x7c28680010219 0x6422e4039801a 0x643b9874e8033) (w 0x10040524019803e 0x1ec28680390032 0x66006809d0f52 0x4201cc7730b41)) (q (w 0xffc30880a5004a 0x1eb401c40118802 0x3402f8345003a 0x76286801f013a) (w 0x400680110b41 0x144400f850d0b26 0x9c00c8033003a 0x27405585b0801b))) (q (q (w 0xde40a3400d801a 0x428b84ed0a1e 0x2743538021001a 0x161a006c1770003) (w 0x1dc03e813f0162 0xac0c681910326 0x12419540118002 0x4425e815f077e)) (q (w 0x84c000813f0472 0xe7403a839f04a6 0x92c1a5802d011a 0x100a008c0010056) (w 0x4414b808901ce 0x150a008c0010056 0x6940004019830a 0x7e03e8000803b))))))) (q (q (q (q (q (q (w 0x2010c07f0001 0x1e400040258316 0xae0c68000804f 0x2019c1910001) (w 0x3e4000403982c6 0x1460d48000808f 0x202bc28b0001 0x1a4000405d80ca)) (q (w 0x1960af800080bf 0x2034c2a50001 0x1cc4000406f893e 0x1de15e800080eb) (w 0x203cc3330001 0xc000407b860e 0x61a680008007 0x5203ec00d01e9))) (q (q (w 0x67c2af400d801a 0x21a00ac57f0a5a 0x1c001407f8092 0xf2c1aa8516800f) (w 0x186405b827702ae 0x2061a384c7042e 0x15421187190035 0x18c01280b702ea)) (q (w 0xb41f780590102 0x9dc08b80588037 0x85c30c8081016e 0x1472040c347098e) (w 0x7c2838015064a 0x8e426c801b0102 0x44003851500ae 0xb4392803c8023)))) (q (q (q (w 0x15f2008c5310022 0x5c200ac3d90eaa 0x156200dc04f0326 0x9fc02e80818aca) (w 0x137c29140838496 0x5ac03e408783aa 0x672005c3550016 0x1c02e40898f22)) (q (w 0x17602b80110496 0x2dc16381570109 0x137c1aa837900c2 0x12b42ac856d0aca) (w 0x2161a384c707fe 0x155a046c0610535 0x7fc005408f84b2 0x19cc0e1808d011e))) (q (q (w 0x11f41a2842f06aa 0xffc25984ad07f6 0x97416780168017 0x157416481ff0d82) (w 0x11f424c80050016 0x16042823907f6 0x3429b8157016d 0x14f429a86090e1a)) (q (w 0xfbc02c8085000a 0x1b02005c3ff095a 0x4c002855f05fa 0x1611c84990016) (w 0x146428b870d0499 0xffc2568005012e 0x16003805d0022 0x25c0b5807100f9))))) (q (q (q (q (w 0x18343a3855b0012 0x14ec2b9856b0aea 0xffc21784b3000a 0x4402e8007068a) (w 0xe405b807a800b 0x4402e835f000a 0x2ac03780b8800b 0x16c01880a88017)) (q (w 0x160358004801b 0x6e412384450cb9 0x5a40e44011800a 0x5e20080048027) (w 0x6629e80190a7d 0x15b42b881850add 0x4e009802a80b3 0x15f202ec01f0181))) (q (q (w 0x19c29a406b838a 0x1ac2bd40678a7a 0x1ae02c80890c86 0x73201bc0370009) (w 0x9dc0ab83cb002a 0x142008619016e 0x460088347098e 0x1c008821700ad)) (q (w 0x240884011806e 0x914174825b0c72 0x1ac13f80950122 0xfec2478489012e) (w 0x5b2004c0590112 0x2b427c4015805a 0xa412f824480d7 0x25c0d180088053)))) (q (q (q (w 0x122420d808900b2 0x1aa004c3fb091e 0x540ab806500fe 0x2241a384c70052) (w 0x5c021807b00ce 0x1c1af80e9008e 0x19200ac011006e 0x1ac0278049009a)) (q (w 0xcc0ab82d90052 0x131c00b824100ce 0x4400a8077068e 0xdc0038005067a) (w 0x17421c8422800b 0x140128063005a 0xdc07480170032 0x1401280b68023))) (q (q (w 0x1540168174802b 0x5400380090846 0x3a403180190022 0x5c01b8005004a) (w 0x6c015400980ae 0x46002805d0012 0x108a00ac4f300cd 0x1403180150b82)) (q (w 0xdc00b8011000e 0x33402981328023 0x141c015801d00a2 0x240088509015e) (w 0x26c011803c8023 0xbd200ac3fb0836 0xb400a4019898a 0x64002800900c6)))))) (q (q (q (q (q (w 0xdc00b801102ae 0x18f43118638802b 0x17404082d90106 0x1c00a81b7012e) (w 0x12b4263801102ae 0xfec1ff8347091e 0x5c01b800500c6 0xe41418012800b)) (q (w 0xdc1af8017000a 0x1e00680058012 0x1c01680250eb5 0xc401e4007800a) (w 0x16002802d000e 0x1cc103872500bd 0x10403480050082 0x3a40194005800a))) (q (q (w 0x111c096400782ae 0xce4254400987fe 0x514287802f068a 0x15ca006c509000a) (w 0x4611c84bd0076 0xc03081b10095 0x36284800d000a 0x32009c09f0ab1)) (q (w 0x30400640158dee 0x9cc26a83c4802f 0x90a00cc4550c5e 0x95400c801b805e) (w 0xacc0e182c70116 0x413b80ab0e5e 0x11f418a807503f6 0xd1c26383fb0912)))) (q (q (q (w 0xa841144019812e 0x2ac121825506a2 0x73200ec1fb036e 0x5143178009000e) (w 0x11f400c8095003a 0xc5413b807507f6 0x17420180c10002 0x1e002800d002a)) (q (w 0x25c28981c50a31 0x3a4081802a802b 0xd24004835302ae 0xf640a28155002a) (w 0x100404b851d0a26 0x3400280070a62 0x24c00940098a1e 0x1c004802f012a))) (q (q (w 0xd940068097000a 0x1140fd80a2800f 0x2c4126801f005e 0x2604b81b70a2e) (w 0x22c12a801b0a1d 0x28c11481fb0542 0x11f400b801f0002 0x6dc055800907f6)) (q (w 0x60028007001a 0xfc28b806d0a25 0xfec247848908fa 0x340038001012e) (w 0x6dc00140018a1e 0x6284800d0002 0x16840dd86c10981 0x1e1d783fb093a))))) (q (q (w 0xd1402d800f0151 0x21a004c001000a 0xd4008400d8e32 0xfbc353800d0ace) (w 0x1e41fd8007091e 0x840138063000a 0xa003c0010012 0x2401080070142)) (q (w 0xe000800b0002 0x1ea400140078802 0xca428e40038002 0x9c0f981450a0e) (w 0x240028003000e 0x570002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h69 h76 h95 h96 h97 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u91 := (R (R (R Z3923 u12 12) u27 27) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z1867,(R u128 (R u127 Z3293 127) 128),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R (R Z665 u69 69) u73 73),Z2077,Z3691,(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2335,Z3913,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u34 Z1911 34),Z3385,(R (R Z296 u66 66) u69 69)⟩,⟨Z752,(R u98 Z2145 98),Z3765,Z752⟩,⟨Z1129,Z2371,Z3945,Z1129⟩,⟨(R u32 Z1515 32),(R u56 Z2755 56),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u67 Z345 67),(R Z1979 u55 55),Z3536,(R u67 Z345 67)⟩,⟨Z812,(R (R Z2219 u111 111) u123 123),Z3829,Z812⟩,⟨(R u32 Z1184 32),(R Z2456 u64 64),Z3978,(R u32 Z1184 32)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u91 (R u67 Z558 67) 91),(R u56 Z2025 56),Z3632,(R u91 (R u67 Z558 67) 91)⟩,⟨(R u91 (R u67 Z963 67) 91),Z2285,Z3881,(R u91 (R u67 Z963 67) 91)⟩,⟨(R u91 Z1265 91),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4111,(R u91 Z1265 91)⟩,⟨(R u67 Z1791 67),(R (R Z2990 u26 26) u50 50),(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z1875 u33 33),Z3319,(R u67 (R u65 Z126 65) 67)⟩,⟨Z694,Z2091,Z3722,Z694⟩,⟨Z1076,Z2351,(R (R Z3919 u12 12) u76 76),Z1076⟩,⟨Z1481,(R (R Z2721 u55 55) u61 61),Z1481,Z1481⟩⟩,⟨⟨Z309,(R u98 Z1932 98),Z3462,Z309⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2154 98),Z3786,(R (R Z776 u95 95) u111 111)⟩,⟨Z1141,(R u63 Z2385 63),Z3952,Z1141⟩,⟨Z1534,(R u56 Z2768 56),Z1534,Z1534⟩⟩,⟨⟨(R u1 Z415 1),Z1997,Z3543,(R u1 Z415 1)⟩,⟨(R u82 Z906 82),Z2224,Z3847,(R u82 Z906 82)⟩,⟨(R u32 Z1196 32),(R u128 Z2473 128),Z4053,(R u32 Z1196 32)⟩,⟨Z1754,(R (R Z2935 u59 59) u61 61),Z1754,Z1754⟩⟩,⟨⟨Z628,Z2039,Z3641,Z628⟩,⟨Z1023,(R Z2302 u61 61),Z3885,Z1023⟩,⟨(R u82 Z1332 82),(R (R Z2616 u55 55) u59 59),Z4119,(R u82 Z1332 82)⟩,⟨(R u34 Z1801 34),(R u60 (R u28 Z3087 28) 60),(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1886,Z3327,(R u67 (R u65 Z130 65) 67)⟩,⟨Z725,(R (R Z2112 u73 73) u97 97),Z3742,Z725⟩,⟨(R u18 Z1087 18),Z2357,(R (R Z3929 u12 12) u76 76),(R u18 Z1087 18)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2732,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z323 u3 3),(R u98 Z1943 98),Z3488,(R Z323 u3 3)⟩,⟨Z781,(R Z2191 u59 59),Z3803,Z781⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z2394 63),Z3963,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u32 Z1620 32),Z2789,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z2009 u111 111) u119 119),Z3591,(R u1 Z423 1)⟩,⟨(R (R (R (R Z941 u3 3) u17 17) u20 20) u27 27),(R u60 Z2231 60),Z3860,(R (R (R (R Z941 u3 3) u17 17) u20 20) u27 27)⟩,⟨Z1214,(R Z2483 u111 111),Z4059,Z1214⟩,⟨(R (R Z1770 u3 3) u33 33),(R (R Z2960 u123 123) u125 125),(R (R Z1770 u3 3) u33 33),(R (R Z1770 u3 3) u33 33)⟩⟩,⟨⟨Z633,Z2052,Z3661,Z633⟩,⟨Z1039,(R (R Z2325 u111 111) u125 125),Z3897,Z1039⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R Z2642 u119 119) u123 123),Z4132,(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u98 Z1827 98),Z3194,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1903 u69 69) u97 97),Z3335,(R u1 Z211 1)⟩,⟨(R Z747 u31 31),Z2117,Z3758,(R Z747 u31 31)⟩,⟨(R u82 Z1109 82),Z2363,(R (R Z3935 u12 12) u76 76),(R u82 Z1109 82)⟩,⟨(R u32 Z1504 32),(R (R Z2748 u119 119) u125 125),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z334,Z1969,Z3498,Z334⟩,⟨(R u32 Z793 32),Z2198,Z3817,(R u32 Z793 32)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2401 63),Z3971,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u56 Z2875 56),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u12 12) u27 27),Z2016,Z3614,(R (R (R Z536 u3 3) u12 12) u27 27)⟩,⟨(R u91 Z952 91),Z2254,Z3873,(R u91 Z952 91)⟩,⟨Z1254,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4104,Z1254⟩,⟨Z1780,(R u60 Z2966 60),Z1780,Z1780⟩⟩,⟨⟨Z647,Z2065,Z3680,Z647⟩,⟨Z1051,Z2330,Z3907,Z1051⟩,⟨Z1452,(R u60 (R u56 Z2652 56) 60),Z4140,Z1452⟩,⟨(R u98 Z1839 98),(R (R Z3201 u61 61) u64 64),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1868,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R Z669 u69 69) u73 73),Z2080,Z3706,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2337,Z3915,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2700,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z300,(R u34 Z1916 34),Z3424,Z300⟩,⟨Z761,(R u98 Z2148 98),Z3771,Z761⟩,⟨Z1130,Z2374,Z3949,Z1130⟩,⟨(R u32 Z1516 32),(R u56 Z2757 56),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z346,(R Z1982 u55 55),Z3538,Z346⟩,⟨Z818,(R (R Z2221 u111 111) u123 123),Z3830,Z818⟩,⟨(R u32 Z1190 32),(R Z2458 u64 64),Z3980,(R u32 Z1190 32)⟩,⟨Z1746,Z2912,Z1746,Z1746⟩⟩,⟨⟨Z618,(R u56 Z2028 56),Z3633,Z618⟩,⟨(R u82 Z1000 82),(R Z2297 u61 61),Z3882,(R u82 Z1000 82)⟩,⟨(R u91 Z1274 91),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4113,(R u91 Z1274 91)⟩,⟨(R u67 Z1792 67),Z2997,(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z1877 u33 33),Z3321,(R u67 (R u65 Z127 65) 67)⟩,⟨Z719,Z2093,Z3733,Z719⟩,⟨(R u18 Z1077 18),Z2354,(R (R Z3922 u12 12) u76 76),(R u18 Z1077 18)⟩,⟨Z1490,(R (R Z2722 u55 55) u61 61),Z1490,Z1490⟩⟩,⟨⟨Z314,(R u98 Z1936 98),Z3463,Z314⟩,⟨Z777,(R u98 Z2160 98),Z3787,Z777⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2388 63),Z3955,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1535,(R Z2778 u50 50),Z1535,Z1535⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2005 u111 111) u119 119),Z3553,(R u1 Z417 1)⟩,⟨(R u82 Z907 82),(R u60 Z2226 60),Z3848,(R u82 Z907 82)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u128 Z2478 128),Z4054,(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1763,(R (R Z2938 u59 59) u61 61),Z1763,Z1763⟩⟩,⟨⟨Z630,Z2041,Z3642,Z630⟩,⟨Z1027,Z2320,Z3886,Z1027⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R Z2619 u55 55) u59 59),Z4124,(R (R (R u91 Z1388 91) u92 92) u95 95)⟩,⟨(R u34 Z1810 34),(R u60 (R u28 Z3091 28) 60),(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1892,Z3328,(R u1 Z205 1)⟩,⟨Z726,(R (R Z2114 u73 73) u97 97),Z3745,Z726⟩,⟨(R u18 Z1089 18),Z2358,(R (R Z3930 u12 12) u76 76),(R u18 Z1089 18)⟩,⟨Z1500,Z2736,Z1500,Z1500⟩⟩,⟨⟨(R u67 Z331 67),(R u98 Z1948 98),Z3491,(R u67 Z331 67)⟩,⟨(R u32 Z785 32),(R Z2193 u59 59),Z3806,(R u32 Z785 32)⟩,⟨(R Z1176 u95 95),(R u63 Z2396 63),Z3965,(R Z1176 u95 95)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z2805 u114 114) u120 120),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2010 u111 111) u119 119),Z3594,(R u1 Z424 1)⟩,⟨(R u91 Z948 91),(R u60 Z2235 60),Z3861,(R u91 Z948 91)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2488,Z4060,(R (R Z1232 u96 96) u120 120)⟩,⟨Z1777,(R (R Z2961 u123 123) u125 125),Z1777,Z1777⟩⟩,⟨⟨Z634,Z2055,Z3665,Z634⟩,⟨Z1043,(R (R Z2326 u111 111) u125 125),Z3900,Z1043⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z4135,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1828 98),(R (R Z3198 u61 61) u64 64),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1905,Z3337,(R u1 Z212 1)⟩,⟨(R Z748 u31 31),(R u34 Z2119 34),Z3760,(R Z748 u31 31)⟩,⟨(R u82 Z1115 82),Z2365,(R (R Z3937 u12 12) u76 76),(R u82 Z1115 82)⟩,⟨Z1509,(R (R Z2750 u119 119) u125 125),Z1509,Z1509⟩⟩,⟨⟨Z336,Z1971,Z3505,Z336⟩,⟨(R u32 Z797 32),Z2200,Z3823,(R u32 Z797 32)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2402 63),Z3972,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u91 (R u67 Z555 67) 91),(R u56 Z2017 56),Z3615,(R u91 (R u67 Z555 67) 91)⟩,⟨(R u91 (R u67 Z960 67) 91),(R (R Z2275 u76 76) u124 124),Z3874,(R u91 (R u67 Z960 67) 91)⟩,⟨(R (R (R Z1256 u17 17) u26 26) u27 27),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4105,(R (R (R Z1256 u17 17) u26 26) u27 27)⟩,⟨(R u67 Z1781 67),(R u60 Z2968 60),(R u67 Z1781 67),(R u67 Z1781 67)⟩⟩,⟨⟨Z648,Z2067,Z3684,Z648⟩,⟨Z1053,Z2331,Z3908,Z1053⟩,⟨Z1453,(R u60 Z2655 60),Z4153,Z1453⟩,⟨Z1852,(R u128 Z3217 128),Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1872,Z3317,(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R Z670 u69 69) u73 73),Z2083,Z3716,(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2339,Z3917,(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2710,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z302,(R u34 Z1917 34),Z3452,Z302⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2151 98),Z3773,(R (R Z773 u95 95) u111 111)⟩,⟨Z1132,Z2375,Z3950,Z1132⟩,⟨Z1532,Z2762,Z1532,Z1532⟩⟩,⟨⟨Z353,(R Z1983 u55 55),Z3539,Z353⟩,⟨(R (R Z828 u76 76) u96 96),(R (R Z2222 u111 111) u123 123),Z3835,(R (R Z828 u76 76) u96 96)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2459 u64 64),Z4022,(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1751,(R (R Z2933 u59 59) u61 61),Z1751,Z1751⟩⟩,⟨⟨Z621,(R u56 Z2031 56),Z3635,Z621⟩,⟨(R u82 Z1009 82),(R Z2299 u61 61),Z3883,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2594,Z4114,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1799,(R (R Z3017 u114 114) u124 124),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1880,Z3323,(R u67 (R u65 Z128 65) 67)⟩,⟨Z720,Z2096,Z3735,Z720⟩,⟨(R u18 Z1081 18),Z2355,(R (R Z3924 u12 12) u76 76),(R u18 Z1081 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z315,(R u98 Z1937 98),Z3465,Z315⟩,⟨Z779,Z2170,Z3789,Z779⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2390 63),Z3956,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z2787,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩⟩,⟨⟨(R u1 Z420 1),(R Z2006 u111 111),Z3559,(R u1 Z420 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2228,Z3854,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u128 Z2480 128),Z4055,(R u56 (R u32 Z1202 32) 56)⟩,⟨(R (R Z1768 u3 3) u33 33),Z2958,(R (R Z1768 u3 3) u33 33),(R (R Z1768 u3 3) u33 33)⟩⟩,⟨⟨Z631,Z2042,Z3644,Z631⟩,⟨Z1032,(R (R Z2323 u111 111) u125 125),(R (R Z3895 u12 12) u76 76),Z1032⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z4127,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨(R u34 Z1811 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1900 u69 69) u97 97),Z3331,(R u1 Z206 1)⟩,⟨Z729,(R (R Z2115 u73 73) u97 97),Z3747,Z729⟩,⟨(R u18 Z1094 18),Z2359,(R (R Z3931 u12 12) u76 76),(R u18 Z1094 18)⟩,⟨(R u32 Z1502 32),Z2745,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩,⟨⟨(R u67 Z332 67),Z1958,Z3495,(R u67 Z332 67)⟩,⟨(R u32 Z787 32),(R Z2195 u59 59),Z3810,(R u32 Z787 32)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2398 63),Z3969,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u56 Z2871 56),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩⟩,⟨⟨Z512,Z2011,Z3596,Z512⟩,⟨(R u67 Z949 67),(R u60 Z2240 60),Z3866,(R u67 Z949 67)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2499,Z4064,(R (R Z1233 u96 96) u120 120)⟩,⟨Z1778,(R (R Z2964 u123 123) u125 125),Z1778,Z1778⟩⟩,⟨⟨Z637,(R Z2063 u120 120),Z3668,Z637⟩,⟨(R Z1044 u17 17),(R (R Z2328 u111 111) u125 125),Z3902,(R Z1044 u17 17)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z4136,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R u98 Z1836 98),(R (R Z3199 u61 61) u64 64),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u34 Z1906 34),Z3339,(R u1 Z213 1)⟩,⟨(R Z749 u31 31),(R u34 Z2122 34),Z3762,(R Z749 u31 31)⟩,⟨(R u82 Z1119 82),Z2368,(R (R Z3939 u12 12) u76 76),(R u82 Z1119 82)⟩,⟨Z1510,(R (R Z2752 u119 119) u125 125),Z1510,Z1510⟩⟩,⟨⟨(R u67 Z343 67),Z1973,Z3521,(R u67 Z343 67)⟩,⟨Z805,(R (R Z2217 u111 111) u123 123),Z3826,Z805⟩,⟨(R (R Z1181 u95 95) u119 119),Z2435,Z3975,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u67 Z556 67),(R u56 Z2019 56),Z3617,(R u67 Z556 67)⟩,⟨(R u91 Z961 91),Z2276,Z3875,(R u91 Z961 91)⟩,⟨(R (R (R Z1259 u17 17) u26 26) u27 27),Z2525,Z4108,(R (R (R Z1259 u17 17) u26 26) u27 27)⟩,⟨Z1789,Z2971,Z1789,Z1789⟩⟩,⟨⟨Z654,Z2070,Z3686,Z654⟩,⟨Z1058,Z2332,Z3909,Z1058⟩,⟨Z1455,(R u60 (R u56 Z2664 56) 60),Z4157,Z1455⟩,⟨Z1854,(R Z3228 u125 125),Z1854,Z1854⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1874 u33 33),Z3318,(R u67 (R u65 Z125 65) 67)⟩,⟨Z671,(R Z2089 u33 33),Z3719,Z671⟩,⟨(R (R Z1075 u69 69) u81 81),Z2345,(R (R Z3918 u12 12) u76 76),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2719,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z308,(R u34 Z1922 34),Z3460,Z308⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2152 98),Z3774,(R (R Z775 u95 95) u111 111)⟩,⟨Z1135,Z2377,Z3951,Z1135⟩,⟨Z1533,(R u56 Z2767 56),Z1533,Z1533⟩⟩,⟨⟨Z401,(R Z1984 u55 55),Z3540,Z401⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50),Z2223,Z3837,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50)⟩,⟨(R u56 Z1192 56),(R Z2460 u64 64),Z4025,(R u56 Z1192 56)⟩,⟨Z1752,(R (R Z2934 u59 59) u61 61),Z1752,Z1752⟩⟩,⟨⟨Z622,Z2033,Z3639,Z622⟩,⟨(R Z1021 u92 92),(R Z2300 u61 61),Z3884,(R Z1021 u92 92)⟩,⟨(R u82 Z1323 82),(R (R Z2615 u55 55) u59 59),Z4115,(R u82 Z1323 82)⟩,⟨(R u34 Z1800 34),(R u60 (R u28 Z3086 28) 60),(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1881,Z3325,(R u67 (R u65 Z129 65) 67)⟩,⟨Z724,Z2102,Z3739,Z724⟩,⟨(R u18 Z1083 18),Z2356,(R (R Z3928 u12 12) u76 76),(R u18 Z1083 18)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z320,(R u98 Z1942 98),Z3467,Z320⟩,⟨(R u32 Z780 32),Z2185,Z3801,(R u32 Z780 32)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 Z2392 63),Z3960,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z2788,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2008 u111 111) u119 119),Z3589,(R u1 Z421 1)⟩,⟨Z917,(R u60 Z2229 60),Z3858,Z917⟩,⟨Z1211,(R u128 Z2481 128),Z4056,Z1211⟩,⟨(R (R Z1769 u3 3) u33 33),(R (R Z2959 u123 123) u125 125),(R (R Z1769 u3 3) u33 33),(R (R Z1769 u3 3) u33 33)⟩⟩,⟨⟨Z632,Z2046,Z3651,Z632⟩,⟨Z1038,(R Z2324 u111 111),Z3896,Z1038⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z4128,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z3177,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1901 u69 69) u97 97),Z3333,(R u1 Z207 1)⟩,⟨Z735,(R (R Z2116 u73 73) u97 97),Z3756,Z735⟩,⟨(R u82 Z1103 82),Z2361,(R (R Z3934 u12 12) u76 76),(R u82 Z1103 82)⟩,⟨(R u32 Z1503 32),(R (R Z2747 u119 119) u125 125),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R u67 Z333 67),Z1965,Z3496,(R u67 Z333 67)⟩,⟨(R u32 Z791 32),(R Z2196 u59 59),Z3813,(R u32 Z791 32)⟩,⟨(R Z1178 u119 119),(R u63 Z2399 63),Z3970,(R Z1178 u119 119)⟩,⟨(R u34 Z1719 34),(R u56 Z2872 56),(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨Z525,(R u56 Z2014 56),Z3613,Z525⟩,⟨(R u91 (R u67 Z951 67) 91),Z2250,Z3868,(R u91 (R u67 Z951 67) 91)⟩,⟨Z1235,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4103,Z1235⟩,⟨(R u67 Z1779 67),Z2965,(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩,⟨⟨Z638,Z2064,Z3670,Z638⟩,⟨(R Z1046 u17 17),Z2329,Z3906,(R Z1046 u17 17)⟩,⟨Z1447,Z2647,Z4138,Z1447⟩,⟨(R u98 Z1837 98),(R (R Z3200 u61 61) u64 64),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨Z288,(R u34 Z1910 34),Z3341,Z288⟩,⟨(R Z750 u31 31),(R u34 Z2134 34),Z3763,(R Z750 u31 31)⟩,⟨(R u82 Z1120 82),Z2370,Z3940,(R u82 Z1120 82)⟩,⟨(R u32 Z1514 32),Z2753,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨(R u67 Z344 67),Z1976,Z3524,(R u67 Z344 67)⟩,⟨Z807,(R Z2218 u111 111),Z3828,Z807⟩,⟨Z1182,Z2446,Z3976,Z1182⟩,⟨(R u98 Z1739 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u91 Z557 91),(R u56 Z2021 56),Z3619,(R u91 Z557 91)⟩,⟨(R u67 Z962 67),Z2281,Z3880,(R u67 Z962 67)⟩,⟨(R u91 Z1262 91),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4109,(R u91 Z1262 91)⟩,⟨(R u67 Z1790 67),(R u60 Z2977 60),(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩,⟨⟨Z660,Z2076,Z3688,Z660⟩,⟨Z1064,Z2333,Z3912,Z1064⟩,⟨Z1464,(R (R (R Z2694 u114 114) u120 120) u124 124),Z4161,Z1464⟩,⟨Z1866,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z1866,Z1866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
