import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 58827026554891) (lf 1974473) (lf 3195139)) (node (lf 113811198713999) (lf 63225878454323) (lf 1777753) (lf 3375425)) (node (lf 1269787) (lf 4094124061) (lf 133056343859362) (lf 3424627)) (node (lf 2214846489) (lf 7047028745) (lf 132507057873101) (lf 102265050841116))) (node (node (node (lf 10134610055) (lf 136351925076026) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 133605092925651) (lf 3375385)) (node (lf 1812127763) (lf 8929061901273685835922) (lf 52233044189267) (lf 3342667)) (node (lf 87421711769747) (lf 1532063) (lf 1044962122311188646) (lf 3539325)) (node (lf 1400995) (lf 99740291179273090748661770) (lf 63228563054643) (lf 10603749406))) (node (node (node (lf 9597722763) (lf 119861129461846) (lf 9597722763) (lf 9597722763)) (lf 26941189349391) (lf 6241853525) (lf 3309861)) (node (lf 117108525670547) (lf 170427993702422) (lf 1810525) (lf 3244381)) (node (lf 8043618171440365453450) (lf 11953940565911115726914) (lf 132506789404841) (lf 9664225296)) (node (lf 30239724199943) (lf 7315497035) (lf 7852679253) (lf 548899))) (node (node (node (lf 25840603766799) (lf 16241279077) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688721) (lf 52232775720983) (lf 3277107)) (node (lf 47832447049751) (lf 33539064487979) (lf 6376087631) (lf 3342697)) (node (lf 52228882915343) (lf 118211393167559) (lf 130307900334251) (lf 12482723864)) (node (lf 3288670217) (lf 1504253957890424846) (lf 206716307046488) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 128655075131446) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 1728595) (lf 3293443)) (node (lf 96217938911367) (lf 92484965266054652776169490) (lf 66526426882073) (lf 3506497)) (node (lf 50029725442067) (lf 4094124077) (lf 893029) (lf 3408249)) (node (lf 2214830097) (lf 1777865) (lf 131957301805228) (lf 119857237147676))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 133604958691475) (lf 3244315)) (node (lf 5570256915) (lf 4094074901) (lf 50033349713947) (lf 3539279)) (node (lf 120407060603027) (lf 102266796621982) (lf 66528037642343) (lf 3441023)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 1666395090623021106) (lf 10604027934))) (node (node (node (lf 10403045515) (lf 131955757547606) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 16443416787) (lf 3227943)) (node (lf 30238247673875) (lf 101717107957927) (lf 6241820701) (lf 3228003)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 136905372803241) (lf 9664503824)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 136905641320661) (lf 14362001443))) (node (node (node (lf 43432789794827) (lf 133056342933606) (lf 43432789794827) (lf 43432789794827)) (lf 7583703081) (lf 47834326425623) (lf 3408183)) (node (lf 118209782145171) (lf 1414163272303001642) (lf 6375989279) (lf 3539307)) (node (lf 10551960965571011592206) (lf 127007083520135) (lf 129758144512170) (lf 14630469656)) (node (lf 12416524455) (lf 113813011087502) (lf 136905574121656) (lf 113261375242286)))) (node (node (node (node (lf 89070240874630) (lf 113262180548666) (lf 89070240874630) (lf 89070240874630)) (lf 129205167055019) (lf 63228026216531) (lf 3449251)) (node (lf 7600770206283894702214) (lf 133603213615283) (lf 136903762043093) (lf 3227973)) (node (lf 50029859659795) (lf 499741) (lf 1612345848116297798) (lf 3539321)) (node (lf 10805829777) (lf 1663051) (lf 1657386792527921200) (lf 131951865233436))) (node (node (node (lf 40133852274697) (lf 117661569302606) (lf 40133852274697) (lf 40133852274697)) (lf 15906218155) (lf 133605361344659) (lf 3440927)) (node (lf 12013723795) (lf 12685058227) (lf 12765570287405265141786) (lf 3359063)) (node (lf 102815008776339) (lf 175925887369248) (lf 66527500754985) (lf 9663873040)) (node (lf 1417385) (lf 120410416439435) (lf 134156727894226) (lf 133051511095326))) (node (node (node (lf 13624369291) (lf 126458467762266) (lf 13624369291) (lf 13624369291)) (lf 792729753094504590) (lf 14564368533) (lf 3309867)) (node (lf 47830836387863) (lf 12282388631) (lf 14832853197) (lf 3359079)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 1117024664621220008) (lf 133050571571216)) (node (lf 127004935774343) (lf 15906611405) (lf 136355885498580) (lf 15435874339))) (node (node (node (lf 43433863536647) (lf 136355146301546) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849705) (lf 12617996332616565440534) (lf 3522871)) (node (lf 819742003734659206) (lf 12550824107) (lf 14765719712) (lf 3375473)) (node (lf 10671579279) (lf 127008023044231) (lf 1941613) (lf 16107044888)) (node (lf 15637749897) (lf 1695945) (lf 7852630077) (lf 126455514972206)))) (node (node (node (node (lf 2617368583) (lf 126456320278586) (lf 2617368583) (lf 2617368583)) (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 3383707)) (node (lf 9731956877) (lf 133603213598867) (lf 16711885013) (lf 3211591)) (node (lf 50031738707987) (lf 103916332548252) (lf 128108608643271) (lf 3391869)) (node (lf 352291) (lf 50033081278475) (lf 132506990739632) (lf 10940039198))) (node (node (node (lf 5033287691) (lf 128656685744206) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 1744981) (lf 3178789)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3359067)) (node (lf 120409073901723) (lf 680003) (lf 108807456308923179341512744) (lf 10939924496)) (node (lf 1368103) (lf 1053955576194228362) (lf 133605831098546) (lf 12214255651))) (node (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 3288719401) (lf 1761367) (lf 3506479)) (node (lf 47830836371475) (lf 101717040857256) (lf 14832803997) (lf 3539303)) (node (lf 18144022454287) (lf 56630687883271) (lf 1630362445917470762) (lf 286744)) (node (lf 6715398561535624495238) (lf 52232104501263) (lf 66528306077785) (lf 16107044899))) (node (node (lf 113809185431691) (lf 1080961228892078224) (lf 118761685926086) (lf 3473723)) (node (lf 963870386419851398) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 18144022470681) (lf 1646665) (lf 7315742765) (lf 10469269532)) (node (lf 58827026571307) (lf 1695889) (lf 208914457788476) (lf 136351119769646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119858981978166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 1646737) (lf 3227907)) (node (lf 96217938911371) (lf 32439284424723) (lf 66526426882133) (lf 3408193)) (node (lf 17044376608779) (lf 499771) (lf 133056612294818) (lf 3539315)) (node (lf 2214846481) (lf 1646791) (lf 132507057873069) (lf 10469531676))) (node (node (node (lf 11208351879) (lf 13825065027) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 118211795902611) (lf 3424537)) (node (lf 3422740499) (lf 1482805) (lf 52233044189211) (lf 3408207)) (node (lf 87421711769739) (lf 1499311) (lf 127558852591782) (lf 3359103)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 1666395641519816786) (lf 113260301500446))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 26941189316623) (lf 7852499029) (lf 3326245)) (node (lf 116558702747794) (lf 170427993604118) (lf 6241869909) (lf 3318163)) (node (lf 8043618172539877081226) (lf 1679561) (lf 136904835915977) (lf 113259361976336)) (node (lf 56628540203047) (lf 7315628109) (lf 7852679221) (lf 1335363))) (node (node (node (lf 43432789811215) (lf 16643981413) (lf 43432789811215) (lf 43432789811215)) (lf 3288702993) (lf 48934106488855) (lf 3309875)) (node (lf 47832446984199) (lf 33539064487963) (lf 6376087583) (lf 3359083)) (node (lf 10551960966121102983190) (lf 127007486189767) (lf 130307900137643) (lf 548888)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 136905641238745) (lf 100067235512366)))) (node (node (node (node (lf 1204363) (lf 131953610063926) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 50033618231379) (lf 3326211)) (node (lf 113810124955783) (lf 92487031301390908245950482) (lf 66526426865689) (lf 3522881)) (node (lf 32437539397643) (lf 4094124061) (lf 958565) (lf 3424633)) (node (lf 2214797329) (lf 1908937) (lf 1974385) (lf 10469810204))) (node (node (node (lf 13356032135) (lf 15704342595) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 133605361377491) (lf 3277083)) (node (lf 5570453523) (lf 7852236853) (lf 12765570287955625001034) (lf 3162451)) (node (lf 102814874558603) (lf 4094042145) (lf 62129454243913) (lf 3473791)) (node (lf 1384611) (lf 120410282221707) (lf 134706483716307) (lf 126454441230366))) (node (node (node (lf 11476787339) (lf 133055269191766) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 14295916693) (lf 3309863)) (node (lf 47830433718291) (lf 12416639143) (lf 6241755165) (lf 3260771)) (node (lf 8117288054694580748428) (lf 1630279) (lf 132506789159081) (lf 126453501706256)) (node (lf 88859811084653856798556166) (lf 1810637) (lf 136905641320629) (lf 14362632278))) (node (node (node (lf 43433863536651) (lf 136354877866086) (lf 43433863536651) (lf 43433863536651)) (lf 7583703057) (lf 12617996333166656897094) (lf 3424567)) (node (lf 118208171532423) (lf 1414163272303001626) (lf 1810649) (lf 3244397)) (node (lf 88521357615255) (lf 127008023109831) (lf 1062978719843958954) (lf 827416)) (node (lf 15637749927) (lf 1695949) (lf 136905573990584) (lf 117659421818926)))) (node (node (node (node (lf 1006706695) (lf 117660227125306) (lf 1006706695) (lf 1006706695)) (lf 129204361715851) (lf 50033618214931) (lf 3482023)) (node (lf 7600842263877932630150) (lf 133602810945683) (lf 14564384969) (lf 3293509)) (node (lf 32437673615371) (lf 4094074909) (lf 1612345848116297766) (lf 3187075)) (node (lf 10805813393) (lf 50033081294923) (lf 202317723697200) (lf 133051376877596))) (node (node (node (lf 1138699) (lf 119860592590926) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 981902380739747986) (lf 3473695)) (node (lf 14161207443) (lf 12148170901) (lf 121510733439179) (lf 3424599)) (node (lf 120407194820755) (lf 21475229728) (lf 57731273269289) (lf 85771570872336)) (node (lf 1482921) (lf 129206509461643) (lf 134156727894194) (lf 136350046027806))) (node (node (node (lf 13624500363) (lf 128657491050586) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 16443482325) (lf 3359023)) (node (lf 30238247673863) (lf 100617327796375) (lf 14832853149) (lf 3408231)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 1925227) (lf 136349106503696)) (node (lf 127005875364007) (lf 15906480269) (lf 134706416484532) (lf 15436374118))) (node (node (node (lf 43433863667727) (lf 133057014022256) (lf 43433863667727) (lf 43433863667727)) (lf 797232803100295312) (lf 119311441748167) (lf 3359035)) (node (lf 963857191810515078) (lf 12550824091) (lf 1859683) (lf 3408241)) (node (lf 10671546511) (lf 963883583378350214) (lf 7584194667) (lf 16241279000)) (node (lf 8560118009301034123400) (lf 16174932169) (lf 208914994790492) (lf 128654538260526)))) (node (node (node (node (lf 4764852231) (lf 128655343566906) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 102158438002440724053245970) (lf 3244303)) (node (lf 6493974569610265067656) (lf 6863008549520194945170) (lf 16711885001) (lf 3342663)) (node (lf 50031738707979) (lf 103916332482716) (lf 128108608643239) (lf 3416479)) (node (lf 417827) (lf 58829174300683) (lf 1990771) (lf 95668115193886))) (node (node (node (lf 2885902347) (lf 131955220676686) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 5973385299) (lf 3195173)) (node (lf 15944596496403) (lf 1499191) (lf 120960977617050) (lf 3391835)) (node (lf 120409073868947) (lf 811075) (lf 108807751488355205353373736) (lf 95667175669776)) (node (lf 30239724216359) (lf 1053962173263995018) (lf 2007157) (lf 12215148598))) (node (node (node (lf 17043571204107) (lf 15435874405) (lf 17043571204107) (lf 17043571204107)) (lf 62125695688745) (lf 52232775721043) (lf 3522863)) (node (lf 47832446984211) (lf 136351858475188) (lf 14832738461) (lf 3178857)) (node (lf 18144022421519) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 1335320)) (node (lf 1384489) (lf 1504253957890457670) (lf 1693419988130267224) (lf 16107462768))) (node (node (lf 87420906365063) (lf 1466419) (lf 118761685926038) (lf 3506491)) (node (lf 48929945346057) (lf 1548349) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 18144022470673) (lf 5973286983) (lf 7584194637) (lf 10940022812)) (node (lf 32438613270539) (lf 16174932113) (lf 3129438) (lf 102266795671606))))) (node (node (node (node (node (lf 1138823) (lf 12214640694) (lf 1138823) (lf 1138823)) (lf 90067113590792198824411146) (lf 1974417) (lf 3260675)) (node (lf 113810124955787) (lf 63225878470707) (lf 66526426882121) (lf 3440961)) (node (lf 32437673631771) (lf 33539064504349) (lf 827491) (lf 3252619)) (node (lf 18143888220177) (lf 14564270279) (lf 130307900154029) (lf 113260167282716))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 133605361361107) (lf 3490073)) (node (lf 5570224147) (lf 4094074931) (lf 51133398278171) (lf 3457359)) (node (lf 102815008792731) (lf 1499295) (lf 127008761233574) (lf 3383707)) (node (lf 1859747) (lf 120410416455883) (lf 1666395641519816754) (lf 117658348077086))) (node (node (node (lf 11476770955) (lf 126458199326806) (lf 11476770955) (lf 11476770955)) (lf 25841409253391) (lf 14564368595) (lf 3162407)) (node (lf 1237015) (lf 1396146124410372118) (lf 6241869901) (lf 3514795)) (node (lf 1286173) (lf 1745097) (lf 136904835915945) (lf 117657408552976)) (node (lf 56628003266567) (lf 1679563) (lf 8121131093) (lf 13825064995))) (node (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 7583703085) (lf 52232641470535) (lf 3391797)) (node (lf 100615985488019) (lf 33539064422427) (lf 6376054863) (lf 3391851)) (node (lf 10551960966121102983182) (lf 127008023060679) (lf 129207851638955) (lf 13825064984)) (node (lf 7046766601) (lf 13893198023) (lf 136904835801273) (lf 102266258800686)))) (node (node (node (node (lf 1335435) (lf 136351656640566) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 63227757764691) (lf 3350935)) (node (lf 113811198697607) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3547567)) (node (lf 50031738724379) (lf 499765) (lf 1892455) (lf 3449251)) (node (lf 88521357631633) (lf 1646729) (lf 62129722695729) (lf 126454307012636))) (node (node (node (lf 13745036271623) (lf 16107044931) (lf 13745036271623) (lf 13745036271623)) (lf 12684992683) (lf 120410953375891) (lf 3359007)) (node (lf 12013707411) (lf 11363716799950764785684) (lf 12765570287955625000986) (lf 3293523)) (node (lf 120407060603019) (lf 21475328048) (lf 62129454243881) (lf 3506559)) (node (lf 1417379) (lf 129206375243915) (lf 134706483585203) (lf 128653464518686))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 14832836821) (lf 3162411)) (node (lf 17044108140551) (lf 12416639127) (lf 12839352759550854397980) (lf 3309923)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 1080992019110232232) (lf 128652524994576)) (node (lf 127005338443943) (lf 1941709) (lf 134706483601589) (lf 14630469667))) (node (node (node (lf 25840603750407) (lf 131957099724906) (lf 25840603750407) (lf 25840603750407)) (lf 91882494582086001678942224) (lf 12617996333166656897046) (lf 3473719)) (node (lf 118209782210711) (lf 1414163272302936090) (lf 1810593) (lf 3309933)) (node (lf 10805829787) (lf 118211393151111) (lf 129758144315562) (lf 15435874328)) (node (lf 15637815465) (lf 16174932173) (lf 136904768684216) (lf 119858445107246)))) (node (node (node (node (lf 1543577607) (lf 119859250413626) (lf 1543577607) (lf 1543577607)) (lf 129205167022219) (lf 63227757748243) (lf 3514795)) (node (lf 10035244966473436872712) (lf 133603213631667) (lf 16711885015) (lf 3342661)) (node (lf 50029859659787) (lf 103916399599773) (lf 1612345848116068390) (lf 3219847)) (node (lf 88521290514576) (lf 58829174317131) (lf 202317723664432) (lf 136349911810076))) (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 1089988771796639890) (lf 3490079)) (node (lf 12013756563) (lf 16443154611) (lf 121510733373595) (lf 3490135)) (node (lf 102815008776331) (lf 581699) (lf 66528037642313) (lf 86871082516496)) (node (lf 1482925) (lf 129207314768011) (lf 134156727763122) (lf 11677319203))) (node (node (node (lf 7453250302387237781643) (lf 131956025983066) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288719405) (lf 16443416725) (lf 3440943)) (node (lf 47832447000599) (lf 12282290327) (lf 121510733455517) (lf 3424615)) (node (lf 1302559) (lf 47834057990151) (lf 59930565173291) (lf 10469212184)) (node (lf 127005338427527) (lf 1695823) (lf 136355885252788) (lf 15704342563))) (node (node (node (lf 81605370723237347941498886) (lf 136355548954736) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1080961229026328720) (lf 119311441748119) (lf 3391803)) (node (lf 963870386419851410) (lf 12550758555) (lf 63229100089443) (lf 3441009)) (node (lf 720663361889681550) (lf 1035941177416278150) (lf 62129722712141) (lf 16643981336)) (node (lf 1400875) (lf 13893181585) (lf 208914994790460) (lf 131953073193006)))) (node (node (node (node (lf 2617434119) (lf 131953878499386) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 102158438020455122562727954) (lf 3375377)) (node (lf 1204243) (lf 8929043885775664726162) (lf 1117012018962530504) (lf 3244363)) (node (lf 85232590831888008332066826) (lf 1532087) (lf 127558852821190) (lf 3441021)) (node (lf 811043) (lf 58829979607051) (lf 64329148555315) (lf 100066161770526))) (node (node (node (lf 5033385995) (lf 133054732320846) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 6241820755) (lf 3227941)) (node (lf 29139004497941) (lf 30239992635415) (lf 120960977551514) (lf 3473755)) (node (lf 120409073868939) (lf 598083) (lf 136905372803303) (lf 100065222246416)) (node (lf 56628003282983) (lf 1679437) (lf 8121131123) (lf 12482723875))) (node (node (node (lf 43431850270731) (lf 15704342629) (lf 43431850270731) (lf 43431850270731)) (lf 3288719377) (lf 48934106587159) (lf 3211569)) (node (lf 30238650327047) (lf 136351858475176) (lf 995415378645057692) (lf 3211625)) (node (lf 17044242358287) (lf 98531217785703672605851654) (lf 1630361895557480490) (lf 11677319192)) (node (lf 3288670247) (lf 12322848423038629232654) (lf 206716307144808) (lf 16241680498))) (node (node (lf 113809185431687) (lf 32439284441139) (lf 118761685827734) (lf 3522875)) (node (lf 10330573015638421454868) (lf 4094124085) (lf 133606435250403) (lf 3359091)) (node (lf 2214846493) (lf 7047028807) (lf 7584194605) (lf 95667980976156)) (node (lf 32438747488267) (lf 1974477) (lf 3162371) (lf 12214362166))))) (node (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 1080977173958426768) (lf 3285391)) (node (lf 113811198697611) (lf 63225610002451) (lf 48934106505241) (lf 3473729)) (node (lf 50029859676187) (lf 4094124085) (lf 860261) (lf 3375481)) (node (lf 2214830105) (lf 15638012103) (lf 130307833036972) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 14630469699) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 120410819158163) (lf 3522841)) (node (lf 3422773267) (lf 7852171315) (lf 51133398212635) (lf 3490127)) (node (lf 120407194837147) (lf 1433759) (lf 1908841) (lf 3408255)) (node (lf 368681) (lf 129206509478091) (lf 1666395641519685682) (lf 119857371365406))) (node (node (node (lf 13624254603) (lf 128657222615126) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 14832804051) (lf 3211559)) (node (lf 17044108140563) (lf 12416639155) (lf 6241869853) (lf 3162467)) (node (lf 88521223397525) (lf 1745101) (lf 136905372803273) (lf 119856431841296)) (node (lf 56628540137479) (lf 14832738507) (lf 8121131061) (lf 13825761358))) (node (node (node (lf 25840603750411) (lf 131956831289446) (lf 25840603750411) (lf 25840603750411)) (lf 3288670225) (lf 52232641470487) (lf 3359031)) (node (lf 118208171532435) (lf 32439015923739) (lf 6376054815) (lf 3457387)) (node (lf 10551960966121102950414) (lf 118210990497927) (lf 129758144512202) (lf 14362001432)) (node (lf 11879653543) (lf 113813078204559) (lf 136905574121688) (lf 11677491246)))) (node (node (node (node (lf 1335443) (lf 12482797626) (lf 1335443) (lf 1335443)) (lf 129204227498123) (lf 63228026200147) (lf 3416479)) (node (lf 6420178585566483398790) (lf 133602945179827) (lf 14564384981) (lf 3178821)) (node (lf 32437673615379) (lf 499757) (lf 57731273482279) (lf 3473785)) (node (lf 10805829789) (lf 15638143177) (lf 202317723697256) (lf 128653330300956))) (node (node (node (lf 22541666230281) (lf 16643981379) (lf 22541666230281) (lf 22541666230281)) (lf 11611234445) (lf 133605092909203) (lf 3408159)) (node (lf 10403111059) (lf 12416622771) (lf 12765570287955624935450) (lf 3342675)) (node (lf 120409073885339) (lf 21475328032) (lf 66527500755017) (lf 3539327)) (node (lf 1482915) (lf 129207314800843) (lf 133605898215603) (lf 131951999451166))) (node (node (node (lf 11476885643) (lf 14630559834) (lf 11476885643) (lf 11476885643)) (lf 11745452199) (lf 16443449557) (lf 3244331)) (node (lf 30238650343447) (lf 12282388647) (lf 14832853205) (lf 3342691)) (node (lf 8117414157133615939724) (lf 56630151028807) (lf 1117020816129196200) (lf 131951059927056)) (node (lf 127005875314855) (lf 1679501) (lf 136905641074869) (lf 14631067738))) (node (node (node (lf 43432789794823) (lf 133056611369066) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 12617996333166656798742) (lf 3506487)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 1777825) (lf 3285391)) (node (lf 10805829783) (lf 127007486173319) (lf 129207784521898) (lf 15704342552)) (node (lf 15637881001) (lf 13893214353) (lf 7852630109) (lf 11677769774)))) (node (node (node (node (lf 1543626759) (lf 12483076154) (lf 1543626759) (lf 1543626759)) (lf 6862972516324592599178) (lf 63228026183699) (lf 3547567)) (node (lf 10035244966473436856328) (lf 133602945163411) (lf 136903762043081) (lf 3162439)) (node (lf 50031738740763) (lf 103916332548268) (lf 1612345298024710182) (lf 3375485)) (node (lf 319523) (lf 58829979639883) (lf 16175177961) (lf 10603487262))) (node (node (node (lf 2885804043) (lf 126457662455886) (lf 2885804043) (lf 2885804043)) (lf 12684992653) (lf 1089990970819895442) (lf 3522847)) (node (lf 14161240211) (lf 16443187381) (lf 120960977617098) (lf 3539287)) (node (lf 120407194820747) (lf 614467) (lf 66528037642281) (lf 9663963152)) (node (lf 98967590600866) (lf 981897982156300426) (lf 1099011914909499570) (lf 11678277678))) (node (node (node (lf 918828891648401546) (lf 133055537627226) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688749) (lf 9003002018649834406036) (lf 3457327)) (node (lf 30238650327059) (lf 828762948696850582) (lf 121510733389981) (lf 3457383)) (node (lf 18144022454295) (lf 56630151012359) (lf 1630362445917470794) (lf 10603446296)) (node (lf 127005875298439) (lf 43435743043599) (lf 2039929) (lf 15704809578))) (node (node (node (lf 87420906365067) (lf 136355683172466) (lf 87420906365067) (lf 87420906365067)) (lf 1080961229026295952) (lf 118211661586583) (lf 3440955)) (node (lf 963870385950048390) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 1318945) (lf 1035945575462789254) (lf 7315742797) (lf 86871887822876)) (node (lf 32438747504683) (lf 1974479) (lf 208914994659388) (lf 133052584837166)))) (node (node (node (node (lf 4764917767) (lf 133053390143546) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 120410953392339) (lf 3457297)) (node (lf 1812111379) (lf 8929061900174174208146) (lf 1794139) (lf 3293515)) (node (lf 85232590957988797898440714) (lf 1532079) (lf 127558852821158) (lf 3473789)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 64329148424243) (lf 102265185058846))) (node (node (node (lf 5033517067) (lf 136353267253326) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 7852433491) (lf 3260709)) (node (lf 46731190542357) (lf 170427993702438) (lf 120410617757850) (lf 3490139)) (node (lf 6862900449933387776138) (lf 630857) (lf 132506789404873) (lf 102264245534736)) (node (lf 56628540153895) (lf 6241755211) (lf 66528306159669) (lf 12483584058))) (node (node (node (lf 17043571204103) (lf 16107044965) (lf 17043571204103) (lf 17043571204103)) (lf 7583703087) (lf 52232775721031) (lf 3162419)) (node (lf 47830836371463) (lf 1531963) (lf 6376087639) (lf 3309929)) (node (lf 52228882915351) (lf 98531217821732469624815622) (lf 130307900334283) (lf 12214255640)) (node (lf 7046766631) (lf 1504253957890457614) (lf 206716307144792) (lf 16643981347))) (node (node (lf 113810124972175) (lf 63225610018867) (lf 118211594469526) (lf 3350935)) (node (lf 10330573015638421454856) (lf 4094124077) (lf 128658297348258) (lf 3391859)) (node (lf 18144022437905) (lf 7047159881) (lf 110016382146554406048989228) (lf 100066027552796)) (node (lf 58827831894059) (lf 1679505) (lf 3187075) (lf 113261912113206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cea43cc42b08f1 0x144243dc26b04be 0x144a43ec3350676 0xd2243fc197033a) (w 0xe0c1f448818712 0x221643d85949107 0x18b2443c7250da1 0x2226340862d8e4a)) (q (w 0x1c3432a488b82c6 0x223e3928680911b 0x1a2a448c11702c5 0x1854344468b8c2e) (w 0x1c2a344c6350666 0x225634288938e1a 0x1c2e385870d0de9 0x147244bc26b0665))) (q (q (w 0x1c94329489989fa 0x227629485da9137 0x227e42881171031 0x228630c87230bf5) (w 0x1c8a451c7250e0d 0x221c38348a58e4a 0x229e294889d0a22 0x1b5a339c7250ce5)) (q (w 0x22ae28b88a98c26 0x1c1a456c2970021 0x22be2fd88a5914a 0x223c32948b1913a) (w 0x228e45186668ca7 0x1542459c3af096d 0xf1444048b583d6 0x22e639286f0916f)))) (q (q (q (w 0x22ee1f783f50691 0x91a45ec6170c6d 0x226c37848bf8386 0x230e12f83329183) (w 0x1cba462c72d0bf5 0x18de31b85fb0c2e 0x231e32b86f90c65 0x592464c3010f21)) (q (w 0x22dc1f448cb822e 0x22162948884919b 0x42467c1ff0491 0x197a468c1a30532) (w 0xa2c31c865f8e26 0xc0c196428b8352 0x2356123865311a7 0xe2423e48d784be))) (q (q (w 0x22e436848d98706 0xabc14d46d18b1e 0x2376339868091b7 0x13c446fc445116d) (w 0x1a42470c4bd0976 0x13341a086c10e0a 0x1a463e58010899b 0x1a92360c6190e2d)) (q (w 0x1b1435348e38df2 0x19aa32cc65911cb 0x1c6c34148e78c22 0x23ae19888e98e32) (w 0x42476c4df0f4d 0x1ae2477c129025a 0x185433d48f18e4a 0x19d638d86748cf7))))) (q (q (q (q (w 0x19ec35f48f38c5e 0x1f3e3e780108cf7 0x4247ac8f10e2d 0x183434a47bf8f7e) (w 0xd2247bc6430682 0x23ee26888f987e2 0x210247ec7290bf5 0x195a47fc4e109ca)) (q (w 0x1a1c12589018c26 0x241644d87169207 0x20c2483c3eb0691 0x1e92484c7a309ce) (w 0x242648484e909ca 0x177a485c7250ccd 0x242c340490d912a 0xbaa488c2c3121f))) (q (q (w 0x1854337491384f6 0x1aca48ac6350586 0x246631889178e1a 0x1c1c358c7250d61) (w 0x247647386309237 0x1caa3ddc7bb0021 0x195e2fd86570df2 0x185c32d491f8496)) (q (w 0x1c62490c24b0cb7 0x185431a49238e36 0xa3430386608c2b 0x1f2c0db46078c7e) (w 0x18fe34783408c6b 0x18360d4860d0c85 0x12ea321c3b10979 0x10b423d47cb8166)))) (q (q (q (w 0x249e05a8010924b 0x12b2494c4fd0ad1 0x1aea495c60f0d76 0x1b5428a492d8e36) (w 0x24c64718632925f 0x1844497493387c2 0x2236446866a925f 0x1e6c3f4893302cd)) (q (w 0x1e6c27387ea926b 0x1fa4274879a926f 0x23b647687a49273 0x23b427384e31081) (w 0x24ee1d884b691db 0x214249ec1d30a45 0x1c8a49fc8690822 0x223e2fd8331111e))) (q (q (w 0xc043c649418622 0xc443be49439032 0x251e188878e928b 0x25263d984e310b1) (w 0x252e3d984e9107d 0x25363d984e71099 0x424a7c68902cd 0x1f1c00849518f6e)) (q (w 0x254e27a87ac8f8f 0x231c0b349558f62 0x108c23d49578496 0x16641c5854e92b3) (w 0x1cb6362872c8a9f 0x1bda4adc63702cd 0x15b4281495d8c26 0xf342c4495f80a2)))))) (q (q (q (q (q (w 0x258e39286e292c3 0x259618581ff05d9 0xb6e16e81b305b5 0x1c0216ec25d0665) (w 0x19de33b87018e1a 0x26a4b3c3c50775 0x1b8a022c0450096 0x1b8e2c8809b9172)) (q (w 0x1a0445cc7250df9 0x12fc1e383b892d3 0x23a4197496b8976 0xc444b7c5f712db) (w 0x200c0e1885092e3 0x25d647485f692e7 0x1bc24bbc9630e2d 0x1c6c33449799172))) (q (q (w 0x1b0437e497b8dfe 0x17824bec5f70d83 0x248c384497f8e0e 0x260e2ee85f31303) (w 0x261619788dd05d5 0x17f24c3c88d0499 0xc31c89898e26 0x7e4100898b8352)) (q (w 0x263e2de87b2931b 0x1c1a4c8c71b0dfd 0x25ec16049939172 0x118416049958b4a) (w 0x183c38386690bbe 0x118637e86ff0c32 0x116c16088a30bbd 0x118623085a708ce)))) (q (q (q (w 0x119e37f871b0da5 0xcc2307c3110661 0xc0c369c2490ca6 0x17f400146fd84ba) (w 0xe0c1bb45fd8bfe 0x17fe49186f286ef 0x169a37fc5bb0be9 0xddc1f449978b7a)) (q (w 0x266646e82ec86ef 0x12ea4cdc303065e 0xfcc1a4499d8272 0x185e30b867c933f) (w 0x14024d0c1c30a2d 0x19cc38b4501834a 0x2696309866c9347 0x269e02780510add))) (q (q (w 0x15ba4d4c3af07d1 0x1182026c04b009a 0x14a44bf44618b7a 0x26ae29485e092ff) (w 0x26124d6c6130d0d 0x26b437b49858602 0x26124d7c333135b 0xa142d449b1850a)) (q (w 0x26d648782c09367 0x4ec25d49b7865e 0x1b9e37c86e69373 0xbaa4d2c9a50dad) (w 0x1c6c37249bb850a 0x26f622484348dcb 0x9224dfc61705d1 0x6e429048c19182))))) (q (q (q (q (w 0x27060e182be8a43 0x1a3c355c7130d55 0x27161a084191387 0x13c447dc4cf11f5) (w 0x27261d784be938f 0x272e3fa825d0e9d 0x272a4e6c23d04be 0x15cc2fc49cb90f6)) (q (w 0x274604583e8939f 0x11ec1b0848f0691 0xe141ba49d388fe 0x11f24eac47f08f6) (w 0x11f24ebc49306c2 0x274c1a4844507ca 0x10ac25f49d993ae 0x27762b9859293b7))) (q (q (w 0xfa24efc70d0da9 0x134425e49e186d6 0x2796268834893c7 0x12da4f3c4cf096d) (w 0x65427849e989a2 0x27b6226834893d7 0xf2c4f7c8d908f6 0x27ce1c2847a93e3)) (q (w 0x9e24fac3c70975 0x237c23e4279836a 0x144c2aa859091bf 0x124c1a44555848e) (w 0xdb423f49f7891e 0xd2422684ba93f3 0xb0c446824693f7 0x27f624d8348911b)))) (q (q (q (w 0x16f42ef89930b4d 0x2806223834893ff 0x179c2f682b70ba5 0x281626789e49407) (w 0x177a490c9210e21 0x6c413a4a078912 0x25f42d3427584ee 0x11e213bc2850616)) (q (w 0x5bc278497d87ca 0x149c2dd85e69413 0x195436b85549417 0x186430886130de2) (w 0xb0c333866b0cda 0xb622aac1c30a52 0x7bc2a64611855e 0x1552309c5e70bd6))) (q (q (w 0x1114504455584c2 0x199e0ec851e8cab 0x17e2335c3f1120d 0x7fc2b98249120a) (w 0x15bc11889608cdb 0x1d6c00849058ace 0x186438b85f88eb7 0x28363788592920f)) (q (w 0x262434746198c32 0xb4347c3410006 0x3fc05f80bb0062 0x262a016c18501fa) (w 0x216205dc27d0506 0x13c24c4c83f09c2 0x42507c47b088e 0x10041a441ab8356))))))) (q (q (q (q (q (q (w 0x200c27087fe9423 0x1d9427087689427 0x285e1e584f0942b 0x28661a18347093a) (w 0x23fc41984df1061 0x23de47b81a891ff 0x211a50dc38909e1 0x1d0a50ec83909ca)) (q (w 0x1faa50fc74509ca 0x20ea510c7e909ca 0xbaa511c84909ca 0x137c40a4a258c2e) (w 0x137c4284a279026 0x137c3f64a29908a 0x137c3b44a2b8fd6 0x70c3b64a2d8ece))) (q (q (w 0x212426f8854945f 0x28ce215847a9463 0x12ec51ac4530b61 0x19ac3f44a37884a) (w 0x28e627e87f106a6 0x17aa51dc4d30975 0x11fa51ec5e703de 0x243c19949f393e6)) (q (w 0x18439e490f8582 0x6a2520c7e3147f 0x1a0419746078c0e 0x27d64fa84be9487) (w 0x291627380d102c5 0x18ba523c2950b71 0x23cc0b24a498e36 0x292e181818305d6)))) (q (q (q (w 0x22962fd88a50bbd 0x24b43934a4d8b7a 0x29462fd84ab149f 0x294e1c983990d1d) (w 0x5f4521c3111485 0xe2c1c1852294ab 0x296627e85b094af 0xee252dc49508f5)) (q (w 0x297625d84b700a2 0x297e160891d02cd 0xcba530c311065d 0x64c203490d921a) (w 0x298e1a3834509e2 0x1ae625589070d71 0x1aea532c5730aad 0x102c3474a499492))) (q (q (w 0x14b40e4440b8826 0x17ea533c5170a22 0x29ae37c8a698e56 0x192c53386d78dae) (w 0x37c00186090d86 0x3641cc835309d2 0x64295840b08e2 0x1a9428b851107c2)) (q (w 0x1c3437c86b30daa 0xd4c27487290e56 0x27f21c9c3930732 0xff450849fd8932) (w 0xe5c08384ae9423 0xd241e6856a94cf 0x58a536c389116e 0x107c1db4a6f820a))))) (q (q (q (q (w 0x5ec3aa4a718692 0xdac23f417b8e62 0x29d643d833294e7 0x16ca53bc2690b21) (w 0x14dc53b4a79852a 0x6dc2c1855094ef 0x16d253dc5cd0b92 0x160c0db4a7d84f6)) (q (w 0x28f430982af14ff 0x24640b34a818bd6 0x150428f4a8388da 0x1cea543c1cf150b) (w 0x5443be4a89880a 0x17cc2fa84c705f6 0x17ec39686b49517 0x2242546c46f0e5b))) (q (q (w 0x1c9c2fd4a8f8c6e 0x1c6438d87269523 0x2a562f98a938bf6 0x17d234ac6950681) (w 0x2a663928a978e2e 0x2a1254dc4890eb9 0x2a160db858903a2 0x29ec28e802b0a3d)) (q (w 0x16c42e68a850362 0x58a54ec34709fa 0x13c40bb8a9f8c6e 0x138c18e87e5022e) (w 0x11ec06280ed0f36 0x1442550c44f08a6 0x1fd429486d78dae 0x16d416889d29547)))) (q (q (q (w 0x184a550c3471542 0x17aa53fca3d14fe 0xa4453f4aa591b6 0x11ec0588a7f954a) (w 0x2a962e484910b6a 0x13cc368c6d10a21 0x162429482310ade 0x11e41a583f70fea)) (q (w 0x1fc41a38571089e 0x2aa647485f8954f 0xfdc3fa85290da1 0x13cc4fb84790696) (w 0x2a943fc8aa70b62 0xd1c2b887b71542 0x179a550c7ed0fe2 0xfdc3094aa58b2e))) (q (q (w 0x1f92553c5c90932 0x29ac37b4aab8606 0x14a4535c58f0def 0x1fe41fb8aad8fea) (w 0x15c45508a2b154e 0x27dc23c4aa18fe2 0x2a02557c347154f 0x1edc2e485b50932)) (q (w 0x2ac636286b49503 0x241a546c0e11519 0x17ec3f287230606 0x2342483c79b0642) (w 0x131c3be4ab3842a 0x1e6c2788907031e 0x15c42278453151a 0x2ad63f4835309c2)))))) (q (q (q (q (q (w 0x12941818a250e5d 0x11ac3f285fb120e 0x231436286b50642 0x16d413d8a8d0f36) (w 0x13842b887e3156a 0x12963f887e906a6 0x17ec39183031531 0x16ec18e86b58fca)) (q (w 0x1fb43f484e10ae2 0x2a6655187f0920f 0x1cbc08b83031449 0x289619285fb0f36) (w 0x2ad614a8aa38fca 0x241c55bc5b504f6 0x2abc3f584e1094a 0x1fb455087e906ea))) (q (q (w 0x15bc27986d6920f 0x1fd42c485290462 0x2a6c4834ab9868e 0x2abc3f58a810ff2) (w 0x1cba483caa106ea 0x17ec1778a818c2e 0xbac4d185f89543 0x4409e87e50616)) (q (w 0x1df4080827b016a 0x114c2da87b711de 0x241c25f84b70982 0xecc00848ef8ae2) (w 0x11e423d83750162 0x22c645887f4920f 0x1e6a4d1c7f107ee 0x5c2054aaf8642)))) (q (q (q (w 0x11ac1f1852f098a 0x1a942ed85f308de 0x1be438387170d66 0x1ca439587250e1a) (w 0xcc2fd83530e46 0x1f9c4d187e9076e 0xd1c2b887ef0f6a 0x17243fc85bb0722)) (q (w 0x157c2d887ed0fe2 0x17243fc8a2b1536 0x268e3f5855f0b62 0x268c1da89270975) (w 0x16e42278453120e 0x23bc2af87b70b62 0x2274385858e91df 0x268e3f887f50a52))) (q (q (w 0x19c255dc68b14c1 0xb0439786718d1a 0x2afe06a8abd8bf6 0x2b0623c802908f5) (w 0x268a561c34713ee 0x1fe42dd857107ee 0x1a9c1f049a38b92 0x1e6c39d86c500c6)) (q (w 0x2ae41928405118a 0x1fe44d187e906a6 0x28ac55b87f10b92 0x23bc3f68ac30fd6) (w 0x272c30c87228d4f 0xfdc1fc87f50bf6 0x28ac35384a50ae2 0x23bc3f68ac30fd6))))) (q (q (q (q (w 0x186654d87f8894b 0x29fc30c46a78b92 0x1c3db86a70b6a 0x12044778ac30fd6) (w 0x18643538ab68c33 0x2b0c3f58a2b094a 0xfa2252c7ed11de 0x18664fc836d0042)) (q (w 0x1a9e3cd83211555 0xc843cd80e11579 0x9ec3db829b0fc6 0x2b043f58a2b156a) (w 0x16e42e6844f04f6 0x1fb4252855f0b62 0xbaa252c8ef000e 0x279c25249a38616))) (q (q (w 0x288417986b493cf 0x28dc2dd844f1582 0x157c1d785b10b72 0x23bc2b884a513ce) (w 0x6dc543829a894b 0x13f41188ab30b12 0x147c16981d88d6b 0x1f8a477c4fd14f6)) (q (w 0x147c16881b9058a 0x23bc0d885890a82 0x2a2c38c871b0cd2 0x1ad42b7804700a2) (w 0x11ec06280b10022 0x1edc54e83470ae2 0x115422785cd0b76 0x16c42dc827b08a6)))) (q (q (q (w 0x22b2334c4a509fa 0x147c1b981d90766 0x8c453d856f0a3a 0xb1235ac4fd0362) (w 0xfdc1b947198ce2 0x16240db85410a3a 0xd1c3f686690d6a 0x16e42e687b7153a)) (q (w 0x19a625284fd0b62 0x28dc25b8051124d 0x16c42dc84530cd2 0x1edc25284fd153a) (w 0x2b041ba8478894b 0x1ad624084788cd3 0x1e6a456c4950c25 0xd22477c77d031e))) (q (q (w 0x12962528927879a 0x58a4f3c4490c25 0x10844934a7b81c2 0xd244fe89e694ff) (w 0xd4c396846a93cf 0x12941e689e69517 0x27f42248aa4953b 0x129454e85810692)) (q (w 0x28ac2b88aac953b 0xf341a484250842 0x1fc454e87f9094a 0x1acc54d846a955b) (w 0xd4c2fd87290e1a 0x28ac3f583f70fd2 0x16041a484250842 0x102454e87f9155a)))))))) (q (q (q (q (q (q (q (w 0x144254ec7f1094a 0x5742584aad8a52 0x37c06c8a5307c6 0x1aec35986a508e2) (w 0x1cac38d870d0df2 0x17b235dc7270e52 0x1c9e2a2851f03d2 0x172c1a48585036d)) (q (w 0x13f439385eb0892 0x2ae610b856e956f 0x147a561c2c70b65 0x16ca562c545039e) (w 0xdca563c5cb051e 0x249a564c3b7000a 0xb62565c4a50892 0x2adc0da8acd858e))) (q (q (w 0xd1c22285890e4e 0x2b2c2d980b90866 0x2a743db84fd093e 0x85a55bc4a514fe) (w 0x15bc25e804f05ea 0xd241e483d10b0a 0x1edc55b87ed084a 0x2ade54e84fd094a)) (q (w 0xac00883b306e5 0x15442b7851d0a3e 0xdca565c1b10462 0x1474567c51f0056) (w 0x2b4e1b7852495a3 0x22d628e88b50a49 0x162253fca7f0949 0x249c1a384291596)))) (q (q (q (w 0x13f453f84a50f6e 0x179a53fcab7153a 0xedc55c4ab78a7a 0xdcc0ec85249573) (w 0xa3c1488ab9000a 0x13f45688541036e 0x108422485b307ee 0x160c2c08349084a)) (q (w 0x13f425287b714fe 0x251419744a5953a 0xbbc08b86a694ff 0x19ac3344a9d85d2) (w 0xc843f24ab9892a 0x38415e879b153a 0x14ac0e3840b08e2 0x13cc0fa85110a2e))) (q (q (w 0xe441cc85670ada 0x1acc36a86a507b6 0x1a3438686f90cfa 0x17ec39787290e56) (w 0xef43f787b50fce 0xd4c51087e30692 0x2ae43f5866b0fd2 0x2b2e3f884a50fea)) (q (w 0x1fb44f4c3a913d1 0x2b2e1a48acb15ab 0x17da56bc1eb0a99 0x13cc1c94ad98b76) (w 0x9ec35285b907b6 0x1f943958a250df2 0xc9418e85fb0f36 0xaec3f787b50fce))))) (q (q (q (q (w 0x1fa41a98a211596 0x1fd455c87eb0cd6 0xe4e1a48ad50fe2 0x16c2349c6930681) (w 0xad42ea4a2589e6 0x178255cc5b10b72 0x14a427088af915e 0x2b543f887f50ff2)) (q (w 0xfac3f486690902 0x1b5a565c3930692 0x137c33587e906a6 0x1fc43fa87f90a52) (w 0x1fac1c98ab909e6 0xe4e1a48ad51596 0xcc236bc187065d 0x77c29d4acb935a))) (q (q (w 0x19a256ac5110a2e 0xff41a44adb892a 0x270c1a043938726 0xbc454e87e48683) (w 0x1afa4e1c27b03ea 0xabc56646bf8d8a 0xd1c4fe8a3d0bd6 0x2a761c985c90b6a)) (q (w 0x1f92566c13d097d 0x2a042fd4aaf955e 0x2b7607082c09503 0x2a62458c8b10fe1) (w 0xf941fb856709e6 0x2b7e23c86690696 0xfdc570ca9b1161 0x12244a2890c95c7)))) (q (q (q (w 0x13c40bb8a630eba 0x1e6c0c78a7e95cb 0x1a0435283e100c6 0x1c8c39587250df2) (w 0x101439d85fb02ee 0x2b8c3f4835315ca 0x12942788adf0fd6 0x16ec3f88a9d0ff2)) (q (w 0x2b7e1c98453089e 0x1e6c25b84e30fd9 0x11e43348a0907ca 0x22cc5104ae388f6) (w 0x2b7c571cae31456 0x2b7e1c9844f08a6 0xe4a573c6a7065d 0xc745514ae9891e))) (q (q (w 0x2a8e3ae8abf0fc6 0x16d413d88b30fda 0x2b7c2268ae90fd6 0x1a941ed4aeb8726) (w 0x2bb62fd872b0df2 0x2a8c3f684b70722 0x1fac57587e906a6 0x1fc41c9844d15d2)) (q (w 0x2ba656f85b504f6 0x2abe083810d155d 0x2b7c2da827b1545 0x2a041754aa38fd6) (w 0x153c1fd82729503 0x83c14d81b31532 0x241c008856d042a 0x19a405882d10696)))))) (q (q (q (q (q (w 0x2a8c23d84791582 0x2a743fc84a50f6e 0x2b7c2d884f30b6a 0xbcc09f427395d2) (w 0x2b41da814702da 0x115c25b84f10976 0x6d414d4147899e 0x2d409f8217064a)) (q (w 0x15b425f82f1009e 0x241e45983af09aa 0x2ba413981470fd9 0x51e56f85b50726) (w 0x2884139c48f0cd1 0x2a760c389849533 0x13643ae877d155e 0x123c1908ae30fca))) (q (q (w 0x1fb451584e30f36 0x9ec0a38a99120e 0x12943db8adf0b6a 0x14c1db41478726) (w 0x1fd21c9c5690ace 0x12b2483c7f1155a 0x22ca527c5fb149e 0xd4c1ed4aa3899e)) (q (w 0x6c42a88ad095bf 0xbdc00882171582 0x14c1db84bb016a 0x6c42a8866695c7) (w 0x23440088217052e 0x172445a8ae306de 0x16c41a3844f08a6 0x292a333c0530b72)))) (q (q (q (w 0x1cec3cd893900c6 0xbdc202816d0fca 0xedc25d84f10202 0xfdc13d80530fd2) (w 0xd1c22784530cce 0xbde2d885b90f6e 0xbdc333c3c50691 0x51c49484fd0ace)) (q (w 0xdac23c4147894a 0x1ede031895a85ef 0xf82525c06302c9 0x1be423e86a50696) (w 0x17ec4ad872b018a 0x592395c0630d4b 0x1cea499c0631266 0x10141f08ae380c6))) (q (q (w 0x1a3433e89c295d3 0x16bc2b485fb0e5e 0x19f60a387ed094a 0x13c43538177065d) (w 0x14441bf86bb1387 0x1a0435986d508d6 0x1c8c39487250e1a 0x1ed43f383530bf6)) (q (w 0x2212359c7f10fde 0x1bc43fa86bb87f2 0xfdc2fd87230e4a 0xfdc4f387f90fe2) (w 0x1fac20486b30fd2 0x111c22284391456 0x16cc3f684f30692 0x51c1a484490cfa))))) (q (q (q (q (w 0x69427f467d9456 0xa7e0d1829e89ff 0x140a0ecc19f03b1 0x68c14e4503834a) (w 0x85e0d08216853b 0xa8210cc1a10431 0x68c14d42a18346 0x1ace0d188da8537)) (q (w 0x14e2103c199040d 0xcd41af45398a0e 0xe8e19b83a286bf 0xe7a1d0c3370741) (w 0x664104439f866e 0x14ee283853a8413 0xa22146c19b0519 0x65c0e442898336))) (q (q (w 0x15fe284857e8393 0x106220ec3390839 0xce420d44198672 0x8160cc82048837) (w 0xd720e5c1970395 0xcd41ad435d866a 0x13e60ce84f886b7 0x13ea27bc19d09ed)) (q (w 0x138c44844fb833a 0xa2e0cd828a8dab 0x257a391c4d914c5 0x6644c64725834a) (w 0x224619b8a528e53 0x24ca205c3390815 0x24e449a48db89d2 0x24d60048a849267)))) (q (q (q (w 0xa304c6090005 0x1804001460b8c16 0x180e30180028c03 0x6a2001c6050005) (w 0x18ec0d446058c72 0x18ee31e81a88c73 0xab20d4c6410351 0x1cbc2fd42ad8cca)) (q (w 0xab638d82ac8bf7 0x187a311c70d0c45 0x1b14312461f8df2 0x189e34686268c4b) (w 0x1a5a31ec7130d8d 0x1c4c32246418e26 0x1936389864c8c8b 0x18e2300c7150c01))) (q (q (w 0x1c1436446398e2a 0x192638286488ccb 0x18ea301c7050c05 0x1bbc365463b8e0a) (w 0xe37780028d1b 0x1ab234bc6c30d3d 0x1b0c304469f8d86 0x1a4e36186928c13)) (q (w 0x42305c67f0c15 0x6bc008419f833e 0x6960d28010835f 0x420d0c1a10021) (w 0x6b400841a38346 0x19fe3e18010835b 0x42356c7990021 0x1f7400846c38fa6))))))) (q (q (q (q (q (q (w 0x1b1e3ed80108d8b 0x42364c77b0021 0x1f5c00846cb8fc2 0x4639c80108ddf) (w 0x6da004c009036d 0x3c0db400d801a 0x6de19d84f8801f 0x13ea27bc33b09ed)) (q (w 0x14140db44f98676 0x13de28284f6836f 0x29ea27cc50509f1 0x13c39244fb89ce) (w 0x1c162738a8c8df3 0xd2421084250cf9 0xff4483467d828e 0x120429385e70ff2))) (q (q (w 0x245c4ef846b0a22 0x10242d984f311fa 0x1c363f881470cfa 0x16ac389c3c50acd) (w 0x51c33e84a50e1a 0x121424186928e1b 0x1fa41a9870c8e2b 0x1fac219866b0172)) (q (w 0xd1c3f881471456 0x2abc527470d8cfa 0x130426d877d0e37 0x17ec34589c28e4b) (w 0xffc0bb873b0e56 0x1fd2392c72509e2 0x224c2f0852907fa 0x120424a87f911fa)))) (q (q (q (w 0xfac3f4472f8fe2 0x102439787250e73 0x1ce2392c1470cfa 0x19f4392872f89c2) (w 0xf8a386c7ed0e1a 0x238c258847102ba 0x23f4534892d122e 0x18c35347259522)) (q (w 0xffc17683e10e76 0x2a44534867511c6 0x7d408082f50fca 0xea42b684d1097a) (w 0x159c51c8a210fd2 0x10ac1d487eb0cd6 0xd1c0a384a50e1a 0xbc4359467d8cfa))) (q (q (w 0x22d429285eb03ae 0x6842d983f706de 0x10a42228449076e 0x1c360298349084a) (w 0x1c3239cc1d70535 0x159c0a38929078a 0x19f633e84a509fa 0x2e40d183710865)) (q (w 0x1dee1cb8ade8e1b 0x1fcc29485730b1d 0x1fd44f387f90cfa 0x1f0e49686a28f33) (w 0x1dee1fb877b0fd1 0x16c23e9c10d1345 0x2b823ebc67d09fe 0x28ac53488e30ef6))))) (q (q (q (q (w 0x1f6e3f887ed0fd6 0x1bd43eec8930bb9 0x14a42b986f58b1e 0x1f6c33483f70fea) (w 0x16ec22785c90ff2 0x1fcc1a487f10fae 0x1dec3cc47d78cfa 0x1fcc53488e312ba)) (q (w 0xd2421087eb0cfa 0x108451587ed0fe2 0x24da3ccc3490fae 0xfdc2788ae102da) (w 0x1fe40d18ac10fd6 0x16ec22785c90762 0x16c405a84b714ba 0x109451b84cf0b72))) (q (q (w 0x19f427f83490f32 0x3400481a28f33 0x1cbe39787ec8faf 0x2ae23edc301065d) (w 0x14c447b47e1868e 0x228434049078a5e 0x263637b859292bf 0x26b42c949a390f6)) (q (w 0x13844d149c38662 0xfac3fa87e90ae6 0x1fb43cc83ff07fa 0x1f8a4d1c67d0fe6) (w 0x3543cd89e7864a 0x2314558846d01a2 0x198e30486629473 0x12da529c30305d5)))) (q (q (q (w 0x29ee2688a63878a 0x246e2ef891b08d9 0xd4c0b688db0f35 0x1cec25e87e90202) (w 0x5dc1ff83c507d6 0x236e26887f1142e 0x2a161f58a8b0fd1 0x120454283eb1441)) (q (w 0x102421587eb11b6 0x1e644d187f114f6 0x236e33882c08f33 0x16e24d1c4471469) (w 0x12ba51ac5b30892 0xe5c46286bf155e 0x2a16135859294f7 0x1cec2b988a10de2))) (q (q (w 0xfdc1fc87f51517 0x130453d87e9151b 0x1fa253dc7ed0fe6 0x2b7e2708a2b05ee) (w 0x111c3f6877d14f6 0x29ee22684cf09b2 0x12c4570c1190409 0x18fc20586510bfa)) (q (w 0x15e42bb80370d26 0x155c2ae8355069a 0x1b9c35f83db07be 0x1fbc53488c511c6) (w 0xe5c27987b50fce 0xb4450480f08817 0x15de056847b1582 0x115c2bb840b0fd5)))))) (q (q (q (q (q (w 0x1f8a205c5b50872 0x1fac3ae8abf156a 0x16d413d840b091e 0x1cec0318ae68817) (w 0x1a04471840507be 0xf544508a6915ca 0x1fd222bc4f102ee 0x24cc53280631512)) (q (w 0x1a8c50486e50f36 0x11ec1a580c507b6 0x5dc22b87eb08f2 0x113c2e484f10ff2) (w 0x1fb41cb840b0b76 0x29ec3f983d514ba 0x13cc33e87990692 0x15de54687f28817))) (q (q (w 0x102e20587e90cfa 0x1fd453286e714d1 0xd2c57646a38fe6 0xe5c22b87eb08f2) (w 0x16ec3f48a5d0fda 0x29ec22785c90ff2 0xd243cc840b0b62 0x1fcc546867d0fe6)) (q (w 0x2b842fe440b8cfa 0xf0c349863f0ca2 0xdc1aa834d0442 0x155c2ae84ab0962) (w 0x1b9c35f83df07b6 0x1fbc53488c511c6 0x115e1cb87b50fce 0x1824084811111dd)))) (q (q (q (w 0x12c43668355006a 0x1afc0db83df07b6 0x29a4462845711c6 0x1fa41cb87b50fce) (w 0x10e428687f30b36 0x15dc53d84f10fd6 0x109421084450fda 0x1e641a4840b0812)) (q (w 0x29743f641098cfa 0x1fa451084e10842 0x115e0b684ba8817 0x15de17b8a2b126e) (w 0x23be21284211455 0x1f922bbc57709e1 0x9ec080877d153a 0x16d425d81270642))) (q (q (w 0x113c51589370eba 0x102c4778577091e 0x1e6433e8a7b0212 0x21ec2c941098692) (w 0xc3c306440b87f2 0x17e447a84ae8f33 0x23be18584c7021a 0x2b2a499c5c9156d)) (q (w 0x2b8c1ef4a7b8606 0x131c5334a89880a 0x28962048a2494cf 0xcca546c95d0b25) (w 0x2ad643d8a9d92be 0x1782555c31d1555 0x1aba44ac333112a 0x10242da4acb8c16))))) (q (q (q (q (w 0x149c0dc852295c3 0x2a2c3f94ae38696 0x15cc4c6467d8cfa 0xff433e87f4931b) (w 0x1f9233ec10907fe 0xcbc3be8303025e 0x49c3cd4a8b94c2 0x2a2c0c381810efa)) (q (w 0x12ea575c75d15cb 0x10ac5314aed8812 0x10ac5104aef89a2 0x13441e283eb096e) (w 0x2bce1b8847e95e3 0x42433e8af10e5d 0x19f624c89328213 0x228238dc4110e35))) (q (q (w 0x1c7c4ae86bb1532 0x13044a285f70e2e 0x1fdc2de844709b2 0x1fc43fa83490212) (w 0x1cbe49185f68e3f 0x12aa20bc4171121 0x1384208877b0f86 0x1dee1fb87e9072e)) (q (w 0x17da3e1c34b07b5 0x138454cc9451526 0x130438f83f70fd2 0x16f426787ed09b2) (w 0xd2408487f70ff2 0x2a662608a988e3f 0x1fdc3fc85bd09b2 0x1fb2578c3490212)))) (q (q (q (w 0x15c41c94adf95be 0x246e06a891a95eb 0x113438f8adf15e1 0x1c7e1a484cf088e) (w 0x1ae62b983970d71 0x1c6e3be84c10e35 0x2a64548859f1255 0x2abc16687e3157a)) (q (w 0x1c6c3f5847b018a 0x11342f5877d0982 0x1fb426c8453088e 0x4243fb8349099e) (w 0x2b7c456471b8e3e 0x133c226871b1456 0x1c7c1a48453088e 0x1fac3bd87f28e37))) (q (q (w 0xfdc55286690726 0x1fb422384c10fee 0x2adc28087f1099e 0xd2422684530212) (w 0x24ae4af832e8ef7 0x1c6e38f877b0e35 0x17dc3e9859f0959 0x2a4438b8675125a)) (q (w 0x1c7e086830b1142 0x159a3bdc889065d 0x62c3ae4a998ae2 0x22843408a7e955f) (w 0x5dc1a48a7f8e46 0x17da56fc71b09e2 0x16f4263831111d6 0x2b7c1fc8ab495e3))))))))) (q (q (q (q (q (q (q (q (w 0x1fd438d84f102ee 0x1f0e3e1847895bf 0x15bc57bc2310b11 0x25c257dc56715f3) (w 0x2bf60bb85bd098e 0x1df257fc71b09e1 0x31423e4afd95fa 0x2c0e2408a4c9603)) (q (w 0x2c163fc81090fee 0xd344484b0795be 0x168a585c3551613 0x2a0a586c4f30b76) (w 0x2c3e24480d102fe 0x246c4868aab0fc5 0x1cec0c58aab8b7a 0x1fac3ae8411080a))) (q (q (w 0xd2457f8481091e 0x2c1c08487f70ff2 0x2a6c555875c9623 0x2c4e0bb84111537) (w 0x1bb62bf86930dd9 0x1b7631c86dd0a71 0x251453084c712e9 0x1cac3cd818f0efa)) (q (w 0x101439d81770b7a 0xfdc3f48b130fd6 0x1f8a589c1090fee 0x2aaa58ac31d019e) (w 0x123c3f5875d0822 0x2c440bb8b130902 0x1fdc3fc8349160e 0xebc25e4aab8212)))) (q (q (q (w 0x2b964af8ae4960f 0x11ec56080af12a1 0x12dc25d805112a3 0x2baa589c41f1623) (w 0x18c0b2862d0d02 0xfdc3f4816d0f36 0x101439d84f102ee 0x1c6c25d81010e36)) (q (w 0x2c3e0318b0e95d7 0x2a2646288e51511 0x1fdc57584091535 0x1c6c27881770212) (w 0x2a6c58987ea9537 0x1fe438d834915be 0x12ea54dcaab0fda 0x5fc5224adf95ca))) (q (q (w 0x111456f875c95cb 0xd2455587ed1536 0x21ec4d74a9b8e36 0x13c40bb81910d76) (w 0xfdc3fa84e30f36 0x11f24d7c4e10fd2 0x26bc3f8836b1412 0x1e6c27087e91456)) (q (w 0x28824d7c7ed09c6 0x15dc3f84aab9626 0x225c343895d0d76 0xfdc1fc87f50e76) (w 0x13c40bb89af1556 0x224c2de85de8aef 0x1fd424488970d0a 0x6441fb875d0e76))))) (q (q (q (q (w 0x107c3f589371442 0x26bc27881770aee 0x26c44f345778fee 0x1fdc1fc873b030a) (w 0x1aee51089370212 0x1df24d7c5bd1219 0x4e409387e50d76 0x24dc25d875d0202)) (q (w 0x15dc24784451456 0x1c6c1a481091536 0x15ec47b45778ff2 0x248c2fa46bb8afa) (w 0x2a6e181890c93cf 0x118c448811102d1 0x23945748355069a 0x17ec4628a89117a))) (q (q (w 0x1cec03187b50fde 0x3645844aab880a 0x256c48b846b003e 0x1fbc47e8a891556) (w 0x101439d80630f6a 0x15dc24c8afe9557 0x2c543f24adf8692 0x41c263871f153e)) (q (w 0x6443be879b0eba 0x2b7c0bb84070e46 0xd2424c81090fee 0x1044555471f8aee) (w 0x2b7c0bb84390fd6 0x1c7c3f481090fee 0x18c35283490fda 0x1fa456f81770f36)))) (q (q (q (w 0x1fb438f84050e76 0x1a962bb83490932 0xa1434086730fa5 0x1df43f287e3065e) (w 0x63c19083250d4e 0x1a9438fc17702aa 0x1fb456f81090fee 0x1fd40bb8ab48d4b)) (q (w 0xfdc56f83f91557 0x40425d46a58d4a 0x290e4508a42956b 0x126456f817714fd) (w 0x12f253fc5770692 0x292c574c3910202 0x22f4202873b1512 0x22843408ae70bf6))) (q (q (w 0x1a9456f8a7f02ee 0x1d7253fc7e90e36 0x2a2c340862d15ca 0x12f4080816d0f36) (w 0x2c4c3f58177075e 0x2a2624c83f90e76 0x228437885730815 0xfdc3fa8a890fe6)) (q (w 0x1c6c3528adf14fe 0x12da205c5770692 0x2bea352c4090722 0x26b42ca4a7f875e) (w 0x1fb2545c3331513 0x1fa451084e11626 0x1e6a56fc3490932 0x13c43f684e30e3e)))))) (q (q (q (q (q (w 0x2a24198471f8932 0xa144da88969513 0x1f943f180d515cf 0x24dc19083250eba) (w 0x4243fb8b130fd6 0xfdc3fa84f102ee 0x126456f83f90e76 0x15dc205871f0692)) (q (w 0x4243fb83490e36 0x41c26384ac8817 0x1c7e50b840a8e37 0x2aaa53ac17714e9) (w 0x2aae20583ff07fa 0x64c39d8b0f0eb9 0x1c7e555871e95bf 0x11fa555c19314e9))) (q (q (w 0x2c1438f4aeb804a 0xd2c204847895ff 0x2942582c3db0956 0x6c1af4a51872e) (w 0x2c3e27985a886bf 0x1772589c4090955 0x15cc2f94b158a6e 0x11e40598436962f)) (q (w 0x1bac2bf4b1988fa 0xd141b28b188aff 0x2c6e1b2851c8dd7 0xd7e1ef835f07b5) (w 0x159a58ec4fd1571 0xefc1ed4b1f89fa 0xe400b860a9643 0x12f2591c3e107b6)))) (q (q (q (w 0x2c9e0968b25876a 0x2ca62d184f30a39 0x16942d180ab0831 0x16041d485669657) (w 0xf6c01c83a2965b 0x3bc57943a387c2 0xf0c1df855695e7 0x2c462158b10965f)) (q (w 0x1b8202ec05d0c15 0xd9423c4b318c1a 0x2c741a281469667 0xd061a08b2a828f) (w 0x276a58bc5bd162d 0x4f45924b35825a 0x8c41a18588966f 0x13f458f856f094a))) (q (q (w 0x12f4027856e894b 0x147a59dc3b51673 0xe4a59ec525070e 0x2cfe27e8b1f078e) (w 0xd225a0c37108f9 0x2dc21a4b4386ce 0xea44f48b45897a 0x28425a3c34709a2)) (q (w 0xff42054b49868a 0x63c56f879a9697 0x2d361a38a1095bf 0x12ec2da81011225) (w 0x2d3e13488d29227 0x2c4a5a8c303111d 0x12940a38b138722 0xedc005843296a7))))) (q (q (q (q (w 0x2d2e2008b4a96ab 0x1c7a5abc35308d5 0x12762058347093a 0x1c7e3fa8a751435) (w 0x1c542068b291161 0xc4c2bd81a90d76 0x17dc2f9877d044e 0x2c5438f84c109a6)) (q (w 0x1fbc201838b0706 0x1fd43f587b50fce 0x224c38085fb0d16 0x16f4548892311fa) (w 0x2bf2189c3790fee 0x1fac20887f915be 0x17cc57a87f28e3f 0x1c7c50d84c1162e))) (q (q (w 0x1fb420885a309e6 0xf5424e83430626 0x248c47e87010fd6 0x16f45a587f51522) (w 0x29d2189c7f90fee 0x1a2c50d849d8806 0x4245a587f50bf6 0x251436b471f8626)) (q (w 0x1a2c36bc75d0efa 0x1c7c26985fb1163 0x2b7e2b987f294eb 0x21ec3f8859316a6) (w 0x24b43fc8403110a 0x1fd4534895d1522 0x22643f84af58212 0x13045a58af495fb)))) (q (q (q (w 0x29d43f683130e3e 0x164c44c8ade8627 0xe0c442887b0fe2 0x1c7e08484030716) (w 0x171435d82690659 0x22162fc85f70b8e 0x1b5a53ac20d0b11 0x2bf43f946d79556)) (q (w 0xf7c1f0839706a6 0xe2c1c1873b00c6 0x29d42b34aab8806 0x15ec2c74a758ade) (w 0x2bd624784f095bf 0x1b5c2784b159422 0x1a2c5818b4b0fea 0x1b5e3fc87f70bf6))) (q (q (w 0x25142fb88b10e41 0x16f436b84c109a6 0x2c62458c7f90fee 0x2bfa594c3450706) (w 0x14041c94aff8802 0x15c426d85770dd6 0x17dc2f987f3128a 0x2a445818923162e)) (q (w 0x1b5c2608aff0fea 0xf543fb85bd1162 0xcca189c3130ff2 0x1cec43d868b155e) (w 0x42438f84030df6 0xc4c3fc8b4b0fea 0x15de13585948627 0xd2236bcaab0211))))))) (q (q (q (q (q (q (w 0x2bda26bc4d709aa 0x1c7e2b3856f07a2 0x11f2458c0eb1681 0xac0ec494581d6) (w 0x280a555c51f0a3a 0x2abe29e8ab70892 0x1c9c2f682cb1555 0x36423842cb8a3e)) (q (w 0x16042b34415882a 0x125c248834895ef 0x1614027821695ff 0x2c6a2c2c5670ade) (w 0x3bc5a04b038a86 0x14741c28ad09637 0x102455a84fa96a7 0x2d662298a02956b))) (q (q (w 0x22025adc53d156e 0x280a5aec44d0796 0x280a2a3c3450a8e 0x12cc3e14b5f8a86) (w 0x2d1425b47c38722 0x2d86181832e968b 0xcc25b1c1290975 0x14f41654b658606)) (q (w 0x724304864a8597 0x2da601380f096cf 0x6443be887b1281 0x280a5b5c177031e) (w 0x1cea5b6c3450716 0x102c5a383ff0e56 0x2dac3cd817716da 0x1fb42788b4b0fea)))) (q (q (q (w 0x149c535472b8626 0x2db420583471406 0x1cac3f985730626 0x102a395cb4b0fea) (w 0x1fb439584d116da 0x1934102472b8626 0x1c042d142058c0a 0x18c4a7473b91fa)) (q (w 0x126445b8b4496d7 0x12543f689fd09a2 0x1472395c3130e56 0x149c28a4b6f8a4e) (w 0xd1c2054b718bce 0x28c5914b73868a 0x1b3c349834d08e2 0xe645b34b238d9a))) (q (q (w 0x28c0ee801d057a 0xd4c238851507b6 0x168c2d38b2309ee 0x130c2ca858f0bde) (w 0x10443da87e70fde 0x5c1f04b2395be 0x1aec2fe834d08e2 0x163c13482650c0a)) (q (w 0x17042e180a70b2a 0x159c27985a30b52 0xf43da87e70fde 0x10442558391095a) (w 0x1afc5af840b079a 0x23f44ef87011646 0x1bc446288e51562 0x2dcc50185271142))))) (q (q (q (q (w 0x154c1898b4b0fea 0x163a5afc7f70e56 0xe445af85011532 0x277c3808b230956) (w 0x1bc44728ab10d7e 0x149c45088c511fa 0x154c5a58a030fea 0x1fdc2088b730626)) (q (w 0x29ec2ca4a998e56 0xf1428c856694f7 0x2c641c3840b079a 0x2dcc501872b093e) (w 0x102e1898a990fd6 0x2c8e2a681b30ba5 0xe1c5a5840b115a 0x2a643f58a031632))) (q (q (w 0x2dcc189872b093e 0x29ae2b98a6a8817 0x14f420587f30fea 0x2dcc1898a030a4e) (w 0x13d450886a29533 0xe5c3fb8a990fe2 0x2dcc395840b0fe6 0x103e20784168817)) (q (w 0x28e220bc41116ad 0x1fac208875d0902 0x1fdc2058313092a 0x1cb420b440b8e56) (w 0x1a8e3938aaa882f 0xa6a395c4310b71 0xabc05a82c705e6 0x1cb60678162855f)))) (q (q (q (w 0x28e61e883c9096d 0x2bf254cc3cb0691 0xe4a57ec34b06a6 0xd0c1ea84790b56) (w 0x102c1c5810896af 0x2c0e27e8b0296bf 0xc4c084849b16ad 0x228438b85f30ae2)) (q (w 0x1fcc1c1840b0b76 0x228438b85f30ae6 0x126c5af85e70b76 0x2d5e189840b0212) (w 0x2d5c3f586d70d4d 0x231438b88e50bee 0x179c2dd87ed1142 0x102c084849b16be))) (q (q (w 0xc2c3f246a78626 0x134c4a8813d0efa 0x10ac58887c3097e 0xa9406d8abc8daf) (w 0x6431d81c90c16 0x13e428885170a5a 0x129433286490fe2 0xe4401c869d0d42)) (q (w 0x2bf41ed83e10746 0x15cc3f986d70fd6 0x17cc2fb857b0afa 0x23f438b88e513be) (w 0x1a9c24f88a1118a 0x166c3da87e70fde 0x2d7c2f385bb0b16 0xc4c20581090936)))))) (q (q (q (q (q (w 0x72450887f48393 0x127427841c996e6 0x72426088a10d02 0xc4c20581090936) (w 0x3c20e4cb4b0fea 0xd1c5a24313800a 0x1472205ca7f0e3e 0x1114459449d86d6)) (q (w 0x19261d28b44894b 0x85a332c0e712b1 0x18e432e469d8462 0x1124459426d84da) (w 0xebc205465d88a6 0x1a9e26b84bc8817 0x1b5e2e1827f0b49 0x1df61a283611631))) (q (q (w 0x2bda252c44d0949 0x16f42fb47b5874e 0x994134860c8f87 0x14c40df85128fcb) (w 0x1fc62cf82c08fdf 0x7623f9c0e102cd 0xf1c4f649518046 0x27b6293852292b3)) (q (w 0x2bde21780e908f5 0x108457ec5c90b61 0x10c409d84be9623 0xfb61f6899e9697) (w 0x1b524cfc42f08f5 0x16ec2da4b5781c2 0xf1e1e38a0096bf 0x16ca5b3c6610511)))) (q (q (q (w 0xdbc1f44b7584f6 0x2de621384ba96ef 0x15725bdc285136d 0x75c56942038406) (w 0x2d8e2188b6295a7 0x75c5bec36f0a45 0x2e06222843696ff 0xdac23e80b305ed)) (q (w 0x2e160f385229707 0x2e1e28e838f1169 0x5d25c4c41108d9 0x10445414b8b8242) (w 0x22844bf4a8381a2 0x1926268864892ff 0x19aa2a3c59b0a8d 0x7260e487e916e6))) (q (q (w 0x27f424a84d11689 0x10ac1b0847896e7 0x2e3e0678a5e971b 0xb0a5c8c61705d9) (w 0xfac4fe4b938ce2 0x171c2e286ba972b 0x2e6608684ac972f 0x16225cdc4fd1169)) (q (w 0x67a5cec5d5036a 0x11f25cfc0270166 0x84c2b64ba186da 0x2e9609087ba9747) (w 0x2e9e40684890ebd 0x234a5d4c4fd0add 0xc2c2fc4bab92be 0x11f422288cc975b))))) (q (q (q (q (w 0x2ec64fc836d175f 0x2ece29a85370d75 0x17e25d2c1231749 0x27725dac4cb0af6) (w 0xc3419749ad935a 0x95412c8604976f 0xc0c4cc8b649773 0x44408a86089333)) (q (w 0x136c26c83489777 0x2efe17e832e977b 0x2f0612a82590351 0x16c25e1c139097d) (w 0x1d7a5e2c44f088a 0x13f45e24bc781a2 0x2f2e22284329793 0x27925e6c3cd0ad9))) (q (q (w 0x2dc25b444d889a 0x126450849e5897a 0x2f460e6851e979f 0x22525e9c303135d) (w 0x2f5612f88958a52 0x2be658f84fd15f1 0x2d4c5ebc38f0691 0x1caa5ecc4fd1792)) (q (w 0x16ca5edc7bb11a2 0x29925eec2910b96 0x2c07b4a25944a 0x53411b805681ef) (w 0x9841244bdf8296 0x41c271816497c3 0x2f9606288da97c7 0x1dda5f3c25304a1)))) (q (q (q (w 0x6e42924be98616 0x2d665ac85e697d7 0x184a5f6c2850b49 0x163a591ca031646) (w 0x119c2d1497992f2 0x2fbe2b8859288cf 0x25ee2d1897b0585 0x2fc623c8b9f08f9)) (q (w 0x269616189a50a2d 0x144c5f9c23f0ab1 0x257445486e70b22 0x2fde32d824897eb) (w 0x23064ee81ff1181 0x26da13bc5bd04ed 0x24441994bf98602 0x2ff65c0847c97f7))) (q (q (w 0x2a625ffc0b10345 0x2a6625f84bd088e 0x16c4600c2b50535 0x24441974c038b72) (w 0x16e2602c3011223 0xad42dc4c078856 0x262a604c42b0b62 0xa6c2dc4c0b843e)) (q (w 0x27ea606c42b1812 0x26b45b249fb93ea 0x7ac0ec4c0f84d6 0x1d1a608c51d0a4a) (w 0x97c12e885507f6 0x2ebe5d7847e9827 0xcc2602c1871809 0x11f260ac3010312)))))))) (q (q (q (q (q (q (q (w 0x305e1b689f9088a 0x234a60cc18b112d 0x13cc2ae4c1b84be 0x11ec4f989fa983b) (w 0x159a610c42d183f 0x1d6a34ec56f0d3a 0x1492611c76701ce 0x7fc37e4c2586d6)) (q (w 0xfa41c18a988dfb 0x30a618189b6984f 0x295a615c3650691 0xa146144a578372) (w 0x30b61b58c109853 0x30be0e281bd1315 0x169a618c4f50b45 0x15c42b646778cee))) (q (q (w 0x97c5fd4c338722 0x30de32d8246986b 0x29ca61cc285057d 0x237e1b589e111be) (w 0x30ee19d85051315 0x1efa61ec36b0a45 0xe1c23e4c3f8606 0x242c15f4c41871e)) (q (w 0x8fc1744c438d02 0x31160998c20847f 0x156118823b00a9 0x311e01180250a49) (w 0x27ea624c5bd0bb9 0x27ee23f847b06ca 0x1a72625c36508f9 0x26442d443e787ce)))) (q (q (q (w 0x1fd437e886c989b 0x3da37ec81d0e9e 0x111c25e40f7800a 0x11823facacd086a) (w 0x26042fa4461850a 0x10d622384349303 0x91a627c53d0a3d 0xc1c1744c518372)) (q (w 0x3545fd430784fa 0x13643354c538316 0x137c629876898ab 0x31661fc874698af) (w 0x304c26f88ff18ae 0x230a609c4df11fe 0x214a62bca2d0316 0xa1442b84fd13ba))) (q (q (w 0x137c06a876898b7 0x149c28f8c5b0582 0x1a1c485895d0b2a 0xc845138c570d02) (w 0xfe4518874704c2 0x6e426f88ed07ee 0x23fc60981c31452 0x289c1928802944f)) (q (w 0x215a513c4df11da 0x2e542784a298b7a 0x304e1428bf89463 0x315e00283b306ed) (w 0x225262dc68b112d 0xc9c51548958912 0x1692513c8ed144e 0x2f5c2f44a2b89ea))))) (q (q (q (q (w 0xbc453646b38d66 0x16cc2d880b90d66 0xf242b746b3978a 0xf343894a6d8ad2) (w 0x1cc39a46b38d66 0x1843a1471380ca 0x256a389c7130f46 0x97c4a74bd780e6)) (q (w 0x317e1d489e298bb 0x1e124e0c9c10391 0x318640887a3020a 0x20743d781050f21) (w 0x31962c1856898c7 0xedc00283731821 0x28f430885ea98cf 0x1642308c5b30d66))) (q (q (w 0x26fc2fd46b384be 0x10da634c303137f 0x343564c6b888e 0x273a636c00f0012) (w 0xc440c484c711d6 0x26064c085dc91d7 0x161e2cc83cd0b0d 0x1492637cb3d06e5)) (q (w 0x13f428f4c7189fa 0x31d6223843298e7 0x6da2a7c5830a9d 0xf6a63bc60d0d9e) (w 0x10bc4ea4c79872e 0x108e211834898f7 0x20f22d3c8b90b4d 0x16f44374c7d8b7a)))) (q (q (q (w 0x32062de875098ff 0x320e2788a1709b9 0x2b82642c4f5100d 0xd1426e4ae18b76) (w 0x322650d8c878686 0x3c2645c5730f59 0xcb2646c47b1582 0x62c3ab4c439886)) (q (w 0xffc2018348991f 0x324e1188c6c9923 0x17a42f5838f15ad 0x2b5e29485908bd3) (w 0xe0c28e4c9584be 0x16622a5c54b192f 0x14409f4c998a7a 0x2a4437285589937))) (q (q (w 0x327e1cb84ae993b 0x1442650c12f0975 0x1c1ba446788ce 0x2f2a1bac4371632) (w 0x2e416385eb15fe 0x157c1e486110b66 0x13f456186108793 0x7bc1c78550886f)) (q (w 0xd41764ac38bca 0x7fc44d86730492 0x328e0ff85589797 0x15b410b804f18bd) (w 0x11d405984330752 0x17a41a481b105ae 0x16d427e84450a9a 0xc742f185e50b66)))))) (q (q (q (q (q (w 0x13f430945e58646 0x323c39a45e98b66 0x85c53d8177008a 0x15340d881f103da) (w 0xc743cf8b1f0ada 0x1ebc191879b04be 0x17241a483c50a4e 0x2262022c5e50bd2)) (q (w 0x1a720f8c38f070a 0x73c0e6829b0016 0x172c5598c6d039f 0x179627e85b10b72) (w 0x17a61d383cd163d 0x147a652c72718d9 0xfdc57c4ca78a8a 0x1ddc17d81509953))) (q (q (w 0x1ab41d98ca89957 0x73c28f4ca98852 0x8c45598c6d0a82 0x13f458f856f15f2) (w 0x8e40a88776839f 0x15c42c488ef0476 0x17341f281ce995b 0xd2451a8ca90b62)) (q (w 0x13f41b783630bd2 0x32a638385dc8bd3 0x17a43d184e11142 0x1ecc27e85b10b76) (w 0x32bc4fd87a6995f 0x147c59e852706e6 0x13f46368217039a 0xeda657c0530bd2)))) (q (q (q (w 0xe1c1b989fb0fc2 0x32bc0d8820b1556 0xa4c14b80b50162 0x17a427e80070172) (w 0xc8c10b47e180a6 0x1c3455c4caf8362 0x17a402983b7068e 0x5445f4470d89fa)) (q (w 0x19d408082e917d3 0x8bc1168a911542 0x115414d8caf18da 0x268c21285b10b9a) (w 0x242438683a90692 0x1f84356837106d2 0x7d42f484fd0f3e 0x8b6178827b00a6))) (q (q (w 0x8be1b980070865 0x1c361b8842f0d59 0x1f861a483a9045d 0xda41c984310d59) (w 0x28d438687e10686 0x158c029822d0b72 0x1ab2116c5e909fa 0x2d54657c431076a)) (q (w 0x196632c824a96ab 0xd941b48b551571 0x8b453685e9068a 0x27ec1b94cb189fa) (w 0x27ee00380b50162 0x2b440d88c650aa1 0x27ec3568371126a 0xed421285b10b9a))))) (q (q (q (q (w 0xd2451a85690bd2 0x13f41168a6d1962 0x17d42638caa93f7 0x115445087170be6) (w 0xdcc21085b10b76 0x1384002804700a2 0x268c4fd87a7076e 0x29b42b88cb10692)) (q (w 0x1e8c27e822d0ad2 0x17340e7422d8bd2 0xd1c51a84210b62 0xdcc49381cf89fa) (w 0x8b458f85e9000a 0x1c340e78ab893f7 0x73e11684fd06e2 0x8be27e822f1571))) (q (q (w 0xd1c58f859715f1 0x27ec0e78ad1045e 0x8be11685e909fa 0x10942d885cd1269) (w 0x17a41b98927068e 0x8b42b78b1f0462 0x73a4fdc22f09fa 0x8bc4fd89db009e)) (q (w 0xe0c27e822d0ade 0x8b6244891a839f 0x8c4652422f8eae 0xda45aa8b1f0ade) (w 0x17a427e8343070a 0x246e0e785cb0b92 0x29b458f85451925 0x246c1a487e115a2)))) (q (q (q (w 0x17242f484fd0e1a 0x179248dc1cf0b96 0x31b42a2851f0056 0x73c27e8b1f0462) (w 0xac14b86ac8bcb 0x17924fdc51f1556 0x17241a48a6d078a 0x179627e81cf0b96)) (q (w 0x17cc2fa84c117d1 0x15c411d82390e2e 0x27ec10585691142 0x1e7c65284fd0362) (w 0x1ab446880b5015a 0x150c1b283691212 0x246c2dc85e5070a 0x17a427e85bb0b96))) (q (q (w 0xa3c30845e5839e 0x27ee27e891b8b66 0x17ac34e8bc90fc1 0x2e414d82c70646) (w 0x1f8627e85b10b66 0x27ec3f082950c21 0x1c3405c86ad06d2 0x13f42f285b10b66)) (q (w 0x16c22f2c1cf0bd2 0x15a42b783b50792 0x13f40e785e5041e 0x2cf416485ec8793) (w 0x17241a483850a86 0x31b41078a6d0792 0x73c2f2828f158a 0xc7c35143c989fa))))))) (q (q (q (q (q (q (w 0xd241c285430d47 0x172c14d8ab314da 0x2c00284fd0b92 0x18441e481cf0bca) (w 0xe160e784fd0792 0x29b41a4836516a9 0x179400285e90ade 0x13f41c28a350b72)) (q (w 0x14c4b08b1e8793 0x17a62f283c9041e 0x16041a483890e4d 0x83c58f8c6d0bd2) (w 0x28d42e583c900a6 0x73c2f283850b66 0x14fc1a441cf89fa 0xd0c57c43858b02))) (q (q (w 0x172c1e4c3850aa2 0x31b414785b3146a 0x84c1078b1f1822 0x14940f5800500a6) (w 0x17960e7889909fa 0x85c05c81d50d59 0x172c5ee85b10b66 0x1ab40ea82168bd3)) (q (w 0x16c42d980b90522 0x1c342e683c88e1b 0x8c42b18c6d0bd2 0x226427e852503d6) (w 0x85a1e4c5e5039e 0x91a3f0c1d3063a 0x28c146865f1772 0x196c33882c3057e)))) (q (q (q (w 0x1ea43cb85dd0e22 0x166c3cd821705be 0x7d40dc88990a4e 0x1e743d985bb0546) (w 0x6d42f4870d0fc2 0x13f40e785250bca 0x1e94476822e93f7 0x7543568caf085e)) (q (w 0x10243f0879d13f6 0x1ecc2dd85cd1572 0x14940da85e90e1a 0x2c7c2f281cf09fa) (w 0x114608422f8792 0x175400385430a7a 0xf2422485ad0866 0x7ac1178c6d0416))) (q (q (w 0x13f40e785251132 0x17a639c86ac808b 0x2fc4022470d8172 0x150c2f183490752) (w 0x1c342d98a350baa 0x8341e48b1f0bca 0x14940f5822f18da 0x1160e7889909fa)) (q (w 0x17a400382971821 0x1142dc43c98a4a 0x31b4105820d0792 0x14940f585e5045e) (w 0x1160e7889909fa 0x6d40e9831f0535 0x17961c58550845f 0x73c44c852503d6))))) (q (q (q (q (w 0x172430845e989fa 0x73c44c85430692 0x1c3627e804514da 0x1e7c1e480511959) (w 0x289c3d3870d052a 0x8bc3d284250896 0x268c51a8b110b62 0x17a42a183490b92)) (q (w 0x149444c8589036a 0xe445368569039e 0x8be27e80450ade 0x5421e4c3f718cd) (w 0x754356804700a2 0x23b447787770792 0x1e7c21084250f4e 0xa4415882b30b62))) (q (q (w 0x268c51a85cd051e 0x14fc632838518da 0x226429281eb045e 0x15bc1c88a6d039e) (w 0x13f402285690ae2 0x31b41498a34808f 0x14940f58c65070a 0x1142b481cf1132)) (q (w 0x2e6a0eac04709fa 0xd22117c3450b92 0x8bc55c82938a86 0x73c44c80b90b62) (w 0x11c27e804514da 0x150c5ce404783aa 0x11c2d98a350692 0x1142b48a6d03aa)))) (q (q (q (w 0x11627e81cf1132 0x23da023c2d508f9 0xc6a017c031005e 0x29a2018c319036a) (w 0x1d8205cc4f51156 0x101a0e7c8210912 0x280c0eac345068e 0xace36085f4845f)) (q (w 0xc6623c83870cd1 0xc6e1fb84050e25 0x16c405882d11801 0x28d45e2842108f6) (w 0x17a602287b08793 0x220a360c0d50ead 0x161a386c3430776 0x5e439645498a92))) (q (q (w 0x11e41c385ec8e5b 0xc74192879e8e73 0x22ae0fa856c8fc3 0x1ffa477c4d311c1) (w 0x2f1c40049fb80e6 0x1136249844c9567 0x1f5a513c459144d 0x137c5c447d7801e)) (q (w 0x1c6e271871a89bf 0x299a525c4e91495 0xe245944a6789c2 0x232e27188ca958b) (w 0x1fca20ac4e70829 0x67461d47f389ce 0x1ce624b87389623 0x304a20bc4e1082d)))))) (q (q (q (q (q (w 0x61c5fc4b29830e 0x153e0d8854e96ab 0x1aea2a4c1b10a91 0x141c5d946bb8a12) (w 0x2e5e2848b969713 0x30ba541c4e31505 0x141c4834bb3832e 0x2dce24c8b72920f)) (q (w 0x3e2392c4e90e49 0x294207ac0f5000e 0x9ac47540f989c2 0x2946180888e91d7) (w 0x1d6301861b00e9 0x186e51a85d50b65 0x4fa575c02115d5 0x1d825e3c005000e))) (q (q (w 0x2fa63fd8bdd819e 0x2b3e44c84fd159d 0x14525fcc4f50a25 0xf141db4c0186a6) (w 0x147c59e85509827 0x159c0298216985f 0x29b42c44c3b8ad2 0x14a443b4c678ad2)) (q (w 0x14a44384c9390d2 0x31bc2924ca590ca 0x32ae2de884a98df 0x168a656c3970ab9) (w 0x12243ab4caf8822 0x32ce26d89f69963 0x692014c02901e5 0x32d6004800d001e)))) (q (q (q (w 0x174a65bc00f033d 0x16f443945d38892 0x81610f82049973 0x200265dc5bd1019) (w 0x114c5914ba7974e 0x32fe29485dc997b 0x16c25bbc08d16ed 0x10ac5604cc18856)) (q (w 0x2b361da8acc9987 0x17fe4e785ff13b9 0x15a2662c48909bd 0x1cd211acc67046a) (w 0x2a4c3e14cc784c2 0x12b457085f69993 0x231445086bf0e2e 0x332e1a987a295c3))) (q (q (w 0x1163d880450f59 0x1aec5c484850bb5 0x333e14282c0999b 0xc0c14282b30b49) (w 0x31bc2a581d88567 0xf8a0eccc1106e6 0x276a1f1c8c511ca 0x1d7a637c04f00a6)) (q (w 0xbdc5164cd1864a 0x19ac47d8b5d088e 0xc441358a8899a7 0x1dd42948a898312) (w 0x1cc451688ad0eaa 0x23ec3b8845309b2 0xfc41fb866b07f2 0x1dd2516ccd30eda))))) (q (q (q (w 0x1d7c3b0840904ee 0xc941908479045e 0x100464888790ee6 0x1d5c26083830716) (w 0xd24269875509d2 0x1d9c26889f7099e 0x28b450a876509ca 0xcc447487c2845f)) (q (w 0x11640758c2284ef 0x240e481832c945b 0x404204867705dd 0xcb2177c4bd096e) (w 0x682329c2490ca6 0x1ffa33bc00f0012 0x1e22611c8370386 0x5944658cd3820a))) (q (q (w 0x335e29e8aaa99ab 0x2b02669c11719a5 0xa1440d4a019402 0x384067876699b3) (w 0x1fec0ff880899b7 0x337e062847a99bb 0x54c0a6804300ad 0x43408b87768087)) (w 0x2a7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(20,963879732268687506),(22,381132868086438622483239765877504878977034),(23,16617053857904990317674203731435069449),(24,12685099164),(33,544755279439118145865691332752),(34,1040418382992457758),(35,972895730301067431),(38,129207784038539),(42,8744666513181148037259),(46,1012658830855501803807421095942),(58,1582191371073917348503010435743750),(77,3023211),(92,4243233078744483151910),(93,16616688732438838669006218255830958086),(122,117659959279767),(123,117659959222411),(124,481935743771099215),(132,133604085973038),(163,74962366992199751793229870),(169,711654509138894875),(189,702640708921843736),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,194621209362531),(228,11677712430),(229,10847144907794660253702),(231,1116994968142667834),(234,131955691208848),(236,596756922740528242235104673926),(248,1094503917571219657),(257,13355924648406880313355),(258,2028392006581302911773276692037642),(259,10994736874783114616842),(260,10994736881380184383498),(267,837765199746654346),(268,1053944578930204810),(278,36574286111353832382849049),(279,14831837208),(282,1080993118353236138),(287,94902890714777104454901799),(310,2271877479334687806636249575604240),(313,8486470664938361307336),(314,131953275027600),(315,4464630030376420900896),(316,1080963428250878096),(324,11289668611578937106450),(325,282280554095039643588122443794),(326,11289920815357093109778),(329,1121524415823773900),(333,837769598330101906),(334,1089971177462849682),(335,1089973376486105234),(336,1089973376620322962),(342,15385107008019447037972),(343,12416606363),(345,4280162598437968633911),(357,9187564043226314375342),(365,16644513974),(366,175925014822929),(375,544759813427198308464242081834),(379,1040450275608510671),(387,1414162722278776874),(393,819742003734659211),(396,8597218685024632193230),(397,132501754732559),(416,503637179181652529255754080857739783372866),(429,12027664488512367419398),(430,12027736546106405347334),(431,827042477460491792596377092168),(442,4908912642396202648349303235002568),(443,8486466158039661658246),(450,8892398125847945208020),(457,8707921672962785788108),(463,12175256455500821782538),(464,12175328513094859710474),(465,827043686533885362014251483206),(483,121510196502728),(484,1094498968695120058),(497,423381800648753166),(499,581900130410785320858819879050),(502,16174973135),(517,73148867582310617599099087),(519,2332724719933924086383570313297926),(522,12618090908207934595091),(523,4243215057748501389391),(524,12470404365078758055954),(525,12470512451469814947858),(526,12470512453668838203410),(529,968389932053233811),(538,1089992620221554834),(539,9187577560622870356153),(550,121510733488343),(555,990912328638931103),(560,4464630032027500372023),(563,35063091988392191936053318),(590,1044962122311327951),(594,1058466323519676623),(614,247616118703174372530829410332),(619,121510733349021),(623,12618090910408166268950),(635,194620672491619),(636,194621209395299),(637,10551929453568162258970),(639,15705358563),(640,16242229475),(641,16242262243),(656,1044962122311188519),(668,13282160193960348811304),(669,13282196226605859799080),(675,1121528812863561843),(676,1121528814071316649),(677,1085494518957547689),(679,9150670557278186635437),(682,299615645609533272574960779281),(699,202317723664401),(703,14610325769466728251436),(706,71032730754029767500349595),(707,1085496168627437740),(723,1860050425496617010),(745,134706416476340),(754,136355549880488),(756,1058472916629209118),(765,3539038),(766,14351864145614343323654),(767,508965587939459120),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,175925081931805),(776,9187577560622870315190),(777,9187577558973267247304),(778,3514655),(779,3547451),(780,968389382498762887),(781,1117026313418735794),(783,3481873),(785,3449113),(786,3514649),(787,3547417),(790,3383583),(794,963869287847886934),(795,2351198),(796,14499591230488700059682),(797,14647165183078376472610),(798,3187043),(799,14315123807345938333762),(800,3187015),(801,990912328437547147),(802,3186983),(804,8929210537655790067917),(806,3186987),(809,270242369075757070),(810,990909030171140247),(811,2482270),(812,1508732266602610702),(813,3547439),(814,1103511116020621519),(815,3186995),(817,11326598117525976858630),(818,972895731307503763),(819,14228742344),(820,8486475169637500305608),(821,1736911),(822,279806791038641791436639821838),(824,3547447),(825,3383611),(826,3416379),(827,810742502403670154),(829,2842939),(830,1121529914053157077),(831,80273610948675),(836,19260637216),(837,3547457),(838,3285347),(839,2028448957264014187361744988487686),(840,963850593868234838),(841,14942313105852063088706),(842,15052993570294320398402),(843,3318091),(846,8670987639222433071242),(847,3318099),(849,75264192600716640590979254),(850,120960976576587),(851,986399382491603098),(853,3187027),(854,711649014735487006),(856,3383639),(857,1657386792527921199),(858,118211594469465),(860,279806791112572900514021892156),(861,279807395206457740615961870370),(863,3514715),(864,711616573571579927),(865,1035908187906162790),(866,1089951383434608754),(867,1080944184179867760),(868,702641815480746012),(869,1116972981198831736),(872,4169450606599632339014),(873,2213825487468602064910),(874,10551947470165694996502),(875,1666395090622799925),(878,2271889873848535090615370251567138),(881,1634868794391068720),(882,3416427),(883,3481963),(885,8929264583050610270409),(886,2271899778577775247328590166507564),(887,1053922586415644778),(890,544999334170427496),(891,3022942),(892,1090000867430719627),(894,594281947880402488685769261070),(895,208923651833916),(896,3449203),(898,396364600662482975),(901,3088753),(902,8634058125027780444298),(905,927828394320977935),(906,122408203798455938494070850),(908,1950088878576943126),(909,1558295504352436253),(911,1080993118353596618),(913,1080982672120594589),(914,27506272499040244306853919),(915,1121523315976634537),(916,2170465435547780508135207559380998),(917,1094498968963268755),(918,86441664338046867269173273),(919,229255959773244),(924,1121514518809747640),(925,522480785271013458),(941,80273610948632),(957,19260735520),(958,8929206035155875651785),(972,15089887045795744907298),(986,1085496717980852429),(987,3468343687822224572433),(989,819735405792378934),(991,837749804301860922),(993,1711434386572542012),(995,927821796849270862),(997,990912324880752787),(999,981864992377716826),(1001,1414180314733232157),(1003,98968060395688),(1005,175925820129309),(1006,231455318769768),(1008,12281397278),(1010,15089945614031377539106),(1015,13208413748962376736809),(1016,11437508310083813433366),(1017,10551929453568162258958),(1018,599229175598864247485581377675),(1084,1094495120471548102),(1085,95667176218673),(1086,196819561537603),(1087,196819561537571),(1088,14564360396),(1089,113813011112078),(1090,63144820470472317848695823777978089506),(1091,3383655),(1092,2629919),(1093,11843233051280771596310),(1094,2029358046731506597910),(1095,51681073430560),(1096,2028466290842674116885172300431366),(1097,3449209),(1098,36574175471421784489984025),(1099,175929444007953),(1100,1094503917638443206),(1101,3383599),(1102,13872496542763753201752),(1103,8486484160886587252763),(1104,3383390),(1105,3088695),(1106,66528238878808),(1107,36574286196931022469922886),(1108,3481959),(1109,129758144315435),(1110,9187577558973267239112),(1111,66527433572440),(1112,1040450275608092807),(1113,1058466873409683663),(1114,9150666051479267770566),(1115,14564360395),(1116,3383667),(1117,14228775057),(1118,3547423),(1119,11142297321521979711530),(1120,4169446078257301938190),(1121,175929444130848),(1122,3506270),(1123,2482463),(1124,1080949679992578107),(1125,10551947470165694996494),(1126,977397681265098894),(1127,11142315338119512449038),(1128,1094477525801844870),(1129,21475319856),(1130,265738769448386598),(1131,508939196640346150),(1132,14430052502),(1133,238047958810646),(1134,2629947),(1135,1040449725315334286),(1136,120960977207450),(1137,3481935),(1138,3514703),(1139,3449143),(1140,3121473),(1141,508965587872096273),(1142,119861130018911),(1143,120407261946010),(1144,3383643),(1145,2580767),(1146,3121499),(1147,2028448957264014187371642338213922),(1148,14228775116),(1149,14832853199),(1150,3440734),(1151,119861130412127),(1152,3481903),(1153,270242369075724302),(1154,131957167767754),(1155,2454431560583041301546289728946210),(1156,117661569892447),(1157,3383607),(1158,544999332492312608),(1159,247725470517559318),(1160,270246216762392598),(1161,777500098112323837167787278395),(1162,157783609884694),(1163,3449175),(1164,2810143),(1165,9187577560622870315189),(1166,2547999),(1167,423364756406321166),(1168,1697883450952171534),(1169,3416445),(1170,986407080079573139),(1171,15906537672),(1172,1094504467595583658),(1173,6308724768),(1174,3416411),(1175,1896072624640409638),(1176,2744607),(1177,9187573055923462799573),(1178,71637378225854510466957447),(1179,963865988372881454),(1180,927837191353917486),(1181,990912328639307915),(1182,1044962120432017583),(1183,8929260079443331440723),(1184,51680267993117),(1185,1035930179346415677),(1186,972895730300870791),(1187,128653330300989),(1188,1117012564959494239),(1189,1117005967889727583),(1190,1117010365936238687),(1191,3468204076233776087054),(1192,819750800968704143),(1193,8633787858466026315806),(1194,8929278060856559296542),(1195,232747236229651964539936358414),(1196,121510599155912),(1197,423355959239426062),(1198,3481969),(1199,2629726),(1200,16108069036),(1201,3383659),(1202,11585037195888474431514),(1203,128657491845258),(1204,3039553),(1205,8634062630277010899082),(1206,25568968736),(1207,63777848918048),(1208,63777848688669),(1209,8486484158686758821927),(1210,176479401639996),(1211,3121515),(1212,203966991138920),(1213,35063091961359046413697046),(1214,972895731106570443),(1215,544997684231782488),(1216,544999333834850364),(1217,544999333834850396),(1218,265739867953274906),(1219,1400645325454360590),(1220,1117012568180719711),(1221,2028404384168011861222355525255174),(1222,62129588387888),(1223,1116979576859156510),(1224,3416435),(1225,3088755),(1226,4280162592937524740118),(1227,1666398390298755122),(1228,265738769112760346),(1229,32438411853850),(1230,990912328639144095),(1231,1094493471136465043),(1232,13208332681418425950255),(1233,133605831188693),(1234,3800470670434248212502),(1235,129207784136843),(1236,1058466322848465038),(1237,1693419987928932440),(1238,176479200436272),(1239,544998782736498720),(1240,4243016879569929216026),(1241,13651108582383788974135),(1242,176475307655190),(1243,270246217567698966),(1244,990912328639144083),(1245,11585073225236054728730),(1246,1103514963975757970),(1247,423371354281492522),(1248,11437765008666241982514),(1249,508966135547691040),(1250,2028463815567242959403672777801746),(1251,120411020452000),(1252,1058466323049865370),(1253,131953073455153),(1254,131951059410991),(1255,1711429987989159996),(1256,932356186828955783),(1257,968389382498779286),(1258,8486470663288824971398),(1259,118211393167510),(1260,968387733030002838),(1261,1094495120404332698),(1262,202317723689008),(1263,3449191),(1264,1040449725315760270),(1265,120410282213530),(1266,120960977551507),(1267,229255959904316),(1268,129207314825421),(1269,990910675881787536),(1270,127006881923177),(1271,995413729243398294),(1272,121510464995478),(1273,118211594494102),(1274,120410617782426),(1275,14564384972),(1276,968389382498336903),(1277,7600878243190485016591),(1278,16711885004),(1279,544998782736678962),(1280,8154433776310325674119),(1281,1121529363693240532),(1282,14832853192),(1283,1693419988130127897),(1284,120960775872663),(1285,136903694131305),(1286,226506979508272),(1287,972895731307511958),(1288,1974484),(1289,981897980679020598),(1290,119860592631832),(1291,14497194144),(1292,136353804820640),(1293,14765596832),(1294,1053959974374162527),(1295,963883579619401744),(1296,963883581632667694),(1297,1080981572138434655),(1298,109416789780668749611425866),(1299,14630510679),(1300,1089990964712218714),(1301,13651113095330943262770),(1302,968361341193633816),(1303,1035858154019414040),(1304,136903963304096),(1305,1094495120471548054),(1306,133605831123122),(1307,1094498968963555482),(1308,130306826453197),(1309,120410617389210),(1310,136905573990569),(1311,6715263390866586460175),(1312,6715398548333900587023),(1313,6308495389),(1314,10551929440923711389721),(1315,1094498968359362743),(1316,2842911),(1317,10551893412126692425745),(1318,66528171769944),(1319,423388948615282714),(1320,423370803787333661),(1321,172627285393434),(1322,27649105949),(1323,15503794215),(1324,1099011915513651410),(1325,136903627784342),(1326,8634067138824709456076),(1327,28411786127989469291397134),(1328,21475098653),(1329,120960977617101),(1330,1630365194696540234),(1331,12765628834200219279389),(1332,3473502),(1333,62129588469854),(1334,129207784546474),(1335,86441664356061815668711446),(1336,64987548258139110620332170),(1337,1040449725517127830),(1338,8855495625551522644155),(1339,1657391190910009385),(1340,1099011914909311159),(1341,508963936457326624),(1342,134156727762995),(1343,8855495625552529318092),(1344,423371354281492506),(1345,284753715345052483775252078606),(1346,202317723697169),(1347,1085494518957400233),(1348,62129386528785),(1349,62129386684448),(1350,233653805088816),(1351,3468397745861227175958),(1352,3407966),(1353,3121246),(1354,63778922938460),(1355,226507180834876),(1356,120410080870554),(1357,544999332492304416),(1358,6308626464),(1359,423355959239458838),(1360,423370803921633306),(1361,1058466323251216591),(1362,1121530463809020120),(1363,118211594518726),(1364,176478864769084),(1365,8560329705972183711912),(1366,13208413754460270772294),(1367,9187568552323835429075),(1368,3514711),(1369,963870379439546391),(1370,708168201471382084932696539167),(1371,1121530463808970968),(1372,1117026313418997970),(1373,29058400285),(1374,51680737902614),(1375,423386197420032025),(1376,118761685926023),(1377,131957033476281),(1378,133055538454729),(1379,1121529913046130869),(1380,65894353303314524758671559),(1381,12507189738243388162054),(1382,1058466323049701515),(1383,73450914556265487358607560),(1384,8560329705974331457736),(1385,1040455772629557383),(1386,7302553858654636807934968194465862),(1387,13577348635934797389872),(1388,208923651702844),(1389,9187514494833246453960),(1390,1396163716932059167),(1391,202317723664461),(1392,73448811005867911578877978),(1393,127000640020519),(1394,10551929440373620023313),(1395,34760786543823863863754769),(1396,120960976511003),(1397,118211594018951),(1398,120960977158227),(1399,133605361377485),(1400,4464630029825859649565),(1401,1040449725516931207),(1402,120960709206176),(1403,1094493471136735379),(1404,8966198612941531087050),(1405,1080993118353457354),(1406,1121529913046376658),(1407,136903762043084),(1408,118761685827607),(1409,9187573052624927908041),(1410,7018540732099647383240000716529738),(1411,1058466873409659034),(1412,16617195862012337906097615151594356742),(1413,2028466291749552967052931537059858),(1414,1666466567536140370),(1415,1666456664415027250),(1416,29922832695026112912244742),(1417,12766097270135124099163),(1418,132505916858528),(1419,14020070494803673833564),(1420,8929206035155875692742),(1421,1040450275608289415),(1422,9150679564477508780242),(1423,1094504467595583690),(1424,12322848430735546228806),(1425,75264561576132710451806408),(1426,1058466873409224843),(1427,1058466873409249419),(1428,4243016879569727856662),(1429,916177787583101432530488442964),(1430,1085496717980950733),(1431,1630361895557636173),(1432,13318999609771288756258),(1433,1040450275608510665),(1434,8966104026352293486731),(1435,1058466873409495179),(1436,8670987649120252543115),(1437,1058470172011749515),(1438,127008761258150),(1439,73450951463264434129682638),(1440,1040450275608019079),(1441,968390481809039495),(1442,8929215044004330766538),(1443,1090000317138518221),(1444,1974473),(1445,1094495119531794579),(1446,1974477),(1447,175929444229161),(1448,51681006321696),(1449,8560329705974532849870),(1450,2176963526166969524246),(1451,86441553801713007995387935),(1452,1121529363693281496),(1453,9187568552323835470040),(1454,1810649),(1455,133604757094517),(1456,21475319840),(1457,1094495670428213395),(1458,175925820260384),(1459,14757656497436332810258),(1460,819746952006787218),(1461,28412671562697808095133713),(1462,136905439772873),(1463,127008761233513),(1464,108208048433055081739894822),(1465,1121529362820833482),(1466,134156727894067),(1467,1040445326933483655),(1468,990912328840200339),(1469,4243021385370123370518),(1470,1044962121035858055),(1471,1044962121035997319),(1472,1089990971155439762),(1473,1040450275608486035),(1474,1044962120431968425),(1475,9150666051479267909830),(1476,299615645683329272013247643682),(1477,5903674262249538740366),(1478,8966104026902922125513),(1479,28411786127989469291421710),(1480,1950091627960025114),(1481,238047958712342),(1482,16711885007),(1483,299616854756740847033538379810),(1484,104575551798932480008347677),(1485,74962367014719950362837190),(1486,9150688574425945243852),(1487,116009685147786),(1488,972895730904776839),(1489,1062978718233125003),(1490,6715331001493094449206),(1491,1117010367546597430),(1492,1094503917571096746),(1493,6308716592),(1494,1711427238203187229),(1495,968387732626915470),(1496,968387729405624455),(1497,2089335797133173826439968242941962),(1498,1711429985975631901),(1499,21475270688),(1500,14315123789751940145186),(1501,122407096840658888262115334),(1502,14832697501),(1503,175925820301344),(1504,14905419600110645796898),(1505,986403780672577695),(1506,133605831155925),(1507,837756402579759239),(1508,1094503917571219669),(1509,124825538748690652589318155),(1510,129206375235754),(1511,16712081625),(1512,1044962122311000233),(1513,544998782736490528),(1514,4464621029226359152672),(1515,3468343696068628963350),(1516,73450914551754191149842636),(1517,601707171482019217629267410998),(1518,837701420219359255),(1519,544755278406032920444406988938),(1520,11142342353119804006414),(1521,10551947455322220896270),(1522,238054401302578),(1523,788223404419432497),(1524,837769590141607959),(1525,127008761233447),(1526,13651113095330338922551),(1527,202326045237296),(1528,972895730300936330),(1529,109411771653782901061181479),(1530,1052283189531956009201350492207),(1531,1950085030084952078),(1532,13208386729564038815782),(1533,247724370334842902),(1534,73148055835491134084399250),(1535,98416425255046),(1536,13208337187767973437478),(1537,8966135548799832473746),(1538,2176963519569899757590),(1539,1094498968963571890),(1540,1094498968963571893),(1541,16616688737389691836617105506075492358),(1542,73450582456316567458594962),(1543,508965585724637201),(1544,8523413684433464967302),(1545,119860593516682),(1546,1441184319573041169),(1547,968391031765778567),(1548,175929443950609),(1549,175929444229167),(1550,1630427866859126826),(1551,986406529988247702),(1552,986406526230118547),(1553,8486430115490425069607),(1554,1040455773166624934),(1555,986402131404865678),(1556,517946396431876118),(1557,1040449725651321031),(1558,69823804979453883109982342),(1559,9150666051479267508390),(1560,13651113095330943262802),(1561,129204025663563),(1562,4169211884478937694230),(1563,1950085030084952102),(1564,1396179110363324454),(1565,8707921672960638042284),(1566,1044962121573064870),(1567,837749804301860925),(1568,128107534688406),(1569,270246217567830054),(1570,986406526565662867),(1571,127008760782983),(1572,206716307136616),(1573,1040450275608436886),(1574,1878064273109434418),(1575,1121528813870399654),(1576,1360178899908419626),(1577,3209981193195796766737),(1578,14832754845),(1579,8671005660219421343883),(1580,119860659699728),(1581,238051850977297),(1582,34155622603685908334166030),(1583,129207314784410),(1584,7600896314770914394139),(1585,8855274911783164182555),(1586,1085496717980573866),(1587,1080993118353195178),(1588,51681006338090),(1589,1089992620489990290),(1590,810742502202261534),(1591,1094495120404078731),(1592,1094503917571063974),(1593,1094503917638443174),(1594,995415378779332754),(1595,282281160255261575416230772770),(1596,12322906978081263181894),(1597,73450730012249808406995078),(1598,1089984367642452046),(1599,1089999760805240938),(1600,1089950282781990928),(1601,981903480250957980),(1602,8486321992267675230262),(1603,121510666248348),(1604,119860257620124),(1605,1053929181807484958),(1606,7969961829223346978962),(1607,86863633432593),(1608,1736849),(1609,9150675058121249792105),(1610,13577348635934797389871),(1611,127558852821193),(1612,1121528814205984944),(1613,7490215850328657715346),(1614,486447590205538346),(1615,104576031423286146071388186),(1616,990912328639144093),(1617,13355929156955920621615),(1618,9150639029324163661929),(1619,1121523315976249510),(1620,226507516444776),(1621,1089988765688963158),(1622,13355924648408021327914),(1623,13651113095330339184727),(1624,711635267551420446),(1625,121510599254173),(1626,124806650757288),(1627,6641602578041531351174),(1628,1090003059340124272),(1629,1116992770998689846),(1630,616568195199875894981376540872),(1631,1693419988130340967),(1632,1099011914909573335),(1633,1094495120471548039),(1634,103367622207080622914215958),(1635,5829819707764255350814),(1636,544998783139414076),(1637,7600770183740147687454),(1638,511804786775567017320404041085301027045410),(1639,1396179110363324438),(1640,10670751768),(1641,981870484633411611),(1642,708167594684214036332414230542),(1643,75264524642109965081100456),(1644,8633913959255793655859),(1645,117651435413527),(1646,8633913996085943459883),(1647,118761685925911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x338627084e30f45 0x204a671c1070f01 0x33963b0879f01a2 0x1db2559ccdb1565) (w 0x33a60e18ce7819e 0x231e12488c71195 0x3400780090d85 0x231e03088c699d7)) (q (w 0x21aa61bcc370bf5 0x307a676c80d0386 0xe3c43c4cef8856 0xe2443c438f870e) (w 0xec418c4cf18706 0x16d428c80b10346 0x114c4d18cc310f2 0x276c1c7834912b2))) (q (q (w 0x10ac25d89f519de 0xe3e07082c28633 0x92c12380371815 0x302e082872c92b3) (w 0xcba679c25f0661 0xa0c1624cf58302 0xbac01d820699ef 0xf4c2c4420785d2)) (q (w 0x974030894e87a7 0x20240e1886499f3 0x234a67dc24b119e 0x15cc6514aa99552) (w 0x1db40c087aa99fb 0xa5614a85b499ff 0xf82680c0b108f5 0x7fc4634d0386a6)))) (q (q (q (w 0x341603087a4918f 0x24223ccc30d0f31 0x822683c8ed0816 0x3426123824b006e) (w 0x31de2de85c718ed 0x7410381a70395 0x242c66782851872 0x740e541a78ce6)) (q (w 0x342e55987a4840f 0x1d9a583c12f160d 0x10242d14d0d8302 0x212c6558bec9a1f) (w 0x128421e89c49a23 0xdec5cb858e938b 0x224c55685dd0bc2 0x29a447e895d1152))) (q (q (w 0x1562689c52904d2 0xebc4f24d158dce 0x34660da861a9a2f 0xafa4f3c9e70d05) (w 0x22e41a04d1b8ce2 0xbb4574855c8683 0x1d9a574c67312c6 0x347e3408d1d99ea)) (q (w 0x10943354d218ce6 0x349648488ed1a47 0x212c1428d2105d1 0x329e0e68ca69a43) (w 0x33d22bfc63b0afd 0x349431dc76712be 0x349e3d283030b6a 0x19aa694c3030c75))))) (q (q (q (q (w 0x34a448488ed0cba 0x348442387a51a4e 0x7d43d283031002 0x32762b98c9c9a57) (w 0x60c696c4050e89 0x34be4508681065e 0x21225c8cb910bf5 0x7d41818c9d1a5e)) (q (w 0x1e946928d2f89e6 0x34763458d1c9a63 0x34ac2d98d310b69 0x5f43c34d319026) (w 0x12f426084d312de 0x2c029804f0866 0x16e430d81b50432 0x8664098303146a))) (q (q (w 0x15cc2ac89770be9 0x34bc48483f71092 0x7d4181821909e6 0x34ac69885bb0aa6) (w 0x242210cc8130f4a 0x17d438b88a10cd6 0xc0c50888490ae6 0x204c69582190b92)) (q (w 0x7d46908d310b76 0x1e9440983031002 0x1566484863a8433 0x18ee18187a507ee) (w 0x2eaa68ccd1918cd 0x34945af4d139a26 0xebc2b685711302 0x14a4689890911da)))) (q (q (q (w 0x346427984fd108a 0x2094426863b1092 0x156231dc3030f92 0xc0c69385c90cd6) (w 0x1566423863b0f4a 0x69a31dc6711871 0xec304864b0ca2 0xba4175801d01ae)) (q (w 0x242c33982bf199e 0x1f244128d1f050a 0xea42b6401d8606 0x18ec39041a78b02) (w 0x26042fa82b30a1e 0x212c181884d1956 0x57c17542b39002 0x242c33988a1199e))) (q (q (w 0x57e42582850606 0x28f45b68aa50a99 0x1c5c2fa85bb0bce 0x15c418189fd02be) (w 0x24241d788ec8a9b 0x15c42a682b28c77 0x21142808a6d0ad2 0x1e92159c7a51002)) (q (w 0x1434400884b003a 0x8f42ac88470566 0xace26c8c90803b 0x348c2da454d89e2) (w 0x17d468e87208ab3 0x21242b985590b76 0x34a448488ed07ee 0x303a2acc7a50606)))))) (q (q (q (q (q (w 0x26061fc87450306 0x347a00ec5590039 0x20043d2830302be 0x764098219003a) (w 0x57e2dc8a350865 0x284200ec3270039 0xd1c32442198cfa 0x2acc4da8cf48ab3)) (q (w 0x7413d88010ece 0x763d288130606 0x942324c0dd0bf9 0xc9c00e467d83ea) (w 0x45c25e8840803b 0x191430249b58202 0x284424c84f0947b 0x18de31b8a4a96bf))) (q (q (w 0x24a430885710dfd 0x145c1be853a8dff 0x13e43f74d138a26 0x17f430486050d9a) (w 0xb0c0fe81f7002e 0x226c4858887048e 0x1a04142827d0506 0xc0c4698c431206)) (q (w 0x34b44244d198386 0x284268ec25f04ba 0x7640038c03084a 0x182a0ecc01d09fa) (w 0x70405086cf03fa 0x333c4dd84f705d2 0x212c68882851872 0x23fa688c7c9104a)))) (q (q (q (w 0x21145d583f703b2 0x242c33988b91a22 0x347468c88d30d02 0x154c41288430f92) (w 0x743f58303109a 0x186a0ecc8131002 0x6e413d8c2f0366 0x2aaa68fc24705d2)) (q (w 0x15c40d885910a4e 0x347c0fa892918ce 0x344427e81d91092 0x242c33988b912ba) (w 0x1a0434388451136 0x154c68e88d31a32 0x20043e48843104a 0x204c00e83030fd6))) (q (q (w 0x97469641d9909a 0x70c46b884911aa 0x328a46bc84703fe 0x18143668579036e) (w 0xa1414185fd0c12 0x258c5e582e9060e 0x1a040e081bb0ce6 0x7fc18188d311aa)) (q (w 0x235e42388d71a3a 0x1f24421882503b2 0x204c00e87eb1002 0x14cc1ec835a83b3) (w 0x1a6c27c85130a2e 0x182430586050d9a 0x221c16180170bfa 0xa1413e82831216))))) (q (q (q (q (w 0x240c34081fd03ee 0x2eac46988d51886 0x210c41281c30606 0xf6668e85530f92) (w 0x86c2e585450c69 0x13f40d486110a3e 0xa14141884b0c12 0xd40dc81c10376)) (q (w 0x2354174830705da 0x1f2442188250ca6 0x1a0433983031002 0x13f437f421b91a6) (w 0x13dc2e185a48a67 0x182c30486cf0352 0x333c0e081bb0142 0x212c4dd82851872))) (q (q (w 0x7d40fe81f70a66 0x19cc45c89230436 0x234c34086831216 0x20043e48843104a) (w 0xf6442285530606 0x76446b88011a3a 0x20043e48843104a 0x76409801d0fd6)) (q (w 0x19220ecc1bb057d 0x7fc4df421b81ae 0x14ce06282c087b3 0x16922e1cc551461) (w 0x1b340d484f70b7e 0x1b403386088c6b 0x194e0bb84f08c93 0x7237fc3230039)))) (q (q (q (w 0x309a3e4c7a5064a 0x15bc46ac04d009e 0x240e12f8b5091af 0x1faa4dfc1ff05d1) (w 0x16a25d5c01d0646 0x97c4474bcb89ea 0x344619287a49887 0x1e1c00e8813020a)) (q (w 0x2a44372855c9a33 0x1b846894d1f89ea 0x2422692c60d1a43 0x1f743424d2787ee) (w 0xc0c49547dd8a52 0x14a453d4d299026 0x21141fb884904be 0x2ea446a869c9a57))) (q (q (w 0x24244768d2b09fa 0x7440983250c76 0x34a45d5823d109a 0x741928d2691ab) (w 0x26640b08d109a4f 0x349c424825f0da6 0x7446a884703fe 0x34a45d588130606)) (q (w 0x15a4115854e82c3 0x34745b2422b9876 0x15c42fa87210d16 0x8f440983030456) (w 0xc94476422b8a02 0x97c3ee8b648a9f 0x204c422822b1092 0x21340b08cab1756))))))) (q (q (q (q (q (q (w 0x1f761f288b48457 0x13cc0fa8a1b0ad6 0x1e1c2d182ed031e 0x23fc57884a10946) (w 0x9dc260884111da 0x1a0445c8673109a 0x1a0c49185f50ae2 0x12da250c30316ca)) (q (w 0x341c31d84f31a1e 0x130445c84a1064a 0x97c5b282770d02 0x741158d271092) (w 0x34a45d588130606 0x21340b08cab1096 0x9de6938d288457 0x97c2b989e716c9))) (q (q (w 0x8ac42382771092 0x21345d581611956 0x232a0b0c8130606 0x63c2e1422b80e6) (w 0x346426989b484ef 0x282c2fa44a19026 0x15b42b885910947 0x1a1c0fa892312ba)) (q (w 0x97c5b289990d06 0xfac4fe83f71092 0x242447684a10606 0x34a419287a50c76) (w 0x58440986ff0fd6 0x26044244161803a 0x24243d2884707ee 0x204c0b08d29064a)))) (q (q (q (w 0xa5c3954161803a 0x15ae19289088943 0x238237fc9fd09e1 0x1f22395c18f024e) (w 0x28420b0c1611a1a 0x16f43c947c989b2 0x198e331828c8f27 0x47e3018629023d)) (q (w 0x18a619a833908e1 0x198e0cd80a70cc5 0x1e1246ac2670665 0xd4c4d049818622) (w 0x1a4037811e936b 0x16b42d7861093cf 0x8e41198c989417 0x2bc62a285228467))) (q (q (w 0x1b024fdc9fb0f39 0x3192360c4591566 0x1cc0b34bab841a 0x19da687c0d11a0f) (w 0x1bdc2ca4677801a 0x247e0e1891e8def 0x1b4a688c69906b9 0x1e42369c25d00ca)) (q (w 0x41c42a4d198622 0x19646814d1d8f22 0x9ec54046598386 0x20cc08687849a4f) (w 0x185412088ca9a53 0xc0c4628b511722 0xb941244d2b822e 0x34be29e85ec9a5b))))) (q (q (q (q (w 0x210642080e11005 0x2f8a698c1110d1d 0x230c68c4be38c2a 0xad43eb4d33865e) (w 0x1400381429a6b 0x34e608b87fa9a6f 0x1cca463c25d118d 0x261c1624d3b8602)) (q (w 0x34f61428a80930f 0x103e257840f0959 0x145a256c1c31801 0x15cc41d4c0186a6) (w 0x3c3644d3f9072 0x16a2007c00d0012 0x23da6a0c2850822 0x23de42787cd104e))) (q (q (w 0x12c26a1c7210bed 0x2fe21cec115073a 0x32fc4104d458386 0x1eba6a3c819103a) (w 0x4144b24cc7998e 0x352641087950f66 0x352e40e81ff10d9 0x1cfc3a688c10e9d)) (q (w 0x2044039879e9a9b 0x1e7c46087ae9a9f 0x35461da81aa9183 0x2a7a6a9c0d10ee9) (w 0x31845224d5598c2 0x34fc2fc4c618eca 0x35661d7869c9aaf 0x1cfa6aacbd71aa9)))) (q (q (q (w 0x58c0308747022e 0x35244384d5b82ce 0x357609684b89a93 0x12726afca4d10e5) (w 0x357c43a4d618bca 0xbdc2248b189abf 0xdac23e4d6386d6 0x340048cb69acb)) (q (w 0x361b588cc8013 0x205265bcb1b0d95 0x1bda6b3c781020e 0x32e451546f78a52) (w 0x31fa515c87310da 0x1b543c44c7f8ae6 0x15cc54a4d6994de 0x35b60d0856e9ad7))) (q (q (w 0x30ba6b7c9cf10a9 0x8ec1e94d71833e 0xf4e15d86c08477 0x31e2360c4e51a05) (w 0x138c1ce4c7989c2 0x8160cc8204873b 0x31da376c5090dd9 0x14242bf4c77833a)) (q (w 0x271619c89c48aff 0x33e2681c4e51a1d 0x66c05d4cf98306 0x2f5e2748bd68177) (w 0x18da1f1c4e107c5 0x138464f463789d2 0x2db61c48b6c993f 0x2aa263bc50b18ed)))))) (q (q (q (q (q (w 0x13842074aa98606 0x21d45158866881f 0x2bac0128bfc9457 0x343e118867697fb) (w 0x1eaa6b9c22105d1 0x12243984ccb9996 0x3445374d758ea6 0x35e60e788129aef)) (q (w 0x1cca6bdc4cf1421 0x5ec3ab4d7d82fe 0x1ebc0bc879082f7 0x5ec0bc8d7c9aff) (w 0x18a631488249afb 0x1dba11cc23918cd 0x21426c0c8470912 0x22726c1c78d021a))) (q (q (w 0x2d9a385cad70e16 0x29346494b678006 0x35dc3c84c93915e 0x357a6bbc7710f5e) (w 0x35dc40e4c939926 0x35fc3b84d779092 0x2c061a58b009aff 0x19a26c2c69b06b5)) (q (w 0x33c46444d878842 0x27a44fb86689b13 0x7ac6b04d8b8856 0x12da6b0c49d184a) (w 0x331c4604d8d8856 0x283a460c7130f5a 0x283e1ff8c9113ee 0x1cd2599cb330691)))) (q (q (q (w 0x35f40bd8777030a 0x318663087a282f7 0x35f60a98cd30f4d 0x2492633c1a118cd) (w 0x97c123492581d2 0x364603c8c569b1f 0xdda353c12d0d4d 0x257c16e4d93875e)) (q (w 0x66c0ce85a892bf 0x2f2e2088bca9b2b 0x6940d781a30c35 0x36661d78d6c9b2f) (w 0x366e028804906ed 0x367605a80b70b71 0x2c6a6cfc3a50971 0x368e2a78da1892a))) (q (q (w 0x3684273831d02c1 0x28c40bb8a7a9b4b 0x1e7c5e3825f09a6 0x14f419289370f5e) (w 0x75c1b785230a4e 0x368c18e8da50646 0x36866d0856b1b42 0x184c32e8c0f0f59)) (q (w 0xfdc33583f10f5e 0x1cd40bb855913fa 0x368e2698a310326 0x1eb46d2cd231165) (w 0x9746d1899903fe 0x28c40c9873502ee 0x1e7c5e3893709a6 0x139c0b049998202))))) (q (q (q (q (w 0x368419183251332 0x128c5fa49998ad6 0xcc434186871246 0x128e12f83110ae6) (w 0x1ddc3d687af12aa 0x13d42514bc78f56 0x1e1c42488471096 0x128e5e384e7108a)) (q (w 0x2c8a4ccc31d1331 0x107c1b38bc79422 0x125423d8cc308fa 0x26666d0899901de) (w 0x266418e83251a6d 0x1eb427388469333 0x242451b866a908f 0x34de27684bc97eb))) (q (q (w 0x258c5fa895519f9 0x1ebc12f8b650d02 0x24244e381770f56 0x18ec1fb884709fe) (w 0x139c4e387e11a6e 0x26641f5816113fa 0xc944848323126e 0x34de1d78a9897eb)) (q (w 0x1b8e67e85730dc5 0x1f8412f8d37108e 0x14f427984e70f5e 0x14940b085270a86) (w 0x2fd40eb836f0a46 0x242419189371332 0x278a5fac31d064a 0x107c1b38349078a)))) (q (q (q (w 0x3bc24a847b08fa 0x153c4ccc99917ea 0x1e9c274883293c7 0x33861928bf599c2) (w 0x3bc24a847d06da 0x1d924ccc99913c6 0x2ba434049e3912a 0x5dc44a875695d3)) (q (w 0x2f14335489589ce 0x1b8a44ac895138e 0x1eac294889512aa 0x211c4a6890909fe) (w 0x225627387af04be 0x148c27985270dc5 0x22540eb836f0a4a 0x24244cc87af04be))) (q (q (w 0x139c3f08323126e 0xfdc192884702c2 0x29ea44ac3251212 0xdbc67ec5230a4e) (w 0x13c4280817703ae 0x97c45984a5084a 0xfdc3d788fb0cd6 0x139c3f088951ab2)) (q (w 0x141918161126e 0x119a44ac3251212 0x225222dc45b08be 0x123c2ea445f863a) (w 0x26646618c091982 0x305c335446788be 0x302622f80ef112b 0x2b0423e841f1685)))))))) (q (q (q (q (q (q (q (w 0x2f543d74b4393ee 0x15cc12f870a97ab 0x13a441c883b18fa 0x13a441b470b97aa) (w 0x60c6a64bd58f56 0x283c46089cd0e26 0x1c2e240870b02ee 0x353441c8c0f1021)) (q (w 0x1c4c4e684e90dfa 0x285c0bb8c911182 0x26644a580ef0e16 0x1bf649c8bd5068e) (w 0x1bf2385c1810ec9 0x3bc6048b430646 0x119e27f846708be 0x1bf63d784e91075))) (q (q (w 0x119e192831d08cd 0x23063ab84e90ec9 0x2d0a604c311135d 0x119c22f80ef169a) (w 0x10ac281852488cf 0x119c0eb8af306e2 0x27a45a1446788be 0xea42c24c178856)) (q (w 0x305c2808b4318be 0xc7422f80ef08ce 0xc7414f45858646 0x154456181b305ae) (w 0x148c20f84931422 0x75c5798b1b06e2 0x3bc2338c170b0a 0x117e4cc800708be)))) (q (q (q (w 0x138c3d544678a9e 0x22545fa458590a2 0x117e23380ef08be 0x119e42884e1106d) (w 0x117a44ac00717f9 0x138441d445f864a 0x13843a3499990aa 0x31f42708a289587)) (q (w 0x25a64b489969453 0x19b2579c3f717e9 0xc0c4df466d8606 0x2ff64b88780937f) (w 0x19b260bcd231275 0x305c1bb84c100b2 0x1ebc356825f0762 0x58449b84e70fc2))) (q (q (w 0x117c423831d0646 0x15ac19284ff0942 0x69447d89e486ef 0xebc22f831d1ab2) (w 0x1f82336c3770646 0x5844e684e71552 0x12f42b684c10ae2 0xc746c8804b126e)) (q (w 0x19b404380851b36 0xddc22f8d93075e 0xb442dc404b8ad6 0x134449d43778856) (w 0x117c1bb89d30346 0x68e21585b90942 0xdde35684e90f8d 0x16e40d182d113a9))))) (q (q (q (q (w 0x25ba0d1c42b08be 0x2e72336cbfd0606 0xb342b685b50e72 0x12dc267834905a2) (w 0x11ec0d283b518de 0x13fc4f489f715ee 0x117c025842b0346 0x1ab427187ce8097)) (q (w 0x215427187ae8347 0x1fb4271879a8e73 0x1f3e247866a8f37 0x2a2a554c4210cd5) (w 0x17244a48af78a52 0x16d40bb866b04be 0xc8c16884f10f36 0x2fd42c287cf1552))) (q (q (w 0x12c2a780ed0e72 0x305e4d1866a973b 0xb442da84530cd5 0x3b45fa8b9d1552) (w 0x22b25cec04b0a9e 0x138c40a4d238b92 0x19ac21089d29a6f 0x153c5ce8d5987d6)) (q (w 0x34ec39f454f8096 0x33825cec32f112e 0x1ab2025c04b0a9e 0x1eaa2a7c69109ce) (w 0x1eba348c84509ce 0x30c2356c84909ce 0x229c38384651172 0x25544c7845b113a)))) (q (q (q (w 0x253427385290f62 0x253429486e288b7 0x2ba2232c93704be 0x128c1818b6509a6) (w 0x11944fe89c702ee 0x139c3f0895503fe 0xc8c0b0893704be 0x12c4848559063a)) (q (w 0x211c356869111da 0x23b402585010816 0x4f43fa44659212 0x116c42346e38016) (w 0x275c21189d288b7 0xd2c20486b48847 0x224c5568c310bb6 0x1c5c38e88871172))) (q (q (w 0x30fa35ac52909ea 0x16f435a85f5063a 0x117c37786c70ae6 0x21164be84b68feb) (w 0x1254335897d883e 0x133c1f88b22938f 0x1fd43658495138e 0x117c36286c306ee)) (q (w 0x108a361c4650096 0x11344f246c5874a 0x10b449289d50d8a 0x119422f86c301d2) (w 0x3a41f584228d87 0x1eb2362c46517ea 0x68a3fac85309c6 0x1b0e361845f0d8a)))))) (q (q (q (q (q (w 0x2752362cd9906ed 0x3a421689e914fe 0x12c280845f0d8a 0x1a72362c6c308ca) (w 0x1d1a4e3c31d0646 0xe9c4e34ae989c6 0x2fd40d180e90846 0x140422f86c30d8a)) (q (w 0x19aa0d1c4650096 0x119449d83a7883e 0x1ad458b46c38346 0x1b0e47d86c28d6b) (w 0x27dc362c3ab096d 0x13a441e49c788ea 0x29944aa84f5187f 0x15cc2c786f112c6))) (q (q (w 0x1eb4274883892ab 0x30fe61f87b099c3 0x12dc45c84091861 0x25542c783910de2) (w 0x33842b985290b7a 0x107c3344955987e 0x252c5b68b231a77 0x255637e8bd512aa)) (q (w 0x12c0d18465138e 0x264c44e49c78d86 0x12544a585bd1862 0x10244aa889d8902) (w 0x119422f89c713aa 0x33840258c3f0dfa 0x1ad24c9c6c317aa 0x2db41a446b58b7a)))) (q (q (q (w 0x1ad44a584cf09a2 0x12c61f89930982 0x11945ea86fd19c2 0x140459c46c38d86) (w 0x68c361804b076a 0x140436183b50e3e 0x2fd2361c1a30096 0x264e36184650f9e)) (q (w 0x5dc1fc887b15ed 0x2756249877c938f 0x2fd419189c709e1 0x17740c58c80938f) (w 0x320259cc52915ee 0x14a459c85dd04d6 0x25244c989c69673 0x264e36187390b0a))) (q (q (w 0x271e42b84e30f61 0x25244c984c10d69 0x271c39c858508ca 0x264e36187f50096) (w 0x1b4429382cd0bd9 0x112423d84790696 0x12544568b230ae6 0x16143fa84f51326)) (q (w 0x11945fa89d50e72 0xb3602586c3138e 0x159c1f580550b11 0xb341d9804d134e) (w 0x14040d186c317ea 0x26c2c7404b8096 0x25e4618404d8aae 0x2ba466340558ae6))))) (q (q (q (q (w 0x2de204dc73904c2 0x4dc32141a38266 0x2134272883e859b 0x20dc4f1883e88cb) (w 0x2db420346c389ca 0x12e192804a909b 0x34dc3f048ad87ee 0xc4448647e1863a)) (q (w 0x15ae456856a92f3 0xeae1d5813d0979 0x264e40884e11029 0x2fd450889f71a75) (w 0xff4200856b115a 0x92a025c3250096 0x10b44dc456b84be 0x1e7a456c3ab06ee))) (q (q (w 0x29724eac81109d2 0x13843f646c58d8a 0x2b0c3a147e98fd2 0x1e14270878893c7) (w 0x2ba602385229587 0x1cd25bcc53f06ca 0x12da618c74309d2 0xddc69bca5d076a)) (q (w 0x27dc267841f124a 0xff44848bf50692 0x364622f83f70802 0xed425e804f0ad9) (w 0x27742c98ce10ae2 0x2494343837712ba 0x117c0bb84ef16ca 0xc744ea8bf51212)))) (q (q (q (w 0x1bf4191893904be 0x62c6184d939b22 0x230464885bd1536 0x120424a848f1296) (w 0x30fc4848d9309e2 0x2492460c31d13aa 0x1441e2837713ee 0x230421584bb096e)) (q (w 0x230622f8bf51212 0xd241b2838b15d1 0x230427584d1099e 0x2306025890917ea) (w 0x98466384e70e89 0x139c3cf4ae98d5a 0x364e0b08b65198f 0xbda409ccc71025))) (q (q (w 0xfac33589f7083e 0x5dc67e4cc78096 0x13c43f082d510f6 0x1ce44fb847d0646) (w 0x12c6c8836b198e 0xb5646083eb07f2 0x12f40d285710df1 0x18ec53f859313ca)) (q (w 0x303c343884712ba 0x139c39a8c8f1b26 0xc7443d881302c2 0xb5447686ad0646) (w 0xfac1fc8d9108be 0x23ec63542d59182 0x13ac0258b8305ee 0x1be447d88ec8df3))))))) (q (q (q (q (q (q (w 0xbda16ac2d51182 0x1be633589f70842 0xb5446083eb0096 0x24dc57489dc8fc3) (w 0x149c4b1893d0de2 0x1284279804d0aae 0x153c1c883e50ae6 0x2a8c49d84b7108e)) (q (w 0x1ab433588fb084a 0xfe416a87e111da 0x12c22f8d911182 0x13a43ff404b864a) (w 0x148216ac04b0f3a 0x25b42fa445f8a4e 0x22b41b888b489d3 0x169a290c9090686))) (q (q (w 0x177c4f487070812 0x27fa2abc48113ee 0x252c45b84b70812 0x24242408495091e) (w 0x298c52e45a7987e 0x1bf46078ce08fc3 0x107c6488c311422 0x13c40bb89090fc2)) (q (w 0xb5461f82850b4e 0x11cc5c38bd490f7 0x10244848495113a 0xe2c28e489d8dfa) (w 0x2424290834906ca 0x9c29245219422 0x21344568b4106e2 0x30fc44e89550a42)))) (q (q (q (w 0x3244508850319c2 0x275448487e1083e 0x1c4c5f0452190f6 0x84438889390cb6) (w 0x15b44ea85df03ea 0xa142de86fd1862 0x252c5088c91079a 0x123c4fb85a7116e)) (q (w 0x30fc4848481092a 0xdda292c52105aa 0x169e25d8d37015e 0x284420f8ac108f6) (w 0x169a43dc90907fa 0x2424560847b13d2 0xf3445582ee8b4f 0x2f9446c42ef878a))) (q (q (w 0xbbc4cb83490e06 0x15b2177c5bd050a 0xf141e68c5f05ea 0x70c49085dc8e07) (w 0x2f5438982610a52 0x2e7c18f85231272 0xd245a1838b0706 0x275459b83770e06)) (q (w 0x30fc4a585bd05de 0x102443d86fd05aa 0x107c6488c31085a 0x242429085250b4e) (w 0x27540628ae686ef 0x13c0d082f51682 0xf3462f8b230ada 0xddc4268b6d078a))))) (q (q (q (q (w 0x10b420f8c911862 0x5dc43d86fd0b4e 0x30fc484852509e2 0x234a17ac52105aa) (w 0x27da1bbc28512d2 0x11843ce4521874a 0x3232292c04b09ce 0x1c0e25d847b015e)) (q (w 0x1ec21bbc26b06ed 0x14943d8487b89ce 0x12c00e881309ce 0x202c57b88068a4b) (w 0x13d4026489d8096 0x27dc422404d8ae6 0xbd41d382f507d6 0x32ac2de887a9157))) (q (q (w 0xfc43ee84b690f7 0x1f7617a83f70a06 0xdbc1f286e30a9d 0x1f7421388b50a9f) (w 0xfdc281866b07e2 0x152371c2f51156 0x14a4425804d0d4a 0xbd41fb86ad08b6)) (q (w 0x22ac423894d10f6 0x1a443718524809b 0x136455894d009a 0x2ba429185271515) (w 0x26a40468023126e 0x149459b854f034a 0x1ab41fc84f102ee 0x279433584a507ee)))) (q (q (q (w 0x140417a88ab0c76 0xfdc4a6804d0816 0x1cd2026c8ab05ea 0x7440984e7181e) (w 0x230c49b40558096 0x1bec3458055063e 0xf9428e85270b1e 0x28c40bb83f9096e)) (q (w 0x102e1fb86ad0ae6 0x116e3a284e70e69 0x149c273c26b1515 0x109c4de85258bce) (w 0x116c33586ad0816 0x28c40bb8b9507f2 0x22ac4238503009a 0x204a205c2f507ee))) (q (q (w 0x153e4238177181e 0x4bc18f84a3126d 0xfdc35684bb0a9e 0x5dc5ca83f908b6) (w 0x102c02682f51462 0x26f430944a39156 0xfc420584a3084e 0xbd45ca866b07ee)) (q (w 0x1492205c04d1156 0x28c40bb840b0cba 0xfdc356804d172a 0xfe4455845b0cd6) (w 0x138c401404d85ea 0x1bd217ac04b0f3a 0x35842b985850a52 0x1fd428183f70e72)))))) (q (q (q (q (q (w 0x25242de8bf511da 0x128e026840b938e 0x1e7a292c8970e7d 0x23b22a7c81509c6) (w 0x84078463b93ee 0x11f45c1804b0cbb 0x1a464768bf506d6 0x2fc429185270bb9)) (q (w 0x18ec4768bf506d6 0xecc34889e08d4b 0x168c45c87070d4a 0x358417b84f30812) (w 0x2fd44a489c711da 0x1492348c04d0c76 0x8444ec80c5199e 0x26c3cd85670ad2))) (q (q (w 0x25742c785950ae2 0x1c44387868b0ce2 0x23b427881770bba 0x14a4280863b05ea) (w 0xfe41f586910b0a 0x25244e385bd0946 0x1345fa83f70e72 0x1d1c27187348137)) (q (w 0x30945b4847c8423 0x2fd4025836b1706 0x153a251c8ed092a 0x26940e1879b063e) (w 0x3141a58995050a 0x16ec22489d308f2 0x128c2c2861309ea 0xbd44e387f50a06)))) (q (q (q (w 0x125433583eb16da 0x272a271cbf511da 0x27842b28a8b17ce 0x149c28d80f10042) (w 0x2e0c251847d0bce 0x1254025836b1ac6 0x2fd439c817711da 0x11e41f289048947)) (q (w 0x128c28086130892 0xfdc1fc866b09c6 0x26c24a8b6d09e2 0x1360268bf511da) (w 0x12dc3f085211089 0x10a04dc04d0856 0x4fc14d81b50562 0x12c2da80b505e6))) (q (q (w 0x113c470893b009a 0x19ac277842508a2 0x242402683f907d6 0x316c37440438136) (w 0x28d209fc45b0d5a 0x2994279805505e6 0x12dc1c886ad027e 0x19ac0bb84250976)) (q (w 0xfdc02684f107f2 0x26c42389090086 0x1561e98d0a8087 0x21143f0409b8586) (w 0x169a09fc42b092a 0x10ac45989e913ee 0x2422158c043009a 0x13402182b11b4a))))) (q (q (q (q (w 0x2fd41fc82108087 0x5dc27342118086 0x2524294821109e2 0x108417b85851a46) (w 0xfac33587390c76 0x23b45fa83f707e2 0x1772021c04d0086 0x19c444982c308be)) (q (w 0x2c5c06287210e3a 0x2d241b286fd08fa 0x338416a80430982 0x140438f404d8b7a) (w 0x30fc281804c8423 0x6e4279897a809b 0x10c02685230e3e 0x16f423c840905aa))) (q (q (w 0x1c7c670404d987e 0x1345ea85010d6a 0x11e4062894b0966 0x13ac26088d916da) (w 0xe2c50886fd187e 0x133c26883490706 0x13602188fb0086 0x13440268cf10691)) (q (w 0x25c2026c043099e 0x2422158c5e70b76 0x136021804d11f6 0x13420542d595e6) (w 0x17744518cce87a7 0x140453a85290a9e 0xbdc06283e50b0a 0x19ac22389f108f2)))) (q (q (q (w 0xb5439c83eb09d6 0x23b402185bd07a6 0x271c4a482f517ea 0x236c37d42d5809a) (w 0x14a42db858f04f6 0xbdc2b9858509fe 0x1ce42108453018a 0x13ac1fb866b1ab2)) (q (w 0xbd45fa80430fea 0x13447682d51292 0x102e0e1879a87a7 0x268c55c83c70e3d) (w 0xb14109840a88b7 0x1b642b886710ada 0x2ffc2948aad0da2 0x16141a583e504f6))) (q (q (w 0x13cc27e84790b6a 0x116c2108453018a 0x19ac6ac8a010e72 0xfac27583f707e2) (w 0x10c4a482d507a6 0x13417a8bf511da 0xb5665e86128427 0x111c22982f70c25)) (q (w 0xfdc1f8866b05eb 0x23b45fa8213092a 0x5b4021c043009a 0x1fea109c4bd009b) (w 0xf4e404873d181e 0x5dc65c8d191219 0x2bda205c043031e 0x201c39e845f84d6))))))))) (q (q (q (q (q (q (q (q (w 0x5dc025880b101a 0x25e2251c0430322 0xc9c3f444e39452 0x146e193810889cf) (w 0x3204343826b1519 0x1cc2292c90d065e 0x61c271454f8312 0x2c7423988988b0b)) (q (w 0x2624247848109c6 0x17844d5852708ce 0x61c53086851126 0x138e4c48a150902) (w 0x15cc2d3c4e110a5 0x20e22dbc9991a7e 0x31fc29245a78b4e 0x6440bb8311121a))) (q (q (w 0x102e205863b8086 0x15cc27b8b2b10dd 0x18fc274863d0d56 0x1a4628385d90a52) (w 0x1a962ee8c7f0b1d 0xafa348c82b0d21 0x26b460c46ad84fe 0x1d543c786b584d6)) (q (w 0x12ea368c7910e66 0x15dc64046d982d6 0x5dc29284e90bb2 0x11ea292c0430322) (w 0x2dd236cc0430db2 0x175415686e389fa 0x14a415180bd08ce 0x209c3e685dd1712)))) (q (q (q (w 0x262426384c90bde 0x1f145c48a888bab 0x171c2e289991046 0x1f345c446e99312) (w 0x1ba42708577104e 0x26644c485c50b8e 0xd1c2128a5c8dd3 0x1bf613586c28deb)) (q (w 0x26dc36185bb0dc5 0x354244826b121a 0x1e143b28a1f0622 0x10c0bb818f0322) (w 0x62c39946c389ca 0x5dc53046e3830e 0x1c7619380428e23 0x32e443788eb10ad))) (q (q (w 0x1ce63c985bd1902 0x1e342b985291305 0x25bc1888d190f1e 0x39c4cf47398e72) (w 0x1ce23cdc0430f27 0x6243c88855098e 0x1d523eec7910e9e 0x62c3b8454f8a9e)) (q (w 0x1e6c6cb47f58e9e 0x32044b887328f37 0x10c07384229027 0x21160d68c668847) (w 0x10c02583210039 0x13425d4847944e 0x28dc09c8c0290f7 0x225e021804b084a))))) (q (q (q (q (w 0x10c1b2816f08f9 0x138442b48a38926 0x34a417644e1907a 0x215e18081ff0da6) (w 0x20343fc8ced17f5 0x9ac2ff47f98096 0x346465c85f68bff 0x204e40987529157)) (q (w 0x2c92422c1a51089 0x13943c248ad826e 0x139441e47878f0e 0xc84021484b9096) (w 0x236e18889ce9183 0x243a476c31109d1 0x30ac43c490581aa 0x24362dd896e9213))) (q (q (w 0xba490c1770bce 0xbe07e80ff017a 0x12c40084e50ffd 0x1d9427287669003) (w 0x10c1b689448ecf 0x1dfc4b287fa926f 0x2ca440849399012 0x12c00e84e501aa)) (q (w 0x2526190893d9002 0x1e0440d88db1039 0x24160bb89049297 0x14f428f81e70a91) (w 0x29f451441e799ae 0x264c0c3866d16aa 0x27c450a80c50642 0xd24561844708a6)))) (q (q (q (w 0x284c47f8043177a 0x26241e584c10096 0x119c52b888c8a3f 0x26642aa826103fe) (w 0x31420189e30802 0x12c50988ff11b2 0x147c460899309ce 0x147e4c485a70086)) (q (w 0x163c379892311b5 0x2adc29389990b6e 0x111c2298adb0bce 0x169c5de83491586) (w 0x147c1e584eb0982 0x23a460c454991fe 0x16ec50a85b70be6 0xe2c4cc89e30bce))) (q (q (w 0x147c2a484010806 0x11ea28fc4c109d6 0x155621085499412 0x19cc42b83211325) (w 0x1c743f482dd0d02 0x278c0bb818f1586 0x23fc0218405162a 0x285435a89e28b6f)) (q (w 0x3242379c0430322 0x23fc35a89e315ea 0x147c2db89990de6 0x23b228fca150b4e) (w 0x22c402145a7830e 0x24cc2108ada8b6f 0xb642f646f3892a 0x2adc393853d0b9e)))))) (q (q (q (q (q (w 0x13ac55482f68b9f 0x1fa427f8c168fd3 0x215e22f88648fd3 0x21d23f4c7e90a3d) (w 0x147c1fc83f70fba 0x1ad439c88708fbb 0xfdc37187dd1026 0x2ef439cc51f07f2)) (q (w 0xfdc3f485031ac2 0x8bc28f84c107e2 0x1be61f586f88fd3 0x215e35a885710e1) (w 0x10c4fb8a091ab1 0x147c3f4888d87d6 0x1d1c263873291db 0x63c3ee873910ae))) (q (q (w 0x147c1fc804302ee 0x1f760c588568e73 0xfac39c89f709e1 0x23b42818d610fd2) (w 0x1dc239cc51f07ee 0x1da43b7873111d6 0xfdc021818f0eaa 0x1ce4278851f07f2)) (q (w 0x211c3f4851f0f9e 0x4c409a86c68e73 0x27dc5de84f08263 0xbd209ac3f107d6) (w 0xc9c61642f5892a 0x10c02586f90a06 0x1ce424a851f126e 0x277462d86fa8f9f)))) (q (q (q (w 0xbd42a446fb84d6 0x1f3c30984490086 0x125433583f707e2 0xfa217ac51f0e72) (w 0xbd442343bb8776 0x284420f87e085eb 0x152617a84ed0a3f 0x13bc21586c50f35)) (q (w 0x172362c2f509da 0x244404a80c901a6 0x14e40ef826703ca 0x132c34986950dbe) (w 0x22ac246848b0bba 0x224c30f840b1972 0x1a0c34286871246 0x1e4468c87710e22))) (q (q (w 0x21d43ec882d10be 0x5dc2a4883b1016 0x14340258043031e 0x17627785b70d8a) (w 0x64402e851f0e9d 0x17602182f509da 0x13bc17a8cc30d89 0x100469d8a1083cb)) (q (w 0x132c1a0454989de 0x123424589710d02 0x102c65c871109ea 0x1e443b8887310ce) (w 0x152443a882d10be 0x116417a849f00ba 0x794021818f02ee 0x17428f886c80bb))))) (q (q (q (q (w 0x1f8202ec2f509da 0xbd4678842b140a 0x10045028b1483cb 0x1d3c0c489708683) (w 0x133c2698c910f22 0x49c0a7440b8982 0x1fd44d782fb1a32 0x123c4fb8c91079e)) (q (w 0x32e420584f10902 0x10c1a0887510e6 0x17602e82f503ca 0x207a2a4c38308f1) (w 0x16de3a8886f181e 0x15ec2b984c90d21 0x18ec29287c30a6a 0x5dc17a849f0d4a))) (q (q (w 0x6440c786d10622 0x1d4a292c58b0086 0x16dc29288710df6 0x248c34088b902ee) (w 0x257434288930d06 0x63c36887110d0e 0xc842c580430322 0x149602e84590086)) (q (w 0x1d4443786b50ee5 0xc0c135873e8c77 0x248c4ae85f513ba 0x16f42ef87090e1e) (w 0x1ad43ba46918ae6 0x1b1634887530d4b 0x25c435a85bd10e1 0x1b8c368863b1026)))) (q (q (q (w 0x133c2698c91045e 0x1742c582f50982 0x120427846d183ca 0xddc40d46918d22) (w 0x1a4402588090e9a 0xee61e283b886ef 0x303a348c8e105e9 0x20843ca86df8312)) (q (w 0x49c1bb88710ea6 0x324431d86910272 0x1b443f08409083e 0x79429282f50086) (w 0x27dc4be405d80ba 0x23ec1f883eb0692 0x17602e82f503cb 0xdde5028cf116d9))) (q (q (w 0xf1420385cf0691 0x2b6c23d816b0972 0x13c40c881e50096 0x5ae021849506ee) (w 0x13c20f2cc290e7d 0x107c1a483c50426 0x4fc2818b6d02d6 0x17424a82f506ee)) (q (w 0x4fe18885fe80bb 0x28446488a23143e 0x130402e8787143a 0x23e417a84d3099e) (w 0x5ae1e582f5099e 0x1d9a109c4611021 0x13c40c787871292 0x1bd442587e1088a))))))) (q (q (q (q (q (q (w 0x5ac17a80431422 0x1ad450f440780ba 0x12e602181910ece 0x1bd464886df143d) (w 0x200417a84611096 0x1394408805d143a 0x4e4093801d0f0e 0x10c02584b90d22)) (q (w 0x119450e816b05ea 0x101e02e84071446 0xfc402181ff0a35 0x157427988968973) (w 0x12e417686790dce 0x49c40e87910616 0x12ec1c881010272 0x68c4368425096e))) (q (q (w 0x5ac1f583f10692 0x101c1fb804305ea 0x146e190881c8273 0x10c09c887308c2) (w 0x202c43a805d1092 0x4e620383f70096 0x18ec36284611035 0x7409c840707f2)) (q (w 0x1bea292c04b00ba 0x17fe39887550312 0x1b8c39f84b91335 0x40409385ff0d6a) (w 0x10c1fc84250976 0x12e61f883eb0692 0x1bbc29381b916f9 0x62c0d18a7b18a6)))) (q (q (q (w 0x1dbc335826b0fba 0xfe425c874d1036 0x10c20382cd0272 0x17400e816b05ea) (w 0x1ad43af416b8096 0x12c0b588090e7a 0x5ae09c840707f2 0x14940e784610c75)) (q (w 0x7409c840707f2 0x20220d1c04b00ba 0x68c31d8ba70d8a 0x101c1fc805d0096) (w 0x4e20b5c16b0272 0x5ac3a988710d4a 0x10c190840707f2 0x21cc06a8b7a8273))) (q (q (w 0x202c3b8881d1a32 0x10c0c781770096 0x68e2ff876e82d7 0x9ac37d8cd91209) (w 0x740d180d503ca 0x63c0bb804b00ba 0x12c2db83d30086 0x17400e816b02ee)) (q (w 0x281437a416b8096 0xbd42008a110347 0x324426786f483cb 0x79451186b5143e) (w 0x79602e8a1d05ea 0x5dc09384d30d21 0x212c49e8b7b0f0a 0x204406a830303ca))))) (q (q (q (q (w 0xbd402188010ece 0x12c02e801d09ca 0x19ac212887a80bb 0x28c20f2c2f509da) (w 0xbd40f283d391f6 0xfdc0b541e58272 0x5ae02e81e507f2 0x5ac09c83d305e9)) (q (w 0x176021832100ba 0x28a409cca590cd1 0x1b8c22384530cda 0x10042028a11177a) (w 0x23fc27584c100ba 0x111c229813882d7 0x13b402e8c8909ba 0x4e647f83cb09d6))) (q (q (w 0x7960c5845f08cd 0xe2c1c189e31132 0x17409c8bbd0806 0x2b0c15989e285eb) (w 0x28a44b781870316 0xc0c0b5899905ea 0x5ae4c489930982 0x1b8c00e88990df9)) (q (w 0xe2c1c18a23143e 0x28145088c9119e2 0x133c117805d0096 0x32e420542b389a6) (w 0xbd62678a1110ea 0x6e45fd82470fc5 0x83c33b827503e6 0x7d40d082b90e3a)))) (q (q (q (w 0x3ac2b682a10186 0x2364259842d018a 0x13ac021804b08f2 0xe0c1c58a1100ba) (w 0x32443718a05071a 0x30e11784d3099e 0x7ce3c3893d1095 0x226c4ae8bef0185)) (q (w 0x204c340868704d6 0x324417a86e3173a 0x12c16d822f0982 0x133c2e884d30062) (w 0x5ac26982b303e6 0x13941094031845e 0x200400e84651096 0x62c48640c38096))) (q (q (w 0xe2c18189e30bce 0x130409c8bbd0806 0x314594413989d6 0xd24561844713e2) (w 0x4e42708ac5177a 0x12c47f8a131326 0xe2c15841398796 0x28146488a1f030a)) (q (w 0x133c26983770f0e 0x13ac11780310272 0x1ba433640318982 0x266413585930baa) (w 0x264c181805d1422 0x257434288930d06 0x2b0c0c38a610d0e 0x1554021819113c6)))))) (q (q (q (q (q (w 0x4e647f804309de 0x13c458a84e31331 0x2b0c47f805d0272 0x278c58f81e48273) (w 0x27dc45b8c91079a 0x13c447f805d091e 0x4e40c78b151332 0x4e64c488ff0086)) (q (w 0x132c45c89c5132d 0x1a04064848d0a12 0x2ca42c285a70cda 0x289c561818714c2) (w 0x284c27082851452 0x278a0b5c9930096 0x123c4d78c910316 0x63c27888ff0902))) (q (q (w 0x2624021830302d6 0xc450a813909c2 0x9f415641399326 0x13f439340bd817a) (w 0x2f447b852b08ce 0x13242e582d903b6 0x17b42f384c70bde 0x149c5da857d1242)) (q (w 0x174544826b0b26 0x63c56188ff092a 0x248c021819113c6 0xcbc343895d0d06) (w 0x284c50a830302ee 0x1bcc50840bd8096 0x23fc05e89990802 0x13dc0e184e6817b)))) (q (q (q (w 0x182c20486cf0b52 0x42c0cb882708f6 0x1f4c06280c901a6 0xa145bd89b11872) (w 0x19cc45c80bd09c2 0xcbc56186811216 0x13c40bb818f0606 0x284c4c98139092a)) (q (w 0x10c0258a1511fe 0x2f6018805d0aa6 0xed44fb8cc30f35 0x34e02e8d8d0752) (w 0x1b0c2128a111445 0x1194400805d1226 0xc9c510410b8606 0x28642788bd91846))) (q (q (w 0x174021804b0216 0x1a042dd867309ca 0x61c5308c051536 0x1194244880101aa) (w 0x4e639580428217 0x204409c810b0f0d 0x2f4069801d09ca 0x34c3b3804b0062)) (q (w 0x21ca069c0bd0062 0x2844025880b05de 0x317c1a4410b80ba 0x107c02e88a3009a) (w 0x2ce41778868809b 0x224c02181910216 0x5dc181832f0d0a 0x1b64026841f0812))))) (q (q (q (q (w 0x16a2085c05d09de 0x2a241428c390a1e 0x1d4c43b879510ea 0x134251810b10d6) (w 0x1b64204841f1422 0x34c0618031017a 0x13bc0218191031e 0xcbc34088b91216)) (q (w 0x25a085c1770606 0xb0c131822901f6 0x13dc59c850f0dda 0x177431e86ab1656) (w 0x224c30f83c30c7e 0x122c246890b1172 0x1a143438bfd09d2 0x29842de89af0d02))) (q (q (w 0x1cfc3c0881f0622 0x20843fd8817101e 0x127c02e85530216 0x34c0618459017a) (w 0x6440c781770096 0x302440f40978086 0x7d44cd88210f02 0x32441e6856d0dc6)) (q (w 0x120424789f7116e 0x23842788101024e 0x2f402e8043012e 0x25e06980c30062) (w 0x22e40808aed132d 0xcbc3aa8681130a 0x155c2788177031e 0x16f402e80430606)))) (q (q (q (w 0x12c3af82850eea 0x25c3b387610ee6 0x25e01880bd01a6 0x10ac24a86d909e1) (w 0x1a541bf802e8187 0x15f4490860d0992 0x164c5da852703be 0x1a0c491826b1512)) (q (w 0x1a1c4ae86850c46 0x34e277818714c2 0x288c508842508ad 0x1e1c0c88a1f01a6) (w 0x34e02180c30272 0x287c01681fb005d 0x32441de899b017e 0x12644fe810101fa))) (q (q (w 0x34c27888e10902 0x3014342827d0c46 0x3540c38a6116aa 0x1f1441188351002) (w 0x4e43c3830b09ca 0x139440887670186 0xc402580c3003a 0x2f1a016c097017a)) (q (w 0x2db436c804d083e 0x7ca017c49509e2 0x2d1c4fe84f1031e 0x1d9c02e8043005e) (w 0x2f404b802d005e 0xb602183210062 0x1fe413d890f1139 0x114c06286e30b6a)))))))) (q (q (q (q (q (q (w 0x19ac6ac81351552 0x13b4117871d1396 0xb437c83f907ee 0x19aa017c02d111a) (w 0xfdc37c802f1a46 0x2a8a017c02d07e2 0x74513866b084a 0xb402e804b005e)) (q (w 0x159c1078960805f 0xf94280869d0ade 0x1c740b7847d06d6 0x13bc1fb805d0086) (w 0x289c00e802f005a 0xecc10840318096 0x24dc223884505ee 0x19ac4fb842309e2))) (q (q (w 0xc41fb83eb00ba 0x289c00e802f005a 0xdbc4d440318096 0xb344f288450116) (w 0xebc53f8501140a 0x174021802f0062 0xb41f883f707d6 0xf342b3402d9182)) (q (w 0xc6371854e805f 0x10e3b081870f01 0x214a025c02d1539 0x6243aa404d9ade) (w 0x17612e804b0dc6 0x1eb204bc02d1255 0x2f63d387a301f2 0x1cfc13580cf16d5)))) (q (q (q (w 0xb40bb81930ec2 0x2194039891e817f 0x30e01687ad1012 0x1e22069c303012d) (w 0x1e3a07dc7a702fa 0x6043aa410b82fa 0x327c17289ce826b 0x1b9c35f87170ab6)) (q (w 0x15cc53488c51142 0xc0c0264139805a 0x252c47a8a66809b 0x2b820b5c81b0f02) (w 0x13720b7c02d1a4e 0x2cfc27e83d11346 0x34a4185816e83bf 0x130441987c90f0a))) (q (q (w 0x1b9460e8c0283cb 0x7fc07c8a910812 0x7ce01682df072e 0x1e3c0fdc10d02dd) (w 0xc9419381c903e6 0x7ce18184c1005a 0x624107c4050e8d 0x1e242fd868b14c2)) (q (w 0x7943c9802d03e6 0x13b464141e58f92 0x321c0ef8669088e 0x5ba0f2c1e50f92) (w 0x794260830302a6 0x8463458b6083e7 0x1e9c3c4817d01a5 0x222a0f2c1e503e6))))) (q (q (q (q (w 0x7ce0168cf5019e 0x792109c30302dd 0xb45a841e58f92 0x70c32b824c8453) (w 0xc0c6ab422f805a 0x4e61cb813884eb 0x1d32150c7910f1e 0x1fd4469813904d6)) (q (w 0x324401685fb0d16 0x43415084d901a6 0x2a4449182750426 0x43601684c103ca) (w 0x1cc209cc02d0d71 0xab60c182138302 0xac65de83791109 0x13040868a930099))) (q (q (w 0x7ea086c02d03ca 0xac43c241fb8616 0x2a440fd868b1246 0x208c41a84c10bf6) (w 0x20fc01683030f8a 0xf0458242b19076 0x171446982250dda 0x2ef42fc85f706f2)) (q (w 0x154c41687910606 0x13040fd810d0562 0x248c49685fb0d16 0x79446288e51522) (w 0x71c5884225805a 0xc9428885150efe 0x54c2be85c7069e 0x2214294811b0232)))) (q (q (q (w 0x1e340b785f90bee 0x1de43c18303169e 0x43415881df0f16 0x17ec34584c103f6) (w 0x23f44ef8a911246 0x466016822503ca 0x1f445de83790d75 0x13e4556411b9052)) (q (w 0x2214306834f0d9e 0x46c294887f10fa 0x15f428484c1169e 0x15c42e385c5167e) (w 0x166c26085f90bee 0x248c2fd868b0aa6 0xb447e89df1522 0x2c745898af88237))) (q (q (w 0xc0c08d416f805a 0x8940f2810d0562 0x9ac46941198232 0x1e545de84030ea6) (w 0x7ec345811910ea 0xb40f284c10bf6 0x46e0df82c28233 0x214434b834f0745)) (q (w 0x15f42e38b3f0352 0x17e42fb833f0ae2 0x248c4728b4f110a 0x17ec54888c50d16) (w 0x213c41385530982 0xb418188330f9a 0x1da2112c85910aa 0x89408642b19816)))))) (q (q (q (q (w 0x179a086c11903ca 0x46626c84db0526 0xa8418185f70b76 0x2a440fd892304ea) (w 0xb408681e50982 0x2c0c5de81de844b 0x2b62112c10d044a 0x130464386130606)) (q (w 0x16ec1c585e684eb 0xb454889230bee 0x130413a8bbd0606 0x9d60168a911246) (w 0x248c2fb85bb0c25 0x89413a42939522 0x1472112c1e5021a 0x2ccc2a183650b56))) (q (q (w 0x136c08cc119177a 0x179c28c85b084eb 0xace64587ae8543 0xc8c3d382b11005) (w 0x2d9412f81c9064e 0x11e2158c02d02ee 0x111c22982b98542 0x1a2c45e82b0859b)) (q (w 0x77c641804d0e42 0x9d442a84c10f12 0x89408681e5059a 0x13046438292809b) (w 0x434026830303ca 0x25d4469404d805a 0x1d1c2f3826b0b76 0x13645de8c910716)))) (q (q (q (w 0x215408684c1009a 0x13ac112830303ca 0x4360be8134809b 0x1d0a09ac39714c9) (w 0x22820f2c7a30306 0x97c1964225805a 0x11f40138c1084eb 0x13f4149c365167a)) (q (w 0xb6e016888e8563 0x1cfa172c3cb09b9 0xc9c19081c900ba 0xb44202802d01e2) (w 0x28042da89ef0162 0xb941a3844708a6 0x1762758c87009a 0x2ae4168c4f30269))) (q (q (w 0x4e438b840912c6 0x1e0440e83111296 0x12a177c8111036 0x25c68c82f584be) (w 0x134177831f0212 0xcfe02e8c870982 0xd3e3ab81870eed 0xd3a1bbc10d0642)) (q (w 0xddc19f410d821a 0x1304026805d05de 0x1b942dd8a2485df 0xe5c5488d6b01f2) (w 0x67f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600871),(6,8523373161384681005198),(7,810742502202245148),(8,657604719695413264),(14,117660227911766),(20,963879732268687506),(22,95),(23,129207784546506),(24,10470162465),(33,102265050841121),(34,1040418382992457758),(35,972895730301067431),(37,393248),(38,8966113035201688485947),(42,963870386419064855),(46,73451135867647629213679772),(58,1582191371073917348503010435743750),(75,491552),(77,11437945196086341066790),(92,4243233078744483151910),(93,2028404386284037923462673126735878),(94,70730204155700334916419614),(95,460562359671187540424050270239),(97,579425458335512279681155334191),(105,483360),(122,117659959279767),(123,117659959222411),(124,481935743771099215),(125,981871590655082529),(132,133604085973038),(133,1053928081825472543),(134,10604478497),(140,5050921699991979146897612246450333),(141,1396172513025007638),(143,1825580289944514897476308764278790),(152,8855279415932480438384),(154,13355951674954057736271),(156,34156102421726247030218812),(159,508965587939205137),(163,74962366992199751793229870),(169,711654509138894875),(175,8966135553199758000274),(176,14362820694),(181,4868357717035592870328445901946911),(183,57494141456990720430236648346235928667),(189,86871888756769),(207,91819019944070),(208,94018043199622),(209,8966171582546465898696),(210,124804368777350),(211,1085496717511073962),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,194621209362531),(228,11677712430),(229,10847144907794660253702),(231,1116994968142667834),(234,131955691208848),(236,1396146124410445865),(239,73450914551756390441533596),(242,927828394321231905),(243,75264524655623515695136942),(248,1094503917571219657),(249,2213857004418918203417),(253,1094425293093298205),(257,13355924648406880313355),(258,247606446115881703097323814922),(259,10847144907794660253719),(260,10994736881380184383498),(263,132505781616656),(264,29058621472),(265,79167052046352),(267,837765199746654346),(268,136905507086567),(269,117570471175457090184601610),(274,413),(276,3959816224),(277,86441553765684210439553055),(278,36574286111353832382849049),(279,463901001343385614),(281,1121528813870096557),(282,1080993118353236138),(284,8855504637700055998634),(285,16108069005),(287,94902890714777104454901799),(310,2271877479334687806636249575604240),(313,8486470664938361307336),(314,175929444237359),(315,136903090495645),(316,1080963428250878096),(324,11289668611578937106450),(325,282280554095039643588122443794),(326,11289920815357093109778),(329,69823804983961882058997934),(330,1099011913835569335),(333,837769598330101906),(334,1089971177462849682),(335,1089973376486105234),(336,75264635376620353927921863),(342,9663946783),(343,12416606363),(344,601709892007965830849303593134),(345,1080992564033462302),(348,75264635376620353927962834),(357,9187564043226314375342),(358,75264598429083513422274773),(360,13356465088610716835919),(362,75264561576132710787383496),(365,4026925088),(366,175925014822929),(370,121510666338460),(375,41210997074288818996771521584753246299),(378,7583686688),(379,1040450275608510671),(387,1414162722278776874),(393,819742003734659211),(396,1094502817254269082),(397,132501754732559),(415,73446412987686224071974991),(416,132505849749664),(429,12027664488512367419398),(430,12027736546106405347334),(431,827042477460491792596377092168),(442,4908912642396202648349303235002568),(450,8892398125847945208020),(455,1396163716931960863),(457,8707921672962785788108),(462,12765628834200420605963),(463,12175256455500821782538),(464,12175328513094859710474),(467,120410953375951),(469,990912328303599755),(476,128656686538890),(477,70730204160229230425260170),(483,121510196502728),(484,1094498968695120058),(489,136903896195232),(492,3948026603128125538351),(497,409871001766641678),(499,581900130410785320858819879050),(502,16174973135),(519,57491443542417847953778846112267059206),(522,12618090908207934595091),(523,4243215057748501389391),(524,12470404365078758055954),(525,12470512451469814947858),(526,12470512453668838203410),(538,1089992620221554834),(539,9187577560622870356153),(550,121510733488343),(557,74962367014719950027464904),(590,1044962122311327951),(592,1094498968963309715),(594,1058466323519676623),(598,108202698242195238399959087),(614,247616118703174372530829410332),(619,121510733349021),(623,12618090910408166268950),(628,63778922659872),(635,194620672491619),(636,194621209395299),(637,10551929453568162258970),(639,15705358563),(640,16242229475),(641,16242262243),(653,131952066560058),(655,8892384606801786233038),(656,986407629835854027),(665,170434436194354),(668,13282160193960348811304),(669,13282196226605859799080),(675,1121528812863561843),(676,118761685926089),(677,1085494518957547689),(678,118757994504337),(684,1089991520709894349),(693,1360149213027287054),(699,202317723664401),(703,277331515939561726010775109666),(707,1085496168627437740),(737,136903090503837),(743,75264524642109967363121334),(745,134706416476340),(754,136355549880488),(756,1058472916629209118),(765,3539038),(766,14351864145614343323654),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,175925081931805),(776,9187577560622870315190),(777,9187577558973267247304),(778,3514655),(779,3547451),(780,968389382498762887),(781,1117026313418735794),(786,3514649),(787,3547417),(788,1540348726613663766),(790,3383583),(794,549957784193497929607120731413282958934050),(795,355801964828901393),(796,14499591230488700059682),(798,3187043),(799,14315123807345938333762),(800,3187015),(801,990912328437547147),(802,3186983),(804,122406174417886809864421391),(806,3186987),(809,14765719585),(810,990909030171140247),(812,255044061059638563850640809998),(813,3547439),(814,819742003734659215),(815,3186995),(817,282270278373146871828672757766),(818,972895731307503763),(819,14228742344),(820,8486475169637500305608),(821,1736911),(824,3547447),(825,3383611),(826,3416379),(827,98967590625448),(829,2842939),(830,792729752825872427),(831,80273610948675),(836,19260637216),(837,3547457),(838,3285347),(839,2028448957264014187361744988487686),(841,14942313105852063088706),(842,15052993570294320398402),(846,8670987639222433071242),(847,3318099),(849,75264192600716640590979254),(851,986399382491603083),(853,3187027),(854,1396179110094872614),(856,3383639),(857,1657386792527921199),(863,3514715),(864,1504258906229694478),(867,1080944184179867760),(868,702641815480746012),(869,1116972981198831736),(873,2914855805465093472273),(874,10551947470165694996502),(875,1666395090622799925),(878,2271889873848535090615370251567138),(882,3416427),(883,3481963),(885,8929264583050610270409),(886,277331515939597768003812868140),(890,8966171583096624423118),(891,544997684231782448),(895,136903963279520),(896,3449203),(897,66499000725604620498813086),(898,396364600662482975),(901,113254932422687),(902,8634058125027780444298),(905,927828394320977935),(906,122408203798455938494070850),(908,1950088878576943126),(909,1558295504352436253),(911,1080993118353596618),(913,1080982672120594589),(914,27506272499040244306853919),(915,1121523315976634537),(916,2170465435547780508135207559380998),(918,86441664338046867269173273),(919,229255959773244),(925,522480785271013458),(941,80273610948632),(957,19260735520),(958,8929206035155875651785),(972,1842027227269890082),(986,1085496717980852429),(987,3468343687822224572433),(989,819735405792378934),(991,837749804301860922),(993,1711434386572542012),(995,927821796849270862),(996,16175046813),(997,990912324880752787),(1001,1414180314733232157),(1003,98968060395688),(1005,175925820129309),(1010,15089945614031377539106),(1015,13208413748962376736809),(1016,11437508310083813433366),(1017,10551929453568162258958),(1056,8043744286519219970071),(1058,1080993112984207494),(1062,9187568551772401795216),(1084,1094495120471548102),(1086,196819561537603),(1087,196819561537571),(1088,14564360396),(1089,113813011112078),(1090,63144820470472317848695823777978089506),(1091,3383655),(1092,2629919),(1096,2028466290842674116885172300431366),(1097,3449209),(1098,8929206034601757237383),(1100,1094503917638443206),(1103,8486484160886587252763),(1104,3383390),(1106,66528238878808),(1107,36574286196931022469922886),(1108,3481959),(1110,1058466873409265803),(1111,66527433572440),(1112,1040450275608092807),(1113,1058466873409683663),(1114,9150666051479267770566),(1115,14564360395),(1117,14228775057),(1118,3547423),(1119,11142297321521979711530),(1121,175929444130848),(1122,3506270),(1123,32342123247850964247633937),(1124,1080949679992578107),(1125,10551947470165694996494),(1126,977397681265098894),(1127,11142315338119512449038),(1128,1094477525801844870),(1129,21475319856),(1130,175924612169745),(1131,8670987648569691422859),(1132,14430052502),(1133,1711429987989159965),(1134,2629947),(1135,1040449725315334286),(1137,3481935),(1138,3514703),(1139,3449143),(1140,3121473),(1143,120407261946010),(1144,3383643),(1145,2580767),(1148,14228775116),(1149,14832853199),(1150,3440734),(1152,3481903),(1153,508958438899179552),(1155,2454431560583041301546289728946210),(1156,73450766923757856256327884),(1157,3383607),(1161,777500098112323837167787278395),(1162,157783609884694),(1163,3449175),(1164,2810143),(1165,9187577560622870315189),(1166,2547999),(1167,3800452647788931833870),(1169,3416445),(1170,986407080079843475),(1171,15906537672),(1172,1094504467595583658),(1174,3416411),(1175,1896072624640409638),(1176,2744607),(1178,71637378225854510466957447),(1180,777497073694674804761036185626),(1181,990912328639307915),(1183,8929260079443331440723),(1184,51680267993117),(1185,1035930179346415677),(1186,972895730300870791),(1187,128653330300989),(1191,3468204076233776087054),(1192,819750800968704143),(1193,8633787858466026315806),(1195,232747236229651964539936358414),(1196,3367548648892260790728930442054176270729756678),(1197,423355959239426062),(1198,3481969),(1199,51680200884241),(1203,128657491845258),(1205,8634062630277010899082),(1207,63777848918048),(1209,8486484158686758821927),(1211,3121515),(1215,544997684231782488),(1216,113260167282749),(1219,16624574905800796888285198),(1221,2028404384168011861222355525255174),(1222,62129588387888),(1223,1116979576859156510),(1224,3416435),(1227,1666398390298755122),(1230,990912328639144095),(1232,13208332681418425950255),(1233,133605831188693),(1235,129207784136843),(1236,1058466322848465038),(1237,1693419987928932440),(1241,13651108582383788974135),(1242,108202661326189092844003375),(1244,990912328639144083),(1245,11585073225236054728730),(1247,1414189110826254383),(1248,11437765008666241982514),(1249,508966135547691040),(1252,1058466323049865370),(1253,131953073455153),(1254,131951059410991),(1255,1711429987989159996),(1256,932356186828955783),(1259,118211393167510),(1261,1094495120404332698),(1262,202317723689008),(1263,3449191),(1264,1040449725315760270),(1266,120960977551507),(1267,14955417426364607916704153666395979791),(1268,129207314825421),(1269,990910675881787536),(1270,127006881923177),(1271,995413729243398294),(1273,118211594494102),(1274,120410617782426),(1275,14564384972),(1276,968389382498336903),(1277,7600878300365559554063),(1278,16711885004),(1281,1121529363693240532),(1282,14832853192),(1283,1693419988130127897),(1284,120960775872663),(1285,9187573052623585460403),(1286,226506979508272),(1287,118208238633105),(1288,1974484),(1291,14497194144),(1293,14765596832),(1301,916150591401302634678472015922),(1302,968361341193633816),(1303,1035858154019414040),(1305,1094495120471548054),(1306,133605831123122),(1307,1094498968963555482),(1308,130306826453197),(1309,120410617389210),(1310,10884029392041627942946),(1311,6715263390866586460175),(1312,6715398548333900587023),(1313,6308495389),(1314,10551929440923711389721),(1315,1094498968359362743),(1316,2842911),(1317,10551893412126692425745),(1318,66528171769944),(1319,423388948615282714),(1320,423370803787333661),(1321,172627285393434),(1322,27649105949),(1324,1099011915513651410),(1325,136903627784342),(1327,28411786127989469291397134),(1328,21475098653),(1330,1630365194696540234),(1331,12765628834200219279389),(1332,3473502),(1333,62129588469854),(1334,129207784546474),(1335,86441664356061815668711446),(1336,64987548258139110620332170),(1337,1040449725517127830),(1339,1657391190910009385),(1340,1099011914909311159),(1343,8855495625552529318092),(1344,423371354281492506),(1345,284753715345052483775252078606),(1346,202317723697169),(1347,1085494518957400233),(1351,3468397745861227175958),(1352,3407966),(1354,63778922938460),(1355,226507180834876),(1356,120410080870554),(1359,423355959239458838),(1360,423370803921633306),(1361,1058466323251216591),(1362,1121530463809020120),(1363,118211594518726),(1365,8560329705972183711912),(1366,13208413754460270772294),(1367,9187568552323835429075),(1368,3514711),(1369,117659958239255),(1370,708168201471382084932696539167),(1371,1121530463808970968),(1372,1117026313418997970),(1373,29058400285),(1374,51680737902614),(1375,423386197420032025),(1376,118761685926023),(1378,133055538454729),(1379,1121529913046130869),(1380,65894353303314524758671559),(1381,12507189738243388162054),(1382,1058466323049701515),(1383,73450914556265487358607560),(1384,8560329705974331457736),(1385,1040455772629557383),(1386,7302553858654636807934968194465862),(1387,13577348635934797389872),(1389,9187514494833246453960),(1390,1396163716932059167),(1391,202317723664461),(1392,73448811005867911578877978),(1393,127000640020519),(1394,10551929440373620023313),(1397,118211594018951),(1399,133605361377485),(1400,1121523314097201318),(1404,8966198612941531087050),(1405,1080993118353457354),(1406,1121529913046376658),(1407,136903762043084),(1408,118761684787223),(1411,8670960626971927077021),(1412,16617195862012337906097615151594356742),(1413,2028466291749552967052931537059858),(1414,1666466567536140370),(1415,1666456664415027250),(1416,29922832695026112912244742),(1418,132505916858528),(1420,8929206035155875692742),(1421,1040450275608289415),(1422,9150679564477508780242),(1423,1094504467595583690),(1424,12322848430735546228806),(1427,1058466873409249419),(1429,916177787583101432530488442964),(1430,1085496717980950733),(1431,1630361895557636173),(1432,13318999609771288756258),(1433,8523368657785053659340),(1434,8966104026352293486731),(1437,1058470172011749515),(1438,127008761258150),(1440,1040450275608019079),(1442,8929215044004330766538),(1443,1090000317138518221),(1444,1974473),(1445,1094495119531794579),(1446,1974477),(1447,175929444229161),(1449,8560329705974532849870),(1451,86441553801713007995387935),(1452,1121529363693281496),(1453,9187568552323835470040),(1454,1810649),(1455,136905372696736),(1456,21475319840),(1457,1094495670428213395),(1458,175925820260384),(1459,1338782651207984607975840436797446),(1462,16712089801),(1463,127008761233513),(1464,108208048433055081739894822),(1465,1121529362820833482),(1467,1040445326933483655),(1468,8892371093803612315831),(1471,1044962121035997319),(1472,1089990971155439762),(1474,1044962120431968425),(1476,299615645683329272013247643682),(1477,5903674262249538740366),(1478,8966104026902922125513),(1479,28411786127989469291421710),(1480,423371354281426970),(1481,238047958712342),(1483,299616854756740847033538379810),(1484,104575551798932480008347677),(1485,74962367014719950362837190),(1487,116009685147786),(1488,972895730904776839),(1489,1062978718233125003),(1490,6715331001493094449206),(1491,1117010367546597430),(1492,1094503917571096746),(1493,1085496717980688557),(1494,1711427238203187229),(1495,968387732626915470),(1496,968387729405624455),(1497,2089335797133173826439968242941962),(1499,21475270688),(1500,14315123789751940145186),(1501,122407096840658888262115334),(1502,14832697501),(1503,175925820301344),(1504,14905419600110645796898),(1505,986403780672577695),(1506,133605831155925),(1508,1094503917571219669),(1509,111829881547431942942285874),(1510,129206375235754),(1511,16712081625),(1512,1044962122311000233),(1513,544998782736490528),(1515,355810211233259542),(1516,73450914551754191149842636),(1517,601707171482019217629267410998),(1518,837701420219359255),(1519,544755278406032920444406988938),(1521,15827716260403152658446),(1524,837769590141607959),(1525,127008761233447),(1526,13651113095330338922551),(1528,972895730300936330),(1529,109411771653782901061181479),(1531,1950085030084952078),(1532,13208386729564038815782),(1533,247724370334842902),(1535,98416425255046),(1536,13208332681419566997542),(1537,8966135548799832473746),(1539,1094498968963571890),(1542,73450582456316567458594962),(1544,8523413684433464967302),(1545,119860593516682),(1546,1441184319573041169),(1549,175929444229167),(1551,986406529988247702),(1552,986406526230118547),(1553,8486430115490425069607),(1554,1040455773166624934),(1555,986402131404865678),(1556,517946396431876118),(1557,1040449725651321031),(1558,69823804979453883109982342),(1559,9150666051479267508390),(1561,129204025663563),(1562,4169211884478937694230),(1563,423364756406353958),(1564,1396179110363324454),(1565,8707921672960638042284),(1566,1044962121573064870),(1568,128107534688406),(1569,508958438966288416),(1570,986406526565662867),(1571,127008760782983),(1572,206716307136616),(1573,1040450275608436886),(1574,1878064273109434418),(1575,1121528813870399654),(1576,1360178899908419626),(1578,14832754845),(1579,8671005660219421343883),(1580,119860659699728),(1582,34155622603685908334166030),(1584,708163969013848120573620240416),(1585,8855274911783164182555),(1586,1085496717980573866),(1588,51681006338090),(1590,810742502202261534),(1591,1094495120404078731),(1592,1094503917571063974),(1593,1094503917638443174),(1594,995415378779332754),(1595,4464639043075850993704),(1596,1504261105521385542),(1597,73450730012249808406995078),(1598,1089984367642452046),(1601,981903480250957980),(1602,8486321992267675230262),(1603,121510666248348),(1604,119860257620124),(1606,7969961829223346978962),(1608,1736849),(1609,74962330121229046781821016),(1610,13577348635934797389871),(1611,127558852821193),(1612,1121528814205984944),(1613,7490215850328657715346),(1614,508965588342390826),(1615,12765628834750780792858),(1616,990912328639144093),(1617,13355929156955920621615),(1618,9150639029324163661929),(1619,1121523315976298665),(1620,226507516444776),(1622,13355924648408021327914),(1623,13651113095330339184727),(1624,711635267551420446),(1625,121510599254173),(1626,124806650757288),(1627,614088082921593175562328817784),(1629,1116992770998689846),(1631,1693419988130340967),(1632,1099011914909573335),(1633,1094495120471548039),(1634,103367622207080622914215958),(1636,544998783139414076),(1637,8486430102296889712670),(1638,511804786775567017320404041085301027045410),(1639,1396179110363324438),(1640,10670751768),(1641,981870484633411611),(1642,708167594684214036332414230542),(1645,117651435413527),(1646,8633913996085943459883),(1647,118761685925911),(1649,6862891406993494630427),(1650,963872585442344983),(1651,1035883993079472151),(1652,8485749997727039873047),(1653,1035926881885814886),(1654,9150620988537844391975),(1655,1094495120403939478),(1656,133605361377481),(1657,1441214007192444960),(1658,175925887229977),(1659,11437247068317056942099),(1660,423364205576634385),(1661,747786514375139103323181146126),(1663,126454441230369),(1664,972895731106341011),(1665,86441406191725022686732313),(1666,7895918079570966880271),(1667,86441664446142054620454934),(1668,747805852612901954708832616486),(1670,117653515804703),(1671,130304208887976),(1672,14462706763836066160646),(1673,891425031574052344718489354278),(1674,1914089222441812010),(1675,1058466873409659027),(1677,238047958810662),(1678,8855419025868774957083),(1679,4243233078744483184682),(1680,1010267275345448851108805279782),(1681,75264598469620857803808968),(1682,487304290122605574901487157182466651111458),(1685,3468397745862233817119),(1686,91276150149420264703877134),(1687,1121528813870317752),(1688,136128068440738034159215693611858126782470),(1689,1441283832623259680),(1690,134702188298408),(1691,8117553796213143863435),(1692,6863008500583537827867),(1694,4243174508307478405146),(1695,1080992567254687822),(1696,111829881506892948957519927),(1697,237502296981564),(1698,108203104088588605979025455),(1699,113648177709826069249294394),(1700,777501306705948902544131424303),(1701,8855491099955487432747),(1702,594281947880267327916027805710),(1703,7600896314764337471503),(1704,8670956114573656211590),(1705,1116958684124274711),(1706,4178636939805183951088451663945750),(1708,133605092876438),(1709,5801308944721869864786460504481814),(1710,8117553796212875042955),(1711,9150675063618673557592),(1712,9150666051479267893455),(1714,1040450275608486038),(1715,8043618171433854951451),(1716,708167594684214036332414230550),(1717,522479686363365468),(1718,8670987639219748421766),(1720,614090803558139162038822322310),(1721,11585046203638290464813),(1722,1116971878398484496),(1723,5801363422547628973613456795877408),(1724,1117010367815032890),(1725,16175046875),(1726,981871590654828571),(1727,1080950782457413665),(1728,1053959968669909081),(1729,8486484144393913065499),(1730,15052930516600733884422),(1731,73450730016758360065032392),(1732,1094492920441208988),(1733,73450914547251691101208776),(1734,1094495670428688586),(1735,1360149213027319846),(1738,203417369329699),(1739,1117026308049682566),(1741,8486466158036507517062),(1742,133605830647955),(1743,8117553796213210980506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207409a897711b5 0xd3e408881b0f02 0xd3c14a83211919 0x27bc2da84f30162) (w 0x111c22989a3091e 0x130402e82ef068e 0x111c1394295809a 0x77e0ef82e504e7)) (q (w 0xcca14acc87052a 0xb452142e58d16 0xd3e14a878905df 0x1e241a781870ed1) (w 0xb419f4295852a 0x1e1438d87a2867f 0x1e3c38d87ac869f 0xb4255834f072e))) (q (q (w 0x20440b5879e869f 0xdde18f832702d7 0x1e0440e813f0e7d 0x4fe0c883211036) (w 0x1ffc4c0810703e5 0xe363c287650f46 0x17dc20485bb0571 0x1a0c4788923069e)) (q (w 0xae61888a610d02 0x1d5403980cf18b9 0xae43bb877f0f22 0x5ac18e838d005a) (w 0x13041bb8109027e 0x5dc02e8c87009a 0x33ca0b5c295092a 0xc4446d810911d2)))) (q (q (q (w 0x1e244298855063e 0x13040b58109902a 0x5dc02e8c87009a 0xae60168a9082d7) (w 0x4fc1a78377925a 0x5ac0848adb0812 0x321c02684c102ee 0x348a084c05d052a)) (q (w 0x320a09fc495059a 0x321c02e813f0212 0x8ba02ec295092a 0x77c02e410980e6) (w 0x70c39e405d990e 0x3404646413f8e96 0x77e18f881482d7 0x206a14ac7c900b9))) (q (q (w 0xc7c166c81101f2 0x31467c434f8982 0x17cc53b8c76871b 0x25743738717026a) (w 0x12ac18786bd11e2 0xb42b983970272 0x136c6598b328273 0x4e420483a389b2)) (q (w 0x204440d881d1042 0x263209cc50d0982 0x20e441d83c184be 0x7d417c43d1805a) (w 0xcb4124810105f6 0x1a04480861502d2 0x29a4462807304be 0x3e43d6886d1142))))) (q (q (q (q (w 0x13040e4832107a2 0x31401685af0812 0x2ef41d1836508fa 0x2ef21d1c31f1966) (w 0xe8c18f8cb30526 0x17414a8139063a 0x125408c4139809a 0x2bc208cc4d909b6)) (q (w 0x33c68341cd839a 0xb440587af0ee2 0x17408c81388527 0xe8e01683c08273) (w 0x2154429831f0fda 0xa540268139102a 0xb3626082cc8273 0x268c55c8409069d))) (q (q (w 0xd3e026813909fe 0x34fc41d8c95106d 0x97c43643c1907e 0xf0407c80c38186) (w 0xc740e488a10de2 0xb3419084c1069e 0x13fc4d18ab90812 0xb402682950272)) (q (w 0x97c48f8802859b 0x1e9c3f6831d00e6 0x214442a8321063e 0xb344198815005a) (w 0xb3609c8295009a 0x204440d84c1067d 0x14cc620433f903a 0x239c2d985e704f6)))) (q (q (q (w 0x1ffc54a88fd0b76 0x13fc69f831d005a 0x1af447183de869f 0xb405e84ab00e6) (w 0x10240b585b8817b 0xc840618397017a 0xd3c27f831f0392 0x13419f8495177a)) (q (w 0x17414a8139059a 0xcfc18e802d0982 0x77c05ec295009a 0x1cc3d340c3809a) (w 0xc744018321123e 0x2054419825f005a 0x30c3f68851009a 0xa5409c80bd10aa))) (q (q (w 0x1f9456f8694817b 0x17142f8852915ae 0x22146a388190556 0x1a04378870702de) (w 0x2a44450892d1246 0x208440788170f7a 0x2ef41bc802d103a 0x17426084d909b6)) (q (w 0x30e0268295017a 0x32cc1584139863e 0x1dc20b7c4fd08b6 0x70c16181df819e) (w 0xaae433880b0f5e 0x1bdc3a581830f55 0xaac12f82f51922 0xaae01688fd11ce)))))) (q (q (q (q (q (w 0x21d467680730ad5 0x2404155883f0f66 0x30c190802d14d2 0x2f414a816f09b2) (w 0xb409c81c900ba 0x1eaa061c0c3063a 0x2af415f81c319d2 0x4e601688fd11ce)) (q (w 0x18c0b7c183129d 0x236439f80c504d6 0x1e7c200881d1922 0x1cfa14ac02d064e) (w 0x97c48f80650806 0xa540e48401103a 0x206401687fb1022 0x2ef408c84d9009a))) (q (q (w 0xc5417c411980ba 0xedc2c482310256 0x11e42d5871f0726 0x136c1c583830bce) (w 0x136424a8bbd1422 0x4ae02e80bd0232 0xc840958a0b02d5 0x2f40618119092a)) (q (w 0x1cfc062816e817b 0x97c0168c9111b2 0x2ef426c8a11103a 0xc8c0e48d4f0f3e) (w 0x13405e805d064a 0x2f605e831d005a 0x30e43381c31015 0x219c40581090f5d)))) (q (q (q (w 0x23641c687468213 0xc843d3802d1922 0x13645de831f0fda 0x2f4026881500ba) (w 0xb448a8d06809b 0x18c135894e80bb 0xb452740bd805a 0x19a413983748233)) (q (w 0x31f441f412b809a 0x2ef465986ea82df 0x58e01681628463 0x11aa0b3c02d02cd) (w 0xb40b24295805a 0x5a6016816882cb 0x12aa155c02d095d 0xb423742b1805a))) (q (q (w 0xc560168470859b 0x12c219fc02d08d9 0xb41ef434f805a 0xe3601683e086eb) (w 0xf6a1e0c02d07b9 0xb44ad43d1805a 0xf76016895687b7 0x25021efc02d129d)) (q (w 0xb452f43e1805a 0x102e0168a4c880f 0x2af2211c02d14dd 0xb455f4457805a) (w 0x117e01688a488b7 0x23f2230c02d0bf5 0xb44624465805a 0x11ae0168a6888cf))))) (q (q (q (q (w 0x8b21afc02d06bd 0xb4550422d805a 0x11be0168a9e88db 0x722238c02d1641) (w 0xb44e041c9805a 0x12ae0168c688947 0x29aa257c02d1731 0xb405c44b1805a)) (q (w 0x12e6016873a8173 0x1cb2264c02d14a1 0xb454a44cb805a 0x13860168cd489bb) (w 0x2a02271c02d1991 0xb457044e5805a 0x13ae0168c9c89cf 0x26321ecc02d07b1))) (q (q (w 0xb448144ed805a 0x14760168d1e8a33 0x247a292c02d186d 0xb432c4533805a) (w 0x15560168b908a9f 0x1eda2abc02d19f1 0xb4695455b805a 0x16160168b8e8ad7)) (q (w 0x34f22d3c02d1885 0xb464945ab805a 0x16de016897e8b5f 0x35aa2e8c02d1abd) (w 0xb46b445d5805a 0x17fe0168d768bf7 0x22ba30fc02d1ab5 0xb46aa4623805a)))) (q (q (q (w 0x18a601686288c77 0x1bda32bc02d12bd 0xb45474659805a 0xb60168d068cdb) (w 0x299a33ccbe308cd 0xc8c0e4468386ee 0x4aa343c0730d0b 0x2ac4166412b940a)) (q (w 0x2acc02a879c8d23 0x1a5e19381c880ab 0xe4a352c9190629 0x12ba2cbc3fd0b2e) (w 0x1b5467144af8cf6 0x34143a2467b82c6 0x1ae603181668d6b 0x225235dc06102cd))) (q (q (w 0x9440e446bd8042 0x1b1619387b08d87 0x8c2368cb010719 0xadc16c423189a6) (w 0x92c571838c8dab 0x232c4448b608db3 0x1b8e67986848dbf 0x3054374c88902c9)) (q (w 0x3bc5d046eb820a 0x1bce039838c8ddf 0x1a3a37bc10502c9 0x326237cc43d0152) (w 0x27c0b146fb8b06 0xcb204fc0c701fa 0x7f430481a905fa 0x9240dd81c103ee))))))) (q (q (q (q (q (q (w 0x31e345865b0496 0x221237ec8bd08c1 0x1184112868b0e2e 0x248c15c47098606) (w 0x1dcc0c086c48e1f 0x97c20288728d8b 0x62c3a886c50fee 0xc8440f46c58ee6)) (q (w 0x1ec4112868111a6 0x1b1636287730302 0x33ca388c1ff08d9 0x24b41a7471b8622) (w 0x1c862de8a068e3b 0xd3a395c4110231 0x13d4438472d8822 0x1cee524834e8e73))) (q (q (w 0x5923b3cbcf156d 0xbb2354c6a9117a 0x202a110c2270442 0x60468142278646) (w 0x1aa635483748f0f 0x1fea3c4c06102c9 0x1e4e67d88190a66 0x1a023cdc4110629)) (q (w 0x19ec40a47b1844a 0x62c32b45fb8bf6 0x159c1e283928f6f 0x33c0c08bfa8f9b) (w 0x7ce0c081f28f9f 0x11aa3eecc9715a1 0x3443b247e192ba 0x1224068833e8fd3)))) (q (q (q (w 0x7ee26381fa8fdb 0xc523fac1811489 0x11a41e047f99562 0x34c2234c8e502d2) (w 0x1314261834f073a 0x3e41aa834d125a 0xe761cb87250572 0x130e28585050971)) (q (w 0x20060cc819d0ab9 0x1c9426183350739 0xae437288010822 0x1cc0b4439d872e) (w 0x5a41eb83148987 0x41c2654725869e 0x204e18f81c89003 0x58468683210f49))) (q (q (w 0x212e4448162908f 0x1b562f386d50bd9 0x2a5a429c6e708d5 0x12a42bc573044a) (w 0x21963f5825f108e 0x1e94423805507bd 0x28c30347a58d6a 0xafc16182a510d3)) (q (w 0x9943458671065e 0x21be025846104d2 0x219243bc2a50c0d 0x1b72432c01d063e) (w 0x239423346dd83c6 0x221618f801c90f7 0x97400e83210f49 0x101444287eb0e8a))))) (q (q (q (q (w 0x2c1a00ec8651092 0x277c232474589ae 0x16b417984ba8f4b 0x13e434686608b5b) (w 0xb0c28980a3051a 0x17742e381c3057e 0x198644988e713be 0xdd2346cd1b08c1)) (q (w 0xe5c1a747eb8722 0x221638785f890cb 0x11aa179c2f30b69 0x26ac403488b9202) (w 0x624264488d901a 0xd4c34884668313 0x88c154898a8d23 0x27c07e81e10026))) (q (q (w 0x4e0b380ff0666 0x137204fc3031109 0x326c25d40fd8b7a 0x5f43ed40ff896e) (w 0x4e009832e83c3 0x1b1a154c1810ee1 0x1572074c0e901de 0x45c40e485390a6)) (q (w 0xf0c2bf488590aa 0x1c6638c84608aff 0x1072447c28508d9 0x225616683150876) (w 0x207e40f86c501a5 0xcc244bc6fd02c9 0xebc46b46e98dd2 0x1f2e05787ca9137)))) (q (q (q (w 0x220a44ec0cf0cd9 0x63c50d48a1875e 0x229606783de9147 0xf022c2c1810b09) (w 0x60c35d48ab80e6 0x22be2ca87ae8d77 0x20e441b8bcb1061 0x277241ec833107a)) (q (w 0x64c37f48b984be 0x1e6a37fcbbd07fe 0xf145e6479b86a6 0x1a4449f833e9183) (w 0x232e12f883a918b 0x22aa1d6c3ad0ad9 0x1eaa46bc02d1262 0x35416648db80e6))) (q (q (w 0x68605a81a091c3 0xfa2474c0051b35 0x35d435a43c5878a 0x1c2c3d146b580c2) (w 0x23b60c0876e91d7 0x2292478c93b1a6d 0x35fc2ff48a58302 0x23d61a28d228bff)) (q (w 0x1baa139c34504e5 0x141c36e46eb82fa 0x1ad60aa86b48dbb 0x153237cc3390df1) (w 0x60c05e48f7831a 0x165e1fb8596817b 0x1ba22d7c5d70b5d 0x1fca374c06104ba)))))) (q (q (q (q (q (w 0x1b7247ec11f006a 0x345f848ff84aa 0x3094623836b000a 0x220c493400d985a) (w 0x24161c883d09207 0xa822ffc6150bfd 0x16043e642a18b92 0x1da40678802921b)) (q (w 0x20cc08b8810921f 0x45c43249118f46 0x13846b3816490cb 0x10bc14c85b889c3) (w 0x24660248142922b 0x246003800b0121 0x1eca48fc26b0095 0x1a32490c7ab197e))) (q (q (w 0x1db43af868d8386 0x204444e87649257 0x24c63d188330ffe 0x24ce3d7826b0e69) (w 0x24de3d780731075 0x24ee18183110f01 0x2466020891902a1 0x10d625e8435097d)) (q (w 0x15ba49ec059045d 0x1a9a49fc5671a1e 0x3843d546a78762 0x102419f4941900e) (w 0x252e1da8b349293 0x246a2f6c9fd0bd9 0x6942dc45cb8b96 0x11ec25d8bff015e)))) (q (q (q (w 0x36342158ac1076a 0x172e2e5893e9237 0x13324a6c12f11dd 0x100c37f494f8786) (w 0x3244202872292ab 0x1c8e1fc83ff13ee 0x255e17b84470cd5 0x1ec43bb810d14c1)) (q (w 0xc44271495b977a 0x2586086809692bf 0x98603282610a9d 0x1e022a7c39706e9) (w 0x334c40a810702a6 0x258e180878482a7 0x1552234c61508d1 0x60c3a3496583fe))) (q (q (w 0x25b669c880292d3 0x22524b8c7870ee1 0x11a438e497586aa 0x1cc1cb82b908ce) (w 0x1c7612f859288d3 0x27da4bbccb10f65 0x1c63d4979969a 0x7f4035822e92f7)) (q (w 0x25fe06d8cf692fb 0x17aa1e6c3cd1931 0x109425285b5055e 0xfcc1f68a990b92) (w 0x1bf437b42af875e 0x260e27e8d9c87e7 0xd940f88bf11679 0x2cb4486498589fa))))) (q (q (q (q (w 0x89434088d2921b 0x206c27a88189313 0x263664288089317 0x14ea252c4a51101) (w 0x23941e048818dc2 0x264e32882088783 0x5a24cac42b15d5 0x118c16149998dfa)) (q (w 0x266e23086710c46 0x267e1fc83f71399 0x1eba4d2c1870ed9 0xd224d5c74f0306) (w 0xd3a0f8cbc903e2 0x1f842ca49ad822e 0x1f8612e82e48b2b 0x213c4308caf1085))) (q (q (w 0x2482421c50b0a0a 0x2f2c3d6484f931e 0x1eba430c7ab0f4e 0x12a4d7c74f00c2) (w 0x6043d949b19396 0x11bc3cf49b78eea 0x24ec093830319ca 0x1fd43b849bd8202)) (q (w 0x2dfa4e0c7af110a 0x2ac419f49c58a7a 0xb1c4fe85ea938f 0xd2421285c90b6a) (w 0xb1e5bf854307d6 0x26ac4e9c0d107bd 0x5842ca87af0ee2 0x7244e680590a4e)))) (q (q (q (w 0x22c03e89c5011a 0x2dfc18e836f1352 0x275656982c70a06 0x844ea84951681) (w 0xdbc16385031352 0x15ac3d742c795a6 0x272c2ca881d10aa 0x26aa4eac5270392)) (q (w 0xc8c4e589d50b2a 0xc945bf852707f2 0xb1e4e282c7063a 0x18540a989550c3d) (w 0x2d924e2c46708de 0x724230868b133e 0x27143cf49d58646 0xc8c0e489d519ca))) (q (q (w 0x5dc2e1810c938b 0x1bba4e2c9c50b87 0xc944e249d5892a 0x267c0e449c593aa) (w 0x12ec4de833093b3 0x13c4309844902ee 0x276450289fd0692 0x271419182c707d6)) (q (w 0x1ec41f889d5063a 0x3bc5d842c787ee 0x3be07789f88c27 0x9e24dec3b31745) (w 0x11042f942798366 0x1e6434a85c508be 0x89438b8681065a 0x89437885910a6a)))))))) (q (q (q (q (q (q (q (w 0x271649d80968be7 0x1636196858d0be9 0x14dc5c482a50c69 0x15f42de85dd197e) (w 0x3f4380857b0d26 0x1de43c5846509c6 0x15f62de85d50f06 0x1d522eac40b0f29)) (q (w 0x122c3aa4635891a 0x89438386350afa 0x1e122bec7950baa 0x1a541fc83bf06be) (w 0x2edc3f287330d36 0x1de43c58333123e 0x119c47286810f06 0x1c1c65f848d0916))) (q (q (w 0x13c40bb85bd044a 0x15f426087550912 0xd7e3ca840b0902 0x5d211cc2390ad1) (w 0x300a2bec12300ee 0x313a2eacc1108ee 0x2ec2004c009196a 0x30946168951004e)) (q (w 0x1a4e06787748c6b 0x1de650884011b0d 0x15243344785892a 0x15f60c6857c8a93) (w 0x2bfc1a482a108f1 0x170427b84b88543 0xe5c30488910d9a 0x32b43ea43998732)))) (q (q (q (w 0x207a2e0c199033a 0x35ec5af478b863e 0x247e067802c903f 0x1fda4a8c2590095) (w 0x1d443b9818b0cae 0x1dce17a88728ea3 0x1fdc3b984050ea1 0x2941a746c58d8a)) (q (w 0x119c35f811108de 0x11bc17182c08ea3 0x1dce2308671019e 0x2382362c78b0d89) (w 0x364392478b8912 0x2341f447258826 0x1b7a046c3af06da 0x7b45c247f780c6))) (q (q (w 0x14f41fb87dc83db 0x25c17184568fbb 0x5fc35c42e388de 0x8ce119831690e7) (w 0x1d9218bc8fd02c5 0x1dd2470c48f0cd6 0x1dd429484810c46 0x1dc247ec76d092a)) (q (w 0x123c47e89d59422 0x120420586c493b3 0x2c724f1c4950eea 0x12544f18b9b08e6) (w 0x25e44ec848f0926 0x10ac179896a88e7 0xab43f042f38756 0x1a0c3aa87230e62))))) (q (q (q (q (w 0xc843ab831f0eba 0x2384239876f08c2 0x1da450282f28757 0x1b1422f85bb0756) (w 0x27dc24984810816 0x11cc1ea84950eea 0x10ac48942f391c2 0x244e42b89d48757)) (q (w 0x16ec2de83ab0d89 0x12543ba848f1226 0x185c2498a050ec2 0x11cc3b782f308c2) (w 0xbce17987610606 0x11ac1a588e318f1 0x1cc21d5c58b116a 0x1b9c16849138e46))) (q (q (w 0x25e43b8846b0756 0x125424982f30ed2 0x23f447084730ede 0x1d72168c9790ee2) (w 0x16cc18f827b1256 0x16ec2de86c514f2 0x1cc2179c4ff0eea 0x101419883ab84ba)) (q (w 0x17dc26084f102ee 0x5dc32b447385a2 0x23843e48b1491c3 0xc443aa87230e62) (w 0x894340871708e6 0xbce179831f0eba 0x25643aa825d1225 0xa9406e85310622)))) (q (q (q (w 0xb0c2ee84730146 0x19c43838717057e 0x1184112868b0cb6 0x70c3b587630eb2) (w 0xc743af83210eae 0x11ce3ba831f0eba 0xc3c39182ad05b5 0x2954303875504aa)) (q (w 0xafc16185310146 0x89423286710cc2 0x171c190875708c2 0x1d740e184730b7a) (w 0x1dd43b58759063e 0xc743af855305be 0x1de2179c76d05e6 0x1004095447387ee))) (q (q (w 0x181e16883f70a63 0x181c2788177012d 0xb4417987610606 0x292c253837485e7) (w 0x1d540c7875700c6 0x1dba253c177098e 0xac407c83910ace 0x22f4471892d094e)) (q (w 0x2a94230846b0572 0x140439884090ed2 0x10142a4841f0892 0xb442788a1108e6) (w 0x2aea07cc76505e6 0x14c407c42f382ee 0x14cc66840f985a2 0x3e61fb80f8894f)))))) (q (q (q (q (q (w 0x1b143ba84c712bd 0xc7c3fb87608a63 0x63c3ab88e10392 0x1d940bb85310eaa) (w 0x14c6202873107ee 0x1d522a4c87b18f1 0x2c5426084d912be 0x1b1450887750a62)) (q (w 0xbcc1888d428a63 0x204c3b042f3898e 0x63c3ab87f70aae 0xfdc3b282f30eaa) (w 0x13c40bb84050e62 0x16ec52d80c505a2 0x14c455b8b5b155e 0x1d6a179c2d101f2))) (q (q (w 0x11ec56088f10f96 0xbcc3b48a05083e 0xff42008a1105a2 0x68c2a4876885e7) (w 0x3232298c7650ede 0x291c4d18a09122a 0xd2c29884fd0792 0xbcc210847b08f2)) (q (w 0x3e41fb8a110802 0x14643b840f985a2 0x1d74190876101f2 0x133c48442f3864e) (w 0x2812200c957009a 0x23d43ba453199e2 0x14c4026866b0cb2 0x1dc416884010eda)))) (q (q (q (w 0xa1422b456781f2 0x97c2b386c50c0f 0x1d740628a09142e 0xbcc0bb832702ea) (w 0x1d8407c877105a2 0x1b12179c75f0642 0xc042d581fb83f6 0x4dc09187690eaa)) (q (w 0x1d843af82f30202 0x1b62091c3250642 0x11ac2ca890111c6 0xc943af85330eda) (w 0x20c3b2875d1396 0x48c02c8077010a 0x1d6a03bc0f90ee2 0x118445880c7013a))) (q (q (w 0x1d8c3ac85330eda 0x1d841688cd10ed6 0x1a5c02c80770642 0x63c0c487548107) (w 0x1dc4135808302ea 0x1dc516876101f2 0x97c04141238642 0xc9c0c8875d02ea)) (q (w 0x3e43b881230e62 0x283a041c077145a 0x48e03b8a2d0322 0x1db43b28065094d) (w 0x2dc3ad88b106da 0xb44516847d08f6 0x1cc4135808300ee 0x1a5c07c87710246))))) (q (q (q (q (w 0x9ac0c1822880ef 0x4340c189128107 0x1d8406980770eae 0x1a0467988128247) (w 0x31408681630c5a 0x1dc41688a3309a6 0x48c03b875701f2 0x139c204816a8313)) (q (w 0x6243b4831d0232 0x1304091807705a2 0xc7c2d3875c8313 0x3e43b88231021a) (w 0xb52179c12300ee 0x102423c8b59070e 0xbcc27181190eea 0x130407c82d10ed2))) (q (q (w 0x204a0c4c1890d8a 0x134c4b042f38e36 0x204a0c4c0770312 0x134c086877105ea) (w 0xdb6091807701f2 0xe1c2718a030ee9 0x1d545de84d91632 0x1b141b68769020e)) (q (w 0x130403b875705a2 0xfc4026436d8312 0x204a253c4d3177a 0xe443b284e791ae) (w 0x276c1a58361018a 0x1da443c8a33140a 0x1d5c3aa810d020e 0xb44080812300ee)))) (q (q (q (w 0x6260c4836d094e 0x62418884a70ea9 0x6a45dd840e86db 0x1cc12581bd038a) (w 0x196c18f875d04be 0x1d9423384610d7e 0x1b14118877d0eda 0x2ef43b4837906da)) (q (w 0xc3c186875509a6 0x1d8c3ac81890622 0x3e43b882d10ed6 0x130409180770eae) (w 0x6f632b88128313 0x1cc439182f30ea9 0x48c230868b037a 0x13c40bb80f90ee2))) (q (q (w 0x13207cc18905a2 0x1b4435c41238a62 0xf2c426418980c6 0x8c663886c4837b) (w 0xbce2aa832b0a49 0x30e207bc0f70af9 0x27a11fc285047e 0xa14255409f8ae2)) (q (w 0xde660386c486db 0x103e39e80630ffd 0x129e3b880d51015 0x1542b3c0cf01f1) (w 0x16e62dc86c48afb 0x1d820d1c1a30d89 0x16842dc417982f2 0xbaa2d0c40909e6))))))) (q (q (q (q (q (q (w 0x336a182c3050502 0x137c00e45678ace 0x1b1232cc481092a 0x35fc16d466192f6) (w 0x188a368c81d1192 0x44ba45358a6a 0x1cc603988968e37 0x1cd23aec8d30f3d)) (q (w 0x60c3ab42138426 0x2b3a109c2130316 0x261a3b5c4fd0b2e 0x1de60cc819b032e) (w 0x12e23becca510d9 0x294a3e5c4110b7a 0x15ec26e484d822e 0x44439244c5898a))) (q (q (w 0x2074556881889bb 0x1c9658583748af7 0x173658e85cd14b1 0x135e1d884d71ab9) (w 0x223c14282450e31 0x4fc0328c228e33 0x238649486c480cb 0xa7a215c42b0d89)) (q (w 0xa3c362429f8b36 0xa4614886c4851f 0x1b122d9c5b30d89 0x16d436245b18b62) (w 0x13f627e86c48b6b 0x140a468c8d10d89 0x166c14e45038b36 0x108621086c4853b)))) (q (q (q (w 0x1b12212c4250d89 0x10c436244298852 0x10be21786c48863 0x1b122e4c5c90d89) (w 0xa5c36242998532 0x23c64ed86c4852f 0x280a280c59b0a01 0x291c36248f58b36)) (q (w 0x244e51b86c491fb 0x1b12494cab90d89 0x2c74362492b95de 0x226644c86c4925b) (w 0x1b120a3c1470d89 0x28d436249579346 0x257e58f86c492b3 0x2d1243cc8790d89))) (q (q (w 0x166c5b649618b36 0x25ee2cd8ac492eb 0x2d1a4c3cb4b0d89 0x2e6c36249a38b36) (w 0x27665e286c493ab 0x2dca4edcb8d0d89 0x2d8c36249e38b36 0x27c660686c493df)) (q (w 0x1b12308c6110d89 0x2f6c36249ff95f2 0x280e2cd8b589403 0x1b12504cbd90d89) (w 0x186c3624437886e 0x284e56786c48c37 0x1b1250accc30d89 0x29e43624a199982))))) (q (q (q (q (w 0xf261e486c49437 0x1b1250ecc030d89 0xc643624a1f98de 0x288667786c48633) (w 0x1b12511cac70d89 0x166c2ac415f82be 0x28965d486c48ab3 0x17422d7c59b0b5d)) (q (w 0x362c36245d18b36 0x28a66c486c4944f 0x1b12515c59b1455 0x166c35e44a18942) (w 0x28b66cb86c48d7b 0x1b12518cd590d89 0x1343624a359b3a 0x1bd637a86c4809b))) (q (q (w 0x1b1251bcd8d0d89 0x166c16a49099212 0x282e50586c485ab 0x2aba0b7c59b02dd) (w 0x166c2e94a438b36 0x291663986c48ba7 0x23122d6c5ad0d89 0x166c41e48c58b36)) (q (w 0x86610c86c4907b 0x1b12523c59b1701 0x166c21a4a4995fa 0x246e48d86c4886b) (w 0x1b124a5c94b0d89 0x245436242af855e 0x172e2e586c4922b 0x1b124c2c9850d89)))) (q (q (q (w 0x7c436249839306 0xa8615086c483e3 0x1b12421c59b1085 0x1e1436245d58baa) (w 0x28ce51986c48f0b 0x1b124cac9950d89 0x1004362447388e6 0x14c629886c48803)) (q (w 0x6f2091c1230d89 0x1dac36241bd8b36 0x17362e686c48b37 0x1f4a362c8c91039) (w 0x13d468a44af895e 0x2e440c476b88d6 0x35143fd47d39036 0x202a464c81b1032))) (q (q (w 0xa143884a4b8c0e 0x16d42dd845e8e23 0x293e19087fa949b 0x258625b844512c1) (w 0xf8413583fd1015 0x1dfc64881870e7a 0xf864fe84990ebe 0x12041f0840b1019)) (q (w 0x293e1858a4e87c3 0x16f43e1894f0be9 0x253e240840a8f87 0x21cc0808d9f0ffd) (w 0x102437f873d15ca 0x2ac426f833f1006 0x136c3af84670c2a 0x27f424d801d1566)))))) (q (q (q (q (q (w 0x12044a7880d092a 0x23ba24dc79d07c2 0x15a26dc18f024e 0x5d411b80410132) (w 0x1ffa04cc14b029a 0x1cb41c88b0913a2 0x32c04c8101174a 0xcfc1a5801f018a)) (q (w 0x104455886bf052a 0x123c228801d08ce 0x1ee440283470872 0x136c401875f0902) (w 0x26624d83e1031e 0x1b4c0fa88c119b9 0x32e19381c90316 0x137c0a6c91708c9))) (q (q (w 0xd24065875e846f 0x1ffc648873d1146 0xf8409280990cd6 0x4943fd83030936) (w 0x32a092c49b07c2 0x4940a7832105f6 0x19ac1e7873d0ffe 0x228c04c83491922)) (q (w 0x1d7c1f0849b031e 0x61c3bf409996ba 0x9ec2da40cb8ebe 0x2e5c38e8696824b) (w 0x188c22f86f10a6e 0x6043ce8535044a 0x12043af87fd0f72 0x255440684051016)))) (q (q (q (w 0x62c39e414f8196 0x53e3af814f079f 0x13c45de8403079d 0x53c3af80cb02ee) (w 0x53e0c9854c8197 0xf3e11287071119 0x4d41a584f31169 0x68c40141358a92)) (q (w 0xf3c0f88809026a 0x202c04c846b0dce 0x101464883f90ffe 0x25545d383ff0712) (w 0x11ba09ac14f0e46 0x32c06943898202 0x195c3f143cf8ff6 0xf3c39e80cb063e))) (q (q (w 0x155c4094135826a 0xf860808896879f 0x2aaa201cc5509e1 0x30e43cf4451863e) (w 0xc0404b449b871e 0x153612c8d248a93 0x16aa369c2fb012d 0x41c398472d8602)) (q (w 0x81c15f488d82fa 0x1c644cc42078582 0x32a451c1c90e33 0xcac11f48b5864a) (w 0x6ec12d824a929f 0x27460ad821b0c0a 0xde451a80b11441 0x27d44fb49f193e2))))) (q (q (q (q (w 0x293c4b74a358856 0x28d409a877f191a 0x10ac06584bb0982 0xde414c8a190b76) (w 0x24a251ac4ff13e2 0x27664ec842b092a 0x27c41bc85ad1431 0x1eec5668a348b5b)) (q (w 0x27d457f8a151212 0x27c41bc82990856 0x28044ec8a148533 0x24a2500c9f1027a) (w 0x280421589570532 0x289c27f42998b5a 0x11fc4fc836706e2 0x1e722d6c2990856))) (q (q (w 0x31406580eb08de 0x10ac25d81010b5a 0x16d422788b68b5b 0x1eec05780b51466) (w 0x28dc25d80510b5a 0x16ec09240518856 0x16b62268050824b 0x16b402889db1409)) (q (w 0x18bc4918bac93f3 0x1dfc2b684230ae2 0x252c50f87fb0f3a 0x2bc3dd8acd026e) (w 0x14426080cb096a 0x16b451980c5142a 0x1cbc31744b58856 0xc7c3fd84230616)))) (q (q (q (w 0x4d43bf88d70fc6 0x39c2da879d0b76 0xe441da81a517fe 0x10ac06584b511e2) (w 0x285402884c10532 0x28cc06288790696 0x108e4fc87ff0b5a 0xa6427f83651409)) (q (w 0x108c02885ad10f2 0x12e214ccab300a3 0x8b2206c40d0886 0x1c04232422d8b7a) (w 0x2adc15b80088847 0x9be138826f1a5e 0xcb2138cc390ec1 0x1efa25ac4610d16))) (q (q (w 0x273a2d6c133026e 0x15cc3b5470f8e1e 0x1f8e2698ca08e5f 0x1a124a5c5190d09) (w 0x84c3d789f985ea 0xf6a500c3f707f2 0x16403c875b0302 0x1bbc05980c507d2)) (q (w 0x3141ed475b88ea 0x5ea50ac0591402 0x10450a81770296 0x112c500875b0092) (w 0x23a020c66b088e 0x11d437780410646 0x1061f48a010eb6 0x1cfc30f81170e75))))))))) (q (q (q (q (q (q (q (q (w 0x441d8831d0e8e 0x1841ed40118722 0x10410984090022 0x2cc50084750dde) (w 0x2072008c685018a 0xfe4008404185ea 0xcfc1fc86b48023 0x7241ed8465122e)) (q (w 0xb1c18e81610646 0x2cc20480c501e6 0x84a008c0111402 0x46008808f87f2) (w 0xa2079c7f908cd 0x46059801108ee 0xfac1dd402981ea 0x44059865d074e))) (q (q (w 0x3c207ac02908ee 0x52e05980210022 0x8d6280823504a1 0x5dc0ca86d302a1) (w 0x8d4105805709e2 0xfc41e383f707f2 0x15e33584210896 0x7b416c85eb0bc9)) (q (w 0x30942b2825104f2 0xc7c0a180570a46 0xfe41e283e91352 0x15e335844907ee) (w 0xfe44cf82130665 0x15c0e482250d02 0x2cc5cf80f50296 0xa423b84750022)))) (q (q (q (w 0x15e17a87ae8053 0x2cc00883130051 0x4633584470caa 0x30d2014c4b318e9) (w 0x1ed448640f58386 0x11840328bf68287 0x35416140658a4a 0x2a4565841c8297)) (q (w 0xd4c34880f30876 0xf6c237803500de 0x546392838c8153 0x22aa0f6c31d0ff9) (w 0x7fc429420b90f6 0x8d619d83370392 0x446b24251901e 0x23941e8427985ee))) (q (q (w 0xb6619b833508ce 0x2bfc13c42f79046 0xe9e1fb82f68627 0x18a41ddc0d50ec5) (w 0xc9c3d043c7904a 0xce419d89b287a3 0xce419b89ac883b 0x1076211841c8877)) (q (w 0x82e19b83350415 0x203a223c43b07a1 0x17241a4441d883a 0xcec19a89a08893) (w 0x11de0c087628897 0x4340c189550e81 0x11dc46144b38f42 0x89434083a7105a))))) (q (q (q (q (w 0x187e19087a10fce 0x112e41487a50895 0x3ca314c61f0839 0x125413c43bb8776) (w 0x9e4247800c8cab 0x1f9c15d844b09fa 0x20ac31482d91046 0x5341e3861f04a2)) (q (w 0x276c502891a801b 0xb661bb843a84a3 0x203c1288377904e 0x10ee006831f04a3) (w 0xdda225c31f0019 0x112c1bbc80f13e2 0x10ee15d843b09fe 0xaec27f831f06ed))) (q (q (w 0x12544174377801a 0x2d42da85bb114e 0x20b4414833b066a 0x10bc21d8481074e) (w 0xb64413842f1392 0x10be1bb844b101e 0x28e44de808d0cfd 0x209c252842f0856)) (q (w 0xddc225880f05b2 0x341e8800d0876 0x2341dd8824811b 0x1072046c339066a) (w 0xbdc04683778896 0x209c4f883c6811b 0x119c35f8ab1088e 0xddc18f880f09fa)))) (q (q (q (w 0x3615d800d011a 0x20ac23586e714c9 0x20b419d8337001a 0xc8c3fe400d874e) (w 0xc0c272408d801a 0x12ec407827b0202 0x1ff427e88fd0b72 0xea434e42f7801a)) (q (w 0x75c59e831d0692 0x1ff427e84a10cfe 0x109459d8377801a 0x257a17bc4fd05ee) (w 0xc741da880f013e 0xbdc26084cf06ee 0x203a04fc00d0ffa 0x1ff411a82f7863a))) (q (q (w 0x27c4158235801a 0x7b600681ec813f 0x343fe8323013d 0xdde19287a0813f) (w 0xcec19a87a51559 0x12cc11443a79052 0x97c18e8325101e 0x2341d3882f0fce)) (q (w 0x27e00687fd013e 0xcd407980d10ec5 0x1ff419287a10672 0x235c41143a7801a) (w 0x28cc1288177018a 0x10ac4f489f70682 0xc943d083a7104a 0xcd404f882d063a)))))) (q (q (q (q (q (w 0x1f9c00687fd066e 0x23411a409f811a 0x2922046c09f1056 0xb643d0409f884a) (w 0x203c00687fd064a 0x236046882703da 0xce419d8c4d0571 0xc0417b41ed811a)) (q (w 0x8d600687fd012e 0x1ff4105c20b06ed 0x123c4664251801a 0x1d0216cc36b04f2) (w 0x8d432b8783029e 0x119c55882950902 0x23fa11ac3350672 0x12c17a8623054e))) (q (q (w 0x125441781ed0972 0x8d441282790902 0x1f0419d82511046 0x1434046833d0672) (w 0x1ff423b837683db 0x7b63f381ed001a 0x2ab441784950bcd 0x21f429383f7105a)) (q (w 0x12e423285bb13be 0x23419c833b066a 0x1f9a11ac1ed1052 0x208c00687fd0416) (w 0x179c417420b846a 0x21f424085d90a4e 0x2ac42dd89df052a 0xcd423384b908ca)))) (q (q (q (w 0x20a404683390676 0xc8c105882503da 0x1792006c00d0ffa 0x160c1db866b0b92) (w 0x1f5c49f88e114da 0x16e450e82b505e2 0x1444c81eb0b62 0x8c40eb84fd000e)) (q (w 0x282c2cb89d4811b 0x226427e834512b2 0xd241fe89d483db 0x2340f68433130a) (w 0x8c40eb8005000e 0x172c2e48666811b 0x13f404686110a86 0x8c40eb889903d6))) (q (q (w 0x29b41c58348811b 0x8c418f824f0792 0x23427e8c111132 0x17942148a488417) (w 0x67c1db866b0b2e 0x7b4219423583d6 0x29b411a800b143a 0x8c418f824f144a)) (q (w 0x23427e8c111132 0xb3c2dc41ed8416 0x2562105c23109fa 0x7b411884fd059e) (w 0x8d40238432846b 0x13f453681f10416 0x11e00581ed0462 0xe142a8834313fd))))) (q (q (q (q (w 0x24fc1478a2312b2 0x13f4023805312be 0x7b4118889903d6 0xa5c0da861a808f) (w 0x13f418e819f042e 0x8c40f681d3011a 0x199c2e54053808e 0x14c0f584fd0a86)) (q (w 0x67a029c8990462 0xeda0e9c959052e 0x14c5128a6d0cd6 0x2340f6804703a6) (w 0x24b2023c4fd0462 0xd2459e82c90bda 0x24b2029c4fd14da 0x10cc0298a1d0d46))) (q (q (w 0xd941db800b02be 0x28941a48363070e 0x11c27e8a6d03e2 0x172421b85ea80a7) (w 0x13f40298a6d03e2 0x67c1d98a12811b 0x6c461785510056 0x2b22015c4fd0b12)) (q (w 0x10a4210802b07ee 0x11c5368a2511c2 0x23427e8053068a 0x22ac20387fe82bf) (w 0xc6c0b3863311c6 0xc8406281770bd2 0x28740a3847b162a 0x2a1c2a08bd106e6)))) (q (q (q (w 0x31941fb8d35126a 0x28941c888e10696 0xd140238a6d03e2 0x14c4ac827b12ae) (w 0x57c2e684fd0b62 0x114450e4147811a 0x11ec617855105a6 0x51c2c4802b0362)) (q (w 0x29b40f88a2511c2 0x14c4ac8345008e 0x14e0af808d09fa 0x14c00583e5076d) (w 0x13f40238a6d144a 0x13f433587cc80a7 0xd1c1f28392811b 0x11c27e895f011a))) (q (q (w 0x166c17883c8808f 0xd1c4ac89ff07ee 0x11c2b184fd068a 0x249c023408d80a6) (w 0x28444ff4147811a 0x14c02385630686 0x1b52023c147011a 0x592029c3490a86)) (q (w 0x58a034c069022a 0x1fd4418408d8ef6 0x60c02541478eca 0x1a240b2415f84d6) (w 0x29fc1d7802e833f 0x107c13984ba805f 0x247c4448cf483a7 0x236c61141ed8302))))))) (q (q (q (q (q (q (w 0x85e1d788f08417 0x186a11ac671071d 0x27a44fb424f89fa 0x1f6a128c42b1236) (w 0x62c16e4273830e 0xd240f88c4a851f 0x11fc2158046852b 0x2d8440e42a786e2)) (q (w 0xa54210847a856b 0x6841bc41f183e2 0x29b40238a1f1442 0x68627e82a703e2) (w 0x17f20f8c2f51075 0xa56006807100d6 0x34398803b0435 0xb3e19087ae8593))) (q (q (w 0x934170881d0592 0x28c1528bb9052a 0x30c16182bf0096 0xbd442f87d91016) (w 0x240423288e703e2 0xf6a164c09708d6 0x18120efc80b03be 0xb0c15f821b054a)) (q (w 0x9640ef824300ce 0x25c02588e704aa 0x202c3ec885f08ca 0x6345c541df801a) (w 0x1dc40c082ce831b 0x12c121823485bb 0x8d607083db08c2 0x14bc288837b0bb5)))) (q (q (q (w 0xd4238868e85e3 0x22441f182b1069e 0x3420884850906 0x67460087d08563) (w 0x24740b142f7832e 0x7b43b843358582 0x9c1b8823083db 0x259c4f04027854e)) (q (w 0x1d3c3918790854f 0xc7440588731002 0x1bf441d87af0ee2 0x31401080eb054e) (w 0x86013800510aa 0x125443a89ed0c45 0xdc40108b410902 0xa9e06782ce8043))) (q (q (w 0x1dc423086710586 0xc7401081b91016 0x125431188748043 0x21ec37943378902) (w 0x4ec09e86c68673 0x1ebc36281f28677 0x185412086f6867b 0x1ebc23386d10aaa)) (q (w 0x35fc3628791103a 0x4cc09d8101068f 0x4ee19181c90252 0x119c30a84cb0ee1) (w 0x1e4409987af0202 0x4a609d880b0252 0x13fc25283cb1165 0x2bc1bc8a330cc2))))) (q (q (q (q (w 0x11ba057c0b7016a 0x3a460f40b781c2 0x1e440c3877081d3 0x10c425d84d30267) (w 0x207418180970252 0xbe417d81ec8277 0x15940e4883b0f5e 0x202c18f89c90642)) (q (w 0x1c46885b9063a 0x4a421884bf0276 0x114c47c41ed8016 0x23440f6896b0b6a) (w 0x1c4fa84bb0276 0x4ee21881290016 0x1eba0f6c6e10a71 0x3841ed4363819e))) (q (q (w 0xdde213866a86e7 0x17da1c2c8fb1371 0x135449d89bf0b3a 0x31421c3c81d0982) (w 0xd2445d8b3d1396 0x1c5c4808675070e 0x89423582b910a6 0x12ec4fa81c91a96)) (q (w 0x140c43684bf0722 0x4a44e4831d0276 0x214c6a58684870f 0x2724436886709ea) (w 0xe1a1c5c13b0252 0xe4418e838b0646 0x233a1c3c129097e 0xe2e0e4886d1116)))) (q (q (q (w 0x202a1c3c377070d 0x7246a5838706da 0x4a41bb89c90276 0xe1e193836d903a) (w 0xe4e06781811851 0x1ebc40e813b0ee2 0x318c19e4387870e 0xdb41c38226867b)) (q (w 0x307a113c377070a 0x340c3b8436d8252 0x2f5c062836d1092 0x20ec23386150f5e) (w 0x1e421b6c321044e 0xdb43b881870fc6 0x25c43d7436d9026 0x10b4424831f0392))) (q (q (w 0x20ec233861506da 0x1a121b6c321044e 0x3440c0837797ae 0x13d443643858ee2) (w 0x21241c2883a870f 0x16121c2c7af044e 0x23bc0c9874f00c6 0xcf440582851076)) (q (w 0x4a41c2880b0ee2 0x4ec1b6881d044e 0x2c07442278f5e 0x3a6113842d0252) (w 0x1ebc3b880cf08ad 0x2074074880b050a 0x31a074c13b06da 0xc9c02c81c9129e)))))) (q (q (q (q (q (w 0x89e006817702ea 0x12a074c32501d1 0x3084424433d939a 0x3a452580c5094e) (w 0x4ec1b6881d0252 0x13f41f38c1081d3 0x272c1c5853310ce 0x202c005800700fe)) (q (w 0x1fe0e48059103a 0x4a623388e502a1 0x2c3a09dc0e70341 0xe165398c2d0812) (w 0xe141c5c0c31871 0x19c414280070392 0x202c15c899108c2 0x1e421c2c325064e))) (q (q (w 0xa3c139874f031a 0x1a0419381c900fe 0x1dc41c28325044a 0x30c161438585be) (w 0xe9e15d83270392 0x1a043b882730f21 0x6343a74273844a 0x1dc4525828f00fe)) (q (w 0x89434084a705be 0x7241c28849064a 0x21d203fc273064e 0x281c38683ef0892) (w 0xa3c2dd84fd0e9e 0x292c0e485b50b72 0x19c419383a702e6 0x89423086810e0e)))) (q (q (q (w 0x2c4073880b1092 0x1fc06280e50166 0x1fe07487710016 0x2cc2408a4d10e9) (w 0x1d3c0c688f712aa 0x292c22b87b704f6 0xc9c0e48849094e 0x2c63b883251016)) (q (w 0x5d40c681770679 0x72409080b101ce 0x9f436e40b1864e 0x1a4422d85e1069a) (w 0x120443a84a7059a 0x1c8c47b89551092 0x1c1c40587710fb2 0x9542338ab1044a))) (q (q (w 0x1640498461018e 0x202c0e482730162 0x2c0038325064e 0x20ec42f87d9013a) (w 0x52a03fc00d00fe 0x1fc28d409d8386 0x2c6391884880ff 0xc7c0e48235067a)) (q (w 0x2ce03f87af0302 0x117c22d84090249 0x212443a84810fda 0x1d3c3918955029e) (w 0x2274233817f1562 0x3a442a80b3103a 0x2ce3b8807f0f5e 0x19ac214844f0b69))))) (q (q (q (q (w 0x100c059880b052e 0x2124068866c81cb 0x1fdc3a741218e46 0x20ec18e881d0242) (w 0x604074885501ca 0x2cc405807f0f5e 0x1ba434240b38ee2 0x221403f87af0606)) (q (w 0x1ebc074831d103a 0x64c3a7817700fe 0xf3c3a740e58166 0x202c2b381218326) (w 0x1fc3d780b301ca 0x22143b981f282e7 0x3944058173103a 0x3a405981770ee2))) (q (q (w 0x1eba059c07f0f5e 0x15ac34240e58552 0x1ebc42a881d02e7 0xc74074807f031b) (w 0xc8c32b81c884e7 0x1ebc1548272851f 0x156c41d427380fe 0x5fc4fb83eb052f)) (q (w 0xd342018296869b 0x5fc139880b0ace 0x1fc3d787710e9e 0x159c62a8296869b) (w 0x1d3c0bf82731016 0xa5e03f87af0ee2 0x19ac08080c117bd 0x20ec45e8ae507d6)))) (q (q (q (w 0x2a0c26f80630d6e 0x212414b84f10902 0x2c3a7817f069a 0x1dc405980e910aa) (w 0x202c03f87af0ace 0x120411b40c184e6 0x202c03f87af0ace 0x3a442a80b304e6)) (q (w 0x30405880c1029e 0x221414283348163 0x5dc09080c1903a 0x9cc40585670162) (w 0x3a403f87af0166 0x22f431380128163 0x2a0c35b805b0d16 0x11ba059c00d09be))) (q (q (w 0x1fc3d780b11a3a 0x1fc0588d7f01d2 0x48603f87af0ace 0x3a403f8d7f0319) (w 0x2c4090880b063a 0x2c6006872880ff 0x180a090c00d0e29 0x34001418d801a)) (q (w 0x9ce00686088007 0x18fa14bc00d0c15 0x3434a4335801a 0xe1600685fc869b) (w 0x13321d3c00d0c01 0x345c443b3801a 0xf1e0068bba8777 0x2eca1e4c00d172d)))))))) (q (q (q (q (q (q (q (w 0x3448343cb801a 0xf4600686ec879f 0x19221f1c00d1999 0x3410d43e5801a) (w 0x2ee00680ba8437 0x198a08fc00d023d 0x344f343e7801a 0xff6006870887d7)) (q (w 0x4a063c00d018d 0x3403a4013801a 0x101e00685f280eb 0x2d9a1ccc00d0731) (w 0x3418b441d801a 0x109e00687c2862f 0x2a2214c00d13a1 0x2e4c230400d801a))) (q (q (w 0x202c0e480c30153 0xa94111826c885f 0x60435c8cf50096 0x70c0df83270f5e) (w 0x217c16182c1085e 0x185441d88670fb2 0x19c4112868108ce 0x202c153880b08c2)) (q (w 0x592136c31d037f 0xcec51042a78c5a 0xd2c273883a8677 0x1134502847913b6) (w 0x5f425f84bb0722 0xe2421587e30f22 0x10ac3f1879102fa 0x10040df4389818a)))) (q (q (q (w 0x27d43b8844d0762 0x4c44ce8bc30d8e 0xe243d780ed01d6 0x13fa076c0e90856) (w 0x2764226837104a2 0x3b419d8a3308fe 0xc9c1b140ed8856 0x202c13d84a30582)) (q (w 0x239c2dd8a1b0b66 0x120427f846508be 0xc3c1e7413190ce 0x117c04b85c70b8a) (w 0x1f640d088670c46 0x21d44fb83bd0902 0x21d20dfc2dd092a 0x33c40541318262))) (q (q (w 0x18543458013063a 0x217c23384610c4a 0x1b1c16780330fb2 0x1fc07681310042) (w 0xb743b884950902 0xfe44d84021837e 0xa4a098c26d063e 0x72423386150642)) (q (w 0x9e418e883b063e 0x4c601087710262 0x4c4329866b0099 0x3b4010847b0842) (w 0x31418f842e8043 0x21d2098c31d0042 0x16ec61e845f0bc6 0x9ec16185b50372))))) (q (q (q (q (w 0x1204232845711ce 0x8400880c504f2 0x4c6098831d1016 0x11d422f812508ad) (w 0x125443a80c50902 0xcf2092c80b0042 0x5dc5eb87af0322 0x13401080c509e2)) (q (w 0x20ec18f81c901da 0x8618e81250262 0x15f2076c15502a5 0x1f245af412582aa) (w 0x54e00589188263 0x18ea0c8c3f70f09 0x5fc05941bf82aa 0x7bc14f82d68167))) (q (q (w 0x1d3a0bfc5e50366 0x1ebc36286e91176 0x7be19181c90202 0x7bc136c93b0b4d) (w 0xc94212812d021a 0xfb419181c9063a 0x195c39941ef884a 0xfcc32b873e8527)) (q (w 0x97426442938526 0xa4c39a879f0eee 0xcc2149c1c9021a 0x1a2c32d81651a5a) (w 0xa7e23384610c2a 0xa4a160c3b1184d 0x169c2ff42cf810e 0x16403c82ce85af)))) (q (q (q (w 0xec425e84d30582 0x220a167c325063a 0x281416780490762 0xb3c09681ef01fe) (w 0x3fe005831d064a 0xd1a0f7c5a70f5d 0x4dc08083f70b4e 0x43449d83230392)) (q (w 0xc9408642cf826e 0x7be49d81ee85bb 0x20743c886eb0e9d 0x7244e681ef0b4e) (w 0x16403c8085010e 0xb0449d82dd07ee 0xd845534079859e 0x1a9a042c4d70686))) (q (q (w 0x10d4042801111b2 0x4b407f83b10016 0x27aa005c31d00f2 0x281433584b7088a) (w 0xec4043888307f2 0x13ea03cc12d026e 0x309a042c0e10d4a 0x1e61d8808700f2)) (q (w 0x2a8a043c8fb0c85 0x315c28089030856 0x13c1d8889b0ada 0x23a207fc0870092) (w 0x4f407f84ff13e2 0xe7a0f7c00b010e 0x328c42986a10aea 0x202c66e87fb052e)))))) (q (q (q (q (q (w 0x3643dc898d1012 0xb0615c86e501c2 0x185c09681011271 0x2c043813d08c2) (w 0xb3e03c81c901fe 0xa5c2958d850171 0x20643de88c90386 0x1dbc16ec711103a)) (q (w 0xb0416780d7019e 0x18544ef8165002e 0x7bc233846508de 0x404019849f07aa) (w 0x3fc1fb80790392 0xb060058087027a 0x1aac1ac80171129 0x96c00e86050176))) (q (q (w 0xa9414182231562 0x119c117852513e2 0x70c388846d12ca 0x1eac3cf87af03fe) (w 0x1e743d487970f5a 0x1e02111c4ff093e 0x74070871902f2 0x40411182c10196)) (q (w 0xcc00580790392 0x7bc09683f7026e 0x5e6043813d01fe 0xb7412dc2870589) (w 0x206440d806d0386 0x118433887191332 0x10a2141c46513be 0x206c3c78257060a)))) (q (q (q (w 0xb743c987d510ba 0xa0c06b80dd02b6 0x185c4ef817908b2 0x7bc23084650cb6) (w 0x88c16080cb1afe 0xcc1ea80ff07ee 0x40403c81c90016 0x21c09b813d025a)) (q (w 0x4b41fc817a8067 0x2a8a07fc087026e 0x108c2d481798812 0x226c2b684f31206) (w 0x72438882850f5a 0x1e74027810100f2 0x1e7c02483b10016 0x7be043813d026e))) (q (q (w 0x7bc022830b12c9 0x1e40e487770f3e 0x4dc09e812d0202 0x15520f7c0870066) (w 0x33743bf87fb0616 0x40403c80b70392 0x7bc07f813d025a 0xec401989e1003a)) (q (w 0x2de00580870092 0xd2c08081790109 0x740f780ff07d2 0x15b4481800b13c2) (w 0x1241d880b7009e 0x225a019c033010e 0x7bc01983f91482 0x1e4043810101fe))))) (q (q (q (q (w 0x345c6b6400b8016 0x279400581a50016 0x12621584ba8067 0x2fe2027c72301ed) (w 0x167c4e340798f4a 0x35422f845708ce 0x21e3f885de810b 0x1d8205bc9330eb9)) (q (w 0x6043b040f78f0e 0x204407b879e81ff 0xd4c20a83ea81ef 0xb5c233413d8f36) (w 0x184c19181c9021a 0x22c03e829282f3 0xfdc0bc407d80b2 0x1f6191807d064a))) (q (q (w 0x80a0bccc63068d 0xec17541ef8736 0x33c060420385d2 0x8842fc40c18ee2) (w 0xe1430242218612 0x95e1d780328447 0x119a141c4fd1439 0x2ada149c3530782)) (q (w 0x34ba160c3cd15fe 0xb02167c3cd15fe 0x58a167c2cf056e 0x237419742d78c5a) (w 0x2f0434242dd9376 0xc16293859485d3 0xc2639f81850f01 0x15540fb81fd0175)))) (q (q (q (w 0x7de230861705d6 0xbae3ca81850ea5 0x6163a681850f1d 0x1a62185c4fd1555) (w 0xd7c3c8431f874e 0x24c4ca804c8663 0x11f4523847e8127 0x324420582ea8677)) (q (w 0x5d40938077092a 0x1de222848102ee 0x149c311818b0ea5 0x8c29180f9092a) (w 0x22c4240807700f6 0x3ac1b8833b08fe 0xc0c39f4077800e 0xcf64e6818b096a))) (q (q (w 0x5dc07c8723162a 0x1419080070282 0x2ec419381c9009a 0xdc423f842b02e2) (w 0xcda0a0c0eb00ee 0x2c5429389cd0b2a 0x22c04981c90a46 0x5d4193807b0046)) (q (w 0x140bb80770282 0x8e1b888b101d6 0x1de4fb84d10d79 0x273412481f51181) (w 0x118432d8077162a 0x1de4fb805902ee 0x72402c83250f25 0x2c544e683210112))))))) (q (q (q (q (q (w 0x118432d8493140a 0x251404481c900ee 0x8c03d8177004a 0x22e465240778d7a) (w 0x12544e685d10b2a 0x2ef42788b150902 0x1ee11286f102ee 0x2260c287110611)) (q (w 0x49c03d83670675 0x1c07c8a0f0112 0x40419083250196 0x1dc19381c902ea) (w 0x1e011817701d6 0xc400281271825 0x1c34e8bb102ea 0xc9c0118501000a))) (q (q (w 0x5dc07580770642 0x160758177141e 0x1e0758177141d 0xcb415f82e10e7d) (w 0x4fa03bc2450316 0x19403b824b0316 0x196c11286810196 0xc94032c4610ce2)) (q (w 0x273407c83210046 0x28c40918b150392 0x1c0bb800501d6 0x1c8c1094005864e) (w 0x160028007821a 0xbaa011c0e71889 0x14c464881bd09c6 0x1304267834111f6)))) (q (q (q (w 0x1de07c817709e2 0x123c03dcc910061 0x28ec49d8a3b00ee 0x1b240c380f880ef) (w 0x1403b8137024e 0x1cb406540778046 0x49c19285ad0d92 0x8c0028101026e)) (q (w 0x1ea011c0770856 0x1dc20f802311de 0x16aa011c00702ee 0x2d3419e40779276) (w 0x7240bb8a1705a2 0x25ec5de407b864e 0x27dc20184f1009a 0x8c03d81770062))) (q (q (w 0x1ee0c5873e8047 0x6ac0c388f7001d 0x199400281af035a 0xffc4fb80f91922) (w 0x97c4c440058046 0x1e4412f84b4801f 0x24ec07c8405030e 0xc9c0e48325009e)) (q (w 0x432002c023000a 0x16aa011c0050e46 0x5f43cf404f9afa 0x8c10940898f02) (w 0x17242da4005800a 0x4423c40238842 0x176a045c9d706c2 0xa7417c40938b7a))))) (q (q (q (q (w 0x3ae2c685dc81cf 0x160028321000d 0x1e4cd892f08c9 0x3e619a864106b9) (w 0x2bfc15083451211 0x6400d80b88247 0xec01e8852826f 0x5c614a8bb88283)) (q (w 0x16820c2c1cd0391 0x70c4da82c504f6 0x62e26f8858830f 0x239c48b8087067d) (w 0x5040b240879126 0x6b6139864a8357 0x62e48b80870315 0x2052074c0e90d8d))) (q (q (w 0x20e3d387470106 0x9320d7c3a71a21 0x1dfa0dec199032e 0x31416b41cd826a) (w 0x34c3cf429d8d02 0xb4606987fa8543 0x81a14cc0e10531 0xa5c36742d7947a)) (q (w 0x1cc40e442eb89f2 0x13dc3e543098646 0x582193c2970d9e 0x123436e432d8e46) (w 0x12c20585dd061e 0x1c1c3de8761012e 0x2edc41085bd044a 0x162c28684610d16)))) (w 0x66b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,1761313),(3,4464580496829645774886),(4,9187564043223227007144),(5,14698537099),(6,2312449737668424247267662166745110),(7,7583785007),(8,14161666199),(9,435608955238972847603523157626364794945546),(14,14362787926),(16,1080982120619196528),(17,1121514519010885746),(19,1058472920454586482),(20,995413179554685074),(21,2765619115073187683853327991137435515696070770),(22,10551893420373096783894),(23,1080993118353580239),(24,10470162465),(25,8670960626971927199878),(32,1080966169043001376),(33,102265050841121),(34,1040418382992457758),(35,129208120197234),(36,990912328974418034),(37,393248),(38,995415378846400626),(39,65892287042749350055206967),(40,986406528108871734),(41,75264155639666801374576808),(42,117659959279639),(43,1080950775141892126),(46,23878314290927109606203414),(50,4665464296357835649648950910394393),(52,10551947481160811274251),(58,193132550029904561722414415878),(59,6862891420187701469210),(60,517972787999858726),(61,837748699420696601),(62,7637789816662229311548),(63,16107331696),(65,8043618172539138613338),(66,4464630028179209642009),(67,127243907144467899847467030),(68,837756402578964513),(69,118761685901513),(70,270233571908861974),(71,13892829217),(72,927828394523099279),(73,1693419988063158360),(75,491552),(76,119309226369078),(77,11437945196086341066790),(78,11437445244293988343833),(79,1121520566727778418),(84,3691298838),(87,8486488680432690946162),(88,264949393471234821048244518918),(89,19109680905700217567891961347043409937),(91,11806997173349867716638),(92,517972787932479526),(93,247605841542286926641138581510),(94,508950190682718225),(95,460562359671187540424050270239),(96,594277112176858300195044327455),(97,8855473083357954695207),(99,8782530964222715566986650928168974),(101,12214255649),(105,483360),(114,131951999451169),(115,465521978768795551508016021619),(116,1080984316354281584),(117,114861826256151610177495100),(118,981886983817388059),(119,968389382498607239),(121,47834259308566),(122,4169428061659701968918),(123,86445796998760752275210287),(124,252569994259112268749202841606),(125,981871590655082529),(126,66528171884636),(127,102258473967647),(132,594280738806936846278479700010),(133,1053928081825472543),(134,10604478497),(140,50583642456090),(141,1396172513025007638),(143,222846737750257574251306500102),(144,14942407690241203429452),(145,75264155653179249926963314),(146,100059249369111),(148,247615514129584102420701659150),(149,8486497688185728516296),(152,136905372205213),(153,131951865233441),(154,12215099446),(155,517972787932028935),(156,1035914779405205551),(157,8671010164365583343730),(158,3813583975953095399874167421898407295639011343),(159,8486322008206566809616),(160,58830448975883),(161,132506923581645),(163,10552501493737053216794),(165,1396163716931960857),(166,343),(167,14496800913),(168,6774572423133787505700802631188494),(169,4462669911486872341406305186078859),(175,7583555601),(176,14362820694),(177,1288047087694594070),(178,1288047087694594062),(179,1288047087694561294),(180,1288046537603203086),(181,7969961829223347151006),(183,1117005965138223182),(184,247611886060695529794364915727),(185,824208763547549727),(188,8855274911783164182575),(189,86871888756769),(191,5030631863351263253268440619827315),(194,1121523314097201198),(195,7261870192064704909931283600498710),(196,827030392408698226813874462737),(197,1042420474522404676952757035030),(198,1787947744971800582),(200,1121528813803200626),(207,216190376380416014),(208,1058472920454709362),(209,8634062631926278717554),(210,124804368777350),(211,1085496717511073962),(212,14905419600110310195234),(213,86442144147048117584379915),(214,1328580582980009990),(215,252563344724350982228952563718),(219,194621209362531),(222,166029410197518),(223,62266542601536204991356950),(228,1425454),(229,10847144907794660253702),(230,12214255644),(231,1116994968142667834),(233,8486488680436583743642),(234,131955691208848),(236,1396146124410445865),(239,8855256872088571740191),(240,175925820121117),(242,927828394321231905),(243,75264524655623515695136942),(246,15053047625036465766440),(247,13355924648407215857675),(248,1080977165501456416),(249,270246216292581401),(251,247606143921333798935885725702),(253,62678270173213),(257,1414163272303001611),(258,247606446115881703097323814922),(259,93702598165046504173453352),(260,10994736881380184383498),(261,569514684466311547505743290383),(263,132505781616656),(264,29058621472),(265,10604380193),(267,8670956121173276180594),(268,136905372786802),(269,14351814606019314769930),(272,14020939676883748233242),(273,247603725516224686323537100806),(274,413),(275,39555389699240286043962857525161479241204752457746),(276,3959816224),(277,86441553765684210439553055),(278,4464630027629118283801),(279,463901001343385614),(280,1058472919313989746),(281,9187564043223831101620),(282,391843407305375775),(283,517963990832963606),(284,1080993118353334442),(285,16108069005),(287,777520040665260331767813251119),(295,9150643533478043730034),(296,1058466873409724530),(299,1058466873409659014),(301,11437499269896189689875),(304,34155954825249060334985233),(310,837755300181565472),(311,9187564043225642967215),(312,11437819058456222810136),(313,1823976541990764550),(314,175929444237359),(315,136903090495645),(316,127008090284239),(321,71032915243979706371031154),(324,11289668611578937106450),(325,282280554095039643588122443794),(326,11289920815357093109778),(327,12281184273),(328,102816485367922),(329,463918595677175822),(330,14351922699557398528015),(331,1841990940500246534),(332,8080493622094966546455),(333,837769598330101906),(334,1445738495661563930),(335,2176931999320511864846),(336,102265184845854),(339,1860004240370647054),(340,131948911796255),(341,1558296054712582170),(342,9663946783),(343,9187564045424867795058),(344,31608697296444705490859237808514012121835503763462),(345,1080992564033462302),(346,1441283834637058080),(348,416),(352,9187577559523090161840),(355,136903090692231),(356,8855473096556791848992),(357,9187564043226314375342),(358,1540279456911376406),(359,9187564043225575891120),(360,102266795638816),(362,75264487744115471537471603),(363,51509653890049695051188111275354030114),(364,127008023109774),(365,4026925088),(366,4243021385370123370522),(369,265742616732360726),(370,29058531360),(372,14905793425268197957666),(373,34458297014635613919461382),(375,262173),(376,113652235457531251960594505),(377,2176927492972508094490),(378,7583686688),(379,1612415116274950179),(386,15637291056),(387,1414162722278776874),(388,824202164665835546),(389,71032952232041246404968562),(393,1121523315238363340),(394,1540278906820018198),(395,3189129079498501617188107814150684140422447110),(396,1049459124130234482),(397,132501754732559),(399,1472695771055865862),(403,20106906175825391814368880318832787462),(406,102265118662742),(408,1117024659453141020),(410,74962293187184313057624096),(412,43435407302687),(415,1540279456911474710),(422,1837523629186318408),(423,1558295504352788506),(429,12027664488512367419398),(438,1080984319642722416),(441,391843406298734606),(442,183623744045070),(443,824202164665835542),(444,1017933926738837618),(451,8855491060922825105507),(453,6288141257870824574615141059321903),(454,183623744012302),(455,1396163716931960863),(457,517946396431867929),(460,156546838469044241108743050036489664741382),(462,4243233072146943696927),(464,12175328513094859710474),(465,7584178223),(467,1769933346462318598),(469,79168125919256),(470,1062978718434410635),(473,30226576990133590396829724),(476,128656686538890),(477,36574175498453280274939938),(482,113813212414094),(483,14942272545964605792262),(484,36574323090422466678685730),(485,255045873156951779398740230154),(486,1121528813870227632),(487,299613227610234533879222730786),(488,33853944816845430664527916),(489,136903896195232),(492,481918149437308975),(493,17594266599438),(494,14508844000472858901004302),(495,216190376380383246),(496,85214298890254),(497,62476170260689333168994633920605913122),(498,14942074387581001416719),(499,34456525915544701768908806),(501,1825612476385536330874805383479311),(502,16174973135),(510,36574175457913735997775906),(513,118761148645533),(515,299615645646413261468437119010),(517,8121114712),(518,517967839459205205),(519,7600878292668978028559),(522,12618090908207934595091),(523,4243215057748501389391),(524,12470404365078758055954),(525,12470512451469814947858),(526,143617366974359995321851920390),(528,118211795902578),(530,120410819158130),(531,7707615265637448891231962543915036),(533,120410953375858),(535,8855473083362115977238),(536,120410684416114),(538,8080637785666051260531),(550,121510733488343),(555,3691397142),(557,47832447205401),(559,8121122904),(560,432),(562,420),(563,428),(564,32342123373969347006685210),(565,424),(567,17594266632214),(569,1085493968530759794),(589,93698613920561149874987046),(590,1044962122311327951),(592,1017933924591100018),(597,3959832618),(598,108202698242195238399959087),(599,3394610782212584783901),(600,7584178280),(602,491568),(609,10551893420373029634070),(610,63779258458189),(621,14698143901),(622,856757880895007686586643243027),(623,12618090910408166268950),(624,86446239720617418101612558),(625,66528171753532),(626,32989308665882),(628,63778922659872),(629,62129588420650),(630,7584178224),(635,194620672491619),(637,10551929453568162258970),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(652,62126366777376),(654,517972787932512298),(655,8892384606801786233038),(656,986407629835854027),(665,463901001410535438),(666,66528037503049),(669,13282196226605859799080),(675,1121528812863561843),(676,3959685149),(677,1085494518957547689),(678,3991996744684384869592982791661288652735299618),(679,1504261105521385486),(682,32989308600346),(683,25840603807761),(684,986405980031524979),(691,3691241495),(693,409860004838113311),(699,202317723664401),(701,886437612163849164542370693178),(703,277331515939638287204440408098),(707,1085496168627437740),(723,62126433886240),(725,517946946456313882),(727,1080990362527227992),(730,134154512908402),(731,66528037625944),(736,1630431714076123171),(737,136903090487329),(740,136905641074802),(741,9187537018878160076914),(743,75264524642109967363121334),(745,134704335847539),(746,38386042735230309766337391595998986354),(754,136355549880488),(756,1058472916629209118),(765,86446239720617418101612566),(770,14315123789751604543522),(771,63225878470678),(774,15089887040847405711394),(775,175925081931805),(776,9187577556224219463794),(778,3514655),(779,3547451),(780,968389382498762887),(785,8121024600),(790,3383583),(794,69823804979453883109982376),(795,355801964828901393),(796,14499591230488700059682),(798,3187043),(802,3186983),(806,3186987),(810,136904701567183),(811,3154378769),(812,103372345032980684209872918),(813,3547439),(815,3186995),(820,8486475169637500305608),(822,409860003831472150),(824,3547447),(825,3383611),(826,3416379),(827,98967590625448),(828,409845160357371918),(829,86445058993852977741291542),(830,792729752825872427),(833,481935193209561117),(834,1499182),(835,100610615795727),(837,3547457),(838,56628540227631),(841,1116958681976791063),(843,1302574),(846,8670987639222433071242),(847,3318099),(852,2914918847612801204238),(854,1396179110094872614),(856,3383639),(857,1657386792527921199),(860,10551893412126692392977),(861,1288055334031769617),(863,3514715),(864,1504258906229694478),(865,792727004046802990),(867,1080944184179867760),(869,1116972981198831736),(875,1666395090622799925),(876,827035228664883611583922954254),(879,409860003831472142),(881,1441252493656293408),(882,3416427),(883,3481963),(884,2213820975621899239441),(885,2176931990524217401358),(890,8634067138824910782578),(891,10551803340134145040398),(892,2028471242300489109506482273075206),(893,9187564045425672847533),(895,136902620717201),(896,3449203),(897,66499000725604620498813086),(898,396364600662482975),(901,113254932422687),(903,62129588371516),(905,927828394320977935),(909,846853145309220564802562342919),(910,202317723697199),(911,1080993118353596618),(912,1693419988063019033),(913,14429692049),(915,1121523315976634537),(917,517964540790104090),(919,517976086736068650),(920,355810211233259546),(924,9150638968851158327395),(930,8670956116774760177821),(936,409868250168680467),(942,1441254145943535646),(947,136905574195431),(949,517973337956999210),(956,247723820377620494),(958,9150666053128802877545),(964,10551749296938616569873),(965,12618117929805699014681),(972,1842027227269890082),(973,103367400792108542871592982),(984,321),(987,3154321425),(989,819735405792378934),(991,837749804301860922),(995,927821796849270862),(996,16175046813),(999,247724370334834713),(1001,70730646787462470421659686),(1003,98968060395688),(1006,1121528813870399702),(1008,238047421792273),(1010,15089945614031377539106),(1012,927789357228875799),(1013,183632065585166),(1014,12618117929806504124441),(1015,13208413748962376736809),(1017,10551929453568162258958),(1033,1531950),(1039,136905372688544),(1054,7505070978810781986970028349177906),(1056,8043744286519219970071),(1057,1666451723256750181),(1058,1080993112984207494),(1059,14362001441),(1061,1445673074652561430),(1062,1414180314733232159),(1063,113648177664750485792235550),(1065,58830449360938),(1067,63779258589244),(1072,7505070978810781734718419558088734),(1074,104576031409769848825667615),(1076,2312442300355490579888528234397719),(1079,282284484801080869710603763744),(1083,2312442301262406305528384630046738),(1084,986407080079966322),(1087,196819561537571),(1088,15053083657681976754216),(1090,8855419042361449373723),(1091,3383655),(1094,409870999954382877),(1095,517946396431958042),(1100,1058473471284658290),(1103,8486484160886587252763),(1104,1058466322848489614),(1105,52592516170115938961801238),(1106,247724369865023502),(1108,3481959),(1110,1058466873409265803),(1111,13577884589029197217822),(1113,1058466873409683663),(1114,10670751777),(1115,14564360395),(1116,202317723689007),(1118,3547423),(1119,11142297321521979711530),(1121,175929444130848),(1122,846820508149126327687409426454),(1123,32342123247850964247633937),(1125,1080977165501472815),(1127,11142315338119512449038),(1129,21475319856),(1130,175924612169745),(1135,1040449725315334286),(1138,3514703),(1139,3449143),(1141,113260301500449),(1142,128649974259743),(1143,120407261946010),(1145,2580767),(1146,1121523865061326963),(1149,14832853199),(1152,3481903),(1154,183632065585222),(1156,69823546729544850863652978),(1157,3383607),(1159,981884780364947479),(1160,8043708259925788049435),(1161,1017933926604423282),(1162,1017931725836279922),(1168,113648177664750485859344414),(1169,3416445),(1170,986407080079843475),(1172,1117016966630621298),(1173,120410953326706),(1174,9150643533480191475826),(1176,65894058065325255209631776),(1179,8855364983772758269967),(1181,12483526717),(1182,644071375254183978),(1184,8486322015906839584791),(1185,1035930179346415677),(1187,128653330300989),(1188,1540347076943732758),(1189,100612897726496),(1190,120409073909917),(1191,777520040665255825968759955489),(1192,3154452512),(1193,8633787858466026315806),(1194,16711393425),(1196,124259109585010),(1197,121509457936414),(1198,3481969),(1200,8117553800061971415155),(1201,927827290380279867),(1202,481918149437284378),(1204,981863889644036127),(1206,8043618185727237677083),(1207,63777848918048),(1209,8486484158686758821927),(1210,16711753843),(1211,1116979574979878942),(1212,16175014103),(1214,3800385095994014294027),(1215,11437373171306787553299),(1216,113260167282749),(1217,1058472916428152946),(1219,986399381619105906),(1220,483376),(1221,8634112156672665083962),(1222,8634112154473641828406),(1223,1116979576859156510),(1224,3416435),(1225,14905446625006609326090),(1227,1666398390298755122),(1228,17044175241230),(1232,13208332681418425950255),(1233,1058466323318284403),(1234,126450682568733),(1235,129207784136843),(1237,1080950781652107297),(1239,8855148803294063091727),(1242,108202661326189092844003375),(1243,136350046027809),(1248,86447051521488350528536663),(1249,508966135547691040),(1250,12483526688),(1252,1058466323049865370),(1253,131953073455153),(1254,131951059410991),(1255,1711429987989159996),(1257,3209949659201842389006),(1262,202317723689008),(1263,3449191),(1265,1121516718302773363),(1266,120960977551507),(1271,990912325082046578),(1272,8338914727845095194738),(1273,118211594494102),(1274,120410617782426),(1275,14564384972),(1276,12281847840),(1277,7600878300365559554063),(1278,16711885004),(1281,1121523865396904051),(1282,14832853192),(1283,1693419988130127897),(1284,71032915275520298536501362),(1286,226506979508272),(1288,1974484),(1289,71032952232058840738758770),(1296,986406526230118514),(1299,71032878391039900127920242),(1300,968384431541944434),(1301,916150591327488634579128811570),(1302,1116972981198831730),(1303,1035858154019414040),(1307,990912328974811250),(1311,6715263390866586460175),(1313,9187564043225643245683),(1314,1058473471284396146),(1318,945853786403782744),(1328,21475098653),(1330,1630365194696540234),(1331,12765628834200219279389),(1334,129207784546474),(1336,64987548258139110620332170),(1337,1040449725517127830),(1346,202317723697169),(1356,120410080870554),(1365,8560329705972183711912),(1368,3514711),(1369,117659958239255),(1370,708168201471382084932696539167),(1371,1121530463808970968),(1384,8560329705974331457736),(1386,7302553858654636807934968194465862),(1387,13577348635934797389872),(1390,1396163716932059167),(1391,202317723664461),(1393,127000640020519),(1405,1080993118353457354),(1407,136903762043084),(1414,1666466567536140370),(1416,29922832695026112912244742),(1418,132505916858528),(1421,1040450275608289415),(1427,1058466873409249419),(1429,916177787583101432530488442964),(1430,1085496717980950733),(1431,1630361895557636173),(1432,13318999609771288756258),(1437,1058470172011749515),(1438,127008761258150),(1440,1040450275608019079),(1444,1974473),(1447,175929444229161),(1449,8560329705974532849870),(1451,86441553801713007995387935),(1454,1810649),(1455,136905372696736),(1456,21475319840),(1463,127008761233513),(1464,108208048433055081739894822),(1467,1040445326933483655),(1468,8892371093803612315831),(1471,1044962121035997319),(1491,1117010367546597430),(1493,1085496717980688557),(1495,968387732626915470),(1499,21475270688),(1500,14315123789751940145186),(1502,14832697501),(1503,175925820301344),(1504,14905419600110645796898),(1509,111829881547431942942285874),(1511,16712081625),(1513,544998782736490528),(1515,355810211233259542),(1518,837701420219359255),(1524,837769590141607959),(1525,127008761233447),(1526,13651113095330338922551),(1529,109411771653782901061181479),(1535,98416425255046),(1549,175929444229167),(1553,8486430115490425069607),(1554,1040455773166624934),(1556,517946396431876118),(1557,1040449725651321031),(1558,69823804979453883109982342),(1559,9150666051479267508390),(1561,129204025663563),(1564,1396179110363324454),(1565,8707921672960638042284),(1571,127008760782983),(1572,206716307136616),(1580,119860659699728),(1584,708163969013848120573620240416),(1590,810742502202261534),(1595,4464639043075850993704),(1604,119860257620124),(1606,7969961829223346978962),(1608,1736849),(1612,1121528814205984944),(1615,12765628834750780792858),(1619,1121523315976298665),(1620,226507516444776),(1625,121510599254173),(1627,614088082921593175562328817784),(1629,1116992770998689846),(1631,1693419988130340967),(1634,103367622207080622914215958),(1637,8486430102296889712670),(1639,1396179110363324438),(1645,117651435413527),(1647,118761685925911),(1650,963872585442344983),(1651,1035883993079472151),(1653,1035926881885814886),(1654,9150620988537844391975),(1663,126454441230369),(1665,86441406191725022686732313),(1668,747805852612901954708832616486),(1673,891425031574052344718489354278),(1675,1058466873409659027),(1680,1010267275345448851108805279782),(1682,487304290122605574901487157182466651111458),(1687,1121528813870317752),(1689,1441283832623259680),(1695,1080992567254687822),(1696,111829881506892948957519927),(1698,108203104088588605979025455),(1699,113648177709826069249294394),(1700,777501306705948902544131424303),(1701,8855491099955487432747),(1702,594281947880267327916027805710),(1703,7600896314764337471503),(1704,8670956114573656211590),(1705,1116958684124274711),(1712,9150666051479267893455),(1720,614090803558139162038822322310),(1721,11585046203638290464813),(1724,1117010367815032890),(1725,16175046875),(1728,1053959968669909081),(1729,8486484144393913065499),(1735,1360149213027319846),(1738,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b44e285670269 0x45c39881c90646 0x10141564335866a 0xf9a19ac335066f) (w 0xf6c237845700de 0x2edc19187fb0ace 0x185403484610d16 0x1c8c672433b88ce)) (q (w 0x2f5c32b84e10e7e 0x185419d81c900e6 0xcd619a815508ce 0x78609a81e10efd) (w 0x724191833b8ace 0x1a2c19a866d0456 0xcdc23384610c2a 0xcd60c087688457))) (q (q (w 0xb8a107c657041d 0x7241918803121e 0x8ac40a8335041e 0x8ae1c98774841f) (w 0x208219ec7ed0ec1 0xa941f343418816 0x11bc22b805b00be 0x1d9202fc09707b6)) (q (w 0xc0c0b987ff03e6 0x83c0aa88111222 0x24ec04641f387ee 0xfdc419434381da) (w 0xab20f9c1f3041e 0x7cc107870b07f6 0x83e08b830883e7 0x202a1a3c3a10ea1)))) (q (q (q (w 0xe62060c1f30182 0xdd400a83810952 0x9ac04a86b90aee 0x44411286f100c6) (w 0x2564fc881c802b 0x1c8c0a3435983e6 0x258c19181c90e26 0x1b7c30a868b0dc6)) (q (w 0x45c0aa846708c2 0x7cc1ac820f1076 0x3314196867a841f 0x2ac439f87610ace) (w 0x2074233815f0c2a 0xcea196c8210ff6 0xcb4230866d0d16 0x1b8a196c1f3041e))) (q (q (w 0x1a2c42a88150606 0x243c667433b88c2 0x1184338833b1006 0xcb60f9832d102a) (w 0xd62147c28f0e7d 0x252c42a417382e6 0x5ce0f9835902e6 0xfe439f40c18182)) (q (w 0x3041aec15f06b3 0x2d5c0e640c1865a 0x16418082d902c2 0x118436f8097117a) (w 0x5cc19680c105b3 0x31640af88548183 0x3060f9832d0182 0xcb606081f30551))))) (q (q (q (q (w 0x3e21afc155136d 0x5a41bd801b0906 0x22f426180f3046e 0x1afc1a783bf08c2) (w 0x6e395841108ce 0x924467803f064d 0x6c0ad80df01b2 0xd7c19181c904be)) (q (w 0x26441a788431b2a 0x119c15c865b0d7e 0x1d8408b841108c2 0x144238181065a) (w 0x6043b4850d0182 0x181c3b040d98182 0x1442380e10302 0x30406c80f98196))) (q (q (w 0x19b42b3880a8183 0x207444288550612 0x205206cc1f31076 0x83c19d416981a6) (w 0x3740d6420f83e6 0x1d4443b8457040e 0xbd41cb826504d2 0x1fec40d804b065e)) (q (w 0x1a4338868b102e 0x1b942e08461117a 0x159c40441ad8572 0x106c07081e0864f) (w 0x1d4421e82970d5e 0xc9c1cb8865193e 0x45c36f866d00de 0x1a2c03485c1035a)))) (q (q (q (w 0x119c35f8461117a 0x5a449882b90dca 0x55406c8047041e 0x1642034c0c10a1a) (w 0x207206cc5070a12 0x1a40f9816986ba 0x4d42a4877e835b 0x1a416c81ac83c3)) (q (w 0x20446f41ad82e6 0x72406288410e8e 0x200c17a82e302be 0x5cc0d6881510aa) (w 0x3fc034c1f300d2 0x23b423488ea8103 0x45c02383230392 0x55400288470102))) (q (q (w 0x6043b480690182 0x94c33e40c180d2 0x1a2c18188d30aaa 0x5ce02c811708c2) (w 0x6e40b9800f0391 0x45c4cc82a9071e 0x211c06580e10102 0x30400284610ce2)) (q (w 0x6043b481f300d2 0xfe4156400f80d2 0x3e00780690103 0x17d42fb8bb70afd) (w 0x18bc31689230d02 0x306139865080d3 0xc620b9c1010611 0xb4c5ff8a45134e)))))) (q (q (q (q (q (w 0x13f40d0802706f2 0x6e60708c28835b 0x12da043c0e1010d 0x2de45028a11083e) (w 0x249465b41f392f2 0x83e1d483b513ee 0x11f4082829d0dc5 0x134c1b287951276)) (q (w 0xa76410800f140a 0x1cc340862d0ded 0xc8c18081c90dc6 0x1b2c14e8b270f2a) (w 0x3c41089251636 0x1a0403982a6853b 0xc0c19186e30392 0xa7422684bd0202))) (q (q (w 0x208410781f310ea 0x2f5a107c00f107e 0x2de43e38a7119be 0xed44fb89251636) (w 0xc8c0f981c90752 0x134c49d84e283e7 0x5cc25e429d8982 0x2320b9c811053a)) (q (w 0x24ec23e8105018a 0x134c22683650662 0x5e2046c00f140a 0x24ec19181c90b4e) (w 0x5e658d8845164e 0x27940bc848117a5 0x7cc0aa8173011a 0x35c2046c00f041e)))) (q (q (q (w 0x249458d8d51034a 0x2341d483b513ee 0x2f5a046c00f03e6 0x5ce0b0883f1aa6) (w 0xa7425e81010e61 0xc0c37441799022 0x40420287310e86 0x7240bc8d7b097a)) (q (w 0x33945eb41798646 0xc8c0e4881102aa 0x23941ba41a5811a 0x1d920f9c07308ce) (w 0x10143a1825d13a6 0x7cc107c1550636 0x7240b981790722 0x3c04681610646))) (q (q (w 0x5e612f877082e7 0x7245eb829f01a2 0x2340b086870646 0x20ea046c1a502e6) (w 0x5cc0d2808d1296 0x123c20f8702811b 0x2032068cd7b1422 0x2ad20b9c8210456)) (q (w 0x1d84043822d0c62 0x35ec0b087fb039e 0x55404680d102e6 0x6e43bf4087801e) (w 0x98c1338068834b 0x103c39e81650dd6 0xb743dc85bd080a 0x162c49d81a5020a))))) (q (q (q (q (w 0x4d466d82e280d3 0x5840b9808700d2 0x554007855301a2 0x34c4104069811a) (w 0x2cac21c8c90810f 0x1cfc36786af09ee 0x16f4380830d0fca 0x119404b804b02be)) (q (w 0x127c40b87bd103a 0x154c0348087001e 0x1a606984590a1a 0x514068c28707d5) (w 0x271423783db08ae 0x1ef440887fb01c2 0x3841714105893e 0x1a40b0810503c2))) (q (q (w 0x1aa2034c00f011a 0x109408084b70722 0x1cc6bd8a111226 0xc8c0e4820f09fa) (w 0x3c03481ad02c2 0x1c7c014892c811b 0x30ea014c4fd099e 0x2cf4617802b0362)) (q (w 0x21141d481d70462 0x13f425081ad0d3a 0xa459d802b8646 0x3c0d684a1011a) (w 0xa0a046c06909fa 0x13f448984251306 0x1cfa0afca11020b 0x204440e80bd1922)))) (q (q (q (w 0x27141718134817b 0xa64082815f017a 0x23427e89f102c2 0x5fa034c00f00d2) (w 0x22cc0088d1707ee 0x23ec01981d716fe 0x1640cf4011875e 0xfdc5bb89cb07d2)) (q (w 0x12f41fc836f0202 0x1a41d788fb0066 0xa041f14069801e 0x1c1c2de85a5081a) (w 0x2362328701044a 0x1a1c0fa825f0491 0x13cc19185690392 0x2d3c2fa8571011a))) (q (q (w 0x118434087170cb6 0xc0c2de84e3044a 0x211c4db87710eb2 0x140aa83370302) (w 0x6043b088eb00d2 0x1a2046c06902aa 0x32c070860701fe 0x1a40028847011a)) (q (w 0x384451873e811b 0x32c1fc8b770202 0xebc0088033097a 0x60c0028847011a) (w 0x1a40aa810d09a6 0x2fac1c74011801e 0x119407988e70696 0x211c14c80cb09fa))))))) (q (q (q (q (q (q (w 0xac1418409000a 0x134c4f78b27066e 0x3c0aa8069021a 0x138c6a440118022) (w 0x118430b83230392 0x1a12015c93b02aa 0x3740b340699a9e 0x4045108160811b)) (q (w 0x2f5c3988235018a 0x72a05ec8110ff6 0x1abc322871b04ea 0x99413487e50c0a) (w 0x2ac41128681096a 0x363c3ec40ff88ce 0x3345eb415f832e 0xc8c17481c904e6))) (q (q (w 0x43c3ba8bbf0452 0x208441f83090226 0x89434088630fbe 0x1304269802a819b) (w 0x1a12015c00f0022 0x83c0e4410f8636 0xf6c2318323071a 0x119c4728155021e)) (q (w 0x149c11287070126 0xac28f816115a2 0x4428180cd1692 0x1c8c389402b801e) (w 0x18540aa8167037e 0x2d84020409388ce 0xac19180cd8392 0x2422015c2250d02)))) (q (q (q (w 0x43e26784d1089a 0x44e5a481a31421 0xc8c0e482110081 0xac00884610226) (w 0x4b41dc402b801e 0x134c27888ef12c2 0x440078155021a 0x4b6015800502ee)) (q (w 0x97c64887131a99 0x60c19181c901ca 0x43426986f5066e 0x554007802b025a) (w 0x4b61fb802b8022 0xfe438e85730e99 0xc8c34080cc82cf 0x722066c12d044a))) (q (q (w 0x89419186f102ce 0xcdc0c181810ee2 0xae008802b019a 0x11bc3de80d11021) (w 0x514303845707b6 0x127c4e281350ace 0x44a066c02b001e 0x34600780cd0022)) (q (w 0xa32089c56705c5 0x197c10381cb0002 0xc3c13486050c8a 0x12c197886f176e) (w 0x205c3de87fb017a 0x239c066800f0a1a 0x89434082b508ca 0x4d2000c02b01a2))))) (q (q (q (q (w 0xac00089c50226 0x2f62908a368003 0xb42066c3f70001 0x73c1a040d18056) (w 0x140c0008d6102c2 0x3841718011019a 0x3346b0816101a2 0x33600880010a06)) (q (w 0x2f613c810f0179 0x6401a80a700e9 0xf6c237805f08ae 0x1ef440e886f046a) (w 0xb8c07083d5102e 0x34405e816101c2 0x400780cd07ee 0x401580f88003))) (q (q (w 0x1d2418180fe80eb 0x1442381e51356 0xe3c3b0827d1922 0x119422b88e70336) (w 0x38424f850d0dea 0x134c19b81810306 0x32c03a8155021a 0x3c0008005108e)) (q (w 0x55404780110056 0x12040a740018002 0x3f41df8374801f 0x1cfc408857100c6) (w 0xf3c0a783f70b32 0x94c240848b0a4e 0x102c2ee893b061e 0x1c1c3b080970096)))) (q (q (q (w 0x2edc2de846711ca 0x20643de82250d02 0x1a045b080870002 0x134c12b402b844a) (w 0x8942948ca880c7 0x34c2de8819103a 0xae000802b010e 0x22a03ac2410d09)) (q (w 0x32045cbbd1966 0x1efa05ec29302ba 0x2c21580af01de 0x2c542778472815f) (w 0x254202828e819b 0x27e4442409581a6 0x163a068c91107ee 0x22146a385290be2))) (q (q (w 0x1bc41ea804d019a 0x2d8440c832f0e0e 0xf1a026c2250d02 0x9a443781a9038e) (w 0x244404580cd110a 0x206440a830f009a 0x2d8419788170f7a 0x554076896d0096)) (q (w 0x1361128681176e 0x1342378b6117d1 0x404a82250d02 0xdda026c0870056) (w 0x1a045b0815519ca 0x554068804d044a 0x11bc0aa8ce4810f 0x8a403a85548117)))))) (q (q (q (q (q (w 0x21c0b2808b0606 0x1d602684670c2a 0x2b7408a81c707cd 0x20543fd84fb071e) (w 0x2d8401580011032 0x18544738bb700ea 0x89423384650d02 0x2712026c04d02c2)) (q (w 0x47a03ac04909a6 0xf405080df14c2 0x1a0424f80bd001a 0x24ec03e4087844a) (w 0x12f421884d30f7e 0x1f600583af1392 0x244c49484090679 0x21c408807d09fe))) (q (q (w 0x134080807502c2 0x206441087bd0056 0x1d600084671562 0x1a651080af00d1) (w 0x2edc1f28bc10095 0x339203ec2250d02 0x11bc0b280c500d2 0xac233861500ea)) (q (w 0x1a60008155009a 0x1d628585090be9 0x15ea034c0d300d1 0xd2c34088871422) (w 0x113449d8879065e 0x13fc10b81d309a6 0x44f8804909e6 0x1a4410802b009a)))) (q (q (q (w 0x46c43b40498202 0x115c473830f014e 0x5840708465012e 0x1ef440b802b0092) (w 0x1a43fd80011032 0x1a43fd8bdd08de 0x27cc513402b81a6 0x37c15840498856)) (q (w 0x105c1a984dd0f36 0x1afc55888e50c2a 0x1e6c42c404d88ce 0xc0c213406990d6) (w 0x120c44f879b102a 0x24444628069090a 0x5f4423815502ae 0x119c55882250e2e))) (q (q (w 0x1423287011086 0x11040ad812880d3 0x1cac3cd84dd082e 0x1f7c4358859107e) (w 0x1afc5588615108e 0x1194380884308ce 0x55467f408b800a 0x2be000802b012b)) (q (w 0xbdc057804d0ed1 0x210c4ef8181108e 0x22c00284650e02 0x23ac000802b00d2) (w 0xac040802b02aa 0x1a608b8760809b 0x2061558c330bf1 0x1442384850a69))))) (q (q (q (q (w 0x2f62e380ea8117 0x1a2066c35f0055 0x1b02034c02b0302 0x142c65f40d182b6) (w 0x144e0884681bf 0x1214382828a81d7 0xff411080bd06a2 0x1d841818b4f109a)) (q (w 0x1c1c34081190826 0x118430b82250e2e 0x11944ef852910fe 0x163c2f785dc81df) (w 0x1bc40c0884701de 0x14a400282250e0e 0x1a419b80eb01be 0x2bc0aa804d019a))) (q (q (w 0x119c30a82250e0e 0x11042db404d8056 0x22c56f83fd0766 0x1a629482250de2) (w 0xac0c0804d0ed1 0x143608846809b 0x8943838d468117 0x1d403480e481bf)) (q (w 0x211c17b80df0606 0x277c1128717093e 0x5f419b800508ca 0x4026802b02aa) (w 0x1a605780cd0b7a 0x2bc0348cbf1075 0xcdc11287070b7a 0x3242034c0cd0056)))) (q (q (q (w 0x134c08084bb084a 0x33404581e4819b 0x12da045c15502b2 0x134c18a8409120a) (w 0x14423835301a2 0x51c2338ab111ca 0x185403480af0116 0x434002846711ca)) (q (w 0x23c026802b02aa 0xcca015c02b02aa 0xc0c2d5404d84d2 0x1a6442881d1016) (w 0x11ea037c06f0119 0xf341608aff0ba6 0x107c24886688117 0x2be24b8546811b))) (q (q (w 0xe2a068c7e907b5 0x1194473804b04be 0x67427587d481bf 0x255439f40eb8332) (w 0x10ac495812281df 0x11f420f8c2a81f3 0x52c3b040fd88f6 0x14fc2a5830a81ff)) (q (w 0x44e2408402821f 0x1e4420884c7095d 0x2143b0411590aa 0x43e27e810e8233) (w 0x13f40828b2d0691 0x169421f84188237 0xe4428e411f8b52 0x4a60ce82ea8247)))))))) (q (q (q (q (q (q (q (w 0x37406b831f06b5 0x9cc4c9412d81c2 0x8bc299803b043a 0x51606b80dd02ba) (w 0x31414c804902c1 0x20543cd88108093 0x5360a681479032 0x1cfa07fc1c301fd)) (q (w 0x55640c881104c2 0x360c17681f50101 0x20642888191286 0x4a4071818701e5) (w 0xd4c4da897d12fe 0x118433885530386 0x20820abc46513be 0x1224042415b8bc2))) (q (q (w 0x1d8406a8146810b 0x289c2698a28828f 0x14a4256415d84a2 0x207440c88211022) (w 0x2084294800682cf 0x2fb2003c1c3103a 0x1e7c3d58953131e 0x207c644895a82e7)) (q (w 0x20820bfc13116be 0x4660b08d790232 0x2aaa0c3c23d0651 0x8f4165419f847a) (w 0x6b611e869c834b 0x79a0d8c23d1859 0x329c0e441b9847a 0x74e11e8634837f)))) (q (q (q (w 0x7220ebc23d0ba9 0x8f421741e184de 0x43e11e810e83cb 0x211a0e4cb770391) (w 0x2743ab41e7800a 0x7ee0fd878c83e7 0x56c3c58ae30295 0x52e4108761039e)) (q (w 0x16ec19f84090b69 0x116c50380d504f6 0x894383801d1b02 0x56e3b784671562) (w 0x26d20e7c02b0541 0x19c44ef897f0252 0x5d2094c46108ca 0x5d608082e7127a))) (q (q (w 0x31407181f783ee 0x19c40e182bf0586 0x81e25a825908c2 0x314071825903ed) (w 0x19c416184b5057e 0xf242c741f788c2 0x257438382691242 0x11ac11284b5090a)) (q (w 0x1eac3cb85290b6e 0x1014109420f8606 0x79c10787af0423 0x85e015879f039e) (w 0x26e23086710135 0xbd4110c697042d 0x8ae202873e8453 0x8a415a865716c2))))) (q (q (q (q (w 0x8a611286810442 0x265a116c5bd1a8d 0xa14667823188ba 0x89438385af045a) (w 0x119438084610ce2 0x12d41708246847b 0xafc32d89cd000e 0x1e23086710386)) (q (w 0xb8409482751075 0x59c0ba82f303fa 0x314071800707f2 0x85c0e182bf0586) (w 0x19c4112868102ee 0x8f423289df08c2 0x8a40f382210aa6 0x206460d8866800f))) (q (q (w 0x8841128681000e 0x2740e18270800f 0x79c11084610ce2 0xfdc00341678452) (w 0x4a441a8206847b 0x5d417981fd05c2 0x38c0b3823d0ec2 0x27415f82c3018a)) (q (w 0x154c0e184610ce2 0x8a40f38177042e 0x10143a5409d8442 0xc0c25a812984ba) (w 0x88404e881902cf 0x1a5c3d94007800e 0x79a04ec0070056 0xc0c5b0817703ee)))) (q (q (q (w 0x27467682250d02 0xac3d988210576 0x1e003886b10c6 0x27628585050b49) (w 0x87c10480a30181 0xb0c01b80170332 0x14cc45f8c39057e 0x5e12f82750386)) (q (w 0x1eba01bc6970f3d 0x1eba034c51900d2 0x34c02041758a32 0x31406d822683fb) (w 0x85e30b867103ce 0x43410fc9550425 0x13c44ba82d48443 0x2fc4e24229892a))) (q (q (w 0x13ec530813c817f 0x8a400e80e10fe6 0x1a040b48811017e 0x119c11286151562) (w 0x1ef440c881d0f3e 0x4f606980070576 0x4f2114c18f1389 0x60c077413d8d2e)) (q (w 0x5ea044c79f0112 0x13c426984cf1922 0x140bb89a313fa 0x20c08b80b682f7) (w 0x13c112868112aa 0x2240bd83030b56 0x2de003808381ca 0x37a08bc697027a)))))) (q (q (q (q (q (w 0x37e08b80410576 0x5c40e40b7816e 0x196c11286811032 0x115a09ec4610ce2) (w 0x16ac0cc8101042e 0xa1404e83030956 0x1c0406f80b7027a 0x154c08b846108ca)) (q (w 0x14642b58854816f 0x340ae801c81bf 0x5a44088049017e 0x1ef405b82bb093e) (w 0x3ba006c81d1032 0x20442b385fb0d72 0x22f43cf800d02d2 0x36069800708c2))) (q (q (w 0x3600681fd0d2d 0x1260f38177040d 0x170c13b83f90061 0x432018c007001a) (w 0x255402140ef92aa 0x79c40e8155022f 0x3401882210d2e 0x26943c6413d800e)) (q (w 0x55634b84db0092 0x1943b281570ed9 0x1a5c09e8955139a 0x79c15d80310442) (w 0xc600380b7001a 0xc402481fb10a1 0x4f4181807502aa 0x89438b82210d2e)))) (q (q (q (w 0x36003800d016e 0xc61e886731ae5 0x1da45ab88f31099 0x2de1fb800c80cb) (w 0x2bfc2a3808d0691 0x35606a8c28811b 0x38c08e80030c55 0x115c272820301b6)) (q (w 0x2042001c4610c2e 0x24ea08ec819136a 0x624197879f031e 0x4ac5af84050e7e) (w 0x2be4088495015e 0x1bc20a82ef062d 0x2ac423088bd01c2 0x1be24f87bd08ce))) (q (q (w 0x207c03782290f3d 0x2bc00e8353028e 0x3415d88191022 0x22f41128681016e) (w 0x119c55888e508c2 0x4c2057c0d3000e 0x21c076873f0326 0x7407084fb0d72)) (q (w 0xaec34b879f0322 0x22f440888190f7a 0x3405780b708c2 0x17245084087800e) (w 0x7408e84f30c22 0x11944ef80870322 0xaec003800d016e 0x51a043c0d3015e))))) (q (q (q (q (w 0x2dc003800d103e 0x2be04381e702ee 0x2bc49d8697009d 0x5dc40f84671562) (w 0x4c4003800d010e 0x34003808702ee 0x119c5588146815f 0x85c0e182c48257)) (q (w 0x1184338804f1b06 0x1423287011086 0x4c42d58101050a 0xa1418184ab0332) (w 0x79c05b80af0256 0x340438177103e 0x16ec308404f800e 0x79c08e84f30bee))) (q (q (w 0x1c5c5af84c11276 0x1a5c23289df044a 0x5dc15d8131021a 0x2dc027800d010e) (w 0x1d4024404f800e 0x185c35f804f0102 0x89423084670e2e 0x24ec08684c10d2e)) (q (w 0x5dc40f813116be 0x1e003800d010e 0x1a5c00380110541 0x7740cb82d6801b) (w 0x12c61c82ff05fa 0x2742308671012e 0x12614284650e02 0xe9c31c82ff0405)))) (q (q (q (w 0x16fc24d81cb0c8e 0x19c407180db0a6e 0x115c311845f0cea 0x13e14282b908c2) (w 0x115c02789910461 0x1ea43cb81e70572 0x1ebc027c79f050a 0x1c008850d0f66)) (q (w 0xc2006c697001a 0x1a04220848d0786 0xc0c5e984e912de 0x154c3ab898f16c2) (w 0x84414287b30b16 0x3400380110f3e 0xd4447400d8d2e 0x31c0d4824504e6))) (q (q (w 0xbfc17e8c3903b2 0x12d433880e301b6 0xa14230845703ce 0x1e5c3d482f504be) (w 0x32018c7af0f3e 0x914063403583fa 0x404272888f0656 0x30e404e8197044e)) (q (w 0x185c38080c501b6 0x118423284570ce2 0x462040c28503ce 0x2be01a8087800a) (w 0x19c430b823f11a5 0x2ba05bc3030d16 0x4400680310102 0x8aa018c035000e))))))) (q (q (q (q (q (q (w 0xc400680358cae 0x1182018c08701a6 0xc40068081816e 0x68409d81d6801b) (w 0x93a018c4fd004e 0x10c40cf81b30536 0x41408d892d0a7e 0x442f4869709fa)) (q (w 0x7442f28898810f 0xea41a48b3d06d2 0xa445681ad145a 0x414043892d0862) (w 0x17a434b8031008e 0xaec00384fd0022 0x1434024400d801a 0x15145a987268023))) (q (q (w 0xc615d80688053 0xcc0b681870391 0x27f447d84bd09e2 0xce32a8559075e) (w 0x58c18a8111035d 0x16c340862d0d62 0x121c45283330032 0x1d8413580b30f9e)) (q (w 0x3841a186ff0e7e 0x1ef41f883d50a1a 0xcc40a8411102e 0x1c0068655003a) (w 0x207401b80198576 0x354032875680d3 0x340198655003a 0x1a414282bb000e)))) (q (q (q (w 0x9dc3cf40658d2e 0x20742d380191276 0xc200cc00d00ca 0xaec003800d0066) (w 0x452018c01900ca 0xc413b893b0b4e 0x740328019050a 0x1c00680330caa)) (q (w 0x9dc02140198576 0x20434b40318112 0x3400c80310b86 0x22dc4f1401987ee) (w 0x134c4aa84f103aa 0x1e7c05f89c50063 0x1434024881d1022 0xce00c800d000e))) (q (q (w 0xcba00ac0150c6d 0x5439f89551276 0x1a0430e88bd11ca 0x1e7c112846108ce) (w 0x205c40e88151022 0x34003850d0f7a 0x61c01980d30032 0x34c02086970576)) (q (w 0x54c04887be802b 0x157c25b86c3004a 0x7a40c281950ac2 0x1bec64c8009037e) (w 0x1cfc32b8d2f03c2 0x115420282330022 0x1d9c69782b711ea 0x2f3c5018a4316be))))) (q (q (q (q (w 0x3400c80150a7a 0x8a415d8187000e 0x14f45e78a0316be 0x260068007002a) (w 0x4600480830019 0x10c4aa807b0ec1 0x20434b8010802b 0x46004800d002a)) (q (w 0x14f45e78a0316bd 0x3400481770022 0x28240294009800e 0xbc01485cb0752) (w 0x13f4023810501f2 0x2415d8007001a 0x17241c183488023 0x14f430888990286))) (q (q (w 0x3400484fd0022 0x2b72003c2bb000e 0xa140f384610ce2 0x1e5c18180028013) (w 0x1c0427a8d410012 0xe0f3828508ca 0x26080812700ed 0xfc04b830d0409)) (q (w 0x2074026872f14ca 0x205c40c898b1036 0xae437282250d02 0xe1c433400d800e) (w 0x36069800c8023 0xd4c5e582bd0fa5 0x206c40a814d1022 0x218200ac0071032)))) (q (q (q (w 0x1c040f3802b0d2e 0x66142800708ca 0x1cfa012c22d1041 0x15cc0128a85022e) (w 0x1c1c378881b103a 0x960068007044a 0x170c014c02b02e5 0x85a019c697000e)) (q (w 0x5cc0758ccf0012 0x1184338802b1456 0x11943808285013a 0x26003800d004a) (w 0x60c01fc9550e99 0xa021c7ad0216 0x14ac37c404d82fa 0x16ac4e78395038e))) (q (q (w 0xc0c53280b90a22 0x1343d18ccb03de 0x89438b84f50b52 0x79c15c86e513be) (w 0x11943808285013a 0x3ac0218cff01ca 0xcc004869701ca 0x3401284650e02)) (q (w 0xc4284009800e 0x2184021817d073a 0xa1441e801903ce 0x9423287010066) (w 0x1c0068009000a 0x22e440e40038d2e 0x1c11286f11036 0xc05b80030013)))))) (q (q (q (q (q (w 0x13c3d9400388c2 0x1c3a000c0e50002 0x324426084d91276 0x2fc54284f10e7e) (w 0x1bc432a84951022 0x1c40d8573044a 0x2dbc258400d8056 0x1bc07640198696)) (q (w 0x2a1439f89550032 0x7427d81691022 0x1e7c2b9802b001a 0x140c15d881b103a) (w 0x22f411286f10006 0x1434024800708c2 0xaa006c6970006 0x200cc79f0112))) (q (q (w 0x600680030a1a 0x13c424c8c910425 0x39418189cf0982 0x5dc00c80010086) (w 0x1c1128717001a 0x6640af40018d2e 0x34c02080008007 0x260048000801b)) (q (w 0x34004894f1312 0x423086710c2e 0x2601580368003 0x24ec4aa8a850e7d) (w 0x8943788009012e 0x1c40d881d0ae6 0xdac1e283128013 0x97c1128a0c801b)))) (q (q (q (w 0x97c276881a804b 0x2640e8009000e 0xe8c00486970031 0x26003881b103a) (w 0x704161401981a6 0x48429a834c8083 0x6a42218c77165e 0x143413288570fca)) (q (w 0x2d3c18180bd139e 0x1e5c3d4820f0eba 0xac3d987af0f5a 0xae449186e50012) (w 0x79c11287070d02 0x87c021c0070032 0x56a024c019021a 0x1a5c024404d8576))) (q (q (w 0x1a0460d80088093 0x102027c049044a 0x6dc0a080bb01c6 0x95412c8bb90c7a) (w 0xc1c255820712ca 0x21b46a583031312 0x4021804f10be 0x185c33881770012)) (q (w 0x79c230865b0006 0x602480070032 0x26244e689550265 0x640248001009e) (w 0x3fc40c40018012 0x66598853a8013 0x1060fc8255117d 0x118445e805b0355))))) (q (q (q (q (w 0x86c14384568087 0x1b8468981c704e6 0xc3c3cc81a90c0a 0x894340832f061a) (w 0x1532024c46513be 0x1a04197804b061a 0x13e23289df044a 0x1cfc46a80430091)) (q (w 0xcbc49d81310326 0x89434080010b16 0x1c40d88170f7a 0x262c3cf802b0bae) (w 0x13c2021c819000e 0x120449d818f0f92 0x1260008341065e 0x1244e2818f0261))) (q (q (w 0x411286810086 0xa600380288087 0x462021c0d30085 0x5dc0008015103e) (w 0x10c01981e7000a 0x3ea00ac4650e02 0xab44268955103e 0x185c000802902fe)) (q (w 0x5dc232870108c2 0x1a5c00a82850086 0x262c1fb811c802b 0x1c23289df0002) (w 0x2dc02181e7002a 0x1cfa00ac461002a 0x4c40c9856700be 0x54000832f1276)))) (q (q (q (w 0xdc01582250d02 0xc3412c88688053 0xcbc02582bf0586 0x118433882250d02) (w 0xa40e180410067 0x1ef440b881b1032 0x1c230865b002a 0x844000401581a6)) (q (w 0x1a5c01bc0150053 0x118433880088087 0x26021801503ce 0x70c181807503ed) (w 0x1c5c0b381e702ee 0x540008009044a 0x73a004c0370086 0xd400040158d2e))) (q (q (w 0x8943408b61002a 0x132014c029002b 0x1a5c0144035800a 0xde3cc81ec8053) (w 0x894383814b0011 0x119c55884610ce2 0x542021c01503ce 0x1d1c18380a702e2)) (q (w 0x68c0ff896507b2 0xd43a187370872 0x9741fb84051422 0x20418188d300ea) (w 0x89438b86810086 0x119c47284610c2e 0x2d24014801503ce 0x1d4a00ac001000e))))))))) (q (q (q (q (q (q (q (q (w 0x20844c4825d080a 0x560008029002a 0x1f7450884950b9d 0x2400a82bb0a06) (w 0x5410c8001000e 0x32a000c0010012 0x416840078d0a 0x1c00ac6850013)) (q (w 0x1bdc3aa40078002 0xd628c880a8053 0x1c00087fb0196 0x1ebc12f875c8087) (w 0x1c11286810056 0xfdc015c043064a 0x2619280088087 0x1a024c0011169))) (q (q (w 0x37c0ba404d830e 0x1f841ac4053800e 0x3a202dc00708c2 0x1c005806304da) (w 0x17e021804d058e 0x170c02f805300b5 0x146400340538086 0x231c1fc874e80bf)) (q (w 0x21b4363800b10aa 0x134163881d00fe 0x13600380530086 0x136026805f00b5) (w 0x1343cf8175000d 0x1342e18042809b 0x136192804387ee 0x13400080350ff5)))) (q (q (q (w 0x10c45a83f7000e 0x25dc2db40078002 0x7f400a40358f66 0x340c03980288087) (w 0x10c077802a8053 0xac10980428057 0x522015c0430092 0xaa021c0b5015a)) (q (w 0x2042024c1cf0422 0xd2c19c800701a6 0x1c04980c508fa 0x1360248495002a) (w 0x318406889550e25 0x1242338615000e 0xa7c4aa83aa80a7 0x185403980291a06))) (q (q (w 0x185407b805308ce 0x1c00a804908ce 0x1e150804d02c2 0x1c0bb81310219) (w 0x24003c02b0092 0x60038001116a 0x2003c4050e79 0x1df4624400985be)) (q (w 0x56112870710e2 0xdb443381230869 0xa4400040298002 0x12610680008057) (w 0x2026c2150001 0xbe40004053825e 0x17e004820880b7 0x2031c0090511))))) (q (q (q (q (w 0x204c0004065863a 0x1be190800080d3 0x342203ac9870001 0x1d1400040778012) (w 0x1fe5d5800080f7 0x2040c94d0001 0x2420e4083922a 0x860108000810f)) (q (w 0x512000c0e70001 0x2401940898012 0x2944c685a88013 0x168a019c0d70146) (w 0x21aa048c98d1976 0x1cbc40340938e72 0x4b436d8ad4813b 0x1cbc3d640a38436))) (q (q (w 0x183c3bf40a78f56 0x41c0e640ad826a 0x1dfc53387fe815f 0x2ce40181351012) (w 0x276404809d1015 0x2b2053c0a70f5d 0x29843bb40b58f62 0x2ee4c08096816f)) (q (w 0x1dfa040c0810219 0x20243ff88030d06 0xb2403440bd8f3a 0x1ebc061838e817f) (w 0x92445f820a818f 0x20ea068c25f1b1e 0x240406580d10212 0x1404017846b017e)))) (q (q (q (w 0x13141a340bf80d2 0x19c2de86a107ca 0x33b44b9860d0352 0xc3c18680d90492) (w 0x25c001825f1b1e 0x11ac48082250de2 0x15c16483d503be 0x25040ac801a81a3)) (q (w 0x22fc67689730f56 0x240412f8d8f0492 0x210c06581e708d6 0x1a415c8991000a) (w 0x79c06580c70037 0x2fc23288e701a2 0x154c024867703b6 0x77a024c1f500d2))) (q (q (w 0x34605380bf85ea 0x54014872f19fd 0xa603480d1000a 0x384014801b03c9) (w 0x27405380d103ce 0x6e0fa80690092 0xa61ed808902c9 0x15a024c2f500d1)) (q (w 0x16a044c069017e 0x10c02d40a78472 0x15a411c823b0002 0xbec13d805a8003) (w 0x5f400083308087 0x26da000c1770a02 0x15cc12f809515ae 0x5411286f100d2)))))) (q (q (q (q (q (w 0x32c063884f0002 0x1c1c473808903ce 0x1a400d822508ca 0x5612f80ac8003) (w 0x1eb200dc8b91011 0xc3c03b40899172 0xf943278bc105b6 0x2bec1c88751031a)) (q (w 0x19c01783ef10aa 0x154c014893700da 0x1ebc3ec86570e9e 0x2b6235890110be) (w 0x444368041009d 0x240447386ad015a 0x119c23584650c2a 0x217c40588670186))) (q (q (w 0x1a428082f50fb2 0x29a020c0010bae 0x25543c6404f83ea 0x29e03481c3027e) (w 0xb146c7827b009d 0x3840be8183014e 0x240406581e70a02 0x1a423288e708d6)) (q (w 0x13c00b87aa809f 0x1a0407280cb0aa6 0x239c2358901044a 0xe3a00bc06908ca) (w 0x79c0be8183014e 0x22423288e70196 0x1a411286f1002e 0x6000804101ca)))) (q (q (q (w 0xa200bcce707b5 0x24042338615037a 0x67403e402988d6 0xd2c28a85170a0e) (w 0x22a406280d7175e 0xb0c02c81c308d6 0x239c0e185530052 0xb0a020c06908ca)) (q (w 0x1ab40258bb90436 0x119447388350f8a 0x72027c06700e6 0x239c0278041071e) (w 0x154c01481c308ca 0xdfc01b404180d2 0x76c20585dd006f 0x21ac67585bd065e))) (q (q (w 0x1c1c02087d110b6 0x1fc2c582250d02 0x177a020c5010002 0x1c1c19785dd006e) (w 0xa543d140378d02 0x16c0fa822f07f6 0x181415f827b050e 0x1cd417d830d11ce)) (q (w 0x25c0ed846504aa 0x31b40e1804b0cae 0x1043cb87a90f56 0x1404000807f00d2) (w 0x203428785dc8083 0x93401d805e80b7 0x18c2d2805b0113 0x9545dc864d0cbe))))) (q (q (q (q (w 0xf6c0b282e50142 0x118440287b90aa6 0x89438384670c2a 0x1194380846b1202) (w 0x18e1fd89fa80b7 0x1a0439e8bb700b6 0x1e7465d82250cae 0x40348041100e)) (q (w 0x1fbc28381a88083 0x7e427a8d4504e6 0xa401980dd0402 0x24041ed81bd045e) (w 0x1ab4380846b1152 0x29e23288e70386 0x78c10082971a41 0x14cc117803301ba))) (q (q (w 0x144c232870107b6 0x31e23588a90386 0x1f4068c5070bb9 0x1c0411287070066) (w 0x66c05385bd08ca 0x119447382c3057e 0xfec41f40a78386 0x195c063875300e6)) (q (w 0x29c3ef809310e2 0x96401b40938b16 0x21ac053c5bd0096 0x162c04987d110b6) (w 0x88a069c069044a 0x214c09b85790072 0x1e8a01cc22f0ed6 0x2c41ab80d587ee)))) (q (q (q (w 0x169435682870072 0x254c0e187ef1342 0x1eac4c787b30f5a 0x22a406987970f52) (w 0x119438088e708d6 0xf0c37c403980d2 0x21c15284e30bea 0x7c05c40878156)) (q (w 0x5940a08087038a 0x1c5c233861507b6 0xbc423287010b4a 0x894383846b1152) (w 0x2ae1fb89fa810f 0x203465d8809010e 0x201c3ce8091131a 0x1c0401c87b9100a))) (q (q (w 0x4034804108ca 0x34e34680688083 0x144c1be838f06b5 0x2dc206cc1c31342) (w 0x11ec23e85d30696 0x314070801d15fe 0x1a206dc0690386 0x36c16140df8636)) (q (w 0x1194473846b1152 0x1d2a06dc0690386 0x18441b80e387f6 0x36c00b80e780e6) (w 0x4020814300d2 0xdd406a40db8a02 0x8bc0fa856f0722 0x119c472831b0f56))))))) (q (q (q (q (q (q (w 0x1a4280800101b6 0xa427a80c681ab 0x31e2358901037a 0x36427a83fb0e99) (w 0x66c14382970d36 0x239c23588a901a6 0x19c039806d08ca 0xb0a069c06900c2)) (q (w 0x351405c837d0146 0x20e441a87c509ea 0x31c039806701a6 0x22a42eb858b0386) (w 0x1a423288e708d6 0x28c07380170147 0x7e400c40d380d2 0x66299822f03c6))) (q (q (w 0x26841be86d70636 0x1eac3d689531a8a 0x1c0406987970f52 0x35423584651152) (w 0x1042eb858b00d2 0x195c00340418002 0x78c14b8880800f 0x1e4125801f06fa)) (q (w 0xfec51f40798172 0x10400340d393f6 0x2a2000c00100d2 0x38403480078386) (w 0x25400081e70196 0x7cc0f340418002 0x1eac23288e70196 0x6000804100d2)))) (q (q (q (w 0x119c30a81c30159 0xa8c28082f510ce 0x1eba020c0690002 0xbd440540a99186) (w 0x4b2020c0690082 0x2942d440ad86fa 0x4dc0588287058a 0x14b412f8d8f0a66)) (q (w 0x1eb44a981c31a8a 0x2fc3d487ab0f5e 0x11ac45489010546 0x296232870111ce) (w 0x104052801b1015 0x403482250de2 0x11ac48082488037 0xaf41e3811e8083))) (q (q (w 0xf6c3f9816501ae 0x185434f81c10486 0x296232870108ce 0x19c1f2821b04b5) (w 0x240447380a5049a 0x18f427b846b08ca 0x1a40258bc11772 0x1f442a980010546)) (q (w 0xf6a052c7ab10b6 0x1db4067804b0482 0x2963d58069014a 0xee01d80c100bd) (w 0x2942a980df0051 0x96a02fc0690036 0x10c09c40bf81ae 0x1d5a021c069012e))))) (q (q (q (q (w 0xa5414382c50192 0x7d411783fb0f46 0x9745dc87350086 0x6c00082a30096) (w 0x29423288e70386 0x17c3d4879700d2 0x17e32880768087 0x1de1f6834500f5)) (q (w 0x1ffc04682930039 0x200c3bf8b2d00ee 0xf2c1e38103007a 0x1ee42808069038a) (w 0x2840448807100a 0x18542a983db02ca 0x1a4235890108ce 0x95439e864d00c6))) (q (q (w 0x2d432b8bc11772 0x1ee400d80010546 0x1a4021879d100a 0x32ec069805a807b) (w 0x6c00082a3007a 0x1a402188070f3a 0x90c05f83e4807b 0xa8c0258bc1002e)) (q (w 0x1a423288e70002 0x5e3d5885b0fa2 0x2c4428985270b0d 0x1b4033825904aa) (w 0xa8c0da80bf018e 0x239c23588a90b16 0x10e12981c308ca 0x254c12c82551a49)))) (q (q (q (w 0x12c02187970f52 0x415180390bae 0x11ac454801b0b16 0x1a400b81c3007a) (w 0x7e401983ca802f 0x10412583db0402 0x1194380846b1202 0x1e412a83ca8073)) (q (w 0x1ee42c582a30bae 0x32ec0434041900a 0x504020880d0122 0xf6c0b280390066) (w 0x119c30a82a30156 0x1194380846b1202 0x1e7440388050f72 0xf400b8809131a))) (q (q (w 0x600080690036 0x70c23288e7071d 0x32c0f38069012a 0x70c04d40178002) (w 0x1403480170f56 0xf84000c0010196 0x5c03080e2802f 0x4040348731106e)) (q (w 0x16f401b40178002 0x1cdc3a4807c8037 0x154c01483fb00c2 0x1d94034846f01ae) (w 0x1cc400b846f019e 0x5e000810100d2 0x15bc1db8053016d 0x269c11781f514da)))))) (q (q (q (q (q (w 0x89434085010002 0x5c03487ab07ee 0xafc14382728053 0x1ac038804b1782) (w 0x1ab41fb87a30052 0x1eac0e1846511ce 0x1a400b87970f52 0x1ffc1fd873c802f)) (q (w 0x5c3ce87310cae 0x5e000810100d2 0x17a014c2f510cd 0x77c1f2830f04be) (w 0x24042a98003012e 0x59423780d708d6 0x70c08084670c2a 0x5c000802900d2))) (q (q (w 0x89434080a900d2 0x202a014c069002e 0x8943408029002a 0x11ba00ac069002e) (w 0x144a00bc10119ce 0x1f6400889a1015a 0x460e1846b1152 0x5400b80a30125)) (q (w 0x42014c00100d2 0x19c00b802905ea 0x404398846f02ca 0x5423386150002) (w 0xa1c058401180d2 0x642de87ef0b4a 0x119438086d7045e 0x35140e180b906fa)))) (q (q (q (w 0xb0a00bc46b1152 0x1e5c4738017003e 0x70c05c84650f52 0x1574120804a802f) (w 0x5c1fb87a307ae 0x11ac4a986e70b16 0x1eac0e187ad0172 0x5c45c87ae802f)) (q (w 0x89437880110f5a 0x164a008c069002a 0x202c04e85730482 0xfec40482250de2) (w 0x1cc40b2873d0ffe 0x22f4008879d0f12 0x400a810108c2 0x346b0401180d2))) (q (q (w 0x13c121804a801b 0x3462381b0802b 0x5e4025400d80d2 0x5e03483db019e) (w 0x202a00cc3730039 0x2f5c034401f8092 0xce02683ac8053 0x1b345e084f70dad)) (q (w 0x5c02b4039878e 0xb3c045403d80d2 0xf6c062804b04a6 0x87401d40418032) (w 0x16a201dc24b049a 0x7d4204824d057a 0x2cb40d389f509e6 0x119438084610cb6))))) (q (q (q (q (w 0x120420587748087 0x314034804301fa 0x218c01c88588087 0x16f4068801a8073) (w 0x96438380390037 0x12c0de81010086 0x185432d870102ca 0x89423280cf01ba)) (q (w 0x1a41ed846708c2 0x642c585530a1a 0xe601e80110082 0x298439a89550eed) (w 0x1a4230868b0f6e 0x29a020c0390eae 0x1ecc11287a90f2e 0x13604287568087))) (q (q (w 0x162c01c80410085 0x442868069007a 0x37c17a8936807b 0x1a201ec069007a) (w 0x34fc012404180ae 0x1a400b8073126e 0x1a4c1ed4017807a 0x143402582590036)) (q (w 0x1a40de82250e0e 0x6e42c584610cb6 0x5c00a850300d2 0x5601e80690022) (w 0x1a43d782b30049 0x10a00bc015007a 0x143400b858b0372 0xf403485030022)))) (q (q (q (w 0xaf401d4015802a 0x29cc27984090b52 0x594001801d001a 0x31406b80e101ba) (w 0xf6c30a865b0e02 0x1a4233846108ca 0x3400c40178aa6 0x26ba006c0170a06)) (q (w 0x1a4006804907f2 0x2ada006c011002a 0x137c24081a5161a 0x37c00640178822) (w 0x7ac0e9400d8072 0x7200ccc25093a 0x342818019046a 0x1040348011002a))) (q (q (w 0x341fb8014801b 0x160401987ba801b 0x11ec5a080fd085a 0x2f5c0628ab30132) (w 0x1dfa00ac0690ffe 0x5440181350cf2 0xc444e14015803e 0x1fac25e401984be)) (q (w 0x1afc5a480b3140a 0x1cc4233810111ca 0x1ffc4fd8015003e 0x343ce801100d2) (w 0xfdc006801e8023 0x217a006c0650022 0x4628385090d66 0x97c4ee803f128d)))))))) (q (q (q (q (q (w 0x1a411286f10b4e 0x5dc018810c802b 0x25544b4401b801a 0xc14501401f81f6) (w 0x2ac400f865909e2 0x39412f801b08ce 0x79c06580e102ee 0x20200dc069001a)) (q (w 0x25a200fc00d02ee 0xe641ba4025829e 0x1374079837b06aa 0x185403980250822) (w 0x119c35f8ab111ca 0x44230865b0006 0x120403482250de2 0x79c07084650316))) (q (q (w 0x6ec1dd8406804b 0x13142ee848304fe 0x20cc41f8457071e 0x94465883b02de) (w 0x62c00180110662 0x196c33886f10e0e 0x7c230822508ca 0x32c070801b02fa)) (q (w 0x1a4286800d03ce 0x4600b80688007 0x440a88483136d 0x2ac438081111086) (w 0x11944cc823711ca 0x1de400f833508ce 0x1a4001870b00e6 0x79c06580e1000a)))) (q (q (q (w 0x308c1c74003801a 0x11844cc867100e6 0x340f380cb01c2 0xc000810100d2) (w 0x434006400180ca 0x1194089818a8007 0x79c06580e102ee 0x3400085c3003e)) (q (w 0x22ba000c0650006 0x4344aa87130db2 0x196c23388e504be 0x1ebc11286f108c2) (w 0x43d1800d00d2 0x1ecc02680ca8007 0x4600681e70002 0x5e3d987210ead))) (q (q (w 0xe00180650021 0x1c1c00185c3002d 0x340f38001044a 0x1ebc11080348007) (w 0xc3d5800d03ce 0x25dc20540038002 0xc08681310f66 0x400681e702ee)) (q (w 0x308c161400180de 0x68404180f08007 0xa006c02709fa 0xf7c48589fb00e6) (w 0xe461825f0d02 0x17a4034802903e1 0x244c64840118002 0x13f4086821300a6))))) (q (q (q (q (w 0x1f5a00bc001008e 0xd242a089590056 0x1fc596810f1426 0x15402380170022) (w 0x403484fd001a 0x4d4530877e801b 0x30c0e181288023 0x18b4340801100ba)) (q (w 0x1cc016800307be 0x1dfc44688028007 0x494559813500a2 0xe00080690006) (w 0x1ffc41b8125000d 0xe00680690006 0x1e02582550011 0x1e74008c7ab0386))) (q (q (w 0x400187970f52 0xb32001c00d00d2 0xb0c3378ab1001e 0x15467f81c306a6) (w 0x434065821311d6 0x34001800503ce 0x1ffa001c06500d2 0x1540348029046a)) (q (w 0x4945eb400d803a 0x14409a80bc801f 0x1d0c39180ba802f 0x5c092800f0aae) (w 0x3403480030002 0x3342a78768801b 0x1dbc233899911ca 0x23ac02a80730302)))) (w 0x34002810d0426 0xe03480030002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,113261912768543),(2,1761313),(3,34458075455555493968494624),(4,282280554131910609888711295008),(5,14698537099),(8,4665345432350373833230229619081246),(9,435608955238972847603523157626364794945546),(10,1121524957659267088),(12,508966134675144733),(14,14362787926),(16,131955824672880),(17,1121514519010885746),(23,1080993118353580239),(27,8356652373256976575611690381754400),(34,1040418382992457758),(35,129208120197234),(36,925728),(37,393248),(42,117659959279639),(43,1080950775141892126),(50,183),(52,46),(55,159),(58,120410080436338),(61,1058466322848481437),(65,124259243548786),(71,13892829217),(75,491552),(79,1121520566727778418),(87,819705163584626715),(122,4169428061659701968918),(134,10604478497),(154,12215099446),(181,7969961829223347151006),(242,8855473083357954695190),(243,704545),(265,10604380193),(274,413),(282,391843407305375775),(343,9187564045424867795058),(348,416),(378,7583686688),(489,136903896195232),(493,17594266599438),(494,14508844000472858901004302),(502,16174973135),(528,118211795902578),(533,120410953375858),(557,47832447205401),(560,432),(563,428),(567,17594266632214),(638,129208120270962),(639,15705358563),(780,968389382498762887),(810,136904701567183),(861,1288055334031769617),(882,3416427),(987,3154321425),(1058,1080993112984207494),(1061,1445673074652561430),(1104,1058466322848489614),(1106,247724369865023502),(1118,3547423),(1188,1540347076943732758),(1192,3154452512),(1194,16711393425),(1211,1116979574979878942),(1243,136350046027809),(1254,131951059410991),(1303,1035858154019414040),(1307,990912328974811250),(1318,945853786403782744),(1356,120410080870554),(1368,3514711),(1407,136903762043084),(1454,1810649),(1491,1117010367546597430),(1529,109411771653782901061181479),(1595,4464639043075850993704),(1606,7969961829223346978962),(1689,1441283832623259680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2537134 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xbd439a84050f5d 0x363ab80690f6e 0x9ec55889491499 0x26dc4bb845b08ce) (w 0x434109805512aa 0x1e74006800503ce 0x19400080030eae 0x1632a800380de)) (q (w 0x1a2006c4fd005d 0x15cc00c400f846a 0x202c09a88090efe 0x15c0348065001e) (w 0x74034800d002f 0x40018065000a 0x202a006c001008e 0x15c35d800f002a))) (q (q (w 0x1540068461117a 0x1940348005003a 0x1862002c00307ee 0x404425400d8856) (w 0x1a403d8a991a66 0x22945174015875e 0xfd402c89cd07ba 0xc03480151142)) (q (w 0xfe409a8194802b 0x3402a801507a6 0xebc0058075108a 0xc002800100ca) (w 0x1ebc07a87aa802b 0x3402a80150f3a 0x1941d78075108a 0x1a4001800b0002)))) (q (q (q (w 0x2d7451b400b800a 0x20c6468aff074a 0x3600080650856 0x13fc00680170039) (w 0xc03280690016 0x4157400b800a 0x13fc04f83ec801b 0xc000800b001a)) (q (w 0x1240f2400b800a 0x82006c06900aa 0x194034800d05ea 0x5aa006c0050002) (w 0xfb421080230922 0x34001800100ca 0x194007801c801b 0x1e5c3d48010801f))) (q (q (w 0x3e0008069001e 0x1e7440180af08dd 0x2c0068055001e 0x82002c065000a) (w 0x403482f507ee 0x22f403380128017 0x1d7c5d386810c42 0x11841ed87b9100a)) (q (w 0x7402a8235044a 0x19400280690016 0x31dc5f9400b8006 0xdc37280090be2) (w 0x89417a82b904aa 0x1ecc025809712a2 0x1e5c3d4879d008a 0x14034850d0016))))) (q (w 0x1a002c00100ca 0x403487a90f2e 0x1e743d581c30f3a 0x19403480050016) (w 0x404780028003 0xde 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  intro h28 h32 h55 h59 h61 h62 h76 h95 h96 h97 h104 h112 h114 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4039,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,(R u112 (R u104 Z2054 104) 112),Z3319⟩,⟨Z336,Z1242,Z2223,Z3614⟩,⟨Z618,(R u32 Z1503 32),(R (R Z2538 u97 97) u114 114),Z3837⟩,⟨(R u32 Z783 32),(R u34 Z1815 34),Z2782,Z3945⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4063,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),Z2093,Z3432⟩,⟨(R u1 Z417 1),Z1287,Z2277,Z3670⟩,⟨Z645,(R u127 (R u95 Z1595 95) 127),(R Z2643 u119 119),Z3879⟩,⟨(R u82 (R u65 Z862 65) 82),Z1875,Z2932,Z3967⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4114,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1132,(R u34 Z2128 34),Z3495⟩,⟨Z492,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2329,Z3745⟩,⟨Z669,(R u34 (R Z1729 u2 2) 34),Z2680,Z3904⟩,⟨Z934,(R u34 Z1911 34),(R u62 Z2971 62),Z3989⟩⟩,⟨⟨⟨Z308,Z4147,Z308,Z308⟩,Z1192,Z2177,Z3559⟩,⟨Z531,Z1452,(R u63 Z2396 63),Z3800⟩,⟨Z739,Z1777,Z2733,(R Z3924 u76 76)⟩,⟨(R u18 Z982 18),(R (R Z1983 u40 40) u55 55),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,Z2064,Z3325⟩,⟨Z343,Z1256,Z2233,Z3618⟩,⟨Z625,(R u62 Z1509 62),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u32 Z791 32),(R u104 (R u98 Z1836 98) 104),(R (R Z2805 u114 114) u126 126),Z3951⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1095 18),Z2100,Z3445⟩,⟨(R u1 Z424 1),(R u18 Z1305 18),Z2294,Z3688⟩,⟨Z651,(R (R u95 Z1600 95) u96 96),Z2652,Z3883⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,(R (R Z2938 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3501⟩,⟨Z515,Z1369,(R u62 Z2348 62),Z3769⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2691,Z3910⟩,⟨Z938,(R u98 Z1937 98),Z2994,Z3995⟩⟩,⟨⟨⟨Z315,Z4155,Z315,Z315⟩,(R u32 Z1200 32),Z2185,Z3574⟩,⟨Z554,(R (R Z1469 u31 31) u61 61),(R u63 Z2402 63),Z3809⟩,⟨(R Z750 u31 31),Z1782,(R (R Z2748 u119 119) u125 125),(R Z3930 u76 76)⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4053,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1064,Z2076,Z3333⟩,⟨Z348,Z1268,Z2252,Z3635⟩,⟨Z631,(R u62 (R u32 Z1516 32) 62),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨(R u112 Z812 112),Z1852,(R (R Z2881 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,(R u82 Z1109 82),Z2109,Z3463⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),(R Z2302 u61 61),Z3716⟩,⟨Z656,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2656,(R Z3895 u76 76)⟩,⟨(R u82 Z906 82),Z1893,(R (R Z2959 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4127,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1178 u119 119),(R u98 Z2158 98),Z3524⟩,⟨Z519,(R u95 Z1379 95),(R u112 Z2357 112),Z3784⟩,⟨Z722,Z1754,(R Z2699 u114 114),Z3915⟩,⟨Z953,(R u98 Z1948 98),(R (R Z3012 u114 114) u126 126),Z4005⟩⟩,⟨⟨⟨Z319,Z4160,Z319,Z319⟩,Z1215,(R Z2196 u59 59),Z3579⟩,⟨(R Z559 u76 76),(R u95 Z1484 95),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3826⟩,⟨(R u95 Z764 95),Z1792,Z2753,(R Z3936 u76 76)⟩,⟨(R u82 Z1012 82),(R u112 (R u104 Z2042 104) 112),(R u62 Z3195 62),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4059,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1074,Z2086,Z3341⟩,⟨(R u104 Z383 104),Z1280,(R u112 Z2261 112),Z3644⟩,⟨Z637,(R (R Z1549 u96 96) u126 126),Z2623,Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,(R (R Z2907 u119 119) u128 128),Z3962⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4109,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),Z2117,Z3488⟩,⟨(R u65 Z452 65),Z1337,(R Z2324 u111 111),Z3733⟩,⟨Z660,(R u34 (R u1 Z1668 1) 34),Z2670,Z3899⟩,⟨Z917,(R Z1901 u97 97),(R (R Z2964 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨Z300,Z4131,Z300,Z300⟩,(R u32 Z1187 32),Z2170,Z3542⟩,⟨Z525,(R (R Z1441 u76 76) u96 96),(R u112 Z2368 112),Z3792⟩,⟨Z726,Z1766,(R (R Z2722 u55 55) u61 61),(R Z3920 u76 76)⟩,⟨Z964,Z1976,Z3085,Z4009⟩⟩,⟨⟨Z330,(R Z1234 u96 96),(R (R Z2217 u111 111) u123 123),Z3594⟩,⟨(R Z563 u76 76),(R Z1498 u125 125),Z2512,Z3830⟩,⟨Z778,Z1799,(R u62 Z2762 62),Z3941⟩,⟨Z1027,(R u112 (R u104 Z2046 104) 112),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4040,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,(R u112 (R u104 Z2055 104) 112),Z3321⟩,⟨Z340,Z1247,Z2226,Z3615⟩,⟨Z620,(R u62 (R u32 Z1504 32) 62),(R (R Z2539 u97 97) u114 114),Z3841⟩,⟨(R u32 Z785 32),(R u104 (R u98 Z1826 98) 104),Z2783,Z3947⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),Z2094,Z3434⟩,⟨(R u1 Z420 1),Z1288,Z2280,Z3682⟩,⟨Z646,(R u127 (R u95 Z1597 95) 127),(R (R Z2645 u119 119) u123 123),Z3880⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R (R Z2933 u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1135,(R u34 Z2134 34),Z3496⟩,⟨(R (R Z507 u66 66) u76 76),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u62 Z2335 62),Z3756⟩,⟨Z670,(R u98 Z1735 98),Z2681,Z3906⟩,⟨Z935,(R u34 Z1922 34),(R u62 Z2972 62),Z3991⟩⟩,⟨⟨⟨Z309,Z4149,Z309,Z309⟩,(R u32 Z1196 32),Z2179,Z3560⟩,⟨Z532,Z1453,(R u63 Z2398 63),Z3801⟩,⟨(R Z747 u31 31),Z1778,Z2736,(R Z3926 u76 76)⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),Z3111,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,Z2065,Z3327⟩,⟨Z344,Z1259,Z2239,Z3619⟩,⟨Z626,(R u62 Z1510 62),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u32 Z794 32),(R u104 (R u98 Z1837 98) 104),Z2859,Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),Z2102,Z3446⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R Z2297 u61 61),Z3697⟩,⟨Z652,(R u32 Z1620 32),Z2653,Z3884⟩,⟨(R u82 Z901 82),Z1887,Z2946,Z3975⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4121,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),Z3505⟩,⟨Z516,(R u95 Z1372 95),(R u62 Z2349 62),Z3771⟩,⟨Z719,Z1746,Z2692,Z3912⟩,⟨Z940,(R u104 (R u98 Z1942 98) 104),Z2995,Z3996⟩⟩,⟨⟨⟨Z316,Z4156,Z316,Z316⟩,(R u32 Z1202 32),(R Z2191 u59 59),Z3575⟩,⟨Z556,(R (R Z1470 u31 31) u61 61),(R u112 (R u104 Z2472 104) 112),Z3813⟩,⟨Z751,Z1789,(R Z2749 u119 119),(R Z3932 u76 76)⟩,⟨(R u82 Z1000 82),(R u112 (R u104 Z2039 104) 112),(R (R Z3120 u123 123) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4054,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1065,Z2077,Z3335⟩,⟨Z349,Z1271,(R u112 Z2254 112),Z3639⟩,⟨Z632,(R u62 Z1519 62),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R u112 Z818 112),Z1854,(R (R (R Z2883 u40 40) u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,(R u82 Z1113 82),(R Z2112 u97 97),Z3464⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),Z2307,Z3719⟩,⟨Z657,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2657,Z3896⟩,⟨(R u82 Z907 82),Z1894,(R (R Z2960 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4128,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R u98 Z2160 98),Z3536⟩,⟨Z520,Z1381,(R u112 Z2359 112),Z3786⟩,⟨Z723,Z1763,Z2700,Z3916⟩,⟨Z961,(R u98 Z1950 98),(R (R Z3016 u114 114) u126 126),Z4006⟩⟩,⟨⟨⟨Z320,Z4162,Z320,Z320⟩,(R Z1229 u96 96),Z2198,Z3589⟩,⟨(R Z560 u76 76),(R u95 Z1485 95),Z2488,Z3827⟩,⟨(R u95 Z767 95),(R Z1794 u97 97),(R u62 Z2755 62),(R Z3937 u76 76)⟩,⟨Z1021,(R u104 Z2043 104),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4060,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z2088,Z3385⟩,⟨Z400,Z1282,(R u112 Z2266 112),Z3651⟩,⟨Z638,(R (R Z1550 u96 96) u126 126),Z2624,Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2912,Z3963⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4110,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3489⟩,⟨Z460,Z1341,(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨Z663,(R u34 (R u1 Z1669 1) 34),Z2673,Z3900⟩,⟨Z922,(R Z1903 u97 97),Z2965,Z3984⟩⟩,⟨⟨⟨Z302,Z4141,Z302,Z302⟩,Z1189,Z2171,Z3543⟩,⟨Z528,(R (R Z1443 u76 76) u96 96),(R u112 Z2370 112),Z3793⟩,⟨Z729,Z1768,(R (R Z2724 u55 55) u61 61),(R Z3921 u76 76)⟩,⟨Z970,(R (R Z1979 u40 40) u55 55),(R (R Z3092 u59 59) u64 64),Z4010⟩⟩,⟨⟨Z331,Z1235,(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨Z574,Z1500,Z2513,Z3832⟩,⟨Z779,(R u34 Z1801 34),(R u62 Z2767 62),Z3942⟩,⟨Z1031,(R u104 Z2047 104),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1044,(R u112 (R u104 Z2057 104) 112),Z3323⟩,⟨Z341,Z1248,Z2231,Z3616⟩,⟨Z621,Z1506,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z788,(R u98 Z1827 98),Z2789,Z3949⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4081,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),Z2096,Z3437⟩,⟨(R u1 Z421 1),(R u18 Z1293 18),Z2283,Z3684⟩,⟨Z647,(R u127 (R u95 Z1598 95) 127),(R (R Z2646 u119 119) u123 123),Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R (R Z2934 u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1141,(R u98 Z2145 98),Z3498⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u62 Z2337 62),Z3763⟩,⟨Z671,(R u98 Z1736 98),Z2682,Z3907⟩,⟨Z936,(R u104 (R u98 Z1932 98) 104),(R u62 Z2977 62),Z3993⟩⟩,⟨⟨⟨Z310,Z4153,Z310,Z310⟩,(R u32 Z1197 32),Z2181,Z3564⟩,⟨Z550,Z1455,(R u63 Z2399 63),Z3803⟩,⟨(R Z748 u31 31),Z1780,Z2745,(R Z3928 u76 76)⟩,⟨(R u18 Z986 18),(R u104 Z1985 104),Z3117,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,Z2067,Z3328⟩,⟨Z345,Z1260,Z2243,Z3620⟩,⟨Z628,(R u62 (R u32 Z1513 32) 62),Z2594,Z3861⟩,⟨Z805,(R u104 (R u98 Z1838 98) 104),Z2872,Z3955⟩⟩,⟨⟨⟨Z146,Z4095,Z146,Z146⟩,(R u82 Z1107 82),Z2103,Z3460⟩,⟨(R u65 Z440 65),(R Z1311 u28 28),(R Z2299 u61 61),Z3704⟩,⟨Z653,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2654,Z3885⟩,⟨(R u82 Z902 82),Z1888,Z2948,Z3976⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3517⟩,⟨Z517,(R u95 Z1373 95),(R Z2351 u48 48),Z3773⟩,⟨Z720,Z1751,(R Z2696 u114 114),Z3913⟩,⟨Z950,(R u104 (R u98 Z1943 98) 104),Z3001,Z3997⟩⟩,⟨⟨⟨Z317,Z4158,Z317,Z317⟩,Z1205,(R Z2193 u59 59),Z3577⟩,⟨Z557,(R (R Z1471 u31 31) u61 61),(R u112 (R u104 Z2476 104) 112),Z3816⟩,⟨(R u95 Z753 95),Z1790,(R (R Z2750 u119 119) u125 125),(R Z3934 u76 76)⟩,⟨(R u82 Z1009 82),(R u104 Z2040 104),(R (R Z3122 u123 123) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4055,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1069,Z2080,Z3337⟩,⟨(R Z378 u40 40),Z1274,(R u112 Z2255 112),Z3641⟩,⟨Z633,Z1534,(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R (R Z824 u76 76) u96 96),Z1855,(R (R (R Z2884 u40 40) u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R Z2114 u97 97),Z3465⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2311,Z3722⟩,⟨Z658,(R u34 (R u1 Z1663 1) 34),Z2664,Z3897⟩,⟨(R u82 Z910 82),Z1898,(R (R Z2961 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨Z244,Z4129,Z244,Z244⟩,(R u32 Z1184 32),(R u98 Z2163 98),Z3539⟩,⟨Z522,(R u95 Z1384 95),Z2362,Z3787⟩,⟨Z724,Z1764,Z2707,(R Z3918 u76 76)⟩,⟨Z962,Z1958,(R (R Z3017 u114 114) u126 126),Z4007⟩⟩,⟨⟨⟨Z323,Z4163,Z323,Z323⟩,(R Z1232 u96 96),Z2200,Z3591⟩,⟨(R Z561 u76 76),(R u95 Z1487 95),Z2499,Z3828⟩,⟨(R Z772 u111 111),(R Z1795 u97 97),Z2756,(R Z3938 u76 76)⟩,⟨Z1023,(R u104 Z2044 104),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4061,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z2089,Z3392⟩,⟨Z406,Z1285,(R Z2273 u76 76),Z3665⟩,⟨Z640,(R u127 (R u95 Z1592 95) 127),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,Z2921,Z3964⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4111,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R u34 Z2122 34),Z3491⟩,⟨Z471,Z1355,(R (R Z2326 u111 111) u125 125),Z3738⟩,⟨Z664,(R u34 Z1714 34),Z2678,Z3901⟩,⟨Z924,Z1905,(R u62 Z2966 62),Z3985⟩⟩,⟨⟨⟨Z304,Z4143,Z304,Z304⟩,(R u32 Z1190 32),Z2174,Z3546⟩,⟨Z529,(R (R Z1445 u76 76) u96 96),(R Z2380 u126 126),Z3794⟩,⟨Z735,Z1769,(R (R Z2726 u55 55) u61 61),(R Z3922 u76 76)⟩,⟨(R u18 Z971 18),(R Z1980 u40 40),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4012⟩⟩,⟨⟨Z333,Z1236,(R (R Z2221 u111 111) u123 123),Z3596⟩,⟨(R Z588 u28 28),(R u32 Z1501 32),Z2525,Z3833⟩,⟨(R u32 Z780 32),(R u34 Z1802 34),(R u62 Z2768 62),Z3943⟩,⟨Z1037,(R u112 (R u104 Z2051 104) 112),Z3317,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,(R u104 Z2060 104),Z3324⟩,⟨Z342,Z1251,Z2232,Z3617⟩,⟨Z622,(R u62 Z1507 62),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u32 Z789 32),(R u98 Z1828 98),(R (R Z2804 u114 114) u126 126),Z3950⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),Z2097,Z3439⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),Z2285,Z3686⟩,⟨Z648,(R u127 (R u95 Z1599 95) 127),Z2647,Z3882⟩,⟨(R u18 Z890 18),Z1881,(R (R Z2935 u59 59) u61 61),Z3971⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4119,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3500⟩,⟨Z513,(R u95 Z1368 95),(R u62 Z2339 62),Z3765⟩,⟨Z698,(R u98 Z1739 98),Z2690,Z3908⟩,⟨Z937,(R u98 Z1936 98),(R u62 Z2978 62),Z3994⟩⟩,⟨⟨⟨Z314,Z4154,Z314,Z314⟩,(R u32 Z1199 32),Z2183,Z3572⟩,⟨Z551,Z1464,(R u63 Z2401 63),Z3806⟩,⟨(R Z749 u31 31),Z1781,(R (R Z2747 u119 119) u125 125),(R Z3929 u76 76)⟩,⟨(R u82 Z997 82),Z1997,(R (R Z3118 u123 123) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1059,Z2070,Z3331⟩,⟨Z347,Z1265,(R u112 Z2250 112),Z3632⟩,⟨Z630,(R u62 (R u32 Z1515 32) 62),Z2598,Z3862⟩,⟨(R u112 Z807 112),(R u98 Z1839 98),(R (R (R Z2880 u40 40) u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨Z158,Z4099,Z158,Z158⟩,(R u82 Z1108 82),Z2106,Z3462⟩,⟨(R u65 Z443 65),(R u82 Z1316 82),(R Z2300 u61 61),Z3706⟩,⟨Z654,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2655,Z3886⟩,⟨(R u82 Z903 82),Z1892,Z2958,Z3977⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4125,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1166 95),(R u98 Z2157 98),Z3521⟩,⟨Z518,(R u95 Z1378 95),(R u112 Z2356 112),Z3774⟩,⟨Z721,Z1752,(R Z2697 u114 114),Z3914⟩,⟨Z952,(R u104 (R u98 Z1944 98) 104),Z3007,Z3998⟩⟩,⟨⟨⟨Z318,Z4159,Z318,Z318⟩,Z1212,(R Z2195 u59 59),Z3578⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),(R u112 (R u104 Z2479 104) 112),Z3823⟩,⟨(R u95 Z756 95),Z1791,(R (R Z2752 u119 119) u125 125),(R Z3935 u76 76)⟩,⟨(R u82 Z1011 82),(R u104 Z2041 104),(R u62 Z3194 62),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1070,Z2083,Z3339⟩,⟨(R Z379 u40 40),Z1277,Z2257,Z3642⟩,⟨Z634,(R (R Z1548 u96 96) u126 126),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,(R u104 Z2897 104),Z3961⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1119 82),(R Z2115 u97 97),Z3467⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3724⟩,⟨Z659,(R u34 (R u1 Z1666 1) 34),Z2665,Z3898⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1900 u97 97),(R Z2962 u123 123),Z3982⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4130,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1186,Z2166,Z3540⟩,⟨Z524,(R Z1391 u123 123),Z2364,Z3789⟩,⟨Z725,Z1765,(R (R Z2721 u55 55) u61 61),(R Z3919 u76 76)⟩,⟨Z963,Z1971,Z3071,Z4008⟩⟩,⟨⟨⟨Z328,Z4165,Z328,Z328⟩,(R Z1233 u96 96),Z2211,Z3593⟩,⟨(R Z562 u76 76),Z1490,Z2511,Z3829⟩,⟨Z777,(R Z1796 u97 97),(R u62 Z2761 62),Z3940⟩,⟨Z1025,(R u112 (R u104 Z2045 104) 112),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),Z2091,Z3395⟩,⟨(R u1 Z411 1),Z1286,Z2276,Z3668⟩,⟨Z643,(R u127 (R u95 Z1594 95) 127),(R (R Z2642 u119 119) u123 123),Z3877⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,Z2922,Z3965⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4112,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R u34 Z2125 34),Z3493⟩,⟨Z472,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨Z665,(R u34 Z1719 34),Z2679,Z3902⟩,⟨Z926,(R u34 Z1910 34),Z2969,Z3986⟩⟩,⟨⟨⟨Z305,Z4145,Z305,Z305⟩,(R u32 Z1191 32),Z2175,Z3553⟩,⟨Z530,Z1447,(R u63 Z2394 63),Z3799⟩,⟨Z737,Z1770,Z2732,(R Z3923 u76 76)⟩,⟨(R u18 Z974 18),(R (R Z1982 u40 40) u55 55),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4013⟩⟩,⟨⟨Z335,Z1239,(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨(R Z590 u28 28),(R u32 Z1502 32),(R (R Z2537 u97 97) u114 114),Z3835⟩,⟨Z782,(R u34 Z1813 34),Z2776,Z3944⟩,⟨Z1038,(R u112 (R u104 Z2052 104) 112),Z3318,Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
