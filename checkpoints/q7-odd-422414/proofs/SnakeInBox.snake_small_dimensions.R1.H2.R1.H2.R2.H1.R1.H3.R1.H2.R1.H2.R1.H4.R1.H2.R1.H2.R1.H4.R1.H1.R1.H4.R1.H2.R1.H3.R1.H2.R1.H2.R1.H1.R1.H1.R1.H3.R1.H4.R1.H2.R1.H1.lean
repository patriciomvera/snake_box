import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906250925) (lf 66526963769431) (lf 3473729)) (node (lf 113810124955783) (lf 12416639127) (lf 133606435250403) (lf 3408241)) (node (lf 32437673615371) (lf 117661570228358) (lf 1080994218401956012) (lf 102265050841116)) (node (lf 1400995) (lf 123709085573265) (lf 1056889) (lf 117660227125306))) (node (node (lf 4765048839) (lf 401425) (lf 136354476007636) (lf 3457359)) (node (lf 3422773267) (lf 12685107371) (lf 127558852821190) (lf 3187075)) (node (lf 8043618172539944263818) (lf 129206509478091) (lf 1990771) (lf 10603749406)) (node (lf 6912532487) (lf 102157552558725185994768402) (lf 3547567) (lf 16241279043))) (node (node (lf 5033385995) (lf 32439284424723) (lf 1794253) (lf 3490139)) (node (lf 47830836387863) (lf 851282596235411612) (lf 136905372803241) (lf 102264245534736)) (node (lf 720663361889681550) (lf 1679563) (lf 13724904574675183108148) (lf 13825064995)) (node (lf 12416589993) (lf 1744981) (lf 3244321) (lf 131955757547606))) (node (node (lf 43432789811215) (lf 7852171315) (lf 6376087631) (lf 3506535)) (node (lf 118209782145159) (lf 827477) (lf 129758144315562) (lf 12482723864)) (node (lf 53328528777233) (lf 114363102478478) (lf 136905641238745) (lf 16643981347)) (node (lf 129204227498123) (lf 12617996333166656798742) (lf 3277107) (lf 15435874405)))) (node (node (node (lf 1335431) (lf 3288686607) (lf 66526963769429) (lf 3178821)) (node (lf 927828394321764486) (lf 136901614297257) (lf 827491) (lf 3391859)) (node (lf 50031738707979) (lf 5973352521) (lf 13577380161132188991568) (lf 119857237147676)) (node (lf 1384611) (lf 132505178579089) (lf 3162371) (lf 126456320278586))) (node (node (lf 11208351879) (lf 7583703057) (lf 1558297154224275482) (lf 3277139)) (node (lf 12013723795) (lf 12550758555) (lf 1908841) (lf 3383707)) (node (lf 10478020867438799962124) (lf 120410416439435) (lf 1666395641519816754) (lf 123155906297886)) (node (lf 127004935774343) (lf 133605092925651) (lf 3162391) (lf 123159127523406))) (node (node (lf 11476787339) (lf 92484965266054652776169490) (lf 15101239453) (lf 3440993)) (node (lf 47830836371475) (lf 12483739806) (lf 1925227) (lf 119856431841296)) (node (lf 2214846493) (lf 1941709) (lf 136905641320629) (lf 14630469667)) (node (lf 15637881001) (lf 14564368595) (lf 3227941) (lf 14630559834))) (node (node (lf 5301723147) (lf 12685058227) (lf 6375989279) (lf 3359083)) (node (lf 963870385950048390) (lf 1630279) (lf 62129722712141) (lf 14630469656)) (node (lf 6509830161) (lf 53331750412365) (lf 136905574121656) (lf 113261912113206)) (node (lf 1053936882281627786) (lf 119311441649815) (lf 3473719) (lf 16643981413)))) (node (node (node (lf 89070240874630) (lf 166029477363726) (lf 53332287234073) (lf 3342661)) (node (lf 7674638256168252850316) (lf 33539064487963) (lf 1892455) (lf 3539315)) (node (lf 120407194837147) (lf 50033081294923) (lf 132507057856721) (lf 128653330300956)) (node (lf 1482925) (lf 1728595) (lf 3260675) (lf 136351925076026))) (node (node (lf 13356032135) (lf 131953275011240) (lf 14698569883) (lf 3473751)) (node (lf 14161436819) (lf 4094124077) (lf 66527500754985) (lf 3506559)) (node (lf 10551960966121102983190) (lf 981897982156300426) (lf 134156727894226) (lf 131951999451166)) (node (lf 1384489) (lf 133605361377491) (lf 3391773) (lf 131955220676686))) (node (node (lf 13624500363) (lf 133603213615283) (lf 1745053) (lf 3162467)) (node (lf 47832447049751) (lf 1441222253529661472) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 53328528793625) (lf 44535523139599) (lf 16712114357) (lf 15435874339)) (node (lf 7181017131) (lf 16443449557) (lf 3211559) (lf 133055537627226))) (node (node (lf 5301854223) (lf 1499191) (lf 12987084341976450596896) (lf 3506539)) (node (lf 1269787) (lf 56630151012359) (lf 16175177963) (lf 15704342552)) (node (lf 123705863938193) (lf 62127843434513) (lf 2007277) (lf 12214640694)) (node (lf 4094042157) (lf 118761685926038) (lf 3391803) (lf 136354877866086)))) (node (node (node (lf 2617368583) (lf 401453) (lf 136903762043093) (lf 3244363)) (node (lf 1812111379) (lf 1414163272303001626) (lf 1612345848116297766) (lf 3252619)) (node (lf 120409073868939) (lf 99739700883462732043010058) (lf 132506990739632) (lf 10603487262)) (node (lf 6912548903) (lf 63228026216531) (lf 3350935) (lf 15033172035))) (node (node (lf 1812062219) (lf 32439284441139) (lf 15101288653) (lf 3359067)) (node (lf 17044108140563) (lf 11658617006051033448476) (lf 108807751488355205353373736) (lf 86871082516496)) (node (lf 10805829783) (lf 7315497035) (lf 2007157) (lf 12215148598)) (node (lf 10920940892388331929608) (lf 1089990970954121427) (lf 3473695) (lf 123159664394326))) (node (node (lf 112710479126669) (lf 8929043885775664726162) (lf 6510338135) (lf 3359079)) (node (lf 118208171532435) (lf 680003) (lf 130307900137643) (lf 10469212184)) (node (lf 18143888220177) (lf 12322848423038629232654) (lf 13872528070710125199448) (lf 16107044899)) (node (lf 7181000715) (lf 48934106488855) (lf 3440943) (lf 128657893703776))) (node (node (lf 87420906365063) (lf 1396146124410372118) (lf 63229100089443) (lf 3309933)) (node (lf 50029725442067) (lf 127008023109831) (lf 15906726061) (lf 86871887822876)) (node (lf 352291) (lf 123709085573325) (lf 1056863) (lf 133053121708086)) (node (lf 12684992683) (lf 1777753) (lf 3350935) (lf 133057014022256))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906349229) (lf 53332287348761) (lf 3506497)) (node (lf 711647915559436422) (lf 12282388631) (lf 128658297348258) (lf 3457393)) (node (lf 50029859659787) (lf 126457663250566) (lf 1974385) (lf 10469531676)) (node (lf 1466531) (lf 132505178595473) (lf 8657969249) (lf 119859250413626))) (node (node (lf 9597689991) (lf 925745) (lf 1794139) (lf 3490127)) (node (lf 5570256915) (lf 103916399648939) (lf 127558852821158) (lf 3219847)) (node (lf 8043618171440365453450) (lf 113813212455051) (lf 64329148424243) (lf 113260301500446)) (node (lf 56628540137479) (lf 102158438002440724053245970) (lf 3383707) (lf 16643981379))) (node (node (lf 5033517067) (lf 63225878470707) (lf 14698520733) (lf 3539291)) (node (lf 30238247673863) (lf 1532087) (lf 131957033582760) (lf 9664225296)) (node (lf 1318945) (lf 15906480331) (lf 13724918087123332661300) (lf 13825761358)) (node (lf 11879653513) (lf 5973385299) (lf 3293473) (lf 133055269191766))) (node (node (lf 5301739535) (lf 4094074901) (lf 6376087583) (lf 3178857)) (node (lf 819742003734659206) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 548888)) (node (lf 6509830173) (lf 114363102445710) (lf 136905641238713) (lf 16644333688)) (node (lf 129205167022219) (lf 12617996332616565440534) (lf 3309875) (lf 15704342629)))) (node (node (node (lf 1204363) (lf 3288653839) (lf 53332287332377) (lf 3195205)) (node (lf 6493974569610265067656) (lf 101717040857256) (lf 860261) (lf 3424627)) (node (lf 85232590831888008332066826) (lf 7047094345) (lf 13577380161132188991536) (lf 123155772080156)) (node (lf 1417379) (lf 132506252353681) (lf 3187075) (lf 128655343566906))) (node (node (lf 13355835527) (lf 132503030833297) (lf 1558297154224209946) (lf 3342675)) (node (lf 14161207443) (lf 846779546229620890) (lf 66528037642343) (lf 3408255)) (node (lf 1302559) (lf 129206509461643) (lf 1666395090623021106) (lf 10604027934)) (node (lf 127005875298439) (lf 118211795902611) (lf 3293463) (lf 13825253454))) (node (node (lf 13624270987) (lf 92487031301390908245950482) (lf 1843405) (lf 3490145)) (node (lf 47832446984211) (lf 4094042145) (lf 59930564976683) (lf 123154966773776)) (node (lf 53328528793629) (lf 1679501) (lf 16443662549) (lf 14631067738)) (node (lf 15637749897) (lf 1745107) (lf 3260709) (lf 126458467762266))) (node (node (lf 2080497671) (lf 16443154611) (lf 1843297) (lf 3391851)) (node (lf 963870386419851398) (lf 47834058006599) (lf 62129722712109) (lf 15033171992)) (node (lf 87046200935750735069642768) (lf 53331750412361) (lf 136905573990584) (lf 117659958689846)) (node (lf 3288703019) (lf 118211661586583) (lf 3506487) (lf 128658296356966)))) (node (node (node (lf 1105927) (lf 166029477330958) (lf 66526963769369) (lf 3162439)) (node (lf 7674638256168252850312) (lf 33539064422427) (lf 57731273482279) (lf 3277173)) (node (lf 120407060603027) (lf 58829979639883) (lf 132507057856689) (lf 131951865233436)) (node (lf 98967590600866) (lf 50033618231379) (lf 3285391) (lf 13825065027))) (node (node (lf 22541666230281) (lf 131953275011216) (lf 120410684874907) (lf 3490135)) (node (lf 15944596496403) (lf 4094124061) (lf 66528037642313) (lf 3539327)) (node (lf 10551960966121102983182) (lf 1053962173263995018) (lf 134156727894194) (lf 133051511095326)) (node (lf 3288670247) (lf 120410953375891) (lf 3359007) (lf 133054732320846))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 1679517) (lf 3260771)) (node (lf 47832446984199) (lf 175930450772000) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 2214846481) (lf 12322848423588720623686) (lf 1117027414004367540) (lf 15436374118)) (node (lf 58827831877675) (lf 2007253) (lf 3457321) (lf 136354072559706))) (node (node (lf 81605370651179753903570950) (lf 170427993702438) (lf 106390194929471083827036192) (lf 3539307)) (node (lf 17044376608779) (lf 56630687883271) (lf 132507057873101) (lf 16107044888)) (node (lf 88521290514576) (lf 62128917192781) (lf 2007229) (lf 126456051843126)) (node (lf 7315267629) (lf 972895731106496662) (lf 3506491) (lf 131957099724906)))) (node (node (node (lf 4764852231) (lf 7583703085) (lf 136904298930391) (lf 3293515)) (node (lf 1812127763) (lf 1414163272302936090) (lf 1612345848116068390) (lf 3375481)) (node (lf 6862900449933387776138) (lf 99740291179273090748661770) (lf 132506990543024) (lf 10940039198)) (node (lf 56628540153895) (lf 50033618214931) (lf 3449251) (lf 15435874371))) (node (node (lf 2885804043) (lf 63225610018867) (lf 1843419) (lf 3391835)) (node (lf 30238247673875) (lf 12685107381) (lf 136905372803303) (lf 9663963152)) (node (lf 10805829775) (lf 7315529805) (lf 66528306159701) (lf 12482723875)) (node (lf 11879653543) (lf 981902380739747986) (lf 3490079) (lf 14362124374))) (node (node (lf 918828892453707914) (lf 8929061900174174208146) (lf 6510338127) (lf 3408231)) (node (lf 118209782145171) (lf 811075) (lf 129207851638955) (lf 10603446296)) (node (lf 2214830105) (lf 114912858300615) (lf 1693423836756607080) (lf 16107462768)) (node (lf 58827831861259) (lf 47834326425623) (lf 3457327) (lf 131956428636256))) (node (node (lf 113809185431687) (lf 12416639155) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 50031738724379) (lf 118211393151111) (lf 16175177933) (lf 10469269532)) (node (lf 417827) (lf 132505178595533) (lf 25636634718) (lf 136351656640566)) (node (lf 15906218155) (lf 53332287348821) (lf 3375425) (lf 136355548954736))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 66526426882121) (lf 3522881)) (node (lf 927820697673220230) (lf 828762948696850582) (lf 133056343859362) (lf 3482023)) (node (lf 50031738740763) (lf 126458200121478) (lf 62129722695729) (lf 113260167282716)) (node (lf 1859747) (lf 132506252353741) (lf 1056881) (lf 123157785346106))) (node (node (lf 13355786375) (lf 7583703085) (lf 50033349713947) (lf 3539279)) (node (lf 5570453523) (lf 12550824107) (lf 127558852591782) (lf 3416479)) (node (lf 1286173) (lf 129207314784459) (lf 63228563054643) (lf 117658348077086)) (node (lf 88859811120682653817520134) (lf 102158438020455122562727954) (lf 3162383) (lf 117661569302606))) (node (node (lf 13624254603) (lf 63225610002451) (lf 1794205) (lf 3318163)) (node (lf 47832447000599) (lf 1532063) (lf 136355080093864) (lf 113259361976336)) (node (lf 18144022470681) (lf 13758980237) (lf 16712114419) (lf 14362001443)) (node (lf 15637815465) (lf 7852433491) (lf 3178789) (lf 136353804124246))) (node (node (lf 2080497675) (lf 7852236853) (lf 6376054863) (lf 3211625)) (node (lf 963857191810515078) (lf 1745101) (lf 129207784521898) (lf 13825064984)) (node (lf 2214797329) (lf 113813011087502) (lf 136904835801273) (lf 102266795671606)) (node (lf 837764100167843978) (lf 119311441748167) (lf 3359031) (lf 16107044965)))) (node (node (node (lf 1335435) (lf 2886000655) (lf 66526426865689) (lf 3227973)) (node (lf 7674566190327676371080) (lf 1531963) (lf 893029) (lf 3473779)) (node (lf 87421711769747) (lf 7047159881) (lf 13577380161132188794928) (lf 10469810204)) (node (lf 1417385) (lf 1080987069898670284) (lf 3195139) (lf 131953878499386))) (node (node (lf 11208417415) (lf 132503030800529) (lf 12765570287405265141786) (lf 3359063)) (node (lf 12013756563) (lf 1548349) (lf 62129454243881) (lf 3441023)) (node (lf 18144022454287) (lf 129207314768011) (lf 134706483716307) (lf 126454441230366)) (node (lf 819747502366670982) (lf 133605361361107) (lf 3490073) (lf 126457662455886))) (node (node (lf 11476885643) (lf 92487031319405306755432466) (lf 15101173917) (lf 3514795)) (node (lf 30238650327047) (lf 175930450870320) (lf 58830516477995) (lf 9664503824)) (node (lf 18144022437905) (lf 15906480269) (lf 16443662517) (lf 15033172003)) (node (lf 1400875) (lf 16443416787) (lf 3309861) (lf 128657491050586))) (node (node (lf 43432789794823) (lf 12685090997) (lf 12987084341976450662480) (lf 3441003)) (node (lf 10330573015638421454868) (lf 56630151028807) (lf 13429720636300764741676) (lf 827416)) (node (lf 88521357631633) (lf 62128917192783) (lf 136904768684216) (lf 119858981978166)) (node (lf 4094009387) (lf 118761685926086) (lf 3522871) (lf 131956831289446)))) (node (node (node (lf 1006706695) (lf 166029074677774) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 7674638256168252833928) (lf 32439015923739) (lf 57731273252903) (lf 3309941)) (node (lf 120407194820747) (lf 58829174300683) (lf 132506789224625) (lf 133051376877596)) (node (lf 1368103) (lf 63228026200147) (lf 3293443) (lf 14362001475))) (node (node (lf 11275411590) (lf 131953274978448) (lf 120410617757850) (lf 3539287)) (node (lf 46731190542357) (lf 4094074909) (lf 66528037642281) (lf 9663873040)) (node (lf 10551960966121102950414) (lf 1679437) (lf 134156727763122) (lf 136350046027806)) (node (lf 3288670217) (lf 133605092909203) (lf 3408159) (lf 136353267253326))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 1008926177527169180) (lf 3309923)) (node (lf 84023517438318590189256710) (lf 581699) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 53328528793617) (lf 12322848423588720623630) (lf 2039929) (lf 15704342563)) (node (lf 3959775243) (lf 1761367) (lf 3309867) (lf 15033213024))) (node (node (lf 87420906365067) (lf 170427993702422) (lf 123709555343520) (lf 3178861)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 132507057873069) (lf 16241279000)) (node (lf 123156108132508) (lf 62128917192777) (lf 1941693) (lf 128655075131446)) (node (lf 7315365933) (lf 118761685827734) (lf 3522875) (lf 133056611369066)))) (node (node (node (lf 2617434119) (lf 401449) (lf 136904298930389) (lf 3342667)) (node (lf 3422740499) (lf 1414162721943142426) (lf 1612345298024710182) (lf 3424633)) (node (lf 8043492070650799079562) (lf 99740291233316286277107722) (lf 132506722107568) (lf 100066161770526)) (node (lf 3691307015) (lf 63227757748243) (lf 3482023) (lf 15704342595))) (node (node (lf 5033287691) (lf 63225878454323) (lf 1794261) (lf 3440987)) (node (lf 17044108140551) (lf 12685107373) (lf 132506789404841) (lf 10939924496)) (node (lf 10671579279) (lf 5436448781) (lf 66528306159669) (lf 12483584058)) (node (lf 12416524455) (lf 1089990970819895442) (lf 3522847) (lf 126458199326806))) (node (node (lf 1171471) (lf 1482805) (lf 6510338079) (lf 3424615)) (node (lf 118208171532423) (lf 630857) (lf 129758144512202) (lf 1335320)) (node (lf 53328528777241) (lf 113813078204559) (lf 1693423836756607064) (lf 16241279011)) (node (lf 90068884532266470469812234) (lf 12617996333166656897094) (lf 3522863) (lf 133055940280416))) (node (node (lf 113810124972175) (lf 101717107957911) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 32437673615379) (lf 127007486173319) (lf 16175177901) (lf 10940022812)) (node (lf 811043) (lf 114912858316945) (lf 8658034801) (lf 12482797626)) (node (lf 12685025453) (lf 66526426882133) (lf 3408193) (lf 136355683172466))))) (node (node (node (node (lf 1204359) (lf 3288686631) (lf 66526426882073) (lf 3547567)) (node (lf 927828394321764490) (lf 136901614297269) (lf 133056612294818) (lf 3506545)) (node (lf 50031738707987) (lf 7047028807) (lf 62129454063665) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 123709085556881) (lf 1056865) (lf 12483076154))) (node (node (lf 10134610055) (lf 7583703081) (lf 1558297154224275530) (lf 3162451)) (node (lf 10403111059) (lf 12550824091) (lf 127008761233574) (lf 3359103)) (node (lf 10478020867438799962132) (lf 129207314800843) (lf 1666395641519816786) (lf 119857371365406)) (node (lf 127005875314855) (lf 120410953392339) (lf 3211535) (lf 119860592590926))) (node (node (lf 10403045515) (lf 63225878437907) (lf 1843413) (lf 3375457)) (node (lf 30238650327059) (lf 1499295) (lf 136355549880488) (lf 117657408552976)) (node (lf 18144022470673) (lf 1712333) (lf 136905641320661) (lf 14362632278)) (node (lf 12416524425) (lf 7852466261) (lf 3195173) (lf 123159932829786))) (node (node (lf 43432789794827) (lf 12416622771) (lf 6376054815) (lf 3342697)) (node (lf 963870386419851410) (lf 1736908) (lf 1941613) (lf 14362001432)) (node (lf 6509830169) (lf 1712209) (lf 136905574121688) (lf 12214362166)) (node (lf 1053944578930204834) (lf 119311441748119) (lf 3424567) (lf 16241279077)))) (node (node (node (lf 1335443) (lf 166029477363750) (lf 66526963769417) (lf 3293509)) (node (lf 7674638247921714299016) (lf 33539064487979) (lf 958565) (lf 3506547)) (node (lf 87421711769739) (lf 1663051) (lf 13577380161131920359472) (lf 126454307012636)) (node (lf 1482921) (lf 1008921229322190992) (lf 3227907) (lf 133053390143546))) (node (node (lf 13355901063) (lf 97318323159184) (lf 14698569931) (lf 3424599)) (node (lf 14161240211) (lf 4094124085) (lf 66527500755017) (lf 3473791)) (node (lf 17044242358287) (lf 1053962173398221003) (lf 133605898215603) (lf 128653464518686)) (node (lf 1035920284480454790) (lf 133604958691475) (lf 3244315) (lf 128656685744206))) (node (node (lf 13624369291) (lf 133602945179827) (lf 1843357) (lf 3539297)) (node (lf 47830836371463) (lf 175930450870304) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 2214846489) (lf 1695823) (lf 16712114389) (lf 15033720928)) (node (lf 3959791659) (lf 1777877) (lf 3326245) (lf 131956025983066))) (node (node (lf 5301723143) (lf 16443187381) (lf 12987084341976450662432) (lf 3457387)) (node (lf 10330573015638421454856) (lf 56630687948871) (lf 13429734148748914294828) (lf 15435874328)) (node (lf 123705863954589) (lf 53331750412305) (lf 1121530463204868280) (lf 123157516910646)) (node (lf 7315234859) (lf 972895731106496662) (lf 3359035) (lf 133056342933606)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 123709622509781) (lf 3342663)) (node (lf 1204243) (lf 1414163272303001642) (lf 1612345848116297798) (lf 3342709)) (node (lf 120409073868947) (lf 58829979607051) (lf 132506990739664) (lf 136349911810076)) (node (lf 3691323431) (lf 63227623530515) (lf 3326211) (lf 14630469699))) (node (node (lf 1138699) (lf 1466419) (lf 15101288661) (lf 3211609)) (node (lf 1237015) (lf 4094009373) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 10805829787) (lf 5436448843) (lf 133605831098546) (lf 12214255651)) (node (lf 7046832169) (lf 133605361344659) (lf 3440927) (lf 119861129461846))) (node (node (lf 95117487743115) (lf 6863008549520194945170) (lf 6510338139) (lf 3342691)) (node (lf 100615985488019) (lf 614467) (lf 130307900334251) (lf 136349106503696)) (node (lf 6509830175) (lf 12322848423588720590862) (lf 66528306077785) (lf 15704809578)) (node (lf 7181131819) (lf 48934106587159) (lf 3359023) (lf 126458870415456))) (node (node (lf 113809185431691) (lf 170427993604118) (lf 1859683) (lf 3244397)) (node (lf 50029859676187) (lf 98531217821732469624815622) (lf 15906726093) (lf 16643981336)) (node (lf 319523) (lf 62128917192721) (lf 16376496316) (lf 131953610063926)) (node (lf 11879686315) (lf 118211594469526) (lf 3277117) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 7583703081) (lf 123159866687700) (lf 3359055)) (node (lf 5570224147) (lf 12685107379) (lf 128108608643271) (lf 3449251)) (node (lf 8043618172539944263826) (lf 120410416455883) (lf 1085497268139327664) (lf 102265185058846)) (node (lf 6912663591) (lf 63228026183699) (lf 3514795) (lf 16107044931))) (node (node (lf 2885902347) (lf 63225475784723) (lf 14698586269) (lf 3473755)) (node (lf 30238650343447) (lf 12684992669) (lf 136904835915945) (lf 100065222246416)) (node (lf 10671546511) (lf 14027432139) (lf 66528305913909) (lf 1335363)) (node (lf 15637749927) (lf 1089990970954113170) (lf 3178785) (lf 128657222615126))) (node (node (lf 2080514063) (lf 4094074931) (lf 6376087639) (lf 3457383)) (node (lf 118209782210711) (lf 827469) (lf 129758144512170) (lf 12214255640)) (node (lf 2214830097) (lf 114363102478534) (lf 1693423836756508760) (lf 16241680498)) (node (lf 129205167038635) (lf 12617996333166656897046) (lf 3162419) (lf 136354475212896))) (node (node (lf 113810124955787) (lf 12416639143) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 50029859659795) (lf 127008023044231) (lf 132507057627309) (lf 100066027552796)) (node (lf 1368227) (lf 132506252353743) (lf 8658034785) (lf 113262180548666)) (node (lf 11879686285) (lf 53332287348809) (lf 3440961) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd4e1b6845b06a5 0x1ffe16a82db092d 0x20060bb817d0931 0x16ca32cc6a90cb1) (w 0x200e2fd85b38d52 0x19742ecc69f0bb1 0x1f5c25587de900b 0x202620986ee900f)) (q (w 0x1bca405c6a90bf5 0x20363fd87db0826 0x20a407c1050261 0xdf41b048118092) (w 0x18162d086049027 0x20243eb481585a6 0x167c30148098fe2 0x1a7240bc5bb05a6))) (q (q (w 0x206e2ff88198d3e 0xb4a40ec2d30ab6 0x4143c2481f8452 0x208e24084a09043) (w 0x1922412c6a90bad 0x11cc34ec69d0d3e 0x11ca414c55d104f 0x191a415c15708ba)) (q (w 0x1a9c2bd482d8b66 0x1aa434d45a38b46 0x20c635486a6905f 0x11cc419c57b0c8e) (w 0x20de32c869a906b 0x197a2f7c6a90bdd 0x20ee24e88398b3a 0x15ec418c8310d35)))) (q (q (q (w 0x175e40585d6907b 0x20bc2f2483f85a6 0x210620986e6905f 0xd8a421c1bf098d) (w 0xcfc1734845804e 0xb9a424c363108f 0xc8c173484b86fa 0x213e2d085bc909b)) (q (w 0x13b430686990ced 0x67c10744ed85c6 0x214e20386ea90a3 0x15ea42ac22305a5) (w 0x168435946b18d62 0x16e22dec5bd0af6 0x83a42bc5db0d0a 0xacc389483f907e))) (q (q (w 0x216e06086e890b3 0x217622b84590f6d 0x21743dc845f0f8d 0x217e082813290bb) (w 0x21241b2486182ae 0x115c22e87269093 0x1f1c231872890c7 0x75c108486590c6)) (q (w 0x1b2a434c71f10cf 0xb4a435c15702a6 0x954008486d8bf6 0x1a842ef486f8306) (w 0x177e0c3824b0b8a 0x87e10f84b50a15 0xc0c25ac37b05cd 0x21ce133825690e3))))) (q (q (q (q (w 0x21d60fc81fb0aed 0xa5c43bc5ef0bf5 0x13c428b4879859e 0x211e1e4884690f7) (w 0x192a43ec5450a69 0x2206301887f8c9a 0x1ca2310c6850c41 0x161c37548838b0e)) (q (w 0x188e3268622910b 0x11c2443c59b0bcd 0x1aa431c4889905a 0x222e2cf85f28c73) (w 0x19022f8c6a50be1 0x161c3c2488b9116 0x223e2c387c6911b 0x423a5c74b0021))) (q (q (w 0x1cf4008474f8e9e 0x2246086810f0e7b 0x173c17185990c21 0x112c22382e69127) (w 0x225e17c835e912b 0x15ea21cc43905cd 0x220416846ad8d5a 0x1d2c03f87a69133)) (q (w 0x22762ce85da9137 0x1ea244fc6010426 0x47a450c74f00fe 0xb9a08fc1210016) (w 0x1aa42f2412186f2 0x228e13b85fb0bcb 0x16dc317c69f0c5d 0x18b2453c3e1114b)))) (q (q (q (w 0x221c2db462d8d52 0x1ce639c80109153 0x15ec2ed86850d5d 0x1772455c2130bb7) (w 0x110417345dd8b42 0x1dac200877a915b 0x167c2dd48af8ede 0x167c32584708b77)) (q (w 0x9342c985e08b3f 0x1d1c0c9424d8b96 0x1d1e30482e28b27 0x16660c385990b9d) (w 0x145a2e7c5450ad5 0x151429948b189f6 0x22d624084de9167 0x187a45bc89f05a1))) (q (q (w 0x22e6323861f8d52 0x126a45dc6a50c75 0x15142b348bd8cba 0x230631085b8917f) (w 0x1f7a2cdc59b1179 0x146a45ec57d0b06 0x16043ef48c389f6 0x17642f348c58b0e)) (q (w 0xb4440586a68bb3 0xacc38745e78af6 0xacc3c746a78f12 0x205c09a480b8e2a) (w 0x1d0e3a18010902f 0x231e39984790e5d 0x232638580f70f8d 0x1c3a0d7c17f035d)))))) (q (q (q (q (q (w 0x232e3c4872d01ea 0x1fea466c5bd0269 0x22f645e87db0afe 0x143c467c59d0d05) (w 0x7e410184e091a3 0x19a635486688407 0xb4a354c2fd06c5 0x227c16948d38442)) (q (w 0x1a2a46ac5790442 0xcfc19948d78d3e 0x236e0e0822e91b3 0x1f40cf88d50d91) (w 0x17422d84570f4e 0x237e0cf88d491bb 0xb3a470c69b0abd 0x59c37348e38bf6))) (q (q (w 0x1ea423087c691cb 0x23a6350858891cf 0x23ae0c380030b8a 0x1a22476c1d103b2) (w 0x85c28d46898d4a 0x23c60eb821491df 0x175e10885d705a1 0x16262c585890005)) (q (w 0x157a2c5c02f06c5 0xd92417c277105e 0x21dc14d48f3860a 0x75c3c848f5859e) (w 0x115c22d87a691ef 0x67c13b48e791ce 0xfbe17483ee91f3 0x12722d0c5a10be9)))) (q (q (q (w 0x61424245f5833e 0x23ee2ce85e8890b 0x139247ec32706c9 0x238247fc0490096) (w 0x13c426f49018956 0x1a0c2ce86009207 0x1a0e121852a8b3b 0x19ba456c43d1159)) (q (w 0x23ec32f49058d0a 0x23ee12182988cbf 0x19aa483c1d709a5 0x11e426a466b8d4a) (w 0x1a2c34f866c9213 0xa5a345c527099e 0x115c44d490b8b42 0x239c1a780811142))) (q (q (w 0x1e0c22b87849137 0x243e10b851c921b 0x24463eb84570f95 0x244e3ec84570f99) (w 0x189e30486a10c4d 0x207a21bc4370871 0x884369481f8af2 0x12a42b349158446)) (q (w 0x246620b82e6922f 0xc0c1fb491b87e2 0x247e1d88434923b 0x126a32ec69f0cb9) (w 0xd9234fc20f100a 0x11c1b0480585f2 0x24861e782e6808f 0x24961a3892387e2))))) (q (q (q (q (w 0x1312423c84707e9 0x249e28b851b038a 0x83a494c2fb07ed 0xb9a495c2770bb2) (w 0x101c2ae492d8796 0x8d40c68232925f 0xd1c49689248467 0x24c609c8474846b)) (q (w 0xa2a499c5390acd 0x724261493584ce 0x134a49bc5670ad6 0x1b740084939920a) (w 0xc47486088dbb 0x904475460985c6 0xf2c1f848e98472 0x6260c480109277))) (q (q (w 0x61a49ec4770a65 0x2ac07448939126 0x226644c846e927f 0x1fc0a0804f06c9) (w 0x1a1e32686869283 0x14c24a1c3b107e1 0x251e1d6894587a6 0x15aa4a4c32706bd)) (q (w 0x1afa4a5c5670392 0x9340c3494d80be 0xd1c1a5808e849b 0x25461a08434929f) (w 0x254e23380c10261 0x1fea4aac6a50b69 0x161c2c087db0836 0x15ec418855c92af)))) (q (q (q (w 0x2566419846e9063 0x109c4adc8bb0d55 0x1204298495d8af6 0x2586012803492bf) (w 0x12ec28e4963838e 0x18ee4aa863a92cb 0xe4e1cd83930c11 0x14721cdc6af0af5)) (q (w 0x157c10b86af8952 0x1074173495585a6 0xe161c282e6883b 0x259e18980f70855) (w 0x25a6320864d0d61 0x109c33786850c7d 0x11ca31fc31309aa 0x3d4098466f905a))) (q (q (w 0x104c413855e905b 0x100c45348278956 0x1b62453c9530182 0xd24b5c6b5028e) (w 0x8e04a80910046 0x11a4b6c2f907ed 0x19343474047809e 0x1872027c6410a4e)) (q (w 0xc18d85970bf2 0x187627b84dc8637 0x1f41b1468f8642 0x192e343864a92df) (w 0x1422337c66f0261 0x12f4251450986da 0xdac2394687834e 0x25ce2de880e92e3))))))) (q (q (q (q (q (q (w 0xb8a355c6ab0af5 0xa0c1f846118c22 0x16f62de813092eb 0x18ca4bbc5110acd) (w 0x168435946338c9a 0x25ee2bd829d12f3 0x1acc2f6c6070bd9 0x314303c57b04ea)) (q (w 0xfb401783f092fb 0x26060b3895892ff 0x260e1b0802b06bd 0x260a4c2c83308d9) (w 0xc0c1f6498786fe 0x262e1fc898992fe 0x26361af89830609 0x14324c7c2890ad9))) (q (q (w 0x106c49b499186da 0x265627b82e69327 0xb9a4cbc0d10261 0x6f42b649998692) (w 0x14ca4cdc4bf0946 0x69c251499d84f6 0x93c299499f897e 0x9ec14549a18a92)) (q (w 0x183630682e29347 0xc024c2c36d1309 0x269625084a30062 0x129a4d3c2fd094d) (w 0x159a421c4a11086 0xc3c27049a98976 0x41414e49ab839a 0x26b6190898c853b)))) (q (q (q (w 0xb8a4d7c1050855 0x20f42af460f8c1e 0x13b60f984ec907b 0x1841aa88b908e1) (w 0x189e31382e29173 0x10d2320c64d0c81 0x25e42bd41198232 0x26c6254849692f3)) (q (w 0xcc24bcc9790531 0x26ce26f84dd00a2 0x256e2bd895b0851 0xfb24dac3cf08e9) (w 0x12ec28b49b785f2 0x26ee03081329373 0x96a241c1850905 0x5fc0d6425b8306))) (q (q (w 0x121e0c28486835b 0x79212cc18304b1 0x6040f341e58302 0x7a60c081e883cf) (w 0x21ca12bc18304ad 0x226c43248738306 0x255e2c289569137 0x150225bc48b096d)) (q (w 0x161c4154541891e 0xbde16a82f69057 0xc6218ec2d70639 0x5e40ee431985ae) (w 0x12e624584b883bb 0x92a2a1c48f0a85 0x5ec124424b82f6 0x13be24684ee8493))))) (q (q (q (q (w 0xe821d2c2d90749 0xb641d143a185b2 0x6960bb81a48747 0x11f217ac2d505e9) (w 0x5f423d447d82fa 0x11fe0be847e88f7 0x87a407c463101d 0x1174430421f8afa)) (q (w 0x177e0bd85de90c3 0x218a18dc2d70635 0x5e4476486391ba 0x22662c3889891bb) (w 0xe4a453c45d114d 0x1174337439385b2 0x209e2bf88268cdf 0xa476c58110d9))) (q (q (w 0x165c00145958b2a 0x16362c680028b2f 0xa2c7c58f0005 0x17140c340038b22) (w 0x17162e381868b23 0x61a2e3c5c9030d 0x17340c345c98b96 0x6e62e981b8830f)) (q (w 0x15ea171c60b05c5 0x1a942d8457b8d66 0x6e634281b88b63 0x19422d6c64d0b59) (w 0x1a8430945cb8d42 0x169635085a48b9b 0x16322d4c6a10b51 0x1a8c2e2458d8d46)))) (q (q (q (w 0xb8e35182e28b8b 0x171a2c7c6990b1d 0x1a6430645c78d32 0x182e33e86528ba7) (w 0x1722001c67d0005 0x19142d545c98cfa 0x170e32285c28b57 0x1652306c6450c35)) (q (w 0x191430745958c8a 0x165e2fc85968c1f 0x420bfc17f0021 0x6040084185830a) (w 0x60e0c180108303 0x420c5c18b0021 0x1c6c00845f98e7e 0x186e3a980108c27))) (q (q (w 0x42322c75f0021 0x1bf4008464d8eb6 0x194e3b180108ca3 0x4233ec7570021) (w 0x240c940118d7a 0x3600681928013 0x11f2007c00f0325 0xb6c23d419385b6)) (q (w 0x11f616d847e88f7 0x11ea0c9c4890325 0x122423e447b8912 0x11fe233899688fb) (w 0x183a342c151114d 0xd7a1fec40507fa 0x6ac12b440585d2 0x1a861a0892c8d33)))))) (q (q (q (q (q (w 0x60a13ec27d10e5 0xd82351c00d0012 0xacc16746a58682 0xeec05885328d67) (w 0x1bf627d89268d7b 0x251238dc5a30bf5 0xf3429b473f8796 0x230409943cd8a66)) (q (w 0x14323abc3590ea7 0x12c199475b8452 0x1d8e1b1835f0ebf 0xeea453c71b05a5) (w 0x11dc29b49458156 0x26f62cb8656932f 0x157a4dfc04903d1 0x12a44e0c2d31036))) (q (q (w 0x270e28d8517042e 0x14d2315c5970c55 0x12924e2c2370722 0x271e17484a9032a) (w 0x1841b8875306a9 0x8dc1c889968ea7 0x24f611b893c932f 0xb3a4e4c4bb1161)) (q (w 0x190433049cb8c0a 0xc4c1778497084e 0x273e38d82ce939b 0x12c002830506c5) (w 0x274e4c6833313a3 0x26ca4eac0c507bd 0x199425b49d789e2 0x26f423d46658b8a)))) (q (q (q (w 0x133c482863093b3 0xc4c177847907ba 0xacc4e749db8732 0x165c30b82f493bb) (w 0x2786140856a93bf 0x143a4f1c39107e1 0x18f22cec2d30b3a 0x13c21349e591ae)) (q (w 0x279e01583f6809f 0x13ba4f4c4a90a2d 0x22620f7c4cf03de 0x189c1d149eb82c6) (w 0x189e189895c8747 0x2576228845305cd 0x10824f6c4770a55 0x166433d49ef85ca))) (q (q (w 0x27ce0b382ce93e3 0xfd41f680ab0779 0x27de24084dc93eb 0x27e62a583a90a61) (w 0x27ee127854d0a65 0xe824fec3910a61 0x2962948527014a 0x10821d0c65508f5)) (q (w 0x11ba4ffc53507a2 0x280e1678a019102 0x125a502c9cb0c9d 0xacc4f549e993d2) (w 0x281e033860893d7 0x27dc4d9c3411365 0xbfc1fa4a098902 0x283644481309417))))) (q (q (q (q (w 0x14ca507c5710a2d 0xf72508c54d04a2 0x2dc4f14a1385de 0x110c21f82e6942b) (w 0x285e06e83f4887f 0xdb4419c83308e1 0x128401881ac9433 0x15b413f8a1b8946)) (q (w 0x137213fc4a31336 0xda45034a1d89e6 0x287e20c82e6940f 0x19ba510c0e11415) (w 0xd1c173466f8182 0x9fa512c3cf1447 0xa1c2b44a278976 0xc9430e4a298aa2))) (q (q (w 0x1ab446b85268c3b 0x28b625f898e9457 0x130428c81c10ad9 0x26cc26e4a2f89e2) (w 0x167a518c4f11367 0x1a24355459f86ce 0x284e1cc8a129467 0x95a51ac48104fd)) (q (w 0x99c056827b054e 0x28de05f8130854f 0x14d251cc3c9083d 0x287a51dc54904a2) (w 0x13f42bb4a3d8882 0x1af635e8530947f 0x130a202c30f0809 0xc8417341c5838a)))) (q (q (q (w 0x185c16e82f49483 0x10404d85970636 0xf742138429003e 0x7ec0f242dd87be) (w 0x29160d988929487 0x211617d884507e9 0xb9c523c54f126d 0x292e2a782e69493)) (q (w 0xbd24eac40313a9 0x29361ef83dd003e 0xd8216ec39905b9 0xcac27280498092) (w 0x28761908a1c949f 0x166234ec69d08dd 0x1262528c225044e 0x4d2529c4b10336))) (q (q (w 0xd9c43d4a5581a2 0x2966187836094af 0xd8252dc3411241 0x36c1f84a5d8656) (w 0x151c2984a5f876a 0x204e190881294c3 0x12ec44b83430a2d 0xc841af4a6386f6)) (q (w 0xfc2533c37b14cb 0x12ec51a4a69876a 0x29ae40a864e946b 0x15da536c1c10a39) (w 0xd8a537c51b03fa 0x1d7e17c88970ebe 0x191c316863905b9 0x76c26a42dd88de)))))))) (q (q (q (q (q (q (q (w 0x269e0d589a694e3 0x29ce0d582fd0949 0x26da53ac3c90779 0x29de17c83f50156) (w 0x29e605780a712d9 0x20d253dc2850591 0x192c2874a7d86ce 0x2a061cc83de94ff)) (q (w 0x2402541c10d0281 0x222c14d49018b46 0x145c2b885669117 0x2a1e2a8856a950b) (w 0xa6a544ca250acd 0x17b413b4a8b8b42 0x22c645882e6951b 0x107232fc65f092d))) (q (q (w 0x3ec2144a8f86f2 0xb4055817e9523 0x2a5617d83f49527 0x1b7a54bc2b31409) (w 0x1b7a54cc77b0826 0xf244244a9b82ba 0xbec54fc3f5153b 0xc4c3b64aa19252)) (q (w 0x280e2098a029547 0x2a9610c821d0b21 0x2a9e226844905cd 0xb3a554c33b09dd) (w 0xe244614aab855e 0x86410e8186955b 0x258c0e5856c955f 0x3439c496392c2)))) (q (q (q (w 0x14c2558c009001e 0x1b7a559c3d10792 0x12045594ab58182 0x2ae61e483ba956f) (w 0x10e218dc03d0635 0xf244a24439879e 0x2aee2c386b0928b 0x23404881c312c1)) (q (w 0x88c25589c0811b 0x157c41b849a8387 0x72c01148378956 0x15242994961812a) (w 0x7f428d454984a2 0x2af600580e89383 0x2afe07b84630265 0xd8a4f4c83913d1))) (q (q (w 0x2192560c2fb00f6 0x171c30c4865915a 0xc7e18f82e69587 0x2b161f68a9307e9) (w 0x129c2548195105d 0x17b447c4ac78942 0x2b262ee821091f3 0xb4a565c8ad11cd)) (q (w 0x29d41fa48a39146 0x2b3e06e874e959b 0x288a568c0a90305 0x95a21ac4350796) (w 0x14dc2988ad384d6 0x236646c836295ab 0x14da56bc84706c5 0x9ac29b4ad98762))))) (q (q (q (q (w 0x23aa135c3b10a62 0x95c29b4adb83da 0x2482135c3b104d6 0x3643a5495192a2) (w 0x6fc0d64add81ba 0x1a420d6c4a1094e 0x6b423b852b102a 0x1f440b482210486)) (q (w 0x1f404083b50d92 0xe441e488491136 0x21942bc896d07ea 0x217447382f90f8e) (w 0x6742ca44a18eda 0x9d413b8aaf0482 0x18142f682d31556 0x1f340eb84d50ce6))) (q (q (w 0x11dc0b3830f0656 0x6b4374803706ca 0x2dc06e8add027e 0xb143b687830942) (w 0x21942bc82f9058e 0x1f243e3885d11ce 0x1b22250c7970e92 0x88c11087cf0706)) (q (w 0x2dc54f83f68d23 0xb4c2fd85e504ee 0xd8c34886e902ce 0x1b240b488de953f) (w 0x15e454f805d00fa 0x237e163876d033e 0x27411c84b111d5 0x126c0e781d5002e)))) (q (q (q (w 0x83c109827704e6 0x17ec41285e50cb2 0x2a7e0cf857905a6 0x1b2426281cb0125) (w 0x88434884c58a3a 0x20dc3e78a9f042e 0x1d243e485790fa6 0x23241bc19f0f2e)) (q (w 0x1a443648361068a 0x14dc3e84a9f8442 0x127411b824308ee 0x17ec2f2865904e6) (w 0x20dc50f8a9f05a6 0xf94374816710c6 0xb143c1857907f2 0xba4163876d033e))) (q (q (w 0x26f423e483791be 0x75400b809d0486 0x9dc139849d03ae 0x179432c820f0426) (w 0x15e416985fb104a 0x258c0494659833e 0x85c11086910d92 0x1e5c3a488630cb2)) (q (w 0x59c37449bd85d2 0x1a4426287ce953f 0x196410b82230442 0x1e5c3a489bd10c6) (w 0x237c41b8a9f05d2 0xb1c162876d0f06 0x1f1c42e88e710ca 0xb42250c4a11222)))))) (q (q (q (q (q (w 0x1baa262c2b302be 0x1b2c02e88d502ca 0x115c43288e700fa 0x234434646918942) (w 0xdec29583670fb6 0x121c173824314ca 0xe441da84a90fba 0x25b425283c908ee)) (q (w 0x1f5c17c8a77035a 0x8843488195033e 0x239c2bc807d0d96 0xb143c282c70ede) (w 0x36400384a108ae 0x1baa346c85d10ca 0x20de32c869182b6 0x218e174874d0f32))) (q (q (w 0x2441a1820500b5 0x1b2c1c1851b06c2 0x85c11182210fb6 0x244438583f710c6) (w 0x50453c810d015e 0x239c00580d90d1a 0x1e14163876f10ba 0x128422b8865058a)) (q (w 0x2b04023874e8d1b 0x8843ed86cb0706 0xf241fa48638446 0x1c2a468c2fb1252) (w 0x250408782e9106e 0xb143c2874d0f32 0x1a3444d814110c6 0xb1c3b7885d11ce)))) (q (q (q (w 0x20de250845710ca 0x250441b82f90fad 0x239c4328aa10e9e 0x226c250845710ba) (w 0x59440f48378d1a 0x21c41be87db0d96 0x207e173832306c2 0x218e3ed8a47100d)) (q (w 0x235611081650cb1 0xe0c1b080450119 0x207c43188d50d96 0x179441c85fb0936) (w 0x24440cf82770bd2 0x239c17482f907d2 0xb143c2874d0f32 0x3743a780b71136))) (q (q (w 0x217441b86eb0d1a 0x115c43282c70ede 0xe0c365481f8942 0x88c11087db10c7) (w 0x1f6c0b2886291ab 0x1a04302850f05a6 0x12a426a86730cd6 0x1f5c0d684a508ee)) (q (w 0x23544958195033e 0xc3c19587d903ae 0x207c1b1836506ce 0x2dc06e874f0dd6) (w 0x1e14346889b106e 0x115c16382c50ede 0x15e4473885d0942 0x1aa2250c8ad10ca))))) (q (q (q (q (w 0x25441f846818102 0x137240fc3b30d1b 0x129a41bc4e51486 0x10d41b0486385f2) (w 0x239e44382789137 0x23aa495c2f90359 0x11520ccc1a10332 0x21924a0c5770692)) (q (w 0x219209bc4a1026e 0x19624a8c4a10272 0x8d41b0465985d2 0x228a4dec329046b) (w 0xca439c4a438446 0x1a3455082350766 0x115c3b68139058e 0x4dc16384a10ede))) (q (q (w 0x17741074a7990ca 0x1bac22b86e8953f 0x1a341d9873c95bb 0xec432243b39542) (w 0x90c40f8aa10d1a 0xb4c2fd85e504e6 0x9ca1d9c3b30286 0x26f41d94adf8486)) (q (w 0x196446f43b3858a 0xb143e387970f06 0x17ec412820f02f2 0x12840a1857905a6) (w 0x6e232cc19f10ca 0x164403984ad0066 0x16240e782390b4e 0x1e643ea87850b1a)))) (q (q (q (w 0x5e401d865908ae 0x1794107821304e6 0x30c2fd8601104a 0x15e452182d30176) (w 0xd3c25081430256 0x2194111819f058a 0x67c11183b315ba 0x254453c84a10af2)) (q (w 0xc7a019c865026e 0x6e63468235074e 0x219409b84a10272 0x1dbc22b876c846b) (w 0x2544423896c863f 0x244417c880506c6 0x25b2019c033046a 0x8d617c880515ae))) (q (q (w 0xece1e483e51091 0x19663ed84570f9d 0x146c0eb8217107d 0xd8419083431226) (w 0x50c2bc82e710e2 0x2a8401986590942 0x24440cf82c5121a 0xfdc163831f046a)) (q (w 0xece1e788650766 0x75c10b84a90d3d 0xd0c489851b0a2e 0xb9c43883610642) (w 0xfc41fa82e90796 0x8d4488819f0766 0xc7c1628aa1121a 0xcc32c8865058e))))))) (q (q (q (q (q (q (w 0xb6c24488ea8067 0xece17c84a4863f 0x219425081390065 0x15e61d382e68067) (w 0x4dc01989510371 0x81c14b40339596 0x6e6136828a826f 0xa6014802b094d)) (q (w 0xfc21aec35d106d 0xca1d5c3ab079e 0xce25088650276 0x1f5a09dc0051579) (w 0x251c17344a1833e 0xcc456885c8cb3 0x1a7e25d84a28067 0xca357c3670d5d))) (q (q (w 0x120439f483f912a 0xcac479484785ce 0x2cc093485d800a 0x11e429440b381f2) (w 0x138c151825681f3 0x13dc2bb834104d2 0x13e415e85768547 0x252c43982670d46)) (q (w 0x2acc17344e38ad6 0x14c405882a309c6 0x1392151c5450a66 0x1ae2271c4df0686) (w 0x1b12432c06300e2 0x2196432872300be 0x1dba438c0711199 0x3d438244a18942)))) (q (q (q (w 0x1c2a46fc77f0e46 0x88c28548f381ea 0x14262c18508921b 0x1912485c90b0af5) (w 0x1cf2322c00d0012 0x2446007800d0012 0x244e21883cb0779 0x3c004800d0c25)) (q (w 0x154e1e9855292a3 0x120425349bd8aee 0x2af624084a294f3 0x137a565c3cb0775) (w 0x104c36c4ad789f2 0x104c3744add8e2e 0x13c428c4ae18fa6 0x2b962a2857695c7))) (q (q (w 0x1402573c4790ee5 0x38a280c5770692 0xb9a574c3f112fe 0xf4c5114aeb870e) (w 0x2bb620986da9447 0x1462577c2e5071d 0xdb42384af18382 0x288e511857695e7)) (q (w 0x270257ac4bb0a31 0xd1c1c749c189fa 0x11c257bc895071f 0x1ca42c38a97952e) (w 0x57c57b837f0066 0xafc37c83670d72 0x13f451182bd0e3e 0x161c0b18a9695ef))))) (q (q (q (q (w 0x2bdc1c580330e52 0xaf415f871f0df2 0x2a5e27e83671446 0x2bde2a882bb0aed) (w 0x133c0f883371489 0xb4c16784710932 0x18143238839120a 0x15ec2d1839b0822)) (q (w 0x1b6c0b1858712b2 0x1c8438c8549118e 0x11ac019825d0e56 0x120c2b384a90e5e) (w 0xf041e789a90e5a 0x494235842308aa 0x2be644a8728948b 0x257439386f9148a))) (q (q (w 0x139c1a48551115a 0x2602522caf709e2 0x70428f49818b0e 0x15b42b88af095f7) (w 0x29b257ec4c11296 0x2bfe5128a6d8982 0x289457f8a0f0ad1 0x1b6a507c4c115fa)) (q (w 0x28cc2944afd82ce 0x291450789509467 0x90c4638a32941f 0xa24251871d0e5a) (w 0x28bc2b68487037a 0x151439985390982 0xcc2c38a0f0e3e 0x252a144c94b08d6)))) (q (q (q (w 0xa2457c48c78a9e 0xc2420183a28513 0x11bc121833d016a 0x2cc094812708e2) (w 0x16c443f82991522 0x17f430185ef0c72 0xacc07d82cf0bf6 0x22b44ae87270df2)) (q (w 0xcc394858702ce 0xa1c36d871d112a 0x15da059c72b0e42 0x2cc2b540b589e2) (w 0x1c7c14489510aa2 0x23bc4f540b3941e 0xf3c37c82e709f6 0xcc394895d144a))) (q (q (w 0xfe4507871f112a 0xc4c39340b38166 0x4a6189842a824f 0xef44fa80070605) (w 0xcf650f8ab88513 0x16c6240899d0545 0x7262b281c9098d 0x1b6a2b2c1d709a1)) (q (w 0x27da2fec6f902ba 0x211e423832109ee 0x2822477c05103c9 0x196226cc84709b2) (w 0xc9624084d9064a 0x120419284e30cb1 0x144fc830089b3 0x138c17384d90662)))))) (q (q (q (q (q (w 0xc964238481064a 0x27dc4ca848113f1 0x18b447044d9864a 0xe4436d840707ba) (w 0x152c39885310afa 0x2694254899509e2 0x1c9c23084d90e4a 0x211c39182e90902)) (q (w 0x136619289f70e6a 0xc944fb89471329 0x22d2192c4d90902 0x267c4a884f910ea) (w 0x15141518533049e 0xc9619284d98902 0x7840d689fb12a1 0x120425381bf000a))) (q (q (w 0x7920f0c3251046 0x138e2a6853304a2 0x129c0df81fb12a2 0x78419288230902) (w 0x12040c884e28cb3 0x1a6430944e383c2 0x1c12981ac8d33 0x146a34cc4a70d32)) (q (w 0x14cc2a284c7152e 0x25440fb81df0d32 0x6fc0f0865909c6 0xc944118481094e) (w 0x131e34b854083c3 0x156c10d8599081a 0x1a6c285821f0abe 0x9cc2f485e5119e)))) (q (q (q (w 0x65439587190db6 0x93c38e857d094e 0x9742a68533046e 0x13e439a873112a2) (w 0x12a429084d909e2 0xc9441184a7037e 0x12040f084df09ce 0x7861938360837f)) (q (w 0x86e0b38587114d 0x87e23c883b0735 0x93e3c884070dc1 0x1f7a192c40110a5) (w 0x103619286f70806 0x14da26cc8410f71 0x13643e244e38722 0x100c3d2440d881a))) (q (q (w 0x1904548454d8dca 0xa0c56945e98722 0xea41f885310152 0x1cca141c3cd1566) (w 0x31436d41bf837e 0x1a660a28a368cb3 0x21ac35c81690e51 0x20ee022805a9047)) (q (w 0x11d2420c1cd09c1 0x1c43b448479232 0x21ae55a876a90a7 0x238630880650b2d) (w 0x244a4a2c3e71289 0xc9426c4913815e 0x136623189ae864b 0x2a02351c00f0d45))))) (q (q (q (q (w 0x11844b3494788be 0x265623489ba92cf 0x284a42fc46310bd 0x119c52a499d88c2) (w 0x26be22e8aba88cf 0x2bca18fc17d063d 0x161c4f949bb8b06 0xe8e16c83a293e7)) (q (w 0x261231fc4610c7d 0x11a43a949858b06 0x280e2bf8a028ea7 0x662486c5831219) (w 0x11944e6419982ee 0x270e2c089c2939b 0xb724aac58112a9 0x1404442dd88ae))) (q (q (w 0x1c0754087810e 0x11644ea408981ce 0x3ae22d89ba81cf 0x21524ddc45713d5) (w 0x116c4c249d58b0a 0x189e2308626930b 0x276a501c1671405 0x161452149db88ca)) (q (w 0x70e2c281c2941f 0xd5a509c2b30bcd 0x1164177836f00c6 0x279e01389e688b3) (w 0x226a519c4790931 0xcfc1984a37864e 0x137c47784dc9487 0x1b2c1b887a891df)))) (q (q (q (w 0xc0618084a6948b 0x157a52ac31309a9 0x29c08e469d8d3a 0x29e05380e2823b) (w 0x149a02dc34d00b5 0x101c36d434d8732 0x154e2a98a3e8a4f 0x612540c02f01c9)) (q (w 0x2ad6004800d001e 0x17da0bfc00f02fd 0x12ac2ad45f78b92 0x2b4e05e85969577) (w 0x184208cc32d0231 0xf3c2b5432d94a2 0x3144174a518a9e 0x90c13a482f880e))) (q (q (w 0x1ac4311835895e7 0x2c06145856a95ff 0x24006800f0db9 0x34004867c9607) (w 0x240c04b05801e 0x243a14b07801e 0x1da23a1c00f001a 0x1c22584c7ad033e)) (q (w 0x4cc42f8b0b81ea 0x2c3e25d8a1a961b 0xa640eb80f50e21 0x2c342da85f1052e) (w 0x2c4e2a285689623 0x1f1a58ac4790f95 0x2c2a58bc7a90626 0x158c51f4b0b820a))))))))) (q (q (q (q (q (q (q (q (w 0x2c6e03187b29633 0x2c7606880bf0dcd 0x256258fc57f1065 0x1b84590c57f0826) (w 0x1bd2591c0330f0a 0x2c8601987dd1642 0x3400780090e9d 0x19440b08010964b)) (q (w 0x586006800f0012 0x1be2328c57f1069 0x1e02593c0fb020a 0x2ca6370871f0182) (w 0x1bba435cb1d10d5 0x2cae0cf8b1d817e 0x217a596c8bb12cd 0x186a42bc21110ae))) (q (q (w 0x2cbe006800f0012 0x67c10785d915bd 0x1e143ec87d703ae 0x19122ecc7dd0ede) (w 0x17c42b4645801e 0x2a7e54f857a9663 0x2cce3bd819f0fe1 0x1a3259ac3830a39)) (q (w 0x11a43ab468d8762 0x2cde06882768eaf 0x84c107803b15b5 0x126429c893c95b7) (w 0x221c32e855b04e6 0x77c56b493d9032 0x2ce60e6820e95af 0x1baa59dc22305a1)))) (q (q (q (w 0x90413c4b3d829e 0x38a5a0c09b167f 0x2d0e0058005050e 0x1ea25a2c5511189) (w 0x17c40b4b4780e2 0xc4c3f54b498442 0x2d2e1ab835505de 0x219c3ba819f0fd5)) (q (w 0x7041184b4d8426 0x16142c087fa8463 0x1bbc0a7872c969f 0x2d4e05483f096a3) (w 0x4ca5aac88b0855 0x2cc25abc10500be 0x17c3924b3183ae 0x2d6e30289f296b3))) (q (q (w 0x1c924b8c40f12e1 0x53c3734b5d90d6 0xaf415d85928dcf 0x2d8602e836296bf) (w 0x29625b1c07b0d51 0x24142684a5980ba 0x2d9e0dd8a1a96cb 0x2da603b832906c1)) (q (w 0x15a25b5c1010b11 0x2a2c2bd4b6d8976 0x11740ab89ce9517 0x2dc619084e096df) (w 0xf341dd4b7389e6 0x3342c44b758a6e 0x2de61d1842896ef 0xcb25bdc4bd15c5))))) (q (q (q (q (w 0xf142a1432d86e6 0x2df62be8aba8a87 0x11f25bfc0710bad 0x7c10a849d03ae) (w 0x172c2d480d5002e 0x2b7c11c8241154a 0x2e060cf827304ee 0x126424e83070971)) (q (w 0x9045a089788973 0x146a120c57b0bda 0x2d064da89999332 0x2daa5c1c19704e5) (w 0x2e162c88b6b81fa 0x11b25bbc0c716ed 0x75c4854b87881e 0x2e2605b82769217))) (q (q (w 0x1134090841d08e9 0x113420e4b8b8892 0x161c5b74b8d88ea 0x27cc5c082cc971f) (w 0x18142ee85ed0cba 0x2e3c2c3857b0d5a 0x1ee401987450f76 0x22d25c0c7810ed6)) (q (w 0x7340eb87bf09e2 0x16ac06a8017042a 0x86411c87c1030e 0x9cc13b8223043a) (w 0x17742f689f3059a 0x15ec5b782410c0a 0x1dac3c087450f76 0x9063dc85870066)))) (q (q (q (w 0x1f0c56f85ed0af5 0xcc3b587810482 0x1eda120c7b90b0e 0xa6c4748109115a) (w 0xb3410c8207052e 0x1aac2bd85f10c0a 0x1e043a287bb0f2a 0x6743dc85870066)) (q (w 0x1ef4120876b032e 0x13ec17342419702 0x14a42a1852a8b57 0x172c34b847b0a87) (w 0xa8a45ac5910b32 0x25743834b6f8902 0x1e041208b818566 0x2e4627585648483))) (q (q (w 0x61c23d853d0a51 0x1942ca447b8caa 0x2c412b465580d6 0x2e4e278851a84af) (w 0x131a120c8950481 0x2662263c599078e 0xdfc28e4b95879e 0xc062408300972f)) (q (w 0x139447f804d1135 0x10525ccc327106e 0x1382171c2e30c6e 0xb9a20ac1f70402) (w 0xb9a27fc51b09fe 0x13fe27f83898712 0x164a31bc1d7052d 0x15da5cdc22d0456)))))) (q (q (q (q (q (w 0x25525cec26f04da 0x17ec3e2840d14fa 0x1ee42c385a30d36 0x7145894a7d8066) (w 0x130e2618a28838b 0x27ea5cfc95d0581 0xf1c2a049fb8902 0x13ba1e3c55b0abe)) (q (w 0x88c47649f193e2 0xcc2d18a7d0f82 0x23b63e287b90b0e 0x19ca53ec33909dd) (w 0x139c23b85651396 0x12f40d385190946 0x272e27d892c834f 0x179a5d0c2230bcd))) (q (q (w 0x161c5d1c7811702 0xab45028470974b 0x85c5c983671446 0x28162c384f1174a) (w 0x1e04459823710f1 0xce433d84ee90f3 0x2e962b284d50b32 0x1aac485866b047a)) (q (w 0x1eec43c87c308f2 0x1e040eb85030e8a 0x2e045d18219043a 0x1ef450287bf0906) (w 0x11c23a2c5870f02 0x2b8c1b3821714d6 0x1d1425d858710f6 0x13f40d3859290f3)))) (q (q (q (w 0x1e042f3821715ea 0x1efc12084bb1452 0x1e043a288791702 0x69e3dc85870066) (w 0x1ee42c38033114d 0x23b40d387c10446 0x69e11188a68067 0x1352280c5510a01)) (q (w 0x1d1623c86ab0cd6 0xce3dc88e50065 0x4cc466801d16d5 0x1ac42dd8071042a) (w 0x12e243cc39b113a 0x217a472c5990cce 0x5c45c648ed80e2 0x22540194a058702))) (q (q (w 0x241e18989068067 0x2e3252cca5909a5 0x842535c449070a 0x13043bb4b8180c6) (w 0xb641f14ab19562 0x2b242bd4ba385aa 0x2e9e1fc88989593 0x97c15cc5f70571)) (q (w 0x2ea617785f48bef 0x15ac5d5c3cf083d 0x1304116851c975b 0x214c38e4baf8706) (w 0xf54435865890a7 0x2ec603881348cb3 0x345834bb38182 0x2ed62a286bc960f))))) (q (q (q (q (w 0x10a25b8c4f716e1 0x13725dbc64107ae 0xaec5924bb99482 0x67c4554bbb857a) (w 0xcdc03588e09157 0x10ac55f839f0786 0x22ec184884f0852 0x1aac419857b12b2)) (q (w 0x8b435148e181ee 0x2edc2de4bbd8456 0x26425dbc9590d62 0x192c07549918446) (w 0x29fc075464b9322 0x3dc3e7499186da 0x220442a4bbf8e26 0x162433a485581d6))) (q (q (w 0x1e5c313879c9783 0xad42cc4bc385b2 0x1ee25e2c2cf0c22 0x213c55f4bc78b0e) (w 0x2ede0828bb69793 0x1c125e5c23712f1 0x26ba5e6c7a701f6 0xa4c5644bcf8b76)) (q (w 0x1562564cbcf0266 0x8422acc48f0916 0x12ec2b64bcf8526 0x2f4e2dd8abe97a3) (w 0x20cc45d83370855 0x4143b24bd58d56 0x2f661108b3097af 0x2b2247bc8f70fed)))) (q (q (q (w 0x1472564c1570b0e 0x97c1394bdb897a 0x2f7e15986b697bb 0x2f8627c82bf15c9) (w 0x2a94099829310f1 0x161c4d78ac90b76 0x21e6157807102ae 0x2e82564c581034d)) (q (w 0x90c4bc4ba18b0a 0x58c0b486b697c7 0x2e1e1b58b8697cb 0x2f9e2c384010abd) (w 0x34004800f0c99 0x2fae0b1870497d3 0x2fb612183990a55 0x2fbe2c381631425))) (q (q (w 0x1f243a487971125 0x1f943cf889297e3 0x2c44394bf38eb2 0x16525fac5310a66) (w 0x2ee25fbc1070212 0xa725dcc2e709ee 0xc5c216429d83ae 0x7dc5834bf98206)) (q (w 0x1e2c4b3870097f7 0x2ffe0cf8a3297fb 0x259c0a58bc90c85 0xc4c07b87528c87) (w 0x1cbc5ab86d08ea7 0x2aec3c84bc98f16 0x2afa55dc7890f1a 0x75c3f94c019112))))))) (q (q (q (q (q (q (w 0x1c438f4c038f1a 0x2f243e64c058efe 0x301e0b386f29793 0x256257ec15715f9) (w 0x243a54c098806 0x1bda605c00f001a 0x52c36c4c0d8182 0x16f22fec5fd02a2)) (q (w 0xbbc3f64c0f91be 0x1b9420987b49823 0x305620987909827 0x1b8260bc287150d) (w 0x237c4a94c15982a 0xdb44064c198dca 0x11ac23784711826 0x1bcc0ae87129837))) (q (q (w 0x307e1938836983b 0x1af2610c6a31165 0x21c46074c239566 0x309627888ee981f) (w 0x309e4a388a5101d 0x20d2614c8ff10b9 0x4143604c2b86da 0x4d4098805f0d92)) (q (w 0x36c0708184985b 0x1e3442f87ce985f 0x30ce17c88429863 0x139261ac2f907e9) (w 0x240bf41e383c6 0x4143d3417f801a 0x4d40988071180a 0x30e621083f0986f)))) (q (q (q (w 0x1d8a424c2f91091 0xbe444b851b0686 0x1c0407b87829877 0xc601881ae987b) (w 0x6be3c8890b0fed 0x1c2261fc6550bc5 0x1f02416c82d101e 0x1c12620c6f30806)) (q (w 0x241e3848711120e 0x22a08ac1150d19 0x2c6c36a408b806a 0xd60e580349637) (w 0x196202dc20500b5 0x115c54841cb84e2 0x19662318bf8840b 0x2e1a4b8c45b12e1))) (q (q (w 0x6442a94b878afe 0x11962328bb28aa7 0x1d4a5a4c1531691 0x12344f84147828e) (w 0x20a62bf88288ea7 0x2d2a22ec45d1419 0x5ec474445f88be 0x21562c3885491d3)) (q (w 0x3002234c46910e1 0x118457f487188ae 0x115e22b88e093e3 0x2e1a470c57f12e1) (w 0x1184094445b88b6 0x11862318b568253 0x234a231c5831321 0x160445349718b02))))) (q (q (q (q (w 0x13fe11584fe914f 0x21c2325c5850c95 0x52c22b48718296 0x115e1b783548297) (w 0x26464f3802b1599 0x1c420fdc1fb160d 0x2836485897901f6 0x2b3636b84070d69)) (q (w 0x1ada57fc24f0f01 0x25ac36d46b7829a 0x1cc40a2871292d7 0x25ac0a286b69697) (w 0x1ade5d18794828b 0x28364858a0d0f99 0x1e063c084010f09 0x1a763c8869d0f09))) (q (q (w 0x1c2a5a5cb4b0de5 0x27145484add95ba 0x27162f786390532 0x24ea5abc0f50531) (w 0xe1e1c38aeb1232 0x2afa48cc3f913c5 0x1e0c38086c100be 0x174400081a49277)) (q (w 0x60bd85c50bbe 0x4244848d0ac9 0x8540f8825f0366 0x75c433829d0536) (w 0x16e42f8866b113a 0x1cba000c1050b6a 0x56435c41a590d2 0x5160a2896b0df2)))) (q (q (q (w 0x1f6a0accc190e45 0x17463fd87c10802 0x1c9a2efc7810f21 0x4a22f8cb271616) (w 0x24ec38f478181f6 0x297c12989fe90d3 0x88c107493b876a 0x278e0b386e092d7)) (q (w 0x29724ffc2c715f9 0x27fc0d34b8780ee 0x11ac4068958834f 0xb1c3984ba3834e) (w 0x69e0d38ba302ae 0x1b6c60a880f15c1 0xea429a4ba3816e 0x2fe60ab87229767))) (q (q (w 0x30060b181670db1 0x10a260ccc090ded 0x1ac432089591232 0xfc41e78c389233) (w 0x306660c87c49887 0x14aa38dc71b11a5 0x122622c17b02fa 0x41436d404980a2)) (q (w 0x2e8e06f8ba2988f 0x249a624c6fd05cd 0xd9c4aa4c4b89e2 0x1a6c32385fb08e6) (w 0x31360d38c150b46 0x2e8c1638c471231 0x256420084130066 0xb0c35885bb189a)))))) (q (q (q (q (q (w 0x240c0fc85529233 0x6044814553984a 0xd0c4934181830a 0x31221a1c76306be) (w 0x25625d1c2e506f6 0x309248cc91915c2 0x2462623c90303f2 0x12d41af4919915a)) (q (w 0x2b40578536989b 0x5a40b386b4815b 0x1cbc0948722989f 0x24664ff891898a3) (w 0x23da4ffc383170d 0x314e11082110aa6 0x1fdc47b830f1211 0x1ed42a9838306c2))) (q (q (w 0x1184476805d0dae 0x19ac161879110c2 0x1f4c35886ab0b76 0xb1c39a8157034e) (w 0x24643fe84850fe2 0x2da61c18b689213 0x662629c05f18a5 0x23dc0d78215047a)) (q (w 0x15ec2ee87e90f46 0x3f410c85530f22 0x1c443c81330bce 0x314c36b8b690f6a) (w 0x16ec2ee82c30f22 0x1d840d386b10af6 0x1cd40ab87e90f46 0x1fc43298037058e)))) (q (q (q (w 0x242448c87fd090a 0x10b411b84e2806f 0x120c3fb830f053a 0x1ed41c189ff06c2) (w 0x1184476805d0dae 0xb0c3c8810510c2 0x15ec2dd86410b42 0x1cd40ab81a70d62)) (q (w 0x194c3e98037058e 0x2f3c2f340379232 0x1b5c02e82210266 0x16ec1948b691136) (w 0x6be2bd85dd0d62 0x8f63da8879171d 0x1fa43d18761035e 0xdc161879102ae))) (q (q (w 0x194c1638735034e 0x2e8c19940379232 0x1ed42a9838306c2 0x218447686d700ba) (w 0x1774161879118a6 0x1f4c358857b0b76 0xb1c39a8157034e 0x246424280370016)) (q (w 0xc3c182835e835f 0x1fc43fb88f70e8a 0x207a230c3830ffa 0x2c60f846101b6) (w 0x314c36b823d090a 0x15ec2ee82c30f22 0x1fa43d18761034e 0x121401b82c70e6a))))) (q (q (q (q (w 0x30620d7c1af1232 0x6bc235893b02ae 0x24641638735006e 0x6be06d868c806f) (w 0x24a211ec1d70fe9 0x118600388d1077a 0xa12271c0071321 0x218c29784a50392)) (q (w 0xa162a58bb28393 0x246a0b9caa702e5 0xde61bc81210752 0x194e1678bdf0d81) (w 0x1d164ea8223113d 0x218a40fc07f14b9 0xbe453b8ac5030a 0x21e61d489b690c3))) (q (q (w 0x9ca0e5c1cb16b9 0x8ec139489b833e 0x1ddc44d87ec913f 0x234606c8a689137) (w 0x14ca47bcbcd0535 0x24262b5894b126a 0x264a48dc4bb1349 0x106c1e583d3136e)) (q (w 0x24ee162878c926b 0x1c024c8c2db13b1 0xcba4c9c6e102b6 0x25a409449d98682) (w 0x273e41f89ce93ff 0x29a6015802707e9 0x10a253bc00b15d1 0x1ea2214c83f020a)))) (q (q (q (w 0x5a43624ac597f2 0x55c3934b5d8f52 0x2ece0a886f29747 0x20fc1898b2716a9) (w 0x2fe60a786d897bf 0x306641f883d0e2d 0x2562629c1670de1 0x25a45484c55907e)) (q (w 0x2f7e0eb8bde92d3 0x18dc26a8997084d 0x18e42f7831303ae 0x1f622f7c83f0cd2) (w 0x594365463998a6 0x4a2334cc4f0dd6 0x75c5bf49978c76 0x176c10a4b7f842e))) (q (q (w 0x1f1a2edc83f033e 0x13d44a84ba39746 0x254628e851b0982 0x2652627c1571679) (w 0x222641f836f1112 0x2656116822b1815 0x10a2461c3471185 0x1f6262bc1051116)) (q (w 0x27fe41f87a913fe 0x230a62cc3470df9 0x263a62dc341082a 0x53c35a498f8982) (w 0x317e60387da98bb 0x14a13ec0a904f9 0xd2c4b04087810e 0x127c2984c61868e)))))))) (q (q (q (q (q (q (q (w 0x2fe2631c3ed0ace 0x27f43134bf98292 0x1e9c1b687ce93fb 0x1f1c476872898cb) (w 0x56c0eb88f498cf 0x1c1437287af0566 0x2a4438848f5979a 0x1aac45d883f0c4e)) (q (w 0x27743824bcd907e 0x2dc4164c69907e 0x4a41c8872f07e2 0x1aac45d8b27179a) (w 0x20b641f86b10b76 0x3062635c83f0b45 0x231416682b315ba 0x230c28b82170952))) (q (q (w 0x31ac2fd83470692 0xacc37f4add918a 0x8dc05b8a0d0c0e 0x11541e5828507e2) (w 0x20fc46282c715ba 0x1b92506c89512ba 0x20fc3d48c131302 0x1c140b189dc9303)) (q (w 0x2b7641f88c50f52 0x306c3ec87810e15 0x1aac35888bb10fe 0x1e0656e88c5107e) (w 0x280e1598a030dd1 0x1e043e987090f8e 0xd4c3854781907e 0xfb407d82e90e26)))) (q (q (q (w 0x22ec31183910252 0xc4c35586b1179a 0x1f1a5e6c639107e 0x1e045e6870902c6) (w 0x1c123c0c8c515ba 0x2b763d487a7040a 0x257450688950f01 0x23d646288f48f03)) (q (w 0x1f6438589670e51 0x20b435585fd1176 0x20b647a88c5107e 0x2ab422a8bcb0509) (w 0x2c2c44486c916fe 0x1f3439381630566 0x20b43d387090f8e 0x1e0444a883f118a))) (q (q (w 0x1c2c0a4872891eb 0x28643e745fd8bfa 0x17f441687a70f8e 0x1e0444a88c511ea) (w 0x2a429b4781907e 0x1e02416c3f115aa 0x2cf4394478192ba 0x280c38448f595fa)) (q (w 0x22544ee870a9407 0x22544624a0d907e 0x28364ae8a0d1433 0x12041a489f908a9) (w 0x20fc4ee4aad9412 0x3ac624871293bb 0x22ec43f8c691522 0x11541a386ab0d62))))) (q (q (q (q (w 0x23144c483910796 0x1f4a57ec83f08d6 0x1e045568afd1406 0x257441f8a0d08d6) (w 0x1c8c1b687309407 0x31641e58454941b 0x13c450488951312 0x2bf644a8aac9413)) (q (w 0x225441f89690e15 0x1e0457e89890722 0x113c504496992ba 0x1b2259ec8c5169e) (w 0x11d43848aeb02be 0x25a43e38447089e 0x1e045018143167a 0x1424276850e92d3))) (q (q (w 0xdb44c284ab0812 0x1c0c389870f08b6 0x2a4456e87170e1a 0x1ac4323867f0c82) (w 0x13b641f846b0b46 0xcd427681630e11 0x26241c883cb08aa 0x2cf42648a0915fa)) (q (w 0x25a423587811406 0x142611182cc89db 0x2502276c95d09d9 0xb1c43982850372) (w 0x23442a2894b0b9e 0x3184043818a8373 0xd2c0ba828b1442 0x9b416081fd10ea)))) (q (q (q (w 0xed41e584551282 0x173c4ec894b18c6 0x6e408f85450ace 0x21e14684ed112a) (w 0x1c9c3918bdf0e5d 0x7f401188651622 0xd2c15682c102ea 0x250411b8267068e)) (q (w 0x120c4fc853308aa 0x15144a585cf010e 0xa3427688950372 0xa340dc85fd107e) (w 0x8e4ae84ed112a 0xb02043c5450b61 0x2504350826d0406 0x173c2a2828d112a))) (q (q (w 0x29142ce411f8796 0x1f3a0dcc7db0b0a 0x257408f45a390aa 0x173c01180871312) (w 0xf3c210402389da 0x3162043c023112a 0x261460e411f955a 0x108641f895917d6)) (q (w 0x1c443f982231375 0x3ec0eb8b5489db 0x106c3ec870b162e 0x7f45ca45b1907e) (w 0x120c45982690582 0x15144a0828d1372 0xf3c22a8349068e 0x1e0601180870836)))))) (q (q (q (q (q (w 0x191c2d085ef11ed 0x301a2f7c1d70c9e 0x11bc2368beb06da 0x13b2468c83f0b0e) (w 0xfe43c088d10bde 0xf3c4a082ad0b62 0x8c043841b0a8a 0x16c607d89c489db)) (q (w 0x85c22a83471729 0xfe4384815d1132 0xf3c4a082ad0f8e 0x21c374841b0a8a) (w 0x1f3a2f7c83f0046 0xfe444c85ef0446 0xf3c4a085ef855a 0x1ba4384815d0a8a))) (q (q (w 0x21c20d84ed0f8e 0x13b64ae883f0046 0xa6c29a85e90be5 0x80c59281cd04d2) (w 0x151443d84c109c2 0xa6e41f80fb055a 0x17ec14d8957059d 0x1c2c07d815b138a)) (q (w 0xab42a2841b0dd6 0x50c44c429b907e 0x79403a804d0282 0x251462b80b3045e) (w 0x73413485350722 0x13841018217156a 0x21ec5c984c109ba 0xab42a283f9051a)))) (q (q (q (w 0x20fc2d8404d907e 0x88c0b388988b63 0x191c2d886d90e26 0xfe414d804d11a2) (w 0x13641f82ad0a8a 0x1ba4384815d0bdd 0xd241a0804d0f8e 0xf3c4a08455068e)) (q (w 0x21c20d84ed0a8a 0x8e4ae883f0046 0x1aaa043c83f0bcd 0x56c37c415d965a) (w 0x1a6214dcbf90db6 0x1c5c39a877b01ee 0x22e2276c83f0dee 0x2d4c57445e786de))) (q (q (w 0x179e41f85e68bd3 0x17be41f89970265 0xd641f7c39107dd 0x17ce41f83130c4e) (w 0x1e123c0c4090745 0x189c3ec48b993c6 0x23de1b687f291a3 0x27524a2c1e90555)) (q (w 0x1ec437281671402 0x23da4b4c83f0f52 0x20fc1ac83570626 0x265e111846291ef) (w 0x1cc437980bf1761 0x179a4ddc83f0eee 0x278c591415582aa 0x1bca2f3c7850f22))))) (q (q (q (q (w 0xf3c4c449c5817e 0x2cac39649d98796 0x85c59c49e3833e 0x1fb40cf87769403) (w 0x28260b388549407 0xf4c51d894b1601 0x120c4fe4a218796 0xab45ad49fd8f16)) (q (w 0x11bc4a086e10c9e 0x1c040b183f9079e 0x1e32522c83f0f0a 0x58c52289a910aa) (w 0x151444687850e02 0x179c2a289fd12ba 0x22543bf8783111a 0x18145e245e78046))) (q (q (w 0x8941138409081e 0x3ac231869d0c9e 0xcd408f878d0956 0x1df43c3877f0e76) (w 0x1c040b187910afe 0x8c55687890f0a 0x276422a469d907e 0x179c44a8aad0d3a)) (q (w 0x167c5c9469d92ba 0xb0416781fd0c06 0x13c45728b9d055a 0x29140b185cf126e) (w 0x22342a287850e02 0x1a745b7895d107e 0x167e01188950bce 0x1c5c3fb815d0e69)))) (q (q (q (w 0x20fc45349fd907e 0x22ec0638b78948b 0x16f45ea83090812 0x20fc58f89590d56) (w 0x1c1439180f715bb 0x1ea43d587a70f6a 0x231429083d51623 0x22542cf82c50bfa)) (q (w 0x230c10b88a69647 0x82c2f94b2d907e 0x17b431080b704e6 0x15ec1cd88a70c0e) (w 0x31c50345f3907e 0x2afc22d8471019a 0x180c2d9887f0262 0x229e41f80f70bf6))) (q (q (w 0x14741b3807110e1 0xab451f8b05097a 0x1b445de88a7059e 0x1cbc3ec80f71112) (w 0x9442f987550fc6 0xf4c14283cf046e 0xb1459684550782 0xdac3c045f39786)) (q (w 0x2c7c4ac80ff06d2 0x1be4385862715ba 0xf542f9870d0e22 0x27f441f82c50a42) (w 0xb142fe88c5058a 0x17ce59188950b3e 0x9741b789950d91 0x206443f83c708e2))))))) (q (q (q (q (q (q (w 0x183c2ff86030d2a 0x12a4207840905a6 0x230c28b89c3042e 0x1e5c19a83470692) (w 0x11ba1b7c83f0f92 0x1f1c301887f15c2 0x12dc1e34695907e 0x20a4324840f1032)) (q (w 0x1a5c1b3854108e2 0x12f42cc851d0cce 0xad451f8c0b0362 0xb3c10b82ad056e) (w 0xa14128869505a6 0xdbc22a83c107a6 0x1d2438487d30f8e 0x17f459185f30f92))) (q (q (w 0x167c2908503058a 0x20fc2488895118a 0xdbe162859e856f 0x1c2c3ec815d0e51) (w 0x259c389415d907e 0x20cc45d836d141a 0x16421e9c83f0d56 0xb3c1128227056a)) (q (w 0x19c3028b7705a6 0x3ac22e88710c9e 0x1cbc3f980f706da 0xf4c3aa87e30e22) (w 0x23145e185fd02ba 0x1f3c42a87c682bb 0x17f4588815d0bfa 0x14841ea82b706de)))) (q (q (q (w 0x190a0aec895118a 0x1bfc162871d00e2 0x1da43ba876d0ede 0x57644a859f02ba) (w 0x189c4ac83911315 0x102430442b7907e 0x11bc0378069013a 0x84c1398277095e)) (q (w 0x20942f2893d10fe 0xb4c2fd85ff0c06 0x31221e9c83f033e 0x120c4fc8455068e) (w 0x2402257c89502ba 0x1f6c46883911316 0x20fc46287df0fae 0xdb441386f08be7))) (q (q (w 0xadc3fb87eb0fe6 0xade41f88c50be6 0xad4207840917e1 0x181440c82cf0abe) (w 0x193c3248225044e 0x1f1c25580eb08c6 0x1c243e987cb0f9e 0x17f215bc8c5056e)) (q (w 0x115419a82b7058a 0x12bc4c0848313f2 0x5762cf889502ba 0x2c244ea893d0bfd) (w 0x1ec43d684ab0ed2 0x10245f942b78f6a 0xb3c237845b056a 0x116e41f85ff0c92))))) (q (q (q (q (w 0xc0c0128a69129d 0xfe4210446387ea 0x221c13b80b708c6 0x245410e821908b6) (w 0x1f6c0cf83d3042e 0x1d643cf87130fda 0xadc19a87fb0fca 0x67c49e43d3918a)) (q (w 0x27543eb88070bfe 0x21543ef442190aa 0x231415b83d30842 0x1ddc255899687a7) (w 0xf4c3bd876f0ee6 0x276422a811f056e 0x2254462815d15fa 0x5765f587a8823f))) (q (q (w 0xade60086910e15 0x47e4ae8895023e 0x1cba1e9c83f12b5 0x288c4934127824e) (w 0x7040e2442189e2 0x1b2c0a38728838b 0x1f1c38587d90fb6 0x116e1e78a20828f)) (q (w 0x118e3d4858712d1 0x2454257cbe51131 0x2bec58945f3907e 0x120c45986a30982) (w 0x17cc0a346099372 0x8c40e38463012a 0x12fc4a58b1307f2 0x2c0a0a3c1750a8a)))) (q (q (q (w 0x2eec5f487431412 0x22ca118c2bd0576 0x8c40a38483053e 0xd1c1a5836f0c12) (w 0xab42ba82bb057a 0x167c22d894108aa 0x51e08f88950a8a 0x6e2118cab51841)) (q (w 0xfe448a84af0cd2 0x19a445b41b9907e 0x1dbc3eb819f12ae 0x130428b445b922a) (w 0x12a44b081b888c7 0x219444c845a8373 0x2c4c0e38095122a 0x5d423181c50372))) (q (q (w 0x252c1fc836f0bfa 0xaf41a3834b156a 0x115415685750576 0x167c44a89d91282) (w 0x51c1518afd0a8a 0x2564ae883f023e 0x47e04a82c30d39 0x85c60281cd0bad)) (q (w 0xd0446182c709c2 0x24dc1118ba6828f 0xab42ba81470f1a 0x58c4ec894108aa) (w 0x22543c2888d155a 0x179c01185450e02 0x257441f811f012a 0x51204ac0950586)))))) (q (q (q (q (q (w 0x47e0a184750716 0x2544c489d90511 0x4c641f8130828b 0xf7209ac83f0269) (w 0x20fc2394147907e 0x6e641f846e82eb 0x10aa099c83f0265 0x20fc21341c5907e)) (q (w 0xd2e41f8470838f 0xf821b7c83f08d9 0x20fc1f143dd907e 0xf7e41f83de87c3) (w 0xd521f1c83f0859 0x20fc1ab4355907e 0xd6641f835886af 0x205a213c83f1199))) (q (q (w 0x20fc303442b907e 0x116e41f897c885b 0x15ea236c83f1061 0x20fc356446f907e) (w 0x11ce41f86aa88e3 0xe6a257c83f0d61 0x20fc027439b907e 0x15ee41f897a809f)) (q (w 0x29322cfc83f0b79 0x20fc41a45bd907e 0x179e41f8a908baf 0x28aa10fc83f043d) (w 0x20fc10d45f3907e 0x17f641f8a128437 0x20ca303c83f13d5 0x20fc34c4609907e)))) (q (q (q (w 0x190e41f8b0c8c4f 0x1942324c83f12f1 0x20fc58f4651907e 0x1a5641f890a8d23) (w 0x2eda34cc83f153d 0x20fc455469d907e 0x1ab641f8bd48d57 0x2d22358c83f1515)) (q (w 0x20fc5f74781907e 0x209e41f8c08902f 0x2e82414c83f1591 0x20fc5f14831907e) (w 0x20d641f8bc89067 0x115a42ac83f1201 0x20fc6164457907e 0x20f641f883c90e3))) (q (q (w 0x30da444c83f181d 0x20fc35b4899907e 0x229e41f89188d6f 0x69a38dc83f0e35) (w 0x20fc61541a7907e 0x22de41f89729157 0xda461c83f1761 0x2f4c2574037907e)) (q (w 0x23360e08644907f 0x1c72468c63307b9 0x21ca0e5c86b0396 0x105428d487384f6) (w 0x117c3df441589ea 0x29dc199445f8626 0x13d61b18361060a 0x4d2480cb590d8d))))) (q (q (q (q (w 0x287c430406180c2 0x201444b837d00ee 0x138e01384e29217 0x184248cca1507c5) (w 0x4ca4a7c40b0822 0x131607a84c51006 0xd5a4abc0e11529 0xda41a5495980e2)) (q (w 0x258607a813292b7 0x23324b3c0b90b2d 0x2c07248cd83ee 0x59c37a4969800a) (w 0x16cc323817492e7 0x25ee2a789a892f3 0x8064dc820112c9 0x2e407680990261))) (q (q (w 0x61c15782cc8133 0x6740e781d50b2a 0x17741098211032e 0x21fc1b7497d8c0a) (w 0xdbe2bf8401095e 0x1f724c0c84f08dd 0x56c38a8973089e 0x75c2bd49738dea)) (q (w 0x25cc1fc8c549317 0x16dc4438b36932b 0x265e31683de8b6f 0x276629589e507c5) (w 0xf8a4f2c39907a5 0x2e742b549eb8732 0x281e059873493fb 0x273231dc63b07c5)))) (q (q (q (w 0x2f0427749cd88f2 0x28361a083309413 0x284e312884f0265 0xd84047804500b5) (w 0x28562c38b2480b7 0x1b2c3ec8b310e51 0x2ba4161888d0b0e 0x208c220888f077a)) (q (w 0x28ae04186a49443 0x211410b8a210016 0xb1c16285d89443 0x7dc4818a210b0e) (w 0x12145a282e7142a 0x2f442b584b50982 0x85c44a85cf0ada 0x159c5a28a148bb3))) (q (q (w 0x2e7450a4a2189fa 0x22540e082e709f6 0x158c5378a190bb2 0x12d417384fb0a2e) (w 0x12d44cc8a190bb2 0x161c2c287da8bb3 0x1764526c8951333 0x2d3c49a89988bb3)) (q (w 0x27041ad8202926b 0xf2c2bb8a1507da 0x252c44a84f1173a 0x24d450c854f0ad6) (w 0xfc4140828a94d3 0x252c2b5826d0796 0x29be2ec8a190a9e 0x1dbc23c865f15e5)))))))))) (q (q (q (q (q (w 0x161c3eb87d90fba 0x2d0c04184f48cbf 0x144416288ad142a 0x197c4468577147e) (w 0x15ac2b384a91296 0x25fc1748281016e 0x29bc1e583f107da 0x15ac534848313f2)) (q (w 0x286444a854f12f6 0x20e2ec82e5126a 0x130411789c1147d 0x13ec28d85170ac2) (w 0x266420c8a1f096a 0x2852041c0830836 0x8be57b8577057a 0x7a2041c0831431))) (q (q (w 0x159a0f4c1f70092 0x8cc28a84b50a9e 0x179a0f4ca1903d2 0xe6415980fb1116) (w 0x8ce2c387dd0e16 0x7e41178ae5111a 0x153c0e6818d09fa 0xa06260822e83f3)) (q (w 0x79c4bb85118a32 0x20c5e3895d03f2 0xdfc25a854f111e 0x7e650c8a4d03d2) (w 0x26322ecc5870fad 0x146c02484fb0666 0x9b458345e792ca 0x179c526465f8ad6)))) (q (q (q (w 0x286404181e903f2 0x7e64a5865e83d3 0x26b22f3c8750aee 0x197e25a82e71372) (w 0x286432f854f0bcd 0x7a452684f10106 0x145628a856683d3 0x8ca2f3c5870fb1)) (q (w 0x257439f85e703ae 0x120c4478083178e 0x25ec2a78511111a 0xdec173854f0a2a) (w 0x153c4bb837f1432 0x8ce50c837b05ce 0x28bc29a826d1345 0x121451183cb14a2))) (q (q (w 0x25ec119890309e2 0x28641bd82e70a9e 0x13ec4e9423383d2 0x14465c9851b12ca) (w 0x14564e0826d1429 0x144428985630aed 0x158c51085168ac7 0x8cc53680830a2a)) (q (w 0x1f7239fc8951432 0x144c2b6488b8b0e 0x240c1a08332926b 0x26e44c6848513a2) (w 0x144439f85cf126a 0x7a450c80830466 0x24820f4c8ad149a 0x1cfe4dc823389f6))))) (q (q (q (q (w 0x20c0f48a19131a 0x229645283de8107 0x29340f48a250105 0x2662041c1e914b6) (w 0x7a604183830702 0x28545a285130acd 0x7a445685110456 0x23144cc8083175e)) (q (w 0xccc0f28902926b 0x173c4e88341090a 0x24d45ce8af7131a 0x8ac50a8b451352) (w 0x2ebc0f488ad0a22 0x24d646280831332 0x8ac50a8b4513f9 0x26645d781e90a36))) (q (q (w 0xb224bfc8c50106 0x1f44df811d0556 0x99c02d83f100ee 0x258c1e58513050e) (w 0x1d8c17385670ad6 0x13c42ba8571142a 0x25744bf84fd09f6 0x2ebc0f48935115a)) (q (w 0x24d646280831332 0x29ea119c9990466 0xd841f4803100fa 0x296c134898d06be) (w 0x26e45ce8af70aee 0x13fc50a8b450466 0x26645d78935079e 0x22540f48083118a)))) (w 0x63 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(17,1094494570648551483),(20,127008760782983),(24,1695873),(25,14362820694),(26,15637487750),(27,74961887142624318423302241),(35,114363102093451),(36,114363102224523),(38,186346119927966949401405503673639281874356349598130235),(39,4280162592939940921418),(45,586846450401634976841080094856),(48,10551893412126692392977),(67,70372771102752),(68,117659959279767),(69,53198934889708114599313542),(70,7674741838959682371724),(74,133605294268622),(76,86448526675461624815624211),(82,916177787583101432530488442964),(83,819742004003135622),(86,133605830647955),(89,1121528809910419486),(90,134156593750204),(115,12618009843415447429145),(117,1585329197751590944),(124,13651113095330943262770),(138,8966104026349407748235),(140,1058466323049701515),(142,8043492070650799120522),(143,8892344072202022518817),(144,123709286916303),(147,8634058098081557733406),(148,1558304301049831450),(152,1288047087694594070),(153,1288047087694594062),(154,1288047087694561294),(155,11584825526706189508647),(157,117659959222411),(162,1035947775559917774),(163,1540279456911474758),(165,2596433185703174020308356240236573),(170,4722803375469175758865),(172,708163969013848120573620240416),(174,1008919576698273825),(176,54408008319310177917214753),(185,123705863946384),(186,12987084341976047943712),(191,98967590600871),(192,1085496712611577990),(193,98416089710726),(194,124804368777350),(195,14905419600110310195234),(196,92918531571846),(197,95117554827398),(201,194621209362531),(204,255045873673483131460744527882),(210,91282533294887394091450382),(211,1117024661265186913),(214,1040455772025569414),(215,8966104026351018393747),(220,1585337444088872992),(223,1058472916629209118),(225,544997684231733280),(226,190221619118106),(227,190221619183690),(228,330794342172799683370721218246018749218966),(229,117659959279639),(238,10994736881380184383498),(240,1058466322915647630),(241,1058470170803527819),(242,102266125508746),(243,128655344107691),(247,901329760518984575619112189995),(252,9187577545776375890091),(253,130304208887976),(256,1121528813870252205),(257,129206173802669),(258,12765583798204147130397),(269,6509953049),(271,4722884455657577693222),(279,75264635345091306299129985),(280,1121529909959033000),(282,1040449725315334286),(286,1089999760335003691),(288,117660227911766),(292,11289668611578937106450),(293,11289920813158069854226),(294,2312442300355490579888528234397714),(295,1116994968142667834),(299,950361788171845811),(300,1089971177462849682),(301,1089973376486105234),(309,73450582456316567458594962),(318,102266997989527),(319,1121523866068074712),(320,616567892931509490427622809729),(321,1094498968695120058),(322,133605092925618),(324,599232500292505206097327055054),(333,10604478497),(334,11585037213481465954335),(337,1121529913650462902),(339,12416606363),(347,15033663521),(348,247606446115881701997610811420),(366,1427404240209083502869060838906419088105685024),(369,2434136767347830231678982132613144),(378,12027736546106405347334),(379,12027736550504451858438),(384,73450914551752541345202310),(396,12175256455500821782538),(397,262466865186225991416331493382),(398,12175328519691929477130),(399,29922832695026112912244742),(402,123159664599129),(406,18777373921608059924081185396179214370),(414,9187460452737296728210),(417,614091105900292572028834799814),(421,1585337444088807456),(422,13651113095330339184727),(425,12322934001327489499206),(426,1504246261309063182),(427,1504246261309030414),(428,1504245711217672206),(430,71032730763035317487394954),(439,66526963753040),(444,8966131047950527881366),(450,132506252378321),(451,1013428127685329041),(452,132505379938449),(455,123159329751184),(457,2028466291749516060052333485178886),(461,3473536),(464,222108463186019),(465,282280555275775397087943393298),(466,12470512453668838203410),(469,118211795402899),(473,1044962121573064870),(483,113652751997893262736949300),(486,133605831123122),(489,70374851756058),(494,1540279456911376406),(495,1540279456911474710),(496,1540278906820018198),(497,1558295504352788506),(503,972895727079022663),(510,122408203798455938494070850),(514,114363101438023),(518,136354475982937),(522,1085496716772851885),(526,136904298930380),(528,1117025214511497404),(531,576478346570022926),(532,1558295504352665631),(533,4722582673246025596942),(534,70372435574806),(538,120410550648986),(539,1843419),(540,15101288665),(543,1794205),(555,12322861933837510909966),(556,12322888965331752706065),(557,576508584750628889),(558,38689205256323997699883030),(559,6774904233079173723743311811403790),(560,8929206034605582499975),(561,1121528814205796521),(562,10551929466762301792281),(563,10551929453568162258958),(564,576504185160458262),(566,70376865300568),(567,3539072),(568,3440768),(569,3408000),(573,549957784193497929607120731413282958934050),(574,194621209395299),(575,10551929453568162258970),(577,15705358563),(578,16242229475),(579,16242262243),(592,1035951071812124711),(599,3506304),(602,132505379938511),(603,13282160193960348811304),(604,891425031574052344718489354278),(609,9187559539074045223080),(610,316930483483928229463072055310),(611,289712427268387664956875931682),(620,1558295503815794719),(625,1089990971020664967),(630,86447346507248549999083611),(631,1639371844329504812),(634,2609500284231494576557099920329567602488754310),(639,132505379643537),(640,9187559541273404022956),(644,175930451304508),(648,75264524583556574600618160),(650,72846045709979068413575297),(659,711635267551420446),(672,1675403390463148084),(673,112443752355270242096021554),(676,1121529913046163637),(678,963883576465236046),(681,9150675064176684843194),(684,1693423836756484184),(689,5050916748836174225708337098883257),(690,1630362445917470779),(700,120410953375948),(701,576493191252230170),(708,14351864145614343323654),(709,936862532081139847),(710,14499438098204019736582),(711,14647012050793696149510),(712,14315123789751604543522),(713,963869287847886934),(714,14942159955973048975366),(715,15089733908562725388294),(716,15089887040847405711394),(717,1896072624640409638),(718,4722875446807511826464),(719,576478346570055702),(720,3547451),(721,8855418993431705935904),(722,3186959),(724,3186967),(725,16175177940),(726,3514649),(728,124830593980743173806710813),(729,3383583),(731,1292580925502439455),(733,3514655),(734,846849518089030855946956030024),(737,3318049),(738,14499591230488700059682),(739,14647165183078376472610),(740,14794739135668052885538),(741,3187043),(742,3187015),(743,136905506881720),(744,9150666047630171045977),(745,14647165200672710262850),(747,576514084523606048),(748,126458870636646),(749,576517380843585550),(750,3547439),(751,9150593984536695742522),(754,3383607),(755,128657893892202),(756,7969961829223347151006),(758,3547447),(759,32342123337914710390685710),(760,981871590654828571),(761,576524531696156754),(762,1612345298024710199),(763,247606446115877198397983440924),(764,80273610948675),(766,576493191117930525),(770,3547457),(771,436897546326376477),(772,70375254392864),(773,3285347),(774,3318091),(775,14942313105852063088706),(776,15052993570294320398402),(777,711649014735487006),(781,1035908187906162790),(782,129207784661197),(783,3383631),(784,3481935),(785,3514703),(787,10551785325185745502233),(789,12507189738243388162054),(790,3383639),(791,3449175),(793,3514711),(795,1414189110893436978),(796,128657893703713),(797,1292583126337929242),(799,3948044634570608992298),(800,3514715),(801,86446239585456102966550542),(802,1089970077414260850),(804,576493741612089370),(805,508966138030972960),(806,1080944184179867760),(808,544988887132012576),(809,96720928460606469226889232),(810,14942159955973921456143),(812,12765628834200420605963),(814,3449191),(815,75264524664632913168072911),(818,2271889873848535090615370251567138),(820,15033565217),(821,3416427),(823,2596388616234613303334810356498457),(830,1053922586415644778),(832,1040445877024710791),(833,13651108582383788974135),(834,3579060201952221806617),(835,1085494518957400233),(836,3416435),(837,35063092006408789468790858),(838,1094495120403939478),(839,129207784562893),(840,66526963695648),(842,576519580202524722),(844,70371965747238),(846,38689205305893832049819679),(847,1121528813870399654),(848,1728715),(849,98968060395688),(850,114363102503054),(851,1035930179346415677),(852,1040445877024571527),(853,576517380843634702),(854,4722803382066446860314),(855,132502963167313),(856,576493741612023834),(857,1441222253462421533),(859,188030850195478),(862,9003105606939157643476),(878,80273610948632),(883,117653515804703),(894,1117025214175772877),(909,8590196753),(924,819735405792378934),(926,837749804301860922),(927,1121528813870325968),(929,927840490828922958),(930,62124957368334),(931,14315123807345938333762),(933,981864992377716826),(935,1008886590141939808),(937,33853944681719847509622818),(939,23879015370781403396653070),(941,13577380161132188794897),(943,70730683825120790760251596),(945,8634058125577939419334),(960,70370824732689),(1023,196819561537603),(1024,196819561537571),(1025,2629919),(1026,1040449725315760270),(1027,9150621011627119288416),(1028,1117019166458298457),(1029,1089973374874959933),(1030,1117024664016519257),(1031,10551947470165694996502),(1032,770202407363797126),(1033,1058459725644046478),(1034,238052857741344),(1035,53330273763357),(1036,3449209),(1037,3088705),(1038,4722911482203211169824),(1039,1058460275534192779),(1040,8264979067335235330075),(1041,123155906691105),(1042,3383599),(1043,576514084456103961),(1044,8121098272),(1045,1585320401054597151),(1046,73450582442805770187129014),(1047,38690090808156164995727385),(1048,7583793184),(1049,4722884429816101527578),(1050,708172432675303145588157923360),(1051,1058470170803519626),(1052,3481959),(1053,918845935957803149),(1054,70376865202264),(1055,4722776328030002585614),(1056,129758144315435),(1057,1117024664487215302),(1058,972895730972352647),(1059,1013428127618662560),(1060,1040449725651345550),(1061,116562259992721),(1062,116562125742219),(1063,3547423),(1064,1360143716006101034),(1065,927841589400092687),(1066,576527280341049432),(1067,27505239328229385457360910),(1068,1080949679992578107),(1069,981834202628743191),(1070,8671005660219421343883),(1071,10551947470165694996494),(1072,8523368657784717525126),(1073,1040455773166624934),(1074,113260302041103),(1075,1360145915297792014),(1076,708167595791306964464969400352),(1077,117659958239255),(1078,226507985649696),(1079,1094477525801844870),(1080,86446239720610821031845910),(1081,102266997989522),(1082,16375980203),(1083,2629947),(1084,8966158070098450620623),(1085,132506923630800),(1086,136905506832562),(1087,3514721),(1088,2892097),(1089,123155906568222),(1090,15033442328),(1091,3449143),(1092,510087517066062512720043040790),(1093,133055940403314),(1094,123157785616442),(1095,123159933100122),(1096,6862904954082770862138),(1097,2028448957264014187371642338213922),(1098,225),(1099,1040449725382910154),(1100,708167596529302829294913052694),(1101,11438062316066542846002),(1102,3481903),(1103,1396179110094872614),(1104,67705712620638843091812430),(1105,4722614207239980056598),(1106,1292581477406097430),(1107,1116993321492750433),(1108,2547999),(1109,4722875442959758254112),(1110,219),(1111,9150593984536427307062),(1112,132506722140368),(1113,136905506963634),(1114,503637843795665278203456558679590902759458),(1115,4722776342873476685846),(1116,123157785034785),(1117,3416411),(1118,136355549806721),(1119,136905507012824),(1120,2744607),(1121,1288072926284996630),(1122,16644833409),(1123,136903694917801),(1124,8265123215508995563547),(1125,8486340030308973068315),(1126,8929057396574412693618),(1127,3481969),(1128,1932092624492609558),(1129,175930450640913),(1130,1008921229388415025),(1131,3449203),(1132,70730204160228680669446282),(1133,101716705247376),(1134,264949393987766173110248816646),(1135,7600896314770914394139),(1136,12987052816778052313120),(1137,226507985748000),(1138,487304290122605574901487157182466651111458),(1139,1896045683048497174),(1140,2028404386284037923462673126735878),(1141,2028404384168011861222355525255174),(1142,10551947481162623221791),(1143,1062978719843827884),(1144,1360145915297710094),(1145,8264843959344266731547),(1146,15033679905),(1147,827016490425324027076103684110),(1148,238051180077078),(1149,11585073225236054728730),(1150,1058466322848465038),(1151,129207784038539),(1152,963857191340261391),(1153,132506923581610),(1154,3481963),(1155,896339318646771018263444283420),(1156,9187577560622266253494),(1157,75264155635160452833616006),(1158,1657386792527921249),(1159,132506722107441),(1160,837768498281513018),(1161,16242073755),(1162,16107307057),(1163,136905573990505),(1164,104580053358429218768371735),(1165,9187564043226314358990),(1166,8486470663288824971398),(1167,1094495120404332698),(1168,1777868),(1169,118211594518678),(1170,118211594559638),(1171,1117025214578606288),(1172,968389382498336903),(1173,8523413693780991590534),(1174,1728716),(1175,13872528070710125060121),(1176,1013428677374107799),(1177,136904768684149),(1179,1121530463741853912),(1180,1914089222441615402),(1181,131952066560058),(1182,1042418960044743255793500348454),(1183,963886330949066886),(1184,9003020034147788226716),(1185,1094495120471548054),(1186,70729097265498519908860042),(1187,12618090910408166268950),(1188,1058466322915647686),(1189,136905573990569),(1190,819734300642762767),(1191,123314123386405014953541657),(1192,616566986015657720641381187614),(1193,10551929440923711389721),(1194,113650834045464184061886496),(1195,972895730905047175),(1196,1504246261309030431),(1197,12987084341975443939360),(1198,157),(1199,1099011915513651410),(1200,10551803340134145040398),(1202,1121528813870252208),(1203,1012654900665982928595003195398),(1204,117658348609675),(1205,166033839439910),(1206,1040449725517127830),(1207,936862535235395729),(1208,175929980878865),(1209,16241279009),(1210,972895731106373811),(1211,9187577559523492823249),(1212,10589007612393806233632),(1213,1121528813870317781),(1214,71947061667895796344796043814839140366),(1216,2351232),(1217,114363102478471),(1218,62128917250127),(1219,1085491219147604103),(1220,1035946675981140174),(1221,576519580135342106),(1222,1035945575999725770),(1223,1121528812863414441),(1224,32040297801453765893636102),(1225,102265050841121),(1226,1089990415426142305),(1227,1860035030454779926),(1228,16107962497),(1229,1121523315976634537),(1230,103367400792108542938767439),(1231,1121523315976364201),(1232,1121529913046130869),(1234,1044962122311319758),(1235,1040455772629557383),(1236,1121530463808970968),(1237,129758143275051),(1239,28723388447),(1240,1612416766616289350),(1241,1062978719844090062),(1242,123709354016928),(1243,1040450275608510671),(1244,1121528814205984976),(1245,86447051359343367693131808),(1246,1117025764334076084),(1248,132505111339181),(1249,8892393607397393498144),(1250,1080925486911315991),(1251,127000640020519),(1252,1121528813870252237),(1253,16175177939),(1254,284758551638698842684046065743),(1255,8590426144),(1258,21475762208),(1259,8892389113699881304268),(1260,34760233285631686878838810),(1261,284758853980834210783664201807),(1262,70372703862813),(1263,2068998919981883390543564107759622),(1264,1121530462130856087),(1265,1035914779405115415),(1266,576523980329639962),(1267,118211594018951),(1268,128457260727661745998151750),(1269,12765664862997775466522),(1270,1666456664415027250),(1271,136354476007629),(1272,4722776353871411855374),(1273,175928370495513),(1274,8929206035155875692742),(1275,1094504467595583690),(1276,133605831139541),(1277,1094503917570941109),(1279,70730425516612727025131546),(1280,166038135463974),(1281,1080990366620844071),(1282,1121520016166199441),(1283,1085462078800461854),(1284,2271899769509577041454780643360774),(1285,1040450275608019079),(1286,119860593516682),(1287,508936997013028886),(1288,133605830910133),(1289,1508723469435748366),(1290,1008905284121591937),(1291,972895730300870791),(1292,2031745),(1293,1044962122311057576),(1294,1085496717980852429),(1295,136903762043084),(1297,15839404220),(1298,1777873),(1299,1121528813870399704),(1300,136904768413877),(1301,62871780495332027533443206),(1302,1121523315305275561),(1303,1121528814138753193),(1304,1085496717980942542),(1305,13208386729564038815782),(1306,9187573055923731357912),(1307,1058466322848104590),(1308,123159866687699),(1309,1121529911972421813),(1310,136903896277207),(1311,134156593365165),(1312,129206845038795),(1313,981899631557959818),(1314,8120565792),(1315,1121528264047395029),(1316,1121528264047395020),(1317,16712114380),(1318,1966209),(1319,1058470171206344843),(1321,13208413748962376736809),(1322,13355924648408021327914),(1323,132506923630673),(1324,109415461452963107158966287),(1325,1777867),(1326,1058460275534053515),(1327,1094493471136735379),(1328,1121529913046376658),(1329,9187564043225576104141),(1330,1058460275534569670),(1331,1085496716705767622),(1333,1121528813467205789),(1334,1121528812326559913),(1336,13355924648406880313355),(1337,1044962121035997319),(1338,1089990971155439762),(1340,1094503917571063974),(1342,1639371844329496620),(1343,13023977838920633810992),(1344,963879732268687506),(1345,5903674262249538740366),(1346,1121528813937426640),(1347,136903694680245),(1348,136905574121681),(1350,238047958712342),(1351,1121520016837714127),(1353,116009685147786),(1355,1085482420772519966),(1356,1116992769656299574),(1357,819708462119526429),(1358,977397131509285006),(1360,968387729405624455),(1361,8043600130098720235574),(1362,1747451634491203618),(1363,1843357),(1364,1639371844329545772),(1365,1441222253462593568),(1367,1819509228529131554),(1368,75264229273503114548084790),(1369,133605831155925),(1370,124806650757288),(1371,1094503917571219669),(1372,981904030141407378),(1373,931005871798895159291025457210),(1374,1094503917638443174),(1376,968388282986668167),(1377,12212194965348715659298),(1378,1008919576832491553),(1379,571996609764141094019411664918),(1381,119861130453138),(1382,1116971878398484496),(1383,67707778714526292569571424),(1384,98416425255046),(1385,1012654900665982928595003260938),(1386,8966135548799832473746),(1387,129207784399021),(1388,1094498968963571890),(1389,411077715929231053555777610326019267510278),(1391,1396179110363324454),(1392,1117012560865607769),(1393,132506923630768),(1394,136905507045564),(1395,8486321992267675230262),(1396,7969961829223346978962),(1397,123709286916241),(1398,711635268088307742),(1399,1008923428546789520),(1400,1085497268139139241),(1401,1396179110363324438),(1402,1121528814205984944),(1403,136905036882101),(1404,10603986974),(1407,1117010367815032890),(1408,9187577545775906193576),(1409,98967590600728),(1410,1053941280395296874),(1411,98967590625448),(1412,1035941176207327271),(1413,981870484633411611),(1415,9187564043226314096808),(1417,136905507012792),(1418,8486484121854260568154),(1419,8265123242997524987979),(1420,9187564044323275612333),(1421,1089984369185931279),(1422,1035883993079472151),(1424,1089994263247077408),(1426,1008905284121591904),(1427,711654509138894875),(1428,963872585442344983),(1429,1035858153482477591),(1431,1035926881885814886),(1433,1117019163639873575),(1434,1085495067438088337),(1435,1396163716931960863),(1437,1441222257086529568),(1439,11437247068317056942099),(1440,1085491219214500000),(1441,9187311814154826997899),(1443,1008919572671356943),(1445,1080950782457413665),(1446,91282533493058972573630478),(1448,126454441230369),(1451,11584825526706189361181),(1454,1008919575892967457),(1455,963874236656844886),(1456,114363102445583),(1457,1040445877024596103),(1458,1914089222441812010),(1459,8560329705972183736487),(1460,1085487920612253835),(1461,117570471193471488694116358),(1462,1121530463808970936),(1463,1121529913650503862),(1464,129206509478058),(1465,1085496716705767594),(1466,8966135553199758000274),(1467,117570471175457090184601610),(1469,1085496718316142761),(1470,1693419988130340967),(1472,1360130521396756497),(1473,170427993702441),(1474,16616688732437931716369072554770653190),(1475,1058460275534078091),(1476,170434436194342),(1477,1121520016166224029),(1478,1121520016233332893),(1479,6510051359),(1480,13355951674954057474093),(1481,132506923434160),(1482,132505715474608),(1483,1085495068646301872),(1484,1058470171944542394),(1485,8892294512816187121750),(1486,15839207605),(1487,103916332548268),(1489,1008926173902356513),(1490,492747478663925329136632426847865212829730),(1492,13208332681419566997559),(1493,15034163414),(1494,1121530462667980984),(1495,1121528812259319953),(1497,1080925489729904671),(1498,9187573047676253159636),(1500,129207784603855),(1503,8855419025868774957083),(1507,123159664664662),(1511,11142108172536653242382),(1512,1121528813870317752),(1515,6863008500583537827867),(1516,3948013091777675517969),(1517,1085494517749383337),(1518,1396149423280922662),(1520,1121529913650028701),(1522,85771571437601),(1523,1693419987324903511),(1526,111829881506892948957519927),(1530,9003105606937009922230),(1531,122407096840672632358789126),(1533,98967926169768),(1534,856725236208822013031818412063),(1535,13208386729564038815799),(1537,1080992565912535083),(1538,927843788423381007),(1539,131948912320545),(1542,1116958684124274711),(1544,8855473044873370263623),(1545,1117005963795832910),(1546,1116994968679555130),(1547,136903694672053),(1551,8670987648569691291786),(1553,9003105606939157668054),(1554,1085496717980680364),(1555,284753715345052498618726211606),(1556,8671005666816961405067),(1559,1022435325195247754),(1560,708174246064032542235635736590),(1561,9150666051479267893455),(1562,1040450275608486038),(1564,9150593985088197378198),(1565,596757829619378413292138127536),(1566,8043618171433854951451),(1567,11326598117526849339407),(1568,1080981565830078553),(1569,1117015867320320150),(1570,203417369329699),(1571,1085496717980704954),(1572,1117025214175805648),(1573,1117025214511497424),(1574,1085484072322023622),(1575,15032655903),(1576,104580717400720310446309402),(1577,128649974784033),(1578,70375254458400),(1581,132506923409581),(1582,79167052046352),(1583,131956428636193),(1586,8855419053355559501905),(1587,708169410360627974136431861792),(1589,3383424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e01885870f51 0x267427389e90c61 0x7a623c82ef13b6 0x196c33581d714a9) (w 0x8ce23c8083092e 0x16245fb839f07c5 0x74c27786750cf2 0x19ac52a817903b6)) (q (w 0xc4c330865b0c82 0xe7c12389d887d3 0x18c633a84ee848f 0x74e0ed81d31411) (w 0x295433886410251 0x196e189824703a6 0x74c3a383950c7d 0x196c08481070b12))) (q (q (w 0xbb417883e91002 0x140c246823305aa 0x8ce23c80831332 0x4a21f4c5870fa9) (w 0x41c12341098212 0x18441ca81c6820f 0xbb408481070b2e 0x200424c84970042)) (q (w 0x19c432e86410ffe 0x12a411984cf0cda 0x287c19a84fb0a2e 0xfe423c81e9178e) (w 0xc4c1f488c51332 0x8c35e40218106 0x8444585451566 0x22b44628031111e)))) (q (q (q (w 0x862ec85e70906 0x14d4005804d1571 0x223c13481e5090a 0x15dc16084e109ba) (w 0x114c1a088ad18b6 0x2484278887b0ac2 0x2314018828d0042 0x158411740219332)) (q (w 0x2314278887b08c6 0x158414040239332 0x1364cc88c50a2e 0x276c44585451845) (w 0x20c46283f9111e 0xa6c4614107978e 0xf7431a8445109e 0xb0c16288830396))) (q (q (w 0xbbc0838bc70106 0x139c27d8a1f178e 0x8c2f38483009a 0xfe42ec8021111a) (w 0x1cfc0418999118a 0x22545128999118a 0x8e16387768043 0xca026c14f08c9)) (q (w 0x25743854107858a 0x4a64d489888213 0x15cc4c48a231371 0x7a601080310252) (w 0x41c094854f0b56 0x8401883991432 0xcc2083c391149a 0x21cc62d84e10016))))) (q (q (q (q (w 0x1a8c2788875058a 0x12ec29a848304ce 0x22fc2a285310982 0xc444a888b0b9e) (w 0x41c50c822f8042 0x41e52683910846 0x41c44a88ad111d 0x8ce5118516820f)) (q (w 0x231401085670ae6 0xa241dc4247949a 0x173c28a8ae48503 0xf2c17383470502) (w 0xc412384c10976 0x22b44628a4d0042 0x11e4499868a848f 0x8445f888b0626))) (q (q (w 0x25ec1734281918a 0x29344e582468513 0x13c42438a26848f 0x28540fe8a228583) (w 0xb044dc8af50382 0x26a425d85510ada 0x91c11785210042 0x7f652688ad118a)) (q (w 0xc426e834113ad 0x14e448b89cc85db 0x11e40f4804f178e 0x8417685e70626) (w 0x12142ec888f020e 0x91c117852103fa 0x13e52688ad118a 0x125c1778129178d)))) (q (q (q (w 0x12a429c866d0cba 0x11e4140868b099e 0x139c27885e70626 0x8bc0fe85d9009e) (w 0x2314456888f048e 0x41c52680210062 0xe144dc404f912a 0x7a65098354820f)) (q (w 0x13c44a80711105 0x8be2a7897683fb 0x2212123c43d05cd 0x121a140c883029e) (w 0x130445f899b145e 0x223a1cac14505db 0x18841aa845f112a 0x72c1b381350b72))) (q (q (w 0x15b42b881c10a3e 0x13040fe8a2f1296 0x13c0c680b3131e 0x2864456839505da) (w 0xc60188021149a 0x2254018804f0501 0x84227811e8063 0x13c140804f149a)) (q (w 0xa062c388c8823f 0xc3c270820303f1 0x22ec27881c50aee 0x4cc2f785b50bce) (w 0x2934010895d0502 0x220c08f81fd1432 0x86456888f009e 0xa0462d85ef0bcd)))))) (q (q (q (q (q (w 0x7f4526895d05ce 0x223c0278883023e 0x154450a854f115a 0x860188a190042) (w 0xc6082863b10bd 0x82027c97b020d 0x22540414021912a 0x21fc1a540218042)) (q (w 0x2d7446980838c06 0x13c1b386c50f52 0x1d0c27e820109fe 0x1544176897b0042) (w 0x16ac4dc41079352 0x41e4bd8107096a 0x133a08fcc6b10d9 0x19743358497080a))) (q (q (w 0x191423c847108e6 0x1a8c5828b2f1166 0x139c27e84f1156a 0x2a1426084a90042) (w 0x244402e886683f3 0xba455882c306c6 0x197424c8497033e 0x8423784710bba)) (q (w 0x22cc32284790952 0x240c33e8ab50d46 0x340048b07165e 0x13042818ab5001e) (w 0x7e428d8217150a 0xb9c2a78b00801b 0x1fc1b08323058e 0x21a44338834801f)))) (q (q (q (w 0xe6c15585bb113a 0x1104029805d095e 0x208c02381fd8646 0x153c173895d112a) (w 0x8412c8b190ad6 0x240c0ff822b042e 0x146c0fb8ae5090a 0x7e400689c1001e)) (q (w 0x7f212cca850982 0x208c02382c304b6 0x153c173895d112a 0x4ca0fecae50042) (w 0x2c642b5425b80be 0x8ac10b825903fa 0x2b94242890303fe 0x62c007851b03ee))) (q (q (w 0x13040fc800d1382 0xb1c515400f950a 0x2c2bb854f05ce 0x1e2435587648317) (w 0x1a9417341fd969a 0x7f402e85770a9e 0x85c010839b113a 0x240c115800f0316)) (q (w 0x7dc4e08ae5090a 0x62e0fc851b001a 0x153c1628a2b05cd 0x3c005818b0aee) (w 0x344e0851b0456 0xd044c1400f83f2 0x15dc2a782e70317 0x7fe10d86ee83fb))))) (q (q (q (q (w 0x344e081fd001d 0x4744a2400d83f2 0x144449182c51686 0x13c428989410796) (w 0x22b44ae889509f6 0x99c0c88a8515ee 0x342a8856b04da 0x13d402e8426801f)) (q (w 0x47601080b30536 0x17ec33488d30ca5 0x47409f805b18d6 0xf2c2888923016e) (w 0x84456895d112a 0x15442b582870322 0x13c427d82e70a26 0x2a140068035001e))) (q (q (w 0x22b42b18845173a 0x342a8856b04da 0x273a006c107150a 0xab4411800f8042) (w 0x16e006838306fe 0x843c286b30e15 0x288c11784b4823b 0x16e006805b03f3)) (q (w 0x15ba0fec26d0ad5 0x1822117c4c115e2 0x84592895d02c2 0xd9c1c1837f03fa) (w 0x5862ba8573045e 0x238a0fec8330fb9 0x1f1c07d81fd0b62 0x1c2c3c288ad02be)))) (q (q (q (w 0x7f601086cb0ede 0xaf40fe8be50c11 0xab42b98161057e 0xe0c1bf82c70042) (w 0x288a0b0c1f906ce 0x58402d41f989e2 0x59438d400d801a 0x1534456814482c3)) (q (w 0xb3c301887f0372 0x28fc15688950f52 0x2574372870502b6 0x7f64c78c170e86) (w 0x153c27f81610d89 0x263c60b874303fa 0x1b940068021020e 0x243c08f4161801a))) (q (q (w 0xba45c483f283fb 0x1eb43d28b09043e 0x17cc1c88471110e 0x1da408380210a72) (w 0x8be00687b302c2 0x8bc1cc88ad0f4d 0x1ecc01085390be6 0x2c2424c422f801a)) (q (w 0x1eb411785670952 0x41c0b084710cba 0x2422117c021001a 0x8ba12cc1610a8a) (w 0x120c12c87b308f2 0x41c00687ad0992 0x1444568a0c845f 0x96648184f109ba))))))) (q (q (q (q (q (q (w 0x9b6006822f0f5e 0x2254167895d02b9 0x9b42428ae5055a 0x17ec11787af09e2) (w 0x84083800d18d6 0x2fc0a788a2820f 0x9b6467839a845f 0xf82140c14f12a5)) (q (w 0x3dc31342878c66 0xe561c1851a857f 0xcc37382c50e49 0xfa649c839a8773) (w 0xe6a1f9c49f0acd 0x82c13b4405920a 0x114e1dc811e8847 0x47a22fc2230042))) (q (q (w 0x72c21544638446 0x13d648087250772 0x140227fc25f0499 0x1abc41e45018322) (w 0xee43dc83250bae 0x14460db8664864b 0x2bba28ac623095d 0x1294173889506b6)) (q (w 0x2dec0dd887b1736 0xaec15e8593097a 0xd6e27885770682 0x2dec10b8b9b09e9) (w 0x13d622f87c1031e 0x121c27882bd1445 0x164c15d8a228a3f 0x147e24384f10a3e)))) (q (q (q (w 0x158e10b84a91039 0x26e428d85170f8a 0xd6c29c84f50a3e 0xee427082c50042) (w 0x121c2788241090a 0x145a1adc45f0f82 0x288c27ac51b0ac6 0xee42c985510f8a)) (q (w 0x13c42bb85390042 0x8ca28fc45f0f82 0x13c4150851f097a 0x9040ef845f0f82) (w 0x77e242848706b6 0x8ce28e821708a5 0xee444a86090f71 0xd4047435b86ce))) (q (q (w 0x117c11987c0806b 0x2d7c2bb408f86b6 0x8ce1dc84f50a72 0x144c3e288950649) (w 0x12f41ad82410466 0x1f0404784bb0f8a 0x1974238423388be 0xc963e187bf17fe)) (q (w 0x17745c98a011205 0x23c254832508de 0x8cc3de876b033e 0x117c3e081df06b6) (w 0xc4c1f4408f8042 0x1ee4041897083bf 0xd9c1c483850d8e 0x1f14041c3b909ea))))) (q (q (q (q (w 0x28fc57285390a96 0x117c3e082bd09fa 0x8ce1208021011e 0x152c3e285ab0105) (w 0x117c3e085390a8a 0xeea041c021011e 0x2be1e58431015e 0x23c1a4892d0a69)) (q (w 0xe8a192c0830aee 0x10b41e9840f018e 0x1c1c07b86ad18aa 0x25741e087b70f72) (w 0x1eec17388ad112a 0x84290876b0772 0x15dc1a482c50e4a 0x90419282370106))) (q (q (w 0x28945ca4083811e 0x2c4c45f81c106b7 0x164c04187c50982 0x117c3e0832504a2) (w 0x20e1198241011e 0x20c047c2ad001d 0xd041af40838772 0x8ce44e839a8383)) (q (w 0x9061fd83ff0c21 0xc962fd869b12a9 0xacc1d1c021010d 0x2344257415f82be) (w 0x98c47543bb85de 0x3b40da801503e2 0x4d407782d30132 0x2661c98146802b)))) (q (q (q (w 0xb3a076c1490d65 0x842394015802a 0x6d620284d481df 0x1c02131c021023d) (w 0xe4e37c870909b2 0xfa63e781050f19 0x41a1fdc2430af5 0x133c3ce44059242)) (q (w 0x2462218c2d705b6 0x2cd2229c80f020a 0x8434c4035806a 0x67c01a821708bf) (w 0xf3c22940358ef2 0x11bc45d884f08a7 0xb1c399802101de 0x1143e882e7006a))) (q (q (w 0xc3c4b98b690646 0x1fbc3c782fb06c2 0x47a01ac36305f2 0x139c28d8045842e) (w 0xb9a17dc1d709a6 0x307c50e87d108a6 0x19ac42782fb0fea 0x84077846f1176)) (q (w 0xc3c4b982c70e66 0xbe43c7848506c2 0x12a40fe42fb86c6 0x84238865d0936) (w 0x25cc17d8779033e 0xd8c17c87ef05d2 0x293c11e803483fb 0xd8c17c848503fa)))))) (q (q (q (q (q (w 0x257440540358f1e 0xd43fc883103fb 0x13cc32f403592e6 0x25cc41487f8847b) (w 0x14741b3834a85f7 0x172434983c70952 0x206432382cf055e 0x86410e8c6b0c0a)) (q (w 0x29142378471042e 0x1e3c4b9875d0fce 0xbee17d8021058a 0x25cc55389dd0e29) (w 0x1f7401082c50f1e 0x844ca42fb85f6 0x9ca229c8950fba 0x874034806f11d2))) (q (q (w 0x1a642ed85ed0432 0x1e843fa81d708de 0x126e0cf878f0fce 0x14462d88ad0661) (w 0x13c44818c2509ba 0xb1424287ef0936 0xd3c01082c70ef2 0xbec3fe8453020e)) (q (w 0xc3c30f845680a3 0x138436a8b1b0bf6 0x85c466838905a6 0x146428b826f090e) (w 0x2f4451389a90582 0xd3c028897b0976 0x22543ee8453020e 0xbec3fe802112e6)))) (q (q (q (w 0x844b9811e80a3 0x1443fc822304df 0x25cc0fe808680a3 0x28dc3e841fd8042) (w 0x14439980f1020a 0x7f611181fc8583 0xabc1258c3f10bd 0x1ac42bd884f0192)) (q (w 0x840eb846f116e 0x127c49342fb820a 0x204c43d84050aa6 0x1f0c17d87f509e2) (w 0x1d743d0803506c6 0xb241388383069e 0x1ccc3c781fd0ff2 0x217a01ac97300a2))) (q (q (w 0xd402e82fb9302 0x1e3c028873312e6 0x127c43d40358042 0xe0c60f8949090a) (w 0x2aac552445396d2 0x854099801d16d6 0x17ec0eb8867084e 0x11bc42785dd18d6)) (q (w 0x10fc38a44578042 0xe5410b85fd0937 0xd8418784d309ce 0x11cc335845700ba) (w 0x1f4422987f503ae 0x1f9c3d08383006a 0x14439989730eba 0x7f43fc80210f1e))))) (q (q (q (q (w 0x7f602f8456806b 0x2ddc14c82af0b21 0x1684474842d025e 0x1fd2229c02108de) (w 0x1d743f387a103fa 0x1e3c028873312e6 0x1cca0fec0350daa 0x4ca22bc05100be)) (q (w 0xb0422b84c19302 0x84028873312e6 0x1e3c01a86d503fa 0x13144ae871483fb) (w 0x14439989730442 0x7f402e80210f1e 0x126a01ac0350daa 0x23b409987d101ea))) (q (q (w 0x25cc038846f109e 0x1ecc01080510e66 0x22da01ac78f006a 0x11241c641fd817e) (w 0xe3605f842a8583 0x1aa2224c1f91725 0x292c2b4445786ce 0x13d603883588937)) (q (w 0x1ad2289c1670bad 0xd1441d45198806 0x4845478a46868b 0x3e607c87cc8a3f) (w 0x1f6a2a5c021095d 0x230427a45639882 0x15c04545699186 0xc4c0f44057800a)))) (q (q (q (w 0x4099408b8fb2 0xe1420f4001820a 0x2db45e8896507a2 0xf4606283dc870b) (w 0xcfe1b2833f06c5 0x15b602f8acd1201 0x322b7c4010371 0x392006c34f143e)) (q (w 0x14c22b8c3b70762 0x161459d45318a8a 0x161e2bf88a68aeb 0x15a1c6c14f0719) (w 0x4ac44c4057831a 0x13160a484c48b27 0x15b2288c48b0a21 0x544413456d8256))) (q (q (w 0x16162c2859c8b57 0x74a0e4c1c912d9 0x160449e41d382f2 0xb4601082d08b03) (w 0x21522c3c5550b0d 0x160c455457d8afa 0xb0617282c08b07 0x52a0e4c2f90391)) (q (w 0xaec55a414b8afe 0xd2457242bd857a 0xbd624a82f48693 0x2b022cec2ff1085) (w 0xa442445b19096 0x9f429a45b59256 0x1ba405f876c84fb 0x1e9c082877e8bb3)))))))) (q (q (q (q (q (q (q (w 0x30f409945e78e46 0x95429b45ef8c86 0x22c3d445fd876a 0x4ca045c7290f8e) (w 0x2d1c394462792f2 0x1ed460981c28c7f 0x1ec20e1c7ad0f62 0x1392321c73100e2)) (q (w 0xf7a0fdc4dd03f6 0x1ec226ec633081a 0x34439644e59822 0x289445846458ee6) (w 0xdb43c64653879e 0x181e10b86068cb7 0x211c575838b0581 0xe0442342c1889a))) (q (q (w 0x1c02160c2c1089a 0x2c2c3c180f7164e 0x19962a2894a8cbf 0xc92336c2b30e09) (w 0x75c3584671880e 0x1b5c25586ce8d17 0x1aa65eb876c8d4b 0x1d6a118c6650461)) (q (w 0x149c39a46bd86e2 0xd8c02588608a4f 0x1bda362c845112e 0xacc35846c782b6) (w 0x5a436b46e781f6 0x1a42ed46d78fbe 0x32c59f470783aa 0xcdc19d84ce8e7f)))) (q (q (q (w 0x8f6172823c866f 0xf3c29a82a70ad5 0x12d421a8547075a 0x27cc37b42a7864e) (w 0xf3e5fa856a8677 0x58e36c81630dd5 0x10d63c584790f11 0x175a3a1cae70ee9)) (q (w 0x75c428475b8802 0x1e3e22089208ed7 0xd623dbc02108dd 0x8428a43598c46) (w 0x1ee62ea81dc8a2b 0x152a3dec3b113cd 0x6ec58747c58b76 0x9da0ddc69f15ea))) (q (q (w 0x11bc2f6883d07b2 0x1ffe2558bfe8fa3 0x15142e7841d1759 0x200655b82e6883b) (w 0xe64405c10507c5 0x9b6136850e903b 0xce40fa8ac30631 0x88440a41f5891a)) (q (w 0x1f9c1a687ba891b 0xd3624784890f92 0x1cc2287c401028d 0x47a3ddc6d300be) (w 0xc8441b4827922a 0x62e1a3818a9067 0x2a943988b6b0501 0x1d643c68aab058e))))) (q (q (q (q (w 0x88c379879f0fca 0x11bc08f85bb0c0a 0x20ee00980210a96 0x210e1f482810de5) (w 0x2e144a948458e62 0x1cc410e82191556 0x1bcc3cf87e50eb2 0x11bc3028831010e)) (q (w 0xb0c41d8032810f 0x215625d8a729077 0x1bca434c63307bd 0x19be39887db0cde) (w 0x11820c5c18b048d 0x146178a0b0392 0x19ba0e4c9a70356 0x91e398856307d2))) (q (q (w 0x1f6c37985630a25 0x21540c581c90042 0x144e16388f488c3 0x144c53984a90b09) (w 0x115e22b85858446 0x4d441a81d71651 0x17403d8211034a 0x17ec2d9882508ae)) (q (w 0x16141b3868113aa 0x6ac53c82c30446 0x62c0e4851305fa 0x1a0439841a590aa) (w 0x1bcc23085ab06ce 0xcc01081a50fb6 0x21540c581c90586 0x114438941a5912a)))) (q (q (q (w 0x1cc436987bb098a 0x12a448a826d0f1a 0x29cc01083810242 0xd9c42a82c3058e) (w 0x91e12380328357 0x23d4123822304d9 0x12a401083670356 0x72416182c714e6)) (q (w 0x118a0d5c8550316 0x91e01082c711ea 0x21141cc80c11149 0x1fe43e787310de6) (w 0x69416382470ac6 0x62c0e482c30066 0x5cc4da418b90aa 0x62c5328b6305ce))) (q (q (w 0x69424382c70356 0x197a0b9c2fd134e 0x62e010859f154e 0xd3c4c38a5b00b5) (w 0xc3c2278392834b 0x21c28f82b31306 0x152c2dd8641034a 0xcc0b980210026)) (q (w 0x2ca40c5871e8027 0x2e2c14d40138026 0x4e00980878286 0x4a0b9c41b12ad) (w 0xb0c21d8173058e 0x5ce013858a8027 0x16c20f82e50809 0x62e00982c7069e)))))) (q (q (q (q (q (w 0x38449486a11305 0x1b2a0c5c18b034b 0xfe40b041ab8e36 0x57c08441c9869e) (w 0xe0c3c286cb11aa 0xb0c28981c90bae 0x4c010818b06ce 0x20ec1b381a48213)) (q (w 0xfe401085d70212 0x57e084883b12ae 0x1ec0c5c0e11541 0x4c0af80210356) (w 0x4c28981091076 0xcac02484e08027 0x43c03a81408093 0x42603e823480f7))) (q (q (w 0x57e0d683eb15a9 0x5fe0bf8ab50d3d 0x1b120d2cb670945 0x25417c835f14b6) (w 0x12d451288788393 0x15aa0e4c0950392 0xea42a383f104fa 0xc8420a81e4848f)) (q (w 0x1ea0f2c37b16e6 0x814388407b82da 0x9f61f983ec840b 0x1dbc375882f0fbd) (w 0xfb653f834a8727 0x2962160c1710581 0xfce1cd8427120a 0x2c8220ac02118a9)))) (q (q (q (w 0x107e37a816708d6 0xd63bc82c30069 0x1fbc2cc819f17b9 0x86410e89650c22) (w 0x221c1b38369042e 0x273c3fe840b0822 0x315423886090436 0x1f9c3d0875d083e)) (q (w 0x1bd40b384630ff2 0xfe4083441f8042 0x11ac5908c550ffa 0x840b384630ff2) (w 0x107e01a86f5083e 0x21fc4ad894f18a9 0x87408f4451895e 0x1186010871a88af))) (q (q (w 0x131636a86f502ca 0x31aa28fc4630ff1 0x16162fd856b8042 0xe2c13782171725) (w 0x147c262841f0fba 0x273a137c9730042 0x3cc2c48aa5056a 0x2f43e182c10e2a)) (q (w 0x13440a81330172 0x1b54427807108d2 0x1f9c0288733091a 0x84237875d0f42) (w 0x1bd420f87dd12e6 0x109c10483f281e7 0x131405f8034898b 0x1fe410b839509ce))))) (q (q (q (q (w 0x1ecc1c08463023e 0x1ccc24686d501e6 0x9bc3fa846f00a2 0x1bd420f87dd12e6) (w 0x27c1f140358042 0x12bc32080ff0b3e 0x3ce20383d080a3 0x224a08fc967129d)) (q (w 0x7c4184840904ca 0x2064167883d0ab6 0x9be63585fb08e2 0x167c4e782910859) (w 0x53403042918042 0x8fc1cb852a80c3 0x19d433b85890ba6 0x6dc28284ef0ea6))) (q (q (w 0xc1c01e801b03e6 0x177451982150d32 0x1a241cd883908de 0x11e40da833908e6) (w 0x8fe227829a829b 0x3ba1cbc4370129 0x29e401a43d19176 0x1ac4165869887c7)) (q (w 0xd261a48034883f 0x2320b1c95d02c5 0xdf419f805980b2 0xa8e1518034811b) (w 0x4de121813715bd 0xe4a1becad90069 0x12843eb87db0956 0x1dda1c9c8bd0fbe)))) (q (q (q (w 0x5d221bc6f3018a 0x288c28d446f8afe 0xd2257c4fb08e7 0xe640e344c58a6e) (w 0x1c9c5938c50838f 0x11dc29284c48a0b 0x21f401a44c58722 0x149650f8a868a3f)) (q (w 0x130601080710981 0x4229bc0c502c5 0x84284457f82d2 0x9b6010826c8a13) (w 0x1b6a2c5cc5d0d71 0x54e2c5816502a6 0xd22c5caed0e69 0x94401a43b18762))) (q (q (w 0x14ce299803484a3 0xd229ac5350069 0x21bc01a44818902 0x121e29084868ba7) (w 0xd2297c52f0069 0x84169452d8a5a 0xb3601082cc85a7 0x5d21dec5210779)) (q (w 0x840dc41758042 0x15162a280348373 0x157a2aec0210ab9 0x842ad455f8042) (w 0xea61d480348ab7 0xd21d6c3ad0069 0x14841df43af875e 0xede1db8034877f))))))) (q (q (q (q (q (q (w 0x14321dac3b50069 0x84285450d8042 0xd2e010834a8a17 0xd22a3c5470069) (w 0x94c01a425584aa 0xb3e01082ce84a7 0x10aa213c021084d 0x247c01a442b8042)) (q (w 0x121629084848cdf 0x116a216c0210859 0x14844fa445b8042 0x1a664fc80348cef) (w 0x11c2236c02108d9 0x841cd44718042 0x15ee010857a8737 0x167a1e6c3cd0069))) (q (q (w 0x28d401a459f8042 0x1b164fb80348d3f 0xd236aca5f0069 0x2adc01a46eb9566) (w 0x1c560108aaa8deb 0xd216ec02105b9 0x842eb426b84d6 0x15262a480348baf)) (q (w 0x87a38dc5211225 0x842f9421f8042 0x1cce45980348be7 0x1172304c0210c11) (w 0x2b9401a445d8042 0xa0e14180348ebb 0x24ba3bcc5211379 0x2c4c01a47a18042)))) (q (q (q (w 0x1eee51d80348f67 0x19223e1cad50069 0x1a3401a46498042 0x1f7650880348d1b) (w 0x1a523f3c02113e1 0x173c01a46958042 0x1fbe4fd80348b9f 0xd23fac9a10069)) (q (w 0x2dbc01a47f996ea 0xf1e01083c68ffb 0x156234ec0210d39 0x8446945598042) (w 0x1aae01086aa905f 0x1ab2234c02108d1 0x8435846ad8042 0x1e0601087808d63))) (q (q (w 0x2aea2d5c0210b55 0x257c01a48358042 0x20f6010883c9077 0xd2422c0211111) (w 0x840d34115822a 0xa161428034834f 0x22da2a9c5210aa5 0x148427148558042)) (q (w 0xde61bc803489c7 0xd201bc021006d 0x2b401a41af835e 0x25604a8034815b) (w 0xd22edc0210bb5 0x2f8401a482d905a 0x16062c0803490db 0x2b1a0aac02102a9))))) (q (q (q (q (w 0x841e9486f8042 0x21ce010895a87a7 0x279240ac0211029 0x8411748798042) (w 0x21f6010897c845f 0xd2441cbb50069 0x22fc01a45318a62 0x3b601080ec910b)) (q (w 0xfea119c0210465 0x840fe43fb8042 0xe36010838c83fb 0x52359c0210d65) (w 0x2af401a40158042 0xeee01083ba9113 0x6d241fc021107d 0x840ef41b58042))) (q (q (w 0x15be010856e83bf 0xd2445c52114e9 0x298401a45718ae2 0x189e0108626911b) (w 0x1b9a118c2310069 0x8435e46e78042 0x223e010898a8d7b 0xd217dc02105f5)) (q (w 0xa9c01a46658cca 0x17f62fe8034854f 0xd2383c0210e0d 0x8402241c98392) (w 0x115e0108456808b 0x1a2a20ec41d0069 0x200401a468b8042 0x6ae01081aa9003)))) (q (q (q (w 0x118a449c02113fd 0x8441344638042 0xfb601083ec904f 0x11421a6c5210699) (w 0x57c01a44518042 0x91e123803482bf 0x1232290c9430069 0xf3c01a448d8042)) (q (w 0xfce01083f2879f 0x1423dec7bd0069 0x843e840518042 0x9be010826e8fa3) (w 0xd23adc0210eb5 0x840a643018602 0xd61cb8034829b 0x1e32010c021083d))) (q (q (w 0x11e452a439790b2 0xe6c23c8b64883f 0x225e3d687af10b3 0x24140ef8b1509a1) (w 0x10043e948998736 0x77c3c148a38f8e 0x87c3c441df8efe 0x63c26148a58f16)) (q (w 0x1e245ff8764831f 0xdd419644c38f16 0xdd60b38162865b 0x10b2453c4150f09) (w 0x22c63bb88ab8486 0x11b2459c243111d 0x105245bc5350a72 0x22543b788bd87f2)))))) (q (q (q (q (q (w 0x1bfc44a876f1536 0x23063178470917f 0x113c45f48c5928e 0x23263238174917f) (w 0x1dbc227815b0dfd 0x14d2466c6df02ce 0x17421348d1846e 0x2dc61a81ca91a7)) (q (w 0x23ae200841491c7 0xada363c6c70e2d 0xe6a480c89512ba 0x243e24c89099072) (w 0x1dfc489c2b3001d 0xab423949178e0a 0x240427e8045001e 0x239610e88e49233))) (q (q (w 0x206e2ad881b059d 0x247e3eb81670ddd 0x1d943b682fb0e39 0x14de29b88aa9253) (w 0x2b3a497c2c71199 0xb2c09b493381b2 0x2a4346413790fa 0x2b6135837d015a)) (q (w 0xd6a135c53911a1 0x1814167435b8c0e 0x146c1b3834b0c9e 0x181e174896e86fb) (w 0x1dbc1fc88cd0829 0x235c23848bf917e 0x15362a687a891a3 0x6aa28cc5190d95)))) (q (q (q (w 0x181416649358cd2 0xcb430449398f6e 0xddc114850c865b 0x184c00985268453) (w 0x24f646083de86ef 0xe4405b896906ee 0x17c21bbc7250156 0x1c7c39383d3089e)) (q (w 0x255c1c882c30ae2 0xd7a2b8c37707ce 0x4842b886770652 0xf9c4ab861307d6) (w 0x15c61e580ab06ee 0x118a2f8c84d1899 0x17c4398857111ea 0xf9c4ab86130796))) (q (q (w 0xdde1bb83eb0156 0x234a286c3670a19 0xd7c05b812111ea 0xd7e1b283cb06ee) (w 0x21c42b8c1050c75 0xca416186c90d82 0x109a2f8c30f0022 0x54c1c885f100be)) (q (w 0xddc1f3895706be 0x203a2f8c0b70156 0x118c3c645718ae2 0xd8c1e5884a8c77) (w 0x109a03bc5f100ee 0x1d2c1d3884b16c2 0x53c161873d0ae2 0xc3c2f880770dba))))) (q (q (q (q (w 0x2dc1f3895706be 0x1de1bb80ab0722 0xf7c2b683810819 0xcc21384710c5e) (w 0x39400982c302e6 0xddc0558391016e 0xeb4173407780ee 0x129c47e833f090e)) (q (w 0x8fc47a40e5804e 0x152a03bc07706bf 0xfac5404287850e 0x22403bc0ab00ee) (w 0xdde47c87b68113 0x38a1c0c545126d 0x1de055802700ee 0x1dc1d3c6a106c9))) (q (q (w 0x1cc203bc08907d6 0xf2c090408988c6 0x1dc1f38930875b 0x5cc49f456d875a) (w 0x1dc16383ad0ada 0x15b631688c8875b 0x9b4319849507c1 0x88c0eb854b08be)) (q (w 0x1f6c3ec87850fae 0x5d44cb864684db 0xd9c1c186690a32 0xb1c03b41758722) (w 0x2ac2178aca87c3 0x6ae1c181aa885f 0xd8a28cc3d5085d 0x228423187db0356)))) (q (q (q (w 0x146404180dd07d6 0xeb403b80ab069e 0xd9c2b641ab87c2 0x3a4206817307be) (w 0x2ac1c880b70106 0x12d228cc3e1075a 0x118400843cb8796 0xf2c1b1896f0096)) (q (w 0x14641f580dd0156 0xf9c083401180ee 0x460d58011069e 0x3a40b9846102e9) (w 0x2ac05b80110106 0x460d583e1075a 0x1ce430d819f141d 0x2ac05b864d10c2))) (q (q (w 0xf9c03b80dd07c2 0x2e244ea8a028097 0x5d6231877681d3 0x17ec238888701d2) (w 0xb9a074c3e10ad6 0x3a449584870752 0xc8c03b80dd07c2 0x10bc008804b0656)) (q (w 0xbc1f5893e8023 0x176a074c3e10097 0x4fc1b241ab83ae 0x4603b801101d2) (w 0x1cf4238824311cd 0x23340cf80b7058a 0x1dc05583e10022 0xf34425857e81d3))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c0c28ad10022 0x3a607483ad0156 0xf8409f804b06c5 0xa1a025c0e900ee) (w 0x24ac04181ad05d2 0xe4405b804b0c36 0x12e055818507c2 0x129c1df84810665)) (q (w 0x37454980ab01ca 0x204017833f06ca 0x152a072c0770096 0x19a41c1893709ba) (w 0x2a741c884850a5a 0xeb4151840c81d3 0x24f403b80dd07c2 0xf840418391016e))) (q (q (w 0x2ac03b80dd077e 0x39c13641858666 0x58c2a583830c66 0x10cc51b82c50cd2) (w 0xd9c07280e9030a 0x5cc1b2833f0106 0x12c040802f01ba 0xeb403b8391016e)) (q (w 0x461f08011119a 0xf8409d83eb074d 0x4603b801100fe 0x9da017c3bd0129) (w 0x18ac1d2404b818a 0xeec14383c30146 0x167c01c806d05de 0x110420e4077884e)))) (q (q (q (w 0xf7c1c8851e8147 0x152c2168633046e 0x129439640e5818a 0x65417484950952) (w 0x1b6c02580f3107a 0x152c31987b70bda 0x39e2aa87250a4e 0x1d9a074c3e50609)) (q (w 0xe34371413b8586 0x4d405f86e2830b 0x13d2136c673109e 0xe543c983238a2a) (w 0xb5410b82210d86 0x6143cf84e705ae 0x1324136843108c6 0x1e5406886b6830b))) (q (q (w 0xb5c0eb81b484db 0xe963be833f85b6 0x30d21d3c4030dc5 0x1c821d6c9b70022) (w 0x188c27a83bb858a 0xb5c16a854b074a 0x17c0c243bd8f26 0xe0c1bf86c31046)) (q (w 0xeb20c2c7210a2e 0xf0e53183bf943e 0x10c427384bb0309 0x13241de80ef0cd6) (w 0xfe41d6826c8797 0x1e8c0c284a9107a 0x152c31987210796 0x3bc335843109ce))))) (q (q (q (q (w 0x61616284c9077a 0x1b8a136c5730a69 0x1e5435b83bd818a 0x6160c283a48797) (w 0xb3c10b82ad0891 0x1a0a1f0c2d307bf 0x20021f3c2d905b6 0x202a201c481143a)) (q (w 0xf9a217c2d905ae 0xb5419143e791a2 0x344143432385ae 0x2482218c2d905aa) (w 0xbe617c83ad14ce 0x6143ce84310f2a 0x10ce19187928863 0xeee1dd84318862))) (q (q (w 0xeec240891911dd 0x1e7427881850f3a 0x1df20c2c3e7030a 0x10c43908185058a) (w 0xb6416a8286830b 0xeee3ca83bd0f2a 0xef649280b708b9 0x1272218c3e70ef9)) (q (w 0xb6c16a819f1212 0x6160c2845d8f36 0x17d224ac54705cd 0x1b8a16dc2db05aa) (w 0x1e7c4ea84a5829e 0x1c842b585fb030a 0x6a41f144a7858a 0x146621d879889bb)))) (q (q (q (w 0x1462293c34f0129 0xb6c330862306a6 0x149c05684810f36 0x1e7c13882d705aa) (w 0x129c1d2879d030a 0xd4e253877d07ce 0xeea1f3c4a70861 0x12045cc435386a6)) (q (w 0xeb420b85b48777 0x1e4c138845d0902 0xe943ce83e706a6 0xf2e46083cb094e) (w 0x197416d87fd0f35 0x1e741f3827108e2 0x143a16dc4a7074a 0x24aa218c2d905aa))) (q (q (w 0x1e5422e84810b3a 0x1e7416d87a30862 0x9c41d283e71182 0xd4c3c984a7030a) (w 0x16d20c2c3cb0f32 0xb6e24083ad0dd6 0x1c0a1a9c3d1085d 0xb0c3be43cb888a)) (q (w 0x51a19fc33f07a3 0xf9e16c82d51182 0x1c8209dc1850275 0x205c1e54431858e) (w 0x1df421d87990446 0xeec3ce445d8276 0xe9c0a344a7874a 0x117622e879e874f)))))) (q (q (q (q (q (w 0x11c39083670779 0x19bc5f280f1058e 0x1d9c5b48329087e 0x117421d8799030a) (w 0x1c43ab43298762 0x55c16b82d501e2 0xef621d87990e42 0xef434680b70ad1)) (q (w 0xb5c16a872102ae 0xca43c9843b0f32 0xca406f81148653 0x1c0a06fc1850ece) (w 0x44c1fc877d06b6 0x1d9c36a81af022e 0x117421d8799030a 0x248c221811a8227))) (q (q (w 0x17e4070868d0586 0x37c1d881850ece 0x6143b382c70226 0x614163876681bf) (w 0x1e5420083e681c3 0x44e21d879901be 0xa9c19384a71319 0xe94191879d0f26)) (q (w 0x1174070872101be 0x1e8c0c287670586 0x2fec5c940df8226 0x120434387ef1206) (w 0xb1c1a987208227 0x4ec3be81850ece 0xf4206fc0df0f2e 0x6143b3800f0566)))) (q (q (q (w 0xb541d38794822b 0xacc5ab411785b2 0x1e4c5cc87968237 0xe94191842f0f3a) (w 0x3bc45d82c30efa 0x38439080df090a 0x45a06fc1850ece 0x18f402e862f046a)) (q (w 0x15c42178031016e 0x1c840ab82d905ae 0xc606f879901c2 0x1b0c1c184630f3d) (w 0x55c02e805f03c2 0x37e3cc80e10e42 0x16ec06f89610795 0x3843908157135e))) (q (q (w 0x1df401887970f32 0xb0c07087210866 0x1e72018c1850ece 0xc40c28767067e) (w 0x45422787028063 0x129421840318062 0xc601881850ece 0x4ca06fc3af1119)) (q (w 0x2b4a070c0670206 0x1e92081c0310172 0x14aa08ac6e50502 0xb4a08bc49707de) (w 0x2cda09dc1331006 0xb2c19641858bda 0x8743a941af8062 0x16620f0c1f30446))))) (q (q (q (q (w 0x3c22b821904be 0x59c10d8451085a 0x56c35941678062 0x5960b2882e82b7) (w 0x1204290861d1001 0x1b14190809483e7 0x1a6417381f309ee 0xec401741f38902)) (q (w 0xa437a884907ee 0x12040038a0b05fe 0xa9e1d483f0805f 0x162216ac4630f61) (w 0x1be018806f00d2 0xc4260803f16ed 0xb66162873085af 0x854147878d05ae))) (q (q (w 0x27412f8aa500de 0x1fec13b8273148a 0x1f943ac87771406 0x11c444382d508c6) (w 0xb5e007839b113a 0xe5a191c28f1275 0x7143e74327858a 0xc9c0b681410222)) (q (w 0x5c2c4803d0072 0x1fb403e83230bb6 0x27407788bb104e 0x2a945018277016e) (w 0x11c4443889b04be 0x1ddc52287e5001e 0xc8e01887590ff6 0x195410a803f0265)))) (q (q (q (w 0x2abc191808916ee 0x9dc04e825f154a 0x221c44e85bb1136 0xe6c2a5800f148a) (w 0x1d643f28a0308e2 0xc8e01887fb0eee 0xc9e3bb89c5084d 0x9cc5bb825f0b21)) (q (w 0xc9c105806504ee 0x29144438219043a 0x1d643f28471001e 0xc9e01887fb0eee) (w 0xca604180b70469 0x16620b6c16d1505 0xcb6018845108ae 0x1edc131820b0309))) (q (q (w 0x277a19fc0d1084e 0xffc01c80ff0036 0x2314213859f050e 0x14ca00dc0310732) (w 0x11ba1a9c2370a72 0x22a4098435b8802 0xbfc1f1427584ea 0x2012016c02f005a)) (q (w 0x23d44dd402f91b2 0xafc36987130582 0x1bcc161877700c2 0xbc3e287b10e62) (w 0x1f3c05b802701ba 0x9e01682ff000a 0xe32017c0bf05b1 0x20439886f3122a))))))) (q (q (q (q (q (q (w 0x1ec411a85b100ba 0x9c1fb83a90a4e 0x9e16182ff0eee 0x3a030c51512b1) (w 0xb665a582bf872e 0x1f6a1c6c0d1084d 0xe961b381210696 0x1fcc119c23310cd)) (q (w 0xebe1b48608874f 0x50c0a0805d026d 0xd740d641378062 0xe9c35587ed0902) (w 0x2c003807d122a 0xd7602e878d0eee 0x27b21d3c0d903e5 0xef64b6892b0722))) (q (q (w 0xef41e5ca0315bd 0x1edc2f68243000e 0xb1c3bb80ef0d12 0x1b4c0b68712877b) (w 0x17ec1ae816502b6 0x1bcc1de82c70ad6 0x56c38943bd851a 0xf462b585fb0de6)) (q (w 0x5941ae816d0da5 0x10dc14686f31162 0x1f04163856b0bf6 0x1fea1aec3d1077a) (w 0x1b4c3d0808d092a 0x14d40b287130a72 0x4e409f88b102b6 0x1f042b585fb0d36)))) (q (q (q (w 0x35c05580a901b2 0x2ae379835d016e 0x59c06bcaa70fb5 0x1f943ac87c1086e) (w 0xb1c3bb80ab0f62 0x50c41341398de6 0x4e406c814102da 0x1c5419640d9821a)) (q (w 0x86455387db180e 0x15ac3db85fb10fa 0x1ddc1e880d900ba 0x1f943ac8097058e) (w 0xc405587b10de6 0x3660cf804a8157 0x9d2055c0ab1275 0x4e63c683e90486))) (q (q (w 0x29520b2c44b108d 0x147a0b3c31303de 0x30e20f7c3b504a6 0xed406d81ef050a) (w 0x6e206dc89504a6 0xa040f7c5b30c8e 0x1bcc06d87c10ac6 0x1f6c055873102ae)) (q (w 0x158c0dc40db912a 0x1f6c23f85b30c8e 0x22543ed8bb30f82 0x2ac39880db0eee) (w 0x4c60f7813084a7 0x1cc444a87db138a 0x2ecc06d87770156 0x22543ed80ab0e62))))) (q (q (q (q (w 0x147a0f7c895101a 0xed41fc83f10152 0x4c2054c1ef04a6 0x2a43798151017e) (w 0x2ac39880db0eee 0x2372054c8950fb6 0xc41fe41318062 0x7be018858e82a3)) (q (w 0x1652001c0310005 0xc42cb42538062 0xa06018860e84eb 0x1842196c0310e8d) (w 0xc42c4435d8062 0xf46018858c877b 0x66216ec03105b9 0xc456d41998062))) (q (q (w 0xfbe018865487cf 0x23a21fec03116ed 0xc40a543ff8062 0x10be0188bf68297) (w 0x21f20e9c03103a5 0xc422944318062 0x5601880148867 0x902171c03105c5)) (q (w 0xc422842418062 0x9be018826e8887 0x47a0a6c0310299 0xc403b411f8062) (w 0x1de54687b68063 0xbc225c7771406 0xc8a017c2c30eee 0x317c1d682c30702)))) (q (q (q (w 0x23dc16286428647 0xc0c0f9854b0c46 0xba43ed88ad0f9e 0x22541fa83230f62) (w 0x9c01786f28607 0x1f6c45e88ad0606 0x112a013c89518be 0xbe1618027016e)) (q (w 0xecc23685610ff5 0x9dc29a81950a72 0x11c42168887046e 0x4405b83ad07f2) (w 0xbc1618777004e 0x11b4135842c804f 0x9c4568094805f 0x9ae095865e804f))) (q (q (w 0x2112181c46b06e9 0x2f3c16843238256 0x18142ee813305a3 0xece2a587b70b76) (w 0xdac13281f10a21 0x11b441e8b8f04c6 0x2e021b5c1570eb6 0x242451944518442)) (q (w 0x13cc02481e488a7 0x148c434404986f6 0x314236842d0a96 0x1c7c02686e0818b) (w 0xc54538404d8efe 0x134424983c683cb 0x16640f0869710b2 0xc561cd8905055e)))))) (q (q (q (q (q (w 0x156c24984ef0ac9 0x66433a832d0a7e 0x1a5434580a1077a 0xa621bdc39b120a) (w 0x4e222ec297007e 0x164209cc6f3017e 0x12043e1446b877a 0x12560ab871e8927)) (q (w 0x152a0a6c14d10b1 0xa1a1acc2ef06b2 0x21dc1674425884a 0xc5c13a44a591f6) (w 0x71400b839f06ba 0x20fc2cf83d30d5a 0x3de2a5864101ee 0x167c03680ff04e9))) (q (q (w 0x1dc42218103084e 0x152c2dd80e10e6e 0x8b61168bda8207 0xbdc18885cd0659) (w 0x191c30f835706aa 0x213c09a80bd0696 0x2f61b684110816 0x2f417bc64f0695)) (q (w 0x97c16740bd86da 0x205417b42498492 0x102419642f78446 0x16ec07083fd082a) (w 0x2fc23443118a96 0x91e20c8246865b 0x1ac40e781d507fd 0x7563db85a10532)))) (q (q (q (w 0x117a14cc3ef030d 0x8cc3c2434b8942 0x1ef404a42338fb2 0x222c1fb4085810a) (w 0x5a43eb439f87ea 0x1c6c0a043d38d9e 0x2254334440b8286 0xfdc20580790823)) (q (w 0x252205c0dd05fe 0xfdc1d8813d1542 0x4f606e840b05fe 0x21217fc349143d) (w 0x4f40a080790102 0x37400281430816 0xac21c8a16810b 0xae27180790cd2))) (q (q (w 0x4f645c88b30c71 0xe1c091843908e9 0x48e00380050582 0xb1c46688950279) (w 0xac0a080f1058a 0xcc209ec14301ba 0x4441cf8a4300b2 0x20dc2088123056e)) (q (w 0x5041628aa1027a 0x140a184850056 0x1e04280dd000e 0x48c15b81110129) (w 0x1e416281411542 0xae00380dd0286 0x1c06e83790069 0x19a40b2802b0cd2))))) (q (q (q (q (w 0x1e12003c1430056 0xb040a9402b892a 0x1c01ac8f50536 0x10ec21f82b6800f) (w 0x24cc0b6874e80b3 0x734250802080f3 0x1541958053100a 0x1c03e8079021e)) (q (w 0x21615b8785058e 0x2dc06ec8ab0129 0x1e1416388cd00f6 0x24cc1d5874e8223) (w 0x44600381110247 0x201446a81cd0695 0x1541958b8700a6 0x1f4042807901e2))) (q (q (w 0xb1c02c80070222 0xfe41d64085856e 0xa0c3ef8483005e 0x2dc00888ab048e) (w 0x1c03e807900f6 0x2143c282c7119a 0x7dc02b4011856e 0x1d402a805303ce)) (q (w 0x441978123021e 0x1640038143010a 0x4618182e5056e 0xb9c0eb88130cf9) (w 0x3c4448819f0042 0x4240a0816d0c36 0x2334003814300f6 0x4da010c07d058e)))) (q (q (q (w 0x2543db85ed0b42 0x843a78097021a 0x233402c800700f6 0x1f543a68011058e) (w 0x1e15b83030f0a 0x4fc06e808d05cd 0xc0c3c28007016e 0x50c16388cd0022)) (q (w 0x225433482b700b2 0x1c160829a800f 0x1c040a4871e8023 0x1c00881528043) (w 0xd2003c00711ea 0x22a003c007058a 0xe40cc40118c7e 0x15ac2fd845f05a2))) (q (q (w 0x11c2017c7b70bba 0xc4201ac7d10b36 0x15ac323885510e6 0x175c357883c80a7) (w 0x15e15682ce80ab 0x12a4283851d0fe5 0x1661b382170ab6 0x15dc27d892d1245)) (q (w 0x1edc2f68277016e 0x1d629c84010f7e 0x1ebc0cf83ad0fd5 0x1d40d9826f06d2) (w 0x155c29e81af0fe6 0x3c156860900b2 0x100420482d30f7e 0x1a6c2fd87e30eaa)))))))) (q (q (q (q (q (q (q (w 0x6d202cc3f90ad6 0x26c203ac03f0082 0xc43e5407988ee 0x8dc26240318e92) (w 0x1ee0cf8ba904f2 0x52042c3671385 0x562d685bb0bf6 0x22e1b3821712c9)) (q (w 0x4ca046c8210f8d 0x16ec35689eb0636 0x9d206ec54b0c82 0x1ab412080c9019e) (w 0x1962084c4150036 0x4362a581090c82 0x177c451869d0e69 0x198a087c0330802))) (q (q (w 0x5dc10a4111877a 0x16dc233412382f2 0x11f413a8656827b 0x5262ac87e8827f) (w 0x54e30483510389 0x1e443b288e10621 0x152c43f88730f0e 0x16ec0a9813282cb)) (q (w 0x7c3f341538a96 0x77c189825d0262 0x139c27e878b1222 0xd3c28d8b9317b6) (w 0x8741b3816d8f0e 0x1e4440a8691042e 0x164c42f808d01fe 0x152c2dd834f0982)))) (q (q (q (w 0x10a20d7c7b700e2 0x1c1dc802b0732 0x4ac07788bb035e 0x14ec157881a8057) (w 0x199c1ae8aa5096e 0x87400e8275077a 0xc7400f84f483bf 0xa5423d860d04a6)) (q (w 0x8640ef88f1042a 0xb4408080fd043a 0x23841d784c10b26 0x1f1c5d187830fa6) (w 0x1c4091802b0f92 0x188c43f86050bba 0x152c3db86890b76 0x140c248812b01de))) (q (q (w 0x5943c2402b869e 0x59662781ae81fb 0x149c01988a306d5 0x1f4c3a485030922) (w 0xae01581650f8e 0x5b20b2c2c10065 0x3fc36082170716 0x11a42308815043a)) (q (w 0xac3db80710982 0x5b608284c081ff 0xac095823f01fe 0xe2c0b88b4081ff) (w 0x1ba20b8c6c9042e 0x5c42f741af829e 0x1edc0388461102a 0x3fc0d7854b0b76))))) (q (q (q (q (w 0x2574382402b8056 0x1ed43a087ab0296 0x3fc44a87a881ff 0x52c4ae870081ff) (w 0x1e143c3873b0f22 0x8d443c80328297 0x215417d80b700ba 0x22540a58171820a)) (q (w 0x10ca07fc02b01fe 0x33415881b303b6 0x129452283fb15be 0x1ebc3b4885505f6) (w 0x1d043bf85e70f6a 0x1edc2f6812b0f56 0xea44ba82848297 0x92c1f785e2835f))) (q (q (w 0xac4ae891683b7 0x79e07f81c883bf 0x1b041c186710dc1 0xcc3c8856b08c2) (w 0x7e662381f88483 0x77e0ef81e70481 0x44e089848103f1 0x1a2a0e0c1c10ec5)) (q (w 0x1a743ec870b0566 0xcc44a895d020a 0x3fc08981df0392 0x97c04e81da81ff) (w 0x4ac164411390aa 0x85c61d40ff81fe 0x1774364820f0706 0x6543db846103ae)))) (q (q (q (w 0xbe424387cd10c6 0xe0c33886e883bf 0xcc2b584610d92 0x1f4c3c181df03cf) (w 0x77e01580ff0f4e 0x1f4c0ef81c903cd 0xae01580ff0f4e 0xac07fc12b06bd)) (q (w 0x77e0b682d48057 0x160a0f3c4c10f51 0x1e9c3e787c715c2 0x77e015863b03be) (w 0x14e029840f0829 0x18ea09cc1390eed 0xb0408a41f98056 0x18142ba866d10ca))) (q (q (w 0x152c3db82fb0b76 0x5b43d881050256 0x83e0ef802b03f2 0x1e9c260844f04d5) (w 0xca0efc1df041e 0x17403282350212 0x124417d8855016e 0xca084c105069e)) (q (w 0x83e1fc8401075a 0x5c60fc817103bd 0xac0fcc4630f9d 0x113c16c417182e2) (w 0x41443c42418256 0x1c1dc814f0dc2 0x5c40a786e902e2 0xfa426087b082e3)))))) (q (q (q (q (q (w 0xba434286f28497 0x23fc40283650066 0x12044d3864d0656 0x2054c7db0152) (w 0x1fcc447868b0226 0x1e343ac83e90152 0xac23182710922 0x902000c1df02e2)) (q (w 0x7e4015800108c6 0xac19340018056 0x8fa000c4630002 0x3fc000402b8256) (w 0x94c2ea4001915a 0x180c43f80ea8153 0x118c3fd40eb8aea 0x44e23187da81ff))) (q (q (w 0x89c033806d0865 0x1b61318427044a 0x13042a585bb0229 0x1c5c121811a822b) (w 0x3b208dc7910ef6 0x1a2a076c56b0bf6 0x304c0dc41718cda 0x20f20efc56b0c8e)) (q (w 0x25ac3ac42418a22 0xb04432426f82ee 0x16ec09581350646 0x2ff43bf42758a96) (w 0x224c3e342838f06 0x1f3410287d8856f 0x5c62608170840b 0xb063e38b1713d5)))) (q (q (q (w 0x1e443c285870ec9 0x1f3447687ae85a3 0x225a172c54b0b76 0x75c49384e71132) (w 0xbe61fc85d706ce 0x51417c808d056d 0x5162428a3105ca 0xade095810f0829)) (q (w 0xb9415b808d0581 0x28c4019854b0c82 0x40a28001090a 0x12142a9414585a2) (w 0x6841bd42b78002 0x75c47888e1062a 0x1c5c3868219043a 0xebc09183b30e22))) (q (q (w 0x1c446580f50202 0x191c000812b0982 0x1edc2ee856b0d36 0x1ebc46f817081eb) (w 0x3d447941018256 0xb4428181010982 0x3d60a28445056e 0x14a080c58507c1)) (q (w 0x19b40bc87090e1a 0x46c47d83fb01da 0x9c41358283023a 0x152c320856b0bf6) (w 0x17da029c7b70b42 0x107c529842d03d6 0x10d407e8a45059e 0x1dfc3c8878b0f12))))) (q (q (q (q (w 0x9c43c187870e76 0x11c432e856b0bf6 0x49400080ef0cd6 0x4140a9405380a6) (w 0x1e9a07ec54b0c82 0x1c40d5411b8296 0x319c07e87cb0f9a 0x16ec13880530236)) (q (w 0x14e000812b0a96 0xad40c388730501 0x14f412f852881fb 0x102407e811b8572) (w 0x238420a8a5303e2 0x1e2421a8a45059e 0x1cec3bf87910f0a 0x15ac32385fb0f0e))) (q (q (w 0x51623888d70cba 0x68c0f280c708d5 0xa4415782b10336 0x1c34167827308f2) (w 0x17ec38787110df6 0x90c23888870ad6 0x3b4222870501da 0x3bc3358053028a)) (q (w 0x14e00080f5056e 0x1c02076c5870f21 0x1e1439d878701ee 0x49408d40f58f06) (w 0x154204840f01ea 0x294c167821703e2 0x1e1c0768765148a 0x1e243c587850e76)))) (q (q (q (w 0x1e443db8605086a 0xadc23888d70cba 0x74a076c8ad0002 0x5c0da84cf00a2) (w 0xb8a07ac85505f6 0x43c08f830d07aa 0xba42eb83c1092e 0xd841b28367096a)) (q (w 0x19ac07a830f062e 0x1ab402e80170cba 0x215423c847101de 0x1fc43fb810505f6) (w 0x4ac3f487610fa6 0x161c07bc5030002 0x43e07682b700a6 0xd841c18bd90d95))) (q (q (w 0x190402e84d9061e 0x1f1c3ec854b05f6 0xd841b386908237 0x1ab433580f5061e) (w 0x1d0c494805d01de 0x43c3b686a90eea 0x4095811b01ee 0x3b415b80530a06)) (q (w 0x1684121829c81eb 0x155c08b410f8f6e 0x43c3e580f908f2 0x15401983f900b2) (w 0x235c10b80b701a2 0x11c452282910cba 0x14c00080f70486 0x14e07680f5056e))))))) (q (q (q (q (w 0x14c04688b30fb1 0x22b407682b701ea 0x3b626082d480a7 0x69c07ac463064d) (w 0x14e029811300a6 0xa3c2688a7d0369 0x166433d86970a86 0x11c446b82af0562)) (q (w 0x6dc0d9845281ef 0x11e4007826301ee 0x3e6077866b01ef 0x17ba087c03d04a5) (w 0x45e0958c050876 0x139c229820710b1 0x85c5cb83950952 0x1340b281168237))) (q (q (w 0x98c23086c10236 0x1e2c2a585bb0256 0x415b80530f12 0x11e40eb8ba4822f) (w 0x1c4438786fb0e1a 0xac4131821d089e 0x140c02982b3055e 0x4077866b056e)) (q (w 0xe5a08bc00f022e 0x15ac2fd844f13aa 0x14e08b8053001e 0x2aa420482810cf1) (w 0x182420a83370612 0x46e60a8414822f 0x9ac08d844f0f09 0x41457084148237)))) (q (q (q (w 0x514227808c828b 0x120a08dc26b0236 0x46a056c0ad07c2 0xc3c0e2411b915a) (w 0x3014360838306c2 0x174320812b04b6 0x5162a585bb0266 0x89c1128265098d)) (q (w 0x2914007857d106a 0x15ac34d81450f1a 0x1cec3c3811b00a6 0x1e0c00087890f22) (w 0x52e26087b4828b 0xdc0c084b5008d 0x248436a8957035e 0x12d462440378092))) (q (q (w 0x1f7a0a9c4830d32 0x52c0a98037112a 0xcc606859e806f 0x10ca01bc0ff006e) (w 0x98c0338227044a 0x1dec0fe86f680cf 0x14c00087d3006e 0x45201bc1450236)) (w 0x6bc1734115812a 0x5160a980491242 0x1b2c1bf84471891 0x297)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(3,1761313),(4,98967590600839),(6,1121528812796502220),(7,491552),(8,4746638510286148668743993016975386),(9,136903090692231),(10,71288207874337423652311625941165195274),(13,19109721485375612037220243545558081558),(16,837756402578964513),(17,131952066560054),(19,1080982120619196528),(20,127008760782983),(21,15099764767),(22,1058472920454586482),(23,17115838832783799473094385795219021842),(24,4665493985154719288114523450630166),(25,14362820694),(26,4464580496829645774886),(27,9150566947541339078687),(34,1450016),(35,114363102093451),(36,1085496716705767610),(37,1396163716931960857),(38,10552465453950287142970),(39,9187564045975429062872),(40,409868250168680467),(41,1116994969887047711),(42,8892123343589384847392),(43,21476384800),(44,579392512634829883031310229536),(45,9187564034978701623374),(48,43985767284767),(51,18777373877034661764033056755624828934),(54,2292159897098957734867316498489366),(55,1751943688038268943),(58,58830448975883),(59,3691298838),(60,1612416774937829446),(61,886458763679773548575596142614),(65,14362787926),(66,8892393559566423040032),(67,1121520016166207521),(68,131951998795806),(69,1121528813869211697),(70,8265123232001669980187),(71,1548320),(74,119861197521010),(76,465522895143708307142464802077541291606022),(81,1121516718101299314),(82,916177787583101432530488442964),(83,819742004003135622),(84,1346594981489491974),(85,131952066846832),(86,6490967829788785359077270799400992),(87,14363025563),(89,1121528809910419486),(90,134156593750204),(94,1260130955540001516764852685194593897046810638),(98,4464630028179209642009),(107,131951932342368),(108,1396172515172605977),(109,8855261394934149546010),(110,1282437144757820672137991676139454007936696326),(111,1121520566324584562),(112,10551947481160811274251),(114,9186992007449227485209),(115,963857189796503582),(116,1035947225468428422),(117,508960089508904992),(118,1080977162414317594),(119,416),(121,12618117929805699014681),(122,1117024661197291551),(123,60150000983179944356001973506534555680),(124,2434173912501107104704028848963616),(126,3925067284006751415210772587647460635234795549),(127,136355548954656),(128,16175161376),(129,450639494108667310295430193177),(131,136905372663886),(132,314455304582151017653340428168087105437727),(134,10505736247035809134236324376068172590185231671322),(135,14942200488369695350790),(136,1625818158386462726),(137,131956428505120),(138,8043708220334913347610),(139,60150021258161001077581892936666546208),(140,1058466323049701515),(141,1116994964317003803),(142,11806925115755695177760),(143,16617317561419300461217300369379508230),(144,123709286916303),(145,20267163662),(147,8634058098081557733406),(148,75264635367604908268863694),(152,32342455257716895141478406),(153,1288047087694594062),(154,1288047087694561294),(155,39555389699240286043962857525161479241204752457746),(156,594277112177160043023170797599),(157,216190376380416014),(158,3209981187697836023822),(159,34458297014635613919461382),(162,614091105752651059395957284978),(163,1540279456911474758),(164,206724829847640),(165,74962293182692260248813584),(166,284758551601791832739608313890),(168,14942407690241203429452),(169,74962293200719307907653746),(170,436892599530545169),(172,708163969013848120573620240416),(173,175925820104729),(174,1008919576698273825),(175,4685796232327918672635962653196402),(176,1121528812863414350),(177,15032655896),(178,1013412181277024342),(179,901329760518984575620118863948),(182,409871000759697439),(185,114363102060679),(186,131953609588768),(191,9187564043223227007144),(193,98416089710726),(194,1950106471098531871),(195,14905419600110310195234),(196,92918531571846),(197,968387731620216967),(199,1121528264047124661),(201,194621209362531),(204,31133529438102815655477258),(210,1044962122311057585),(214,1040455772025569414),(218,58830449360938),(220,193520556769312),(221,9187564045975429071030),(223,1058472916629209118),(224,1053962173532463302),(225,74962256289203559919632416),(227,1558308699096408138),(228,1085494518420791410),(229,117659959279639),(234,30225359365397191783038982),(237,282266651374322586111426314255),(238,10994736881380184383498),(239,1117005963795742752),(240,490934144315301922),(241,1058470170803527819),(243,8265069139323823317018),(244,24181431311140196295327758),(247,1787947744971800582),(249,1058472920454709362),(250,2211005499581924213504224828604426),(252,131956025802784),(253,1058470170803470504),(255,126450683093040),(256,1121528813870252205),(257,129206173802669),(258,856725237611053821546581344315),(263,8523328109439380889689),(269,6509953049),(271,517972787932479526),(276,1657386792527863825),(278,1085494517749325969),(279,247724370334834713),(280,1121515066552057970),(281,8634085135073625374734),(282,1040449725315334286),(286,9187564045424532250829),(287,15100788769),(288,2454448891441507397896975407218722),(291,1121514519010951282),(292,96725355237781912846336018),(293,72543592885137673183035423),(294,2312442300355490579888528234397714),(295,1116994968142667834),(296,102816485367922),(297,1823976541990764550),(298,102816350888050),(299,950361788171845811),(300,132506923581646),(301,1288047087694594065),(305,393248),(310,115461405950066),(311,166042362265635),(314,68010010381118366151860246),(318,75264635322574959376261330),(319,1121523866068074712),(322,118211795632242),(323,47834259308566),(324,1121528813870317772),(332,247603725516224686324409581583),(333,10604478497),(337,1121525514999611506),(339,972895731307430002),(348,247606446115881701997610811420),(350,124807254859944),(351,1080966175620202528),(358,21475328048),(359,21475328032),(361,21475229728),(363,9150666050928169631776),(364,1080966175754780784),(365,8671010164368804855922),(366,19109802627395240573104181753411813408),(374,1121528813870317737),(378,98531328466168114862940166),(379,62128917184544),(381,409860003831472142),(383,1121515618656813170),(384,71032915262005098922950770),(396,12175256455500821782538),(399,29922832695026112912244742),(402,15201202598604197003296),(403,9150666024533581103135),(404,8523328107241766830103),(406,355814609279770649),(413,1441288228254261308),(414,9187460452737296728210),(415,47832447057951),(417,614091105900292572028834799814),(418,111611974221965),(420,136902956515442),(421,8486511180284925706282),(422,1666451723256750181),(425,124252666609715),(426,1504246261309063182),(427,1504246261309030414),(428,463918595677175822),(429,12987052816778589241376),(431,1294369),(439,66526963753040),(442,15033180193),(443,6912663574),(444,8302003222002040750194),(446,8892393589803596611616),(448,1121528264047394930),(450,9187564043225508806832),(452,132505379938449),(454,391843406298734606),(455,123159329751184),(457,74962256289213461228683351),(458,1085497266461343889),(461,424),(464,222108463186019),(465,4026925088),(466,106394327518120781819019296),(467,8671010164365583343730),(468,118211795902578),(470,127008090284239),(472,120410953375858),(474,118211661160562),(475,120410684416114),(476,14362001441),(477,8671010166567828144242),(478,1751918947952836614),(479,1121523315238363340),(481,1121528813870309583),(483,13873626949019069382708),(485,767595368392434640455949836343),(486,124259109585010),(487,75264635300050911911919730),(488,1769933346462318598),(489,1035951069262037025),(494,1540279456911376406),(495,1441284387680690208),(496,175938035605536),(497,1058472919313989746),(499,50180385232885341968700090921890496518),(500,8855419042361449373723),(502,4169432588351288246304),(503,1823976542863245327),(505,515045622238861879591110434838),(509,517946396431958042),(510,14351814606019314769930),(511,247605841542286926641138581510),(513,8892389116448593272946),(514,136905372565582),(518,136354475982937),(522,6510280736),(526,1121513968651141234),(528,1117025214511497404),(529,1396146124343132175),(530,3357699275819103510550),(531,17594266599438),(533,216190376380383246),(534,3691397142),(535,14942272559708702466054),(536,1072086299343593208859802615822),(538,8634112156672665083962),(539,1080963973643952151),(548,132506923270320),(549,1080990366620844054),(552,166031557738513),(553,517972787999858726),(555,335904),(556,12322888965331752706065),(557,47832447205401),(558,1414163272303001611),(559,3221569574),(560,262161),(561,925728),(562,10551929466762301792281),(564,43432857034774),(565,247603725516224686323537100806),(566,8121122904),(567,12987052816778656350240),(568,420),(569,132506990379184),(573,549957784193497929607120731413282958934050),(575,10551929453568162258970),(576,129208120270962),(577,15705358563),(578,15436898419),(579,15705333875),(582,29058400273),(585,71032915243979706371031154),(589,136904768585912),(592,1035951071812124711),(599,132504910004400),(602,132505379938511),(604,891425031574052344718489354278),(608,43432857034778),(609,886435798775119776134854410298),(622,8671010155020405497970),(625,981902925864427635),(626,8855473096552094556231),(630,86447346507248549999083611),(634,1504245711217672223),(639,2312442301262406305528384630046738),(640,1121528264315601077),(642,856725237389638850569405161502),(644,21475762236),(645,1657386792527921200),(646,1657439569421631536),(648,277330306866150144393750085666),(649,15033884705),(655,136903291977842),(658,1121514518406955189),(663,124808731189362),(664,136904365981810),(665,134155586650226),(667,8264659306811742412833),(672,1675403390463148084),(674,16712114290),(676,1121520564580032626),(677,428),(678,1008923978100318286),(686,206716307144792),(687,206716307046488),(689,1080987070233444441),(690,1630362445917470779),(693,413),(695,1585333595798167584),(698,175929444237344),(700,120410953375948),(701,32438948806682),(702,66528037625944),(704,127243907139973097386860582),(705,508960090113040416),(707,12281913441),(709,1116979575516766238),(712,14315123789751604543522),(713,86446239810705903323439126),(716,15089887040847405711394),(719,17594266632214),(720,3547451),(721,8855418993431705935904),(722,3186959),(724,3186967),(725,53332152672281),(728,968390482009923719),(729,3383583),(733,3514655),(734,846849518089030855946956030024),(737,3318049),(738,14499591230488700059682),(739,14647165183078376472610),(740,14794739135668052885538),(741,3187043),(743,136903694680178),(744,9150666047630171045977),(745,842271545871089778),(747,53332220182560),(748,981884780364947479),(749,56628540162062),(750,3547439),(751,9150593984536695742522),(754,3383607),(755,8043708259925788049435),(756,7969961829223347151006),(758,3547447),(759,86446239720617418101612558),(761,63779392733266),(762,1612345298024710199),(766,1017931725836279922),(770,3547457),(771,936862532618035271),(772,6510215200),(773,3285347),(777,711649014735487006),(784,3481935),(785,3514703),(787,29319698112917294823981070),(790,3383639),(792,1747458235386396716),(793,3514711),(795,1414189110893436978),(796,128657893703713),(797,131953878056992),(799,1008919576832638991),(800,3514715),(801,1080977170870697999),(802,8486322015906839584791),(804,32989308665882),(805,508966138030972960),(806,1080944184179867760),(808,544988887132012576),(809,16175136985),(813,8855274878243026100282),(814,3449191),(818,136903694557298),(820,15033565217),(821,3416427),(823,986406529451376754),(824,124528251687765581783891993),(827,8043753311868605218931),(832,1040445877024710791),(836,3416435),(837,58827899101210),(838,986406526230118514),(839,129207784562893),(842,58827899101234),(844,124259244089458),(846,3579078225698459222047),(847,9187564045425673175154),(849,98968060395688),(850,9150620967646654177296),(851,1035930179346415677),(853,56628540211214),(857,175925820129309),(862,1657386792527716369),(867,136349911810081),(875,1117015862554853409),(883,50031738830877),(885,124259378307186),(894,1117025214175772877),(899,463914196288331787),(906,175925820301344),(921,136904365719666),(927,11437373171306787553299),(929,8634112154473641828406),(930,62124957368334),(941,544988887064903712),(942,136905036890226),(943,70730683825120790760251596),(949,11142315362309506523184),(956,1117022462577901683),(960,2080555025),(967,1794265),(985,136904768422002),(987,432),(988,14905446625006609326090),(989,1121511768487010418),(1006,124257364779122),(1018,1121520564311597170),(1020,8338910223695174844530),(1022,1121525515335155826),(1023,108203325485551235583762487),(1027,9150621011627119288416),(1028,1117019166458298457),(1031,10551947470165694996502),(1032,770202407363797126),(1034,29058531360),(1036,3449209),(1038,104576326557677776622018591),(1039,1058460275534192779),(1042,3383599),(1044,8121098272),(1045,1585320401054597151),(1046,68312278770055771986509938),(1048,7583793184),(1049,8670987641972487307402),(1051,1058470170803519626),(1052,3481959),(1053,1099007517198532722),(1054,8121024600),(1056,129758144315435),(1057,86447051521488347441324063),(1060,1040449725651345550),(1063,3547423),(1064,1360143716006101034),(1065,927841589400092687),(1066,409860003831472150),(1067,27505239328229385457360910),(1068,517973337956999210),(1069,981834202628743191),(1070,8671005660219421343883),(1075,1360145915297792014),(1077,117659958239255),(1078,1121525511442636914),(1079,69823804902845404135481366),(1081,1585320400450592800),(1082,16375980203),(1085,132506923630800),(1087,3514721),(1088,2892097),(1089,9187496482084272898162),(1090,136904768684146),(1091,3449143),(1092,1058473471284396146),(1095,58827831918618),(1098,225),(1102,3481903),(1103,1396179110094872614),(1105,9150593986729276547159),(1106,70730646787462470421659686),(1107,1008908577018429472),(1109,63225878470678),(1110,219),(1111,9150593984536427307062),(1113,517972784979566618),(1114,503637843795665278203456558679590902759458),(1115,945853786403782744),(1116,123157785034785),(1117,3416411),(1118,14563418144),(1119,14564114486),(1121,1288072926284996630),(1123,136903694917801),(1126,12214255649),(1127,3481969),(1131,3449203),(1133,101716705247376),(1137,8523368653384993456151),(1138,487304290122605574901487157185215698616354),(1141,66526963752992),(1142,10551947481162623221791),(1143,1062978719843827884),(1144,1360145915297710094),(1146,15033679905),(1152,33),(1153,132506923581610),(1154,3481963),(1155,896339318646771018263444283420),(1156,359),(1157,75264155635160452833616006),(1158,1657386792527921249),(1159,57181517660198),(1161,3959685149),(1163,927843788289327136),(1164,1974445),(1165,9187564043226314358990),(1166,8486470663288824971398),(1167,126458870415393),(1168,1777868),(1171,1117025214578606288),(1173,8523413693780991590534),(1174,1728716),(1175,10670751777),(1178,15033565280),(1180,491568),(1184,9003020034147788226716),(1190,819734300642762767),(1192,616566986015657720641381187614),(1196,1504246261309030431),(1198,157),(1200,10551803340134145040398),(1205,166033839439910),(1207,936862535235395729),(1208,175929980878865),(1213,1121528813870317781),(1218,62128917250127),(1220,1035946675981140174),(1224,32040297801453765893636102),(1225,102265050841121),(1231,1121523315976364201),(1234,1044962122311319758),(1237,129758143275051),(1241,1062978719844090062),(1249,8892393607397393498144),(1251,127000640020519),(1252,1121528813870252237),(1258,21475762208),(1264,1121530462130856087),(1265,1035914779405115415),(1269,12765664862997775466522),(1271,136354476007629),(1281,1080990366620844071),(1282,1121520016166199441),(1283,1085462078800461854),(1293,1044962122311057576),(1295,136903762043084),(1298,1777873),(1300,136904768413877),(1302,1121523315305275561),(1303,1121528814138753193),(1304,1085496717980942542),(1308,123159866687699),(1310,136903896277207),(1312,129206845038795),(1314,8120565792),(1316,1121528264047395020),(1317,16712114380),(1322,13355924648408021327914),(1323,132506923630673),(1325,1777867),(1326,1058460275534053515),(1330,1058460275534569670),(1333,1121528813467205789),(1334,1121528812326559913),(1347,136903694680245),(1348,136905574121681),(1355,1085482420772519966),(1356,1116992769656299574),(1361,8043600130098720235574),(1362,1747451634491203618),(1363,1843357),(1367,1819509228529131554),(1370,124806650757288),(1378,1008919576832491553),(1384,98416425255046),(1387,129207784399021),(1391,1396179110363324454),(1393,132506923630768),(1396,7969961829223346978962),(1397,123709286916241),(1401,1396179110363324438),(1402,1121528814205984944),(1403,136905036882101),(1404,10603986974),(1407,1117010367815032890),(1409,98967590600728),(1410,1053941280395296874),(1411,98967590625448),(1412,1035941176207327271),(1415,9187564043226314096808),(1422,1035883993079472151),(1426,1008905284121591904),(1429,1035858153482477591),(1431,1035926881885814886),(1433,1117019163639873575),(1435,1396163716931960863),(1448,126454441230369),(1457,1040445877024596103),(1464,129206509478058),(1465,1085496716705767594),(1470,1693419988130340967),(1473,170427993702441),(1477,1121520016166224029),(1478,1121520016233332893),(1480,13355951674954057474093),(1481,132506923434160),(1484,1058470171944542394),(1486,15839207605),(1487,103916332548268),(1492,13208332681419566997559),(1493,15034163414),(1494,1121530462667980984),(1495,1121528812259319953),(1500,129207784603855),(1503,8855419025868774957083),(1511,11142108172536653242382),(1512,1121528813870317752),(1516,3948013091777675517969),(1523,1693419987324903511),(1526,111829881506892948957519927),(1533,98967926169768),(1535,13208386729564038815799),(1537,1080992565912535083),(1538,927843788423381007),(1546,1116994968679555130),(1547,136903694672053),(1554,1085496717980680364),(1555,284753715345052498618726211606),(1556,8671005666816961405067),(1560,708174246064032542235635736590),(1561,9150666051479267893455),(1569,1117015867320320150),(1570,203417369329699),(1571,1085496717980704954),(1573,1117025214511497424),(1575,15032655903),(1577,128649974784033),(1583,131956428636193),(1586,8855419053355559501905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c0a58383124d 0x14182414b89e2 0xd0c37e83610666 0x1740a586b50706) (w 0x16ec060813304b6 0x514019854b0b3e 0x2540e54005822a 0x14c002859f0256)) (q (w 0xa9c17341158002 0x72c0a980491242 0x142cf80b7022a 0x1602980010256) (w 0x17ec09589d50c85 0x1407641158ad6 0xda076c11b006e 0xde452e41458b0e))) (q (q (w 0x62c06d87db0c9a 0xb6206dc05d08c6 0x118c3ed82e7089a 0x2dc06d84830d32) (w 0xcc231884281b7 0x16ec099814501b6 0x4095854b0b3e 0x46c01b800500a6)) (q (w 0x46c00280f501da 0x1e443d4005806e 0x22b400240379462 0x14e1c78c4a800b) (w 0x1203cca4106c1 0x4ac5a840db989e 0x1401580da81db 0xae0228ae2800b)))) (q (q (q (w 0xe22022c0050976 0x36e43d8a890a9e 0x272208dca1f0511 0x246c002811b068e) (w 0x1160028045090e 0x8b40bf8a29161d 0x25ea08dc4bb0402 0x46c1c489a50832)) (q (w 0x194c442411b8976 0x1402284bb028b 0x52e111813a808b 0x1f6c046812b0c7e) (w 0xbec00b806682e3 0x1f6a033c76f00da 0x1b631f808d0296 0x21fc407811f0371))) (q (q (w 0x180c032806b0b66 0x179c372813b0bf6 0x27543d5877f0e82 0xdcc095836d0446) (w 0x4ac0368c650496 0x2f42c1406d808a 0x1c43c3878d0dc2 0xfd42a789e0817b)) (q (w 0x18841ab82e90cee 0x124405e88ed0b72 0x2f62d1807107aa 0x2f43d8822307d9) (w 0x213c4ea8c30817b 0x1c44ac86250c0a 0x164c08f882a8297 0x19403585b310fe))))) (q (q (q (q (w 0x275409d85fb0c06 0x1d042f386e50446 0xba419a814b0f62 0x159c2a7867705ce) (w 0x4ac05e848b0952 0xc3c4208856817b 0x440f4822309f2 0x1f1c04687db164a)) (q (w 0x2f431f87850f52 0x2f60958a2d182e 0x4ac1f486430c4d 0x20ac327860513aa) (w 0x13dc4d5411f87f2 0x440f4822310ae 0x2343ed863f143e 0x47c3c287a90f8e))) (q (q (w 0x372008c12b017a 0x31143d385e7021a 0x175c1ec83d712b2 0x235c1a686230256) (w 0x164c06480cf08e2 0x44c019854b0b76 0x1822008c4910022 0x19c3e340bd80da)) (q (w 0x1e143a687d50f52 0x1b40088139017a 0xb4a008c005008a 0x196c3bf4067844e) (w 0x25434e803280db 0x1b6632806d017b 0x1f3a064c2f70f19 0x1b40648463017a)))) (q (q (q (w 0x46022801102e2 0x19d41de82f109e9 0x19ac43980e102ce 0x14432385bb0c46) (w 0x15ac2a5831301de 0x1e243bf84350f16 0x3e43d740458e76 0x15543d687ab0e82)) (q (w 0x11408284c1000a 0x11624285031462 0xc4c32e80370f15 0x18241ac847106ce) (w 0x1e243bf8c0505de 0x254019869d0256 0x1f3201bc011008a 0x140c2aa8a3101ee))) (q (q (w 0x12143e487490f06 0x14077866b0f96 0xc2022c0370022 0x1e9c04a803310b6) (w 0x460088037008a 0xa62018c16d0c75 0x1c5405c84570562 0xbec2fd86e50aea)) (q (w 0x1ec43a0856b10aa 0x4431d80310f56 0x79a008c01103f2 0x464568011011a) (w 0x240c61281f70891 0x28f40944031988e 0x262201bc3b10a8a 0x46a022c3b1147a)))))) (q (q (q (q (q (w 0x14625d80db090e 0x1762036c21b0dc1 0x15e41f8408d91da 0xeb420c88488173) (w 0x219c6298232817b 0x31606286e08193 0x4fa067c12d179d 0x76c09940dd82fa)) (q (w 0x167c2dd809d04be 0x3862a5888f0d16 0x8ec0a682f30261 0x9e445284ad048a) (w 0x1cec3c3819f0986 0x221c3c587650f12 0x1ee207cc4710cba 0x1aac01f81eb04a6))) (q (q (w 0x31c066812f0bb6 0x1e342be8790807f 0xf442d341058f12 0x26445f6410d80e6) (w 0x10bc1d0411b81a6 0x1ec143411f97da 0x1c1c39f80dd01a6 0x13240cf82ef1752)) (q (w 0x11c432e87b70bda 0xfe41d6880880f7 0x1ccc12b853081bb 0x4b62af87908253) (w 0x41209cc4e50be9 0x3143c8410595fe 0x4ee01980c595fe 0x1cd209fc0070771)))) (q (q (q (w 0x36436d40e781ce 0x24c012830481b3 0x1fe03f885c804b 0x24e23b8bed0901) (w 0x4b407989c70095 0x12e3c886e1049e 0xd60cf84ab0069 0x20a4079c95d057d)) (q (w 0x15041e285bc825b 0x17242e286930c2a 0x1f5c01a87da8297 0xd6096813f06ea) (w 0xd43ef837501fd 0x1004042835a806b 0x14c1c48c4a810b 0x40401a4053887a))) (q (q (w 0x1f5c5d487a882db 0x14e029809482e3 0xdba0bec9091751 0x20f4254887b06ce) (w 0xe0c625417f8802 0xd40b686690303 0x5fc32e81708317 0xc423b818b08e2)) (q (w 0x5c60b6813f006a 0x1b5c0c0817d0f69 0x5b409f81710fe2 0x5b601a803108ee) (w 0xa540a0805d0bb5 0x2dc06981d501e2 0x17b40cf827304ee 0x50649c821d0f6e))))) (q (q (q (q (w 0x9ca0b8c44f0df1 0x22540b6417d86a6 0x116022809482db 0x29220bfc2710591) (w 0xf2c3c64181943e 0x17b413884630317 0x204326419b8f6e 0x2ac1d2881f00f2)) (q (w 0xd8a0d1c24708c6 0x20417484a91512 0x280c32685f50932 0x1fc23180ab0fda) (w 0x151415184770346 0x191c138817f0336 0x5b4238865d0ad6 0x123c244852880ff))) (q (q (w 0x2ae09c87ec8103 0x11dc022808308c6 0x9c403f819b0546 0x1fe0b684710cba) (w 0x7b40ee809d0151 0x9dc01d801702f2 0x1aac4288adf04e6 0x65c45a40a9833e)) (q (w 0x90c1588adf055e 0x142405487890ea2 0x17ec26481398446 0x1edc2f685dd0ad6) (w 0x1c23888d7069a 0x15542428b9900fe 0x17b4138818b02da 0x3940b1417f8f6e)))) (q (q (q (w 0x39609f888507f2 0x247c0b1c19f121d 0xa8c23b80e50952 0x1fc0b6827102fe) (w 0x88c054850881cb 0x4e20bfc4c90153 0x1554264817f0fc2 0x17ec138818b02da)) (q (w 0x1edc2f685dd0ad6 0x43209cc47111ae 0xec095873f02d2 0x1dfc3d4874105e6) (w 0x17d43558851158a 0x17b42ee819f1752 0x4fc238865d0f6e 0xa8c23b8223123e))) (q (q (w 0x11dc055816d04e2 0x4fc07281390546 0x9c4238865d00fe 0x4da01dc89502da) (w 0x17b409f80b70196 0x2a9c010407f8b42 0x2ae0b78b8a8043 0x1ee3eb807b0f51)) (q (w 0x3961a7868f0809 0x5b4024c0490809 0x122086c34f0076 0xe0c3034049869e) (w 0xec24280308257 0x1f5c10b837c8273 0x12a415681630746 0xc4015875d08ee))))))) (q (q (q (q (q (q (w 0x4e40b6803b09e2 0x1e245d4877e8057 0xec23b82a28077 0x9c40b684710cba) (w 0x43409c802b027e 0x58c1ba807a82c7 0x43409c802b027e 0x2204042402b912a)) (q (w 0xe41fd407b87c2 0x10c40c3820d04a6 0xac41578adf1706 0x24e42f680d30196) (w 0x90c3db842d027e 0x1c6439584630446 0x3fa042c7310e3e 0x834218410d825a))) (q (q (w 0x3c432483fb0596 0x2b7c0408177026e 0x168446b80b70196 0x1edc238842d0bda) (w 0x4ea096c243027e 0x4b40868137800e 0x4340158001010a 0x9e209cc101010b)) (q (w 0x11ea09dc0d3033a 0x42c09286c71706 0x4ec0f782530b5e 0xa5c22e8179039e) (w 0x14e405a82ad0c92 0x14ac0498529073a 0x17b42d088d70102 0x124426487b708e2)))) (q (q (q (w 0xc423b8243027e 0x42e09b8138816b 0x21401580010169 0x21ba042c10b0272) (w 0x2dc2498c1507d6 0x6fc13881f3074e 0xac04284810002 0x2c40c440b58f22)) (q (w 0x20ec2998681103e 0x12a429c83671436 0x2f9c2ae846f0efe 0x177c40c887f0b06) (w 0x2d42ff86030106 0x6fc3c6878513aa 0x120401882710002 0x57a058c02b010a))) (q (q (w 0x120401681f3074e 0x8641578240816b 0x291400787590ba2 0xc2c41e410b88c6) (w 0x42c3ed85d10eb6 0x1244138808308c6 0x6fc05a84810062 0x9c401580850002)) (q (w 0xc407f40018162 0x401580850902 0x17b40be4001912a 0x2222058c7b708da) (w 0x2c441e81950952 0x4003840d0902 0x1f7a042c0850056 0x404280b186ea))))) (q (q (q (q (w 0x1a3c1df4001912a 0x287c496827c810b 0x231c17340b58aa2 0x27543c640ff943e) (w 0x12a448680f28217 0x139c27b8a1f04fe 0x2144d9856b0cfe 0x496111850a810b)) (q (w 0x12a409284370859 0x15ac33f82711436 0x128c0de849a826f 0x90c0854139897e) (w 0x139c2b581370bf6 0x447784f70272 0x4de13880830056 0x137c1a08a4b10e9))) (q (q (w 0x6440c684f903f6 0x40158085026e 0x22f45434085915a 0x2d605a84f7173a) (w 0x14a429c8b9f0aed 0x3fc27b810b0486 0x17ec46b80b5156a 0xac000856b08e2)) (q (w 0x296c10140b588ee 0xe4429c827d0aee 0x42c121852b0a52 0x2d42fd88d709f2) (w 0x4015856b08e2 0x24c0fc40b588ee 0xac05a80830216 0x17ec13888ad010a)))) (q (q (q (w 0x44c23888d70ad6 0xfe42eb8934810b 0x36c1b388db17a2 0x12ec48c8ae310f6) (w 0x2160158001010a 0x4b447a409386ea 0x22540498785010a 0x840558992810b)) (q (w 0x37c41982e68043 0x1ff4000400b8016 0x604282710056 0x4fc00380210189) (w 0x2164ea87f28057 0x2b7a049c56b0bf6 0x9842f940ab833e 0x25ac1ed81310a56))) (q (q (w 0x17d425680d30196 0x1e2c3c680f9033e 0x1e1c3c484350986 0x19743db85dd04e2) (w 0x2d6000847111ae 0x17ec3f980a90fd5 0x1edc2f685dd0ad6 0x1fc32240c58002)) (q (w 0x2ac455826f01e2 0x20406281d71166 0x66c09f80b50486 0x1edc2f685dd04e2) (w 0x71a055c47111ae 0x10ec3bf87830626 0x4fc3c588b90056 0x46a015c54b0c82)))))) (q (q (q (q (q (w 0x27ac02180cb099a 0x152c32083fb1156 0x4fc1cc8c4517da 0x9ba021c47111ae) (w 0x257438940b582f2 0x24c34a82b308c6 0x24e31d80010486 0x11aa015c0010056)) (q (w 0xabc15880cb032e 0xe601c88ab12d6 0x3240eb88b30d2a 0x235c04085dd0c72) (w 0x17b4121813b08e2 0x88c09f80010f6e 0x1f3408f8042818b 0x10e09f847111ae))) (q (q (w 0x22cc34a803910cd 0x31421d804303ae 0x235c04085dd0446 0x17b4121813b08e2) (w 0xe609f80010f6e 0xb2c067807f0e61 0x22cc34a88ab01e2 0x90c04080390fe6)) (q (w 0x2ac24880b50056 0x11c446b87b70bba 0x264a015c0930002 0x140201cc143171a) (w 0x9c4399812904d2 0x1b2021c02b0002 0x192a036c7850446 0x3ac156875d09ce)))) (q (q (q (w 0x1b6036878c80ff 0x18ec00380430209 0xd52049c0010906 0x1af403183710996) (w 0x12c049406388a2 0x1edc2f6856b0d36 0x18ec09f854b0c66 0x2bac03186c08097)) (q (w 0x12c01080390efe 0x152c33f85dd0c46 0x1e2c223856b0f6e 0x1b431d878d0002) (w 0x1c5c159833a8043 0x12e23180f28073 0x172c2e381931721 0x1ba036c5bf0b82))) (q (q (w 0x12cc0a540938196 0x10045f3814908da 0x152c319856b0d36 0x54404c81f48157) (w 0x12cc17a84e9007a 0x64c1e3856509aa 0x61c32b86170d2e 0x1a6c05587d50b32)) (q (w 0x3bc335854b0c66 0x6740cb822310ce 0x1edc2ee81d712d6 0x17ec28482b1055e) (w 0x10044c240998ad6 0xffc22d816a8157 0x1a405587d500da 0xabc158809900c6))))) (q (q (q (q (w 0x219c0cb819d0566 0x2d4111896b0a12 0x19fc2fd813f0922 0x188c3db85dd0ad6) (w 0x75c077866b0a96 0x29543e940638c72 0x135401e844500e6 0x164432b85a50326)) (q (w 0x1fa415782b10b32 0x65c0ce85090ec2 0x88c4b5816910ce 0x75c03186c70fbe) (w 0x3bc2fd85dd0cd6 0x14010856b0f6e 0x18e401580350922 0x51a01ac0010096))) (q (q (w 0x22dc288839105d6 0x86431b82370472 0x168441e813f0596 0x24c216403d8f6e) (w 0x317a031c3ff0b22 0x1d7201ac04b006a 0x1fcc2b284e7011e 0x84077866b08c6)) (q (w 0xd402184770056 0x1fc391406d8002 0xb32039c7290e62 0x18dc0bd823903c2) (w 0x139c19c875d055a 0x17ec2d0866b0aca 0x15ac3db80ef036a 0x11dc036863903ae)))) (q (q (q (w 0xac00080350086 0x25ba010c8950042 0x352012c383004a 0x164402a85a90802) (w 0x3c52282b1042e 0x17b4139801d000a 0x84121842d0f6e 0xae2c58414803b)) (q (w 0x1401540358e52 0x14021c72911ea 0x1c9c373817080db 0x1cbc0eb806d0876) (w 0x1b600280010e3e 0x7c098811710b1 0x10d4452809d0476 0x9dc13987870f16))) (q (q (w 0x4353819f15be 0x17b400780210a06 0x864077866b0f6e 0x1c0203fca45043a) (w 0x23e39d878701fa 0x1c3437d809b0039 0xacc1578af31166 0x103c1078917011e)) (q (w 0x15402c84130812 0x44ae811d00fe 0x17ec2a5887f001e 0x843db85ed0ad6) (w 0x291410e8219042e 0x10040a98082803b 0x40108271082a 0x9603e802480ab)))))))) (q (q (q (q (q (q (q (w 0x97c552806f11e1 0x23c102809d02f6 0xe4413b82730916 0x20b40cf8581122e) (w 0x120c3538055015a 0x190400784710002 0x17b42ee854b10fe 0x291410e82190f6e)) (q (w 0x1054207840907f2 0x257408e88eb0106 0x9c4010856b0bf6 0x22b4483401d803a) (w 0x245c273808f0566 0x103c00e820f08e6 0x257408e84150812 0x85c10c821d055a))) (q (q (w 0x3c43f85fb0cd6 0x152c2b580ef148a 0xe200ec0210002 0x17ec3ef879112ba) (w 0x1b0200ec01d0ad6 0x5a42fa803b0256 0x4b43c28789086a 0xe6000813f0042)) (q (w 0x934098821908bd 0x9dc130809d01a6 0x67c23684b104e6 0x1e143c485df17ce) (w 0x15ac34d873b0f0e 0x50201dc7b70bda 0x88401283d30d9a 0x1c0a18939042e)))) (q (q (q (w 0x1dac0ff4025827e 0x9c401282cb0696 0xec0eb87b70bba 0x1b4238865d0072) (w 0x18e4003813f0042 0x1eb2012c001003a 0x50c0a48141007a 0x24e42b5869b027e)) (q (w 0x1f5a02ac69502f6 0x15420087d50282 0x15631c813f0286 0x64034819700c5) (w 0x1d443f087ad0033 0xabc3b5886708be 0x4fc02a82cb0562 0x18e40eb87b70bba))) (q (q (w 0x197401c803b004a 0x140c2a584710c66 0x4fc003806d0042 0x96000801d0c72) (w 0x51a01cc8b90039 0x22dc2888391060e 0x15ac34d840117ce 0x170c203816a8077)) (q (w 0x1f543d48187007a 0x5ec11b82390076 0x1a541108219043a 0xee31c813f1272) (w 0x12a434982af078d 0x85c28b860b1272 0x6d404884e70326 0xd84187834509a6))))) (q (q (q (q (w 0x15ac34d838300fa 0x228a02ac0ef0cd6 0x5ec07d803d115a 0x24e434a868b0076) (w 0x124431c813f0a06 0x1c3437d80188077 0xacc157886708be 0x57401d82cb0562)) (q (w 0x4b44ae866900aa 0x94248803903ae 0x50c03680051232 0x152c3198639027e) (w 0x7401087b70bba 0x225400e80b10002 0x7622789928033 0xae2012c8bd00b5))) (q (q (w 0xfe445340398476 0x149420e403b80b6 0x4a413382690692 0x87401c403d8e66) (w 0x3c131827303e2 0x214201cc7b70bda 0x239202ac1d10432 0x3c1318039056a)) (q (w 0x15540108503086a 0x19740cf87870e76 0x1edc2ee805508e2 0x43c587890032) (w 0x151445e83ce80ab 0x4138848300aa 0x287c1c240558032 0x69427d82ed037a)))) (q (q (q (w 0x12ec25181bb161e 0x175c045826280b3 0xde01b809480c7 0x121c44283f900c5) (w 0x1e1402a84bb00b2 0x64010800104e2 0x10bc22287ca80ab 0xabc1038aaf07f6)) (q (w 0x5dc0cf819d0e1e 0x2b7c359800f04c6 0x1edc2f6856b0bf6 0x11c446b82430102) (w 0x9c4241803d00aa 0x47201ec0190002 0x22141fc806312ba 0xf425d8059090e))) (q (q (w 0x4138856b0bf6 0xf644a80190042 0xf409f85371172 0x8fc096801c80ab) (w 0x220a00ec03d00aa 0xf3c1e482670146 0x151429887330252 0x41388483003a)) (q (w 0x601e80070032 0x425d801d0289 0x1012000c0210032 0x1acc37f4007847a) (w 0x764b086d88033 0x5d2010c23f0a25 0x8201ec001119a 0xf40868021858e)))))) (q (q (q (q (q (w 0x19c40b286b8807b 0x1439a86db08c2 0x56c36d40558ad6 0x1c7c1bf80550df2) (w 0x10c002856b0bf6 0xc92021c005007a 0x1dec54c865106ce 0x113c00c40558ad6)) (q (w 0x1d9401e80550ede 0xb1c000856b0bf6 0x8446640198086 0x7e200cc0010032) (w 0xa4c0174021903a 0x27ac04b82af0562 0x1c9c30982231062 0xd3401087310e5a))) (q (q (w 0x20dc45d8689061e 0x6040198c2901de 0x6416480130d1e 0x8631d84851732) (w 0xb6443688bd0461 0x63c01084630fb6 0x2042010c0190592 0x2f41908b711216)) (q (w 0x304613402f877e 0x1cc43e785630de6 0xbc019863b08c6 0x641648013115a) (w 0x60c3fc403d8042 0x7ec190832b077e 0xeec4cf87f50016 0x4c010803d0902)))) (q (q (q (w 0x2e44a80190592 0x64005808711ea 0x1fb407b87f28017 0x177405a84630fca) (w 0x155407787b70cd6 0x8631d800b0032 0x118c60183e90af5 0x18ec2418733046e)) (q (w 0x840058019115a 0x4243e740218112 0x44c45684630fca 0x1edc2ee80b50c76) (w 0x38445683e8807b 0xf431d84630fe6 0x43db85dd016a 0x702010c00b0042))) (q (q (w 0x173c3d9849f144a 0x22b4298851f04f6 0x860108088807b 0x2f643698a0505b1) (w 0x1e343f988ad0f9e 0x118c010800b0032 0x21c47a800b8112 0x394005c00b0032)) (q (w 0x2a010c019090a 0xee1a780190076 0x10e1fc84150fb1 0xd3c00c80250015) (w 0x1d3407b87d6804b 0x19ac02180250faa 0x84281855501de 0xd3c00c800b00b6))))) (q (q (q (q (w 0xd3c00340218076 0xd3c329805a800f 0x6401080258976 0x12400540218016) (w 0x12d40e0403b8032 0x120c29886eb01d2 0xd3c02d88ad0076 0x2c00c82c90026)) (q (w 0x100c34f40138042 0x16c51c803c8077 0xec16483c3069e 0x8400c800b0026) (w 0x21c47a800b912a 0x8a005c0190016 0x4e005800108c6 0x641a788bf020d))) (q (q (w 0x2c16380130002 0x2e000800b125e 0x4e23280710039 0x12a00cc8f50095) (w 0x23341638019047e 0x1ca200cc0010096 0x113c01a401d882a 0x244c37c4021800a)) (q (w 0xd7c002871f0042 0x460058010800b 0x8620d81610031 0x43b2808d0ed1) (w 0x113c2f740238016 0x16ec011802100e2 0x4400582750a96 0x86008843b000a)))) (q (q (q (w 0x16ec0058aa702b1 0x2a9c00940238a96 0x134011854b0b76 0x44005854b0b76) (w 0x1cba008c0210066 0x64281803101ee 0x1cac38c871f0aaa 0x1214077866b0e5a)) (q (w 0x14008800b006e 0x22b428240138032 0x2a5c4ae822b12a2 0x6400580b30322) (w 0x116435c871f000a 0x22ec019872d0e46 0x4c1cd862101de 0x4457c800b0022))) (q (q (w 0x2cc54b82008017 0x44002800b0032 0x221451282008017 0x23d2008c4bb0166) (w 0x2c0a1829b14d6 0x1b7a002c019000a 0x17ec4ae86ff02b6 0xb1c00087650ad6)) (q (w 0x161468001800a 0x2005c2510001 0x174c00040138576 0x8615580008033) (w 0x2011c2c30001 0xa940004031858a 0xd615480008067 0x201dc29f0001))))))) (q (q (q (q (q (q (w 0x954000403d8542 0x1262a480008087 0x2025caf70001 0x1eec000404d8232) (w 0x18e3ee800080ab 0x2034c1e30001 0x2b5c000406d857a 0x1f62fe800080df)) (q (w 0x922000c0270001 0x1401f4027800a 0x1fe00284fe807f 0x14aa002c0050071) (w 0x31c04e809f0e86 0x2fc08187688073 0x21e52287348103 0x16ec09980170b3d))) (q (q (w 0xedc136408b8a96 0x23e27687d2811b 0x221c13989e30859 0x3d4044409188e2) (w 0x1cc45018b368127 0x109c01f8132812f 0x53c05486ee807f 0x2a43964099919a)) (q (w 0x17ec44e88870132 0x23342b5839b08e2 0x2ffc11f88068133 0x2760ab814f0dde) (w 0x27439687ff0e69 0x20e444380970132 0x4fc466839b08e2 0x8dc01040938126)))) (q (q (q (w 0x60459b8082812f 0x221c01f86430d1e 0x12142a584710b76 0x1ddc39887590126) (w 0x13242318a030fda 0x33415a81308127 0x112c007821d0072 0x1a240a6800504c6)) (q (w 0x24c3f980ef043e 0x1cc43bb87ed1406 0x1623187590fca 0xf43bc409386be) (w 0x24c242890309e2 0x27658e84268133 0x2ccc0cf8a450416 0x9cc12283ee813f))) (q (q (w 0x1d543f18aaf0147 0x5341b287408153 0x6d4174848b061e 0x2a423c821f08a6) (w 0x176c428805d00e2 0x221c44f839b113a 0x122c09840a988e2 0xe4066821d08a6)) (q (w 0x16ec21386ab007e 0x221c44f88d70a96 0x98a01fc17908e2 0xfe01f80ab8412) (w 0xfbc10a40a98152 0x91455780cd0262 0x9cc52281b104ee 0x1f843f887eb165e))))) (q (q (q (q (w 0x27c44f80a90ea2 0x221c1cd889d1232 0x15c3bc409f88e2 0x15ac2fd885909ce) (w 0x2c61038814815b 0x14f42f080270a51 0xe400f81310006 0x15ac2fd8209084e)) (q (w 0x76439b847111ae 0x1264258849d0eea 0x1d0c3db87710162 0x20543b9839b1072) (w 0x1dcc3bd8775015a 0x25a013c7b7013e 0x2b413982ad039a 0x1c74397800f033e))) (q (q (w 0x11c444380270e5a 0x962013c0930132 0x2ebc3d7409781ca 0x1aea04cc6d1160a) (w 0x5342738741072a 0x2ffc10f88590916 0x1c402f82170132 0xfc0cf85db10a2)) (q (w 0xe6c41c889d033e 0x1eb419686ee807f 0x2cbc24686cf175e 0xfe3db8919007e) (w 0x68419c83bd0c61 0x227410a8859036a 0xbc4088405f8736 0x17c103821f0972)))) (q (q (q (w 0x26c03a821d0432 0x1304234807104c6 0x22fc3a18775020e 0x140c01f87370ee6) (w 0xfe1cd88390aaa 0x25c01f8919140d 0x24c24280270aaa 0x1a8c02b8020804f)) (q (w 0xff413b403f960e 0x1d0444f8a45154a 0x1c423888870f56 0x3441bb405780ca) (w 0x3b4013813f119a 0x36409f405f804e 0x1cb42388887119a 0xf9a013c02700be))) (q (q (w 0x1fb202fc0b50fd2 0x67c22f409393aa 0xe6c44e8210812f 0x9c278804a8133) (w 0x4c210409b800a 0x26e00280270136 0x2abc04e820b0145 0x221c013825d04c6)) (q (w 0x1cb43f0875108e2 0x8411b8272813b 0x11c44438097039a 0x4c2009c013033e) (w 0x9dc0a68245003e 0x1cac397821f04e6 0x4c10e80a90e32 0x9c12e809d033e)))))) (q (q (q (q (q (w 0x4e04d8471110e 0x7640e880390331 0x227404c8213084e 0x25e23888d70736) (w 0xba426a80b1043d 0xe0c1b08363061e 0x25c02e8853129a 0xe6c48287b704ba)) (q (w 0x1d0c38e87730ee2 0x7c24e40978eea 0xe403a82530332 0x152c2dd84270266) (w 0x11c446b839b1072 0x8240a6849c8073 0x86455780390416 0x1c743a18775012e))) (q (q (w 0x4c39b87710ee6 0x1404d839b1072 0x16480802704ba 0x4e24280351205) (w 0x9e242868f0301 0x20a4111806700bd 0x9c193800f113e 0x17ec0458093033e)) (q (w 0x221c1cd889d0ad6 0x34404180c708e2 0x1407880130b3e 0x13042cf80bf0dca) (w 0x1cc2013c00501e2 0x15ac2fd89d507c2 0x4c0ba4027804e 0x87a009c027000a)))) (q (q (q (w 0x67c0544027829a 0x3c42cf80bf0dde 0x67c0558026806b 0x91400f82528073) (w 0x84c557827304ee 0x17b42ee889f0072 0x87c01381d90f6e 0x1c64395872f033e)) (q (w 0x4c00280350e5a 0xd844568332803f 0x16c1c180470dfa 0x1afc45f84630eee) (w 0x174260876904b6 0x213c00280f10266 0x7c38e80130f6e 0x8d44ea87b0800b))) (q (q (w 0x167c23f80b70106 0x15ac2fd807100ba 0x30ca009c7b7109e 0xba4212401f817a) (w 0xc3c19c83650632 0x3bc33581b509a2 0x19fc28683f2804f 0x8ec21640358ad6)) (q (w 0x7bc30c8027063e 0x1c4035806500ba 0x9e0cb820d025e 0x13ac01380a10859) (w 0x1dc105820d006a 0x4bc3db85dd016a 0x2efc00d80d6804f 0x9c45687cf0037))))) (q (q (q (q (w 0x121c248801f0106 0x177405a807100ba 0x14009812f0f6e 0x15ac2fd8115010a) (w 0x167c23f83288027 0x291200fc7b7109e 0x1c43da80570416 0x4bc21182d2804f)) (q (w 0x4c02c8027003e 0x15ac3db85fb0bda 0x4e02e8487000a 0x1bca013c0291255) (w 0x2fc2b585fb13aa 0x97401f4029884e 0x13442698041063e 0x12f4156847309ce))) (q (q (w 0x65410384a3059e 0x86410b80f11232 0x59c0524035843a 0xb843d586750c52) (w 0xc18f848f05be 0x227c0ec813107fa 0x86410e8035042a 0x121c014850304c6)) (q (w 0x235c2f6856b0bf6 0x31c077866b08e2 0x4cc2ee8123019a 0x109c06887b7109e) (w 0xc01382348007 0x2fc06880830de2 0x4c2438427016e 0x4e0448003800a)))) (q (q (q (w 0x81c26988ad024d 0x85c23984e70e5e 0x4c406186da804f 0x9c10a8273048a) (w 0x1cac4ae86f9056a 0x19ac3db85ed0bba 0xab410e872f01de 0x121c02c8087001e)) (q (w 0xd600980050006 0x17b401a802704ed 0xab4077866b0f6e 0x121c02c8087001e) (w 0x9e00980050006 0x111c392856f0e51 0x1c8c1c18b631256 0x1ae425782e7004e))) (q (q (w 0x21c4b882ad042e 0x246402c8a07001e 0x17ec24380050026 0x4e001856b0c8e) (w 0x2abc122810f09a5 0x227c13984e7002e 0x82c104847304ee 0x3c04382ad042e)) (q (w 0x1c64243800500b2 0x19ac3db85ed0e56 0x4c001872f01de 0x13d2001c0030112) (w 0xfd417488ad1546 0x109c05b88bf10d6 0x4c47187688027 0x142a584270c46))))))))) (q (q (q (q (q (q (w 0xc3ba871d117e 0x22542b7876e8027 0x191c24380590ef6 0x214c1d680830ad6) (w 0xc45f80050026 0x404001c00302ea 0x2e200bc0890027 0x10aa013c4410f1e)) (q (w 0xa400b403587be 0xe3404140298026 0xa423186428073 0x110427140138026) (w 0xa605e83bf005e 0xd3c248801b003d 0x118c3e7875901a2 0x1c01c805d115a))) (q (q (w 0x1400180290106 0x5a009c013002e 0xc080801301ea 0x138418781548027) (w 0x12c5fd86bf0ede 0x2bd4028804f145e 0x1da4231877709e2 0x4c38e88bf0006)) (q (w 0x16c0ba4017800a 0x4c45f8017069e 0x18424f8a56802f 0xfd401382e91462) (w 0x11a200dc469016e 0x1da40ba801b10d6 0x14001871d117e 0x22bc16e401b8026)))) (q (q (q (w 0x225404187370ede 0xd3c1d688ad0eda 0x4c45f80170036 0x1424880030992) (w 0xcac03440038046 0x4e47a8002800b 0x4a00bc4db0041 0xe0188003047e)) (q (w 0x82009cb0904ed 0x2c02a84d7015e 0x1994036828b0aee 0x2eac15185450b9e) (w 0xc01187fd008a 0x23400b400b912a 0x1340718ad100fa 0xc1d8866f0d1a))) (q (q (w 0x7cc03e80e2802f 0xc04a401b8902 0xb5a00bc017003f 0x2c00b8021805a) (w 0x7a00bc00311ea 0x6c053891d0762 0xc01080170006 0x4d200bc8f50016)) (q (w 0x18d4427818510a6 0x6b40ca82e907ba 0xc24081bf0602 0x280c09e401f8106) (w 0x160c39886430eee 0x8647a83930386 0x1a6c461855f0f69 0xf7431a862d109e))))) (q (q (q (q (w 0x22241f184a905d2 0x18c03780090352 0x8424081bf003e 0x5c04181cb081a) (w 0x2647a800b0006 0x6a00bc00300a5 0x5e0018017005a 0x1c42d985fb0069)) (q (w 0x16ac3d4401b9186 0x103400e801b0dca 0x2400b80830396 0x4a004c00b11ea) (w 0x10ac2f2885300e2 0x2e4ea82230bf6 0x160a004c8950011 0x2200bc7290b16))) (q (q (w 0x2fc1bb40098046 0x6e37287690f5a 0x7600184630001 0x3c405b868d0391) (w 0xc00e84c108d2 0x1ec401b81de803f 0xc00f87a908c6 0x862a28bac803f)) (q (w 0x72c234833f0ed1 0x7e47a801f0106 0x2e0058b2b0e89 0x176c048825f0261) (w 0x1bc458181b1001e 0x2fc06686ed0dde 0x448c8469018e 0x7c24180630016)))) (q (q (q (w 0x23d403880030012 0x1db404084268013 0x2436f876f115a 0x7c00d88f500e2) (w 0x2e0e584688013 0x17ac2f280650029 0x2c242a68013027a 0x1eac3a086e50ed2)) (q (w 0x2404181cb0016 0xaa004c8f5003e 0x2005c0030022 0xc0058073002e) (w 0x24394872311ea 0x24410c807e8017 0x2ec22b800f0436 0x2c396819f00ee))) (q (q (w 0x1cac38c88f50006 0x2436d871d0e52 0x24644758a068017 0x2c04184630e62) (w 0x225447a80090e52 0x1602004c0310046 0x12843eb87df100e 0x112a005c0030ede)) (q (w 0xcf2007c463086e 0xe0451283e514ca 0x22b401182db076a 0xbfc2f440118006) (w 0x8c008851f0076 0x2df406e40118006 0x2dc422a40138aba 0x4c29c8941007a)))))) (q (q (q (q (w 0xa1401188ad011e 0xc000895d0006 0x28940b940138022 0x14bc6218ae901c6) (w 0x5600180430046 0x16c411486a50249 0x1426f801909ce 0x4c01980150d32)) (q (w 0x2c40c85fb0b66 0x180446782db0bfe 0x88c011801105a6 0x2e00480030002) (w 0x8440e68b7105cd 0x46090807900ba 0xea414284170bd1 0x27542fd88250022))) (q (q (w 0x8c000800b0446 0x2ee2000c0030012 0x2e0018481079a 0x1372007c00f0105) (w 0x1bc00c86a305fa 0x12040058063000a 0x8c00740058006 0x60008009000a)) (q (w 0x343ae803d16e5 0xa12005c00309e2 0x312c25a84210076 0x2e00280030016) (w 0x85c3bd8b33045d 0x362788b931386 0x13c4394807b0e69 0xe0c2d586ca801f)))) (q (q (q (w 0xe0c4e1400d801a 0x1e0400686f70d6a 0x20c278840d001e 0x2c00388950396) (w 0x2401180050002 0x27bc456875e8003 0xeb451283c30002 0x1644a8009003a)) (q (w 0x14c451e83e50381 0x1a6425a834f00b6 0x1424181530006 0x40048003003a) (w 0x5d419f8088800b 0x1e01180050106 0x1dba005c009004a 0x8c19f86df0b56))) (q (q (w 0x34073871c801b 0x14005800d8106 0x29b2005c8950046 0x1bac010828b096a) (w 0x8c02d88950092 0x140018009069e 0x40058483000e 0x4002800c8003)) (q (w 0xc41af88950046 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h76 h95 h96 h97 h100 h110 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1115 82),Z2229,Z3617⟩,⟨Z344,(R u95 Z1373 95),Z2525,Z3827⟩,⟨Z632,(R (R Z1794 u97 97) u100 100),(R Z2802 u114 114),Z3945⟩,⟨(R u82 (R u65 Z862 65) 82),Z2046,(R u63 (R u32 Z3271 32) 63),Z4054⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u23 Z1190 23) 32),(R (R Z2275 u76 76) u100 100),Z3684⟩,⟨(R u1 Z423 1),(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨Z668,Z1881,Z2912,Z3967⟩,⟨(R u23 Z936 23),Z2086,Z3339,Z4097⟩⟩,⟨⟨(R u1 Z212 1),Z1247,(R u126 (R u110 Z2363 110) 126),Z3739⟩,⟨Z519,(R Z1547 u96 96),Z2691,Z3902⟩,⟨(R Z772 u111 111),(R u110 (R u98 Z1936 98) 110),(R Z2990 u62 62),Z3993⟩,⟨(R u82 Z1007 82),Z2117,Z3471,Z4120⟩⟩,⟨⟨Z309,(R u18 Z1297 18),(R u63 Z2396 63),Z3791⟩,⟨Z558,(R u34 Z1726 34),(R (R Z2750 u119 119) u125 125),(R Z3924 u76 76)⟩,⟨Z792,(R (R Z2008 u111 111) u119 119),Z3111,Z4013⟩,⟨Z1059,(R Z2195 u59 59),Z3559,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u23 Z1132 23),Z2235,Z3632⟩,⟨(R Z351 u87 87),Z1429,(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z638,(R u34 Z1810 34),(R Z2880 u55 55),Z3951⟩,⟨(R u82 Z901 82),Z2053,Z3317,Z4059⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1202 32),(R (R Z2299 u46 46) u61 61),Z3703⟩,⟨(R u65 Z446 65),(R u95 Z1487 95),Z2647,Z3881⟩,⟨(R Z695 u46 46),Z1893,(R (R Z2934 u59 59) u61 61),Z3972⟩,⟨Z953,Z2093,Z3422,Z4105⟩⟩,⟨⟨(R u65 Z232 65),Z1256,(R u110 Z2368 110),Z3760⟩,⟨Z525,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2700,Z3908⟩,⟨(R u32 Z780 32),(R u110 (R u98 Z1948 98) 110),Z2995,Z3997⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3491,Z4125⟩⟩,⟨⟨(R u23 Z316 23),(R u82 Z1319 82),(R u63 Z2402 63),Z3801⟩,⟨(R Z562 u76 76),Z1746,Z2756,(R Z3930 u76 76)⟩,⟨(R u32 Z797 32),Z2013,(R (R Z3119 u123 123) u128 128),Z4038⟩,⟨(R Z1072 u87 87),Z2205,Z3577,Z4149⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u23 Z1153 23) u31 31) u55 55),Z2241,Z3641⟩,⟨Z403,Z1453,Z2594,Z3841⟩,⟨Z648,Z1854,Z2897,Z3956⟩,⟨(R u82 Z910 82),Z2064,Z3323,Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1230 u87 87) u96 96),(R u110 Z2309 110),Z3721⟩,⟨(R u65 Z452 65),(R u32 Z1502 32),Z2656,Z3885⟩,⟨(R Z747 u31 31),(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),Z3977⟩,⟨Z970,Z2102,Z3452,Z4110⟩⟩,⟨⟨(R u65 Z239 65),Z1268,(R u126 (R u110 Z2374 110) 126),Z3765⟩,⟨Z531,(R u32 (R Z1630 u31 31) 32),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨Z784,Z1962,(R u126 Z3004 126),Z4005⟩,⟨(R u23 Z1027 23),(R u98 Z2157 98),Z3500,Z4130⟩⟩,⟨⟨(R u23 Z320 23),Z1341,(R Z2459 u46 46),Z3808⟩,⟨Z618,Z1765,(R u126 Z2781 126),(R Z3935 u76 76)⟩,⟨Z818,Z2021,(R u126 (R u110 Z3220 110) 126),Z4042⟩,⟨(R u18 Z1087 18),(R (R Z2219 u111 111) u123 123),Z3591,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 (R u23 Z1184 23) 32),Z2252,Z3665⟩,⟨(R u1 Z411 1),(R (R Z1470 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z664,Z1874,(R (R Z2907 u119 119) u128 128),Z3961⟩,⟨(R u23 Z924 23),Z2076,Z3328,Z4085⟩⟩,⟨⟨(R u1 Z205 1),Z1236,(R u110 Z2357 110),Z3733⟩,⟨Z513,(R Z1525 u62 62),Z2673,Z3897⟩,⟨(R u95 Z756 95),(R u34 Z1911 34),Z2965,Z3984⟩,⟨(R Z995 u28 28),(R Z2111 u97 97),Z3464,Z4115⟩⟩,⟨⟨Z288,Z1285,(R u63 Z2388 63),Z3784⟩,⟨Z551,(R u34 (R u1 Z1668 1) 34),Z2736,(R Z3918 u76 76)⟩,⟨Z788,(R Z1984 u55 55),(R Z3092 u59 59),Z4009⟩,⟨(R u23 Z1039 23),Z2179,Z3539,Z4136⟩⟩,⟨⟨Z331,(R (R Z1367 u31 31) u59 59),Z2499,Z3816⟩,⟨Z625,Z1789,(R u126 Z2788 126),Z3940⟩,⟨(R u18 (R u1 Z836 1) 18),Z2039,(R u63 Z3235 63),Z4047⟩,⟨(R u82 Z1107 82),Z2223,Z3613,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1120 82),Z2230,Z3618⟩,⟨(R Z347 u87 87),(R u95 Z1379 95),(R (R Z2537 u97 97) u114 114),Z3829⟩,⟨Z633,(R (R Z1795 u97 97) u100 100),Z2859,Z3947⟩,⟨(R u82 (R u65 Z864 65) 82),Z2047,(R u63 Z3272 63),Z4055⟩⟩,⟨⟨(R u65 Z115 65),(R u32 (R u23 Z1191 23) 32),Z2276,Z3686⟩,⟨(R u1 Z424 1),Z1478,(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨Z669,Z1882,Z2922,Z3969⟩,⟨Z937,Z2088,Z3341,Z4099⟩⟩,⟨⟨(R u1 Z213 1),Z1248,(R u110 Z2364 110),Z3741⟩,⟨Z520,(R u127 (R u95 Z1592 95) 127),(R (R Z2696 u100 100) u114 114),Z3904⟩,⟨Z777,(R u98 Z1937 98),(R Z2991 u62 62),Z3994⟩,⟨(R u82 Z1008 82),(R u34 Z2119 34),Z3473,Z4121⟩⟩,⟨⟨(R u23 Z310 23),(R u18 Z1305 18),(R u63 Z2398 63),Z3793⟩,⟨(R Z559 u76 76),(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125),(R Z3926 u76 76)⟩,⟨(R u32 Z793 32),(R (R Z2009 u111 111) u119 119),Z3112,Z4014⟩,⟨Z1069,(R Z2196 u59 59),Z3560,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u23 Z1135 23),Z2236,Z3633⟩,⟨Z400,(R (R Z1441 u76 76) u96 96),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z640,(R u34 Z1811 34),(R Z2881 u55 55),Z3952⟩,⟨(R u82 Z902 82),Z2057,Z3318,Z4060⟩⟩,⟨⟨(R u65 Z127 65),Z1224,(R (R Z2300 u46 46) u61 61),Z3706⟩,⟨(R u65 Z447 65),(R Z1498 u125 125),Z2652,Z3882⟩,⟨Z724,Z1894,(R (R Z2938 u59 59) u61 61),Z3973⟩,⟨Z963,Z2094,Z3428,Z4106⟩⟩,⟨⟨(R u65 Z233 65),Z1259,(R u126 (R u110 Z2369 110) 126),Z3762⟩,⟨Z528,(R u32 Z1620 32),Z2710,Z3909⟩,⟨Z781,(R u110 (R u98 Z1949 98) 110),(R u126 Z2997 126),Z3998⟩,⟨(R u82 Z1012 82),(R u110 (R u98 Z2148 98) 110),Z3493,Z4127⟩⟩,⟨⟨(R u23 Z317 23),(R u82 Z1323 82),Z2435,Z3803⟩,⟨(R Z563 u76 76),Z1751,Z2757,(R Z3931 u76 76)⟩,⟨Z799,Z2016,(R (R Z3120 u123 123) u128 128),Z4039⟩,⟨(R u18 Z1077 18),Z2211,Z3578,Z4153⟩⟩⟩,⟨⟨⟨Z88,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2242,Z3642⟩,⟨Z404,Z1455,Z2598,Z3847⟩,⟨Z651,Z1866,Z2898,Z3957⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2065,Z3324,Z4079⟩⟩,⟨⟨Z158,(R (R Z1232 u87 87) u96 96),Z2320,Z3722⟩,⟨Z460,(R u32 Z1503 32),Z2664,Z3886⟩,⟨(R Z748 u31 31),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z3978⟩,⟨(R u18 Z971 18),Z2103,Z3460,Z4111⟩⟩,⟨⟨Z244,Z1277,(R u126 (R u110 Z2375 110) 126),Z3771⟩,⟨Z532,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨(R u32 Z785 32),(R Z1979 u55 55),(R Z3015 u114 114),Z4006⟩,⟨Z1032,(R u110 (R u98 Z2160 98) 110),Z3512,Z4131⟩⟩,⟨⟨Z322,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2460,Z3809⟩,⟨Z620,Z1766,Z2782,(R Z3936 u76 76)⟩,⟨(R (R Z824 u76 76) u96 96),Z2025,(R u126 (R u110 Z3222 110) 126),Z4044⟩,⟨(R u18 Z1089 18),(R Z2220 u123 123),Z3595,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u23 Z1186 23),Z2255,Z3668⟩,⟨(R u1 Z417 1),(R (R Z1471 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z665,Z1875,(R (R Z2909 u119 119) u128 128),Z3962⟩,⟨Z926,Z2077,Z3333,Z4091⟩⟩,⟨⟨(R u1 Z206 1),Z1239,(R u126 (R u110 Z2358 110) 126),Z3735⟩,⟨Z515,(R u126 Z1533 126),Z2678,Z3898⟩,⟨(R u95 Z758 95),(R u34 Z1917 34),Z2968,Z3985⟩,⟨(R u82 Z997 82),(R Z2112 u97 97),Z3465,Z4116⟩⟩,⟨⟨(R Z298 u66 66),Z1286,(R u63 Z2390 63),Z3786⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),Z2745,(R Z3919 u76 76)⟩,⟨(R u32 Z789 32),Z1985,(R (R Z3093 u28 28) u59 59),Z4010⟩,⟨Z1043,Z2185,Z3540,Z4137⟩⟩,⟨⟨Z333,(R u95 Z1368 95),Z2511,Z3817⟩,⟨Z628,Z1790,(R u126 Z2793 126),Z3941⟩,⟨(R u18 (R u1 Z838 1) 18),Z2040,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4048⟩,⟨(R u82 Z1109 82),Z2224,Z3614,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),Z2231,Z3619⟩,⟨(R Z349 u87 87),(R Z1391 u123 123),(R (R Z2538 u97 97) u114 114),Z3830⟩,⟨Z634,(R (R Z1796 u97 97) u100 100),Z2872,Z3949⟩,⟨(R u82 (R u65 Z866 65) 82),Z2051,(R u63 (R u32 Z3273 32) 63),Z4056⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1197 32),Z2294,Z3688⟩,⟨(R u1 Z426 1),(R u95 Z1484 95),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨Z671,Z1886,Z2932,Z3970⟩,⟨Z941,Z2089,Z3382,Z4103⟩⟩,⟨⟨(R u65 Z227 65),Z1251,(R u126 (R u110 Z2365 110) 126),Z3756⟩,⟨Z522,(R u127 (R u95 Z1595 95) 127),(R (R Z2697 u100 100) u114 114),Z3906⟩,⟨Z778,(R u98 Z1938 98),(R u126 Z2992 126),Z3995⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3488,Z4122⟩⟩,⟨⟨(R u23 Z314 23),(R u18 Z1306 18),(R u63 Z2399 63),Z3794⟩,⟨(R Z560 u76 76),(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),(R Z3928 u76 76)⟩,⟨(R u32 Z794 32),(R (R Z2010 u111 111) u119 119),Z3117,Z4034⟩,⟨(R Z1070 u87 87),Z2198,Z3572,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u23 Z1141 23),Z2239,Z3635⟩,⟨Z401,Z1447,(R u34 (R u18 Z2560 18) 34),Z3839⟩,⟨Z645,(R u34 Z1813 34),(R Z2883 u55 55),Z3953⟩,⟨(R u82 Z906 82),(R Z2058 u100 100),Z3319,Z4061⟩⟩,⟨⟨(R u65 Z128 65),Z1227,(R Z2302 u61 61),Z3716⟩,⟨(R u65 Z449 65),Z1500,Z2654,Z3883⟩,⟨Z726,Z1898,Z2946,Z3975⟩,⟨(R Z964 u87 87),Z2096,Z3437,Z4108⟩⟩,⟨⟨(R u65 Z237 65),Z1260,(R u110 Z2370 110),Z3763⟩,⟨Z529,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2719,Z3910⟩,⟨Z782,(R u98 Z1950 98),(R u126 Z2998 126),Z3999⟩,⟨Z1023,(R u98 Z2151 98),Z3495,Z4128⟩⟩,⟨⟨Z318,(R u82 Z1325 82),(R Z2456 u46 46),Z3805⟩,⟨(R Z588 u28 28),Z1752,(R Z2778 u62 62),(R Z3932 u76 76)⟩,⟨Z805,Z2019,(R (R Z3122 u123 123) u128 128),Z4040⟩,⟨(R u18 Z1081 18),(R (R Z2217 u111 111) u123 123),Z3579,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2247,Z3644⟩,⟨Z405,Z1464,Z2604,Z3848⟩,⟨Z659,Z1868,Z2904,Z3958⟩,⟨Z917,Z2070,Z3325,Z4081⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R (R Z1233 u87 87) u96 96),(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z472,(R u32 Z1512 32),Z2665,(R Z3895 u76 76)⟩,⟨(R Z749 u31 31),Z1905,(R (R Z2961 u123 123) u125 125),Z3979⟩,⟨(R u18 Z982 18),Z2106,Z3462,Z4112⟩⟩,⟨⟨Z275,Z1280,(R u110 Z2377 110),Z3773⟩,⟨Z534,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨Z786,(R Z1982 u55 55),Z3071,Z4007⟩,⟨(R u23 Z1037 23),Z2170,Z3524,Z4133⟩⟩,⟨⟨Z328,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2486 u111 111) u128 128),Z3810⟩,⟨Z621,Z1769,Z2783,(R Z3937 u76 76)⟩,⟨(R (R Z826 u76 76) u96 96),Z2028,(R u126 (R u110 Z3223 110) 126),Z4045⟩,⟨(R u18 Z1094 18),(R (R Z2221 u111 111) u123 123),Z3596,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 (R u23 Z1187 23) 32),Z2261,Z3670⟩,⟨(R u1 Z420 1),(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨Z666,Z1877,(R (R Z2910 u119 119) u128 128),Z3964⟩,⟨(R u23 Z934 23),Z2080,Z3335,Z4093⟩⟩,⟨⟨(R u1 Z207 1),Z1242,(R u126 (R u110 Z2361 110) 126),Z3737⟩,⟨Z517,(R u126 Z1535 126),Z2680,Z3899⟩,⟨(R u95 Z764 95),(R u34 Z1918 34),Z2969,Z3986⟩,⟨(R u82 Z998 82),(R Z2115 u97 97),Z3467,Z4118⟩⟩,⟨⟨Z300,Z1288,(R u63 Z2392 63),Z3787⟩,⟨Z556,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),(R Z3921 u76 76)⟩,⟨Z790,Z1997,(R (R Z3094 u28 28) u59 59),Z4011⟩,⟨Z1048,(R Z2191 u59 59),Z3543,Z4138⟩⟩,⟨⟨Z335,Z1370,Z2512,Z3823⟩,⟨Z630,Z1791,(R u126 Z2794 126),Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),Z2041,(R u63 Z3269 63),Z4051⟩,⟨(R u82 Z1113 82),Z2226,Z3615,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u23 Z1130 23),Z2233,Z3620⟩,⟨(R Z350 u87 87),Z1424,(R (R Z2539 u97 97) u114 114),Z3831⟩,⟨Z637,(R u34 Z1802 34),Z2878,Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),Z2052,(R u63 (R u32 Z3274 32) 63),Z4057⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1200 32),(R (R Z2297 u46 46) u61 61),Z3697⟩,⟨(R u65 Z443 65),(R u95 Z1485 95),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨(R Z694 u46 46),Z1892,(R (R Z2933 u59 59) u61 61),Z3971⟩,⟨Z952,Z2091,Z3384,Z4104⟩⟩,⟨⟨(R u65 Z231 65),Z1254,(R u126 (R u110 Z2367 110) 126),Z3758⟩,⟨Z524,(R u127 (R u95 Z1598 95) 127),(R (R Z2699 u100 100) u114 114),Z3907⟩,⟨Z779,(R u110 (R u98 Z1942 98) 110),Z2994,Z3996⟩,⟨(R u82 Z1010 82),(R u34 Z2131 34),Z3489,Z4124⟩⟩,⟨⟨Z315,(R u82 Z1316 82),(R u63 Z2401 63),Z3800⟩,⟨(R Z561 u76 76),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2753,(R Z3929 u76 76)⟩,⟨(R u32 Z796 32),Z2011,(R (R Z3118 u123 123) u128 128),Z4036⟩,⟨(R Z1071 u87 87),Z2200,Z3575,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u23 Z1151 23) u31 31) u55 55),Z2240,Z3639⟩,⟨Z402,Z1452,(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨Z646,Z1852,(R Z2884 u55 55),Z3955⟩,⟨(R u82 Z907 82),(R Z2059 u100 100),Z3321,Z4062⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1229 u87 87) u96 96),(R u110 Z2307 110),Z3719⟩,⟨(R u65 Z450 65),(R u32 Z1501 32),Z2655,Z3884⟩,⟨Z735,(R Z1899 u97 97),Z2958,Z3976⟩,⟨(R Z966 u87 87),Z2100,Z3445,Z4109⟩⟩,⟨⟨(R u65 Z238 65),Z1265,(R u126 (R u110 Z2371 110) 126),Z3764⟩,⟨Z530,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨(R u32 Z783 32),Z1958,(R u126 Z3003 126),Z4000⟩,⟨(R u23 Z1025 23),(R u110 (R u98 Z2154 98) 110),Z3496,Z4129⟩⟩,⟨⟨(R u23 Z319 23),(R u82 Z1329 82),(R Z2458 u46 46),Z3806⟩,⟨(R Z590 u28 28),Z1763,(R Z2779 u62 62),(R Z3934 u76 76)⟩,⟨Z807,Z2020,(R Z3123 u128 128),Z4041⟩,⟨(R u18 Z1083 18),(R Z2218 u111 111),Z3589,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,Z2250,Z3651⟩,⟨Z406,(R (R Z1469 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z663,Z1872,(R (R Z2906 u119 119) u128 128),Z3959⟩,⟨(R u23 Z922 23),Z2074,Z3327,Z4083⟩⟩,⟨⟨Z194,Z1235,(R u110 Z2356 110),Z3726⟩,⟨Z512,(R u32 Z1514 32),Z2670,Z3896⟩,⟨(R u95 Z753 95),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z3983⟩,⟨(R u18 Z983 18),Z2109,Z3463,Z4114⟩⟩,⟨⟨Z276,Z1282,(R u63 Z2385 63),Z3774⟩,⟨Z550,(R u34 (R u1 Z1666 1) 34),Z2733,Z3916⟩,⟨(R u32 Z787 32),(R Z1983 u55 55),Z3085,Z4008⟩,⟨(R u23 Z1038 23),Z2174,Z3536,Z4135⟩⟩,⟨⟨Z330,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2488,Z3813⟩,⟨Z622,Z1770,(R u126 Z2787 126),(R Z3938 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4046⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3602,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u23 Z1189 23),(R (R Z2271 u76 76) u100 100),Z3680⟩,⟨(R u1 Z421 1),(R u95 Z1474 95),Z2623,Z3861⟩,⟨Z667,Z1880,(R Z2911 u128 128),Z3965⟩,⟨(R u23 Z935 23),Z2083,Z3337,Z4095⟩⟩,⟨⟨(R u1 Z211 1),Z1245,(R u110 Z2362 110),Z3738⟩,⟨Z518,(R u126 Z1546 126),Z2682,Z3901⟩,⟨(R u95 Z767 95),(R u98 Z1932 98),Z2981,Z3991⟩,⟨(R u82 Z1000 82),(R Z2116 u97 97),Z3469,Z4119⟩⟩,⟨⟨(R u23 Z308 23),(R u18 Z1293 18),(R u63 Z2394 63),Z3789⟩,⟨Z557,(R u34 Z1724 34),(R (R Z2748 u119 119) u125 125),(R Z3923 u76 76)⟩,⟨(R u32 Z791 32),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u28 28) u59 59),Z4012⟩,⟨Z1058,(R Z2193 u59 59),Z3553,Z4139⟩⟩,⟨⟨Z341,(R u95 Z1372 95),Z2513,Z3826⟩,⟨Z631,Z1792,Z2795,Z3944⟩,⟨(R u82 (R u65 Z859 65) 82),Z2045,(R u63 Z3270 63),Z4053⟩,⟨(R u82 Z1114 82),Z2228,Z3616,(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
