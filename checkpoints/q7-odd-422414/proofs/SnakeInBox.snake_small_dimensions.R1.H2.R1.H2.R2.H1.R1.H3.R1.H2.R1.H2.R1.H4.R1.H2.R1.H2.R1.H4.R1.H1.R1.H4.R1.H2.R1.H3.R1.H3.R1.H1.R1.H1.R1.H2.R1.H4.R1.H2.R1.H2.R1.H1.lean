import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126453501706256) (lf 90119) (lf 90119)) (lf 56628003266567) (lf 58829174317131) (lf 15839592624)) (node (node (lf 43432789811215) (lf 14362632278) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 120410819158163) (lf 2072701)) (node (node (lf 1237015) (lf 136353267253326) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 9150562459341049888920) (lf 3309867)) (node (lf 120409073868939) (lf 139100906021021) (lf 1941733) (lf 3342691))) (node (node (node (lf 4765048839) (lf 10201374744) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 1053955576194228362) (lf 16309313747)) (node (node (lf 113810124972175) (lf 113261375242286) (lf 113810124972175) (lf 113810124972175)) (lf 792729753094504590) (lf 16443416787) (lf 1139544861982818492)) (node (node (lf 87421443301511) (lf 138553095848026) (lf 87421443301511) (lf 87421443301511)) (lf 100617327796375) (lf 120410617757850) (lf 3359035)) (node (lf 17044242358287) (lf 811075) (lf 1044962122311188646) (lf 3539307))) (node (node (node (lf 756688309946753158) (lf 10469810204) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831877675) (lf 1062970472097464460) (lf 134706483601589)) (node (node (lf 10035389090457605750796) (lf 15369420854) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11879702673) (lf 12617996333166656897094) (lf 3449251)) (node (node (lf 13745439023113) (lf 136355146301546) (lf 13745439023113) (lf 13745439023113)) (lf 32439015923739) (lf 139103053766813) (lf 3195205)) (node (lf 1302673) (lf 56630151012359) (lf 59930565173291) (lf 3408249))) (node (node (node (lf 11476885643) (lf 10604027934) (lf 11476885643) (lf 11476885643)) (lf 6862972516324592599178) (lf 113813011087502) (lf 1892567)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 48934106603545) (lf 3408159)) (node (lf 50029859659787) (lf 4094124085) (lf 1802456) (lf 3359063)) (node (lf 1384611) (lf 1646665) (lf 68726792478765) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 58829174300683) (lf 1990771)) (node (node (lf 43433863536651) (lf 15436374118) (lf 43433863536651) (lf 43433863536651)) (lf 1433647) (lf 981902380739747986) (lf 14020102025498824900668)) (node (node (lf 30238650343447) (lf 15369683030) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 50033349713947) (lf 3457327)) (node (lf 8043618172539877081226) (lf 1135011022429913244) (lf 57731273252903) (lf 3457383))) (node (node (node (lf 13355786375) (lf 133051108442136) (lf 13355786375) (lf 13355786375)) (lf 12416524455) (lf 6241755211) (lf 2007157)) (node (node (lf 113811198697611) (lf 15369355310) (lf 113811198697611) (lf 113811198697611)) (lf 96768768655502) (lf 14564368533) (lf 1056893)) (node (node (lf 118207768879239) (lf 15705350250) (lf 118207768879239) (lf 118207768879239)) (lf 101717107974297) (lf 68725718605901) (lf 3506491)) (node (lf 1288046537603203086) (lf 1679561) (lf 57731273269289) (lf 3342701))) (node (node (node (lf 1812062219) (lf 133051376877596) (lf 1812062219) (lf 1812062219)) (lf 58827831861259) (lf 52232238784583) (lf 9298276040563618513108)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 12617996332616565440534) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 138555109113976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414162721943142426) (lf 14832738461) (lf 3342661)) (node (lf 1253521) (lf 118211393167559) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 133051511095326) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 1728595) (lf 2039929)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 66526426767385) (lf 3522847)) (node (lf 120407194837147) (lf 68723570860085) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 1482921) (lf 7047094345) (lf 16980484331) (lf 86871082516496)))) (node (node (node (node (lf 89070240874630) (lf 10939990040) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 129206509478091) (lf 63228563054643)) (node (node (lf 43433863667727) (lf 16241680498) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899417126) (lf 1744981) (lf 139104664527037)) (node (node (lf 30238650327059) (lf 136353804124246) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 12765570287405265141786) (lf 3277107)) (node (lf 10478164998020038606860) (lf 175930450870320) (lf 1612345298024710182) (lf 3211625))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (lf 11879653513) (lf 5436448781) (lf 68727329415221)) (node (node (lf 113811198828687) (lf 136351119769646) (lf 113811198828687) (lf 113811198828687)) (lf 3288719401) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 118208171532423) (lf 16644874360) (lf 118208171532423) (lf 118208171532423)) (lf 136901614182553) (lf 14832853205) (lf 3375425)) (node (lf 10551960965571011592206) (lf 1876173) (lf 15638257865) (lf 3391859))) (node (node (node (lf 5033385995) (lf 10940039198) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 12322848423588720623630) (lf 9298276040562678857908)) (node (node (lf 3422740499) (lf 117660227125306) (lf 3422740499) (lf 3422740499)) (lf 63225475784723) (lf 119311441649815) (lf 3277077)) (node (lf 50029859676187) (lf 102816351084699) (lf 9298154428528259072156) (lf 3408207)) (node (lf 417827) (lf 127007083520135) (lf 130307900137643) (lf 3416479))) (node (node (node (lf 918828892453707914) (lf 11678277678) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094042157) (lf 63228026216531) (lf 1693423836756607080)) (node (node (lf 15944596496403) (lf 16912449603) (lf 15944596496403) (lf 15944596496403)) (lf 8929043885775664726162) (lf 16711885015) (lf 3260709)) (node (lf 120407060603019) (lf 4094009373) (lf 1089997568963535010) (lf 3440987)) (node (lf 1876149) (lf 15638012103) (lf 139104127639725) (lf 100065222246416)))) (node (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 129206509461643) (lf 1666395090623021106)) (node (node (lf 87420906365063) (lf 16912769148) (lf 87420906365063) (lf 87420906365063)) (lf 97318524510375) (lf 5704933397) (lf 139104597409980)) (node (node (lf 47832447049751) (lf 126458467762266) (lf 47832447049751) (lf 47832447049751)) (lf 170427993604118) (lf 120960977617098) (lf 3424567)) (node (lf 14832345243) (lf 175930450870320) (lf 128108608413863) (lf 3391851))) (node (node (node (lf 13745036271623) (lf 102265050841116) (lf 13745036271623) (lf 13745036271623)) (lf 1400875) (lf 15906480331) (lf 112434676557187076642734132)) (node (node (lf 26939175854093) (lf 113261912113206) (lf 26939175854093) (lf 26939175854093)) (lf 11215841098488869093392) (lf 52232775721031) (lf 3293443)) (node (node (lf 7896026202252887867526) (lf 133056342933606) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1116994424494424216) (lf 139103053766869) (lf 3506497)) (node (lf 87421510402190) (lf 47834058006599) (lf 16712016041) (lf 3277173))) (node (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (lf 102816082649227) (lf 13893189830) (lf 2039991)) (node (node (lf 5570453523) (lf 126456320278586) (lf 5570453523) (lf 5570453523)) (lf 63225878437907) (lf 14430036119) (lf 3391773)) (node (lf 50031738724379) (lf 103366643761306) (lf 6376054863) (lf 3539279)) (node (lf 1466531) (lf 963883583378350214) (lf 129758144315562) (lf 3383707))) (node (node (node (lf 43431850270731) (lf 12483584058) (lf 43431850270731) (lf 43431850270731)) (lf 11879686315) (lf 102157552558725185994768402) (lf 16712114393)) (node (node (lf 99516071190675) (lf 15369617486) (lf 99516071190675) (lf 99516071190675)) (lf 4094074901) (lf 14564368537) (lf 3309863)) (node (lf 102815008776331) (lf 103916399665309) (lf 893029) (lf 3318163)) (node (lf 56628003282983) (lf 15638012041) (lf 139104127393965) (lf 117657408552976))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128652524994576) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540137479) (lf 58829979623499) (lf 1933488)) (node (node (lf 43433863553039) (lf 14630469667) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 133605361377491) (lf 68727329366109)) (node (node (lf 17044108140563) (lf 138552290541646) (lf 17044108140563) (lf 17044108140563)) (lf 16443154611) (lf 1794139) (lf 3391789)) (node (lf 6862900449933387776138) (lf 139100905971869) (lf 2007269) (lf 3359079))) (node (node (node (lf 9597689991) (lf 15369175064) (lf 9597689991) (lf 9597689991)) (lf 7046832169) (lf 1053962173263995018) (lf 16309313715)) (node (node (lf 113811198713999) (lf 117659421818926) (lf 113811198713999) (lf 113811198713999)) (lf 96768768688294) (lf 14295916693) (lf 1056863)) (node (node (lf 100615985504407) (lf 15435874405) (lf 100615985504407) (lf 100615985504407)) (lf 12282388631) (lf 1810525) (lf 3391803)) (node (lf 52228882915351) (lf 630857) (lf 1908841) (lf 3178861))) (node (node (node (lf 900812294115631238) (lf 15369207836) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 1695823) (lf 139104933028053)) (node (node (lf 11879456911) (lf 126456051843126) (lf 11879456911) (lf 11879456911)) (lf 11879686289) (lf 12617996333166656897046) (lf 3482023)) (node (node (lf 1261056275853262868) (lf 138554169589866) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 1414163272303001642) (lf 16980353237) (lf 3227973)) (node (lf 10537345169) (lf 98530627489893313900199942) (lf 58830516477995) (lf 3424633))) (node (node (node (lf 13624369291) (lf 15369224222) (lf 13624369291) (lf 13624369291)) (lf 8633913991695816810658) (lf 44535523155985) (lf 1892535)) (node (node (lf 12013723795) (lf 13825065027) (lf 12013723795) (lf 12013723795)) (lf 102816485367955) (lf 66526426882121) (lf 3440927)) (node (lf 50031738740763) (lf 4094124077) (lf 1859683) (lf 3408215)) (node (lf 1417379) (lf 5436416071) (lf 68726792233005) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 58829979607051) (lf 64329148555347)) (node (node (lf 25840603750407) (lf 15704342563) (lf 25840603750407) (lf 25840603750407)) (lf 26941189349415) (lf 1089988771796639890) (lf 14020102025498824769596)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 12765570287955625001034) (lf 3522863)) (node (lf 1286173) (lf 1135011022429847708) (lf 1612345848116297798) (lf 3506535))) (node (node (node (lf 10134610055) (lf 136349643374616) (lf 10134610055) (lf 10134610055)) (lf 11342766217) (lf 7315497035) (lf 68727597867123)) (node (node (lf 96217938911367) (lf 126455514972206) (lf 96217938911367) (lf 96217938911367)) (lf 96218677297294) (lf 16443482325) (lf 1056889)) (node (node (lf 100615985488019) (lf 16241279077) (lf 100615985488019) (lf 100615985488019)) (lf 101717107875993) (lf 51133398229021) (lf 3522875)) (node (lf 1288081172555055126) (lf 1745097) (lf 13282128667113555558440) (lf 3285391))) (node (node (node (lf 2885804043) (lf 136349911810076) (lf 2885804043) (lf 2885804043)) (lf 90067113590792198824411146) (lf 43435743043599) (lf 9298276040563618513076)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 32439284441139) (lf 119311441748167) (lf 3178765)) (node (lf 1269787) (lf 103916399648939) (lf 16980353181) (lf 3211591)) (node (lf 86871888822416) (lf 127007486189767) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 9887797121270329483274) (lf 136350046027806) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288703019) (lf 50033618231379) (lf 66528306077785)) (node (node (lf 14161436819) (lf 15704342595) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 14564384981) (lf 3178789)) (node (lf 102814874558611) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 1876137) (lf 7047159881) (lf 15906726093) (lf 9663963152)))) (node (node (node (node (lf 1105927) (lf 95667712540696) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 129207314784459) (lf 1666395641519816786)) (node (node (lf 81605370723237347941498886) (lf 16643981347) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899417102) (lf 5973385299) (lf 139104664395965)) (node (node (lf 47830836371475) (lf 138552827412566) (lf 47830836371475) (lf 47830836371475)) (lf 30239992635415) (lf 121510733439179) (lf 3309875)) (node (lf 10478164998020038557708) (lf 21475885116) (lf 128108608643239) (lf 3309929))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 7315628109) (lf 68727597867093)) (node (node (lf 6420178585566483398790) (lf 138550143057966) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3288719377) (lf 1761367) (lf 3227907)) (node (node (lf 118209782210711) (lf 16912449637) (lf 118209782210711) (lf 118209782210711)) (lf 833265998702641304) (lf 14832853197) (lf 3408193)) (node (lf 10671579287) (lf 1876181) (lf 15638257833) (lf 3424627))) (node (node (node (lf 5033517067) (lf 95668115193886) (lf 5033517067) (lf 5033517067)) (lf 96218878664843) (lf 12322848423588720590862) (lf 2040051)) (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (lf 32439284424723) (lf 14430134471) (lf 3424537)) (node (lf 32437539397651) (lf 846779546229620890) (lf 6376087639) (lf 3440975)) (node (lf 811043) (lf 127008023109831) (lf 129207851638955) (lf 3441021))) (node (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 50033618214931) (lf 1693423836756607064)) (node (node (lf 29139004497941) (lf 117661569302606) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 14564384921) (lf 3309861)) (node (lf 120409073885339) (lf 8389107757) (lf 1089999767986790562) (lf 3473755)) (node (lf 1026919682631073954) (lf 13490512009) (lf 16980484301) (lf 102264245534736)))) (node (node (node (node (lf 4764852231) (lf 113259898847256) (lf 4764852231) (lf 4764852231)) (lf 8486322024707295297670) (lf 129207314768011) (lf 16443662563)) (node (node (lf 96216999387271) (lf 100067235512366) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510351) (lf 7852499029) (lf 139104597278908)) (node (node (lf 87421443301523) (lf 128657491050586) (lf 87421443301523) (lf 87421443301523)) (lf 1396146124410372118) (lf 990912328639266970) (lf 3473719)) (node (lf 14832607389) (lf 581699) (lf 15504007367) (lf 3441003))) (node (node (node (lf 22541666230281) (lf 113260167282716) (lf 22541666230281) (lf 22541666230281)) (lf 32438747504683) (lf 13758980237) (lf 139104933028083)) (node (node (lf 44531361898505) (lf 117659958689846) (lf 44531361898505) (lf 44531361898505)) (lf 11879702701) (lf 52232775720983) (lf 3326211)) (node (node (lf 7896026205551489900678) (lf 136354877866086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1531963) (lf 121510733455517) (lf 3522881)) (node (lf 10671595665) (lf 56630151028807) (lf 15638012073) (lf 3342709))) (node (node (node (lf 10403045515) (lf 113260301500446) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 113813011087502) (lf 1990887)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3490077)) (node (lf 32437673615379) (lf 846779546229620890) (lf 6376054815) (lf 3211601)) (node (lf 1859747) (lf 1035941177416278150) (lf 129207784521898) (lf 3408255))) (node (node (node (lf 17043571204103) (lf 13825064995) (lf 17043571204103) (lf 17043571204103)) (lf 12684992683) (lf 102158438020455122562727954) (lf 16712016089)) (node (node (lf 810733705035423890) (lf 126457662455886) (lf 810733705035423890) (lf 810733705035423890)) (lf 7852236853) (lf 16711885001) (lf 3522857)) (node (lf 120407194820747) (lf 139100906021045) (lf 958565) (lf 3514795)) (node (lf 56628540153895) (lf 1044953874296258696) (lf 9298226494919463764140) (lf 119856431841296))))) (node (node (node (node (node (lf 1138823) (lf 133050571571216) (lf 1138823) (lf 1138823)) (lf 88859811084653856798556166) (lf 58829979639883) (lf 1900720)) (node (node (lf 25840603750411) (lf 14631067738) (lf 25840603750411) (lf 25840603750411)) (lf 15906349229) (lf 120410953375891) (lf 68727329366077)) (node (node (lf 30238247673875) (lf 119861129461846) (lf 30238247673875) (lf 30238247673875)) (lf 12685090997) (lf 51133398278171) (lf 3359023)) (node (lf 8043492070650799079562) (lf 139100905906333) (lf 1892455) (lf 3408231))) (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331929608) (lf 1679437) (lf 16309182643)) (node (node (lf 96217938911371) (lf 119858445107246) (lf 96217938911371) (lf 96217938911371)) (lf 792729753094504590) (lf 14832836821) (lf 25636634718)) (node (node (lf 118208171548823) (lf 15436914790) (lf 118208171548823) (lf 118208171548823)) (lf 12282290327) (lf 68725718605909) (lf 3440955)) (node (lf 52228882915343) (lf 696397) (lf 66527500755017) (lf 3244397))) (node (node (node (lf 900812294652502150) (lf 126454307012636) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 52232238784587) (lf 139104933028021)) (node (node (lf 11879456909) (lf 128655075131446) (lf 11879456909) (lf 11879456909)) (lf 11879653521) (lf 12617969311018801217558) (lf 3514795)) (node (node (lf 1261056275853262856) (lf 136355683172466) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 1414163272303001626) (lf 14832803997) (lf 3260741)) (node (lf 1286297) (lf 98531217785703672605851654) (lf 1630362445917470794) (lf 3449251))) (node (node (node (lf 13624500363) (lf 126454441230366) (lf 13624500363) (lf 13624500363)) (lf 8633859947400709554314) (lf 44535523123217) (lf 1761463)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 133603213615283) (lf 66526426882073) (lf 3473695)) (node (lf 85232590957988797898440714) (lf 4094124061) (lf 63229100089443) (lf 3424599)) (node (lf 1482915) (lf 5973286983) (lf 13429720636300764741676) (lf 83572547584016)))) (node (node (node (node (lf 1335435) (lf 86871619387416) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 99740291233316286277107722) (lf 64329148555315)) (node (node (lf 43432789794823) (lf 15704809578) (lf 43432789794823) (lf 43432789794823)) (lf 26941189349391) (lf 1089990970819895442) (lf 14020102025498287898684)) (node (node (lf 30238247673863) (lf 128657222615126) (lf 30238247673863) (lf 30238247673863)) (lf 16443154581) (lf 12765570287955625000986) (lf 3211569)) (node (lf 51129237069845) (lf 1135011022027194524) (lf 1612345848116297766) (lf 3539303))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 6241787981) (lf 66528306159669)) (node (node (lf 113810124955783) (lf 128654538260526) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 14832803989) (lf 3162371)) (node (node (lf 118208171532435) (lf 16242221170) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297241) (lf 68725718605853) (lf 3277117)) (node (lf 1288081172555055118) (lf 1876169) (lf 13282196222757233557544) (lf 3482023))) (node (node (node (lf 5033287691) (lf 138548935098396) (lf 5033287691) (lf 5033287691)) (lf 90068884478223274941366282) (lf 52232104501263) (lf 9150688575524852891828)) (node (node (lf 1812111379) (lf 12482797626) (lf 1812111379) (lf 1812111379)) (lf 63225610018867) (lf 14564384979) (lf 3244303)) (node (lf 17044376608779) (lf 103916399648923) (lf 139103053717661) (lf 3342663)) (node (lf 319523) (lf 113812943986823) (lf 130307900334283) (lf 3375485))) (node (node (node (lf 774704907479523466) (lf 138549069316126) (lf 774704907479523466) (lf 774704907479523466)) (lf 4094009387) (lf 63228026200147) (lf 70926621024345)) (node (node (lf 7748434236364146507923) (lf 16241279043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213598867) (lf 119311441764505) (lf 3195173)) (node (lf 120407060603027) (lf 4094074909) (lf 133606435250403) (lf 3359067)) (node (lf 1482925) (lf 7047028745) (lf 15906726061) (lf 10939924496)))) (node (node (node (node (lf 1006706695) (lf 100065759117336) (lf 1006706695) (lf 1006706695)) (lf 6715398561535624495238) (lf 129207314800843) (lf 1666395641519816754)) (node (node (lf 96216999387275) (lf 16644333688) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899384334) (lf 6241820755) (lf 139104127525053)) (node (node (lf 30238650327047) (lf 14630559834) (lf 30238650327047) (lf 30238650327047)) (lf 170427993702438) (lf 121510733439131) (lf 3359031)) (node (lf 10537361549) (lf 175930450870320) (lf 15638257863) (lf 3342697))) (node (node (node (lf 13356032135) (lf 95667980976156) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 7315496973) (lf 68727597867061)) (node (node (lf 7600770206283894702214) (lf 102266795671606) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288702993) (lf 52232775721043) (lf 3260675)) (node (node (lf 7895918115861830975622) (lf 16913309820) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1116994424628740248) (lf 16980353243) (lf 3440961)) (node (lf 10671579279) (lf 125358554317000) (lf 128108608430249) (lf 3506547))) (node (node (node (lf 10403029131) (lf 100066161770526) (lf 10403029131) (lf 10403029131)) (lf 129204361732267) (lf 12322848423038629232654) (lf 2040039)) (node (node (lf 3422773267) (lf 12483076154) (lf 3422773267) (lf 3422773267)) (lf 63225878470707) (lf 118211661586583) (lf 3522841)) (node (lf 32437539397643) (lf 103366643826858) (lf 6376087631) (lf 3457359)) (node (lf 1368227) (lf 118211393151111) (lf 129758144512202) (lf 3539325))) (node (node (node (lf 17043571204107) (lf 12215148598) (lf 17043571204107) (lf 17043571204107)) (lf 7315234829) (lf 63227757748243) (lf 1693423836756508760)) (node (node (lf 46731190542357) (lf 119860592590926) (lf 46731190542357) (lf 46731190542357)) (lf 4094074931) (lf 119311441666201) (lf 3326245)) (node (lf 102815008776339) (lf 8389107741) (lf 827491) (lf 3490139)) (node (lf 1368103) (lf 15638143177) (lf 16980484269) (lf 9664225296)))) (node (node (node (node (lf 2617434119) (lf 117657945423896) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 1053962173398221003) (lf 16443662547)) (node (node (lf 113809185431687) (lf 102266258800686) (lf 113809185431687) (lf 113809185431687)) (lf 97318524477583) (lf 14564368595) (lf 139104060407996)) (node (node (lf 100615582834835) (lf 133055537627226) (lf 100615582834835) (lf 100615582834835)) (lf 12416639155) (lf 120960977617050) (lf 3506487)) (node (lf 8117414155484147122316) (lf 614467) (lf 15504007335) (lf 3457387))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (lf 58827026571307) (lf 15906611405) (lf 139104664576213)) (node (node (lf 44533509398543) (lf 119858981978166) (lf 44533509398543) (lf 44533509398543)) (lf 97318524493969) (lf 52232641470535) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 138553901154406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064487979) (lf 139103053766861) (lf 3547567)) (node (lf 1302685) (lf 56630687948871) (lf 9150634525732254580904) (lf 3252619))) (node (node (node (lf 11476787339) (lf 117658348077086) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 13893189774) (lf 1990871)) (node (node (lf 12013707411) (lf 133053390143546) (lf 12013707411) (lf 12013707411)) (lf 92487031301390908245950482) (lf 1777753) (lf 3522845)) (node (lf 50029859659795) (lf 102816283967642) (lf 6375989279) (lf 3293523)) (node (lf 368681) (lf 1035945575462789254) (lf 1941613) (lf 3441023))) (node (node (node (lf 43431850270727) (lf 13825761358) (lf 43431850270727) (lf 43431850270727)) (lf 15906218155) (lf 120410953392339) (lf 136905641238745)) (node (node (lf 954848893111279762) (lf 128656685744206) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416622771) (lf 14564270233) (lf 3162411)) (node (lf 120409073901723) (lf 103916399599773) (lf 1876195) (lf 3162467)) (node (lf 30239724199943) (lf 1663051) (lf 15906709681) (lf 9664503824))))) (node (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 88859811120682653817520134) (lf 50033081278475) (lf 15839592624)) (node (node (lf 43432789794827) (lf 15435874339) (lf 43432789794827) (lf 43432789794827)) (lf 15906218125) (lf 133605361344659) (lf 14020102025498824900700)) (node (node (lf 17044108140551) (lf 14362124374) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 52232909905947) (lf 3408175)) (node (lf 8043618171440365453450) (lf 851282596235411612) (lf 57731273482279) (lf 3424615))) (node (node (node (lf 11208302727) (lf 128653061865496) (lf 11208302727) (lf 11208302727)) (lf 11879653543) (lf 5436448843) (lf 1099011914909499570)) (node (node (lf 113810124955787) (lf 11677769774) (lf 113810124955787) (lf 113810124955787)) (lf 96768768688270) (lf 16443449557) (lf 8658067577)) (node (node (lf 100615582834823) (lf 15704342629) (lf 100615582834823) (lf 100615582834823)) (lf 828762948696850582) (lf 51133398294557) (lf 3473723)) (node (lf 52228882882575) (lf 11953940565911115726914) (lf 66527500754985) (lf 3309933))) (node (node (node (lf 1138699) (lf 128653330300956) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 44535523139599) (lf 139104664330421)) (node (node (lf 792713258540826760) (lf 133053121708086) (lf 792713258540826760) (lf 792713258540826760)) (lf 797232803100295312) (lf 12617996333166656798742) (lf 3547567)) (node (node (lf 14564139161) (lf 138554706460786) (lf 14564139161) (lf 14564139161)) (lf 1414163272302936090) (lf 16980353229) (lf 3293509)) (node (lf 1286289) (lf 98531217821732469624815622) (lf 1630362445917470762) (lf 3539321))) (node (node (node (lf 15944059559947) (lf 128653464518686) (lf 15944059559947) (lf 15944059559947)) (lf 8633913990596238000266) (lf 1513254010252525640) (lf 1117025763931635894)) (node (node (lf 12013756563) (lf 14630469699) (lf 12013756563) (lf 12013756563)) (lf 133602810945683) (lf 66526426865689) (lf 3490079)) (node (lf 102815008792731) (lf 8389107771) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 1417385) (lf 7047028807) (lf 13429788191944442740780) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 10200834072) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 120410416455883) (lf 64329148424243)) (node (node (lf 43433863536647) (lf 16241279011) (lf 43433863536647) (lf 43433863536647)) (lf 26941189316623) (lf 1089990970954113170) (lf 139104664527069)) (node (node (lf 47832447000599) (lf 133055269191766) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3162419)) (node (lf 10478164998020038606868) (lf 21475328048) (lf 1612345848116068390) (lf 3178857))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (lf 12416589993) (lf 7315529805) (lf 68727329415253)) (node (node (lf 113811198697607) (lf 133052584837166) (lf 113811198697607) (lf 113811198697607)) (lf 3288719405) (lf 16443416725) (lf 3187075)) (node (node (lf 100615985488007) (lf 16643981413) (lf 100615985488007) (lf 100615985488007)) (lf 136901614280857) (lf 68725718491165) (lf 3350935)) (node (lf 1288081172555022350) (lf 1745101) (lf 16712016103) (lf 3359091))) (node (node (node (lf 2885902347) (lf 10603487262) (lf 2885902347) (lf 2885902347)) (lf 90068884532266470469812234) (lf 12322848423588720623686) (lf 9298262528114529304756)) (node (node (lf 1812127763) (lf 113262180548666) (lf 1812127763) (lf 1812127763)) (lf 63225878454323) (lf 14564384967) (lf 3457297)) (node (lf 32437673631771) (lf 103916399583387) (lf 139103053652125) (lf 3244363)) (node (lf 352291) (lf 118210990497927) (lf 130307900334251) (lf 3391869))) (node (node (node (lf 918828891648401546) (lf 11677319203) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 63227623530515) (lf 13872528070710125199448)) (node (node (lf 1220629) (lf 16643981379) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 14564384969) (lf 3227941)) (node (lf 102814874558603) (lf 8389107765) (lf 1053968771944571042) (lf 3391835)) (node (lf 1876141) (lf 14564270279) (lf 139104127639757) (lf 95667175669776)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 120410416439435) (lf 1666395641519685682)) (node (node (lf 113809185431691) (lf 16912449571) (lf 113809185431691) (lf 113809185431691)) (lf 1360112928808026126) (lf 7852433491) (lf 139104597410012)) (node (node (lf 47830836371463) (lf 15369715802) (lf 47830836371463) (lf 47830836371463)) (lf 170427993702422) (lf 121510733373595) (lf 3408183)) (node (lf 12684861595) (lf 21475885104) (lf 15638257831) (lf 3359083))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 14832738507) (lf 112434676543674628493180980)) (node (node (lf 7600842263877932630150) (lf 12214362166) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3288670225) (lf 48934106587159) (lf 3285391)) (node (node (lf 7896026205551489900690) (lf 128658296356966) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1116994424628641944) (lf 14832853149) (lf 3473729)) (node (lf 10671546511) (lf 1630279) (lf 16712016073) (lf 3539315))) (node (node (node (lf 11476770955) (lf 102265185058846) (lf 11476770955) (lf 11476770955)) (lf 129205167038635) (lf 113813078204559) (lf 2040023)) (node (node (lf 5570256915) (lf 15369453626) (lf 5570256915) (lf 5570256915)) (lf 63225610002451) (lf 14430134423) (lf 3244315)) (node (lf 50029725442059) (lf 103366643826842) (lf 6376087583) (lf 3490127)) (node (lf 1400995) (lf 127007486173319) (lf 129758144512170) (lf 3359103))) (node (node (node (lf 25839664226315) (lf 12482723875) (lf 25839664226315) (lf 25839664226315)) (lf 90673421238059478307651596) (lf 63228026183699) (lf 16712114409)) (node (node (lf 10182981059645284720658) (lf 13825253454) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3557187605) (lf 16711885013) (lf 3162407)) (node (lf 120407194820755) (lf 95509714816837451367415836) (lf 860261) (lf 3539291)) (node (lf 30239724216359) (lf 14564270217) (lf 15906480301) (lf 113259361976336)))) (node (node (node (node (lf 4764917767) (lf 119856968712216) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 981897982156300426) (lf 16443662515)) (node (node (lf 96217938927759) (lf 11677491246) (lf 96217938927759) (lf 96217938927759)) (lf 96218744414351) (lf 14832804051) (lf 1139544861982818492)) (node (node (lf 118207768879251) (lf 136354072559706) (lf 118207768879251) (lf 118207768879251)) (lf 12416639143) (lf 120960977551514) (lf 3522871)) (node (lf 1302559) (lf 680003) (lf 15503777959) (lf 3506539))) (node (node (node (lf 92918464454791) (lf 119857237147676) (lf 92918464454791) (lf 92918464454791)) (lf 32438613270539) (lf 15906480269) (lf 139104664576181)) (node (node (lf 10035244958226898321416) (lf 12214640694) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 11879702697) (lf 52232641470487) (lf 3416479)) (node (node (lf 1253401) (lf 133056611369066) (lf 1253401) (lf 1253401)) (lf 33539064487963) (lf 121510733389981) (lf 3178821)) (node (lf 1302681) (lf 47834057990151) (lf 1925227) (lf 3375481))) (node (node (node (lf 13624270987) (lf 119857371365406) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 13893157006) (lf 1990839)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 92487031319405306755432466) (lf 66526426882133) (lf 3359007)) (node (lf 32437673615371) (lf 1548349) (lf 1810649) (lf 3342675)) (node (lf 10773348927599370633250) (lf 1035945575865442438) (lf 68726792478797) (lf 3473791))) (node (node (node (lf 25840603766799) (lf 14362001443) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 133605361361107) (lf 1121530463204868280)) (node (node (lf 954862087250813074) (lf 133054732320846) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058227) (lf 16711884953) (lf 3244331)) (node (lf 120409073868947) (lf 139100906021037) (lf 1908965) (lf 3309923)) (node (lf 56628540203047) (lf 50033081294923) (lf 1933544) (lf 15369109520))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x252e1cd83a10b15 0x1e0a4a6c3b70b15 0x253e39887838fb2 0x1cc436fc7d90dbd) (w 0x254e3ec873092a3 0x1cea4aac1630355 0x255e1cb873b8d8e 0x1b9c1cb86c50e71)) (q (w 0x256e0a5835692b3 0x1cd44aec7c50f85 0x25861cb867112bf 0x1c1227ac4f50769) (w 0x1f8435249638fb2 0x1b9c4b3c6c512cb 0x1a924b5c1af12d3 0x1efc4b6c6c90fae))) (q (q (w 0x25c63ec87be92df 0x1bca4b9c7d90e41 0xe9c0ef87470ef2 0x25de4b7867292eb) (w 0x16444bcc6c30f11 0x25f63df867092f7 0x1c52382c9530e09 0x105428c497192e2)) (q (w 0x260612d835492ff 0xaaa4c1c6c70dd1 0x7fc148498584b6 0x1a9436387e2930f) (w 0x1c243d686e49313 0x26361db845e9317 0x263e1c98365107d 0x6b24b7c96f0cdd)))) (q (q (q (w 0x914149499182c6 0x76417680109327 0x1c3e3e4870e932b 0x16f24cbc1330371) (w 0xe424ccc3f10b32 0x262c0d6499b86ce 0x256e1af895a933b 0x17fa4cfc9730e61)) (q (w 0x17a42ea49a18bd2 0x1b443d587449347 0x1d1605888f28da3 0x424d2c8810021) (w 0x269e44c88b3014a 0x1d524d4c6c90f99 0x1aa443649ab8f5a 0x26be3bd8756935b))) (q (q (w 0x1cca38cc6c10e31 0xe544d8c7cf0fa2 0x26d62a9885e9367 0x26de0b681710021) (w 0x1ca23b6c7d90ed9 0x1f4439147298d8a 0x1dd24dcc6e10e47 0x26dc46947298e52)) (q (w 0x221400849b790f2 0x5cc0b5816f110b 0x1db43e649b7936e 0x24842a989129377) (w 0x226644c8010937b 0x3da43cc8790021 0x116207bc3a70da2 0x1f7435246d187a6))))) (q (q (q (q (w 0x26264c4871e937f 0x27062a385430769 0x270e29e840f0a3d 0x23d2276c4ed09e9) (w 0x241227ac8a50162 0x1c224e2c5550ab2 0x1cdc14a89c78d86 0x272e26c84609393)) (q (w 0x2736436855b1225 0x273e42d855b11e5 0x273c2ae855910b9 0x22ec2a988bc939f) (w 0x24242a9891693a3 0x5dc0bd801093a7 0x1564440890513ab 0x1f6438a49d78aaa))) (q (q (w 0x27664af86728e2b 0xc644edc7150e61 0x277e362871c93bb 0x1a5a4f0c6e70632) (w 0x1d924f1c5810b06 0x279e37189e58f8a 0x1f643b049e9898e 0x1b8a4f6c7bf13d7)) (q (w 0x21d400849ef8e32 0x1c243d687de90eb 0x27c614a87098d4a 0xa54385c6c70e15) (w 0x14f41da49f38ed6 0x27de3e887ce93eb 0x1d82362c6c50dcd 0x2c40dc476192a6)))) (q (q (q (w 0x27ee05882a693f3 0x1bc416f86b70e21 0x242444081f28d6f 0x27f639f83a69103) (w 0x27fe2c085830d31 0x1bd2500c3250555 0x147a35ec1df0d7a 0x39428e46f5882e)) (q (w 0x28160be81b89407 0x5f40bc81751109 0x282612d82a2940f 0x5e4505c0a50371) (w 0x5e40ba8010941b 0x284612d85d8941f 0x175a509c7230e2d 0x27241ca4a158ada))) (q (q (w 0x28663e8876e942f 0x1aac4354a1b8ec6 0x287e2d7893c943b 0x242a510c6ab1221) (w 0x11c442f4a238b5e 0x289e4bc8766944b 0x156c4514a298b1e 0x17c0594a2b90a6)) (q (w 0x2422516c45f08b2 0x6ba517c8630ab6 0x214c4518a3193d2 0x28d63e287529467) (w 0x28de450855d10a5 0x24124dac9b510b9 0x26d64da855b0aae 0x246251cc4170a31)))))) (q (q (q (q (q (w 0xd944264a3b88e2 0x254c3eb4a3d86ce 0xdd44a9c6a5072a 0x23641b28844947f) (w 0x21241b288dc9483 0x20d41ba88b29487 0x211c1ba8942948b 0x21ac2ab891e948f)) (q (w 0x21ac2ae89009493 0x21ac2ad89109497 0x25664ac81ae949b 0x42527c8710021) (w 0x1594433487d90fa 0xa9a529c86914a3 0x262c0d74a5584b2 0x75410b498b852a))) (q (q (w 0x21940a78844842f 0x1dec3f04a5791b2 0x29661fa86048fc3 0x117a3cbc7d90f2d) (w 0x1c841a34a5b87ae 0x7a419a4a5d8d92 0xacc1cb4335866e 0x17062e08688866f)) (q (w 0x1a8c15989c9072d 0x1eca52fc1ff1393 0x1f643d747b38f8a 0x298e11a860494c3) (w 0x1082532c3d508bd 0x299e28e8521086e 0xba41ab4a698162 0x29b611782c694d7)))) (q (q (q (w 0x29be34589b10725 0x1714538c7970f99 0x1a2c4d487ae94e7 0x1a8c16a836b0c2a) (w 0x29d63df86749353 0x1f0c34586c10fa5 0x1f0e2c085fa8d83 0x29de330865d1271)) (q (w 0x29dc485865b121d 0xbf4182835694f3 0x29f64fb87c094f7 0xe4c53fc99f0689) (w 0x992541c2d51503 0x2a161ab835d04f6 0x283e05380ad141e 0x1bac543c7c90d59))) (q (q (w 0x91c544c1df0006 0x168c3384a8b847a 0x215c05087f2951b 0x18ac4354a8f919e) (w 0x2a4e3e887b09523 0xc5a54ac48514cd 0x1efc38b86730976 0x1ebc3d886c90d7e)) (q (w 0x25c433944bb8d46 0x185c25f84b5062e 0x244225dc6a30976 0x244c485862b0caa) (w 0xab41cb44bf94f2 0x1ebe39883368d7f 0x1e12507c2e9141d 0x24423d8c7b10fa2))))) (q (q (q (q (w 0x242a54bc93b0cc2 0x2a5e54b86550cae 0x243a548ca9110d9 0x244254cc6530cae) (w 0x2a6e54c89450cba 0x22ec54ec65f121d 0x199432e88c6953f 0x1c141ca4a9f953e)) (q (w 0xacc1b38aa18526 0x1ab40014aa38d46 0xb5453c46ad8d5e 0x2a9620b845c8d5f) (w 0x6e2553c03308bd 0x185a501c1771406 0x284c18d4aa98c56 0x25c433a4aab8686))) (q (q (w 0x9e413349718632 0x2abe3e88706955b 0x2ab61558aad0551 0xaaa558c35f0725) (w 0x2ab4559c1d503ae 0x267e4cf8346955b 0x2ade1b38ab58726 0x9144584ab98d46)) (q (w 0x5f428e4abb91be 0x29c653885ca957b 0x1caa55fc1ff052d 0x18ac34546c78d8e) (w 0x2b0632b89008e57 0x4040dc4ac391e6 0x2b1e0ff8590958b 0x2b260ed857d0ae1)))) (q (q (q (w 0x176a361c6c30e35 0xd1a565c06100c6 0x1b2415587210472 0x1c8620a84608d93) (w 0x176a566c6bf0c09 0x12ea567c05d00be 0x175a568c2d50c56 0x18a434b4ad38bd2)) (q (w 0x7d411c82aa95ab 0x1a8c1b28a8095af 0x2b6e12d82a695b3 0x2b76314835f0d35) (w 0x233c41d82d515b1 0x2b86398839695bf 0x1a5a571ca130629 0xb5430c4ae58bd2))) (q (q (w 0x1954329857095cf 0x197c331857095d3 0x27d629c89f495d7 0x135c0dc4aed8a32) (w 0x12142904aef8a2a 0x129c3264af182fe 0x2bd64ed831695e7 0x47c26d4af78726)) (q (w 0x168c1fd44ed89da 0x184c2ee8ad495f3 0x2bf60bf851c95f7 0x1e72509ca130685) (w 0x1c9e3938aff8f5a 0x2c0634e830b0d2d 0x2c0e13e8283054d 0x2c1613d827f054d))))))) (q (q (q (q (q (q (w 0xa9a581cb030d3a 0xc410c4b07844e 0x2c2615382ab044e 0xd12361c6c30f11) (w 0x2acc527478985aa 0x1c9c1a34b0b8022 0x1a5a586c2450b92 0x1f443cc4b0f8bba)) (q (w 0x1482589c7171623 0x171a58ac1b909ae 0x122a393c3470e4e 0x15942e54b178942) (w 0x2a5c2b28a9a9633 0x2c7636383429637 0x168258fc5b10bfd 0x2abc3cc4b2183ea))) (q (q (w 0x2abe0be835c8f33 0x1a72591c5dd0bfd 0x168c2c54b258956 0x2ca63158902964f) (w 0x293a595c5350ac1 0x1482527c0ad0162 0x75c5424b2d882a 0x139433a4a8586ba)) (q (w 0x2cc63e28786965f 0x1172599c5330a3d 0x14cc1da4b3580b6 0x2ce625283b4966f) (w 0x146259dc0b108b9 0xf2422c4b3d8a66 0x2d060bb81b8967f 0x17fc30182330b79)))) (q (q (q (w 0x13ac27783b49687 0x2d1e27d83b4968b 0x136a5a4c3ef0769 0x2d2e21b8513168a) (w 0x19ca5a6c531166d 0x2d463158b4f89ca 0xc6257dcafb0b89 0x1482361c58f0d86)) (q (w 0x29cc3464b538836 0x2bfc2e44a738d46 0x2d5e4e3829296ab 0x2d6644285531349) (w 0x245a408c8110021 0x1cfa5adc8f90aaa 0x1cfe1d38003150e 0x3d4078803d0072))) (q (q (w 0x2a2201ec143028a 0x194207ac2cb05a6 0x247a543c6930616 0x425aec9010aaa) (w 0x155443e41e183c2 0x155445c4b5f910a 0x155440f4b61917a 0x154c4794b639036)) (q (w 0x23e25b2c9c511ea 0x26925b3c9090ab2 0xd725b4c87d0ab2 0xab430342eb85d6) (w 0x2db6253869696d7 0x2dbe47e85591219 0x2dc63fc85590fed 0x2dce45085591145))))) (q (q (q (q (w 0x2dd6468855311a5 0x2dde48281591079 0x2de648585531231 0x2dee45185531149) (w 0x2df640e8553103d 0x15ba5bfc1ff1049 0x29fc1ca456f8afa 0x2e0e20a84589703)) (q (w 0xe5a5c2c5350d35 0x2e2618b8b8793b6 0x77a5c5c07f0fe1 0x10dc28e46b78d6e) (w 0xd340c14b8d8a42 0x42c0d54b8f81ce 0x1f443704b918ab6 0x2e5631589769727))) (q (q (w 0x142c5cbca190fb5 0xec0a24b998d4a 0x197433085709737 0xffc203873e8ae3) (w 0x1464031842087ff 0x27bc0d744078a3a 0xdd41c94b9d862e 0xe4a5d0c6a9173f)) (q (w 0x17ea4ecc6ab13b2 0x5f41ab45fb887a 0x2e962d786049747 0x25545c9cb930edd) (w 0x143a5d3c1630a1e 0x1ba43b781b1088e 0x1f8c3ed873d0fa2 0x11ac39f46e98aae)))) (q (q (q (w 0x13e41da4ba988e6 0x168c3024bab89fa 0x19d45d7c2ad175b 0x13dc5a34bb1872e) (w 0x10140a8850e968f 0x17fc14185fa9767 0x1eb43b94bb58c0a 0xc2c1aa479d8f3a)) (q (w 0x53c0d54bb78606 0x2c1e58382aa9773 0x1a9259ac0631669 0x1dec3da4bbb8fb6) (w 0x1dd23dac7750c26 0x17bc2ea496792ce 0x262418b4bbd8822 0xc5c4ef87689313))) (q (q (w 0x1f7e3ef86a493bf 0x11543aac7550f5a 0x2f064b481aa977f 0xc5a5e1c35f06b1) (w 0x2f160d589ef93de 0x25aa5e3c5e91165 0x1a9c5e34bc98102 0x130c4f381ae9797)) (q (w 0x27a64f481aa979b 0x89c10b4bcf8232 0x1a943f0876897a3 0x25525e9c4c70fc3) (w 0x9f4130496992d2 0x1f445dd4bd5932a 0x2f663438bd78f9e 0x1f3e3e787d10fb5)))))) (q (q (q (q (q (w 0x6e23a4c749074d 0x26c43464bdb814e 0x176c02e8bd497bb 0xf7422c4bd58c46) (w 0x1dec3b44bdf8cba 0x2f8e08c8bd297c3 0x1f3e35287cf0d19 0x4e25f2c25f1329)) (q (w 0x2fa60dc8be7837e 0x2f94130800b1596 0x197c31385db17aa 0x2fae0df881297ab) (w 0x1dec3b484c7021e 0xef45f1885312ca 0x19744518bed8aaa 0x22ac4528bdf1142))) (q (q (w 0x1f8a5f7c65f1136 0x2fc635283490d8e 0x2f94429889d02a2 0x176c5ea82c90472) (w 0xffa5eac8710c4e 0x113c264808d08e6 0x1b9c3ab87690362 0x1a944b286e90ef6)) (q (w 0x21bc44f811902a2 0x1b9e1de8555114e 0x1e1c343866b0b15 0x1f743ec87c50f9a) (w 0x2f542b186a50fae 0x12ac41a88b30bda 0x158429185450a86 0x194c4588bef09ba)))) (q (q (q (w 0x155432e88a3077a 0x17744528bdf1142 0x14c428c46e99156 0x1582374c6e90eaf) (w 0x2f562558769894e 0x214a38fc73d0e3d 0xef45f184c7158a 0x2b2c20c805f1142)) (q (w 0x2f96087898897bf 0x1514346836b1069 0x204c27c84b10a46 0x265406e889d17ca) (w 0x1f343b28bdf0022 0x1f5c3ee87d90f8a 0x228c44d88710d4a 0x197c31382c90cba))) (q (q (w 0x2dec2ee8bc71156 0x1ba42e68bd50cba 0x6fc0a888528ecb 0x148c2a2850f106a) (w 0x1f6c3e8876f0ac2 0x139440983fd0d4a 0x22945bd876509ba 0x22c432e88a30dd2)) (q (w 0x2f8c42947658ca6 0x1f3a3b7c87113aa 0x189c4ca889d06d6 0x148c29d84ab106a) (w 0x1f6e26e85608f9f 0x228c3e7851d0ede 0x39c313476f96e6 0x22cc29c863d0a3a))))) (q (q (q (q (w 0x228400883bd0ede 0x228c3b284150836 0x173432f865d1136 0x22ac2ee88710dd2) (w 0x117401784588dd3 0x1dbe08c89888ecb 0x22823e7cbe517d5 0x226c455876517da)) (q (w 0x229437488a30cbe 0x6fc42947dd8cba 0x151441a86e713ab 0x1d9445085610a46) (w 0x137427284e31026 0x226c45584910fba 0x194c45888a30cbe 0x1b9e32e88a50dd2))) (q (q (w 0x226a3ecc7d914e9 0x1f3c429476f8ede 0x228c32f889b0ede 0x19745bd82c90cba) (w 0x2f5437385cd0c4e 0x131a3abc7570dcf 0x5f4429811913be 0x204a3b7c2c91136)) (q (w 0xc045f284b109f2 0x14743ed876f05de 0x2dcc16483bd0a62 0x173420a86271142) (w 0x228c5ea86e70eae 0x1c32f865d1136 0x196c43888ab0dd2 0x2f2c32988b085df)))) (q (q (q (w 0x1d941ee42ef85de 0x13c42b046e788b2 0x1a943ec87d68dd3 0xbbc2f583b48eaf) (w 0x4640d542ef9152 0x1f3e21e85608edf 0xe9a3ebc9d51025 0x29141c947438e86)) (q (w 0x127424f85608fb3 0x22a417785eb076a 0x1f7631d869685df 0xed4438c4110dcd) (w 0x29d62098b3c93ab 0x13fc263810b1025 0x58c2874b3d89ba 0x1d1e3a383a6978f))) (q (q (w 0x162c2c882210b59 0x1dd63bd87749797 0xc5a5eac1810a41 0x19420f4bdf8232) (w 0x1e1a5f5c5d70baa 0x14c44bf4787946a 0x150c34b4a3596f6 0x22a45a14bed8c7a)) (q (w 0x1432177c2ef0ca6 0x18025cbc6a5172e 0x270434b4bef8b46 0x2fd61de844e97e7) (w 0x2fde1a5827b04c1 0xbba5fcc5af0bfd 0x2040d642ef8cb6 0x15be0ed856e97f7)))))))) (q (q (q (q (q (q (q (w 0x86a10ac1d50429 0x160c324421b83aa 0x19362c1864c8c93 0x15ca327c5830c9d) (w 0x764178457383b6 0x9860eb826085e3 0x99a131c1d704c5 0x75c132426783ae)) (q (w 0x8660ea821884cb 0x192a4ccc57f1331 0x160c328464b8b06 0x16f62bf85bc8ca3) (w 0x2bca527c0a7149d 0x76c5744af38b06 0x2bae0ed8aea95d3 0x15c2543c4ab150d))) (q (q (w 0x7645fb457183b6 0x9360e7824c97ef 0x18da2d5c5770b55 0xe6c1e346378af6) (w 0x10361ce840c878f 0x16b2127c1cf049d 0x15ec31c45ad8aee 0xb7e0e882de8c73)) (q (w 0xb6a16ec1d105b9 0x15e42f342db83a2 0x17962bc85e48bcf 0x11e223dc39f08f5) (w 0x73c1254479873e 0x81e0e682068497 0xf12102c1cd0409 0xe6c1e143c58736)))) (q (q (q (w 0x15a60e985688787 0x15aa2b3c1d30acd 0x155c4aa456b83a6 0x2ace5598b0892ab) (w 0x2a2a584c0a71549 0xe741ff4a8b839e 0x2ea61cf8ba887ff 0x283a51fc6a9147d)) (q (w 0x156c59e4a0f801e 0x28ce5158a32967b 0xa35cc6b90005 0x1ac400146bb8d76) (w 0x1ace35980028d63 0x77a001c6b50005 0x1bb40ef46b58dd6 0x1bb637781de8dd7))) (q (q (w 0x77a377c6f103bd 0x1bec11241df8de6 0x9de3818276844b 0x1a921d3c741074d) (w 0x1f4436c46a58fc6 0x9de3e882768db3 0x1b3a369c7c50da5 0x1dec36d46cf8f5a)) (q (w 0x1b5639e86d48db7 0x89236ec73d0db9 0x1f243be42258e7a 0x1bce3e486f68de3) (w 0x1ac237bc7c90df9 0x1f2c37546b18f96 0xe9e3e583a68dd7 0x1bb2359c7bd0d65))))) (q (q (q (q (w 0x1ef43a146ed8f7a 0xe3d580028df7 0x1d72377c7ab0ddd 0x1de435c46fd8ef2) (w 0x1c0e3bc87468d73 0x4235dc72f0d75 0x79400841d583aa 0x76e0ed801083cb)) (q (w 0x420ebc1d70021 0x78c00841d983b2 0x1cbe428801083c7 0x4239ec8890021) (w 0x20cc00847419122 0x1d1e44a80108e87 0x423aec88d0021 0x240f940118fda))) (q (q (w 0x3600681f28013 0x15a2007c00f03e5 0xe842b341f38742 0x15a61d0856a8acf) (w 0x159a0f9c57503e5 0x15d42b445678aea 0x15ae2be85728ad3 0x2a1a2b9c22d1331)) (q (w 0x1aa44cd47798b06 0x1dbe2ad876e8ef7 0x2f8a3bec557174d 0x2c450747ab8ab6) (w 0x1ef6513858a8f5b 0x22ca3e2c49d0ac1 0x68422a47c98d52 0x27944d585110992)))) (q (q (q (w 0x2eec4df87df1432 0x1f4601a81d48f97 0x2fd23f1c6ab1161 0x16f430247ed880a) (w 0x20ce3e1828303ce 0x240ec48519686 0x56456c4889801a 0x22461b28392911b)) (q (w 0xe5244ac43d0c05 0x169c4ba4999855a 0x184132499b8b4a 0x289e13d838c941f) (w 0x2a1e00580e91509 0x14325d3c96d0e61 0x1f3450c868b12b6 0x28ca4adc96d1776))) (q (q (w 0x1ae43894be38102 0x19cc4f684c297eb 0x2ffe0df850097fb 0x103c3734c018ac2) (w 0x25b43988ba09807 0x301e4598c05906a 0x22a41da85430a8a 0x302e32e8b7b1813)) (q (w 0x189c40982c917c9 0x1da42b0849d09f2 0x197c44d856f1816 0x2dec45483b51146) (w 0x22c435582ef0cba 0x1efc5d847698ca6 0xc5c38c87150e6a 0x204c313810f0592)))))) (q (q (q (q (q (w 0x158426e84f9094e 0x22c432e88a30ade 0x14c423f82ef0ca6 0x226c3b488a9076a) (w 0x194c45886ab0cbe 0x22a421e8b4285df 0x1dba3b4c2ef0ca6 0x20d44298c0b82a2)) (q (w 0x158428081c5037e 0x226c3b486a51306 0xebc32988a30cbe 0x229432e8b7b05de) (w 0x30362f98b428ed3 0x22c445486a71166 0x2f8a607c2ef0ca6 0x72442987ef0232))) (q (q (w 0x137428083bd037e 0x14cc60185611142 0xbbc1d78c0f0ed2 0x1974329889b1146) (w 0x1442177c8ab0cbe 0x17c21147699436 0x303e22f845917c7 0x17fc30282830f85)) (q (w 0x304e1b986bc9823 0xe5a60ac52d1765 0xa0c5364c17974e 0x1d563aa84509833) (w 0x265260dc05d04c9 0x19d260ec359166a 0xab42d1839712be 0x1d7a4afc6030bfe)))) (q (q (q (w 0x1c0c3475f8d76 0x308658885c4983f 0x1a742d9827f058d 0x308e2f985ff0c06) (w 0xffa177c65b05dd 0x2f5c3454c2588ee 0x1cec3ec4bd7948a 0x26ee4dd850c984f)) (q (w 0x42c2868a1b0985 0x1f52614c47109ca 0x2d0c2ee8687184e 0x22bc31585450a46) (w 0xed42a188b305de 0x2e82613c8b11152 0x148c5eb49b19362 0x22bc458862b0a8a))) (q (q (w 0xed42a188b305de 0x19845bd4c2b9152 0x2ff60878bfc985b 0x14c46138c2d1855) (w 0x1d42613c8a9076a 0x195c5bd4c219842 0x22a41da85311812 0x1dd43c54c09984e)) (q (w 0x10141de858b0a16 0x30ae5d38392984f 0x1a2a616c5dd0c05 0x26ee1b581591376) (w 0x117a617c73b0731 0x30c602f800507ba 0x30d63738c338846 0x256c54982c90c2d))))) (q (q (q (q (w 0x138c260495b9776 0x44c08b844b07fe 0x2f843628bc1035a 0x2eec50c851112ca) (w 0x30e6250869a986f 0x1a2a5e2c2d51789 0x18ac29683751366 0x30ee1af89529367)) (q (w 0x75261ec3810d35 0x1b043394c3f805a 0x1b06315852d06ea 0x22cc34d835f1855) (w 0x1cec1af83989883 0x1e4e38187929887 0x31162d586bb0f29 0x1582623c5e917d5))) (q (q (w 0x2bfc3b34c499812 0x159426085c51897 0x31362388405077a 0x129c620cb951881) (w 0x22a41da8c4909ba 0xbbc45788b11812 0x314620a851e989f 0x2632629c17d0a3d)) (q (w 0x10c0a44c5580e6 0x315e16683148087 0x1e5c4598b0f0b89 0x276430687310c56) (w 0x22c41b28ad90726 0x20d41fe82ef115e 0x5f40b488ad113a 0x146428e8a350296)))) (q (q (q (w 0x129c5bd8a2b16e6 0x158426e84eb093a 0x302445483b5189e 0x2c3e1b38392946b) (w 0x26ea604c96d0e62 0x18ac45949bb8a5a 0x177c2f08974989f 0x25d61ba89d88bbf)) (q (w 0x25aa60ccc190bfd 0x13dc6244c598216 0x28d645483b5146a 0x14721e2c74d0789) (w 0x190c34b4c498296 0x31762f6860098b7 0x162a62fc36712a5 0x14b42864c61877a))) (q (q (w 0xab44d94c6382a2 0x319e185869c98cb 0x30dc50c85270a19 0x193261bc1511776) (w 0x319441a4c698616 0x158421e85490c06 0xbbc4578a351162 0x22cc2a3856098cb)) (q (w 0x31964528a3518ca 0x25ba3dac7b50a15 0x18ac2f585ff0b46 0x2e662028b9892df) (w 0x31a634b8c690d39 0xf1a635c4370ba9 0x15942e243c78036 0x1aec3a64c6d880a))))))) (q (q (q (q (q (q (w 0x15342a783b498df 0x31c635e87a88a9f 0x31a45b6c4a516d9 0x31d63d285e498e7) (w 0x2c8a63bc6611685 0xfc42ff4c798b46 0x11441e3844e98f7 0x131c00b8454878f)) (q (w 0x15b42ea4c7d877e 0x17a42f9840698ff 0x10b4214844e9903 0x321621c84209907) (w 0x321e2f584130ba9 0x10a621984290b89 0x1932644c6bd0f29 0xdfc1324c8b8606))) (q (q (w 0x186c2eb4c8d86ba 0x32460328264991f 0x15b463f843717d5 0x31fe17f82f08adb) (w 0x32561ae8c9386b2 0xc5a64bc3f51341 0xd6264cc71f0592 0x3a42454c9b82de)) (q (w 0x104c53a8c9d8a3e 0x2e5264fc3af0a66 0x328e2b08ca189ba 0x13744b74ca59162) (w 0x25be51a88b118ca 0x3042604cc091165 0x302444e4c6587ea 0x22bc64f896e9813)))) (q (q (q (w 0x1774303496f946a 0x22942388b98994f 0x22b465285230a66 0x22bc4518a3512de) (w 0x329665288ae92df 0x3294291853717ad 0x22cc45888af0c56 0x158426e8c4097af)) (q (w 0x148c4ad4ca59162 0x2f5c4528471194a 0x22c4457862b1146 0x30244b783ab0c92) (w 0x45c1ff495b9166 0xef40878bd292df 0x197c455889b17a7 0xef42604bd78cb6))) (q (q (w 0x13f45eb88129813 0x2f5e177856109ba 0x22cc5eb85371809 0x22aa5ebc95b1146) (w 0x13f432d881317a6 0x25aa5e9c2ef09ba 0x204c4298081021e 0x71c0e281bd0fde)) (q (w 0x226c5e985610aa2 0xeac1d488a30cbe 0x256e5eb895b05de 0x189a543c0eb150d) (w 0x328c45745cf8b9e 0x329a5e9c8b11166 0x1a1c1568bd78b46 0x25744fb83970ce2))))) (q (q (q (q (w 0x1a944df8bbb0e76 0x22c445988af0c56 0x256c32e8bd30a46 0xea42d88c1092b7) (w 0x3016234861697a7 0x147a651c5f318d1 0x2c0748ca58842 0x2e12653c4070916)) (q (w 0x25dc1c9862906be 0x32a645886a50e76 0x1374620862912ed 0x310645788b10ac2) (w 0x26845f585b11591 0x2f0c1c94beb8bd2 0x22742b285cb0472 0x19840a581591156))) (q (q (w 0x2c4439d88a30a1e 0x2eec35284710eea 0x148c2028b9912ca 0x14d4452854b106a) (w 0x2f0e457895b1882 0x14d45e18beb1159 0x22a462089c10a8e 0xe4a5e1c95b0886)) (q (w 0x1a9439d897715ba 0x13744ad88b115bb 0x19744514c418ac2 0x2e6423586369957) (w 0x268437788ad0f72 0x168c11182b505f6 0x25dc33a83970726 0x70440987ef09ca)))) (q (q (q (w 0x1a0443788a7037e 0x26fc4ae85230c12 0x2f0c45886a50e76 0x256c6208535114a) (w 0x2f044b7850e85f7 0x30dc0a8846b08e6 0x2eec50c82fb10a6 0xf84458886f114e)) (q (w 0x22942a588350a46 0x2f0c1778c410a6a 0xbee5e18cab12b6 0xed2235c5e912bd) (w 0x228a29dc53f0a76 0x17cc34b453f8cae 0x11a41fe8afa8c6f 0x13223dcc51d0a3e))) (q (q (w 0x17523f7c4750226 0x16dc1da486f8bd6 0x11a4624876e914f 0x25be2f585fe92b7) (w 0x147257dcc9d0a31 0xdfc34e4bc382da 0xdec34d4c378be2 0x39c1784c418c8a)) (q (w 0x305a64ec35506b2 0x16dc655c605055a 0x1ad437b824a995b 0x14cc6568a34995f) (w 0x32b617d88a50ac2 0x32c64df87b30c25 0x181c1de8565164d 0x28fc32a82ad1156)))))) (q (q (q (q (q (w 0x26fc59881bd106a 0x181e17d88b3115a 0x130c0a584691719 0x181c429810b0356) (w 0x13dc26e8afb0872 0x1b1427f88130a66 0x2d1c64f896517c2 0x13c445188a51152)) (q (w 0x181e45782fb195a 0x19f41af8b6b0729 0x10e4593c6970d3a 0x25b4398860715f6) (w 0x2d1c27b84f10a66 0xbec45488a5195a 0x2dae2d1858e8c0f 0xb1a656c30b0c9d))) (q (q (w 0xebc51a4cb384f2 0x43c3eb4cb58756 0x25945f084c90232 0x1964455889b077a) (w 0x22bc30384710caa 0x181e17d853f05f6 0x309229fc3bd0a7d 0x11c460447d788da)) (q (w 0x1cfa612c7e11813 0x6aa65bc1570a4e 0x10e428c4cb98212 0x17d434c4cbb887a) (w 0xed42f987dc997b 0x181a65fc47f13ea 0x2bea17dc2fb0ca6 0x1b9a303c97f093a)))) (q (q (q (w 0x25fa660c45907de 0x103c57d497f893a 0x331613e82609987 0xae615c86eb0e19) (w 0xed2386c3af1985 0x52262dc9f518b6 0x331e1ee80330052 0x332631882cd0c29)) (q (w 0x332e1da85ef18d1 0x176c666c05d08b9 0x25fa668c419199f 0xf2c22c497f894a) (w 0x21be208886e99a7 0x33562d381fb0b19 0xc5a53eca7d0cdd 0x4640d74cd78c1e))) (q (q (w 0x336e1fe845c99b3 0x117259cc4371671 0x5fc2904cdd8832 0x10e42ff4cdf890e) (w 0xed42db8c1099c3 0x21c61d4887099c7 0x325c672cb6d0769 0x2f8c22f4ce78bd2)) (q (w 0x25525f1c3d30da2 0xf246074ce98232 0x20ce21c883299d7 0x2d0a676cce11821) (w 0xbb41ae48339066 0x189c1a6851c99df 0xd3631e847f0d36 0x162a678c71105b5))))) (q (q (q (q (w 0x120428e43e987d2 0x2f0e2438bc299e7 0x328a67ac6290c2d 0x9245444ca3875e) (w 0x856113821499ef 0x130267cc4710985 0x18ac4ec4cfb88e2 0x33fe4ca835699fb)) (q (w 0x10e426e895f1161 0x117422f83ef146a 0x2cf2680c2fb1142 0x340427888a30fc2) (w 0xbec450845f076e 0x42c2388bcc8fc3 0x13c465088b0967b 0x2f3626e8b3d1146))) (q (q (w 0x13bc62ccc591145 0x2f34650c8af05de 0x204c45287e100e6 0x42c1db8a32979b) (w 0x13c420788a308b2 0x214c26e88a9168e 0x103c52c8a349467 0x5cc1cb851f055a)) (q (w 0xd9c3e3889d0e76 0x22c43158cfd0ce6 0x6f42b084dd1466 0x1cc65081c51026) (w 0x214c4098bcd0fc2 0x22842b081bd038a 0x13223f0c8b305f6 0xd6a519c50b1436)))) (q (q (q (w 0x17fc20c85d1132a 0x28cc23888af1822 0x228c085877d113a 0xedc1e483f1079a) (w 0x228422e845f07fa 0x2f364098a3505f6 0x1c015848d09b5 0x31641e48ca1945a)) (q (w 0xbec4508cb50c12 0x316265ac07310a6 0x1cc65a88af0cba 0x7144298813179a) (w 0x157c0cc819b037a 0x152429b8a35114a 0x1f860e387e10a46 0x330a394c729068d))) (q (q (w 0x1f846034bcd8a66 0x13c42998afa8fc3 0x27046654c07968e 0x32d61f78c0e98b3) (w 0xab433e8c3b0d41 0x27042f986030bfe 0x1f8445484fb168e 0x17cc26e895e8d43)) (q (w 0x1a8445887e1146a 0xfbc64b8c0e9877 0x228461d8cc38752 0x32ca61dc7e105f6) (w 0x2b2422f85d70186 0x16c42dd83f10c06 0x15844e089a10bd2 0x228445487e11876))))))))) (q (q (q (q (q (q (q (q (w 0xfc46554ccb85f6 0x151c6658cab981e 0x228461d85611382 0x30ee3f088a905f6) (w 0x97c0c280e90b9d 0x18a41aa83570d32 0xc5c3388ab10592 0x1b7c38c895d0e62)) (q (w 0x214c60581190dc6 0x173e44d8835114a 0x20d61d48ce71969 0x173c08c877d1139) (w 0x173e44d88a510a6 0x6fc40984e508d5 0x152c291865f0b9e 0x197445185a30ac2))) (q (q (w 0xff42db88b1106a 0x22a44d083f108b2 0xbec4508c3b05de 0xbbc1d48cab0fc2) (w 0xbee17d88a11876 0x158426e86a11951 0xbee3f082fb0a6a 0x17bc34b446b8f92)) (q (w 0x173e5a3867d0abe 0xef460485650f79 0x16bc2e788ab115a 0x228c45785ff0b46) (w 0x2d1c27882ef0be6 0xbbe45484dd09f6 0x214c409810b1465 0x228c0e081c908e2)))) (q (q (q (w 0x195c536853f115e 0x195433f88ab0ca6 0x22b42fa868f080a 0x16dc4d085ff0c0a) (w 0xbbc2b085231382 0xbbe45088a51152 0x1f8a29fc63f0d31 0xbbe23582fb05de)) (q (w 0xc622e7c3fd1465 0x19f434b45ef8e3e 0x1f862f986a18bfe 0x22a427d8b471382) (w 0x20d617d87e308d6 0x204c22e810b0b9d 0x724061847110a6 0x194c53688af0382))) (q (q (w 0xedc1e4867f1146 0x181460785f50d1e 0x22942db89a10bfe 0x22a44e0852305de) (w 0x11ac41a85610a8e 0x101a177c2fb0fc6 0x3ac245446b893a 0x158429a87c88b9f)) (q (w 0xbbe41a82ef05f6 0x143217dc43b00dd 0x3940ea443b82b2 0x9641ac47c98062) (w 0x20d61b289528fc7 0xa9a429c25b06b9 0x97c1ae489d8472 0x22ae1b783929153))))) (q (q (q (q (w 0x22b615782b10d69 0x30ee0ae81610d71 0x32a62a485450769 0x10bc2f34cab8ac2) (w 0x332e1b08392996b 0x340615782b103bd 0xd72681c17d0a41 0x341e1ac8d0585fe)) (q (w 0x2304007800d10e9 0x342e4ab87d49a13 0x856016829d0429 0xa8a684c0091a11) (w 0x96c1ac4d0d8b2e 0x344615d82a69a1f 0x344e0bb811b0371 0x122268ac0a908c1))) (q (q (w 0x8641554d17893a 0xbfc34d4d19960e 0x347601a82aa9a37 0x146259bc4a5166d) (w 0x28c268fc51f01d2 0x25bc5a34a318216 0x348e1b38cfc9a43 0x3496252849d0a39)) (q (w 0x199a693c0b108bd 0x3022694c56f0c4e 0x13023b4c4710ed2 0x2ffa695c5111436) (w 0x34b63298627094e 0x34be0bc817510e9 0x176c2eb8439083d 0x34264608d089a63)))) (q (q (q (w 0x2d22699c2ed06ad 0x2d2622e845f086e 0xfc437386570b79 0x167c10c4d358b2a) (w 0xcc26c81389a6f 0x34e6116821889b3 0xd52106c20d0545 0x180a69dc35901ce)) (q (w 0x155c0d64d3d84fe 0x12843264d3f82a2 0x27422f4d418c3a 0x27d428e4d4387aa) (w 0x351e63288329a8b 0x18526a4c28100d9 0x1ec43094d4b85aa 0x353618182f08f63))) (q (q (w 0x2d026a7c2bb0c05 0x1a8c57b4b41825a 0x354e17f838c9aa3 0xd946a84d5584fe) (w 0x35664ee83969aaf 0x99a6adc0e303b1 0x2ab468c821903ce 0xe4a6aecd1900c2)) (q (w 0x1a8c1b289dd93ba 0xc3c25480fc9abf 0x358612c8c9481fb 0x27725c4c6a31711) (w 0x75415549dd8d46 0x19468c4d6383ae 0x359622f845d07a6 0x35426b3c3650729)))))) (q (q (q (q (q (w 0x2b452d4d6985aa 0x35b60878d5e9ad7 0x35be68082430d71 0x1752571cae30689) (w 0x1722662c5db198a 0xd7446747998f32 0x20426b8c2c905aa 0x176a6b9c81d025a)) (q (w 0x11a430c4d75882a 0x8040fc8a889aef 0x35e62b2861283f3 0xc526bdca930c2d) (w 0x1c141484d7d85aa 0xe842ba8a888e0b 0xd741b388789aff 0x36066ad81d71132))) (q (q (w 0x360e2bf85810bfd 0x361639887150629 0x2a82349c6931959 0x1482656c23906be) (w 0x3940dc4d878916 0x4ac4d24d8982ee 0x32341ab4d8b825e 0xd5c656835c991b)) (q (w 0x122c24f851e995b 0x4e26c7cbd51b1b 0x6e26c8c0050016 0xf3422f4d8b9b16) (w 0x30441f8845e9b27 0x14e461c8d449b2b 0x1cc0dc4c398756 0xb2c1b483429b2f)))) (q (q (q (w 0x1a8c0878d5886d3 0x1fec5be82b31b33 0x154c4da81c1037e 0xe9c3ad84669b37) (w 0x119e2fc869c874f 0x10e44de89a10845 0x19d44af862b0b46 0x1cd44ae87650ce6)) (q (w 0x247c48e84e5072e 0x2d9435186590cbe 0x1fec15981bf16fa 0x17e62a989b50382) (w 0x366c0ff8d6b16f1 0x26d45b285f913a2 0x1aec1e284c48bf3 0x51403b860f07da))) (q (q (w 0x139414989d90cea 0x247c48e823906be 0x258c4f5895d0da6 0x195432d835d06ae) (w 0x2de416487310e6a 0x7fc0fe8b89072e 0x27143518d9b021e 0x6fc5be88e71106)) (q (w 0x26d40e087fb0566 0x7d44e440778aa6 0xba40dc832700e6 0x281c03b88bd0256) (w 0x26d42a981c10ff6 0x15942e340778192 0x26842ee891b048a 0x19d44de85a312be))))) (q (q (q (q (w 0x24745bc84e519fa 0x196432f8663123e 0x24721e2c5530d46 0x2e245bc82d50cb6) (w 0x27446cd810f03fe 0x1cd43cb895d078a 0x2dd41b28d670e62 0xacc2fc8b5900ee)) (q (w 0x6fc41f87fb16fa 0x26d435181bd0382 0x4ac5ac40778aa6 0x24821e2c9b5025e) (w 0x17e648e83ed8c56 0x1a323adc3cb1381 0xb546ab4d9d86ea 0x2de40ff8d9a9b3f))) (q (q (w 0x366e32c865513a2 0x19d42d18c190c09 0x25746cd891f09ca 0x2df415983970e6a) (w 0x1dc0e081bf0ff6 0xa242a989b50d46 0x30666cd891e80ef 0x3064597c6a3165d)) (q (w 0x1a8c1cb873512ba 0x1fec15981bf16fa 0x168c4da85530382 0x36861f883dc9833) (w 0xe8c07880391889 0x2e6c01e8143028a 0x24542c28b35158a 0x11c2a988e71106)))) (q (q (q (w 0x35fa1d1c4e5014e 0x2c8c2e485c5047a 0x51407980f10072 0x2cd41fe8ac50286) (w 0x33742d3891b08ba 0x11c44183a316f2 0x20fc5b28077014e 0x1e5c2728c19037a)) (q (w 0x257459786d30e62 0xacc35183970e6a 0x366c48f81c10ff6 0x26d40df8b7d0aa6) (w 0x1de1f783dc8073 0x34a21d1c59f0555 0x18a432d86270ba6 0x139467e89d9123a))) (q (q (w 0x6fc5be83750cd2 0x154c4da81bd107e 0x13ec2a88560958b 0x19541ee83a90756) (w 0x117c22e8ac5123e 0x271401c84f516ca 0x1a042a989b5037a 0x1c5418c81f50556)) (q (w 0x27440808ba10e62 0x356c5ac80e5078a 0x2d945bd845f0066 0x20fc4e2803909ea) (w 0x2b162a989b5037a 0x10e41ee865518d1 0x108c1d483af0a8e 0x367c5ba835d04b6))))))) (q (q (q (q (q (q (w 0x26f40d9845d123a 0xf144e88101158a 0x13d422f80331ab6 0x26d40de883f138a) (w 0x2d9401c8b7b0aa6 0xd9431489d8958b 0x96c2e98b750c4e 0xf7427283a90846)) (q (w 0x194c32d891f1566 0x2d646ad80e5158a 0x6f441f8033078a 0x117c22e81bf16fa) (w 0xe427a8b6516f6 0xf164e28553136a 0xe4c0fa86c90e61 0x174e35183651ada))) (q (q (w 0x158469685651239 0x1cc424487970b96 0x15bc1cb83af086e 0x96c156891b0846) (w 0xaac154823906a2 0x35ac1e6803516f2 0x174c5ba8a0702ea 0x2df40de883f0d46)) (q (w 0x11741fe845f037e 0xf140dc814b16ca 0x2dec4e2855309ea 0x20ca2e9c9b50072) (w 0x196421b84390d3a 0xaac1a7825b0846 0x281c6b583cd006a 0x1b260dc845f08ba)))) (q (q (q (w 0x2dd41b286a30725 0x174c45e86c9107e 0xf140de89d316ca 0x2dec4e2855309ea) (w 0x1542562c9b50072 0xfbc21185611342 0xf746d083a90756 0xd1c11c82ab0422)) (q (w 0x1c562873112e6 0x1b245ba818706ca 0x6e40a585d3117a 0x6f441f89d3078a) (w 0x2d945bd845f08ba 0x154c4da803909ea 0xc946c84211938a 0x18c03281b90556))) (q (q (w 0x271427a845d0422 0x154c5b2803916f6 0x26f201cc9b5037e 0x1a454442118d2e) (w 0x159430a406780ce 0x13d62db85fe878b 0x174e2eb84390bb5 0x1b2604180910fd1)) (q (w 0x1b2442d807f0fed 0x28de51b82ee938b 0xa5a544c3bd08a5 0x2444b547098e12) (w 0x2dd608c84c2958b 0x175a599c4131665 0x4645ce4b9b8bda 0x15840cc85509833))))) (q (q (q (q (w 0xd9c58e86a4988b 0x92c35c8700963b 0x3400487409a5b 0x2443c4d6d925a) (w 0xa8a6cdc8d7001a 0x3400481d703aa 0xa8c02d8c3e9b47 0x3c6cd4c3f854e)) (q (w 0x14b434e88ca9b37 0x5e41ac4da58a46 0x36a669d8c3e9b4f 0xd626d1c00f1b45) (w 0x36ae1288da99b52 0x36b628a849f0919 0x218c004800d0e5d 0x19326d7c863001e))) (q (q (w 0x1a746d8c6990956 0xc7618e83549b67 0x36d608d81750371 0x36de05280ab03c9) (w 0xaa412980ab03ad 0x14826dcc2bb0546 0x197c2454dbb81d6 0x36fe5758d309b7b)) (q (w 0xa8a6e0c30506a9 0x30da6e1c22f0452 0x17c61bf85f11b62 0x122261bc37f1939) (w 0x2c943264489893e 0x2c962fa8d4e8c9b 0xd626d8c0ab0371 0x37026e2c251160a)))) (q (q (q (w 0x8a41504dc185fa 0x19343254229845e 0x192e2f686028543 0xf2326c5e90c01) (w 0x10142274dc7821a 0x37262028450889f 0x36c26e5c06104cd 0x29a45a04db18262)) (q (w 0x5f46d881d7090a 0xd62534c25b04b2 0xbc0dc4b4182fa 0x2ca447f4dcd8262) (w 0x202431588049653 0x3746315891c9b9f 0x22e26e9c63b0d31 0x15944614dd5877a))) (q (q (w 0x376612d8d309baf 0x34a26edc25b0bb5 0x16843334ddd8cb6 0xea41d585509bbf) (w 0x378632d856e8aa3 0x3a469d862704b6 0x14542444de39a66 0x379e313865d1bcb)) (q (w 0xaa26c2cd850721 0x36ba6f4c02b0062 0x2e6a6f5c2bf0576 0x8bc3004ded84aa) (w 0x25c04e872e9bdf 0x17a46338ae49be3 0x37ce4e0869c98cf 0x1d562aa84050ea9)))))) (q (q (q (q (q (w 0x37d6322837b0d31 0x37de6e08a0f14f5 0x37e630285b71381 0x9926fdcc4110c6) (w 0x37040e580610582 0x152c33f832f14f6 0x37ec2fe89c109f6 0x19146208df50bd2)) (q (w 0x8bc33f4dfb90c6 0x16e42ff86050d1e 0x37f643189c109f6 0x15826ffc5b90c09) (w 0x17cc5a34e019bfa 0x19e4702c6971c07 0x37f44318e011c0f 0x28926fdcdfb1b5e))) (q (q (w 0x1c5c5498619170a 0xb542f4831714a6 0x21a434c880d021e 0xc14197885510ba) (w 0x19fc32c86570ca6 0x191432a886510ae 0x38262f48698944b 0x16dc705c9c10ac1)) (q (w 0x38046d78a251c1b 0x19ec512cdfb10c6 0x380634a85fe9bf7 0x38043228e030d31) (w 0x37f46d74e0190c6 0x37ee6fd8a251c02 0x37f633c88631c09 0x2892700c65910a9)))) (q (q (q (w 0x1daa512cdfb1bfa 0x101442f4dfb8e16 0x380e202850e9bfb 0x162a702c1730a39) (w 0x1ec42c547878f0e 0x383e1c1869a8f63 0x25cc1498049068d 0x171a708c24512c6)) (q (w 0x13945fe4e13848a 0x385620a845c97fb 0xe261c481ed0715 0xe2e2b2897b0fbd) (w 0x205a4bdc4711465 0x207270bc8df09ca 0x205270cc8150cca 0x1d1a70dc8c909ca))) (q (q (w 0x180a70ec81109ca 0x5ec0ea4e1f850a 0x1741514e2182ee 0x35960548d649c47) (w 0xaa2711ce230551 0x3652712c233045a 0x108c22e4d958752 0xd72714c3a91c4f)) (q (w 0x29452a4e2b853e 0xd6412c8d5a9c5b 0x24445c4e2f86ae 0xb24314830e9c63) (w 0x63c1a2868b01de 0xdac36c872313ee 0x38ce32383b481df 0x21d271ac4ef166d))))) (q (q (q (q (w 0x2ba208dc11b0242 0x15f457541218afa 0x15c62be857095d3 0x1a4a01cc4b30071) (w 0x3a46d646938956 0xbee02c82fa95d7 0x34da2fdc5810bf5 0x2846f84d37806a)) (q (w 0x46e091811a9b5b 0x22225e3c557178d 0x1a9c3954889801e 0x2dd62ad8b748e57) (w 0x2eca67cc55319f1 0x15543f64bb38aaa 0x318e2ab8c628fdb 0x30525fdc55d17f5))) (q (q (w 0x155c4c84c158aaa 0x30262aa8c089be3 0x22aa3f7c55b0fdd 0x156c66c48ab8d4e) (w 0x362e4cb8d8a99b3 0x17c26bfc1d31afd 0x154c61445f183da 0x1b0635386c09853)) (q (w 0x309263bc65718ed 0x146b24c258aaa 0x2d262528b489acb 0x30e2696c1cf1a59) (w 0x1a9c5ca4c398766 0x31f62ac8c7c972b 0x26ca601c3a91805 0x1aa453749b38d4e)))) (q (q (q (w 0x1da62aa876894df 0x28ca695c5531a55 0x14e41a64a338aa6 0x14e62ab8b3c869b) (w 0x266a0fcc1cd03f1 0x156c518499b8aee 0x2cf627b8c069463 0x1f2a603c559184d)) (q (w 0x1aac4af47cb8aba 0x2ec63558bb092bf 0x4de09b80070275 0x378a09dc55319f5) (w 0x2c6b042ed85da 0x2e662aa8b98984f 0x317a5f5c3a917d5 0x1aa458e4c5f8d52))) (q (q (w 0x25ee2a9897a963b 0x2b22626c5591899 0x322a67dc59d0c46 0x145c2114c8b8c3e) (w 0x235c6cd4d6180c6 0x14003818291af 0x378e16086049b37 0x238471bc37514dd)) (q (w 0x38ee2b2858c9c73 0x34e260fc005183d 0x99a2ccc0350b32 0x38f61518e2304fa) (w 0x16f271fc3a90f85 0x7d41544e418cb2 0x1e042b44e4380e6 0x15fc2c086009c8b)))))))) (q (q (q (q (q (q (q (w 0x240c1de893c9c8f 0x7a433182169c93 0x38fe71f85bc9c97 0x349c726ce2907b9) (w 0x3946032845c9c9f 0x982030c061187d 0x9862eb85d500ca 0x364a257c4af01fd)) (q (w 0x4bc6b14e53815a 0x28044fc4e558256 0x2cec0588b3500ca 0x395e2388d2a9403) (w 0x396605780a90e5d 0x1a6a72dc0af154d 0x3c6b14e5d870e 0x83c09783269cbf))) (q (q (w 0x3400787469cc3 0x6e2731c9310012 0x18ac4894e658256 0x172a734c90f1ccf) (w 0xeac1ed4e6b880a 0x39be12d8da89cdb 0x1c2738c0e10309 0x28c0634071887e)) (q (w 0xaa42b9845e9ce7 0x39d602d80b48ae7 0xc9a73bc0e106ad 0x85e00380e1042e) (w 0x32f273cc4710c25 0x2d12150c5f50542 0x14b46144e7b8a92 0x18ac49a4c2982a2)))) (q (q (q (w 0x76a73ec931125a 0x15f4004800d001e 0x3a0617088889cff 0x2472741c00f03a9) (w 0x32ba742c8490a5a 0x1bbc3964e8784da 0x128c250830e8ddf 0x1cb631588c88947)) (q (w 0x2a444344e89918e 0x3a3607583569d17 0x6126f0cde10c4d 0x3a3e69d835900c6) (w 0xd5a748ce1b1175 0x19a6ddc17f1b76 0x6440c780f101e6 0x3ce0b9851e81e3))) (q (q (w 0x3a2e32f86591d15 0xa9a5eac41b17a9 0x198c5644e938582 0x3a5e2728cf89d2b) (w 0x3a3a74cc5010ac1 0xb841aa4e8f8a2e 0x38fe71f86049d37 0x216a74ec17f187d)) (q (w 0x10543734e9f877a 0x1a4c2af867e9d43 0x139408789708d27 0x3a8e16a831692e3) (w 0x3a966e08dc31cfd 0xe52753c37b06ad 0x2e0c5e94ea986ea 0x14d41da8eab8796))))) (q (q (q (q (w 0x19845be85310a66 0x208c6714ead9046 0x1eb467786669d5f 0x2a8411c8245102e) (w 0x1f9475783750566 0x2b405088131022 0x20b435180730162 0x209c40e855b101a)) (q (w 0x145c20a84171b2a 0xed429b880b1d5a 0x14d429988230a62 0x27dc591868c9d5f) (w 0xdd415983950e66 0x204c1f880a10fca 0x3abc59d845908ba 0x14dc40586a30a46))) (q (q (w 0x14cc4118531076a 0x156c4068535105a 0x29c43954b23903a 0xd5c1ae835f0472) (w 0x20ac31589a9102e 0xac6ad8e190cae 0xff45a58517082e 0x202c291845908be)) (q (w 0x12cc29a882d0a6e 0x209432e88290aca 0xf245c188271d5a 0x208c29883b51646) (w 0x195c5be49a98a66 0xacc4d94a719352 0x18ac71b880a9647 0x20ac32e8829037a)))) (q (q (q (w 0x2df42918a711697 0x26a440f8557101a 0x35663518d5894e3 0x1cc4098a5f1c31) (w 0x7043f2845f1a4e 0x29c441689c10792 0xe45be8557101a 0x209441189a9103e)) (q (w 0x195c5a549a99d5a 0x14d4406882d103a 0x206c5b185590aba 0x35ca4d4c5231352) (w 0x2042538c4b30262 0x24411800d001e 0x243ae4b4b9046 0x2d8e494800f001a))) (q (q (w 0x75a6b9c2511a75 0x21f270cc00f0012 0x23e4007800d0012 0x23ec0ff88b89d5b) (w 0x3ac60a7883e9d5f 0x264a759c1ad1be2 0x24623ccc2450f32 0x58c75849938aca)) (q (w 0x384c58983149d63 0x10143be4b1383fe 0xb542b28b129d6b 0x10ac24b87929627) (w 0x18541f382230b5a 0x16342c885cb0c32 0x15941228b130522 0x1c6c57f8979138e)))))) (q (q (q (q (q (w 0xb5418a87171526 0x20c47f479383fe 0x464084881c9d6f 0x1b0e0ff86c29d73) (w 0x3aee45a82451189 0x140168267054d 0x5640b1882e9d7b 0x15542ab885a9d7f)) (q (w 0x3b0e0a888389d83 0x205c42b810b11a1 0x205408588ba9d8b 0x4244124ec79d72) (w 0x372445c4ec983fe 0x340084dc9918a 0x3c004873c9d97 0x35b2766c925001a))) (q (q (w 0x7fc49d4d6d801e 0x46445a4ecf9192 0x3b4632e865f11a2 0x3b4e1de809108a9) (w 0xe4276ac1190631 0x8e41484ed78e0a 0xd14027824c9db3 0x4a40eb4edb8686)) (q (w 0x2444c54129823e 0x192625386489317 0x11441de8405126d 0x1aa45ee4edd88a6) (w 0xcc47564edf8ef6 0x6fc4e74331865e 0x3b8e25385009dc3 0x2f12394c7290a1d)))) (q (q (q (w 0xaa25e2c8bb1d8e 0xab43bd4ee58416 0x3b9e22c83f10c0a 0x21744da86df1321) (w 0x3b9c0de89050e62 0x264622e80730a6e 0x3b7a773c6a90d19 0x17744c8883d06d6)) (q (w 0x158429182ad18f6 0xed41f8860507de 0x3da4c8c90908b2 0xd1421d82f70932) (w 0x1b643918a19031e 0x269409f86e10192 0x1cc05481cb1d66 0x23cc22e87650146))) (q (q (w 0x23941fe84050806 0x24140b189b5120e 0x3de0c583e110ba 0xf1c2e2856505b9) (w 0x72421884351d72 0x1ae5fd87f900d6 0x1ac04980b9071d 0x1b2c36687130e9a)) (q (w 0x1ab435986b90d76 0xd1400b82f70196 0x2bfc6f8818f0322 0x260c36e86c71356) (w 0x1df43bb87730e76 0x21fc47280f70a1e 0x90442e890502c6 0x243412282ef0492))))) (q (q (q (q (w 0x1ae29183e1136a 0xbbc2a580f71079 0x1b843918347048a 0xff422e80731be2) (w 0x24140b1840511e6 0x304429189b510ba 0x303c1f883ef0ac2 0x2434482840511e6)) (q (w 0x1fc42e40938752 0x32e3d385e48173 0x176a07bc36f1825 0x774102413f8836) (w 0xb546be801d1db6 0x63e4b987151d46 0x31420eec01d0409 0xdec44042dd82e6))) (q (q (w 0x39a46a542f786fe 0x1cc22f43c7921e 0x10d62438afc8863 0x336a24cc09d14b5) (w 0x27c4e745e580e6 0x25452a46cb8146 0x1c4e57f85c68d9b 0x347a3d3c0a9054d)) (q (w 0x2bc5564a55882a 0x314620a87649827 0x1c4a04bc0971549 0x57c3564cdb8472) (w 0x1bb63768c7482bf 0xe4a63ac6a90725 0x1aa46154edb8e62 0x14dc41e4ee986ce)))) (q (q (q (w 0x2ae40a5814f0a3e 0x3ba44e789b5082a 0x2ae6486823910ba 0x1cc463ac36718e9) (w 0x243c16a834312e6 0x3bb60e2883c9dd7 0x3bbe15f82bb1101 0xfd4778c5130ac1)) (q (w 0x300c1da89911822 0x30ac4e789b508fe 0x1aa41b386811212 0x7b41334ef38b7e) (w 0xeac6ca865100ba 0x273c4da8c0310a2 0xd9c34089091856 0x3bcc31388d10d52))) (q (q (w 0x16fc32d86530ade 0x8e477588d11572 0x194646883671176 0x2d0c55ccc7b08bd) (w 0x1b9c1d589909dd7 0x3bce05789a49323 0x3bd62f584110bb1 0xa9c30280af1a71)) (q (w 0x26d462f82ad0546 0x3bd677a8991082a 0xd9c77a89cf1855 0x3bd6486865b0d52) (w 0x1ae437c8701031d 0x104c2ec418f809e 0x68c1a244138bd6 0x25cc4b681a39d46))))))) (q (q (q (q (q (q (w 0xb541b386a90e2a 0x10544da46f9921e 0x1be476d4ef7939e 0x22ec42e83670d52) (w 0x3be60a78eec8df3 0x189a77acef50df1 0x148c2898a6f0c52 0x264460883f50ac2)) (q (w 0x1a044848c0310a2 0x3bca4c8c56f06ce 0xfbc660845f082e 0x3bee4848c03076a) (w 0x194c4c8c5bf1321 0x1aa461589cf136a 0x3bd677a865b06ce 0x158277ec53119c5))) (q (q (w 0x29bc26e8eff8a46 0x243c3408e6919fa 0x1c544b981a29e03 0x68e6158edb05aa) (w 0x23443288ef50df1 0x3bd60de8b768ca3 0x8e41558b071a6d 0x27e2781cef5068e)) (q (w 0x3a8c1a281010296 0x3c1616a871512e6 0xd0c067801d031d 0x25cc7518d7d068a) (w 0xb541c987310e2a 0x349c70a8f02831f 0xe4c39889730162 0x349a781c3670d52)))) (q (q (q (w 0xaac68c8f07806a 0x3c2677a83470472 0x2c41b389731322 0x3b6c781890d0ca6) (w 0x234432883670d52 0xf0403380c09323 0xab466a858b0892 0x257c30185630cd6)) (q (w 0x18a431a85dd0c4e 0x14dc537868d107a 0x324243851d0a46 0x2943fc89a513ae) (w 0x239403986cb0156 0x182454d887f120e 0x1b3c39989f70f06 0xe4c398896d0e6e))) (q (q (w 0x13a43a444498d52 0x9dc2f1803d09ce 0x1aec35682ad0d6a 0x80c0fd82a900ce) (w 0x6e408089dd03ea 0x1ccc0a5834102aa 0x1aa41c987350da6 0xf616982cb06ce)) (q (w 0x13744ec862901f9 0x5dc07785230ac2 0x89c15d81b91102 0x8e415582a71566) (w 0x20f41c4803d068e 0x6f43fc881d066a 0x241c47281c11dc2 0x2a6c329868110fe))))) (q (q (q (q (w 0x112439989730c12 0xe4c398896d16ca 0x242c4c888f30d52 0x22ec46883670ca2) (w 0x4040a581b8807b 0x112401e8317068a 0x2d944b9871511e6 0xd9c1c9873112da)) (q (w 0x242c46886510d52 0x1fe201ec9911176 0xab46f440ef8382 0xf632d803c81fb) (w 0x2d1c2ee8eff0d19 0x5564848c9f0bae 0x243453385651aed 0xd040aa86668683))) (q (q (w 0x52c11c81b9014a 0xd141a18b650202 0x25b478289f71d46 0x1ccc38a897314c2) (w 0xd9c35483930e62 0x242c45d890f05aa 0xab415341559592 0x55446843418472)) (q (w 0xd0c2e083c682ab 0x1ccc4b98a6113ee 0x23940c783930e62 0xb541b386a910fe) (w 0x2a5c34084bf121e 0xf40aa85850512 0xf632888d11176 0x25b45b280b11e11)))) (q (q (q (w 0x2d944b6415592e6 0xd1c039889c831f 0x1cc1544449835a 0x13a60fa82a2897f) (w 0x11264c186c70891 0x2aaa2e0c3af1799 0xa9c154823903ea 0x194629689048bc7)) (q (w 0x227645d8ec715ed 0x22724c8c1150d59 0x3b6a44ec3670d52 0x53c5404aab92e6) (w 0x22740e2883d1503 0xd9c354803d0592 0x93244ec8d110ba 0x148c2df868d04de))) (q (q (w 0x2694075851d14ce 0x27e437f80ab014a 0x7408086b30372 0x2ddc0a98315062e) (w 0xa2443f88e5107a 0x6f4027814b0592 0x25cc4fb83450686 0xe4c39887330e2a)) (q (w 0x1aa401e82c91176 0xf644e88d106ce 0x54e1c183851101 0x2a321c2c5b30c99) (w 0x1a5c30089110c52 0x1a5430147dd8fba 0x27042f4806a913b 0x18fc34d8699170a)))))) (q (q (q (q (q (w 0xd9448482bb1102 0x2eac2b0406b907a 0x242434b85f3151b 0x1aac60b4af78c7e) (w 0x14d44da8a9b179b 0xe1c156860915ee 0x24c3944af784fe 0x27042f48905136a)) (q (w 0x1a6c34c8b850a46 0xafc03588810c7e 0x53c1b289090576 0x242a035c85d107a) (w 0x2bdc03540938cb6 0x23440e2803d1226 0x1ca65c98bb280d7 0x34e2224c4490d49))) (q (q (w 0x17a471e8af7805a 0x194c30286030ae6 0x1aac54d45738cb6 0x2fec36f87310726) (w 0x244c304857311e6 0xd940e487f9007a 0x21740e2883d029e 0x54a035c06b11a2)) (q (w 0xafc4404153857e 0x1a7434d82830c7e 0x244c2a581530ae7 0x1cc56b834682a7) (w 0x25cc65c81a91ab2 0x53c1c787310dbe 0xab40a9883d06ca 0xaa20a9c8bb10ba)))) (q (q (q (w 0x25b44e78e231de6 0x24145e1831903ea 0x1cc436f871512aa 0x22ec42e8ec70726) (w 0x1aac329891095af 0x3b1c0a9835f15ae 0x152c468881d10ba 0x262260bc03d1226)) (q (w 0x158269ccbc1067e 0x26d432d8bc31df6 0x1aac56b8d39139e 0x1a6c31d863d1222) (w 0x22ec489854b182e 0x207442e8ec702a6 0x2b5e468803d00d6 0xc64274c23909d1))) (q (q (w 0x1b8c3918719068e 0x390c6af4c178dc2 0x53c60b8cb90352 0x54c56b883d06ca) (w 0x2344035881d1d8e 0x1ae42e803d1176 0x1ad231cc4970c71 0x2a0442e4ad78de6)) (q (w 0xd9445d890f05aa 0x244427f85609503 0x71441e8a810d56 0x243a540c8d100d6) (w 0x22ec46882d500d6 0xab457a838e982f 0x2bd645d885d1d8e 0x2bd45ce80730bc5))))) (q (q (q (q (w 0x22ec42e8ec71aa2 0x14743148c048bc7 0x2a4c4828af5970a 0x2f1438b814b02c6) (w 0x54c5c4890f1d46 0x21747638913055a 0x178c1af88bb103a 0x242c10982a482a7)) (q (w 0x26942b280730472 0x5b448681a90692 0x146420b84150296 0x255448289cf0a3a) (w 0x31245e242a590ba 0x185430b8469054a 0x2554482869b0c52 0x1c5c36287231526))) (q (q (w 0x1ac4878ea30e3a 0xd7c1b2883d02a6 0x23445408ec70bc6 0x217401e89131176) (w 0x53c53f406b982e 0xa96156838e82a7 0x18122f1c5351369 0x37e448846178b6e)) (q (w 0x54c15283930d56 0x2174484854b107a 0xd942a5883c82a7 0x234460b806b02a6) (w 0x6f4035c03d1226 0x54c41a883c82a7 0x1aa152c2ad11a2 0x36442104a7f837e)))) (q (q (q (w 0x33da540c51f0372 0xd1c00982d30482 0x2a040a589d7068a 0x36dc77d85a711e6) (w 0x55426e84870cea 0x24346f08561093a 0x24442f485f3054a 0x196c32986971216)) (q (w 0x244c43f890711ca 0x1cc44b9806b007a 0x22ec1c7873512ba 0x234441e836514fe) (w 0xbfc18582f3055a 0xa9613f8153070e 0x29421c85e90841 0x4040dc86970a3e))) (q (q (w 0x3c14751814b16ee 0xc2c152890f0f12 0xf4489827f070e 0x1cc44b9871500d6) (w 0x20f41b288bb071e 0xa9615688d102a6 0x1e240a58af516ed 0xa942b9890f05aa)) (q (w 0x29844b9803d1226 0xd9445d838f0e62 0xab44688153107a 0x52c3dc8b76854b) (w 0x242c48787890aca 0x1e5c4b986550ca6 0x2204633890d14c2 0x1aac48882bb057e)))))))))) (q (q (q (w 0x244c152883d06ca 0x22ec1c78731007a 0x23440a9883d06ca 0x7a410c42a5855a) (w 0xa1471e8ebd070e 0x244c3ee85e90617 0x196c1528153007a 0xd941c9873512ba)) (q (w 0x15ce4688153107a 0xb546be84e90685 0x1c544b98573121e 0xd9445d83930e62) (w 0xa944688153107a 0x24443ed89d889d3 0x244c34d86290c76 0x54c41e8365007a))) (q (q (w 0x2bd22b9c4e911a2 0x3c143c48b650296 0x1cc44b98a6112da 0x15cc48782d50726) (w 0xf448988bb09d2 0x54c41e836500d6 0x19dc30044e991a2 0x2b9418545738d22)) (w 0xc2e32a85730d2e 0xc2c34d86790ac1 0xf448986ab1222 0xa9627482a502a6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(28,14630510679),(30,7896044233145682206806),(33,4381495706021261461097490666356870),(48,792729752087707787),(51,16616688715103144019930474951534026758),(53,7896044233145682477142),(56,1067447680156934282),(59,1035947225669755014),(73,133605024907350),(75,120410415964299),(92,7895918079570966880271),(101,1819514179955556396),(119,117658415185936),(120,3166841946425577600608726120151796729356886022),(121,990912328102273181),(122,16616688732438838669006218255830958086),(123,15089999657227509891106),(126,96217401974833),(141,716156463526002742),(144,2040035),(148,968367938397724810),(155,963870386419859607),(157,12618090910408166268998),(159,1058470171944239243),(169,7896044233145682468950),(170,562184689880364344918301000142562810888251),(175,963137300016918435382201303046),(199,1860106507234427008),(209,4722884429816101527583),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,10847144907794660253719),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,194621209362531),(252,2089335797133173826439968242941962),(258,10847144907794660253702),(259,10847144912192706764806),(262,1040428282691272873),(264,73753182850606949716688991),(266,100067437764751),(267,569508035411287266775788642451),(268,1035927981128999046),(269,1035927981531652230),(274,15975348768584749072392),(276,833262149740863630),(293,10994520702001000833034),(294,10994736874783114616842),(295,10994736881380184383498),(304,8707921672960638042284),(305,1053944579064430763),(306,1053937981860438154),(307,1053944578930204810),(315,126034501461787381667807244),(336,9335169527058145902765),(338,8117531265019256627286),(348,247603725700719154157431570448),(365,11289668611578937106450),(366,8670960626971927077021),(367,11289920815357093109778),(373,1094477526070542490),(374,9003105586046356021395),(375,11677712430),(376,1089971177462849682),(379,9335016375533689962582),(381,111611974123661),(398,846779546699489450),(408,9187406391946964574286),(410,136351858475160),(411,175930450763793),(416,96216797290539),(422,9335147000265996673211),(436,11585118260682304167978),(450,1139539913844588713),(452,138551150198940),(453,38689869460746878073749542),(465,1040440927074992270),(467,30226244908204568443682882),(481,12027664488512367419398),(482,13651113095330943262770),(483,7505115548278825726657081645686839),(500,13208332681419164295238),(502,9298140864396686942298),(511,2028466290842674116885172300431366),(515,8634067138824709456076),(518,12175328519691929477130),(521,129207314784426),(532,1630361895557636173),(536,13893156879),(538,1094495670428459155),(541,104575551798932480008347677),(548,435807789055851851014811672602),(551,100949253964441708053258310),(563,1139531665762648237),(565,70730278001255868624650444),(572,12470404365078758055954),(573,12470512453668838203410),(580,995415378779332754),(588,127007485730951),(593,7859263338288086687922),(599,1103480874954039442),(605,36574286205933822939684914),(607,96768768655375),(620,896316391606640786),(630,68916704763853643288092819),(634,16712040649),(668,34759975017706601956188174),(669,1026942225773822109),(671,1139544312226742453),(679,1139536064882999453),(680,1135028616763613340),(691,194620672491619),(692,194621209395299),(693,16242262243),(694,73450951463264434129682638),(695,15705358563),(696,1859799),(716,128106460790951),(725,1621353597059530792),(726,1621361843598065704),(734,1117020816129196200),(736,1089991520709894349),(743,1089988771796639923),(745,129207784546474),(751,20771398481735503198137239968799850530),(753,1139532216122196063),(754,13892149263),(755,1639378441399271468),(759,238047958712342),(760,9335169527061300076717),(764,9298249004114326233178),(765,1135037413930541228),(771,599234011523580212577161568458),(779,16711753904),(795,139104597278925),(796,13724936103172250427444),(804,1135043461982863577),(805,15772025005),(806,139103993397424),(807,1135041812513849524),(808,8043744255183340355613),(841,9187568547375361794232),(848,1139547610761887961),(850,28992077918),(854,14351864145614343323654),(855,459414444951658547),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,2312442300355490579888528234397714),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,21476286592),(864,4612231017210325958685),(865,3837386676579804241942),(866,3514655),(867,3547451),(868,711647911263723535),(869,963866537256673375),(870,842269899086766219),(871,3481873),(872,127008023109834),(873,3449113),(874,3547417),(876,3416349),(877,3514653),(878,3547421),(879,3383583),(883,1035945575932575944),(884,16711909591),(885,14499591230488700059682),(886,269902968788123804504984715298),(887,11695686131284848214050),(888,3187043),(889,3186983),(890,990912328437547147),(891,3186987),(892,73147908112890614747152443),(893,14647165200672710262850),(894,3318099),(897,14942313105852063088706),(898,1445681871819456550),(900,4722789847075960176654),(901,3547439),(902,8929215044004330725581),(903,3186995),(905,1914089222441812010),(906,3383607),(908,3449143),(911,3547447),(912,1058466322848465038),(913,3416379),(915,32644945174212514352021530),(916,86744375574962615928217629),(917,14020088512500852293692),(918,9150404784419448447030),(919,711649014735487006),(925,3547457),(926,1035908187906162790),(927,2028448957264014187361744988487686),(928,1089951383434608754),(929,702641815480746012),(930,7895994680903249608782),(931,1116972981198831736),(932,15052993570294320398402),(938,4722848418062922276878),(939,576527279736995928),(941,9335092958170114023623),(942,1053922586415644778),(943,12507189738243388162054),(944,2810177),(946,13893189767),(948,284757342233196325944452268058),(950,3383643),(951,1288077325875011610),(954,3514715),(956,136355885326525),(957,175930249535536),(958,3394610777814538117142),(961,3383655),(963,1508763056686776390),(964,11585073225236054728730),(969,2434173910989802242703662124556335),(971,3383659),(972,32644945066125572801159182),(974,2974043),(979,932341891634380939),(981,4722762847470307696671),(982,70729798241776068778418319),(983,226507985641489),(984,35063091988392191936053318),(985,3449203),(986,287236849347507371761057022026),(988,7505387898412236316570225952514146),(990,1544791853705740358),(993,1135037413930401964),(994,14765695187),(996,116009685147786),(997,316940156329556390618482655263),(999,15906570445),(1000,109412615340170),(1003,2332724719933924086383570313297926),(1004,11807051209948192047150),(1005,1802329),(1007,28455207006),(1008,1139547609688121549),(1009,846779546028163211),(1014,100949254004974105169363023),(1015,12618090908207934595091),(1032,684627416971264024),(1049,76171477274750969888465096),(1050,576512433309745181),(1064,76171477274750969888473288),(1065,1058448728716075162),(1079,129207784562893),(1080,1058472370632253645),(1082,819735405792378934),(1084,837749804301860922),(1086,927821796849270862),(1088,963869287847886934),(1090,981864992377716826),(1092,1026919683100868776),(1094,427891996339093533),(1096,175930450862109),(1098,14832738480),(1100,1134987379708313724),(1102,139103053521072),(1107,1121524415622447308),(1108,1058448728715903115),(1109,175930250043445),(1110,14315123789751940145186),(1131,837768498281513018),(1189,196819561537603),(1190,1612398074985767010),(1191,2941249),(1192,2629919),(1193,70375052902448),(1194,1288079525166702614),(1195,29059186736),(1196,4722789847624977661966),(1197,86446313656174570914635807),(1198,3449209),(1199,15838683224),(1200,576527280542384176),(1201,3383599),(1202,28723642462),(1203,23287824478),(1204,4722789871266356781078),(1205,576512431430483982),(1206,27717009502),(1207,15772483789),(1208,38690090808156164995727385),(1209,3383611),(1210,563016481660141597),(1211,576527280542302296),(1212,3481959),(1213,34760011924705551143452694),(1214,1855553423341944936),(1215,1058466323519676623),(1216,1058449279075893423),(1217,3547423),(1218,1058448728514674830),(1219,11142297321521979711530),(1220,576512433041326102),(1221,28412671562706054902177814),(1222,13892698183),(1223,11806898077663377440827),(1224,963137299869344482792256454666),(1225,8486484121854260568154),(1226,1094477525801844870),(1227,968374535870169230),(1228,175933739761724),(1229,2454431560583041301546289728946210),(1230,1364642366220353550),(1231,1445688469694529562),(1232,16980467944),(1233,139103993348298),(1234,963850593868234838),(1235,76168193357941247314985006),(1236,121506236194840),(1237,3481935),(1238,138549069357086),(1239,3514703),(1240,25569501213),(1241,4612231017210325631005),(1242,119861130018911),(1243,707150362641645626),(1244,2580767),(1245,316950433268988321034756644893),(1246,1135026967227105375),(1247,28186771550),(1248,139103523545288),(1249,1139531116141191322),(1250,927828394320977935),(1251,3481903),(1252,427867805673725966),(1253,968387732895359118),(1254,1135024764445753439),(1255,117661569892447),(1256,981902378725531702),(1257,125908712865887),(1258,71032878431571747421151432),(1260,66528238829628),(1261,2629943),(1262,427874953640329238),(1263,188569935560726),(1264,157783609884694),(1265,16980418780),(1266,3449175),(1267,2810143),(1268,28413003779752411055472662),(1269,3383639),(1270,3088727),(1271,157783609982998),(1272,4722789847626051534862),(1273,1544761063621574670),(1274,1139536064883155144),(1275,3416445),(1276,932341340804694166),(1277,932341891634380959),(1278,14315123807345938333762),(1279,16980418748),(1280,932345739924988043),(1281,990912325216264334),(1282,986391133402873998),(1283,842260551895662682),(1284,1058448728581857446),(1285,788217356300238987),(1286,842269348257251467),(1287,1053937981860438171),(1288,1062978718233223343),(1289,1400652473420890154),(1290,1094504467595583658),(1291,4722636725238720937998),(1292,3416411),(1293,2842967),(1294,136350046101534),(1295,1135044010932404326),(1296,136353804197974),(1297,1121524414682021974),(1298,1139547606466412574),(1299,1135011022027186332),(1300,1544791853705510950),(1301,963865988372881454),(1302,7637843854910089724038),(1303,125908443971679),(1304,3247018808625449869326),(1305,27808651550416138681237526),(1306,918844286824349742),(1307,113261375897646),(1308,990912328639307915),(1309,8486484121853924925523),(1310,138548934582331),(1311,68725785362461),(1312,1035930179346415677),(1313,1089973374874959933),(1314,1135002774078464046),(1315,1135035759427665981),(1316,1117012564959494239),(1317,1117005967889727583),(1318,1117010365936238687),(1319,932332543839166510),(1320,8633787858466026315806),(1321,8929278060856559296542),(1322,1058466873409659027),(1323,8486340030308973068315),(1324,14564270256),(1325,127007485706375),(1326,1860019635412615194),(1327,3800457151388491849742),(1328,3383667),(1329,12416581801),(1330,118211392684167),(1331,8634062630277010899082),(1332,8080642281020750913695),(1333,846779546565034131),(1334,833263249520951440),(1335,68727262117948),(1336,7932816107608877383704),(1337,309517654766519300482801418300),(1338,129207314825421),(1339,14429339750),(1340,7651246166),(1341,102816753819802),(1342,14056995511447220715608),(1345,4722884429816101527578),(1346,8633918497494601515146),(1347,1053958323832209555),(1348,100949106390486919353589774),(1349,2170465435547780508135207559380998),(1350,125359091187865),(1351,6862832853051513225232),(1352,9298275992726473170974),(1353,3416435),(1354,70730241089747271422206090),(1355,8053899350),(1356,16711041110),(1357,8053997654),(1358,117660026028118),(1359,7651115062),(1360,4722636725238720970766),(1361,37782437010069385881198606),(1362,120410415939723),(1363,113809588076679),(1364,13651153631026661179442),(1365,21140340796),(1366,8633913992245169733770),(1367,986391134678106271),(1368,21476384896),(1369,8486322025257252348046),(1370,576493741612023834),(1371,576529475739926554),(1372,129756265259150),(1373,9150422825756194070571),(1374,990912328639144095),(1375,11142297321521912561678),(1376,118211325395022),(1377,113257751429198),(1378,4722789864668481708054),(1379,13208332681418425950255),(1380,16242229475),(1381,129207784136843),(1382,21476737152),(1383,129207784038539),(1384,37783396492989189209940023),(1385,139103993348266),(1386,139104060407925),(1387,10884029392041627942946),(1388,427874403548897306),(1389,1058448728581857422),(1390,9335043363591919747160),(1391,510087516992090870701627990042),(1392,27649900592),(1393,2213875031463086571546),(1394,139104597401820),(1395,13651108582383788974135),(1396,1859767),(1397,133055739748507),(1398,9335079442422691348680),(1399,8154447287109677211790),(1400,986406529451647123),(1401,1117027414004408500),(1403,1049465169229701263),(1404,972888033719287913),(1405,8929215044004330766538),(1406,990912328639144083),(1407,3481963),(1408,139104060407989),(1409,1139531663749259406),(1410,103915594293390),(1411,96218677321870),(1412,120410416078987),(1413,657603620183785518),(1414,32644945066126123295170586),(1415,175930451402811),(1416,3416427),(1417,34760602292582298973298735),(1418,8080642289266014240910),(1419,1103514963975757970),(1420,13355960682153647882282),(1421,65977879126102),(1422,563001634427650090),(1423,15839584457),(1424,1044962122311188519),(1425,37783396492986987502084113),(1426,16979976365),(1427,96723400743197695362670720),(1428,9298248997517256466510),(1429,16980336856),(1430,1058466323049865370),(1431,13872496536165475344409),(1432,3449191),(1433,129207314784410),(1434,13892804747),(1435,1026942225773961416),(1436,1026942225639629000),(1437,113813010899103),(1438,9187568545176204550346),(1439,118211393175753),(1440,986391685037899935),(1441,1117022465396867272),(1442,125358889951436),(1443,136904500256972),(1444,1026942225639661710),(1445,810742502202212376),(1446,125359158419656),(1447,13872528070710125060121),(1448,113643749973274493660618777),(1449,1058466323049431179),(1450,1914089222441615402),(1451,1914056233065988110),(1452,8043744266731232739423),(1453,125908712800351),(1454,1117012568180719711),(1455,8043708237934213775455),(1456,981897980679020598),(1457,1053941280395296874),(1458,119861130412127),(1459,125908444364895),(1460,7896134285344537362527),(1461,1612416766616059942),(1462,139104060383445),(1463,1053959974374162527),(1464,963883579619401744),(1465,963883581632667694),(1466,12617969311018801094687),(1467,8043744272225300602907),(1468,1035947775424774239),(1469,981902378188660782),(1470,981902376712265752),(1471,8486186851289478258712),(1472,4722636731286236299290),(1473,129207314800838),(1474,139104597270716),(1475,20871905328),(1476,427872204525797398),(1477,6715263390866586460175),(1478,120410617782426),(1479,6973675491067398676618),(1480,1288077324264357913),(1481,2842911),(1482,563016481593081944),(1483,4722789871818260496410),(1484,4722848418613416312911),(1485,129207784284330),(1486,3468235611326772330510),(1487,175930451402781),(1488,21475860509),(1489,986391685037965471),(1490,16711999664),(1491,21542994014),(1492,2028466291749516060052333485178886),(1493,125358889861273),(1494,1441897),(1495,860209),(1496,206729661849688),(1497,104576031414278396255133725),(1498,1135035764528939229),(1499,134702725243050),(1500,10551960980964509982742),(1501,27918336094),(1502,1139539913509298381),(1503,4722789864670293966862),(1504,576512431430516758),(1505,1094495670428213395),(1506,4340886311299181669023284824629274),(1507,12765561280205473407007),(1508,4722789864667407892497),(1509,891425031574011810672575840326),(1510,8120942640),(1511,28413003779752412666126362),(1512,1035925232752582790),(1513,138554170466505),(1514,1058466323049701515),(1515,11812053097),(1516,4722929496601989464156),(1517,932332544376094859),(1518,11843386224800560807996),(1519,1396163716932059167),(1520,3514711),(1521,8634116677871190270156),(1522,4722789869067065245721),(1523,7896026206101178564742),(1524,64684246680382504069873798),(1525,9335142501614104461513),(1526,139104530301141),(1527,15839133801),(1528,4722789853673566847002),(1529,1139544861982884040),(1530,11326598117525976858630),(1531,851278747542053002),(1532,16712040679),(1533,1288072926217846801),(1534,316949224343168704206558650393),(1535,9150562459341049888927),(1536,9150575970139932000415),(1537,1035948325181448397),(1539,2170475350252355925755882562535503),(1540,103367400792108542938767439),(1541,10551947485560401289245),(1542,9335169520463760695496),(1543,1053962173465329862),(1544,138554170474700),(1545,70729798237268071574225031),(1546,104576695564619044209549341),(1548,3468379729264902397966),(1549,1053937981860438159),(1550,73449881340414784414498950),(1551,981886983818403975),(1552,1508765255978467402),(1553,9335092953770993500304),(1554,38689869442725882091987023),(1555,8929066404873044705419),(1556,309521584070549423607439925273),(1557,8590704700),(1558,1441901),(1559,238052857839664),(1560,8486466158039729242251),(1561,579425459663930110101102878920),(1562,70730646931632093518201032),(1563,76473487157030168680571050),(1564,1139531116543705242),(1565,122407096840658888262115334),(1566,1139544860908806301),(1567,792729753094414482),(1568,1139547609687875765),(1569,238056952037424),(1570,9298140916629865332891),(1571,9335110971468910543052),(1573,2974039),(1574,284758853980834210783664201807),(1575,9297942706013082640430),(1576,129207314800775),(1577,990912328102273183),(1578,13892116495),(1579,1396179110094872614),(1580,76473708765686172980248776),(1581,76473745632148873740386504),(1582,129208186962093),(1583,68725785452592),(1584,13208337187768711700559),(1585,12765709898993713274909),(1586,1135035763522109641),(1587,139103993299125),(1588,9335169527061367455956),(1589,1062978719844114637),(1590,109412029912708484048838735),(1591,12064467880474358923270),(1592,13466573562360965169186),(1593,9335169527061367455961),(1594,21475860539),(1595,129757674660040),(1596,893033),(1597,15839338695),(1598,103375480398456633684475911),(1599,1089975025887764626),(1600,9335119975369697542350),(1601,12322848430735546228806),(1602,1067481768373346442),(1603,129207784661197),(1604,13318999609771288756258),(1605,136355885252787),(1606,76473192009122789901680778),(1607,1103515515208163498),(1608,1053953924913266859),(1609,73146911988722182323912850),(1610,8929066404872709161106),(1611,139103993274569),(1612,238056280350742),(1613,846779545692643467),(1614,8929070911221921120426),(1615,1090000317138518221),(1616,329429557023886424276443057257413518426255),(1617,1139547061408727245),(1618,70730278001249820706291850),(1619,599233709292125307270466224332),(1620,125359158263965),(1621,125358822719645),(1622,56523849801498869098733582),(1623,2028384577127457100133599765872650),(1624,4722888963654916227154),(1625,797232803033186448),(1626,1639378441399312428),(1627,136128400889713847613745612530154444308486),(1628,10551960978765486702617),(1629,130306826453197),(1630,139104597016749),(1631,76473745663674071132037320),(1632,1035947225669820618),(1633,1139530567056482505),(1634,8670987639222433071242),(1635,569517707961641409315949715604),(1636,13651153627726985224245),(1637,175930450862133),(1638,113813010866315),(1639,1058470171139195019),(1640,129207784562827),(1641,127007486197961),(1642,13208413748962376736809),(1643,11437508310083813433366),(1644,1288077325875011598),(1645,1914123857125269602),(1646,129206508961931),(1647,1094495119531794579),(1648,15570936011),(1649,9298280538114992275660),(1650,9335115476167982416072),(1651,1139539913643598028),(1652,10551947485560669921311),(1653,8634058129426230116553),(1654,138554170474699),(1655,1094477525197996179),(1656,14757656497436332810258),(1657,990912328840200339),(1658,1666466560019677234),(1660,12618090910408166268950),(1661,15235178663),(1662,563016481593032764),(1663,8965964399367460831366),(1664,14905419600110645796898),(1665,986403780672577695),(1666,851283146058317978),(1667,102816485294234),(1668,819754099772031030),(1669,25569525808),(1670,1049465718582927530),(1671,1058449279075868826),(1672,96218878656654),(1673,986375739837407374),(1674,932356186829086859),(1675,981904030141407378),(1676,8486322025257252274310),(1677,1139544860908757171),(1678,896312544523829383),(1679,120960977551507),(1680,1121525515402641625),(1681,563016481593032763),(1682,120411087610010),(1683,113812742463647),(1684,614092012594657280801826586802),(1685,27506309415048039130251290),(1686,163425616307353245215308726278),(1687,6899902026121131114550),(1688,8670987648019868237962),(1689,1094478076094660755),(1690,1049452526188421288),(1691,109413622153383),(1693,103366643761299),(1694,15839240365),(1695,1288079523287638030),(1696,136355885244596),(1697,118211392708743),(1698,9335079442422691332250),(1699,623996741834759945327245623499),(1700,797222905616375946),(1701,13651113095330338922551),(1702,1103514961828012178),(1703,15839125677),(1704,427874953640427542),(1705,1135011021960085660),(1706,1135011021960126620),(1707,3505147116622755110934),(1708,427872204391497750),(1709,98416425255046),(1710,579425458483194356600140841094),(1711,3505147116621949804566),(1712,1053963822531436699),(1713,788210208669253766),(1714,968387731553378443),(1715,1441222253462552605),(1716,4243179011907105775638),(1717,127007485845639),(1718,8929251051358054056050),(1719,16616688732437931900868043437261340678),(1720,62265952296756033513513011),(1721,846779546028318867),(1722,1058470171944542378),(1724,13651113095330943262802),(1725,1878064824006098994),(1726,1396179110363324454),(1727,29922832695026112912244742),(1728,76168008913020157892280381),(1729,229),(1730,4722636729087213043750),(1731,73148092724476231900414098),(1732,986404327542382734),(1733,6752224487990373728342),(1734,73148092724475682144600210),(1735,599229175598864247485581377675),(1736,963870386017198219),(1737,113812943519879),(1738,1135035762850996366),(1739,87421510402063),(1740,3505273217412187340825),(1741,837756402579759239),(1742,14020102025498287898653),(1743,4243179011357081313302),(1744,1049465171377447046),(1745,8412526042313250930856),(1746,71333560152741101678542877),(1747,846779545692659851),(1748,846779546095444138),(1749,846779546095444141),(1750,932325396946477086),(1751,810742502202261534),(1752,968370137823658119),(1753,9335169527061367193780),(1754,842260551761551502),(1756,788225053687013522),(1757,986399381686542483),(1758,963886882651299986),(1759,71032804599555056316268682),(1760,102816753819818),(1761,101716571013289),(1762,842269349196808334),(1763,3122240455364105195389047207106953556619509767),(1764,6774904225824438227951665614864398),(1765,1053944578930204827),(1766,968383331963191431),(1767,9298248963432396005392),(1768,8929205985121787617370),(1769,1139547611231781052),(1770,7600878270131204579382),(1771,8486321992267675230262),(1772,71032730812578761746538634),(1773,1058470170803527855),(1774,614092012926716688527107997874),(1775,614091408057942482793086238886),(1777,15570690193),(1778,995413179554291858),(1779,73753441132047226266411154),(1780,96768768532615),(1781,810745251451093022),(1782,129207784300717),(1783,129757942849705),(1784,1288079525166702606),(1785,1139540463399272636),(1786,1139547610761617589),(1787,8633918501343362138284),(1789,2810159),(1790,8043492043707663343646),(1791,16711549097),(1792,136899801301022),(1793,104576031423286146071388186),(1794,990912328639144093),(1795,1139547610225017049),(1796,139104597401788),(1797,139103523504328),(1798,1139547610560626904),(1799,1139544860908757149),(1800,124825538748690652589318155),(1801,13355929156955920621615),(1802,129207314800782),(1803,9150422813659485626426),(1804,8412526040113959207050),(1805,9150404799260976144438),(1806,74959009283906837427200087),(1807,12685017261),(1808,986380138286637190),(1809,96768768655499),(1810,128104850071694),(1811,8634058125027981770890),(1812,8634058125027780444298),(1813,6899884020519520125071),(1814,842269899086880907),(1815,6936818041062713122950),(1816,7600878243190485016591),(1817,9335156008563756302517),(1818,1026942225773961431),(1819,68727262117917),(1820,9297996746458153828381),(1821,13208386729564038815782),(1822,8744810635517526139046),(1823,623996741945458425264772317352),(1824,1049465170437791912),(1826,224308023345251),(1827,1876144),(1828,9298194954321929101383),(1829,824258249289425030),(1830,4746653365566915461945481910894726),(1831,38884584370724171464149310769110007942),(1832,113810930253963),(1833,113812943659143),(1834,6752296548333794738314),(1835,34759975017706604842237978),(1836,7637740263321761865758),(1837,113811198763143),(1838,76473561092627450245251228),(1839,564555066033151200969620537478),(1840,6789226075725204021383),(1841,1116991675178483832),(1842,824246153319178382),(1843,9298122849998177460310),(1844,9298249001915302977622),(1845,13355924648408021327914),(1846,1035945026109628550),(1847,1058449279075877039),(1848,8043492070650799120522),(1849,7637744776267170939016),(1850,7600770212331275804806),(1851,846779546229465235),(1852,13651113095330339184727),(1853,1026942225639727261),(1854,1135043461781430389),(1855,124806650757288),(1856,8412557571359201657000),(1857,68915413320611904489603206),(1858,8929206002164486258781),(1859,2028392006581302911773276692037642),(1860,9150675031733708955702),(1861,1135007722015465502),(1862,950362888018804883),(1863,547230857286301562250231775387),(1864,9150548930945954291766),(1865,96218677125262),(1866,16242204855),(1867,103367622207080622914215958),(1868,9150575970139932000408),(1869,846779546565255338),(1870,8080516174183870578843),(1871,7600770183740147687454),(1872,8671005662968670707912),(1873,1396179110363324438),(1874,8375664084311025746090),(1875,1139513522210095258),(1876,1441222257891737629),(1877,1135034114388910281),(1878,927840490828922958),(1879,8486430115490425069607),(1880,981870484633411611),(1881,86446239585475346231975950),(1882,32342160285471893740576790),(1883,8929151935873978343439),(1884,963853886832238615),(1885,8633913996085943459883),(1886,70729023428980979902242951),(1887,711654509138894875),(1888,113260301639771),(1889,6862891406993494630427),(1890,7896044219949998620695),(1891,963870386016215063),(1892,69518842685763405895426071),(1893,564555065922452710034360025104),(1894,1035926881885814886),(1895,9150620988537844391975),(1896,1094476967924981783),(1897,826975079550868842794516340767),(1898,1396163716931960863),(1899,4722636725238720970790),(1900,1360181098931675174),(1901,27649900604),(1902,6774904233074746505169469876854798),(1903,4612172457768705810480),(1905,9150688561780017922200),(1906,792729753027199111),(1907,1711436585126035516),(1908,8389378107),(1909,9150648036531136749710),(1910,117658012532764),(1911,963869288183488598),(1912,120411020484811),(1914,8043744273874568044571),(1915,1058463573800632415),(1916,7895895561573635448859),(1918,76171514168238017326309580),(1919,1769565),(1920,8929187970723277881404),(1923,932341341341606023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e24487865b02a9 0x2ddc6b3873112e6 0x244c45d82ad0a6a 0xd94152806b007a) (w 0x5564688153107a 0xd1c11c89fb031d 0x2ddc1c9873112e6 0x1ac01e89130a6a)) (q (w 0x54c41e8365054a 0x2a62035c15511a2 0xe3c39889730f12 0x2ddc30b8365055a) (w 0x152c4e08535107a 0x242403586ab1222 0xf448988bb11a2 0x35bc55f403d854a))) (q (q (w 0xb4c08a81a7052a 0x7fc18a83190596 0x1cc448589630e2a 0x1be477483930cb6) (w 0x22ec43f890711ca 0x1ae42e83670d52 0x23420a9c1ff152d 0x244c01e88a300d6)) (q (w 0x5561db8b6a80d7 0x16342c883e70b59 0x1dfc2b48cd4831f 0x5c35686b90d6a) (w 0xa4418c82430476 0xb4c4b187150f06 0x285c39882d50596 0xd9c354877b1b0a)))) (q (q (q (w 0xacc07741a783fe 0x1e0412186ba854b 0x159c1a181fd019e 0xb546be8ea30f12) (w 0x21fc472890f078e 0x1c544b98a610126 0xa940d3877b0e62 0x2394483887f00d6)) (q (w 0x244c1b389110b7e 0x234445d803d1146 0x69e382877a8127 0x180c52c843d0769) (w 0x7fc15281a68617 0xf1e48682451226 0x1dfc2f081f31c25 0xb4c35686b90d6a))) (q (q (w 0x38441a1836905aa 0x7f40fb89730f2e 0xd9c3bd81a70e62 0x24341e382a5048a) (w 0x21fc48388e50126 0x244c03588a31176 0xf0a049c8d1007a 0x16342c885a9089a)) (q (w 0x1ad43bf874d0ad2 0x5c35686b90d76 0xb4c38a87830632 0x90c11d82d50596) (w 0x69c6c28a170e62 0xd9c3548c5f0ef6 0xb5454c41a783fe 0xa4438387230686))))) (q (q (q (q (w 0x241c47281a683e7 0xa942df891310fe 0x69e33488bb152e 0xa940a9836703e5) (w 0x19a40d3890d048a 0x228c45d806b0126 0x1ae4688913007a 0x2432049ca130629)) (q (w 0x56c0af41a7848a 0x26420afc6b502b7 0x391466a41f38222 0xda616980f50d76) (w 0xf1e30a86390c31 0x163c15685a30c99 0x113600b801f052a 0x77c2b3862d0c29))) (q (q (w 0x21435c44e98efe 0x18f434d45698116 0x16a62f486028ae7 0x113418c4639855a) (w 0x258c38a878306d2 0x3b5c39882430476 0x239448686390722 0x7fc355887f120e)) (q (w 0x15a40e0885c86d3 0x3b6a226c87f11ca 0x1fe42268abf12c6 0x91476b82b31a02) (w 0x241c16582d306d2 0xb2e0ff86ab10fe 0x36140498639034d 0x24c16a82ca8127)))) (q (q (q (w 0x1fe20d3c1ff0d56 0x2b82165c2b3038e 0xb2c1b4c29112c6 0x20f40ff86ab067a) (w 0x1a72226c1a706ca 0x3bc42e46918bd2 0x2afc14881a50566 0x1a4448682450692)) (q (w 0x1c7c4e387230d4a 0x113418a871b0e2e 0xd7c1b2883d0a96 0x3be35581ff034e) (w 0x228c03589110d5e 0x69646888bb007a 0x8ec35c84e914f1 0xd141a180cf0486))) (q (q (w 0x1c544b98a61062e 0x243431c83910e62 0x3bc43f890711ca 0x1aac04981f703fa) (w 0x91455583428127 0x244435581a50126 0x22ec01e88a300d6 0x6f44da406b91a2)) (q (w 0x3be763885c8127 0x2e1c18b81bd038a 0xb2c45d89110d56 0x1ac1b2883d034a) (w 0x1ae01e88a311a2 0x379a0d2c4a50615 0x2e220d3c62701d2 0x71476389890596)))))) (q (q (q (q (q (w 0x21740d18365107a 0x2b8a0d1c8bb05aa 0xb543348ef902a6 0x1fe40e3883c8597) (w 0x2e745e2807f029e 0xc2e45d82d51d8e 0xc2c16583651dd9 0x22ec42e81a30d46)) (q (w 0x228c4688653121e 0x1aa0d1c06b007a 0x6f441e42cb8ca6 0x54c6be430b86ca) (w 0x19a41c787310e2a 0xc2c45d88a3054a 0x23440d182cb121e 0x220201ec06b007a))) (q (q (w 0x17dc453406b8b72 0x1a620a9c6030c0a 0x18620d1c307060a 0x99c15142cb8aca) (w 0xe4610483079c46 0x179a226c2ad0c09 0x10ac2f344e998e2 0x1abe2d886048bef)) (q (w 0x1af421587a90bcd 0x172a37cce130b96 0x1c162b28bbb1622 0x1af4383c795031d) (w 0xf432f8f008ef7 0x180a3bfc8d106ce 0x9e432547818536 0x1f7613085d70c97)))) (q (q (q (w 0x1964489877f1221 0x1aac1cb477f807a 0x20f42a58690914f 0xab4224835f06ca) (w 0x1dfc4b68731114e 0x24140b189110d56 0x1174479444991a2 0x8e438283fd080a)) (q (w 0x1cc45382ad054e 0x242c4b286c51be2 0x243c46889110d56 0x1cc4331803d0cbe) (w 0xf4224890d12da 0x112648886ab120a 0x1cc4348c639114d 0x1dfc48886ab12da))) (q (q (w 0x1aac18583929323 0x21744b6873113af 0x234448886ab0892 0xa9c5818dca8893) (w 0x229c0d682ad00e6 0x1ee40a589d710ba 0x2eec3628b111526 0x25b42b2873112ca)) (q (w 0x112429a86631216 0x197c4878991121a 0x1aac3bf803d11a2 0x1aac4b644499222) (w 0x229c2b48d0093af 0x1b1416782d91be2 0x241c472896517e2 0x58c12286ab10fe))))) (q (q (q (q (w 0x285e2dd83b49427 0x234401e8a131539 0x264448689d70e62 0x264648884491146) (w 0x264442e82a5114d 0x228c48889d70e62 0x1aac5d342a58892 0x2c5c34b48a79222)) (q (w 0xff42ee8d1f0a32 0x2c442b287051c26 0x243c3318bbb1216 0x2344122803d0cbe) (w 0x14d44538691121a 0x112445182a5120a 0xa963bf89110d56 0xa9615286590079))) (q (q (w 0x26d45b280b11dd5 0x31cc2b044499212 0x198c22485350d23 0xa943bf803d0cbe) (w 0x1cc477a8a5c8893 0x9144da86a3072a 0x243457487dc872b 0x228c30182ad072a)) (q (w 0x26d4185803d0892 0x1a42185c8d1054a 0xc2c29a803d0cbe 0x2804211430b8efe) (w 0xf42f485f31676 0xa944da8b650616 0x183439344498efe 0x13741b28ad913b2)))) (q (q (q (w 0x24c2b0883d16ee 0x181415683948d23 0x270441e83f106ca 0x303c12286910a96) (w 0x24242f485f3121a 0x11244518b650bba 0xf4468865f121e 0xc2c48882a50efe)) (q (w 0x1cec4ae8bb0854b 0xe562e287a10f36 0x158426e8cc107fa 0x101c3e28ca68893) (w 0x17cc48685650892 0xc2c2ee89110bd2 0x242c32f890f0a6a 0xf43bf82a50cc6))) (q (q (w 0xc2e2f285c8854b 0xa9601e86590549 0x1126424862b1099 0x2aa22f2c0830525) (w 0x2fd416f469188e2 0x1c9e0408cd885bf 0x18123bfc2591935 0x289c1ae47c58b66)) (q (w 0x1b5c0b247dd86ae 0x2bc15441658d66 0x229e2dc8d088daf 0x26461cd839f0991) (w 0x7d414782a905dd 0xb7a4ebc2ad00e6 0xe5a16fc1d101aa 0x27bc3b74a01856e))))))) (q (q (q (q (q (q (w 0x1bbc1bb49ef8232 0x1bbe0548b0686ef 0x592509c3751075 0xaaa513c087011a) (w 0x11c46314a5d815e 0x1ebe4b687ae94ff 0x2a062dc82c50c09 0x203254cce3110a9)) (q (w 0x2a762598ec7021e 0x612555c00d1c31 0x27c255fc00f001a 0x24b46b649f183fe) (w 0x1942e88c8495c7 0x2dae35687a295eb 0x2dde4448aab06b9 0x23aa5c3c04f049d))) (q (q (w 0x2e261cf88e71732 0x143c28580d70d59 0x111e0478089088e 0x19ba5cec233058d) (w 0x22f25d3c57b0aee 0x1cfa5e2c9050232 0x1c0c24bf582ba 0x3c7654c05800a)) (q (w 0x1c0c44c178012 0x58c45a4189800a 0x180c5ce85fe9893 0x31c615987f0973b) (w 0x15a255dcabb1281 0xb143e24c8581aa 0x33de2dd86049937 0x4743974d39858a)))) (q (q (q (w 0x35be1de85909adb 0x35de1be83791b5d 0x1d0a6c2c3791101 0x36de0068009001e) (w 0x14426e5c5f317f1 0x2aaa205c1610816 0x379e1198de184f2 0x21b26fcc1ff1c75)) (q (w 0x2212708c8e11be2 0x384e007800d0012 0x384a70cc10b1055 0x1ffc60b4e13922e) (w 0x240c0488d3e8fff 0x2e4c7014c17909a 0x10546624e31835a 0x9862f482609c87))) (q (q (w 0x38141ab8c390b9d 0x24822e7c1730a82 0x58c4904c399c22 0x12ac3274e1191c2) (w 0x238412289428c9f 0x199432c89109c8b 0x3b5e12f85da9d97 0x3a0e00680091d05)) (q (w 0x234a76dc3d308bd 0x176a770c83902a2 0x26741494ee983ae 0x36de4218db6933b) (w 0x3bae40380831201 0x358275bceb71009 0xa1c0384d61886e 0xa1e0588e5880e3))))) (q (q (q (q (w 0x2a72092c12514e1 0x15645444a718622 0x113e2aa844e9513 0x39da205c5570815) (w 0x15647694a9d81c6 0x262e2ae898a9cb3 0x32ba150c1ed0541 0x73c7434caf839e)) (q (w 0x85e07382169cef 0x1bb260cc55b1831 0x156c5e746ed8af2 0x13a62bc84e8979f) (w 0x3d22a9c5531db9 0x7bc0a940f583a2 0x15e62ae8ac482a7 0xd622e7c3810b9d))) (q (q (w 0x15545df4ac59d1e 0x111e2aa8446977f 0x3b7a701c5551c05 0x1aac19b4e8786ce) (w 0x69672381a49d1f 0x75a769c05f1b1d 0x329276ec12f0256 0x299c245849f075e)) (q (w 0x3b7e0ec835c994b 0x38ca776c27d1555 0x7c44fa869b1946 0x3bd60058ed29de7) (w 0x219205fc44d017d 0x42c5dc444d9d3e 0x3be670b88d09d3f 0xc9a77dc1591099)))) (q (q (q (w 0x2462725c2ff1c96 0x131c67c8f01877a 0x26464c888e49e07 0x33c2782c2e903b1) (w 0x13944124cf18006 0x38fc3014f099216 0x1a2429684489c7f 0x37463448dd10d1a)) (q (w 0x240c72480811461 0x244c4368809105a 0x3c360548cdc9e17 0x32ba70fce1f1c7d) (w 0xa6c22e4caf80a6 0xd12788c5d91e1f 0x3c561b58f13829e 0x3c5e0a58d451d61))) (q (q (w 0x388a637cc6f0785 0xba40eb4f198412 0x35b278dc35906ae 0x59c3a141238246) (w 0x97409f474382ea 0x96c174835c827f 0x7640eb835c9adb 0x3c7e2a0851c9e3b)) (q (w 0x1d1a4cbc0a5132d 0x354a790c17502f2 0xef447f4f239736 0xd7419181b89e4b) (w 0x33360328ccc9e4f 0xb2a725ca7b1c95 0x96c76f42cb88e2 0x3c9449c4edf9ada)))))) (q (q (q (q (q (w 0xed2792ccf9098e 0xafc78c4f29981a 0x2b4c13d82a09e33 0x10e45a14f2b84c2) (w 0x11641d483b11e5b 0x8241514f2f981e 0x17b46a74f31857e 0x1940058d8e9a9f)) (q (w 0x3c6a799cb411e36 0x76464647e38fc6 0xecc1d588329e6b 0x391458c89429e6f) (w 0x346a58cc93d128e 0xe0c0ce43038606 0x8b45e886049a37 0x3840738217064e))) (q (q (w 0x219c701885a81cf 0x3916207851a842f 0x3a4a79cc5651cd5 0x1a8c5c04e938146) (w 0x61c0de81889703 0x3cee00380050313 0x3cf6433855b1219 0x329279fc40f168d)) (q (w 0x23d27a0c007000a 0x3b06760885f0aba 0x156441d8ad9119d 0x12e42c74ad9854a) (w 0x7e40ef85a70cea 0xd1c121823b0d72 0xb644b9878312ba 0x2e043988735059e)))) (q (q (q (w 0xd9435182b31ace 0x90e4cf8d668477 0xaa415582ad0472 0x8ec5b9820f0156) (w 0x23fc47d883b06ca 0x23dc47188cf10f6 0x1a8c15285591202 0x7045b886590026)) (q (w 0x198c32f814b02d2 0x27647958b288477 0x20ec40d836509ca 0x2ac2ac8901119e) (w 0x3d040df81bd054a 0x4bc32c823b0372 0xe3211dc65f15d2 0x2d042eb82850bd2))) (q (q (w 0x1cc44b182930472 0xacc65682e1066e 0x1cc05581bd16e6 0x8ec0be8a051e82) (w 0x1a8c5b88ae90cbe 0xc9a11dc1c1025e 0xe1c17f82cf860a 0x3cdc5b68b85050a)) (q (w 0x158401a8501094e 0x394c3b28d6108be 0x6fc32c80051c86 0x2b40dc817d037a) (w 0x8ec3318ae9025e 0x83c6288aac933f 0x2b40dc817d133e 0x8ee002812f0476))))) (q (q (q (q (w 0x12d625a84b90f61 0x137463985dd0729 0x196452685e30ac2 0xe564e7876507fa) (w 0x29842c584bd0c25 0x12d433787bf0f06 0xe547458ced0b46 0x156c432886914a6)) (q (w 0x3cf432c8a4d0d46 0x273c3b286630cbe 0x12f671b883c8973 0xfd42b085230a6e) (w 0x27344288ced1cd2 0x2a7c4858565072a 0x28bc18887650972 0x197c79e8659149a))) (q (q (w 0x8ec4e786631806 0x8ee11d89cf18a2 0x23e21cac20f1825 0x23ea25cc8630aba) (w 0x33f22f1c8650aba 0x5cc0ce47b186ea 0x22cc5228cfc933f 0x199411d4b41915e)) (q (w 0x1d9479684228477 0x2b44e980051c52 0x228a5c0c9b516ca 0x17a44c289bd1646) (w 0x394c22f8b43006a 0x20f43318a9f1702 0x1fe46c581bd1e76 0x241448881c1015a)))) (q (q (q (w 0xc444da89d316ca 0x8ec01c8659000a 0x24642ab88648477 0x24842ab886c9647) (w 0x218c2ab89169703 0x24642aa88fa9827 0x362e2aa87fa9acf 0x17e659485550bf1)) (q (w 0x20e211dc6650475 0x1d842624e399c72 0x131635184e5072e 0x240a721c0b11ac5) (w 0x29ba796c86d0aba 0x1cba71cce39147a 0x219279dc9a50ab6 0x224279ec90b0ab6))) (q (q (w 0x6046c74f418e76 0x36342904f438016 0x246c2ab88669b1b 0x3d1e02083fa9e8b) (w 0x23f27a4c55d11fd 0x21a27a5c8670aba 0x155c4344f499e92 0xd9c3f94f4d923a)) (q (w 0xa145798b849e9f 0x3d4629a8c7303da 0x1bd2679c17719e5 0x10e457d4f5382f6) (w 0x5ec5b44f55875e 0x206a7abcd1f1b1a 0x15644804f598ab2 0x3a627aec9111eb7)))))))) (q (q (q (q (q (q (q (w 0x197c6c64e998752 0x8ec79d8417166a 0x8d40734f5f936a 0x296479485bd1a4a) (w 0x117c51680c30c0a 0x37c68d800e81cf 0x5b41338f1f1e62 0x1b2c03781cb0b9e)) (q (w 0x3d4403b845f01ce 0x2d1c5d58ce70cbe 0x28bc11d85350ac2 0x3d7c00589b51806) (w 0x330477b8d4681cf 0x26d46018a2f168e 0x21a45488e388b9f 0xa942ad85370a46))) (q (q (w 0x38fc142827d158a 0x2cc22c80c30c06 0x30446ca8da10b76 0x14c41da8537139a) (w 0x26d460185cf0ac2 0x30c3024a2d945e 0x38545c180b31b42 0x8ec32c865f145a)) (q (w 0x26d40738f5f0016 0x1a2c25a8a7c945b 0x3a2c4348a5306ce 0x1a8c152855b10ae) (w 0x12d632c8a4d139a 0x3b412880f91555 0x47425a82e906ba 0x116428985170396)))) (q (q (q (w 0x168c6d085bb0d96 0x3cf411d8c111b2a 0xed429b85231ebe 0x39c2e785610a62) (w 0x28b432f8a2f1806 0xa6c30240e7936a 0x38545c185db1b42 0x28b457480e71dee)) (q (w 0x3ca2073c9b50476 0x146208ec4eb09de 0x33b225ac4590996 0x2142365c8330afe) (w 0x472419cc110afe 0x10f4419411d89e2 0x28b679783c91686 0xc9a073c66501cd))) (q (q (w 0x140452c8bd114da 0x1474692848b01d6 0x117c69381b5036e 0x7045d580771ea2) (w 0x14d44f186590ac2 0x39c32f8c030476 0x1b2c1fa8cec94a7 0x38e253eccc1082a)) (q (w 0x1d040eb835d0c56 0x2f460ec87471132 0xe4c19b8f4f1631 0x1f1c3df873b0f2e) (w 0x1a8c2728b2f1682 0x2aec55188b09633 0x2c6446f88071292 0xff45e887ad054a))))) (q (q (q (q (w 0x11646938073036a 0x20cc2d18da11b2a 0x197c601823b176a 0x26a458481c1037a) (w 0x29f42b08523037e 0x2a8e0738a530cb2 0x95c7998e4b0719 0x176c0da81b7198a)) (q (w 0x2b2420a8e151676 0x30442bf8aa29577 0x8ec0de8b091576 0x294c073865f1806) (w 0x30346738f2e94a7 0x1172551ccc300ee 0x8e41fe8359036a 0x1cc43cb85c70b8a))) (q (q (w 0x177434a82ad072e 0x368463d85650c0a 0x2de43518f2f121a 0x2a8c15285611c16) (w 0xb1a55dc03913a6 0x17c41198b1984b6 0x2aec2d489a115a6 0x8ec32c81c1054a)) (q (w 0x2b2401c890f01ce 0x20f255dca530cbe 0x241404986c18d82 0x24e4de84dd0072) (w 0x15840de85230979 0x19644888e690126 0x197c01c890f01ce 0x24e5298abb137a)))) (q (q (q (w 0x39e6c1811d1c15 0x329a049c6650125 0x328c6738407093a 0x2d9429a86590cbe) (w 0x329a25ec09316ce 0x1ec441d4a539e6e 0x156447f89031202 0x2dc6b687b1854a)) (q (w 0x106c5b481771406 0x196425e84dd14a6 0x2d9432f8f570382 0x24c4e781bd0476) (w 0x12f41d78e98897b 0x24c4e78659037e 0x6f43d844bd8abe 0x13947ad47b1939e))) (q (q (w 0x180a3d8c7b1054a 0x94414d8d6d0bf6 0xba40dc835d016e 0x1ec40be8b690256) (w 0x8ec0e086590cbe 0x14d44e781bf1352 0x24c5b284bd0ac2 0xc8e191835c8477)) (q (w 0x363c76980651e4d 0x1ec40be823b0016 0x6fc4d486590cbe 0x2d9425e85610a6a) (w 0x3d62049c093139e 0x273c0df82a50f62 0x12f61f883da8477 0x233c3d8c55511a5)))))) (q (q (q (q (q (w 0x24842aa890294a7 0x20ec44688ce9577 0x1994049488d91ea 0x215c69188688127) (w 0x147a5a0c2a50ab6 0x337268dc417166a 0x121457e4cdd814e 0x233c2ae88569a8f)) (q (w 0x22842aa88a49adb 0x22966c587f69143 0x362e41d8555107d 0x2346468855b10ad) (w 0x22e2049c6630125 0x157604988550aba 0x35e423486cb0a31 0x18ac33987bf14c2))) (q (q (w 0x13743518ca31e5a 0x158425c8b4509de 0x3d2c4e786e91496 0x273c33085e31e92) (w 0x2d142668a749af3 0x273c25c8d790ac2 0x363e2078b449af3 0x24c2ad8ad110a9)) (q (w 0x3b4e0ff8d589d33 0x12d4793cd831b1d 0x22ea25ac5611af2 0x3cce04988550ab6) (w 0x3cec2e784990395 0x2eac26e8b411c0a 0x28bc2e08b47149a 0x35e451c84b5139a)))) (q (q (q (w 0x156c74c88688b9f 0x2d06049803d11a2 0x27345a08afd0b9d 0x35e42e08b47149a) (w 0x2a1a2e7c4b5145e 0x3ac2d0845f1c56 0x29f41f783f501d2 0x173c24e848b0a02)) (q (w 0x2d1c5268bab1682 0x27345178d790b82 0x181a2e7c4b50ad6 0x366a303cd791dee) (w 0x24779838306f6 0xb42d085b10b66 0x24c3338a5b07ae 0x181c2e78f510ad6))) (q (q (w 0x12d451785c1168e 0x1e2252dc51d1af2 0x1c5c34d872306be 0xb5425d83170c52) (w 0x23442ad8a7110d2 0x296c79d8afd007a 0x3ccc049851d0296 0x173c68d8a4d1756)) (q (w 0x28bc2e08b470c0e 0x377a25dcd79096a 0xfbc52c845f042a 0x12ec24e850107ea) (w 0x2eac5a386070ad6 0x12d42e08a2f0126 0x3d0a25ac5611af2 0x156c3f444bb882e))))) (q (q (q (q (w 0x155c45e45c18ff2 0x39da2e7c09310aa 0x1714029857703fe 0xb342c585910d12) (w 0x177466a85c705aa 0x2d0c2b283c5076e 0x27dc3308b231e5e 0x1f043c1879714c2)) (q (w 0x137427786730f7e 0x3b044da86a30ac2 0x292431585cf1826 0xf1625a8f451e9a) (w 0x2d122e7c4111689 0x1b445a186078bd6 0x1c5e2b084ef0b9e 0x173e2e784cf08b1))) (q (q (w 0x155e469855710ad 0x304c76087171369 0x195c25a8b81078a 0x4721e2c4b5136a) (w 0x26d42b087178cc2 0xf1625a83c51826 0x1d9479d44b58cba 0x1c8e4e78d1b1a3e)) (q (w 0xf14526c65b14f9 0x296e2b084b5139e 0x28aa077ca7101dd 0x29f62e08f3314be) (w 0x2bc0e58bc31e75 0x117c061807314fa 0x346c79483ef14b2 0x196c6018bab1e7a)))) (q (q (q (w 0xf144f184b5139e 0x2e3a53eca5b0ac2 0x349434d8d29032e 0x29f432d847f0c7a) (w 0xf1404985611a36 0x194c25a89cf14b6 0x3bdc3914a5b878a 0x26d225aca5b096a)) (q (w 0xf161e284b50cba 0x180a25ac6571495 0x27dc34385dd0d7e 0x19c43e387c10e76) (w 0x148c3518bb50b46 0x18ac79684b9078a 0x12d41e285351e5a 0x342c34347239e92))) (q (q (w 0x18142ff85dd055a 0xf142918a4b8d46 0x1f1c08085ee94b7 0x168c1f8867109b6) (w 0x157435181ff14b6 0x35b41af89808bdf 0xc5c751868b0592 0x1f04080871f13ee)) (q (w 0xfc433884db0f8e 0x17bc51b8a4b0b46 0x15741e285230d46 0x168c525455d8c56) (w 0x1a1c3e9895d0ce2 0x157428985d50bba 0x14c41da85230d46 0x18ac29984b9168a))))))) (q (q (q (q (q (q (w 0x178c1e285351e5a 0x1c8c7a485710cc2 0x360c71a44b5896a 0x13bc49883b48973) (w 0x12e41e2455d89e2 0x13c0108c6e8973 0x6a42c5858d0b96 0x1efc4c187830f2e)) (q (w 0x159406486710f8e 0x230c46288751d12 0x232c46388b710e6 0x6a604986a310aa) (w 0x24e445781ff13b9 0x38e4224862b06ea 0x21346cf88e08bc7 0x9f41ac85e3128e))) (q (q (w 0x30c3018e3f050a 0x14d429181cb0146 0x235a2f1c3c50a6e 0x78c1ae8d811ad2) (w 0x13b409481e50e82 0x110c25981a90bc6 0xff41f086610cae 0x16ec2d180730a2e)) (q (w 0x40429a8b8319da 0x136c22f802b1ab6 0x105c25c83c90a26 0x14cc6c183b5167e) (w 0x4a625a83c50a62 0xdd40618c2d14e5 0x1d1c58d811f0396 0x4a44a4884b1282)))) (q (q (q (w 0x144c20b84db0056 0x2cfc5c1845f07fa 0x148c6c183b50792 0x14dc29885330a6a) (w 0x195c1e284b90966 0x20ba08fc65d096a 0xf1429b883d0ab6 0x3aac3334129823e)) (q (w 0xed44e785350126 0xf142988533145e 0xa6c05941a9823e 0x33442ed80c3096b) (w 0x185c20a8e150eca 0x14c41da853519c6 0xf1429981a90242 0x6a608f8a2f139e))) (q (q (w 0x14d44e689b10251 0x367225cc11f078a 0x4a44e685230d46 0x156e08f83c50a6a) (w 0x14d408f83751399 0x2222094c129078a 0x2bc15d8f3b05ce 0x18a43138a5f1456)) (q (w 0x30c2e081290d16 0x12e42ad85dd0c06 0x1cc22c8513082e 0x2ed46ca83f10b76) (w 0x273479985230d46 0x28bc1da89cf0a6a 0x3cf41e285310a66 0x6a432d856f023e))))) (q (q (q (q (w 0x334425a85da8253 0x337c74388d0896b 0x18842908b351e76 0x177415680c3096a) (w 0x27342918c7b0c0a 0xfc43b28e150a6a 0x14c429983b51706 0xf140d48129082a)) (q (w 0x47e08f8a2f139e 0x28b4368843717c5 0x3b044da83c50253 0x2d0a0d4c11f1826) (w 0x12d621b843d0da2 0x6a479783c91381 0x19846098ec1078a 0x2b320d4c11f136a))) (q (q (w 0x1cec4ae86710b46 0x18ac34387d50fa6 0x31dc5c085dd0973 0xf1429186a31382) (w 0x156e08f89b51826 0x174412b825b1739 0x29bc1b3855706b2 0x1544315819b038e)) (q (w 0xf142918b81188a 0x2cfc1d58c13168a 0xf1608f8ec1136a 0x2b4c14d80c31941) (w 0xf2422f83c50b52 0x21bc5a2855b0756 0x15c47a68c131d82 0x29240d4811f136a)))) (q (q (q (w 0x47c4da865d023e 0x47e08f89b50cae 0x6a655d85f912e9 0x1b21e2c5f312bd) (w 0x46e3405580aa 0x360c303895e8aaf 0x120c53a455b89ba 0x13ac4f18c59168a)) (q (w 0xec465d8c768b83 0x15722f1c4cd080e 0x13ac2f18a750ab6 0xf140d4455b899a) (w 0x2d6c5ae8d8b168a 0x47c32e81bd0ab6 0x25d442143c589ba 0x2cdc2adc9351cfa))) (q (q (w 0x197429b853509ba 0x157627585330aba 0x238a2f1c5551235 0x23f22f7c6a31712) (w 0x19740d445e38bc6 0x27045a285491b16 0xf142ae8b5b16ba 0xf162b081a989ba)) (q (w 0x24d44218e7d1c6d 0x14c429b865d076a 0xf14303c5230a66 0x17e2345c1a91656) (w 0x362c1ba8a6f0cba 0x382c55d8b5d1956 0x148c3458b5b0352 0x11fc20341a9878a)))))) (q (q (q (q (q (w 0x300408f43c5875e 0x6a45b38b65169a 0x2d9c5a683c50bf3 0x257a1e2c1a916ca) (w 0x2b6416486270b9a 0x146428e814b02fa 0x13740de847f094e 0x2d3408f85610bf2)) (q (w 0xf140d48b6516ce 0x1a2e2ac8902878b 0xf160d483c51eb9 0x15842fc83af08d5) (w 0x6a45b38b65169a 0x23fc56f88b888d7 0x52c0be803d0ab2 0x158424e81bd0a3a))) (q (q (w 0x17e65b2811f0126 0xed2368c4e51035 0xf142358c9f0bf2 0x6a45b38b65169a) (w 0xf162678f2e8353 0x4a42b086610352 0x3572094cd830352 0x13446b189f902ea)) (q (w 0x2c46938d6507aa 0x39a235c11f0126 0x3462073c1290cc2 0x349c59d83d50ba2) (w 0x4a608f80930162 0x133e35183751ba1 0x1cc0dc817511c1 0x7fc52f812d1afa)))) (q (q (q (w 0x47c4a3893d1132 0x1a1c267844889a3 0x1ccc38a89f709a2 0x133e3518e8f0e62) (w 0x373c4048e370fcd 0x17e609884da89a3 0x1a1a391c11f07aa 0x1c8c26788cb1d12)) (q (w 0x28d419b873313ee 0xed42ee849f0252 0x337435184b51686 0x6a470584d10cc2) (w 0x47c0de81c10126 0x39c32e85610a46 0x12d62ee8b428253 0xdd439989f70d1a))) (q (q (w 0x252442584cf9742 0x148c3518e0b0252 0x198408f81bd0ac2 0x173c0d441299b06) (w 0x39e07381291b06 0x39c59586070ac1 0x132c0da845a8253 0x2cdc08f85190a3e)) (q (w 0x4a407381a91b1e 0x11ac16386048997 0x15fc33081ef03d6 0x156c2e0811f0382) (w 0x24c432e855d037a 0x47c09484dd0996 0x12d2073c0e70352 0x27dc734868d0cb6))))) (q (q (q (q (w 0x2e841ba873314de 0x20f44888e0b1226 0x39c351803913a6 0x158408f81bd0a46) (w 0x144c32d86e68253 0x35442ad82c90c4e 0x210c08784e506ea 0x242449888c1126a)) (q (w 0x2cac5a6857d0b06 0x6f40df89a90252 0x6a408f80930ac2 0x14b4267412981ce) (w 0x47c35181bd107a 0x39c01c890513a6 0x11ae073865b137a 0x2a8c37380050845))) (q (q (w 0x6fc28083af19ce 0x4a40d4865b08d6 0x11ae08f80e713a6 0x244408f81bd0d81) (w 0x1d9405389a4896b 0x12d2265c11f08ba 0x243c482812909ba 0x133e073803908d6)) (q (w 0x7f42ed8a8b1219 0xacc55089c90472 0x2dec06480730b36 0x2cec265845d08b2) (w 0x24c4e8811f0d46 0x132e01c890711ca 0x115c59a8d910371 0x47c0498c0f0846)))) (q (q (q (w 0x199c2658ce70ab7 0x7043fc83af0352 0x11ac48789d90c5a 0xdfc1bd8881043a) (w 0x1404253869b06be 0x26f44e0803d037e 0x47c04989d3099e 0x137407380391222)) (q (w 0x6a4526846b8252 0x232a265c12901ce 0x2b4446b44cf9d12 0x78444c81e502fa) (w 0x1d0443a81e3134a 0x24c6b58cf30a3a 0x6fc280849d1472 0x132c09480e7023e))) (q (q (w 0x199c23581a9169a 0x1576265809301ce 0x43c6cf8abd11bd 0x23244a2882b1096) (w 0x1274265855d1222 0x2d340de81bf0a02 0x4a4073811f0126 0xf5c69444cb88d6)) (q (w 0xe1c22f82ff03ca 0x1a6c2fa817d036a 0x12742538cf31a8a 0x6fc280897f16da) (w 0x132c29a8f53037a 0x39c0d4811f0126 0x2ffa0d4c46b0252 0x47c09480e70766))))))))) (q (q (q (q (q (q (q (q (w 0xf3c2fc40e78352 0xeac08f848d16be 0x3ada094cb6509de 0x7fc52f85910aca) (w 0x23fc2aa891c8353 0x90422288ce88d7 0xbcc03381df0182 0x1ae469d800f00e6)) (q (w 0x14c11c82bf0556 0x15dc0fa81cd0406 0x33542e285c71142 0x1b3c0d4858b0b22) (w 0x1cc439b87830f2e 0xa0c2ee8695072e 0xfc43028c7b055a 0x2d841d686a3076e))) (q (q (w 0x11ac2b288a50126 0x1ec2029c0c91ace 0x24c5b08d7105aa 0x1edc7a088d28183) (w 0x30444686190aaa 0x3066c586a304ce 0xd741ab829b1139 0x6e405b8b250182)) (q (w 0x136c23480e901d6 0x4a4003812d00a6 0x2d942778b5d023e 0x148c2f78d8b0aa2) (w 0x178c6b3846b0aca 0x8e405282aa80a7 0x16442e388a103ea 0x1cc43c187970352)))) (q (q (q (w 0x31ec15685dd072e 0x1a8c1db83f10c0a 0x22940498b61023e 0x3066b3846b0aca) (w 0x309c45082b31da5 0x4040d98d9f14a6 0x2c24680c109b6 0xeac5f585e300a6)) (q (w 0x22946c5809316c2 0x19846b3865d08d6 0x15840e081bd0aa2 0x2d9407384ef023e) (w 0x3a9c1bf8aaa80a7 0x3cac56985bb06ae 0x123407583ad1342 0x154426d865d0ae2))) (q (q (w 0x117c0de81b7036a 0xf242b08d27181e 0x14c1d583a909de 0x3c2060c0e7023e) (w 0x158c1af86190a0e 0x16d411c85a11a76 0xb2417188890526 0x7f44b18a610db2)) (q (w 0x1ccc65681f503ee 0xacc4e48b590e62 0x17c403981b5066e 0x303c22f8b7b19ba) (w 0x35ac32d8a791a4e 0xea435185850796 0x21fc4828053075a 0x6fc5be890711ca))))) (q (q (q (q (w 0x7043fc883d13a2 0x148c07381bd0aa2 0x24c01c80c1007a 0x1cc52f4129823e) (w 0x274459d845d16f6 0xe40e087f90126 0xdfc1ab41a9823e 0x265469382c702ea)) (q (w 0x16a41f885bb16b2 0xe401e89a11ca6 0x337408f81c10126 0x2de433381a90ab6) (w 0x14c1d485510252 0x6f404980e7037e 0x842094c11f0182 0x322c2d084b50b9a))) (q (q (w 0x32b40fa890b14f2 0x6d415989c914be 0x116422f8b7b00e6 0xfd41f78d27181e) (w 0x1fe4094856109ba 0xeac1d486a30382 0x47c01e890500a6 0x30404989d101ce)) (q (w 0x18ac53740538072 0x24f4094c3750183 0x12cc54b884514ee 0x84662788ae83ef) (w 0x19c41088ed3099d 0x1a8c1cb873512ba 0x84453742418126 0x90415988b3148a)))) (q (q (q (w 0x2f4429080651566 0x4c426b81b3036e 0x13440fb8101025a 0x47c0de81c10126) (w 0x2940558bd08483 0x111608f8523037a 0x24c1088a5f099d 0x1cec19b87d88423)) (q (w 0x111410886710f8e 0x121428a8aef00e6 0x1a8c268824109b6 0x6f429181f70382) (w 0x7ec2ef4211823e 0x1e0c4fb858d0d1a 0x1cc4399862f0c62 0x2c6c1ba8ba114de))) (q (q (w 0x25244a089451096 0x232444988ef125e 0x19741f881f70422 0x12cc1f086a30b46) (w 0x24c08f81bd09de 0xeb45da86610a46 0x14c27785611656 0x2d4c5e8424181ce)) (q (w 0x4b409884d70366 0x11ae32e811f037a 0x14546b183cf09b5 0x13bc08f8177036a) (w 0x1a1c1ba8448896b 0x64a224c6a30d1a 0x7ec03380bf0282 0x367c1b28d7d021a)))))) (q (q (q (q (q (w 0x2384171835c80cf 0x232c426894700ce 0x112444b88f11266 0x1c5436c89f70d9e) (w 0x1cc4399873705e6 0xab415f8397001e 0x31ec30285dd0ba2 0x121426d852107e2)) (q (w 0x6e422280730192 0x1a8c09f8ded096a 0x13444d484ef075a 0x7042918093037e) (w 0x3312033c11f037a 0x2fe0be817b0a2e 0xf3c0118af90421 0x2fc0dc8acf016e))) (q (q (w 0x19742b886610382 0x148c08f824108d6 0x14c2778b2b0ac2 0x19742b8806701ce) (w 0x11ac0de866103ee 0x1584291811f0482 0x39c02984ef1656 0x144c63d84da80cf)) (q (w 0x27dc34685dd0baa 0x212c1ba8ba10e66 0x15c423580671292 0x1a8c2b085230482) (w 0x39c27780531656 0x1a32033c11f037a 0x244c0fd89f70bbe 0x356443f88e5120e)))) (q (q (q (w 0x139478484e70e66 0xd7c4af83971d22 0xd5c2fd82ad05e6 0x2ab46dc82a91556) (w 0x148c1f086a31566 0xeb45da85bb1352 0x6fc6c8810101ce 0x47c0db81b30126)) (q (w 0x22ec7698a78817f 0xcdc39a895d165e 0x1f2405f8b730566 0x6cc53384870c4a) (w 0x2dc435181011b22 0x18245b780930382 0x47c0df89a90cb6 0x168c02980671eba))) (q (q (w 0x2fe07383ad176a 0xdc45c81f512e1 0x6d401e8b690ab2 0x1a8c0be817702f6) (w 0xf20a0c11f0126 0x64e6568eaf0ab2 0x2ac5b982b31392 0x299c243862516d2)) (q (w 0x196c08f80930d46 0x18940c941f780e6 0x2dcc29082b31392 0x1cc0fb8a0b00be) (w 0xfe405f81410372 0x1a8c5da85a307e2 0x24c0e08b71075a 0x47c0df89a90cb6))))) (q (q (q (q (w 0x14c03380e71eba 0x24c0738bd30cce 0x3b4c5b940bf80ce 0x22ec01e8a79130a) (w 0xe5c39a895d165e 0x2dca0a0c0930d46 0x50415682b30552 0xc401283fb0b46)) (q (w 0x404049813909b2 0x257c272803c804b 0x24c55985d104b6 0xfec11880408327) (w 0x168c0a040418c0a 0x2dcc10d80410566 0x121c1ef85210326 0x6cc0db8025000e))) (q (q (w 0x3d7402980e70202 0x6fc03381c116e2 0x196c3048093023e 0x3c436d8738804b) (w 0xdd45d08d5f03f6 0x20ec46788fb021e 0x23dc47188b91206 0x2da40e885590026)) (q (w 0x5f40bd8ad9007a 0x7045b881bd0296 0x6fc4d485230126 0x18842904141823e) (w 0x29e20c9c41b159e 0x156404988bb14be 0x2ac5b989c91d5e 0x6e4039819316d2)))) (q (q (q (w 0x47c0e08b710282 0x50632d86090126 0xf42e684e512bd 0xc241868d330c4e) (w 0x353c00782e701da 0x148402080b70b76 0x5dc24383df0372 0x940a080070016)) (q (w 0x3d7407383ad0cb6 0x14c03380930382 0x47c0df89a90abe 0x1a2c4894025817e) (w 0xab468584488083 0x16c458f86050bba 0x148c01286670d46 0x47c0de8f5d01ce))) (q (q (w 0x9603380410126 0x2fe1d48c650ac1 0x50641e85591075 0x14742e8862506b9) (w 0x64e08f817d0a3e 0x43c6ab82d30d75 0x9dc11f881b0aae 0x23ec4cd874900d2)) (q (w 0x238c43d88b9119e 0x14bc0c9803d0ab2 0x18d42ee82ad0d1a 0x19d42ff86050c66) (w 0x13741fa89d9174e 0x1a8c05f865b0ac2 0x2dc47ae80e707c2 0x14c04981bf0382))))))) (q (q (q (q (q (q (w 0x1ccc4fb8375004a 0x2e8439a86d312ba 0x19c02081bd0282 0x214c05b4069823e) (w 0x122c0038d8901d6 0x329c20d817d0a3a 0xea40348afb0476 0x47c0e080e70756)) (q (w 0x96012805300ce 0xd7428f8eef1921 0x24c01e817d1d4e 0x1312034c535023e) (w 0x206c0878d990b12 0x1a42ac88b911f6 0xab439a895d0cea 0xd7c1428a590726))) (q (q (w 0x18743128b850d2e 0x24c351840708d2 0x196c26e85350752 0x3d741d683a919ce) (w 0x329a034c11f037e 0xea40348c730bd2 0x9459585350756 0x96033805301ce)) (q (w 0x19e487855911fd 0x117c0db8ef109b5 0x13bc029811f08b2 0x1a607380250792) (w 0x34a459789950079 0x29bc39a862912ba 0x148c04986a30726 0x2fe08f81bf1352)))) (q (q (q (w 0x20dc4228a5f0fcd 0x144c05f8375148a 0x1cc05380b108b2 0x2f4c6ca85a307e2) (w 0x6f403483ad176a 0x14c29a80930382 0x39c08f80251ca6 0xb1c24381e0817f)) (q (w 0x18140da85ed0a42 0x337459d83f118f6 0x70420a8b831c2a 0x47c0128e5300a6) (w 0x297c49e419381ce 0x2c446588091166 0x2f4c6ca80bf00e6 0x70401280e70326))) (q (q (w 0x14c29a8093023e 0x34a407189f8817f 0x105c28985171ac6 0x2c46938b3b079a) (w 0x14c073811f0126 0x6e2071c069004a 0x385407141939ab6 0x7fc31488b10162)) (q (w 0x43c1ba89dd14de 0x23244a4884b1276 0x14d44d480bf1222 0x6f403480250a46) (w 0x14c049811f037e 0x297c39e40bf8cb6 0x121c527801110ea 0x1cc05681b50a3a))))) (q (q (q (q (w 0x3d4c2b083ef08be 0x14c073865b017e 0x24c08f81c1004a 0x9475580e6817f) (w 0x24c33380530a6a 0x2962071c0bf00d2 0xfd404985a1042a 0x199c1f7845f0ad6)) (q (w 0x38c2b083ef1706 0x9402980e7017e 0x22e2012c09300d2 0x14e04988bb0ab2) (w 0x1a640d85591039 0x2d9205fc6530049 0x177427a40e38cae 0xe4c39989f70d1a))) (q (q (w 0x5040208b4d06ea 0x38c29a865716ce 0x6f401286a30a46 0x367c4674041823e) (w 0x24c01e8559021e 0x1e041ae405380a6 0x122c0758d89150e 0x14c0be851d1eaa)) (q (w 0x19c27b8b47193e 0x2d9c5b2814100d2 0x9402086e90ac2 0x2fc08f81bf037a) (w 0x6fc21b855a8083 0x9432b8041023e 0x19e0d4804080a7 0x17fc11982791631)))) (q (q (q (w 0x2e82034c6030bae 0x26f4071c37517ba 0x1a8c03485dd0bd2 0x20f4049803d0382) (w 0x14c01c811f037a 0x195c0908a9700ce 0x148c01286690072 0x19e6c18ce280a7)) (q (w 0x2ab413381e71a6d 0x14cc298806681cf 0x19e01280530a6a 0x75c53686931b75) (w 0x33141f8861704fa 0x2cec3b285db0baa 0x19c20a8b831d42 0x195c58481210caa))) (q (q (w 0x47c0e0802500a6 0x2dea029c041017e 0x162c0ff83b71a4e 0x2de42d185650b1a) (w 0x1a342ee8bf90bfe 0x1cc4399878313ee 0x1a8c29683751742 0x2fc48789050082)) (q (w 0x274401c81bd107a 0x9402986e90126 0x10e46604067823e 0x244c33c86550d2e) (w 0x274c4868b4700ce 0x158437480410072 0x3cfa01cc02500a6 0xe457d80679b06)))))) (q (q (q (q (q (w 0x13dc3748041017e 0xe601280530ac2 0x274c049c65513a9 0x47c20a8afa823f) (w 0x158427b84fb0072 0x2fc02080530dd2 0x96468c4025804a 0x1063298c9c8073)) (q (w 0x6e2029cc7f06b9 0x944b640bf815a 0x50677d8920823f 0x14320d4c0251855) (w 0x20220d9c02502c6 0x2e4c0d941f78102 0x9462f41b392aa 0x85601289668423))) (q (q (w 0x86e01281ff0e11 0x2c72118c1fb0631 0x1aac480423b804a 0x906355891e847f) (w 0x6aa13bc2c10551 0x1aba169c02513c2 0x13bc4e042e78582 0x11160128952861b)) (q (w 0x112635486ab1291 0x32e2235ca131205 0x212c43588c902a2 0x248225ac0251056) (w 0x318c42d44c58d52 0x7fc3f844cb9076 0x94444444cf9002 0x1dfc67f44d185ca)))) (q (q (q (w 0xd64268835689b3 0x139e0128e3089a3 0x141e16182c511ad 0xd5228ac2bf1dc9) (w 0x13644ca816b03ae 0x59c6d844d98efe 0x155612c81d68a5f 0xe4c156835f1b51)) (q (w 0x7fc76488648aaf 0x156e1568ed88ab3 0x2f322aec025137d 0x155c1cb457d804a) (w 0x16260128b968aaf 0x37ca2cdcdfd10cd 0x24022dac9ff0bd2 0x940d545c19652))) (q (q (w 0x6be01281ae8357 0x6b2260c0250981 0x940d841ad804a 0x143e012850e8363) (w 0x142a286c0250a19 0x94263450b804a 0x132601284c8898f 0x1442261c0250985)) (q (w 0x942284511804a 0x114e012845288a3 0x25aa22ac02508a9 0x944ac45cd804a) (w 0x177e0128a3e8b9f 0x2ee22f1c0251729 0x944c445ef804a 0x17e60128be48be3))))) (q (q (q (q (w 0x25da303c0251375 0x94352462f804a 0x19e60128bba8c67 0x1f7a345c02512c9) (w 0x943da46a3804a 0x1b060128bfc8d4b 0x2f02367c02517e1 0x9464146d3804a)) (q (w 0xbbe01282ee8db7 0xe2a21dc0250875 0x94658438b804a 0x1c2601288348dd3) (w 0x2f62391c0251b91 0x947594737804a 0x1c1601287048e93 0x275a3bfc02513e1))) (q (q (w 0x945e44783804a 0x1ed6012899c8f63 0x3a7a3e0c0251e05 0x943ab47c9804a) (w 0x1f4e01289908eaf 0x3c923d7c0250f5d 0x944f447d5804a 0x1f7e01289688fb3)) (q (w 0x3052012c02515b9 0x2ea240ec6a9042a 0x1154231807900fa 0x1e61de84050fda) (w 0xd94101815705bd 0xe3c18c83171c06 0x1d4439d871f1432 0xef451980790eb2)))) (q (q (q (w 0x223c476892b080a 0x1d6655981b880fb 0x2c47148ccd166a 0x72c087807d11fe) (w 0xcbc49c88c71052 0x201417986591536 0x24fc571867f0caa 0x1a3c6f182ad057e)) (q (w 0x185c42489a10bea 0xf8427d84f50b6e 0x14d44e0854b123a 0x30ca03ec669125a) (w 0x20d630186e70872 0x21a4077815105a5 0x7fc53681c90382 0x247442488af0cfe))) (q (q (w 0x14d42a5807d0d1e 0x24e432c88c70cae 0xa0c2db84fb0caa 0x1aa44a3407d8a46) (w 0x2d1c33d8ce085a7 0x13d403e85609087 0x382a03ec4fb0c2e 0x42c3ec488d925a)) (q (w 0x2704703888c8fb3 0x1f6169892d00fa 0x131a446c2a705dd 0x3bc42a489d97c2) (w 0x1aa448948a19d8e 0x24f43de84c0914b 0x19c66047bd9c92 0x65402a406789e2)))))))) (q (q (q (q (q (q (w 0x180c22080c50502 0x65635488ca80ab 0x20b2458c9df0985 0x1aa449e48b38d52) (w 0x254e51484c091a3 0x115249ac6a91269 0x27cc26340bb8176 0x20224acc10f03fe)) (q (w 0x258e35489030106 0x1e1e1de878708a9 0x22ca4b2c6a91205 0x4640858195065a) (w 0x259e329807c865b 0x13224b4c6a91285 0xf7c7a3496b93ce 0xbc01183fa87bf))) (q (q (w 0x22c608788b092db 0x25c6153802d0431 0xaa24bacb4d0ac1 0x25de10c8e23016a) (w 0x26063708a190a19 0xa9a4c4cd210cfd 0x132a4c8c2a315ee 0x23cc48188f508e2)) (q (w 0x10142a9890c8997 0x6ac4aa8ec28aa7 0x2e605c87f8933b 0x6ba4d4cabf16ed) (w 0xdd442449b18102 0x37c0ce49b5928e 0x26ee0a781ac81bf 0x26f6002800b0269)))) (q (q (q (w 0x26fe24a80d70e7d 0x6aa4e4c5f51a79 0x3360818143019a 0x34424e6c9830c65) (w 0x5e445449cf814a 0x27460b1891c9153 0x1824e9c11f0e61 0x8e455a40618016)) (q (w 0x1161fb804493ab 0x11121fbc2ad0889 0x1aac01249d786be 0x27761f78b8293b3) (w 0x20d24efc20f1309 0x27b45a749e199ee 0x27b674b862b13d3 0x324f8c25b1a31))) (q (q (w 0x27ce12c8b071b8a 0x1622505ce8106b9 0x16cc7944a1388e2 0x25be1d483af12de) (w 0x1442514ca171341 0x28944354a2b88e2 0x28be2b28940945b 0x28d61528c411101)) (q (w 0x301a51bcb930a21 0x19547854a398aca 0x28fe27f84f109ba 0x11741db80731461) (w 0x25e44a64a4588b2 0x1594039876708be 0x168c50f853919f2 0x3cfc4a18ced098a))))) (q (q (q (q (w 0x42c51f8a450822 0x259c0e381bd10da 0x22cc27888a509ba 0x24d42248b4709fe) (w 0x112449a8842943f 0x28fc32a86e6947f 0x28fe22484fb09e2 0x1ef42b285d51285)) (q (w 0x11c449e8ac90b46 0x10f42628bf90bfe 0x13744b38609166e 0x2d1c27888a509f6) (w 0x291651f89350892 0x7d4262847112a5 0x15c24582ab0a36 0xb1c0e5800b014a))) (q (q (w 0x16e414080c500da 0x15430184410b46 0x13744b386090bfe 0x13c445284f709fe) (w 0x15649a8449168e 0x250c6268b3d0989 0x392402a85dd0bd6 0x13744b38609127a)) (q (w 0x259450f84f1114a 0x11245a38a45147e 0x1562248655126a 0x9bc0258b6b0bcd) (w 0x2c4463e85c50b96 0x1e2c3c289af17c2 0x1ef42c5878708ea 0x250c2b285ff0b46)))) (q (q (q (w 0x225c21284dd12ce 0x24f41fe896511e2 0x15421c8bf91c92 0x13c44528935168e) (w 0x1a2036ca3f0892 0x5044d688e10382 0x327c262876902a2 0x2fe449e8ac900da)) (q (w 0x259402a83fd0872 0x182450f884d147e 0x13c445284dd12ce 0x1aa449a8449168e) (w 0x1b66c4848a80ab 0x2622062c67b19d9 0xa060f4822f0c9e 0x30c212c29b1965))) (q (q (w 0x105470a84758bb6 0x11d623a845c8a37 0x336416380b11359 0x17fc14180730186) (w 0x1ddc4c18659032a 0x148c23a83fd0a16 0xa0428d84c508e2 0x19545648605176a)) (q (w 0x259c30489350ac2 0x26b2327c0550892 0xaac08c82c70382 0x117c1db8d3712f6) (w 0x11d41fe85d10c9e 0x654140851b098a 0x17fc5da82830cb2 0x195456485230c0a)))))) (q (q (q (w 0x182402a89350ac2 0x25ea23ac44912ce 0x117c45983b70216 0x70406181c9135a) (w 0x2d34262852312ce 0x24d422484750b6e 0x331a327c0550ac2 0x32ac4d681cb065a)) (q (w 0x25ec21b83b5095a 0x148c5a684c5076e 0x11d42db86e707fa 0x24d42b08655114a) (w 0xcb6224805512ce 0x43c256c6590329 0x25ec19681bf1166 0xff42628523076e))) (q (q (w 0x158432a86e7169a 0x16dc02a8967126a 0xcb622488a508ea 0x2c41638cb31735) (w 0x259c30486551592 0x336425647698892 0x1cc3b489ad0f0b 0x16e4327832d08be)) (q (w 0x260c21b8c310846 0x1b9c1fe850b0eee 0x259c23885230caa 0x11d42db8b4d098a) (w 0x158449a8449114a 0x64f80aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(18,1139531660594716760),(28,69520134529876093897367686),(30,117660227911766),(32,9187325328253854843050),(33,4381495706021261461097490666356870),(34,977373488317800582),(41,73146985798218124566413458),(42,16913211521),(48,96768768565387),(51,1121522765751066831),(52,1062978719843836048),(53,9187528005080359206998),(54,73148092724476232504434830),(56,130302598029450),(59,1035947225669755014),(60,454635022720153215127120197213664087130129),(62,136905439060082),(73,75264303267663686628139208),(75,120410415964299),(92,7895918111459421577231),(93,100948294666186534225584137),(95,932332544376094855),(96,563016481593065532),(98,1135044011000275147),(101,1819514179955556396),(102,10552798666438119464979),(111,66498705451566761984024716),(113,576529479028670493),(115,579416089308092343225110610058),(119,7896026205551489114135),(120,3166841946425577600608726120151796729356886022),(121,990912328102273181),(122,2028404386284037923462673126735878),(123,15089999657227509891106),(126,96217401974833),(141,716156463526002742),(142,1139537164864528599),(143,3383424),(144,2040035),(145,6752197464743073595422),(146,968361341193633816),(148,563016481593065501),(155,963870386419859607),(157,12618090910408166268998),(159,1058470171944280203),(160,9298140883638609731611),(169,136903426179245),(170,1612416773058781222),(173,117570471193471488694116358),(175,16616688732437931716369072554770653190),(178,1825580289944514897476308764278790),(196,8043618170890005594247),(199,108816532174561988472799270),(201,6604650535400697315462),(202,138550679969846),(209,139104060121269),(210,14832836784),(211,9003105606939358675099),(212,1048636),(213,157232243359766),(214,157232243359758),(215,157232243326990),(216,1288046537603203086),(217,3394610782212584628246),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,10847144907794660253719),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,117570471175457090184601610),(251,9297807599670978142223),(252,2089335797133173826439968242941962),(258,10847144907794660253702),(259,10847144912192706764806),(262,1040428282691272873),(264,8389091376),(266,2842752),(267,856725236946700783730016108570),(268,1035927981128999046),(269,4722830383870988599310),(274,15975348768584749072392),(276,833262149740863630),(280,1396172513025007638),(285,68723436568618),(287,136353267327054),(288,136354072633434),(289,38687840102695747849527322),(293,10994520702001000833034),(294,10994736874783114616842),(295,10994736881380184383498),(304,9335110971466762797228),(305,1053944579064430763),(306,1053937981860438154),(307,1053944578930204810),(315,96218408689806),(320,5111783787408468167571788354953385),(323,932341339932188702),(336,1139547061408465069),(338,14362820694),(348,247603725700719154157431570448),(357,111829881547431942942285874),(359,6973693518111768363158),(361,138554706501746),(365,11289668611578937106450),(366,8670960626971927077021),(367,282270278373146871828672757766),(371,127007083323537),(373,1094477526070542490),(374,9003105586046356021395),(375,1425454),(376,1089971177462849682),(379,9335016375533689962582),(381,111611974123661),(385,139102986346675),(387,8633913992795529773222),(389,13356375013869389955087),(390,1139536064883138775),(398,846779546699489450),(401,842273747041992855),(406,9298122897282680619137),(408,9187406391946964574286),(410,136351858475160),(411,175930450763793),(416,96216797290539),(422,9335147000265996673211),(436,576487143736950822),(443,2515266397298923014271456770277404),(450,1139539913844588713),(452,138551150198940),(453,4722884455657577693222),(456,70729023460506727251017897),(458,70729798237272470224715911),(465,1040440927074992270),(467,30226244908204568443682882),(481,12027664488512367419398),(482,74962034928281280528965839),(483,921139219441970303187357696050),(495,38552277366826182302005448295809417350),(500,13208332681419164295238),(502,9298140864396686942298),(507,11879317564),(511,2028466290842674116885172300431366),(515,8634067138824709456076),(517,12765628834200420605963),(518,12175328519691929477130),(521,129207314784426),(530,797231153564221583),(532,1630361895557636173),(536,13893156879),(538,1094495670428459155),(541,12765561280206010277917),(546,8590426160),(547,64640729236572871077548868048787881999),(548,16913465473),(550,8486430102296889712670),(551,12322906976431257542726),(552,1504246261309063182),(553,1504246261309030414),(554,1504245711217672206),(563,1139531665762648237),(565,1135020366264647741),(570,1135034663338778711),(572,12470404365078758055954),(573,12470512453668838203410),(580,995415378779332754),(588,127007485730951),(593,7859263338288086687922),(598,138555176263734),(599,1103480874954039442),(602,708176662587380121594640662619),(604,4722929499351238410332),(605,8929210537655454359691),(606,1049465170840576134),(607,96768768655375),(608,1540279456911474758),(609,1540279456911474710),(610,138553095888986),(611,1540279456911376406),(612,1540278906820018198),(613,7018337710537631101633530939990094),(615,8486322008206566809616),(616,73450656103665879947215002),(620,8965964399368870273158),(627,32342160285471891861487630),(628,37480722140563735033741346),(630,68916704763853643288092819),(634,16712040649),(643,837768498616868922),(645,1558296054712647754),(646,1558296054712647706),(647,1558296054712582170),(648,1558295504352788506),(650,96218609991815),(653,8670987648569691218088),(663,7932942221043364503687),(668,34759975017706601956188174),(669,1026942225773822109),(671,1139544312226742453),(679,1139536064882999453),(680,1135028616763613340),(681,6774904233079173723743311811403790),(682,842269349062525062),(683,1441254696841199744),(684,69519064483545852848431127),(685,1360184405720948774),(686,3440768),(691,194620672491619),(692,122406174417886809864421391),(693,16242262243),(694,73450951463264434129682638),(695,15705358563),(696,1859799),(697,1139544311153205436),(700,576504186167091222),(702,991280),(708,576511335945879578),(716,128106460790951),(717,8634058098081557733406),(724,16980467888),(725,1621353597059530792),(726,1621361843598065704),(730,139103993135292),(734,1117020816129196200),(736,9298276038911934242894),(742,70370824732686),(743,576487142663045134),(745,129207784546474),(751,8389001245),(753,68727597850712),(754,11142189231282564972561),(755,1639378441399271468),(759,1288061931101593622),(760,70372435574806),(763,1639378441399263276),(764,576508584750628889),(765,1135037413930541228),(771,38690238436154151035953181),(779,16711753904),(791,70376865300568),(793,3539072),(795,139104597278925),(796,16980467761),(804,1135043461982863577),(805,15772000427),(806,139103993397424),(807,1135024767734521985),(808,8043744255183340355613),(828,3408000),(837,3506304),(840,111830250545370408986271794),(841,9187568547375361794232),(848,1139547610761887961),(849,3473536),(850,35063091961364546388115530),(854,14351864145614343323654),(855,15503794352),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,2312442300355490579888528234397714),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,21476286592),(864,38690090862199362336251929),(865,3837386676579804241942),(866,3514655),(867,3547451),(868,711647911263723535),(869,9298276034515499049160),(870,842269899086766219),(871,576493191252230170),(872,7600743172038122463310),(873,70370824765462),(874,3547417),(875,932341891634348167),(876,3416349),(877,1504253408134668358),(878,3547421),(879,3383583),(883,1035945575932575944),(884,576524531696156754),(885,14499591230488700059682),(886,32947139636544433371283490),(887,932341341543014539),(888,3187043),(889,3186983),(890,990912328437547147),(891,3186987),(892,4036603678768488501333539082732380446903304226),(893,14647165200672710262850),(894,3318099),(897,14942313105852063088706),(898,4722884455657577725994),(899,123323642009937538569273382),(900,70372703993885),(901,3547439),(902,8929215044004330725581),(903,3186995),(905,1914089222441812010),(906,3383607),(907,139103523512535),(908,3449143),(911,3547447),(912,1058466322848465038),(913,827014676003959742973000204302),(915,10551929466763845296145),(916,86744375574962615928217629),(917,14020088512500852293692),(918,9150404784419448447030),(919,711649014735487006),(923,576529479565672540),(925,3547457),(926,1035908187906162790),(927,2028448957264014187361744988487686),(928,1089951383434608754),(929,6899798441129537486876),(930,7895994680903249608782),(931,1116972981198831736),(932,10552519480646496935950),(938,4722848418062922276878),(939,70376865202264),(940,69519950030907411772162190),(941,9335092958170114023623),(942,1053922586415644778),(943,12507189738243388162054),(944,2810177),(946,13893189767),(950,3383643),(951,1288077325875011610),(954,3514715),(956,136355885326525),(957,59485386955573298366970991795922845730),(958,3394610777814538117142),(959,4722830383871055749134),(960,129754117529743),(961,3288653839),(962,86447494382926367159476238),(964,11585073225236054728730),(969,2434173910989802242703662124556335),(971,3383659),(972,32644945066125572801159182),(974,2974043),(979,932341891634380939),(981,4722762847470307696671),(982,70729798241776068778418319),(983,8590319633),(984,576504185093275665),(985,3449203),(986,1771099123350428139534),(988,7505387898412236316570225952514146),(992,846820508149126327687409426454),(993,1135037413930401964),(994,15503589545),(996,10551929455767118389273),(997,316940156329556390618482655263),(999,15906570445),(1000,109412615340170),(1001,188030850195478),(1002,846824135369716858559388114966),(1003,2332724719933924086383570313297926),(1004,3247018808625449877529),(1005,1802329),(1006,9298001285247925452954),(1007,576510784042164246),(1008,1139547609688121549),(1009,6936818045462168944774),(1014,100949254004974105169363023),(1015,12618090908207934595091),(1023,810742502202146832),(1032,684627416971264024),(1038,4612167953620597465117),(1049,9298276034515499057352),(1050,70730646931632093518168240),(1057,136904500256971),(1064,76171477274750969888473288),(1065,1058448728716075162),(1079,129207784562893),(1080,1058472370632253645),(1082,819735405792378934),(1084,837749804301860922),(1086,927821796849270862),(1088,963869287847886934),(1090,981864992377716826),(1092,1026919683100868776),(1094,96768432914478),(1096,175930450862109),(1098,14832738480),(1100,1134987379708313724),(1102,1932092624492609558),(1104,963870386419859479),(1106,138552827453526),(1107,9187527987488173162550),(1108,1058448728715944075),(1109,175930250043445),(1110,14315123789751940145186),(1112,3247018815224130453529),(1113,138548666703896),(1128,138553901195366),(1131,837768498281513018),(1178,16913309825),(1189,196819561537603),(1190,1612398074985767010),(1191,2941249),(1192,2629919),(1194,1288079525166702614),(1195,29059186736),(1196,2089306092919755649107823954173966),(1197,86446313656174570914635807),(1198,3449209),(1199,15838683224),(1200,576527280542384176),(1201,9298086833846346965007),(1202,138552290582606),(1203,16711164018),(1204,138554169630826),(1205,1292580927314640918),(1206,1044953874295808135),(1207,9335169523212539764905),(1208,69519950035413760916914343),(1209,3383611),(1210,125359024177352),(1211,4665464295148688608783003817214086),(1212,3481959),(1213,34760011924705551143452694),(1214,1855553423341944936),(1215,1058466323519676623),(1216,1292583676697788442),(1217,3547423),(1218,1058448728514674830),(1219,11142297321521979711530),(1220,9187577556224622493880),(1221,2914801762269296582678),(1222,13892698183),(1223,11806898077663377440827),(1224,8597218666330316988586),(1225,8486484121854260568154),(1226,1094477525801844870),(1227,7932924206644854997131),(1228,175933739761724),(1229,2454431560583041301546289728946210),(1230,10552375365460568563734),(1231,66499000599488434212601996),(1232,16980467944),(1233,139103993348298),(1234,963850593868234838),(1235,76168193357941247314985006),(1236,564566551271195428713596698780),(1237,3481935),(1238,138549069357086),(1239,3514703),(1240,1288072926217814033),(1241,4612231017210325631005),(1242,1135040157474242621),(1243,707150362641645626),(1244,2580767),(1245,1288061931101593614),(1246,963857191877664907),(1247,16617236416925606785221221818539524102),(1248,139103523545288),(1249,1139531116141191322),(1250,927828394320977935),(1251,3481903),(1252,16980091053),(1253,968387732895359118),(1254,2351232),(1255,788225053955448971),(1256,8929205979070312210459),(1257,2629760),(1258,770185909051547674),(1259,12684623920),(1260,139102985855064),(1261,2629943),(1262,1058466323519627465),(1263,8670811988390866698375),(1264,70730646931632093517971625),(1265,16980418780),(1266,3449175),(1267,2810143),(1268,12655042961845294653465),(1269,3383639),(1270,316950433453550337364362207254),(1271,391843407506694170),(1272,71032878246906568029356166),(1273,68915671611061580860604555),(1274,1139536064883155144),(1275,3416445),(1276,932341340804694166),(1277,932341891634380959),(1278,14315123807345938333762),(1279,16980418748),(1280,175930450714641),(1281,990912325216264334),(1282,986391133402873998),(1283,842260551895662682),(1284,1058448728581857446),(1285,68915671624570731549229210),(1286,842269348257251467),(1287,1053937981860438171),(1288,1062978718233223343),(1289,4722884447410435317786),(1290,1094504467595583658),(1291,1049464071731642537),(1292,3416411),(1293,2842967),(1294,136350046101534),(1296,136353804197974),(1297,1121524414682021974),(1298,1139547606466412574),(1299,14955417426364607916704153666395979791),(1300,9335110972568019501225),(1301,12765664862997775466522),(1302,1139505274328907806),(1303,9150638968851158327395),(1304,3247018808625449869326),(1305,27808651550416138681237526),(1306,76473745560083579966652502),(1307,1292583126337929242),(1308,2332742055024220923773504356761679),(1309,8486484121853924925523),(1310,138548934582331),(1312,1035930179346415677),(1313,1089973374874959933),(1315,1135035759427665981),(1320,8633787858466026315806),(1322,1058466873409659027),(1323,8486340030308973068315),(1324,14564270256),(1326,932341341542989959),(1329,12416581801),(1330,118211392684167),(1331,8634062630277010899082),(1332,8080642281020750913695),(1333,846779546565034131),(1334,833263249520951440),(1335,68727262117948),(1336,711652309847171095),(1340,7651246166),(1341,102816753819802),(1343,104576695600647841765384221),(1344,16711491729),(1345,4722884429816101527578),(1346,8633918497494601515146),(1347,1053958323832209555),(1348,12322888959833724805134),(1349,2170465435547780508135207559380998),(1350,125359091187865),(1351,6862832853051513225232),(1352,9298275992726473170974),(1353,3416435),(1354,70730241089747271422206090),(1355,8053899350),(1356,7600878300365559554063),(1357,8053997654),(1358,103366643605651),(1359,7651115062),(1360,4722636725238720970766),(1362,120410415939723),(1363,113809588076679),(1364,13651153631026661179442),(1365,1026919682631098536),(1366,8633913992245169733770),(1367,986391134678106271),(1368,21476384896),(1369,8486322025257252348046),(1370,576493741612023834),(1371,576529475739926554),(1372,129756265259150),(1374,990912328639144095),(1376,118211325395022),(1377,113257751429198),(1378,66800641758581733673123996),(1379,13208332681418425950255),(1380,16242229475),(1381,129207784136843),(1383,129207784038539),(1385,139103993348266),(1386,139104060407925),(1387,10884029392041627942946),(1389,1058448728581857422),(1392,27649900592),(1393,1089970077414260850),(1394,139104597401820),(1395,13651108582383788974135),(1396,1859767),(1397,133055739748507),(1398,9335079442422691348680),(1400,986406529451647123),(1401,1117027414004408500),(1402,130305953980587),(1406,990912328639144083),(1407,3481963),(1408,139104060407989),(1409,1139531663749259406),(1410,103915594293390),(1411,96218677321870),(1413,657603620183785518),(1414,32644945066126123295170586),(1415,175930451402811),(1416,3416427),(1417,34760602292582298973298735),(1418,8080642289266014240910),(1419,1103514963975757970),(1421,65977879126102),(1423,15839584457),(1424,1044962122311188519),(1426,16979976365),(1427,96723400743197695362670720),(1429,16980336856),(1430,1058466323049865370),(1432,3449191),(1433,129207314784410),(1434,13892804747),(1436,1026942225639629000),(1439,118211393175753),(1441,1117022465396867272),(1442,125358889951436),(1443,136904500256972),(1444,1026942225639661710),(1445,810742502202212376),(1446,125359158419656),(1447,13872528070710125060121),(1448,113643749973274493660618777),(1450,1914089222441615402),(1451,1914056233065988110),(1457,1053941280395296874),(1462,139104060383445),(1466,12617969311018801094687),(1471,8486186851289478258712),(1473,129207314800838),(1474,139104597270716),(1475,10994736881380184383515),(1477,6715263390866586460175),(1478,120410617782426),(1480,1288077324264357913),(1481,2842911),(1484,4722848418613416312911),(1485,129207784284330),(1487,175930451402781),(1488,21475860509),(1489,986391685037965471),(1490,16711999664),(1491,1693423836756484184),(1493,125358889861273),(1494,1441897),(1495,860209),(1496,206729661849688),(1497,104576031414278396255133725),(1498,1135035764528939229),(1499,134702725243050),(1502,1139539913509298381),(1503,4722776353871411855374),(1506,8043744286519219970071),(1507,12765561280205473407007),(1509,891425031574011810672575840326),(1511,3247018808627060531226),(1513,138554170466505),(1514,1058466323049701515),(1515,11812053097),(1517,932332544376094859),(1519,1396163716932059167),(1520,3514711),(1523,7896026206101178564742),(1524,64684246680382504069873798),(1525,9335142501614104461513),(1526,139104530301141),(1527,15839133801),(1529,1139544861982884040),(1530,136128068440738034159215693611858126782470),(1531,851278747542053002),(1532,16712040679),(1533,1288072926217846801),(1537,1035948325181448397),(1538,981871590655615111),(1540,103367400792108542938767439),(1541,10551947485560401289245),(1542,9335169520463760695496),(1543,1053962173465329862),(1544,138554170474700),(1547,708177872398634426966338822175),(1548,391843407506694158),(1549,1053937981860438159),(1550,73449881340414784414498950),(1551,981886983818403975),(1552,1508765255978467402),(1553,9335092953770993500304),(1554,38689869442725882091987023),(1555,8929066404873044705419),(1556,309521584070549423607439925273),(1558,1441901),(1559,238052857839664),(1560,8486466158039729242251),(1561,579425459663930110101102878920),(1562,70730646931632093518201032),(1563,76473487157030168680571050),(1564,86447494243346119557873678),(1565,122407096840658888262115334),(1566,1139544860908806301),(1567,792729753094414482),(1568,1139547609687875765),(1569,238056952037424),(1570,9298140916629865332891),(1571,9335110971468910543052),(1572,6863008500583537827867),(1573,2974039),(1574,284758853980834210783664201807),(1576,129207314800775),(1577,990912328102273183),(1578,13892116495),(1579,1396179110094872614),(1581,76473745632148873740386504),(1582,129208186962093),(1584,13208337187768711700559),(1585,12765709898993713274909),(1587,139103993299125),(1588,9335169527061367455956),(1589,1062978719844114637),(1590,109412029912708484048838735),(1592,819734300642910255),(1593,9335169527061367455961),(1594,21475860539),(1596,893033),(1597,15839338695),(1598,103375480398456633684475911),(1599,1089975025887764626),(1600,9335119975369697542350),(1602,1002751380978961247444312219663),(1603,129207784661197),(1604,13318999609771288756258),(1606,76473192009122789901680778),(1607,1103515515208163498),(1609,73146911988722182323912850),(1610,8929066404872709161106),(1611,139103993274569),(1612,238056280350742),(1613,15503532177),(1614,8929070911221921120426),(1615,1090000317138518221),(1617,1139547061408727245),(1618,599233709255209296722970951818),(1619,599233709292125307270466224332),(1620,125359158263965),(1621,125358822719645),(1623,247610677356250354299502420008),(1625,797232803033186448),(1626,1639378441399312428),(1627,136128400889713847613745612530154444308486),(1630,139104597016749),(1631,76473745663674071132037320),(1632,1035947225669820618),(1633,1139530567056482505),(1634,8670987639222433071242),(1636,13651153627726985224245),(1637,175930450862133),(1638,13892935819),(1639,1058470171139195019),(1640,129207784562827),(1641,127007486197961),(1642,13208413748962376736809),(1643,11437508310083813433366),(1644,1288077325875011598),(1645,1914123857125269602),(1647,1094495119531794579),(1650,9335115476167982416072),(1651,1139539913643598028),(1652,10551947485560669921311),(1653,8634058129426230116553),(1654,138554170474699),(1655,1094477525197996179),(1656,1338782651207984607975840436797446),(1657,990912328840241299),(1658,1666466560019677234),(1660,12618090910408166268950),(1661,15235178663),(1662,563016481593032764),(1664,14905419600110645796898),(1665,986403780672577695),(1666,851283146058317978),(1667,102816485294234),(1668,819754099772031030),(1670,1049465718582927530),(1671,1058449279075868826),(1673,986375739837407374),(1674,932356186829086859),(1675,981904030141407378),(1676,8486322025257252274310),(1677,120960977592459),(1678,896312544523829383),(1679,120960977551507),(1681,563016481593032763),(1682,120411087610010),(1683,113812742463647),(1684,614092012594657280801826586802),(1685,27506309415048039130251290),(1686,163425616307353245215308726278),(1687,6899902026121131114550),(1688,8670987648019868237962),(1689,1094478076094660755),(1690,1049452526188421288),(1691,109413622153383),(1692,13490266257),(1693,103366643761299),(1695,1288079523287638030),(1696,136355885244596),(1697,118211392708743),(1698,9335079442422691332250),(1699,990912328974688403),(1700,797222905616375946),(1701,13651113095330338922551),(1702,1103514961828012178),(1705,1135011021960085660),(1706,1135011021960126620),(1709,98416425255046),(1712,128657693171867),(1713,788210208669253766),(1717,127007485845639),(1719,13208332681419566997542),(1721,846779546028318867),(1722,1058470171944542378),(1723,6973711525362110013470),(1725,1878064824006098994),(1726,1396179110363324454),(1727,29922832695026112912244742),(1729,229),(1730,64684505060910222651138134),(1731,73148092724476231900414098),(1732,986404327542382734),(1734,8929210537655118545042),(1735,8412701705241391390923),(1736,963870386017198219),(1737,113812943519879),(1738,1135035762850996366),(1739,87421510402063),(1741,837756402579759239),(1744,1049465171377447046),(1745,8412526042313250930856),(1746,71333560152741101678542877),(1747,846779545692659851),(1748,846779546095444138),(1749,846779546095444141),(1750,932325396946477086),(1751,810742502202261534),(1752,968370137823658119),(1753,9335169527061367193780),(1754,842260551761551502),(1755,810742502202245148),(1757,986399381686542483),(1758,963886882651299986),(1759,71032804599555056316268682),(1760,102816753819818),(1761,101716571013289),(1762,842269349196808334),(1765,139104932913357),(1766,968383331963191431),(1767,9298248963432396005392),(1769,1139547611231781052),(1770,7600878270131204579382),(1771,8486321992267675230262),(1772,71032730812578761746538634),(1773,1058470170803527855),(1774,614092012926716688527107997874),(1776,1026919682966642856),(1777,15570690193),(1778,995413179554291858),(1779,1049464069583937707),(1780,96768768532615),(1781,810745251451093022),(1782,129207784300717),(1783,129757942849705),(1784,1288079525166702606),(1785,1139540463399272636),(1786,1139547610761617589),(1787,8633918501343362138284),(1788,108203104088588605979025455),(1789,2810159),(1791,16711549097),(1792,136899801301022),(1793,12765628834750780792858),(1795,1139547610225017049),(1796,139104597401788),(1798,1139547610560626904),(1799,1139544860908757149),(1800,9298140900131283918875),(1801,981883686357368922),(1802,129207314800782),(1803,9150422813659485626426),(1804,9150269673679834308631),(1805,9150404799260976144438),(1806,74959009283906837427200087),(1807,76171477274750967270998184),(1808,986380138286637190),(1809,96768768655499),(1810,128104850071694),(1811,8634058125027981770890),(1812,8634058125027780444298),(1814,842269899086880907),(1815,6936818041062713122950),(1817,9335156008563756302517),(1821,13208386729564038815782),(1822,8744810635517526139046),(1823,76171477274750966398550184),(1824,1049465170437791912),(1825,7637740263871517638790),(1826,8117553796213210980506),(1827,1876144),(1829,467997858884264306003884032134),(1830,4746653365566915461945481910894726),(1831,38884584370724171464149310769110007942),(1832,113810930253963),(1833,113812943659143),(1834,6752296548333794738314),(1835,34759975017706604842237978),(1836,100949106358957323512569887),(1837,113811198763143),(1838,76473561092627450245251228),(1839,564555066033151200969620537478),(1840,6789226075725204021383),(1841,1116991675178483832),(1842,824246153319178382),(1843,9298122849998177460310),(1844,9298249001915302977622),(1845,13355924648408021327914),(1846,1035945026109628550),(1847,1058449279075877039),(1848,8043492070650799120522),(1849,7637744776267170939016),(1850,7600770212331275804806),(1852,13651113095330339184727),(1853,1026942225639727261),(1855,124806650757288),(1856,8412557571359201657000),(1857,1026919682631073959),(1858,8929206002164486258781),(1861,1135007722015465502),(1862,950362888018804883),(1863,175929981001745),(1864,9150548930945954291766),(1865,113811198918801),(1866,16242204855),(1867,103367622207080622914215958),(1869,846779546565255338),(1870,8080516174183870578843),(1873,1396179110363324438),(1874,8375664084311025746090),(1875,1139513522210095258),(1876,1441222257891737629),(1878,927840490828922958),(1879,8486430115490425069607),(1880,981870484633411611),(1882,32342160285471893740576790),(1884,963853886832238615),(1885,8633913996085943459883),(1886,70729023428980979902242951),(1887,711654509138894875),(1890,7896044219949998620695),(1891,963870386016215063),(1893,12281905238),(1894,1035926881885814886),(1895,9150620988537844391975),(1896,1094476967924981783),(1898,1396163716931960863),(1899,1058470170803527819),(1901,127008023109774),(1902,824252750724522122),(1903,71031291808897980798419078),(1904,8043618171433854951451),(1905,9150688561780017922200),(1906,792729753027199111),(1907,1711436585126035516),(1908,8670987639219748421766),(1909,9150512881256066572303),(1910,1067478468093370536),(1911,963869288183488598),(1913,76473708765677375007981749),(1914,73148092724462484783751307),(1916,9150548933144977547322),(1918,76171514168238017326309580),(1919,1769565),(1920,8486484108109022879815),(1922,842273747645841542),(1923,932341341341606023),(1924,8486466127797655748697),(1925,5111736737223424341354503776206936),(1926,129206509232267),(1927,932356185419800747),(1928,8707921662516351344815),(1929,11584825526706189361181),(1930,11585118260681968443421),(1931,626466576398653769611267530779),(1932,100617059377291),(1933,6936818045460759527558),(1934,842257802512646278),(1935,1139531116342124698),(1936,9150427321111833264248),(1937,76170997623353713144184988),(1939,986407629835854027),(1940,9335169520463760752840),(1943,9150639029331210920134),(1944,100617059385513),(1946,626468388938715869480406302854),(1948,109412029908202684592807978),(1953,8929210537655118815371),(1962,8929291605748087439565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc623b4c7850891 0x6543c2c1ff021e 0x2c432c88b305de 0x1cc3b489ad037e) (w 0x1da6224865511a2 0x36841968029018d 0x180c038876908be 0x1ddc4c1871f0c9e)) (q (w 0xff461884710a16 0x32ac5a686e7098a 0x148c32a84750b6e 0x11244b389350ac2) (w 0x107a196c8a500aa 0x6fc4d64475886e 0x193e08781191166 0x12b23b4c6a911c1))) (q (q (w 0x10ec3bb86c70f12 0x1aa451e884d0282 0x11244b384c508e2 0xa4c6fd84c88283) (w 0x258c0ca810f0566 0x70432c88b31012 0x1aa460b89ad037e 0x259432a88d1077a)) (q (w 0x259c4528471065a 0x13243b589830892 0x8e432c81950c9e 0x1da46ec85db05de) (w 0x2b2429184750282 0x182432a88d1077a 0x1542b0832d12ca 0x259c45284c508e2)))) (q (q (q (w 0x5043b447878892 0x193c4bd83fd1dae 0x12b42248967098a 0xef456485230f0e) (w 0x18242b0865511a2 0x2594224805512ce 0x361a0a0c8a5065a 0x2622256c00b1596)) (q (w 0x1d8c1978a9319ea 0x11a403684c90396 0x259432a88d1077a 0x193c2db8531065a) (w 0x24d45a68659032a 0x11244b386090ac2 0x3a8a036c8a500aa 0x52c1a487250e32))) (q (q (w 0x33146f1806d0a42 0x176c11c8eed095a 0x13d429886551592 0x193c2db86170502) (w 0x6543b482d5114a 0x24d40a08b4d0cb2 0x1544b386090ac2 0x34dc1fd406d8892)) (q (w 0x26b21a4c219004e 0xb1c0ff81c11316 0x112432a88d105de 0x174403643fb855a) (w 0xd241fd82ab130a 0x17b414081950c9e 0x16dc27a86170cb2 0x25944528141169a))))) (q (q (q (q (w 0x24d42b08655065a 0x112402a89670c12 0x6cc4c2876880db 0x3b1c23882c70692) (w 0x131432c85ed0502 0x16dc27a8617135a 0x6f429b81c7038a 0x148c452806d1952)) (q (w 0x182449a85610caa 0x1b6224805512ce 0x13142388a3912d1 0x2ed42d185b7169a) (w 0x148c1968965114a 0x24d42b0865511a2 0x656224805512ce 0x185c4b6828107bd))) (q (q (w 0x32a40e381c50b6e 0x6fc05a41b38caa 0x25b414080c307be 0x2d3456785b70c2e) (w 0x65403681b30282 0x24d42b086551592 0x15422489670c12 0x1c7c7514055865a)) (q (w 0x2472f406d8ed6 0x7e46964141801a 0x31c02c8070832b 0xb04739405988ba) (w 0x29b405881ca8367 0xa0606181ed065e 0x3c0df82bb0165 0xcb606182810666)))) (q (q (q (w 0x156224865700a9 0x28a42d484250bad 0xf2422f8f2f0bd2 0x14d42a185471382) (w 0x195c6c1811d0ac2 0xfee02a85710cc2 0x2724564861b0d31 0x15465982c715a6)) (q (w 0x1df42be88de884b 0x1a640a4837b0202 0x76c30d81a301f2 0x72c5698ac91cfe) (w 0x349c057829b143a 0x152c2918425164a 0xfe430182ad0482 0x17c1fe85ff0b76))) (q (q (w 0x31ec797845908be 0x15844e08b1f0a6a 0x237a07cc0551b06 0x1aac4a244258d56) (w 0x11a423886270893 0x131639d838e895b 0x212c1b2843b0eee 0x9042a585230d56)) (q (w 0x303c1f88605055a 0x15844e085470a6a 0xe3a21dcd8300aa 0x5641a289730e62) (w 0xb24355884b06ca 0xcec152843b095a 0xf2c2b782410a96 0x303c1f88605055a)))))) (q (q (q (q (q (w 0x15844e085470a6a 0x61221dcd8300aa 0x34ec790864f966a 0x10ec21286ab06b2) (w 0x1a54347854b07f6 0x3e42f48c0f079a 0x15844e085470a6a 0x38a2392cd8300aa)) (q (w 0x1c9466682650536 0x17a460783f10c0a 0x151c4e080f90bea 0x1542b08d830a6a) (w 0x108c787826481f3 0x151c392c279199a 0x1df62b0876980aa 0x98c13380a91ca1))) (q (q (w 0x1e260a5850c8f0f 0x1ef61328c1b1ca1 0x17cc2db84230dcd 0x2e943018605199a) (w 0x1541fd80f90efa 0x1d6e3ad8c0e8efb 0x13d41da8bf910e1 0x22964e08ae490e3)) (q (w 0x3e427a88710c86 0x1df402a85e907f6 0x25c415146439b06 0x16e411786048efb) (w 0x17cc2db8c349167 0x16a43018ba50c0a 0x21e416a8c1891a3 0x26a46f58eef1a12)))) (q (q (q (w 0x2a40588281065a 0xf3432c8d1900e6 0x17a41638c0f0caa 0x151c4e084f50bea) (w 0x22cc2b089670a96 0x3e44688d830c86 0x1582140c05507f6 0x17f433f832d8d1e)) (q (w 0x10dc2b0487980aa 0x2b246188ad30846 0x21e427a8bf90dce 0x15446882810ca6) (w 0x3e632180f907f6 0x3e2140c32f0cfd 0x397207cc0551656 0x7a40f08d41150e))) (q (q (w 0x6d4058851d058e 0x117c52c81cb1ca6 0x2e0c1fa85ff0bea 0x15429a84fb07de) (w 0x2502321c0f909fa 0xe044cf48798d56 0x1c07f8799084a 0xbbc16380b303d2)) (q (w 0x3fe03982ad00aa 0x14723ccc6ab1cc5 0x79406fc16d01be 0xafc05787990706) (w 0x190c0de887901fe 0x296427d853509fa 0x2e0c2ee83ab08be 0xbec20b83fd07de))))) (q (q (q (q (w 0x1541fa85ff0bea 0xfbc22c8cc301f2 0x72a07fc0f900aa 0x2eac22f8197036a) (w 0x35144fa84a70d36 0x3e420783b5093a 0x190e02a80ff1b06 0x79417780351559)) (q (w 0x2af42128387161a 0x2eac0cb81cb19e6 0x2db42ee849d10f2 0x154253869b06be) (w 0xaac17741978296 0x115c27b819691e3 0x12742fa8d450c86 0x360c4fa83b516da))) (q (q (w 0xff402a80ff01f2 0x65e20a8417081e 0x347c24e8cbf0915 0x3e41fd89f515da) (w 0x360c0cb805501fe 0x7840f2879888af 0x346c68f864383c6 0x65c22b85350eca)) (q (w 0x1aac415419780aa 0xe041528a3108af 0x2eac25381cb0d36 0x29c6118a1d076a) (w 0x3e426e83fb0152 0x3fc02a89c100e6 0x11c445849359b06 0x198c16489451192)))) (q (q (q (w 0x6d40db80ed0cb6 0x13e44158a3110d6 0x1cc26e849d0952 0x352430140ed8d56) (w 0x14042f98441038a 0x2442220c9c1076a 0x190c22086ab01da 0x65c12080f9126a)) (q (w 0xedc1fd86e70eca 0x3fc02a845d08b2 0x372c1da40ed9b06 0xe3a220c4f70dce) (w 0x110407644a98ec2 0xfec07c80ff1b06 0x104467340ed80aa 0x110607680f900aa))) (q (q (w 0x24c42208c0d1865 0x65c07f83fb00aa 0x3e23b0c6ab01da 0x360c07687611086) (w 0x210e355884a8ec3 0x5640b18a1d037a 0x1a6c33180529163 0x22c4695405380aa)) (q (w 0x14c152842508e2 0x196c22449358c12 0x117c1db893512a7 0x2c032805f00c6) (w 0x13dc22084230482 0xecc1d784a7094a 0x65c07c84dd07f6 0x65e3b080ed07fa))))))) (q (q (q (q (q (q (w 0x1e62220cc2300a9 0x16cc22082bb1602 0x2ce421c86030bfe 0x1542808d831756) (w 0x3b407f80f907f6 0x1d8432a81970ec2 0x1546e58b4681db 0x30c76d40f98ac2)) (q (w 0xebc2f986030a02 0x2c7c67240ff8752 0xfee061845e832f 0x11061da86af07de) (w 0xff458681b305dd 0x177404b851900e2 0xedc3ec8456812f 0x109478b8097181e))) (q (q (w 0x1a6c1af837b054a 0x11041d584a7093a 0x21e40cb85f50f32 0x11407f8b4519ce) (w 0x126407c8a1d1936 0x158426e805513c6 0x3b40e481c70382 0x25c0f4804481f3)) (q (w 0x70421283871b36 0x17d407681c9038e 0x1a6c1af887916da 0x108c6a2814b094e) (w 0x3e408e8cc11862 0xeac4f183af19ce 0x11602a8561093a 0x27401f82c500b1)))) (q (q (q (w 0x2bf41bd86430f32 0x1a6c2fa8423008a 0x12745b68c3119ce 0x71c1d583af094e) (w 0x278c08e8cc101da 0xfe07c856100aa 0x14041f783fb14b1 0x1544f1811d007e)) (q (w 0x3e407681c90ac2 0x1544f185611c0e 0x180c63d83fa807f 0x1a3c21d8424808b) (w 0x17a42a38c0f0792 0x360c4e08cc3008a 0x15401f853501da 0x246c3c988d2812f))) (q (q (w 0x239c48a8919117a 0x289432c8ec712f6 0xa9404b866912ce 0xedc0e081c90a46) (w 0x378c17783cb0792 0x1814061845d07fa 0x151c2f48c0f07e2 0x270429a80450bea)) (q (w 0x154076803f1b06 0x1da4061845d158a 0x1a5460783f10c0a 0x27040e080450bd2) (w 0x151c29a80ed1b06 0xfe02a803f0a96 0x380a04bc3f1181d 0x1e8c2f340ed8eea))))) (q (q (q (q (w 0x1e4411e86ea81f3 0x2f2c2e381cd0442 0x25e457f858b0b22 0x9940328f4281ff) (w 0x65e5a38878823b 0x6ce01f8b47047d 0x24ea03ec07d0891 0x3772110c6ab168e)) (q (w 0x23221fdc62715d2 0x10ee355882b021e 0x1aac220c3171191 0x10ec263876b0e3e) (w 0x196c32f8221077a 0x129c26e83fb0592 0x339c0d984f9093a 0x288402a83b3075e))) (q (q (w 0xf6224cc4f709d6 0x89c02985a1000e 0x88411c85b30c0a 0xdec62685c90f32) (w 0x31cc34d85dd0bea 0x14440a588b1084a 0x1d9c3b18aff1432 0x101425383ab09ba)) (q (w 0x11c42b581970366 0x13ac510849900fa 0xecc67384070482 0xfc25283af093a) (w 0x10ea029c4f700aa 0x88427c8cf90cc6 0x28840d980531812 0x126403e84dd09d6)))) (q (q (q (w 0x127467384070482 0x13dc02a803f094a 0x329a029c3af0766 0x148c28541b38a6a) (w 0x1d8c2ee8a1918e6 0x10146048c4d08e2 0x88451081b30482 0x8fc26e8055168a)) (q (w 0x1e621d9c879007e 0xf660f881eb03de 0x232224cc5471945 0x1c7c18c84a58d56) (w 0x7d421d8cf90ed6 0x6cc2d082410cc6 0x15ac1fa83ef1442 0xecc1da8b451756))) (q (q (w 0x1541ec849919ce 0x1f402984dd007e 0x3022275cb470767 0x11c4492850b1436) (w 0x245c5fc8523080a 0x23e44f189091252 0x1540d984eb0b02 0x1f402984dd007e)) (q (w 0x1f8203ec3b309e2 0x15403e81b38a8e 0x19f4452407d8766 0x15403e89a10afe) (w 0x3ca203ec3b309f6 0xf6402980550b0a 0xfd403e860912ce 0x13ae355893a8767)))))) (q (q (q (q (q (w 0x13ac2d989c90f31 0x2c0430489670766 0x17fc02a807d0d3a 0x13e61de89588767) (w 0x137427c865b0441 0x2884252803f047e 0x18244b383d9168a 0x70450e422180fa)) (q (w 0xfc11f8eeb0122 0x8841568a5889f3 0x2eac4158053076a 0x18244b384f907b2) (w 0xecc2f9865f00fa 0x1aac177807d00aa 0xef425484c08443 0xd7c234865b09d6))) (q (q (w 0x18fc181869b07f6 0x296415682bf0f32 0x2d141da8a210442 0x13741d985f50be6) (w 0xfc11f805500a6 0x1f4304896707b2 0x1a7413f8aaa8443 0x16a450a8c670b66)) (q (w 0x325c79485e91342 0xf6402a80530442 0x14e03e860912ce 0x12b2110c65b00f9) (w 0x131c519876b1932 0x90432f84a50876 0x1a3c2ff43b39442 0x13ac1de83b30953)))) (q (q (q (w 0x288420282210ade 0x325c1fa8241032e 0x14d42a3830d09fa 0xf6402985231382) (w 0x1f43048967047e 0x14e26e803f00aa 0x380a03ec98505dd 0xc620cbc7751dfe)) (q (w 0xb541668047032a 0x4b409884410e8e 0xedc1e084db0202 0x12941cf846900a6) (w 0x168c2ff4195925e 0x177413781950b16 0x1c743c585cb0b8a 0x101458d81970f3e))) (q (q (w 0x13ac62388790d56 0x199433085710932 0x14c01f80550cae 0x11dc23886090a06) (w 0x1542f48068832b 0x22042dc85fe8443 0x8e42ee8df5186e 0x65c3cf85cb0b8a)) (q (w 0x88448684051636 0x70432c86690242 0x1540ca8a21054a 0x656238860900a6) (w 0x2bfc2e582391929 0xbbc0ff83190e36 0x4b40988643184e 0x30820cbc4a50202))))) (q (q (q (q (w 0x1cc63d84550bba 0x6e41db8dcd07b6 0x21e42b2819709b6 0x19842b884eb0442) (w 0x70445884250cca 0x1824029803f1442 0x12a42b041978296 0xbf455542218cee)) (q (w 0xd641ab867f045e 0x270434a85b70c2e 0x11062b0826f8bea 0x1a5c254c4f51381) (w 0xa9448482210882 0x65c32b805300aa 0x11c40ca814b0a12 0x10ec361419588d2))) (q (q (w 0x13143c64197894a 0xbfc25685630b16 0x1e6431f869906be 0xab436182ef164a) (w 0x129421d85a30b76 0xef432f85ff0c06 0x197458f8a2109d6 0x6fc22485611382)) (q (w 0x259c02a805307b2 0x52c3ac4441832a 0x172470180730472 0x26ac57f877508aa) (w 0xb2418b871b0e3a 0x1774291868f1bba 0xc0c07d44ad880a 0x12b42b040fb81ba)))) (q (q (q (w 0x13ac252843b077a 0x14c0df865b0cbe 0x12cc02a85e910f2 0x12c407d83fa895b) (w 0x1e207dc5430c7a 0x1c6c44988071356 0x65c18b85770cda 0xecc32f8e91096e)) (q (w 0x101428185850ade 0x14c2b0852310f2 0x11a425983fb0592 0x65e32d84ea80f3) (w 0x12b417781c100f2 0xed41f085610d1e 0x6fc2f484b301f6 0x17cc0298449037a))) (q (q (w 0x259c1ec80550882 0x65a03cc469032a 0x259c2248079077a 0x19745104079832a) (w 0x6544b3844900f2 0x154595824080f3 0x7ec64440fb80a6 0xe3c18c8bcb06e2)) (q (w 0x1e6c39d871f1662 0xd5411c85c70f42 0xbf400280ab155a 0x384c1ef834905e6) (w 0xef40878a6d045e 0x17d434a82ad0aca 0x20fc45e867f0bba 0x220c40f8915120a)))))))) (q (q (q (q (q (q (q (w 0x13d430b891b1232 0x14d41f085b717d6 0x8840df85611382 0x6f4334803f0382) (w 0x259c304805500a6 0x3ec32b86550cb2 0x14d448b419580f2 0x1e402a819513c6)) (q (w 0x6562c08e0c80f3 0x65e3ba8eff0a15 0x10142b285c50f3e 0x65e202819685fb) (w 0xe3c1998dc11481 0x18140df82ad045e 0x1584347867f0cb2 0x1ce43cf85c90472))) (q (q (w 0x6f420282fd032e 0x259c32a81950bba 0x65e02a805300f2 0x2ac3b38cdb0555) (w 0xef41a483df0992 0x241411782c7021e 0x196432b8605117a 0x15841da868f0cfe)) (q (w 0x17cc2fa85dd007e 0x15940e08079032a 0x207c4b386551232 0x1540298581037e) (w 0x150c2b04197832e 0x15402981970667 0x28643c4826e832f 0x140558763155a)))) (q (q (q (w 0xef41a483df0992 0x243411782c7021e 0x196432b8605118a 0xed4291868f0cfe) (w 0x6fc41383330ac2 0x65c48d89370382 0x17cc2fa8581007e 0x1e432a81950bd2)) (q (w 0x14c595805500a6 0x1014352419580aa 0xcce0ca85fe832f 0x19dc2db857f17e5) (w 0x65602a81950666 0x199421282d50949 0x28e43cc8a2106f6 0x17fc4e485a30b76))) (q (q (w 0x171430c85dd0d32 0x2bfc02a81950aca 0x142c3b887b30ee6 0x2c82199c079080a) (w 0x10ec2648319076e 0x19845108663094a 0x279419984eb0b62 0x142c3bb87710e3e)) (q (w 0x2fac43c856b080a 0x1e401f85231382 0x182402a83d9037e 0x14c2b081950482) (w 0x159477f81968667 0x16145648c4710f2 0x126403c8053007e 0x65412080550c12))))) (q (q (q (q (w 0x27020cbc3330c52 0xe3e2b0868f163e 0x14c1ec819709d6 0x65e1998055032a) (w 0x6540cb850301f5 0x65e0ca895301f7 0x10ea199c0530ac1 0xef451983b38cbe)) (q (w 0x90432e84051442 0x21e419985230a6a 0x112402a81bf00f2 0x6540cb84eb01f6) (w 0x2f841d984c88877 0x28841de858b0f16 0x168c623865d0ac6 0x15844d085350a8e))) (q (q (w 0x11240cb84eb0876 0x6fc03c803f01f6 0x1e602a8053032a 0x90442587290969) (w 0xccc29185350a96 0x1e450e805510f2 0x14d45f589c081f7 0xfc07d8561032b)) (q (w 0x1aac02a805307b2 0x139c43c40fb8cba 0x90432e8beb02a2 0xccc29185351382) (w 0x1aac403884b0102 0x287401f81c50392 0x65e02a83d900f2 0x3ee0cb866501f5)))) (q (q (q (w 0x210a0cbc6ab100d 0x34fc0858457038a 0x318427543b3835e 0x311c2b685a30ac6) (w 0xfc2f481951342 0xecc3718b310a8e 0x28842b085350482 0x15402983d901f6)) (q (w 0x210a21dc079143a 0x286421d88791766 0x152c12083b30dc2 0x28742b085230a6a) (w 0x288402a805300f2 0x15c6d443b381f6 0x3ad4063842500e2 0xfe434a88790482))) (q (q (w 0x148c29a89c10216 0x115c30286030b52 0x71c0e482c10ac2 0x24404082ef032e) (w 0x3ec51083b300e6 0x14c02a83d9143a 0x302c461405780f2 0x19643f382fd0caa)) (q (w 0x16dc27a8de30bba 0x1542a580531382 0x142c3bb89831b06 0x101402b896708e2) (w 0x16dc6f140718a46 0x1fec07dc9c1018f 0x2041778d8300e2 0x1c602a80570122)))))) (q (q (q (q (q (w 0x65e4e085f509e9 0x1540388863145a 0x158402b866900f2 0x654401407180a6) (w 0x2041778d8301f6 0x65443340fb8122 0x1c42b080fb10c6 0x1e4029803f00aa)) (q (w 0x1c602b89670c12 0x289404086570ff1 0xbba07dc4f50bea 0x2442db80fb1bc6) (w 0x195c6c1885d1382 0x14c02a80710ac2 0x154595805700f2 0x474131407180a6))) (q (q (w 0x47629a805481f7 0x1582120c3fd08a9 0x15a08ec053023a 0x88433f42639166) (w 0x14c02b85b904c6 0x12a402b426380aa 0x158402a81ef0bea 0x24a21d9c05305fb)) (q (w 0xed21ecc57f1342 0x151c2a183d909ea 0x11c448643d98ac2 0x1b8450c86570a1a) (w 0x17a442381511a7e 0x1584291854b07b2 0x58c137883887b3 0x1a3c273814b02a2)))) (q (q (q (w 0x16042b085230a96 0xecc03c8a2507b2 0x14c02b807112ce 0x148c56a426f80aa) (w 0x2864549850b0c26 0x15941de84550ea2 0x37c2212c471080a 0x236221dc163146e)) (q (w 0x2a5a220cecd1bea 0x19a4220843b08e2 0x259c1ec84050caa 0x98c1d98079144a) (w 0x14c02b826f00e2 0x195c152443b80aa 0x9bc21d84250676 0xecc03c8a2507b2))) (q (q (w 0x14c02b807112ce 0x3bfc273444180aa 0x109432b8a348893 0x28941ec826f0876) (w 0x259c13183b300f2 0x154029805700e2 0x36dc6fa8838884b 0x10ec2a584248877)) (q (w 0x9bc220844902a2 0x1541d98a2507b2 0x98c038807900a6 0xbba137c05712ce) (w 0xef46f186e501fe 0x24140e581af0bba 0x195c19780ef0346 0x196433f8565117a))))) (q (q (q (q (w 0x6541f085b71236 0x24642b0854b1382 0xfc17986450caa 0x259c30480710cd2) (w 0x245403c885f00ae 0x14c08e826f122e 0xbf4709405780aa 0x474131826f00ae)) (q (w 0x1e74286405780a6 0x29ec11c814b0b8e 0x140558aad0556 0xcc423883df0396) (w 0x19fc56186570692 0x13d475685dd0d1e 0x1aac16082bf0576 0x14d447a854b0a46))) (q (q (w 0x15944e085b70c0a 0xccc0ca88fd11f6 0x15447c80530c12 0x15c01f823f12ce) (w 0x3ab46fb88ce80e3 0x17742fa822f1626 0x16dc11084f50cfe 0x22e403882ef11fa)) (q (w 0x6544e085b70c0a 0x8fc4b386090666 0x23ec02a88f900a6 0x8fc32c803f00ae) (w 0x8fc32a8057007e 0x2b8201fc03f00ae 0x1fc0d64053823e 0x15e238850c80ab)))) (q (q (q (w 0xab4038c03f00a5 0x3be01f85cc80f3 0x3fe32b807911a1 0x3ba08ec4710991) (w 0x2cac07f41a380e6 0x8be01f811e81ff 0xd7c11fc03f0351 0x16e46f7867e84c7)) (q (w 0xbf615d8daa84df 0x23d429a8c810d2d 0x11a4561832f88e2 0xb5430a86190c52) (w 0x22e42ae87b30cd2 0xcc601f80ff0cb2 0x2b0c47f8469065d 0xcbe31480ff0cd2))) (q (q (w 0x52c0be876f10b5 0x15743d985350f72 0x1a2c36286791622 0x233c32c88b9007e) (w 0x19a456188ff0662 0x2ac434d433381fe 0xdfc1378eac8767 0x52c1ab8ea70d2a)) (q (w 0x23d41d985231426 0xcbc30c82c90666 0x1cc42ae87b30c52 0xcc4467803f023e) (w 0x3fc3348ac311fe 0x11c419988f484df 0x19a4561826f0dd2 0x159407f88ff007e))))))) (q (q (q (q (q (q (w 0x3fc47d865311fe 0x14d423a426f8caa 0x17540328ae5065f 0x9bc47e8ad30bd2) (w 0x16e44d0433181fe 0xcbc34e827b1d5a 0x175403283310c8a 0x9bc47e85e915a6)) (q (w 0x155a137c12101fe 0x1a64481427b84b6 0xd7c2ee86290d0a 0xcc60318474865f) (w 0xcce272810b0985 0x28641d9c03f0cf1 0xf7e54983b287b3 0x17c2212c03f0d15))) (q (q (w 0x110616a843b807e 0x1ba2224cbe10991 0x2f842124457807e 0x12a608c86d2894b) (w 0x19e2256c55308a1 0x102c5fa44b19af6 0x286429485250a22 0x19e45cc83bf0772)) (q (w 0x1ba21dfc4050f96 0x172a205c57b0aea 0xefa25ac1cf03a6 0x11c43e5840b0736) (w 0x101433c8b11096a 0x6c422584c8877f 0xfc22241b18a22 0x12d64d586a28817)))) (q (q (q (w 0xfc19b827b05dd 0x217405c81ac89cf 0x164c62e88808173 0x96c77782a3041a) (w 0x13e65aa86a289d7 0x13f60d586c50849 0x15f21bec37d1b09 0x2bfc3514509855a)) (q (w 0x14963c183188a33 0x1a8a294c35f0351 0x1ebc3fc455392f2 0x1dfa2c9c03f0adb) (w 0x3ac17845d5807e 0x19b606886b68c87 0x144233bc2f50d6d 0x19f62028e6b0c22))) (q (q (w 0x2282352c21314b9 0xd7c20546b78376 0xdec5db86988d87 0x1b9612d8ad28dc3) (w 0x92357c6af1381 0xab448486af0fb6 0x171a375c03f0afa 0x155c11c871b985a)) (q (w 0x47c351873115fe 0xab4375890b0aca 0x2434487803f0afa 0x1802375c03d0dca) (w 0x171c2ee8df500d6 0xf42ab823904a2 0x1a8c57f811f0e62 0x47c39886bf007e))))) (q (q (q (q (w 0xfc486890b0aca 0x1b9437589110caa 0x2a5a035c03d121e 0x47c4be46018b0a) (w 0x1b9630285a30d7f 0x1a9c375ce690a12 0x180603589130c02 0x1b9648986a70dc9)) (q (w 0x14a394c06b0a12 0x37fc3be4739855a 0x217420487448eb3 0xaa40ef81af0d72) (w 0x1e0c2f0831305ae 0x185401081f503f6 0x162c179858d0b8e 0x260c4bc8aff0f66))) (q (q (w 0x1a8c2ae85a31102 0x37fc2b287050c66 0x944486860500a6 0x1ce43ac823904b6) (w 0x239443f8907007e 0x244c01e890f1176 0x2444300890b00d6 0x2bfc38d40218e52)) (q (w 0x96c48685650d46 0x242c01e87590472 0x244c3158911007e 0x1804010803f0e72) (w 0x2442010c90f00d6 0x3a74328406b8a12 0xbfc41e885314de 0x1ac6d4835f06fa)))) (q (q (q (w 0x24440f489131cd2 0x96c56484eb0caa 0x1ae01e80210ad6 0x96c03585e90dc1) (w 0x842b58ac909d6 0x16cc4d04021807a 0x1b8461b888100d7 0x15ac2f4803d1592)) (q (w 0xab42d1896085ff 0x2444275c6030bfe 0xfc44086450c03 0x19462f486990c52) (w 0x1c6e564806b0ad5 0xf4440837b0ca1 0xbfc12b871b0ca3 0x181217fc56b007a))) (q (q (w 0x1bac488471b8e72 0x2b2432a803f05fe 0xb7629d82dc85ff 0x268412b82330ca1) (w 0xbfc01e8ad30b52 0x1bae73486be8a77 0xabc6bf82d70629 0x1634044808f0562)) (q (w 0x7fc10d82f30522 0x24442dc8a231102 0x243c45d85a30dd6 0x25e4319871f0e16) (w 0x8445188f30d46 0x8e412b82918e36 0xa42394c53b007a 0xbfc3948b9b0a76)))))) (q (q (q (q (q (w 0x1cdc30683148523 0x34042288703085a 0x26bc319871f051a 0x12441dd80530d16) (w 0xed4179858f0b1a 0x288c2db888103fe 0x168c37589110b72 0x22ec472887f120e)) (q (w 0x1a8c4bc890f1212 0x1c6c48980211146 0x2e6c479853b0522 0x17742ed83fd0ba6) (w 0xa4617f87290bae 0x10145cc860b0b89 0x3bcc34d89050a46 0xed435f837b0c8e))) (q (q (w 0x1f142d889111102 0x17d46fc890b1446 0x180c2d185dd0be6 0x22ec01e87390c0a) (w 0x25e4486890f1212 0x23cc14886a315fe 0x24421ddc0211146 0x168c3758df91446)) (q (w 0x25e4451890f1176 0xeec38d80210d46 0x2442148c291121a 0xbdc34c43bb8afa) (w 0xbde27586291cd2 0xdec32386af0d35 0x1bac48485f51102 0x168c01e82f70bfa)))) (q (q (q (w 0x1c6c2d789110b66 0xbdc2f986ea885b 0x16bc488842d076a 0x242401e85b30b62) (w 0x37e217bc71b0b46 0x10b6487890d0aa6 0x12462d4855b15a5 0x228c45d84310efd)) (q (w 0x154e050845e8a77 0x156e10d8b870359 0x15a461d81110355 0x154c42e855b0116) (w 0xbcc68088ad0dee 0x180c3fc85ed1102 0x14ec15682b3055e 0x241c37589110b72))) (q (q (w 0xf419d88e510fe 0x2e0c48289830b7e 0x1a8c4bc858f076e 0x18cc38584910522) (w 0x7fc38d85a3085a 0xbfc17b890b1176 0x8601f80211146 0xb942688de507f5)) (q (w 0x13e2148c2ed03d2 0x2e1448242f7880a 0x3b9405788f305ee 0x36a411c8259134a) (w 0x243414888811dde 0x1a6417685dd0bd2 0xa4601f89090d36 0xbfe1da8a590ac1))))) (q (q (q (q (w 0x18f448485f30d1e 0x3bbc301863f1dde 0xf401082910c7e 0xa4613180210ca6) (w 0x10b61da85bb0e35 0x18f448884eb0be6 0x8448486290c76 0x24242164491807e)) (q (w 0x150c34c869b087a 0x124401f85290d36 0x283c1aa442d9102 0xdec3288ea70923) (w 0x8421681e905ca 0xd5a148c291007a 0x18a4300442d8922 0xdfc2fa8cbd1ba6))) (q (q (w 0xfc01e80210522 0x12464e98ba08523 0xa4448984f9807e 0x1fe44e98e8e8a77) (w 0xfc29d883d0386 0x173464285f08a77 0x22ac1cb8d010da6 0x6431a82de8aa7)) (q (w 0xc5c18c86710092 0x1c544ae81ab035e 0x154c39887350dbe 0x239443f89071d8e) (w 0x84304833b1176 0xf41488913007e 0x20f22a9c9110b46 0x1fe43988ba10376)))) (q (q (q (w 0x154c42e87af023e 0x154e1488913007e 0x1cc40e18ba11079 0xfc3d7811f0ff2) (w 0x154a2adc2911226 0x6b229dc9110a76 0x196c71f4553939a 0xbbc17e8da904b6)) (q (w 0xf414880210a76 0x10240f942fd84c6 0x23cc3fc885d0f62 0x1724057809b0156) (w 0x1a1457f89a50d6a 0x8fc35182ed06e6 0x1b9448686290c6a 0x96412d8e250472))) (q (q (w 0x239443f89071b52 0x244c01f80211176 0x2444131803d0522 0x20f201ec2fd043a) (w 0x2e8418c87f90d6e 0x22ec0ff87af0ab6 0x18cc38f811f0e62 0x228c1488913007e)) (q (w 0xbf42d9890b007a 0xfc39c80210ca6 0x8432983ba807b 0xdd42224021855a) (w 0x8401e86048523 0xf601f86328043 0xbf623884050a21 0xeee45e88b9118a))))))))) (q (q (q (q (q (q (q (q (w 0xbf4434453b918e 0xbf642d885f10ce 0x14d459584dd0049 0x2ec2012c03f1192) (w 0x47c2adc7310f7e 0xfc464856109ba 0x14dc07188368b1f 0x94465858f0a46)) (q (w 0x20da012c03f0bba 0x232c2c785370522 0x9430182ad007e 0xfd432d8f2881c7) (w 0x14d45958c7316da 0x230401285ff01c6 0x31cc32d8b42804b 0x17f42ca883481c7))) (q (q (w 0x18141af83f68523 0x303c25382910d36 0x38c2f98b45076a 0xfc46085611986) (w 0x30741aa40e3804a 0xfd638488b48523 0x181415687250522 0xf341f886950cce)) (q (w 0x303c63d83c90796 0x152c2a389c1106e 0x9401f88c101c6 0x25e1d4809681c7) (w 0x25c607859510a1 0x8cc69a84588523 0x2ed41488895086e 0xab432d88348797)))) (q (q (q (w 0xdd40608445118e 0x14040e288370a5a 0x232c45e803f1192 0x9407183cb0ac2) (w 0x129e1d783a91182 0x30421e2c6610789 0x15841e284a70522 0x230401280e30796)) (q (w 0x1b9c21b8c32804b 0xa4621b845881c7 0x226a1e5c03f131d 0xab411c8245187e) (w 0x1b1c1b28709068e 0x52c46288b50c66 0x195c3298ca4868f 0x3292253c007000a))) (q (q (w 0x163e00380050886 0x11f4210843918d1 0x16be29a8a670a3e 0x10822d9c4b50fd9) (w 0x9632a8437004a 0x6e42dcc1bf1b21 0x198428b802500be 0x214c0188d5a804b)) (q (w 0x33e445e45ed930a 0x1cc446589eb0a6a 0x20dc1b2889119fa 0x3a4401088c9037a) (w 0x195433088c7007e 0x2d142b046018cb6 0x4b461388748c17 0x2aca306c65d0262))))) (q (q (q (q (w 0x18d612c8c270cb6 0xfec72787791579 0x18ee058865b0ca6 0x2d2446080ff1df9) (w 0x199c7278b8d157a 0x21d4072863b1182 0x17b43068e2f1ab6 0x34bc4fc80b10c6a)) (q (w 0x96012845c8c7b 0x38a44f689c11195 0x23244608025117a 0x1cec4cc40258caa) (w 0x167c3b582a90ca3 0x2af445e8d2719f2 0x18f432a8e91004a 0x2054072863b118e))) (q (q (w 0x21d46ad835f007e 0x38bc01085ed0236 0x27e4080860d0c6a 0x1682012c0b11a5e) (w 0x27e208dc65b0ad6 0x6f40c3460d9cb6 0x26143068007000a 0xd94121463b8162)) (q (w 0x18ec0b48837007e 0x261411c82ad116a 0x18340a58a5d0552 0x2ab20b4cf070162) (w 0x5a405880051e0e 0x231c32986ca8487 0x1dcc57f85cb0aca 0xff434e8da50a1e)))) (q (q (q (w 0x1c9422e80e30872 0x29741548239069e 0xf541eb80351186 0x22f46938e29106e) (w 0x2314121817d02ce 0x14306814b02d2 0xe8c68c41698162 0x19407342438162)) (q (w 0x2c422f845d0486 0x349a073c169004a 0x2ad2121c1690486 0x20dc0ac83a386ca) (w 0x385445e803f037a 0x22d407382430472 0x960588169004a 0x8469882150a75))) (q (q (w 0x86432d86610b3a 0x39e01282ab160e 0x39a0b4c03f1121 0x22d41b2815913aa) (w 0x39e45e803f0016 0x50c29d818d0a15 0x1dac3b186d51432 0x232474884711d2e)) (q (w 0x205432d8655118e 0x231445c84050042 0x18a44f4418d917a 0x23247488d29098e) (w 0x8560108815007e 0x15942648c4b1cd5 0x90e32988c708e2 0x63446183bd042a)))))) (q (q (q (q (q (w 0xd7401088c50472 0x356c09680e50bda 0x34bc0df81b90202 0x9445c88bd01ce) (w 0xab430140e78016 0x2acc2e88211042b 0x232c2f688b50c02 0x6e429a8a670202)) (q (w 0x280c6898d890a42 0x9400580e702ee 0x36440328b1481cf 0x5ec0dc81bf1566) (w 0x2ad411c8d188c03 0x21d430088bd02b2 0x22d41b2803f01ce 0x2fa41fb80608c03))) (q (q (w 0xfc1b286010cc2 0x18645a80e710ea 0x18469786351419 0x632030c0e710ea) (w 0x39e45c865b0b1e 0x131c1ab8c430ed5 0x129c5338e910c4a 0xfc0038005194a)) (q (w 0x2ec227418d8042 0x1d9c36a89ab028a 0x205474884c70ed6 0x22f412184050042) (w 0x39c46183bd031a 0x1445c85ed118a 0x37a415680210202 0xaac156823907ea)))) (q (q (q (w 0xc46f4803f0fe2 0x6e40df81c10262 0x1a7205dc061004a 0x2c0c2f48c67070e) (w 0xd0455a40e78a6a 0xd1c07388cb0422 0x1445a818706ca 0x2ec0a58061000e)) (q (w 0x892073c03f106e 0x3c42d1803b056e 0x380c3bb86dd0c0a 0x22fc465852d06ea) (w 0xee4628873116e 0x380c2e485dd1b49 0x3c6202876d0f2e 0x19c20c3c03f0731))) (q (q (w 0x1a6c46486291336 0x148c293852b1882 0xbcc01f8873116e 0x177429f88c6831b) (w 0x8962e585c90aca 0x1014684803b0a32 0x231411c8251069e 0x230c0a58adb054e)) (q (w 0x27042af83488077 0xdec370869b0bfa 0xaec4608d09176e 0x30bc3bb42438532) (w 0x232c29683751c06 0xab401f88c50486 0x16444a783988487 0x841aa83bd06be))))) (q (q (q (q (w 0x37642b1857119f6 0xec15682990486 0x7d4109820b1186 0x52c00980051172) (w 0x22f440a803f0fe2 0x1e7c0c680ec8077 0x10140c3822506e2 0x3b607887bf0e62)) (q (w 0x19d41db85a30235 0x232474880211cae 0x196c32a8661118e 0xafc6f0411b807e) (w 0x232c08d88c301da 0x3c439887bf1d52 0xd3c15688c5080a 0xaac15489850472))) (q (q (w 0x39c0be88bd0076 0x52c0e081bf007e 0x22e446080610176 0x102a01dc837004a) (w 0x6d401d406186ca 0xef444e868a8177 0xfc4e9816881cf 0x159473588bc81db)) (q (w 0x155c462823914d2 0x47c57f873109ce 0x230c2598a9f0d46 0xfc01288b90cc2) (w 0x27c3f880ed116a 0x180a078c8370076 0x158429a85330f86 0x3ac1ae82510536)))) (q (q (q (w 0x2ac052887514ce 0xec05d80ed116a 0x2e6208dc025106e 0x22f423885610a46) (w 0xfc45c88c50236 0x46e01280f10042 0x186450486510f6d 0x11c46ec856319f6)) (q (w 0x636164803f0a06 0x35545cd8cfb0545 0x22f428e8535071a 0xd7c17180eb031a) (w 0x46c12d8d0f10a6 0x3b445a80f10042 0x2ac43a80bb106e 0x46e012803b014a))) (q (q (w 0x19d2112c48714cd 0x2c444ae85c917ae 0x101422a87510ea6 0xef44628225117a) (w 0x3a4411c825b0536 0x194c67788c31192 0xfc03988b90cb6 0x118c65b42438042)) (q (w 0x14ec5cc8c7d0772 0x11c4202813b0e46 0x21cc45b88bf0a06 0x2f844d788c71172) (w 0x4ee462868b0eea 0x329c1ae84390f01 0x299c6928c5301d6 0x1cc012813b117a))))))) (q (q (q (q (q (q (w 0x21d4064809f0fe2 0x137401080ab014a 0x63455e88bc8277 0x343c429835f01d6) (w 0x231c08d855f0276 0x22d407880210486 0x2ec0df803f01da 0xec05280ab10ea)) (q (w 0x1572012c025106e 0x6f4012403b807e 0x2ee2f48a10804b 0x1ba2078c8a10b9d) (w 0xc74193411b8aca 0x250c29688468277 0x90e28c85ca831b 0x21a218ec3cb11a5))) (q (q (w 0x324a1a0c8c719b2 0x14721a3c8a904be 0x187c30e83570ef2 0x1a542fd43498ca6) (w 0xfc1214399850a 0xf2e2fa86028773 0x16821fac2d50d9d 0x26e478a43d187a2)) (q (w 0x83615f820c894f 0x9ba036c06d098d 0x276c58744e799ce 0xfc1b445199d46) (w 0x14fe2f588708a77 0x77a2b1c661121d 0x27346f8458f86c2 0x158e08c85628b43)))) (q (q (q (w 0x7cc1a283610d69 0x1b1c07a85f10342 0x176a07ac03f0c66 0x333a1a2c41904ba) (w 0x2a1c5334419882a 0x2a7a2e7c00b02fe 0x8cc4d045ed8212 0x2c41a046018b52)) (q (w 0xa9c11389848c1b 0x97c6d3461d84b6 0x18ee04884548c3f 0x18f608c896b19b1) (w 0xa8c328c2bb1111 0x23ca33ac2e11e62 0x23fc47e88fb0596 0xfc07346af91ea))) (q (q (w 0x1afe01f85788d6f 0x108a08ec3bd0239 0x119a367c5350a8e 0x177a233c54706fe) (w 0x227421246dd8566 0x1bae3e088f48dcb 0x175a384c3750fcd 0x43c263471b84b6)) (q (w 0x1cde01a845e8e53 0x1dc1ee83ab1889 0x2c47868e548e8b 0x1d9432c86ca8ea3) (w 0x1d6633283dc8ea7 0x17ba1c8c3911b45 0x3b8c34d44a7894e 0x14f438647618cca))))) (q (q (q (q (w 0x1d8e1a78e9c8e1b 0x18123b4c1ed186d 0x14d43054771942e 0x1dde04e8d928ee7) (w 0x3bb23bcca9d0371 0x49c09145818b02 0x49e0bc87428247 0x328a12bc2571735)) (q (w 0x94c4e7453d8a7a 0x10f621e8f5484a7 0x28023a1c6a716a1 0x2c112477f8d56) (w 0x10632c8040844b 0x2d0a3c0cd831769 0x27fc6f947839b06 0x7ae0f58a288f13))) (q (q (w 0x14621d8c3b112dd 0x195c1e245198d52 0x1aa60588e4e878b 0x27ca3c5c39f137d) (w 0xafc3e2478d82f2 0xd1e00583468f23 0x13aa1c7c583071d 0x1a9c25c44eb8d56)) (q (w 0x160e0c08ef48973 0x2e6a355c0a50f19 0x12466c478d84b6 0x244177479382ca) (w 0x1e6614287c28f2f 0x3b921a4c3490c4d 0x27ec177479b815e 0xdfc1bd8e7e8f3b)))) (q (q (q (w 0x12fe15684be8f3f 0x1c0a13ec27d0c05 0x2412381c52b0a4e 0x114e25684531e02) (w 0x12b642f869110d5 0x9020fbc1f710d9 0xc0c4444241877a 0x14345c981ac8f43)) (q (w 0x180c6f385fe8a1b 0x22f23dbc5d30bd6 0x13623dcc81f0212 0x58c46744d98702) (w 0x1df23e2c85b11ea 0x3b840d647cb84aa 0x54441b47498e92 0x1ede3db8c468fb3))) (q (q (w 0x28f441c837511c1 0x1fb631f8e0e8fc3 0x1302328c2bf0ca1 0xfc1fa4843877a) (w 0x21463048e9487eb 0x1f464c281750fa1 0x2192431ce85128d 0x37fa438c8c30232)) (q (w 0x37544384879857e 0x113426184c116ea 0x17cc34e48818982 0x39a2a7c54f076a) (w 0x224642e88a109ca 0x17c244ec2130555 0x224440648a38202 0x22962528cf89123)))))) (q (q (q (q (q (w 0x2b4a458c06712e9 0x9fc1508cbd0c36 0x16a469382c71966 0xfc5cc461b8c02) (w 0x22ee01f8a129167 0x25e4468c03f0d45 0x2426202845091f3 0x234c0a88ebf1071)) (q (w 0x279c19949179d62 0x24d64c081aa924b 0x1b1445c8bfb0fe1 0x253e369868b0232) (w 0x156a4a9c2b300c1 0x2fb40f5495989ca 0x312445e41eb8bd2 0x258e15f838492c3))) (q (q (w 0x241448f8b4f103d 0xfc1c94965807e 0xdfc2fa869c92cf 0x25a40cb82a092d3) (w 0x65e32f837f03de 0x7be43584e51019 0x39a1bfc73b0725 0x13ec04940e7821e)) (q (w 0x335c261409389ee 0x171227bc9eb0e2a 0x14fa217c427085e 0x185c1da43af875e) (w 0x14fe2a6857289f7 0x153646d856511b1 0x34622b9cdd71189 0x25b605882ab0e6e)))) (q (q (q (w 0x339a4b7c2a305dd 0x27741da49718a7a 0x2cd45ed497392fe 0x25f63ca85ac92f7) (w 0xb1a4bfc03f0969 0x93a4c0c5a90c02 0x260c4dd49898e02 0x2654429498b8c66)) (q (w 0x17a46358c46931f 0x13c1e0873e933f 0xf8c23b846d1cd6 0x15947018455085e) (w 0x26ac20289091732 0x1a2c3ba86a315fe 0x11de2d1894c87c7 0x277a484c12f017d))) (q (q (w 0x1e4154494d815e 0x26fe10780af135b 0xa2c2ee8bef0b19 0x1d941fe87050b8a) (w 0xacc40288010aca 0x2bfc4bc8071055a 0x26fc17786630d46 0x255a382c65f007e)) (q (w 0x1c1440189cd8566 0x26fc177803f0c66 0x27470a470598a2 0x198c3bb8752937f) (w 0x11723a9c705137e 0xdd442249bf8d96 0x278c3d049cf927a 0x1ddc29487608f43))))) (q (q (q (q (w 0x7242b089e3168e 0x1d4c386803f0a6a 0xfb2382c7050cbe 0xfb630c861508e2) (w 0x1a400485d11b81 0xf3422c842304ae 0x1c1472080050752 0x8d42bf865f1592)) (q (w 0x39e448340698cc6 0x15ec2ba89151256 0x16f41198834846b 0x1433186591c52) (w 0xbc79742338e0a 0x1c1433186590466 0x201c3488808805f 0x21b2119c8050ff6))) (q (q (w 0x273411944ad895a 0x15b431986791526 0xb419382c90adb 0xfc4c0845f0056) (w 0x1c1403482570cb2 0xbbc32f86631592 0x244a2bfc02f129a 0x1a463fc883d0dba)) (q (w 0x28ac49085df107d 0x2474431850e8dbb 0x2a4c11982b30dba 0x1a4434586790eea) (w 0xd4456985db07fa 0xfc484814b02ce 0x197c3318ac90e0a 0x1a46164894d05de)))) (q (q (q (w 0x145698bf70b69 0xcc19382c90ada 0xbbc2bf83cd006a 0xfc32c802f129a) (w 0x197c3318ac90e0a 0xb2c401402f80d2 0xb2c43340699002 0x255a165c86510be)) (q (w 0xac553456d807e 0x15425688688aff 0xd640a580b90466 0x11143628a9306be) (w 0x197c01f868b0cf2 0x174419382c90d22 0x108c32c82270c02 0xa0c21c8a6d058e))) (q (q (w 0x1d9430285ff055a 0x1c1400282ef0afe 0x1b2c3b2402f805e 0x25340578d930cc6) (w 0x303439240b9805e 0x364c33180b91b06 0x1c1410782a914ba 0x1964017894d015e)) (q (w 0x1a603487fa805f 0x95c2e882c51415 0x71c2118c0500b2 0x360c3c180290872) (w 0x1d940e08d9308be 0xbc04e8705000a 0x1964331865f1592 0xbe5f084c28053)))))))) (q (q (q (q (q (w 0x20b44368e111721 0x276002839480b3 0xe600280a90071 0x83c12882bb0545) (w 0x1aac12c8d048173 0x4244aa42279c5e 0xb1e0398ada8467 0x26421cac6570041)) (q (w 0x1984152427d84fa 0x1a460de884a895b 0x6bc0d5807b02b5 0x1aae054874680f7) (w 0x17b20afcccb02bd 0x196446345ed8216 0xdd416981a88d97 0xb4e4a381bd1092))) (q (q (w 0x1b7605580a50e81 0xc2a382ce1511fd 0xc2e35185cd15fe 0x14a386c6591289) (w 0xfc3d747538562 0xfc3d788ae8ec3 0x12444244777900a 0xab42d48947038e)) (q (w 0x12463bb803f00e2 0x1cec19b81c11009 0x1dde01f88af0c66 0x1ab4456836d0351) (w 0x41c0e38849029a 0x15e44ab81ad0206 0x273440289830122 0x23b4495877710d2)))) (q (q (q (w 0x20a401f8633111e 0xa341854579915e 0x180c2ee85ed0b9a 0x15e447f8053055a) (w 0x124449f877710d2 0xc2e01f88af1052 0x22bc15981c91009 0xfc319856d0616)) (q (w 0x1b4c06985108617 0x1246345877502ba 0x15e64c089c90541 0xb7a2f6c739054d) (w 0x247216fc015067e 0x343c59688dd12aa 0x2dd43b784690296 0xb7a3bbc30b0232))) (q (q (w 0x51418b804905f2 0x1c7c1a0876f0286 0x46447689830daa 0x231a0a1c869118e) (w 0x71c40242df8cc6 0xc2c496822685f3 0x1fe615f8604844f 0x20d6018802b1309)) (q (w 0x21a40a5810109f9 0x26c4434483d82f2 0x1e9c716880511fe 0x1b3618582590d9a) (w 0xb24190831b118d 0xd4a190c1f50202 0x1cc155832113ae 0xab411388690b9a))))) (q (q (q (q (w 0x18cc362871f0d9a 0xc2c12c81010d16 0xbda113c83d007e 0x23fc49f8321985a) (w 0x20f62948e2e8d9b 0x1d04070803f0616 0xfc41e40e1844e 0xc2c07e8052844f)) (q (w 0x20a2070c0e1007e 0xab410840fd838a 0x218e29a851c907b 0x37b2447c367047d) (w 0x26e44dd48af8b3a 0x275415348ed9e2a 0x21a40a7836b0616 0x23744a3803f1092))) (q (q (w 0xdac41e894686d7 0x1cc4c5436b91ba 0x212401f886906d6 0x385448e436b91ba) (w 0x1394394483d82b2 0xdae169836a8e53 0x26c448e80730e09 0x8ce0848233035e)) (q (w 0x5c60b681710e81 0x260c15682c70359 0xfc163c633088a 0x21a41af814b0616) (w 0x2b2422f8dd8888b 0xaac3a080350426 0x6d40ba817d02f2 0x1116185825b088a)))) (q (q (w 0x1cc05881ad10d1 0xfc55b47058616 0x158e2b181aa8e83 0x147a382c70508b9) (w 0xbdc48e854102e2 0x24fc2ee870511fe 0x17a42fa8e3d1d7a 0xff434586c50616)) (q (w 0x17742f4893f0b92 0x1ce419d8a430c06 0x2bfc3a08947156a 0x2ad20b8c03f0d46) (w 0x65c3b44705807e 0x44c0d8474184a2 0x31d446e41b188e6 0x239c30b04f6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,14362787926),(18,100067303481398),(20,963884132261617799),(23,1932092624492707862),(28,8486434621845811880075),(29,420),(30,432),(31,129),(32,1121499673859096746),(33,4381495706021261461097490666356870),(34,129756265259153),(41,1048624),(42,1288055334031802385),(43,12765664863547799822362),(44,708177872841491411419981119575),(48,3959816221),(51,1121522765751066831),(52,7505070978810781671668024774901776),(53,139103993389225),(54,34759864332729216101965846),(56,48),(59,1035947225669755014),(60,177),(61,963203791195364248658964037649),(62,1058448727910498350),(73,9187537019978678714575),(75,1053970420540760265),(78,8634008573885799587975),(92,842273747377692807),(93,1139539911898521775),(95,932332544376094855),(96,563016481593065532),(98,1135044011000275147),(99,136902687973521),(101,1819514179955556396),(102,10552798666438119464979),(111,8117553784115227156620),(112,133053457555570),(113,70730646945145091893354696),(115,38689426653311919024693273),(118,483357),(119,2080555022),(120,529893348768790968091818582030),(121,990912328102273181),(122,136123914096138964260731154650329780404230),(123,15089999657227509891106),(124,1747464832456163372),(125,73148646149317538956542123),(126,133051443986456),(127,139104932790479),(141,4722888963655520280658),(142,103367400792108542871592982),(143,3383424),(144,2040035),(145,824242854582894622),(146,968361341193633816),(147,842260551895662620),(148,563016481593065501),(155,963870386419859607),(157,56826413428427738337034390),(159,1058470171944280203),(160,8412526041763293757582),(161,8782882576372141894673872521240601),(169,136903426179245),(170,1612416773058781222),(173,117570471193471488694116358),(175,435582699335138178170718003973585249722374),(178,1825580289944514897476308764278790),(180,21475319837),(184,1089933785946210330),(195,21475328048),(196,8043618170890005594247),(198,9298212941231439978587),(199,108816532174561988472799270),(201,6604650535400697315462),(202,9335142501614775673038),(203,139100771770541),(209,9596821526),(210,14832836784),(211,9003105606939358675099),(212,1048636),(213,157232243359766),(214,157232243359758),(215,157232243326990),(216,7018560560291902968517781446934547),(217,139104932798669),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,10847144907794660253719),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(245,1139544312159764649),(247,9150296712869919252510),(249,117570471175457090184601610),(251,9297870661063897899023),(252,2089335797133173826439968242941962),(258,10847144907794660253702),(259,10847144912192706764806),(262,127005338452137),(264,8389091376),(266,1933361),(267,856725236946700783730016108570),(268,1035927981128999046),(269,4722830383870988599310),(272,139104933028056),(274,8966171582545995710611),(275,842269347921715334),(276,833262149740863630),(279,413),(280,1396172513025007638),(281,5801368380651989891052851500883985),(282,1666464917665529957),(285,68723436568618),(287,60),(288,12323339328593024638990),(289,576519582752784426),(293,10994520702001000833034),(294,10994736874783114616842),(295,10994736881380184383498),(297,96218878566539),(299,129207784399021),(304,9335110971466762797228),(305,189),(306,1053937981860438154),(307,1053944578930204810),(311,139104932790350),(315,96218408689806),(317,1441281085925613696),(318,8597218666330316988589),(320,9187577554574280925337),(323,932341339932188702),(328,121509928083654),(336,1139547061408465069),(338,14362820694),(348,247603725700719154157431570448),(355,71031291772843338947092506),(357,7505070978810781734718419558088734),(359,6973693518111768363158),(361,138554706747506),(365,11289668611578937106450),(366,71032804604059206840443037),(367,133056410042422),(371,127007083323537),(373,1094477526070542490),(374,9003105586046356021395),(375,1425454),(376,1089971177462849682),(379,4722852930459380867114),(380,133051443986448),(381,111611974123661),(382,7018312956572696246439134701535258),(383,1026941675548278960),(385,139102986346675),(387,8633913992795529773222),(389,16241770610),(390,1139536064883138775),(398,1441271740009513050),(400,6493830433528045232170),(401,842273747041992855),(406,139104664527064),(407,927805851984052285),(408,995415378242396315),(409,12618117929806504124441),(410,136351858475160),(411,175930450763793),(416,86447125146319662665621518),(418,1058470171138973835),(419,73148682898672905106964619),(420,73450582456313818746601626),(422,9335147000265996673211),(436,576487143736950822),(437,1135040159487852658),(443,2515266397298923014271456770277404),(446,7896057746692873887830),(447,29059186748),(450,1139539913844588713),(452,138551150198940),(453,4722884455657577693222),(455,139104664477912),(456,579424854020289055635369484460),(458,16711598166),(460,130307833176253),(465,576493190715252762),(467,30226244908204568443682882),(471,9187537019978477330637),(472,1139547060938842281),(473,416),(476,58830449360938),(477,7018293144695921571928420030791706),(479,316950433232153379682829066271),(481,12027664488512367419398),(482,1053962174136508623),(483,921139219441970303187357696050),(485,16979984557),(488,8560329705973458714759),(492,347),(495,371),(497,174243681686432774924282416076835116040206),(500,13208332681419164295238),(502,916151799441142539984130727986),(506,517946396431958042),(507,11879317564),(509,74962403921718345767469234),(511,2028466290842674116885172300431366),(515,8634067138824709456076),(517,491568),(518,12175328519691929477130),(521,129207314784426),(524,1058470171944542347),(530,428),(532,1630361895557636173),(534,8633923006042299809964),(535,1630361895557537869),(536,13893156879),(538,1094495670428459155),(541,3691397142),(542,1090001416650145997),(544,63225878470678),(546,8929282581504254500978),(547,64640729236572871077548868048787881999),(548,1932092074401251350),(550,8486430102296889712670),(551,12322906976431257542726),(552,1504246261309063182),(553,827014676889565655717609332750),(554,1504245711217672206),(555,63779392733266),(563,139101979762861),(565,1135020366264647741),(569,11807006207485143916658),(570,995415378242396298),(571,1612416773058781282),(572,12470404365078758055954),(573,12470512453668838203410),(580,995415378779332754),(584,576510785048797203),(588,139104865894605),(593,7859263338288086687922),(594,343),(595,4611951758295274070038),(596,576508584750473242),(598,15503671382),(599,1103480874954039442),(600,576524531696025650),(602,2744448),(604,563016481593196636),(605,8929210537655454359691),(606,1049465170840576134),(607,96218407903247),(608,1540279456911474758),(609,1540279456911474710),(610,29058629680),(611,1540279456911376406),(612,1540278906820018198),(613,7018337710537631101633530939990094),(615,8486322008206566809616),(616,73450656103665879947215002),(620,9335146978822566682758),(627,9335174026812167127118),(628,37480722140563735033741346),(629,15838683252),(630,68916704763853643288092819),(634,16712040649),(635,124825907931286051821641750),(636,1024029),(637,1121521665769570480),(638,2080587798),(643,837768498616868922),(644,1450105),(645,1558296054712647754),(646,3394610782210705539086),(647,1558296054712582170),(648,1558295504352788506),(650,96218609991815),(652,563013179299782678),(653,8670987648569691218088),(658,1396146124343132175),(660,1548416),(663,7932942221043364503687),(668,34759975017706601956188174),(669,26391433527334),(670,1139547061408719053),(671,1139544310683238557),(678,8634112156672665083962),(679,9335079438573729448093),(680,1135028616763613340),(681,70370824765454),(682,842269349062525062),(683,1441254696841199744),(684,69519064483545852848431127),(685,27649843288),(686,3440768),(689,86447125366971851191083034),(691,194620672491619),(692,122406174417886809864421391),(693,16242262243),(694,3547184),(695,15705358563),(696,1859799),(697,8634112154473641828406),(700,9335169527061299970192),(702,991280),(703,13892771975),(704,130304208887976),(705,8929210537654111821963),(708,576511335945879578),(711,122105197404644304371384354),(713,117657408553007),(716,128106460790951),(717,8634058098081557733406),(720,576510784042164238),(724,16980467888),(725,1621353597059530792),(726,1621361843598065704),(727,5132063721132004315193095400669322),(729,38689574294820702671994959),(730,139103993135292),(732,963870386486960267),(734,1117020816129196200),(736,9298276038911934242894),(742,70370824732686),(743,8634062628076712738963),(745,129207784546474),(746,463901001410535438),(751,8389001245),(753,68727597850712),(754,11142189231282564972561),(755,1639378441399271468),(758,96218677100672),(759,1288061931101593622),(760,70372435574806),(763,1639378441399263276),(764,576508584750628889),(765,1135037413930541228),(768,16980467881),(771,38690238436154151035953181),(773,125359091278028),(774,5801368372192018433410412634103822),(779,16711753904),(781,76473708734145580412166288),(782,1058448728514699406),(783,1058449279075737739),(791,70376865300568),(793,3539072),(794,56523997470041351514079371),(795,139104597278925),(796,16980467761),(797,12322780866295170981919),(798,3210102802481504575502),(801,1089987120515678387),(804,1135043461982863577),(805,15772000427),(806,139103993397424),(807,8043712748132119044242),(808,1026919683100909743),(822,2312442300355490579888528234397719),(826,68915671624574580175487142),(827,2312442301262406305528384630046738),(828,3408000),(830,7343088965789655503642497999257626),(837,3506304),(840,136350113136668),(841,9187568547375361794232),(848,1139547610761887961),(849,3473536),(850,1040445325121503367),(852,4746653365566915461932288912212102),(853,74961038556363733322481784),(854,14351864145614343323654),(855,7505090787060779112545627602010162),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,463919145969901590),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,43433863667734),(864,38690090862199362336251929),(865,1548336),(866,3514655),(867,3547451),(868,711647911263723535),(869,136905438937142),(870,599233708775422771137044242474),(871,1139539363417907338),(872,7600743172038122463310),(873,70370824765462),(874,3547417),(875,932341891634348167),(876,3416349),(877,1504253408134668358),(878,8929012349031186292850),(879,3383583),(880,1139540460647653546),(882,48384350666774),(883,1035945575932575944),(884,576524531696156754),(885,6937153602761000305435512970862614),(886,32947139636544433371283490),(887,932341341543014539),(888,3187043),(889,3186983),(890,990912328437547147),(891,3186987),(892,4036603678768488501333539082732380446903304226),(893,14647165200672710262850),(894,3318099),(897,122407429003680743806222365),(898,32989308600346),(899,123323642009937538569273382),(900,702640715096104976),(901,3547439),(902,133053188866162),(903,3186995),(905,1914089222441812010),(906,3383607),(907,139103523512535),(908,3449143),(909,1062978719843836079),(911,3547447),(912,1058466322848465038),(913,827014676003959742973000204302),(914,8634058125027982057643),(915,10551929466763845296145),(916,12618117929805699014681),(917,14020088512500852293692),(918,9150404784419448447030),(919,711649014735487006),(923,113810661818503),(924,1450112),(925,3547457),(926,1035908187906162790),(927,2028448957264014187361744988487686),(928,1139543759182487725),(929,13872514559911175839769),(930,623991301078203798347867971718),(931,1116972981198831736),(932,10552519497145680912398),(936,8670902060383414247575),(937,8590319657),(938,4722848418062922276878),(939,70376865202264),(940,1035937878814154886),(941,626468390562272579185196785868),(942,1053922586415644778),(943,12507189738243388162054),(944,385041),(945,8080525187430506422427),(946,13893189767),(950,3383643),(951,1288077325875011610),(952,1026937276964667561),(953,1139536064748904652),(954,3514715),(955,465553802757618147231368799681017788424223),(956,6936818032266620067982),(957,59485386955573298366970991795922845730),(958,8486322025807343861928),(959,175929980952593),(960,138554170474717),(961,136355281420488),(962,11437445244293988343833),(963,1053956124741828779),(964,139104060244156),(965,2028471242300489109506482273075206),(966,1058470169796796589),(968,15503581353),(969,3189129079498663883898924197566310466168438790),(971,95662813470735),(972,1135037413930401981),(973,932341891634372743),(974,932341891298746414),(975,1139535512979595432),(976,1139531664017686696),(979,932341891634380939),(981,4722762847470307696671),(982,70729798241776068778418319),(983,8590319633),(984,576504185093275665),(985,3449203),(986,1771099123350428139534),(987,76473229087284913275257012),(988,8043600154838469697559),(990,1053956123936522411),(992,846820508149126327687409426454),(993,1135037413930401964),(994,8043708259925788049435),(996,10551929455767118389273),(997,71032878224385271357874344),(999,15906570445),(1000,581891969423525057927769604234),(1001,188030850195478),(1002,846824135369716858559388114966),(1003,2332724719933924086383570313297926),(1004,6715317454403549782043),(1005,1802329),(1006,9298001285247925452954),(1007,576510784042164246),(1008,138550948626493),(1009,6936818045462168944774),(1014,1139544311152943261),(1015,12618090908207934595091),(1020,15570690217),(1023,810742502202146832),(1032,684627416971264024),(1038,4612167953620597465117),(1049,9298276034515499057352),(1050,1058448728514551943),(1054,599234011043618032854153535515),(1057,12618036865563303231567),(1064,15235211379),(1065,1058448728716075162),(1073,139102919475354),(1079,129207784562893),(1080,8486322015906839584791),(1082,819735405792378934),(1084,16711540905),(1086,927821796849270862),(1088,846820507706706249576388157522),(1090,981864992377716826),(1092,1026919683100868776),(1094,96768432914478),(1095,1024059),(1096,4340886313113935610648314830774302),(1098,14832738480),(1100,1134987379708313724),(1102,1040427732599685255),(1104,963870386419859479),(1105,83021718282290),(1106,517963990832963606),(1107,9187527987488173162550),(1108,1058448728715944075),(1109,175930250043445),(1110,14315123789751940145186),(1111,1058472917770543271),(1112,9187514501980676022472),(1113,481935743771099215),(1117,517964540790104090),(1128,424),(1131,837768498281513018),(1142,4611951758295274070030),(1144,93469629595694),(1148,359),(1163,8043618172539943247899),(1170,10588976081698453446681),(1178,3394610782210705539094),(1189,196819561537603),(1191,62266394973584953698410522),(1192,2629919),(1193,32438747373585),(1196,226507516207129),(1197,86446313656174570914635807),(1198,3449209),(1199,15838683224),(1200,8043618185727237677083),(1201,1139539913844580521),(1202,113648177610738079072419930),(1203,2621500),(1204,139102986395821),(1205,1292580927314640918),(1206,8486434619096563007647),(1207,96768433111086),(1208,76473708765686172980306137),(1209,8670996655769617293516),(1210,125359024177352),(1211,4665464295148688608783003817214086),(1212,3481959),(1213,113810125013131),(1214,1837534625711849512),(1215,335),(1217,3547423),(1218,1058448728514674830),(1219,11142297321521979711530),(1220,14905446625006609326090),(1222,13892698183),(1223,73450914353572713774268550),(1224,8597218666330316988586),(1225,8486484121854260568154),(1226,1094477525801844870),(1227,7932924206644854997131),(1228,175933739761724),(1229,2454431560583041301546289728946210),(1230,10552375365460568563734),(1231,9335110971469111967950),(1232,16980467944),(1233,139103993348298),(1234,963850593868234838),(1235,76168193357941247314985006),(1236,564566551271195428713596698780),(1237,3481935),(1238,11745411214),(1239,3514703),(1240,1288072926217814033),(1241,4612231017210325631005),(1242,1135040157474242621),(1243,707150362641645626),(1245,1288061931101593614),(1246,963857191877664907),(1247,76171477274750968479154318),(1248,139103523545288),(1249,1139531116141191322),(1250,927828394320977935),(1251,3481903),(1252,16980091053),(1253,968387732895359118),(1254,238052857733137),(1255,1135033560404377661),(1256,8929205979070312210459),(1259,12684623920),(1260,139102985855064),(1261,2629943),(1264,70730646931632093517971625),(1266,3449175),(1269,3383639),(1271,391843407506694170),(1272,71032878246906568029356166),(1274,1139536064883155144),(1275,3416445),(1276,932341340804694166),(1278,14315123807345938333762),(1280,175930450714641),(1281,990912325216264334),(1282,986391133402873998),(1283,842260551895662682),(1284,1058448728581857446),(1286,842269348257251467),(1292,3416411),(1298,1139547606466412574),(1299,14955417426364607916704153666395979791),(1301,12765664862997775466522),(1302,1139505274328907806),(1303,9150638968851158327395),(1309,8486484121853924925523),(1312,1035930179346415677),(1313,1089973374874959933),(1315,1135035759427665981),(1320,8633787858466026315806),(1322,1058466873409659027),(1323,8486340030308973068315),(1324,14564270256),(1326,932341341542989959),(1329,12416581801),(1330,118211392684167),(1331,8634062630277010899082),(1333,846779546565034131),(1335,68727262117948),(1336,711652309847171095),(1340,7651246166),(1341,102816753819802),(1343,104576695600647841765384221),(1344,16711491729),(1345,4722884429816101527578),(1346,8633918497494601515146),(1348,12322888959833724805134),(1349,2170465435547780508135207559380998),(1350,125359091187865),(1351,6862832853051513225232),(1352,9298275992726473170974),(1353,3416435),(1354,70730241089747271422206090),(1355,8053899350),(1356,7600878300365559554063),(1357,8053997654),(1358,103366643605651),(1359,7651115062),(1360,4722636725238720970766),(1362,120410415939723),(1363,113809588076679),(1364,13651153631026661179442),(1365,1026919682631098536),(1367,986391134678106271),(1372,129756265259150),(1374,990912328639144095),(1376,118211325395022),(1377,113257751429198),(1378,66800641758581733673123996),(1379,13208332681418425950255),(1380,16242229475),(1381,129207784136843),(1383,129207784038539),(1385,139103993348266),(1387,10884029392041627942946),(1393,1089970077414260850),(1394,139104597401820),(1395,13651108582383788974135),(1396,1859767),(1397,133055739748507),(1400,986406529451647123),(1401,1117027414004408500),(1402,130305953980587),(1406,990912328639144083),(1407,3481963),(1408,139104060407989),(1410,103915594293390),(1411,96218677321870),(1413,657603620183785518),(1416,3416427),(1419,1103514963975757970),(1421,65977879126102),(1423,15839584457),(1426,16979976365),(1427,96723400743197695362670720),(1429,16980336856),(1430,1058466323049865370),(1432,3449191),(1433,129207314784410),(1434,13892804747),(1439,118211393175753),(1442,125358889951436),(1443,136904500256972),(1445,810742502202212376),(1446,125359158419656),(1447,13872528070710125060121),(1451,1914056233065988110),(1457,1053941280395296874),(1462,139104060383445),(1466,12617969311018801094687),(1471,8486186851289478258712),(1473,129207314800838),(1474,139104597270716),(1477,6715263390866586460175),(1480,1288077324264357913),(1484,4722848418613416312911),(1487,175930451402781),(1488,21475860509),(1489,986391685037965471),(1491,1693423836756484184),(1493,125358889861273),(1494,1441897),(1495,860209),(1497,104576031414278396255133725),(1499,134702725243050),(1502,1139539913509298381),(1503,4722776353871411855374),(1506,8043744286519219970071),(1507,12765561280205473407007),(1509,891425031574011810672575840326),(1511,3247018808627060531226),(1513,138554170466505),(1514,1058466323049701515),(1517,932332544376094859),(1519,1396163716932059167),(1520,3514711),(1523,7896026206101178564742),(1525,9335142501614104461513),(1527,15839133801),(1533,1288072926217846801),(1537,1035948325181448397),(1538,981871590655615111),(1543,1053962173465329862),(1544,138554170474700),(1548,391843407506694158),(1549,1053937981860438159),(1551,981886983818403975),(1554,38689869442725882091987023),(1555,8929066404873044705419),(1556,309521584070549423607439925273),(1558,1441901),(1564,86447494243346119557873678),(1565,122407096840658888262115334),(1566,1139544860908806301),(1567,792729753094414482),(1568,1139547609687875765),(1570,9298140916629865332891),(1576,129207314800775),(1578,13892116495),(1579,1396179110094872614),(1581,76473745632148873740386504),(1585,12765709898993713274909),(1587,139103993299125),(1588,9335169527061367455956),(1590,109412029912708484048838735),(1592,819734300642910255),(1593,9335169527061367455961),(1594,21475860539),(1596,893033),(1597,15839338695),(1599,1089975025887764626),(1603,129207784661197),(1604,13318999609771288756258),(1606,76473192009122789901680778),(1607,1103515515208163498),(1610,8929066404872709161106),(1611,139103993274569),(1614,8929070911221921120426),(1615,1090000317138518221),(1618,599233709255209296722970951818),(1619,599233709292125307270466224332),(1620,125359158263965),(1621,125358822719645),(1623,247610677356250354299502420008),(1625,797232803033186448),(1626,1639378441399312428),(1632,1035947225669820618),(1636,13651153627726985224245),(1638,13892935819),(1640,129207784562827),(1641,127007486197961),(1642,13208413748962376736809),(1643,11437508310083813433366),(1644,1288077325875011598),(1647,1094495119531794579),(1651,1139539913643598028),(1652,10551947485560669921311),(1653,8634058129426230116553),(1654,138554170474699),(1655,1094477525197996179),(1656,1338782651207984607975840436797446),(1660,12618090910408166268950),(1661,15235178663),(1662,563016481593032764),(1664,14905419600110645796898),(1665,986403780672577695),(1667,102816485294234),(1668,819754099772031030),(1670,1049465718582927530),(1671,1058449279075868826),(1674,932356186829086859),(1675,981904030141407378),(1676,8486322025257252274310),(1678,896312544523829383),(1679,120960977551507),(1681,563016481593032763),(1682,120411087610010),(1683,113812742463647),(1686,163425616307353245215308726278),(1688,8670987648019868237962),(1689,1094478076094660755),(1692,13490266257),(1693,103366643761299),(1695,1288079523287638030),(1697,118211392708743),(1699,990912328974688403),(1701,13651113095330338922551),(1702,1103514961828012178),(1705,1135011021960085660),(1709,98416425255046),(1712,128657693171867),(1713,788210208669253766),(1717,127007485845639),(1719,13208332681419566997542),(1721,846779546028318867),(1722,1058470171944542378),(1723,6973711525362110013470),(1726,1396179110363324454),(1727,29922832695026112912244742),(1729,229),(1732,986404327542382734),(1734,8929210537655118545042),(1735,8412701705241391390923),(1736,963870386017198219),(1737,113812943519879),(1738,1135035762850996366),(1739,87421510402063),(1741,837756402579759239),(1744,1049465171377447046),(1750,932325396946477086),(1751,810742502202261534),(1752,968370137823658119),(1753,9335169527061367193780),(1754,842260551761551502),(1757,986399381686542483),(1758,963886882651299986),(1759,71032804599555056316268682),(1760,102816753819818),(1761,101716571013289),(1762,842269349196808334),(1765,139104932913357),(1767,9298248963432396005392),(1772,71032730812578761746538634),(1773,1058470170803527855),(1776,1026919682966642856),(1777,15570690193),(1781,810745251451093022),(1786,1139547610761617589),(1788,108203104088588605979025455),(1791,16711549097),(1792,136899801301022),(1793,12765628834750780792858),(1796,139104597401788),(1800,9298140900131283918875),(1801,981883686357368922),(1802,129207314800782),(1803,9150422813659485626426),(1804,9150269673679834308631),(1805,9150404799260976144438),(1806,74959009283906837427200087),(1807,76171477274750967270998184),(1808,986380138286637190),(1809,96768768655499),(1811,8634058125027981770890),(1812,8634058125027780444298),(1815,6936818041062713122950),(1817,9335156008563756302517),(1821,13208386729564038815782),(1823,76171477274750966398550184),(1825,7637740263871517638790),(1826,8117553796213210980506),(1827,1876144),(1829,467997858884264306003884032134),(1830,4746653365566915461945481910894726),(1833,113812943659143),(1834,6752296548333794738314),(1836,100949106358957323512569887),(1837,113811198763143),(1840,6789226075725204021383),(1841,1116991675178483832),(1842,824246153319178382),(1843,9298122849998177460310),(1845,13355924648408021327914),(1846,1035945026109628550),(1847,1058449279075877039),(1848,8043492070650799120522),(1850,7600770212331275804806),(1853,1026942225639727261),(1855,124806650757288),(1856,8412557571359201657000),(1857,1026919682631073959),(1861,1135007722015465502),(1862,950362888018804883),(1863,175929981001745),(1864,9150548930945954291766),(1865,113811198918801),(1869,846779546565255338),(1870,8080516174183870578843),(1873,1396179110363324438),(1874,8375664084311025746090),(1875,1139513522210095258),(1878,927840490828922958),(1879,8486430115490425069607),(1884,963853886832238615),(1885,8633913996085943459883),(1886,70729023428980979902242951),(1890,7896044219949998620695),(1891,963870386016215063),(1893,12281905238),(1894,1035926881885814886),(1895,9150620988537844391975),(1896,1094476967924981783),(1898,1396163716931960863),(1902,824252750724522122),(1903,71031291808897980798419078),(1907,1711436585126035516),(1908,8670987639219748421766),(1913,76473708765677375007981749),(1916,9150548933144977547322),(1922,842273747645841542),(1924,8486466127797655748697),(1925,5111736737223424341354503776206936),(1928,8707921662516351344815),(1929,11584825526706189361181),(1932,100617059377291),(1933,6936818045460759527558),(1934,842257802512646278),(1935,1139531116342124698),(1936,9150427321111833264248),(1937,76170997623353713144184988),(1939,986407629835854027),(1943,9150639029331210920134),(1944,100617059385513),(1946,626468388938715869480406302854),(1948,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1666154859908bd 0x183618580730c19 0x10541ea80af08c1 0x16662cc86048ed3) (w 0x158a326c5970c99 0x29e22b1ce1513a2 0x25fc22749098b0a 0xc5c08788289257)) (q (w 0x1cc44348715037e 0xb2401f839713de 0x343c1aa82ad0296 0x2536185825b1cde) (w 0x1944457c8af0545 0x11144298d0715c6 0x198c10688c7129a 0x2424185892d04b6))) (q (q (w 0x22be15d88ae888b 0x19341a081bd0711 0x242415382a300e6 0xe4c39886df088a) (w 0xe261af803f0616 0x3b5408081b910d1 0xc2c0fa829d0632 0xdac0ca8c668c9b)) (q (w 0xd044a6c92d037a 0x193415580730c1a 0x1b7c22289090712 0x231c1c987310e2a) (w 0x22bc571835f007e 0x34c2106c30b041a 0x167c7108acb1a4e 0x6d415582130b3a)))) (q (q (q (w 0x8340a5876f10d2 0xe4c39886df1212 0xd7c01f88c70616 0xe1c41e894c841b) (w 0xc2c12a81bd1092 0xe2646e823902e2 0x23fc424808105f1 0x21a41a08563029e)) (q (w 0x1cc436f89090712 0xd7c01f88c70726 0x2374106823902e2 0x25341c34171888a) (w 0x1cc3068341037a 0x1b7c106825502e2 0x242418583930e62 0x198c01f835f088a))) (q (q (w 0x339c1c78e0882e3 0x24b41b586550932 0x23fa106c171088a 0x20436f89eb0eee) (w 0xe5c07884e50e62 0x198c32a88c7128a 0x20a40b889090966 0x20140de8869038a)) (q (w 0x3c6106803f038e 0x231c1c989510465 0x16a44a383670cc6 0x201401f80f1055a) (w 0x20a40de81c710d2 0x111446e820d038a 0x6a419f85f081e3 0x15f20b8c03f0da6))))) (q (q (q (q (w 0x231c1a081190a4a 0x1c7c4c1819f1212 0x2514331803f0c66 0x6fc414420d8caa) (w 0x18cc38f8319021e 0x21a401f890903ea 0x2e8c5214233841a 0x5dc53381bd01d6)) (q (w 0x6a41af86cd123a 0x388c36e80b10472 0xc2c11982a90546 0x834434803f01e2) (w 0x3c601f873905be 0x24b44e08ca91369 0x39e07388fe841b 0x243c48e84f312e9))) (q (q (w 0x2040e581191a7e 0xfc496819f0f62 0x2bca119c849100a 0x1a6c33d83b50c8e) (w 0x181430185610be6 0xab4169835f041a 0xfc49680530352 0x8cc08480fc84ab)) (q (w 0x3f6402803f0f62 0x260c07e825510d1 0x30b207ec03f0c66 0x8ce4a3868d1332) (w 0x24b429189c1041a 0x1b9c47f420d807e 0xff40e484f301fa 0x3c44c882390b92)))) (q (q (q (w 0x2bfc49f86050622 0xab430185dd0d46 0x1f34106856100e2 0xc2c01f811f0e62) (w 0x243c37380e681fb 0x20a42ad894509e2 0x8e42e483fd01fa 0x181430189910bba)) (q (w 0x158426e8071055a 0x1cc43e68aff041a 0x24e401f811f0d46 0xc2c49f831101e2) (w 0x2bac746848c81cf 0x158433384db0a6a 0x296430b80e107e2 0xab41af8a430c0a))) (q (q (w 0xc4407880530352 0x243a07ec0e70756 0xe4c26e84ef0286 0x6f42a588290ac2) (w 0x18cc18880fd038a 0x3f6073811f0e62 0x15f4156827d1c7d 0x30442db85bb128a)) (q (w 0xc44078830b01fa 0x39e01f80e70752 0xfc42b0845f0329 0x2b4c4d08c970536) (w 0x16a44a340fd8b52 0x1cc40298473055a 0x14e073803f023e 0x1e0a073c5fd1321)))))) (q (q (q (q (q (w 0x2b242f480fd0cb2 0x1e0c29a80968287 0x2b8c2ff86591602 0x50c30182bf0576) (w 0x231c078892d0616 0x13742ad41a980a6 0x2b8c74d8a42841b 0x181415f89990e4a)) (q (w 0x1a542a58c0f07e2 0x8342b08b2b1382 0x17cc2fa8659128a 0x50c08f87310352) (w 0xc2c01f80f1125a 0xdfa0d4c053118e 0x95601f86331486 0x1b2a13ec4e513b1))) (q (q (w 0x17cc3c142d380a6 0x365c43442df8752 0x2ecc1de84550296 0x24fc54f84051c06) (w 0x23fc0298ac9133e 0x26bc07889390352 0x152c42485230eea 0x9540708535123a)) (q (w 0xfc34585610a96 0x2d1c2f98b2681c3 0xfc08f8731125a 0x8344a240f181c2) (w 0x38401f811f0353 0x8342af80f0841b 0xb4c0d440e181c2 0x231a078c03f023e)))) (q (q (q (w 0x8ca0d4c0530cca 0x47c3e6873101c2 0x3c42b08523007e 0x20a44ac870c81e3) (w 0x3c41ba8849038a 0xfc08f81a9121e 0x3844a38053118e 0x38601f875680a7)) (q (w 0x1b92078c5350a3d 0x11bc30c41a989ca 0x1e9435686fb05a2 0x88c2f384e90f46) (w 0xf9c026801b04e6 0x1c2c71d829706d2 0x2a4c35189790c66 0x1594121842b0cf2))) (q (q (w 0x8ce3c981aa841b 0x18ba12ac8230e2d 0x1374415882d0d4e 0x14a139c4f104aa) (w 0xb4e31582d18cba 0x20ac12a882d04e6 0xb4c415425589e2 0x1774284860284e7)) (q (w 0x20b435385230d0e 0x95408f87cd0ac2 0x20b441586a704e6 0x12d422742738cae) (w 0xfc4284860485a7 0x15844e086571056 0xbe6139882304aa 0x204a185c4691165))))) (q (q (q (q (w 0x1f9401f86350f5e 0x70409281b7102e 0x143c406814b02b2 0xc2c26d83d91766) (w 0x2fac413840505f2 0x207c4e085231036 0x152c405865d0a6a 0x9cc41182550ac2)) (q (w 0x5443da41258cca 0x8e41568813101a 0x3f403980c30c36 0x117c2f485d70b52) (w 0x195c09283c91e5e 0x14d42a5881f1016 0x208c13985611382 0x198432e8ac904aa))) (q (q (w 0x325c5b6850081fb 0xf6470141258bd2 0x6de32d805282b3 0xd0a12ac65300a5) (w 0x9ce16a8d7d0516 0xbe63f880811171 0xc2e40380811201 0xd060be8dbb1b19)) (q (w 0x247a1b4c5350eb5 0x1324238881f09ca 0x42407e436b898e 0xea42f9878881fb) (w 0xe1e2b2805286ff 0xe262de83f11e5d 0x3ae21c7c1190041 0x323c34b40fd81fa)))) (q (q (q (w 0x10e621c84588727 0x250432e83870485 0xff449d823904b6 0xfc1ea80af08c2) (w 0xe1c03c8c3e870f 0x1a7c4a44387800e 0x18542ee86850c52 0x1a8c3d98aff0b8a)) (q (w 0x2a0c01f835f0aba 0x232402982d50aca 0x25046b0809d0cba 0x11841fe814b1276) (w 0xfc46f83d5015e 0x11143908188888b 0xf540578007000a 0xd7c1634189870e))) (q (q (w 0xb1e01f886b1a76 0x346422f8e290eb1 0x1a2c36281ad00e6 0x2c003814b058e) (w 0x16140ba886b02fe 0x12a446442c7807e 0x19843318911070f 0x5d443582c71276)) (q (w 0x1d1a163c03f0296 0xe1a222c6a5166a 0x12cc59a87470052 0x25021c3c03f0296) (w 0x14c564838b1bb6 0x345432f81f5076e 0x2a403180390556 0x2442031c03f1276))))))) (q (q (q (q (q (q (w 0x18c3a38189070e 0xfdc1534063888a 0x2c40d7886a854f 0x1734435438780e6) (w 0xa9c01f80730162 0x17b2153c03f06be 0xba41a943f7807e 0x2a40578747058e)) (q (w 0xd621a9c2a707ee 0x1c7c01e43f7854e 0xd54164831b088b 0x7d41a988c9054e) (w 0x297435582aa854f 0xa9e1fb82c7054e 0xa8c15689d71a75 0x2c1c37780af0e8e))) (q (q (w 0x13cc0a44353807e 0x46408489111056 0x1b141c340dd81ba 0x356c06e831b0e3a) (w 0x21ac6e1835d0592 0xb1c11581f50162 0x1bbc58380af0e8e 0x3761a982091192)) (q (w 0x198415381191221 0x27e413f886b0efa 0xba46ad8e631192 0xb1c69d835d1a0e) (w 0x8ae06e80070016 0x2c143d380af03c5 0x341c1ac8e6304fe 0x18a06ec22b01ba)))) (q (q (q (w 0x20aa031c0dd0456 0x2324153810f037e 0x1a940c4820f1222 0x21ac1438f210556) (w 0x18e11580dd00c6 0x247a06ec26306b1 0x62601f89410eaa 0x1ba2115c1191535)) (q (w 0x2bfc2e28b990d06 0x9fe01f84050d46 0xf0437d83e905a5 0x90c1258d2d0dfe) (w 0xfc2ae8b31080a 0xa9e12d80dc8497 0xaae0a5803f0aa5 0x154a163c0ab1e41))) (q (q (w 0xb1c435814b00e6 0x247a153c03f054e 0x299c01f89410642 0x8e4480835701d6) (w 0x2c4163829b0a52 0x2940558747054e 0xb1e16380dd007e 0x299c075852906ad)) (q (w 0xfc153800b02fe 0x26c04a874685a7 0x25245cf8164812b 0x90c2d780130812) (w 0x159411c825903ae 0x33c330893b01ba 0x1cc43628bfb0296 0x14c08f868b0f62))))) (q (q (q (q (w 0x224c477833b0cba 0xa9c480886b1282 0xb4c04a88070a06 0x329208fc03f058e) (w 0x2fec0a583218b06 0x2404435868b0d8a 0xb4c04a8807054e 0xd4e01f811f058e)) (q (w 0x1ec408c865f1191 0x201c08f891106a6 0xb1c43582d3012a 0x3f204ac03f1202) (w 0x126c08d411f838a 0x11b43318b991276 0x47c464865f00a6 0x212c0b086ad13fa))) (q (q (w 0x115469f8bfb003e 0x119423189ab0d8a 0x1a8c34587b10922 0x224c49788ef0312) (w 0xfc4a0891f080a 0x2404163886b00e6 0x14a08dc095054e 0x71c425418999de)) (q (w 0x1a2c3628d3f05a7 0x46c01f8807123e 0xb1c4358073012a 0x232408c80ee812b) (w 0x1974488886b0cbe 0x2aaa08dc2c700e6 0xba4193832b0652 0x46408588c91056)))) (q (q (q (w 0x162a194c1011262 0xa6c22c83b717de 0x17741fe855d1662 0x90c3518aff0b8e) (w 0x198449d80530aca 0x2bc3a383291222 0xb1c43582510152 0xa9c4a0811b053e)) (q (w 0xfc04a80630472 0x1cc163886b0b9a 0x151c1b4411b807e 0xfc04885528487) (w 0xca601f87b0854f 0x228a0aec15d0361 0x120c02941b1807e 0xd4e32f80528657))) (q (q (w 0x14a172c2e500a5 0x18fc02943698c82 0xfa63138052870f 0x15aa1fbc99500a5) (w 0x1884029444f8c12 0x11be311805288c7 0xbc21cbc03f072d 0x182424642f18c12)) (q (w 0x120e01f867288e7 0x19c2246c03f0cdd 0x11fc029449b807e 0x122e304848a88ff) (w 0x14a247c609091d 0x18940294487890e 0x12d601f86888953 0x2c5a277c6090ccd)))))) (q (q (q (q (q (w 0x182456445258c12 0x154e3048af28a53 0x1eaa2aec03f0bf1 0x1824634455f807e) (w 0x15ae01f86068ac7 0x1b022cec03f0c5d 0x1824653459f807e 0x16f666f80528b5f)) (q (w 0x30922e4c609193d 0x182463945cd807e 0xd361a680528baf 0x309a2f3c03f1541) (w 0x69c02945ed8c12 0xe2e01f838a834f 0x14a2f8cd3300a5 0x18246e742ed85da))) (q (q (w 0xa8630482a08bf3 0x1a4a2fec6091b65 0xfc5a746078c12 0x186e76880528c1b) (w 0x14a310c03f177d 0xfc5d34435886a 0xcde01f83368c47 0x2a0a312c03f1401)) (q (w 0x18247794627807e 0x160e30485828c5f 0x1f7a319c6090fa9 0x182421e463f807e) (w 0x14f6304853c887b 0x86a25dc6090975 0xfc2ab421b807e 0x134626880528aaf)))) (q (q (q (w 0x1622320c60918fd 0x18242e04589807e 0x126630484988b83 0x3ea175c2eb00a5) (w 0x182465240fb8c12 0x194e3048c9c8c9b 0x6521fdc3fb00a5 0x18246a641958c12)) (q (w 0x89611280528cb7 0xbda1dfc03f077d 0xfc13d42f7807e 0xbf630482fc84f7) (w 0x16ca1a3c609068d 0x182432445b3807e 0x197630486ae8c93 0x12c232fc6091929))) (q (q (w 0xd2402944b1807e 0x199e3048d8c8693 0x14a337c03f129d 0x7ac02944d989b2) (w 0x19c63f6805283d7 0x1682339c03f1121 0x14fc02945a1807e 0x19e601f87528a7f)) (q (w 0x15e21f1c03f07c5 0x182411a45798c12 0x19ee4c78052846b 0x57a341c03f1399) (w 0x1824321415f807e 0x1a1630489708c87 0x12421d1c03f0745 0x18243a04491807e))))) (q (q (q (q (w 0x50e30481428d0f 0xd0201fc03f0419 0xe4c029420d8c12 0xc86304832080a7) (w 0x349a1a0c0611095 0x2ac4d6439387aa 0x2b0c58d8e6a8c13 0x149c4cd4689923e)) (q (w 0x238c41d8e3b0a56 0x149e0e8867d11f6 0xadc21484e90b8d 0x24643fd83750aca) (w 0x9c40e88527107e 0x171c20084e88853 0xdd42b282b70b96 0x20fc48c88f50ff6))) (q (q (w 0x266c24d440184e2 0x11b430788fb0806 0x162433e850f073e 0x1efc34484290802) (w 0x25e42128775045e 0x9c40e888d115fe 0x136c25184728807 0x291c5b1837f168a)) (q (w 0x9441a784031252 0x155c038823f0472 0x198432b814b0966 0xb44117873103ea) (w 0xcd418a82cd0592 0x14bc00381bf0382 0xd40fa86570262 0xec38c86090416)))) (q (q (q (w 0xe4c1688665004a 0x3762105cdb102fa 0x182401a820b1a4e 0x36c40be80050ae2) (w 0x17c42aa8358806b 0x1d1c04a87788417 0x56629681588727 0x195c61f85091e41)) (q (w 0x100e01a81750aaa 0x34ea214c0351e3a 0x250a251c42904c6 0x13740d285e313b2) (w 0x136c25e86048967 0x195c33083930966 0x6e414d89f9006a 0x10a41a58403025a))) (q (q (w 0xd5a1c9c4a304b6 0x100c1c984a384c6 0x128e07584a28727 0xb4420184290726) (w 0x39ac19785c68727 0x1bcc20082050aca 0x18b41bb86b50316 0x1efc311859d0bc6)) (q (w 0x9c44688aff045e 0xcd2102c21f039a 0xfcc4448237037e 0x137426d83db075a) (w 0xc5c18a801d040a 0x8e414f82c905c6 0x155c15683571ae6 0x299c11f857d06be)))))))) (q (q (q (q (q (q (q (w 0x27c188833b0512 0x195c16382d1006a 0x1c6411787310372 0x4b44fc86610076) (w 0xe4c2df84030852 0x27e20184290946 0x382102c4030945 0xb1c26d80e189ba)) (q (w 0xd43308657097a 0x168c20189f90372 0x10a4096809f040a 0xd43328024806b) (w 0x28340528634806b 0xd62018035132e 0x14052825d1a31 0x99c1818356813f))) (q (q (w 0x17cc719420583da 0x7c60f8869d0d36 0x8de46885650e25 0x171a12ec8fb11fa) (w 0x234457f82f71326 0x236c1c588d8858f 0x2e442388924865f 0x9ee13d82ee866b)) (q (w 0x232a186c8c10619 0x13c4464830d0252 0x178a094c8370a46 0xe4e464830d89ba) (w 0x13741c989d91195 0x4a632b88c90252 0x230427f84991755 0x9f415681a48727)))) (q (q (q (w 0x8bc39888c9072e 0x18a422b41a5902a 0x372c30086370ae6 0x119c6208d090a8e) (w 0x23040d28b470a8e 0x8445e839308e2 0x5a445a41a58252 0x20dc1178731034a)) (q (w 0x10f45d58814834b 0x230446485d704fa 0x69429a81290042 0x2d1c21e86a08727) (w 0x4a40d285351182 0x2e8441b41298726 0x232c1178731034b 0x391445c41298252))) (q (q (w 0x1fc45c889b10296 0x130c45e8469038e 0x10943628be119f2 0x847638549102a) (w 0x23242788b4709fe 0x4a426e88c1061a 0x117c17c430d90aa 0x1b9407783b700e6)) (q (w 0x4a40e3885509ba 0x13c476384f10042 0x13744ec439390aa 0x232c1c988c90a96) (w 0x4a40e28129061a 0x102a094c129037a 0x22840d1430d855a 0x1cc4c684c68347))))) (q (q (q (q (w 0x228421280ef17c2 0x6f4748802110aa 0xeb644788ca8727 0x14dc0798d8f0ac1) (w 0xeb61d688b481e7 0xeb41edc7db13b1 0x230429b80f31192 0x152c1ed40f38726)) (q (w 0xb421edc8c9075a 0x303a1f9c5610252 0x1d840cd82ef1a1e 0x151473d83c9188a) (w 0xfcc2a58ca90a92 0x23041c980f307b6 0x2282079c1c70fe2 0x9442a43938cc2))) (q (q (w 0x152c2b043db9136 0x10066ed88b487e7 0x110c04087230b42 0x2cfc0d1845c8807) (w 0x26bc42a84031172 0x33ac20e41a3884a 0x22d42388d0f0042 0x22f41fe8bc70a16)) (q (w 0x22e42f0824a8807 0x15cc59f842f0b8a 0x11b46878021118a 0x142c45a816108e2) (w 0x22fc5e384910a1e 0x10943ba88c3116e 0x92e44d88d115fe 0x10142d084011189)))) (q (q (q (w 0x14e2200c8b905f2 0xe9c010807309c2 0x10042218b3f08ba 0x100c0d1824b084e) (w 0x10943b087751136 0x14a442a88b7117e 0x22f41f088150fe2 0x152429b81990336)) (q (w 0x232c2b085231952 0x6f446081c507e6 0xe4a0ccc1c70252 0x71c3f889b1038a) (w 0x1b1445c819910aa 0x3ca0d1c1bd084a 0x68c0cc81c50caa 0x3ce0e280f28333))) (q (q (w 0x66416888a10651 0x3cc45c81c50fe2 0x9540de8855038e 0x272434e40f38332) (w 0x12c20d1c5f50a6a 0x46427e424b88e2 0x20ec07688ce8727 0x17d403c8602874f)) (q (w 0x100e158877a8803 0x10760f382510ef9 0xa9a214c761100d 0x77418a442f82a2) (w 0x198401041dd862e 0x11b6315859e88cf 0x17b2259c4711165 0x2ac44e44c782f2)))))) (q (q (q (q (q (w 0x34ec14f877889c3 0x754131829f82ea 0x13a63318213098e 0x34ec15f879f15a5) (w 0x2abc6ec44ff84b6 0x2c427f81d903b6 0x282412d898509c2 0x13fe2748663098e)) (q (w 0x28ac3ae840510f9 0x52c0ba8a070a4f 0x21f425988848a57 0x81417185230eba) (w 0x14aa102c37b06ae 0x175c2b044b387b2 0xbdc45985dd0a46 0x1e4470942f788e2))) (q (q (w 0x14be3c88b628a57 0x14bc17b87911d59 0xa8c11c82050a56 0x2c425980950a12) (w 0x198c01084c70156 0xbde39d8966840b 0x81453384a30641 0x131c05580b10966)) (q (w 0x13fc4d686630042 0x349a102c4e90caa 0xbba251cf2107ae 0xbdc3b54205840a) (w 0xbde69383b706d6 0x20b427284f70c19 0x1cd44fb895d0e56 0x148c4b387310e66)))) (q (q (q (w 0xd7c08082f71406 0x5d46da87790372 0x390a17bc0250162 0x131c32a82f71ad6) (w 0x89c0dc42f78cc6 0x35ac05886550946 0x89e331802105ee 0x2aaa17bc4490849)) (q (w 0x18ac12544499c8e 0x12cc4d38321110a 0xb8c3c884488497 0x12cc1ab82c90496) (w 0x198c0108655012a 0x81411382a304b6 0x269a052c0a50156 0x25450381271366))) (q (q (w 0x2ac32a83591a76 0x89c05282ad0536 0x181204ac263040a 0x25604a829d0b2e) (w 0x296109829f03a9 0x26b405285b91419 0xbbc331809504c6 0xd601a82ee812b)) (q (w 0x20ba052c35f12cd 0xacc0308127838a 0xa1c09a87e905de 0x186072802b1b5a) (w 0x4d6091865903dd 0x8161a984bb091d 0xec4f2898d0991 0x184080846910ba))))) (q (q (q (q (w 0x394091820510ae 0x48e25284c280c3 0x40403089bd026a 0x18626b885d08d2) (w 0x184080843101dd 0xedc23482f680c3 0x3940808205054a 0x269209ac06109aa)) (q (w 0x4d41db846905ee 0x39403084d50066 0x103c54640618202 0x4dc6c1845b0a26) (w 0x39409e802b0066 0x133c18c406180c2 0x4de68b8560826b 0x135c07280610912))) (q (q (w 0x4f60728be680c3 0x135c09e80ad154d 0x127c6de413d80c2 0x4f409980e50ac2) (w 0x12746de420580c2 0x4f409980e5040a 0x360c1da406180c2 0x4f66c189c08267)) (q (w 0x13b2102cd8313e9 0x360c5a242279b06 0xa766c18b468497 0x3a14fcd831755) (w 0x360c006400f9b06 0x266c18008801b 0x339a151cd8318b5 0x360c65543219b06)))) (q (q (q (w 0x11266c18888876b 0x3a0222dcd831b7d 0x360c55544899b06 0x12766c184d0891f) (w 0x32a224fcd831699 0x360c0a044a39b06 0x12966c189a88283 0xb720cacd830329)) (q (w 0x360c6f042dd9b06 0x12ee6c184e68967 0xe42263cd830ee1 0x360c74143919b06) (w 0x13466c186748993 0x22c226acd830ee5 0x360c27d44e79b06 0x13b66c1854e89d3))) (q (q (w 0x1942049cd830125 0x360c1d744f79b06 0x13ee6c187b6875f 0x1a1227fcd8312e5) (w 0x360c0a145099b06 0xbfe6c182fe8287 0x182a121cd830485 0x298c71f45139b06)) (q (w 0x35c3af847a8a57 0xef435b82f70926 0x3bc27e8049011a 0x5a44a885ee88f7) (w 0x6fc40c44938232 0x46408788590a5f 0x2f8433088e50fa6 0x18e41cb4539884a))))))) (q (q (q (q (q (q (w 0xe7c1d08ae68a8f 0x27ac4ac43df87be 0x23bc0df88190e52 0x239a2a4c39b04aa) (w 0x261470a88cd19d2 0xe7c1cd863d00e6 0x260c38f8ed503ea 0x216408c87d30ed6)) (q (w 0x1fd22a4c8e50a92 0x162c04085a31bc6 0x1d9c4d5897908aa 0xe741cd81190fa6) (w 0x14e447488e50742 0xe7c1cd82f68a9f 0x25fc22a457191ca 0x15c4087852e8b2f))) (q (q (w 0x1524471854f10b2 0xf7c297c2d111ca 0x152603c860487bf 0x233412d871b01ce) (w 0x14bc294831107be 0x23e42c843df8a72 0xe6c1ef889f03fe 0xf7e29c88e90742)) (q (w 0x1712297cc7b0f05 0x2cc457f858b18f2 0xe741cd803b11a2 0x23ac29c88e90742) (w 0xd4c45b439d87be 0x325c2b043df873a 0x90c2b045398a6a 0xe7433288b68a9f)))) (q (q (q (w 0xe7433188b68ae3 0x16e61b28f128b3f 0x1840d5814b1659 0x12fc0d745d78202) (w 0x12fe39d8983072e 0x252a2f8c49f0ac1 0x2f8459884c10cd6 0x23bc21284570076)) (q (w 0x23a42b888e50cb2 0xe7c1d0839b0b3e 0xe6e1ef839d116e 0xe760ce81c5095d) (w 0x21e04381610359 0xe7e0d5895112cd 0xe860d68951072d 0x6e2167c2cf06a9))) (q (q (w 0x60a04cc1310132 0x1e5a0c1c51f1a3e 0x1cc43e872f1ac6 0xc0e18182f087bf) (w 0x18746e28d070281 0x145c34e44af84b6 0x79e0f387ca8983 0x822b8c71f1da9)) (q (w 0xf4e1db83d30abe 0xf4038828f0ae1 0x12322afc11901de 0xf962d2858b07ca) (w 0x2b4a2cfc99f18cd 0x2bd42b145a584be 0x54e15d81528ac7 0x24ac22a80bd072d))))) (q (q (q (q (w 0x1cec46889ab080a 0x1b6c39f40bd807a 0x188428585110092 0x11c427184df07fe) (w 0x35bc44343ff8736 0x13ea26fc1cd03a6 0xe0c06f44e38b3e 0x1ae406540df8a82)) (q (w 0x5c215804d04ea 0x143c0c88ee701a6 0x1b644fb81ab18c6 0x1cc439986df0eda) (w 0x16aa065c39b0a5a 0x42428c41918f2a 0x9d61cd8a8a8357 0xa1c1c39b0d65))) (q (q (w 0xe6c35c40038736 0x142e1cd86ba89f7 0x1ac2288c39b0d59 0xe6c61d452d8736) (w 0x7e61cd81f88b3f 0x7ca2b4c39b0ad1 0xe6c0ad41f38736 0x111e1cd844682b7)) (q (w 0x289a0b2c39b02c9 0xe6c07a45ab8736 0x17d61cd870281eb 0x57a1f1c39b07c5) (w 0xe6c678415f8736 0x1ee1cd807a8c13 0x8ca01fc39b007d 0xe6c23d42338736)))) (q (q (q (w 0x11ee11787308737 0x245a1bec37d0549 0x195c049460b833e 0x183675e83068127) (w 0x1c1230ec7d1095d 0x25ac3b74621829e 0x31d446d46238232 0x105c22c46299286)) (q (w 0x304423184188c6b 0x127c245863507e2 0x1bd429a85330a62 0x2cfc20b85210016) (w 0x105e20b86f5093e 0x16e20b805b1549 0x3ba220bc2d70635 0x16c0ed805b14aa))) (q (q (w 0xcac28e44199a3e 0x14ce15985e48917 0xba2f2c8f91c75 0x167421d84250c1e) (w 0x335c241402f821e 0x9de04d82768b3b 0x2bc0028ae91bb1 0x2364762811c8c1f)) (q (w 0x16463a88d3119e 0x1094398898317c2 0x166152822f007a 0x1f843a48e8b0969) (w 0x199461c8059038a 0xf44c1822f0f9a 0xa6c27186030bba 0x1cc002852908b6)))))) (q (q (q (q (q (w 0x183c33180af0156 0x904333405986a6 0x42c0a588251036 0xf44c180ef035a) (w 0x3c2a085c425135e 0x21ac0f7827d0e86 0x14dc0e2810b101a 0x42e11787bf000e)) (q (w 0x11341de8a570359 0x26ec41d41ef88aa 0xff40f788cf10b6 0x26bc0858d9b0cce) (w 0x1c01e84251306 0x19643328059054a 0x2ac05783530cc6 0x2202cc0730136))) (q (q (w 0x2e479884d1059e 0xac02c825b041e 0x16aa015c20f135a 0x16608e83bd0fde) (w 0x514066801502c9 0x144435a40158092 0x314420a84188093 0xfe01f82368137)) (q (w 0x165a05cc1f50715 0xbd44b340cd877a 0x2cb20a2c2db0217 0x1d2a0b2c48502da) (w 0x3a4c177416d8a5a 0x90605182ee83df 0x1032167c2c105dd 0xe2a206c3830e9e)))) (q (q (q (w 0xee200cc0190036 0xbba00dc04f00a2 0x3714177425184a2 0x1dbc00a8cd88833) (w 0x116e2ab82ee802b 0x2402257c4af05dd 0x25044358949077e 0x1f6427e43bf923e)) (q (w 0x130a296c0f3117a 0x257438c89e50b3a 0x155e00d81ac8987 0x1baa2cbc10f0d6d) (w 0x21e4177459d914a 0x18d66ed82ee8c1f 0x18de46187271001 0x107231cc1191d45))) (q (q (w 0x14443c742bb8576 0x219c238827e883b 0x2174528885f10da 0x232c67488e084ff) (w 0x29fc41b463d9242 0xa5a328c0f3117a 0x20da335c1cf039a 0x11c42b5467581e6)) (q (w 0x19f63b783ba8ad7 0x124e45e8493107d 0x772160c2c10c05 0x223c43641dd95ae) (w 0x1a263f0823e8d0b 0x1fca256c67d0959 0x71407e8329038e 0x3f40e487f28d17))))) (q (q (q (q (w 0x1a2c305899d17f6 0x10943628663116a 0x110c2a384ac8d17 0x2864362866302c6) (w 0x8bc1d984250e62 0x47c07944ad8d16 0x12b4331863f0d12 0x1ee208fc1b70d16)) (q (w 0x22f40b8831d038a 0x234c01e873b0cc6 0x1b7c4d8411f823e 0x151a18ec7310fe6) (w 0x3d2256c03d0e76 0x4541b1821f0492 0x189c2be83f51afa 0x23f445c863f0b42))) (q (q (w 0x21ec46787c51202 0xf438f819f11ee 0xf4c24c8c0e81eb 0x3d42a784dd0252) (w 0x3d608f8663095a 0x33a441c81c51c2d 0x18f43288c6316ea 0x2f8433082a508e2)) (q (w 0xecc2128a190d8a 0x163a07ac0f50cc6 0x13ec4b3877f06c6 0x9261488c0e823f) (w 0x207a07ac0f5036d 0x2f7c38a81c512b2 0x247c33082a50926 0x234c33188bd05aa)))) (q (q (q (w 0x1ad207ac1b701ea 0x7243fd429183e6 0x124e076883687a7 0x93612684fb0e01) (w 0x319c283838511ad 0x17a40d18b1f040a 0xe164b18e62840b 0x141e103804f052d)) (q (w 0x130a2c7c1190a31 0x72470c44c38232 0xa9448084290d7e 0x252418588ec8853) (w 0x14dc29a82e71096 0x53c31342e7893e 0x1cac47088cb109a 0xab40c3873313ee))) (q (q (w 0x14d42d887e10c0a 0xc2e291849f0a6e 0x68e0d18c670709 0x129c41581c51095) (w 0xb9c0d189490356 0x10a408c82d505de 0x68e15288df1192 0x130c23686e312b5)) (q (w 0x1a240e28e17102e 0x81418e41ab91c2 0x22d408c81ab0a8e 0x68c18582a5119e) (w 0x6ae07a86630cc2 0x2132102c5090ac1 0x1582173c8370b1e 0xb9c0a786270252))))))))) (q (q (q (q (q (q (q (q (w 0x3ae40b8431d8fc2 0x81418e81c50332 0xa940d1830b0356 0x68e33180f50cc2) (w 0x124a0d5c2d70b55 0x4640b842058332 0x68e0d181b68617 0x127a18eccd30be1)) (q (w 0x1cc1d0438599a6 0x10541c2809a8853 0x6ba04dc0f50346 0x2f4c24f41a3822a) (w 0x6be04d80f50a6a 0x16bc25082631709 0x14f4330840708db 0x1a240d7809b01ea))) (q (q (w 0x21dc0d588ce835f 0x110421d80ef09fa 0x6640e280fd0316 0x198c07a8503035e) (w 0x276446f4199836e 0x1b462a8c188357 0xa9407e81ab05aa 0x144c09484dd053e)) (q (w 0x14d40cc853d1656 0xa7a036c66301ea 0x16c0c181cb081e 0x1b603681b68307) (w 0x1b8c40b86d50029 0x130c08c81c50f8e 0xa943f083750906 0x23843308cfd0c56)))) (q (q (q (w 0x1374281887711be 0x2f4c24f85610252 0x198c07a806d0136 0xc5c4ed8966802b) (w 0x53c5e741ab81fa 0xa9422c82e7076e 0x6ac14f84f3081e 0x5416a84dd0fc2)) (q (w 0x2f4c24f85610252 0x66407a806d0136 0x156c4a441998cc6 0x3f418b85190e2a) (w 0x5416a8199038a 0x127c2b084dd0252 0x1b404d80f517a6 0x97200ac1b70cc6))) (q (q (w 0xd94310406d858e 0x56c48a86b48137 0xfcc42540f582c6 0x126411c83210136) (w 0xee20adc52915a6 0xf1c19e85c70bee 0xd8c35e87a90f76 0x66601d87b306c2)) (q (w 0x88c0d5c21f0bc9 0x159411f80710332 0x25041d98b110333 0x24ec449892f02b6) (w 0x56e4a488df002a 0x57c27d80750359 0xae403d81070206 0x202203dc1df0d6a))))) (q (q (q (q (w 0x41e15b8103838e 0x41c03d87610205 0xd8c0e2882d00e2 0x24cc47087e106c2) (w 0x1b141178731112e 0x3a8a081c23f084a 0xa7c0a4410781fa 0x57e25681028293)) (q (w 0x14f429a829f0ac1 0x6be0e280810e92 0x182c02b83c90549 0x148c09e824911a6) (w 0xb7c14f85611656 0x7243f981af119e 0x10943ba86c5038a 0x8dc65785c484bb))) (q (q (w 0x180c71d85dd0b4e 0x236c46a830703ea 0x20e41b682b98512 0x9c4156803b1662) (w 0xbcc15c42c780e2 0xbd421d42b98722 0x22d466a80fd06ee 0x2c94163818b0572)) (q (w 0x21dc46a803b1662 0x9c4156854d11b2 0x13520c5c25d00e2 0xa2c11b425d8a7a) (w 0x180c2d185dd0bca 0x62c17782ad0c0a 0x8fc46c88db00e2 0xecc588815f02b6)))) (q (q (q (w 0x22ec152418b802a 0x92441f860b0792 0x15845958523027a 0x6bc41d82df053e) (w 0x6be0e281c90fce 0x202c03d85a70355 0x211c42288311082 0xbfc1d581f080f7)) (q (w 0x6ae30185f30a96 0x41c03d80f30722 0x1094362822f0e62 0x1c4156803b0e32) (w 0x1b140d78b250512 0x91437c407b884a 0x20c442081078aca 0x41a0d7c847108a))) (q (q (w 0x200c40087eb0ffa 0xacc15881af038e 0xd8c038807b05de 0x56c1af836506c2) (w 0x541d98b1102be 0x1ee081823f0316 0x12c00b82d90499 0x16e40e7828d04d6)) (q (w 0x1b1404d85ef1376 0x26e01e86c7084a 0x8bc3988c7511bd 0x1c45d7849a8207) (w 0x1ec117862b0f7e 0x348a03dc07b0206 0xaa417741038fb6 0x56e1d881ea820f)))))) (q (q (q (q (q (w 0x7144ec82d11df1 0x182c0afc54b11be 0xc520c5c07b1c22 0xcfc08a80f503f6) (w 0x259c0b8827106c2 0x1cc40b188830afa 0x3d601d8719045e 0x246407a835312c1)) (q (w 0x540c58163123e 0x60c46740f580f6 0x137440b88430392 0xcac152856104fa) (w 0x57c431853508d2 0x236446f807b033e 0x238400a842517c2 0x58e22f890082bf))) (q (q (w 0xe6c17b8073076e 0xd4c464811919b2 0x1b1449d88930a06 0x122c23482a5084a) (w 0x252442585411e3e 0x20da0b8c14f0296 0x1ec1a9418b8616 0x62c18580f2835f)) (q (w 0x218c19582a5035e 0x3d40a5815f029e 0x714416418b80f6 0x122c23482a50666) (w 0x62c42685370a3a 0x53c0b8842517c2 0x1ec00a80f502be 0x186c27e40f58296)))) (q (q (q (w 0x13f20afc0f500f6 0x1ec1a988c90456 0x724400417181ea 0xfc43c1418b904a) (w 0x47e03a811e83d7 0x7ae2f481eb1341 0xb420fdc1c90fe1 0x47c0fd422b80f6)) (q (w 0x1dbc08988bf10e6 0x5c16882a51142 0x13f439886c5035a 0x67c0d7822f084a) (w 0x5c40af80f500f6 0x27604e82ee81eb 0x26fa08fc2c105dd 0x3404038415f9b2a))) (q (q (w 0x8bc39888ab0ad2 0x67e680818682e3 0x115421380510819 0xaa608b81fb9512) (w 0xdcc06a82310ced 0xec11f843b0e32 0x3d411582a50232 0x236443b88d500f6)) (q (w 0x560d788b5002a 0x5411583930549 0x3d444781af116a 0x33640398e14802b) (w 0x47408b83fe80f7 0x1b142e683bd02ba 0x10943ba8be1135e 0x24ec08e891e81eb))))) (q (q (q (q (w 0x6be20280cc82bb 0x1ffa046c08d0345 0x7ea0a9c87902a6 0x9e42d441a3935e) (w 0x250a0fdcad304c2 0x8ec49e422b911e 0x8ee36889008463 0x3462017c02f102d)) (q (w 0x11e2130c4611a3a 0x9e630c8615092e 0x73c025826d0499 0x5c31383f50222) (w 0x1afc757831a802f 0x28e0518598849b 0x454088816d0785 0xb3413a416d8232))) (q (q (w 0x3bc18d808b05ae 0x2622160c03b0e32 0x1754027826b09f6 0x44408a81a10436) (w 0x234c08e88ce84d7 0x106c333411d91b2 0x4720bdc00b02f6 0x352a163c817021e)) (q (w 0x215c4328a511522 0x15842db878085b3 0x237a173c06709ce 0xbe1528ef9005e) (w 0xbba104c20905dd 0x83c177425b84b6 0x2be05782ee841f 0xbba109c21305dd)))) (q (q (q (w 0xa2405b40ab8156 0x2ce14480b2816f 0x99215fc2bf05dd 0x96417742658512) (w 0x2a605482ee84b3 0xbba058c0b105dd 0xaf4177429b8536 0xa6614c82ee857b)) (q (w 0xbba185cb0705dd 0x349c17743219a1a 0xcf62f682ee8667 0xbba19fc2891919) (w 0x37ac1774393964a 0xec661f82ee8737 0xbba1e3cdc305dd 0xbb417743f39bb2))) (q (q (w 0x8a611482ee85db 0xbba143c28705dd 0x27e417743f59c5e 0x103672a82ee87ff) (w 0xbba207ce6105dd 0x1aa4177441b9cb6 0x110630682ee884f 0xbba22acea505dd)) (q (w 0x3c4417744599d3a 0x124e1448c1a8917 0xbba24bcf3105dd 0xa2479a44a18fc6) (w 0x7ee14481fa894f 0xbba261c2891c95 0x4fc17744d59e32 0x13ce76f82ee827f))))))) (q (q (q (q (q (q (w 0xbba284ca0d05dd 0xa24542449d893a 0x14de1448cb28a33 0x1ef229ec99105dd) (w 0x25dc17745418512 0x3ee14480fa8a8f 0xbba0a0c14105dd 0x214c177455b9a1e)) (q (w 0x16663c682ee8b1f 0x10b2129c25305dd 0x94177442d8512 0x168638d82ee804b) (w 0xbba2d5c79105dd 0x39bc1774345868a 0x16e63be82ee8b5f 0x173a05dc0bb05dd))) (q (q (w 0x145417745c78512 0x173e3b182ee8a2b 0xbba1c8c39105dd 0x1d4417744d189a2) (w 0x17be3cd82ee8bdb 0xbba27bc4f705dd 0xa242bc45f18c3a 0x15e64b682ee8513)) (q (w 0xbba2f9c67b05dd 0x1b5c17740398072 0x183641a82ee8bef 0xbba30dc68705dd) (w 0x39c17741438286 0x46e08d82ee81cf 0xbba031c06305dd 0x1da417744d989b2)))) (q (q (q (w 0x15562aa82ee8c3b 0xbba15dc2bb05dd 0x82c17740c7818e 0x27e04f82ee8417) (w 0xbba270c4e105dd 0xc1c17746219c86 0x12fe25f82ee860f 0xbba313c9f105dd)) (q (w 0x1fe417741e783ce 0x9de13b82ee8c7b 0xbba015c02b05dd 0xae417740a38146) (w 0x98613082ee8573 0xbfa0a9c15305dd 0x7ac19942ef86fe 0x18fe0e3882e83d7))) (q (q (w 0x5442b84ad0d09 0x19ee0e087f28ccf 0x1f82343c1c10fcd 0x1a3611f868b837a) (w 0x1a42333c4ad0cce 0x8bc398869182d2 0x1a4e00a886b11be 0x15ee2bd85750c29)) (q (w 0x29c234ac1bf102d 0x5c27e46978392 0x223c4368c391c22 0x8200bc03d1306) (w 0x187444c407b80f6 0x213403d805b02ca 0x260c188886d01da 0x2ef425d407b807a))))) (q (q (q (q (w 0x12ec03d41658886 0x5c4478443190e 0x199c29481650b7e 0x1ee0ff8d7c802f) (w 0x187601e871f127a 0x17ac208848b0c05 0x17ae0588e148917 0x185a051c2cf0145)) (q (w 0x139e30784e70a36 0x182c25180790c2d 0x234c08c8471126a 0x195c010852310ae) (w 0xa742b080170622 0x199c29484e70916 0x15fc60f80be802f 0x146c32b83dc8a37))) (q (q (w 0x5c0de83330aa2 0x158425d852909ce 0x199c221848b053a 0xc6200bc66704aa) (w 0x1fcc38f81c901fa 0x215c0ff8761007a 0x71c3f4448b91b2 0x1b1c1b3827289cf)) (q (w 0x187401e82110e3e 0x199c0b2848b0423 0x59434680170a52 0x199c12a86670a52) (w 0xd7c3228e08802f 0x16a41a182bf0966 0xa8a0b2cad30472 0x138c64385e909ea)))) (q (q (q (w 0x1fbc27c823284e7 0xf44c18119011a 0x140c43b842517c2 0x2343468856811b) (w 0x6fc42b408d91c2 0x23408e82c70232 0x195c01083bd04e6 0x5c18888d9119e)) (q (w 0x199c2128be10a52 0xf438f8638802f 0x234346886c811b 0x59444786570042) (w 0xf4363801705aa 0x23618885290cce 0x5c29481fb0421 0x5e3338255011a))) (q (q (w 0xd8410f81cd03b9 0x8fc0388d7d06c6 0x1ecc2bd803d0e3e 0xc72046c2d50076) (w 0x19842e4841509fe 0x5960e08288823b 0x199a0bbc17707fd 0x2a4200bc0170caa)) (q (w 0x195c1c741cd802a 0x84600a82d883bb 0xb54122807b0461 0x87e2c2808c80f7) (w 0x55c23285f51c05 0x97420488d308a2 0x22343ce8073119e 0x434288804704ce)))))) (q (q (q (q (q (w 0x77c0df8817005e 0x1fcc15b83770d6a 0xc6416b82cd0382 0x9c418381f5062a) (w 0x1c7c4d78775055a 0xf4212857d047e 0x235443b84010d02 0x215c46f801711b6)) (q (w 0xab4183402f802a 0xc542be804783ea 0x66449d410d802e 0x1a0408689411126) (w 0x2c4401e871f0802 0xec3d9857b0766 0x87c00b802f05aa 0x1e1c2bc402f805e))) (q (q (w 0x6dc20080170622 0x152c29f82fe821b 0xd94156837f105e 0x215c11f807106be) (w 0x1a520abc02f002a 0x236446783bd0e52 0x2f84168802111be 0x55c0db810d084a)) (q (w 0x202a10fc311005e 0x29040df83bd0e52 0x6f44b38169074e 0x8bc39882d10042) (w 0x6dc086842517c2 0x87c188802f02ae 0x8bc398821f0d22 0x18fc3f4402f82ae)))) (q (q (q (w 0x8bc3988e8f02d2 0xbc00a885710d6 0x1a1a0abc67b021b 0x4340ab8169037a) (w 0xbc11787310ec2 0x4361668376805f 0x7d410c8315043a 0xab413883070882)) (q (w 0x5c188823f00e2 0x235443b84010d02 0x16b20abc03d0e3e 0x8741f3821f9912) (w 0x7d410c832f1c76 0xdb415683070882 0x100411f807106e2 0x236c46a88770cd2))) (q (q (w 0x95401d8b3111b2 0x866188802f002e 0xc5413882b10219 0xf438f823f00e2) (w 0x8f41578986821b 0x4341b684028463 0x1a042a6823f00e2 0x7fc46a88770cd2)) (q (w 0x1c2c118803b1662 0x236c46c802f007a 0x11c038410d802e 0x1c7c20080171afa) (w 0x8640ab4047807a 0x11e023810d821a 0x8fc40081c71481 0x35f4023833703fe))))) (q (q (q (q (w 0xf438f822f0e62 0x19540178255021a 0x1d42ab402f805e 0x10ea023c03d1306) (w 0x80c27d81f305ae 0x77c35a8795031e 0x259c1b7837301ee 0xec598822f0e62)) (q (w 0x23444b819880eb 0x2c44117873118ea 0x1ecc16a857b0766 0x11c03a408d8076) (w 0x1f840e387f30c4a 0x21dc117873112ce 0x238400b88db11aa 0x215c00a8669005e))) (q (q (w 0x11e46c80170a9a 0x1d6017868b12cd 0x11e017868d008d 0x43600b802f0421) (w 0x8ac08686690119 0xbc01d87b3008e 0xbc346408d802e 0x18a2046c08d021b)) (q (w 0x8bc398804700f6 0x5c017803d0e3e 0x95400a4017811a 0x1d442b4047802e) (w 0x11e1178731008e 0xc641b782b10cd9 0x1cc44b38071062a 0x1d601e871f045e)))) (q (q (q (w 0xbe01780150d09 0x434023801704aa 0x540178856802f 0x3dc0c8402f821a) (w 0x5c32a802e808f 0xbe23f851c802f 0x16c20681771615 0x26c205407b8162)) (q (w 0x23600b88b506ca 0x26e41b80ed1169 0x23c207bc01701e6 0x393422f410d864a) (w 0x5de33180f682af 0x5c094826f0759 0x110c00a8255002a 0x29ba0c8c01707b6))) (q (q (w 0x7341b381030a46 0x21ac42b814310da 0x64432c8191002a 0x17142ee852e8287) (w 0x66622e845f07fa 0x2cac29a80df0305 0x60e156839681bf 0x37c1c481cd8c0a)) (q (w 0x1bc13384971b5e 0x8bc398839305be 0x66414380a90482 0x21942b283b31622) (w 0x540c8814310ce 0x304291810280df 0x215c037886d06ce 0x64432c801510d6)))))))) (q (q (q (q (q (q (q (w 0x25ea054c1eb00df 0xb7c2118ccd021a 0x2a404e807b08ba 0x1ee03780b10322) (w 0xccc20886650e89 0xffc2f5802b08ba 0x1bc05881910bda 0x2c403d815f00f6)) (q (w 0xd4c0c8865900de 0x1be0c886630322 0x1ee00a876109cd 0x20ba04ec1c90fd1) (w 0x215c037807b02d2 0x1ee00a822f0e62 0x1a32054c761151d 0x1ec07b835302ca))) (q (q (w 0x15341a940df80de 0x2a446d80f70332 0xecc58880150886 0x25ea054c06f01be) (w 0x2cac367836b0202 0x199415280770ac2 0x117c1a981bf076e 0x10945f0815f08ba)) (q (w 0x37e03d80f701be 0x1cc40b487610fcd 0x37c05081bd045e 0x286037807b0152) (w 0x2fc0de8c51183d 0x1ec05080f7025e 0x37e2a9832c8153 0x259c1af869b03e2)))) (q (q (q (w 0xd4c3b287831ac2 0x1ec09780bf1ca6 0x2a411787310142 0x2b4054815f01ee) (w 0x1ee0bb80a100f6 0x1ec2df808d04a9 0x23600b80f3106e 0x53c0468ebb0745)) (q (w 0x22d442a80f3106e 0x1ec32c806f002e 0x2861af85e6811b 0x2a622183af0975) (w 0x31c2081cced08b9 0xd94205810d8382 0x1bc00b88b5106e 0x1ec32c808d037a))) (q (q (w 0x5c10288b480df 0x23d411d863280f7 0x57478487c0811b 0x2361b5808d077a) (w 0xf2c2d481ab0721 0x31d4156835f10da 0x8bc3988071047e 0x5442b801710aa)) (q (w 0x540e387e90ec2 0x5407688568287 0x5600a8143105e 0x71432c80170135) (w 0x195c00a409b802a 0x20dc3e4881481db 0x196400b88b501e6 0x26c00a803d1306))))) (q (q (q (q (w 0x5c70080ed054a 0x254c4234015802a 0x254c41d40179006 0x5a43f3409b8fee) (w 0x5c122809b0a66 0xf4385822f0e62 0x70400a401780de 0x3b60de80148137)) (q (w 0x9f440b81691015 0x6f429a8665054a 0x1cc400a81bf01ee 0x540de8689045e) (w 0xacc1a041438d26 0x138c344414f81da 0x50c076852900de 0x560df801482bb))) (q (q (w 0x1c415682b50571 0x25e43f988d90a9a 0xe9a0bbc8d115fe 0x13942e6419180de) (w 0x5a4520880b107e 0x6441178731047e 0xe4c0bb8665054a 0x3b404d801502ba)) (q (w 0x3b4344814301ee 0x5634980f70cc6 0x17e43f3856b1011 0x102c15987f30ff6) (w 0x20c0d7415d8fc2 0x1fcc46988d911b6 0x7ec00b806f119e 0x199415280ed02ba)))) (q (q (q (w 0x3dc00a809b0a52 0x5e07b86630286 0x5c46f814f100d 0x167200ac09b002a) (w 0x1ea00bc42517c2 0x3dc1a980150cb2 0x94c26a800c802b 0x1be19d8014801b)) (q (w 0x16f431a80af03b5 0x96c01c841504c2 0x18d42948353002a 0x299a03dc015082a) (w 0x341c1ae833d0c86 0xb8400a4083802a 0x3b617180148137 0x5207bc2e50029))) (q (q (w 0xde400a414386f6 0x57612f8014829f 0x520b4c25b0029 0x60400a417787ee) (w 0x5fe0bf80148303 0x520b9c1730029 0x5e400a417d82fa 0x6461a8801482f3)) (q (w 0x520b7c16f0029 0x5d400a416782ce 0x5ae0b5801482eb 0x520d5c3550029) (w 0xd6c00a41af86b2 0x7ee1ab801483d7 0x52101c3810029 0x1bc127420586ba)))))) (q (q (q (q (q (w 0x86603782da8423 0x52115c2510029 0xba400a423184b2 0x8ee1a580148467) (w 0x26da120c34f0029 0x281c00a424580de 0x9463d68014849f 0x52129ca7b0029)) (q (w 0x310400a4259976e 0x97e502801484b7 0x52130c34d0029 0x62400a426795fa) (w 0x9c669d80148313 0x52139c33d0029 0x29ac00a4287867e 0xad61f98014854b))) (q (q (w 0x5215bc2ed0029 0x106400a407d80fa 0xb1e6fa80148573 0x5216acdc10029) (w 0x122400a42d987ea 0xb865ea801485b7 0x52171cdbb0029 0x115400a42e59d4e)) (q (w 0xbb622c801485d3 0x52183c4350029 0x2b1400a431d9aee 0xcbe2c18014864b) (w 0x5219dc4a10029 0x130c00a433d894e 0xd062798014867f 0x521a1c5090029)))) (q (q (q (w 0x116c00a434b9e36 0xd3e24e8014869b 0x521a8c7dd0029 0xbac00a43558a32) (w 0xd5e252801485d7 0x521acc6530029 0x22a400a435b8ab6 0xd862c7801486bb)) (q (w 0x521b1cabd0029 0xc8c00a43658b32 0xd9e37080148647 0x5216ec2dd0029) (w 0x4ec00a4371885a 0xdde2d080148277 0x521bcc5af0029 0x171c00a40bb8176))) (q (q (w 0xdfe54e801486f7 0x5213dc27b0029 0x10400a4347868e 0xe0630f80148083) (w 0x521c4cd470029 0x173c00a438f9a06 0xe4e26880148723 0x521d1c7790029)) (q (w 0x95c00a43a78cbe 0xeb65d1801484af 0x521a4c3490029 0x17c400a4197832e) (w 0xf2e61e8014875f 0x521edc5f30029 0x1bc30440398072 0xfd64b4801487e7))))) (q (q (q (q (w 0x52014c0290029 0x186c00a43f78c1a 0x37606e80148807 0x52206cd070029) (w 0x46c00a420d841a 0x18e03180148237 0x52208c4d90029 0xaec00a44198aaa)) (q (w 0x82e10580148577 0x5201ac0350029 0x3c1400a4095812a 0x10d65788014885b) (w 0x52220c6270029 0x169400a4451895e 0x5160378144802b 0x9aa02cc06f00b1))) (q (q (w 0x1bc33b426b80de 0x1be037807488ab 0x186203ac30b0281 0x44406880d30ae6) (w 0x116615c80748617 0x121c1a4445b881a 0xa20bbc41902ee 0xafc2f743498cca)) (q (w 0x232c396861288cb 0x7a41c644878ae6 0x364c60181328913 0xda41f4448b815e) (w 0x1194245800908fe 0x28bc49d436985a2 0xd7c186839087d3 0xe32186c1ab040a)))) (q (q (q (w 0x103407582670336 0x18f20cdc35b074e 0x81427b800f0a7a 0x99e15d83a7081a) (w 0xab403a84290735 0xa6c03b845e80eb 0x3fc69284e90916 0x4ca1adc6571386)) (q (w 0x151c2db811f087a 0x12040038dff0c0a 0x195c139864d14ce 0x2e413b411f84aa) (w 0x231445c8875077a 0x19bc27e876f10e2 0xc9a05cc03d1306 0xe4671f852b0412))) (q (q (w 0xf439d80a503f5 0x2bc39b85f68737 0x76405784588853 0x10f60c4840d040a) (w 0x230c45e8f391171 0x119656582b488b3 0x2f12136c26d030d 0x109427e87751456)) (q (w 0x9cc15a447f8042 0x1e3c5e5448188ca 0xd820b6c1f302da 0x14a423780530662) (w 0x5a456985e90176 0x2ee294848080a7 0x9ee01e873b04f5 0x14fc0578d9309d9))))))) (q (q (q (q (q (w 0xe52198c2030822 0xb240fd441199b2 0x5bc0b581e48903 0x40c23b845e82df) (w 0xd427744778aca 0xf6c0558450893b 0x2ac0dc44a1813e 0xcc0ab44a5825e)) (q (w 0xe41ff84510666 0x246a019c0350162 0x148c2ee88bb00da 0x21b212dc25b058e) (w 0xdfc1af80c101de 0x136c039811b0202 0x148c24f83c908be 0x10d41c488631e4e))) (q (q (w 0xb1e20c84ef090a 0xb1c206826306b1 0x2bc53284ee858f 0x2a5420c42c7858e) (w 0xaf4263437f82d2 0xe2400780b50a62 0x103422885d306ca 0x9cc1bf8083074e)) (q (w 0x20e163852909de 0x2d629a85630a3d 0xfe414d8299006d 0x127c2fd87810c06) (w 0x135c26684d30ac2 0x299c23e80b50456 0xe9c13981690c9a 0xde1638083000e)))) (q (q (q (w 0x5da017c531005d 0x10f42b782d10916 0x20e017805b00f6 0x2d61708463027d) (w 0xf6c01684f712dd 0x11441b0840d016a 0x8c40bb402d82d2 0x2d42548204816b)) (q (w 0x4fe01b802d0ade 0x4fc290805f08b5 0x2d40c4820503b2 0x2d601b802d0ade) (w 0x1453384a90735 0xdc041802d016a 0x2d629e8604806f 0x5a41b0840d09ee))) (q (q (w 0x303c1e4813c827f 0x13bc0bbc4990a26 0x131a0c4c037027e 0x123c27b84db1cda) (w 0xe6c07680eb1ab6 0x106424c84ef0496 0x12fa15ec2310456 0x136c43381010062)) (q (w 0x17741e7847300da 0xc0c34c813d0a86 0x92c1cd86410cb6 0xaf4003849909de) (w 0xdc09f8189007a 0x8b408340318472 0x1f3a0c4c6051c7e 0x46c301883301c2))))) (q (q (q (w 0x38fc0c485a30b76 0xc411581830c0a 0xc609f822f0e62 0x219c42d8f3910bd) (w 0xc406e40e190ca 0x8b607b82e48063 0x20dc4658375030d 0x15f4435424b81e6)) (q (w 0x1cc0fa8106857b 0xbe20faccd90ae2 0x14b469f88a10392 0x7d445e80f3106e) (w 0x84212803d0d8a 0x2720fac2bf05a2 0x217c2268673017a 0x2194435886710b6))) (w 0x123c15f89e103ea 0x8ac0b48037045a 0x27601882d10042 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,824257698526748718),(7,98967590600851),(8,657604719695413264),(10,139103993348235),(11,69521278336062065973321750),(12,517972787932028935),(13,58830448975883),(16,14362787926),(18,100066228879406),(20,117661637206151),(21,129204898291758),(22,1058466319291007022),(23,120410818691186),(24,74961887138122919161258030),(25,69521278340602504005500974),(26,14429708334),(27,74961887304769299782254638),(28,1035941725963640878),(29,420),(30,432),(31,20605366676720917908702815054700265506),(32,136901815599274),(33,4381495706021261461097490666356870),(34,129756265259153),(35,309516747887696143326615240738),(36,247603725516224686323537100806),(41,9335110973667933798446),(42,1288055334031802385),(43,12765664863547799822362),(44,465525387689586840804066620640471646650383),(45,14698537099),(48,14161666199),(49,1117006518450847790),(51,1121522765751066831),(52,7505070978810781671668024774901776),(53,139103993389225),(54,579425459663894030720105799722),(55,309519467896800624219152236578),(56,48),(58,54408192804773011042713626),(59,1035947225669755014),(60,177),(61,1058472370967797806),(62,129203757498414),(65,8486488676034577055790),(67,1288079526508879883),(70,56829527426905171605481103130450649110),(73,136904970019023),(74,8523359626942741372974),(75,1053970420540760265),(76,968361341395017863),(77,12282405043),(78,626472621765540549165212450862),(79,8671005642624014049326),(80,851206721006551054),(81,113811668475950),(82,2621629),(84,1139547610694729935),(85,87420772081710),(87,113809051148334),(88,113810124955694),(89,5829819724262903169071),(90,1035927981665894446),(91,7600707155339020124207),(92,2609500282236962852188696972244312690734129178),(93,71032878386531351086915630),(95,932332544376094855),(96,563016481593065532),(98,1135044011000275147),(99,136902687727662),(101,53337808894540999463727531069351870479),(102,463918595677175822),(110,1392794),(111,9335169528710701678707),(112,7342811701981568587523265040564254),(113,70730646945145091893354696),(115,8744806156107557191726),(118,12148170899),(119,2080555022),(120,139102919409818),(121,12215099446),(122,2454456319384417372527687511588895),(123,12148170866),(124,1747464832456163372),(125,70730241085224981237751855),(126,83566574952471),(127,139104932790479),(129,1135035764528767118),(131,96768164479022),(133,21475270707),(134,819742546980118575),(141,136349039394862),(142,1058472920723611763),(143,41376968022171375395787336077083361326),(144,2040035),(145,48384350765078),(146,9335169523211801641112),(147,86871686496284),(148,119309226369078),(153,14228750536),(154,767592344306827003031344824336),(155,990911779151962258),(157,6936800028314544947350),(158,16980353224),(159,1058472368484335662),(160,810742502202130478),(161,16980091061),(162,1441320109661904914),(164,7527100328527640297608),(167,12685058205),(169,9187433410794069803024),(170,1612416773058781222),(171,579425459663930110096941596806),(172,4612167953620597448730),(173,1139547060938547314),(174,15771984011),(175,9298276034515499081870),(177,1117001568769474638),(178,9335169523207908515887),(179,10671595675),(180,15771983918),(181,10537361555),(182,3991996743188942522148337431290417021144195082),(183,99516339675270),(184,309521583516948913875490848783),(185,14698127515),(186,10671579283),(187,76473708729648029239992435),(188,10671579275),(189,8670956120620299018355),(190,14698143899),(191,14698111123),(192,14698111115),(193,2621617),(195,21475328048),(196,623996741834759916736922894382),(197,126450682494992),(198,9298212941231439978587),(199,108816532174561988472799270),(200,12013887643),(201,6604650535400697315462),(202,1139539913173745779),(203,16980041901),(204,109416937296126223527534690),(205,41875448775754458075517667028899881006),(207,122113314147677672334286882),(209,4783654141924029219788486257582160076410568710),(210,1441251946786693174),(211,9003029042994028437618),(212,544983388365463574),(213,12617924778),(214,157232243359758),(215,12617859226),(216,10133889074),(217,139104932798669),(219,1892466),(230,2621672),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,1121496366464622615),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(243,8671005642625155178542),(245,103366039781530),(247,113810863169582),(248,1139531665427103925),(249,14351814606019314769930),(251,9297870661063897899023),(252,255045873156951779398740230154),(253,12617924762),(257,16980091037),(258,11946770586),(259,10847144912192706764806),(260,100616656707630),(261,846761401334513710),(262,8080637785668333068403),(263,100616522227758),(264,1342130966025822218),(265,127004801294382),(266,1933361),(267,856725236946700783730016108570),(268,1378131176279400466),(269,463901001343385614),(271,297137347420929252496962289698),(272,139104933028056),(274,8634062628074497925234),(275,7933045819780329840787),(276,833259400894464046),(277,11611234350),(279,413),(280,11476754478),(281,12282388627),(282,1666451723256750181),(283,517973337956999210),(285,12685041835),(287,60),(288,12684976283),(289,1139539364089143503),(290,86322065752154),(292,1053963823470993606),(293,1441290431437914160),(294,6288116491816483679071804720406550),(295,87421577379930),(296,8634008572234921304207),(297,12416622746),(298,2039922),(299,15772434605),(300,16443154602),(301,344407132292011896098099430616229722013722),(302,1139547059865182323),(303,120407194779790),(304,1139534965237260402),(305,189),(306,1053936882281431087),(307,8486322022507399241774),(309,262474420197709230964178378775),(310,175925082038315),(311,139104932790350),(312,12617859219),(313,819739803905843246),(314,264949393471234821048244518918),(315,91269196996654),(316,916177787546131378791088799762),(317,1925166),(318,1139531660124676121),(319,5111746641952959591896167779786782),(320,9187577554574280925337),(323,9335106441476708581423),(324,9335169523206901882927),(328,2028377149487147582856308617043978),(332,97318256042030),(333,97318255845422),(334,16711885004),(335,14564294809),(336,1139547057784463475),(337,9335174027361318961352),(338,103366375194771),(339,43433863667738),(340,30510028758989411291672900727860142936095195283470),(341,10402127886),(346,8670987648019867975726),(347,1098981673037348910),(348,95118091730990),(349,126456052424750),(350,136350045437982),(351,11879653422),(352,19109822904840388723010964683852341270),(357,7505070978810781734718419558088734),(359,11879456814),(360,1761394),(361,136349173612572),(362,12416622762),(364,846761402475528238),(365,100617327837352),(366,1058466322848481437),(367,139104865796301),(369,120410080772243),(370,139100369076378),(371,9298280538115126550735),(372,1022418831782789166),(373,100616723710066),(374,986385086827159598),(375,1139531666232410288),(376,819754100241612915),(379,47834259308566),(381,111611974123661),(382,7018293144695921463842028973703194),(383,120960507805872),(385,9335043393282626437235),(387,120960977100914),(389,916146359717950851494646571027),(390,120408470011950),(398,851272699154243614),(400,1049465718582886446),(401,100616723710103),(402,8154375214669480837276),(404,43432789852177),(405,120410953375858),(406,139104664527064),(407,986405975736017011),(408,1139524515715235886),(409,113812742332462),(410,36574249204354882658844697),(411,21475221521),(413,846777345595457582),(414,76473191860486407596326959),(415,57128497300358411217584175),(416,8670793958046955520046),(417,87421241876526),(418,1058470171138678830),(419,8670789457197181001843),(420,13893034119),(421,846777345595490438),(422,21476229166),(423,846769099258085422),(424,1135006074090520730),(425,1499250),(426,1053940179675463727),(427,8043591158639566766236),(428,846776797584769139),(429,626472923997162105800800550958),(430,129204562944139),(432,129204562903086),(433,120960977617055),(435,139104060088490),(436,4665513823933967567074886002032686),(437,846825948315481241548315213846),(440,1053945678844493871),(443,129758144512046),(444,129205234171950),(445,1053962723153567791),(446,963874235381686358),(448,129205234032779),(449,1787947744971800582),(450,1040453024655990986),(451,139104664068210),(453,517972787932479526),(455,120410617757855),(456,41875712484232013983230939627420565550),(457,824257149509353518),(458,16711598166),(459,2621488),(460,130307833176253),(461,1458330),(462,606657117106701645274896547980),(463,32987429421078),(464,26390359654414),(465,846764151456030862),(467,819748601005752435),(470,120409141166239),(471,8670866018390040985646),(472,792727003308638254),(473,416),(474,14497153181),(476,58830449360938),(477,7018293144695921571928420030791706),(479,5111781309109910651151394085429335),(481,12027664488512367419398),(482,1053962174136508623),(483,101716235460654),(485,139104597278877),(488,8560329705973458714759),(489,119857035821072),(492,347),(495,7600770207383070752783),(497,2332742054721878788405404268511246),(498,113652235457531251960594505),(500,9150639029324633497699),(502,916151799441142539984130727986),(505,16322417255883433553510406),(506,16980345005),(507,129202750808110),(509,74962403881174953736159346),(511,932332544376094766),(512,2072749),(513,139099831689262),(515,8634067138824709456076),(517,491568),(518,12148097178),(519,6789226075724130082862),(520,10552659106528328146958),(521,129207314784426),(523,11437499269896189689875),(524,94018043166766),(525,113809588019246),(526,1625818158386462726),(530,428),(531,4746653365566915461923491409870894),(532,113811265740846),(534,100617327558790),(535,409870999954382877),(536,13893156879),(540,130306021105862),(541,3691397142),(544,8671005642622873157678),(546,311),(547,7890714018136336801458600781561871),(548,98968060395688),(550,8486430102296889712670),(551,15705333875),(552,129202952192046),(553,827014676889565655717609332750),(554,282280554353289553171869614098),(555,63779392733266),(556,7342801794834034015669378200551466),(562,8670987648019868114990),(563,15503638614),(565,1135020366264647741),(566,5132029052161258891822529318060147),(567,15235178610),(570,995415378242396298),(571,886441239088976548157759250535),(572,12470404365078758055954),(573,321),(575,65894353195179196775915546),(576,12617728051),(577,206716307144792),(579,7505115550092952816780514607906870),(580,1135011021490299036),(582,1693419988130267224),(583,98967590625448),(584,50032745373715),(585,1053936882281472047),(587,100616723832878),(588,139104865591411),(589,206716307144808),(590,9150620988540462194734),(591,14832853192),(592,71032878224375924099268654),(593,14832697501),(594,824246153319079982),(598,2072811),(600,63779392602162),(602,1711436585663037500),(604,563016481593196636),(606,1049465170840576134),(608,9335115471219240435867),(610,29058629680),(611,116561924194473),(612,98967590600871),(613,7018337710537631101633530939990094),(615,8486322008206566809616),(623,1612415116274950179),(624,1040424983082360878),(625,1139539913509388494),(628,136903426408624),(629,15838683252),(631,1117019165787865203),(634,16712040649),(635,98968060436526),(636,1024029),(637,1823976541990764550),(638,2080587798),(643,50184320121860138040179832348880232454),(645,1841990940500246534),(646,3394610782210705539086),(647,1558296054712582170),(648,1751918947952836614),(649,14765711564),(650,92918263111726),(658,1103499570611110003),(659,57493857411620293063866376159171895322),(660,15436898419),(667,797231153564221487),(668,139103993290953),(669,26391433527334),(672,1053956123802296367),(676,232),(679,1139539364089102543),(680,1135028616763613340),(684,69519064483545852848431127),(686,47832447205401),(687,47832447180831),(691,194620672491619),(692,14942074387581001416719),(694,3547184),(695,15705358563),(697,8634112154473641828406),(701,203417369485362),(702,991280),(703,13892771975),(704,130304208887976),(708,50583642456090),(713,117657408553007),(715,3800425643785434095641),(717,8634058098081557733406),(719,14942272545964605792262),(724,16980467888),(725,15503532078),(729,3948067152569081397327),(730,139103993135292),(732,8486322025807008301102),(736,9298276019114752237646),(745,129207784546474),(746,463901001410535438),(747,10552596076484711604255),(751,8389001245),(753,68727597850712),(754,517972787999858726),(755,270242369075757070),(765,1135037413930541228),(766,9335169523759611019379),(768,16980467881),(771,9187523505329626611827),(775,16711491630),(779,16711753904),(784,7637668199130117226542),(785,3210102802481504575514),(791,76473708662084137412632691),(795,708171222421128775677394935839),(797,12322780866295170981919),(804,1135043461982658675),(805,15772000427),(806,579422134970316159343226077299),(807,8043712748132119044242),(808,856720400357830003531671060511),(814,7505070978810781986970028349177906),(821,166029410197518),(823,7600878292671192621082),(824,1139531664151781490),(825,529893348768790964247219265566),(826,12214255644),(828,385065),(830,57494912166266088324436146942078345242),(833,29058523153),(843,711648461556473879),(862,15089887040847405711394),(863,43433863667734),(865,1548336),(866,3514655),(868,711647911263723535),(883,1035945575932575944),(886,32947139636544433371283490),(888,3187043),(889,3186983),(891,3186987),(894,3318099),(899,123323642009937538569273382),(900,702640715096104976),(901,3547439),(903,3186995),(908,3449143),(911,3547447),(916,12618117929805699014681),(918,9150404784419448447030),(919,711649014735487006),(925,3547457),(926,1035908187906162790),(944,385041),(946,13893189767),(951,1288077325875011610),(954,3514715),(957,59485386955573298366970991795922845730),(960,138554170474717),(961,136355281420488),(962,11437445244293988343833),(965,2028471242300489109506482273075206),(972,1135037413930401981),(976,1139531664017686696),(985,3449203),(993,1135037413930401964),(1003,2332724719933924086383570313297926),(1032,684627416971264024),(1038,4612167953620597465117),(1049,9298276034515499057352),(1064,15235211379),(1073,139102919475354),(1079,129207784562893),(1086,927821796849270862),(1088,846820507706706249576388157522),(1098,14832738480),(1104,963870386419859479),(1107,9187527987488173162550),(1109,175930250043445),(1110,14315123789751940145186),(1117,517964540790104090),(1128,424),(1196,226507516207129),(1199,15838683224),(1202,113648177610738079072419930),(1203,2621500),(1212,3481959),(1214,1837534625711849512),(1217,3547423),(1219,11142297321521979711530),(1222,13892698183),(1233,139103993348298),(1234,963850593868234838),(1239,3514703),(1250,927828394320977935),(1251,3481903),(1253,968387732895359118),(1255,1135033560404377661),(1264,70730646931632093517971625),(1292,3416411),(1298,1139547606466412574),(1301,12765664862997775466522),(1302,1139505274328907806),(1309,8486484121853924925523),(1320,8633787858466026315806),(1322,1058466873409659027),(1330,118211392684167),(1331,8634062630277010899082),(1344,16711491729),(1352,9298275992726473170974),(1355,8053899350),(1356,7600878300365559554063),(1359,7651115062),(1364,13651153631026661179442),(1372,129756265259150),(1376,118211325395022),(1379,13208332681418425950255),(1381,129207784136843),(1383,129207784038539),(1385,139103993348266),(1394,139104597401820),(1396,1859767),(1407,3481963),(1408,139104060407989),(1413,657603620183785518),(1416,3416427),(1429,16980336856),(1430,1058466323049865370),(1432,3449191),(1433,129207314784410),(1434,13892804747),(1445,810742502202212376),(1451,1914056233065988110),(1457,1053941280395296874),(1471,8486186851289478258712),(1473,129207314800838),(1474,139104597270716),(1477,6715263390866586460175),(1488,21475860509),(1494,1441897),(1495,860209),(1506,8043744286519219970071),(1513,138554170466505),(1517,932332544376094859),(1520,3514711),(1538,981871590655615111),(1544,138554170474700),(1556,309521584070549423607439925273),(1558,1441901),(1570,9298140916629865332891),(1579,1396179110094872614),(1585,12765709898993713274909),(1590,109412029912708484048838735),(1597,15839338695),(1603,129207784661197),(1626,1639378441399312428),(1632,1035947225669820618),(1636,13651153627726985224245),(1640,129207784562827),(1641,127007486197961),(1642,13208413748962376736809),(1644,1288077325875011598),(1661,15235178663),(1664,14905419600110645796898),(1668,819754099772031030),(1692,13490266257),(1697,118211392708743),(1705,1135011021960085660),(1717,127007485845639),(1722,1058470171944542378),(1727,29922832695026112912244742),(1732,986404327542382734),(1736,963870386017198219),(1744,1049465171377447046),(1751,810742502202261534),(1788,108203104088588605979025455),(1791,16711549097),(1793,12765628834750780792858),(1802,129207314800782),(1805,9150404799260976144438),(1806,74959009283906837427200087),(1807,76171477274750967270998184),(1811,8634058125027981770890),(1821,13208386729564038815782),(1823,76171477274750966398550184),(1836,100949106358957323512569887),(1842,824246153319178382),(1843,9298122849998177460310),(1848,8043492070650799120522),(1850,7600770212331275804806),(1855,124806650757288),(1863,175929981001745),(1864,9150548930945954291766),(1878,927840490828922958),(1891,963870386016215063),(1893,12281905238),(1894,1035926881885814886),(1895,9150620988537844391975),(1898,1396163716931960863),(1902,824252750724522122),(1937,76170997623353713144184988),(1943,9150639029331210920134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568015 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33645e281510ce9 0x1b1401080ef035a 0x166c06640bd884a 0x1cc05e886510b6) (w 0x8471f818913c2 0xafc361834e83eb 0xb4404e81f5055a 0xc401b81690456)) (q (w 0x2bc532403181ba 0xa6c44a8832806f 0xf140af83c90ac2 0x10640bf81771e5e) (w 0xc40b484ef006e 0x1cc0c18188806f 0x1b141178731035a 0x1024024409d884a))) (q (q (w 0x33542f080d9059a 0x8dc22b86150772 0x21b4548885b14a2 0x219442a886b10ce) (w 0x97404e884f10c2 0x5fc20c801309de 0xc411582390296 0xec3d988d112f2)) (q (w 0x23120bbc169006e 0x12f40e6422d88b2 0x61424c80e9044e 0x3f40e2809d180a) (w 0x19f427e8021045a 0x1dd457f817701c2 0x109446887310d8a 0x8ac1188037045e)))) (q (q (q (w 0xc40a5823902d2 0x27613181aa806f 0x8bc39880370699 0x5fc1b48418806f) (w 0x31ea07ec1910456 0xa7c1ee82b7065a 0xb7c0e58c05030a 0x7d20bbc2d10662)) (q (w 0x3cbc0bb815f0536 0x90405182d101fa 0xe401b80310456 0x4da07ec27b0ade) (w 0xc341fd81a701d2 0xb4403a80f704b2 0x15bc07e82bb016a 0xdc018814b04f6))) (q (q (w 0x2d60e488a080eb 0x3a6010866f09fa 0x122207ec03705a1 0xde41d885b902d6) (w 0x92a09bc16903ce 0xa7c0e5417788f6 0x5cc2ed85170ac2 0x5a417682cf0826)) (q (w 0x8c013807c839b 0x1134394880c8047 0x22841cf885510d6 0x8c26281490ed6) (w 0x6ac1fb830906be 0xba423781db1cfe 0x104c15682bf039a 0x52c0c0817f05da))))) (q (q (q (q (w 0xaec0b480750062 0x8e01b82d10042 0x53c6028e750881 0x6ac16782bf1cfe) (w 0x1194029846f026e 0xc40b482bb0046 0x20ba011c075006e 0x3a2013c86d1742)) (q (w 0x13e441740538296 0x984177413790da 0x1cec01381830a6a 0x52c120803d01d2) (w 0x8c2b782d102e6 0x526018803700ea 0xc3417680f709ed 0xde01b80310292))) (q (q (w 0x19cc2b082df053d 0x1dd410b852310d6 0x217c42d8865084a 0x52c03a803701d2) (w 0x52607e80230062 0x5244368159024d 0x219c42d885f0ce6 0x3f4074886510d6)) (q (w 0x52c03a8023006e 0x9fc42d40238062 0x8e41a6403190ca 0x13c44408020806f) (w 0xd6c133407589ba 0x3f6011807b05ce 0x5a41b08ad30335 0x127a093c2bb0a52)))) (q (q (q (w 0x94c2b086070b6e 0x123c5f0807503f6 0xafc212846901d6 0x99c08f8a670c9a) (w 0xaec32b80fd024e 0x2caa03ac02304e6 0x162a033c2e700ce 0x25e452885df175e)) (q (w 0x28b4436882f089a 0x19c05c88d110ca 0xaec0e686570042 0x52c0b9817f0302) (w 0x14a4011866900ea 0x1d61af848080cf 0x72a05cc1b30539 0x31c2db81530502))) (q (q (w 0x15842a5813d0a86 0x9bc11080bd0102 0x8c51286570172 0x8a040c2bb00ce) (w 0x25c3c040c78cae 0x314660409781c6 0x20403380970ac2 0xd5a04bc0c70046)) (q (w 0x12ac33f8325060a 0x311407385610a8a 0x174c1bb8093027e 0x183c04b81690bb6) (w 0xaec03385290046 0x177c02c40938102 0x132c0fb863709be 0x180c1da82ad059e)))))) (q (q (q (q (q (w 0xaec2b085fb09ea 0x2f8436283b31432 0x13744688979084a 0x2f407481a1002e) (w 0x195c01080bb0062 0x24c01180670102 0x16611c81ae802f 0x5e011801704a9)) (q (w 0x2ac4084023893a 0x404087825f0686 0xb2405283ac80cf 0x1cec38f8067062e) (w 0x6fc0128225007a 0xb404180350042 0xb600b817d0046 0x19e05883af0665))) (q (q (w 0x1884040c0790851 0x5c01c803302ea 0x1b0c0d54039805a 0x2ac156807d19f6) (w 0xad40ba81db0762 0x5c0b4809f0942 0xb601c802d0046 0x82c1a780ab0a29)) (q (w 0x1f600b802304c6 0x1cf2041c1bf002d 0x24e4088e1d0b2e 0x21f204bc183020d) (w 0x69c34d40938126 0x1c41568189070e 0x2ac28a800901ee 0x8411f835f0126)))) (q (q (q (w 0x5d40bc856f006a 0x1f404180250576 0x5c0118039005a 0x5f403384648047) (w 0x5c04f8121027e 0x94c30340258046 0x106c1f882d9071a 0xd8c431849f0666)) (q (w 0xffc12a80610572 0x5c0de80b10066 0x3ac1cd402d8046 0xd41398a670c9a) (w 0x94016802304aa 0x1d40d84033802e 0x8b405581b9047e 0x2bfc1d382390832))) (q (q (w 0x94016803311a2 0x98c1d1402d802e 0x112427b8dfe8067 0x954016839b01da) (w 0x8fa016c0230576 0x204213403988d6 0x5c0be8179006a 0x632030c02d004a)) (q (w 0x19e45d8a2b080a 0x1f64908ba1107d 0x10943ba803900ce 0x96a01cc03d0e76) (w 0x2c2c28a8009006e 0x8401c8403036a 0x5d40bc81670296 0x5f4030803d0e76))))) (q (q (q (q (w 0xd40118025005a 0x5e0118255002e 0xc9a011c35f00b1 0x39c41ab8209078e) (w 0x5a40d582030286 0xb542a88042804b 0x6141ab856101b6 0x71414f81c91ce2)) (q (w 0xdf419a8b4a805b 0x52c0a78245063a 0x199401681ef0396 0x6ac1428025092e) (w 0xd14031842d0682 0x14a432c83770ba6 0x5c015807b06a6 0x14a4567402582d2))) (q (q (w 0x11441b082eb085a 0xb60b480170056 0x1cbc1ef82ad0741 0xac0bf818105da) (w 0x52c0128169002e 0x2ba42324037805a 0xb40128017006e 0xd24131833a804b)) (q (w 0x199400b402d802e 0x368414d8604806f 0xd24118803702ae 0x81201ccf2f002e) (w 0x196400b404385b6 0x18610781d480b3 0x1a6a021c1970085 0x180c263854301be)))) (q (q (q (w 0x26c27b823b05b6 0x5c1a984990736 0x94c19340638456 0xa6c14c82bf0282) (w 0x193407282330722 0x5c1a9803714ce 0x38fa01bc2310456 0x19e11582090532)) (q (w 0x24dc48d80f51219 0x180c2ee806d1116 0x624332811b0cba 0xb2404d84f70af6) (w 0x18c01b80e10736 0x234457f82390456 0x5c1a9803b0f66 0x387a016c025005a))) (q (q (w 0x6bc1af840b055a 0x9401684970086 0xb600b8659002e 0xf84479887f0fad) (w 0x4f402b850f0b12 0xde21287750a46 0x10e0d68073012d 0x10642928349080d)) (q (w 0x5c0bf8535170a 0x15e0168241004a 0xc3c323868f05fd 0x132420c860301b6) (w 0x8241078299063e 0x3840d68073012e 0x2344362873b15fe 0x15c01c8425007a))))))) (q (q (q (q (q (q (w 0x8e40a580250932 0xd4c12081910456 0x15e00b802d0cca 0x1cec21286c50085) (w 0x1cec0138043807a 0xb40a58173007a 0x5c012805700ce 0xe4021803080c7)) (q (w 0x199402b806700c6 0x52c00b802506a6 0xc604e8025805a 0x26c11984f70761) (w 0xb400b80250062 0x98c152402580b2 0x9400b84a50832 0x1e4083402d840a))) (q (q (w 0x5d403084190156 0x1884232403182f2 0x5d40bc817d0056 0xd41a484268057) (w 0xce201cc17902fa 0x4ec0df8229060a 0x10e09780ab081e 0xb404d800d0859)) (q (w 0x360128017094a 0xb600b80250062 0x10c12785271349 0x10943ba802d0726) (w 0x5d401580610072 0x14a4006814b02f2 0x9401a801706a6 0x13ea006c0170cb2)))) (q (q (q (w 0x2bc22f40178812 0x10e43cc402587ae 0xae30286030b2a 0xa6c22f85950205) (w 0x123c17281fb0056 0x8ac0b4800d0b56 0x123c012841901da 0xae115800d0b56)) (q (w 0x8c400686610c99 0x207441b402d82d2 0x231446588b9117a 0xca4404403190aa) (w 0x13aa01cc86d1206 0x22840e380390c56 0x16c41e84039838a 0x1064109813d0087))) (q (q (w 0x16ac24787a101da 0x5a4227822b001a 0x10fc3e140578736 0x8ec2518039033a) (w 0xefc10980430602 0xb420c86610042 0x113c2d5848f01da 0x15c1cd822b001a)) (q (w 0x9a01cc1690056 0xf421d873b0232 0x198401080390062 0x16ac24780ed005a) (w 0xac1cd82c900ae 0xae0b4822b001a 0xc84302402d840a 0x34016840d09ee))))) (q (q (q (q (w 0xae00681b70056 0x123c317866f026d 0x10c13b80210b56 0x10641098661004a) (w 0x52c006817302fe 0x113c01582410456 0x334c0f8402d82d2 0x8c424c84230486)) (q (w 0x8ac2d5848f0482 0xac0068169005a 0x9242ca87808063 0x72c0a3830e8073) (w 0xc401c85610c92 0x123c20c816b01b6 0x3405185ab004a 0xac0c882410456))) (q (q (w 0x14a012c02d02d2 0xac00680250cc2 0xc41ec82fc8063 0x52c00686610042) (w 0x9401681690056 0x1cec1a6800d036e 0xd9c73f4025807a 0x61a015cad30bd2)) (q (w 0x198c012402d86be 0x6040f24025801a 0x1954012403182fe 0x13840f14025801a) (w 0x5d40bc800d0456 0x8ac06e4039804a 0x25401c8035012a 0x6dc0128035001a)))) (q (q (q (w 0x156421d400d801a 0x9601d8719062a 0xd6077826b0359 0x8201cc2c903d5) (w 0xec38c86571daa 0x17a413185fc8087 0x3bc084818a80a7 0x7fc747857d051e)) (q (w 0x3411787311d9e 0xc5416b856880af 0x222c4938d0100b3 0xfc230887a80c3) (w 0xee41db857707fa 0x1842b2838b0bca 0x86c4c380730122 0x1c6462b88d1138e))) (q (q (w 0x15dc13a40618076 0xc2c08a82b10bca 0x1b1407785d5006a 0x1c6462b87b3084a) (w 0x1c2031c1cf0076 0x18e0318067851a 0x15a414b406180c2 0xb5c680811504ea)) (q (w 0xc542be821d0632 0x248c49d89371d9a 0x15c62b8061110e 0x23444e386810802) (w 0x15e006803b0e32 0x8dc2ee80a50bf9 0x15b2036c22f0e62 0x51430a40798516)))))) (q (q (q (q (q (w 0x9d4001862d0e22 0x3bc185801f0007 0x1ecc1178731051a 0x231412388730076) (w 0x1e42c685a70b22 0x25e42b9803d117e 0x1b42b688c311a2 0x15c46188c9118a)) (q (w 0xe202bc00d007a 0x1b418a835f0472 0x2154433823f03fe 0xec38c805710ca) (w 0x2d8a01cc00d00a6 0x8da029c8031502 0x1fc1568053185a 0x7fc031821b130e))) (q (q (w 0x2002029c8d1138e 0x3b3434180639502 0x14e01e840100a6 0x804215851101f1) (w 0x271c14b82370772 0xf0420e406d91a2 0x1b4145838b031e 0x33c00d82b1055e)) (q (w 0xa9c35f809100e2 0x4a42b988c504de 0x1a0402988731186 0x14e46889790cd2) (w 0x12b402984011459 0xe600680390cd2 0xc6404281f31159 0x24cc2be803518ae)))) (q (q (q (w 0x10943628949112e 0x14e0ff803b0e32 0x1094362866b0069 0xc5201ac8d1138e) (w 0x1c640ff896700ea 0x3411787310076 0x22b40f9831880eb 0x23dc43d8c570afa)) (q (w 0x214048803b0e32 0x11e1f5804680f7 0x259c10e85e30936 0x24ec49e8ecd0c56) (w 0x1efc03a88871246 0x95c01c822f0e62 0x11c24140758a52 0x1cc43df89670936))) (q (q (w 0x23242c3849a808f 0xa5c02782108103 0x86430a80810107 0xabc45686f70e1e) (w 0x3bc0d6856d019e 0xf445f88730b7e 0x8bc3df84250d8a 0xec3d988d1138e)) (q (w 0x11741fe84908103 0x5c4049ce15117a 0x22ac04080731532 0x2324396822f0e62) (w 0x22fc46188551196 0xe4006807510e6 0x8f414882c080eb 0xe2c66a803f048e))))) (q (q (q (q (w 0x225c49989430aca 0x7fc62b88d112f2 0x77a04ac03b0e32 0x37e427d8cd50aee) (w 0x454123823d0aca 0x19ac10d80350616 0x23444bc89c701de 0x1c640ff8c570f66)) (q (w 0x142c38340978076 0xc2c08a8223048e 0x1ecc07785d50436 0x25e40ff858d0076) (w 0x15dc24d409b91a2 0x8bc3df830b02e2 0x25c315803b0f66 0x25418c831503a2))) (q (q (w 0x2560ff803b0e32 0xedc039809102c5 0xfa44a08ac70136 0x23444bc80951126) (w 0x15f41588046812b 0x248c49d893d0c56 0x341178095110e 0x17840268048812f)) (q (w 0x86c11b83b90032 0x12600f83188033 0x315c16b801904ea 0x7fc66a8ac70c2a) (w 0x21ac433886d14a2 0x213c43088651522 0x1c644688979012e 0x66006803b0f66)))) (q (q (q (w 0x30425a84330f15 0x13606c83f305ea 0x134100801f0715 0x1b1407781ad0036) (w 0x1ecc30a87cd084a 0x23444bc83e50076 0x2a62026c22f0f7e 0x2314026807302be)) (q (w 0x232c2b988c90e5a 0x22fc4618855090e 0xec3d9801910e6 0x1d601c800d00ea) (w 0x1c640ff81dd0635 0xf0a04bc00d0076 0x2b1c2c683e71daa 0xbdc1ca409d83fe))) (q (q (w 0x340ff8042813f 0x109436284108087 0x18e03f80628147 0x340218ecd0146) (w 0x10e294807504ae 0xacc0c380230a75 0x2a043f4822f0e62 0x21940ff82571b5e)) (q (w 0x3429480750086 0xd42b2809a8047 0x10e46889c70cd6 0x274308898d013d) (w 0x74416b850b0e9a 0x23444bc81dd012e 0x22c039803b0e32 0x26e00680850122)))))))) (q (q (q (q (q (q (q (w 0xe2c1f3816d0631 0x23dc43d85651bf2 0x244042809b11fa 0x25e433481ff0086) (w 0x3401d871911a2 0x19a466c8a968137 0x27e04d84250d8a 0x180c14285810081)) (q (w 0x18c4008ecd0586 0x3404d809f00fe 0x88c11e821e8083 0x11da04fc5d50436) (w 0x219c051c8d112f2 0xe52052c07310ca 0x27c052c0a5089a 0x37e456383e71992))) (q (q (w 0x2194433886d14a2 0x1ecc020884f10c2 0x8c468803b12f2 0x1d43348039001a) (w 0x95c45385488047 0x18c408586148083 0x1cc445f826903f2 0x2ae01d87b3045e)) (q (w 0x34246ff82ad0ad9 0x88c285897c815f 0x179414a801f07ce 0x2ac05740b18716) (w 0x6b4185801b0162 0x232c439866901de 0x271c21286c5007a 0x230c01d87b311a2)))) (q (q (q (w 0x2a62055c8c50ae6 0x2ac057c07308ee 0x23444bc8041118a 0x1d401188c310aa) (w 0x8e294800d0072 0x14ea01cc2390819 0x2d5c468404183fe 0xc4c2cf827880eb)) (q (w 0x3bc66c81ad0222 0x1b1437e81fd051e 0x2ae01d87b3084a 0x2142b481f3082d) (w 0x271c38c80ab052e 0x1bc42b388d10076 0x340388d01115a 0x221c2df802305e6))) (q (q (w 0x8c01c88651246 0xb2401681ea8073 0x1cc40208239012e 0x10c2016c00d045e) (w 0x2b1a055c60502aa 0x25c1db82d71afe 0x22c01182f30862 0xd415782b1010a)) (q (w 0xb446889790b7e 0x93204bc00d0072 0x22b42b481f305ae 0x25c43d88f71a02) (w 0x1c6401182f3005a 0xd404280910076 0xb600685bf0072 0x240204bc111082d))))) (q (q (q (q (w 0x16441db843100f6 0xac415780971afe 0x244042802d00e2 0x8c17980350116) (w 0x23444bc81ff0b7e 0x3401c803b0e32 0x180c2e8845c805b 0xc540a7848080f7)) (q (w 0x7fc011802d004e 0xec38c822f0e62 0x102016c00d0072 0x2b4c2d48239055a) (w 0x14a40068039005a 0x13a41d582dc805b 0x195c06680208073 0x20dc64380391172))) (q (q (w 0x167c0a68051117a 0x14a4006820103f2 0x20c46188bf10e6 0x16fc07781ad019e) (w 0x23444e384250d8a 0xa3c0554039801a 0xabc37b80391532 0x5dc1568d01115a)) (q (w 0x22fc439802305e6 0x230c468897910aa 0x15a201cc00d005a 0x34040398a990126) (w 0xe439681770102 0x21cc01182f31196 0xb44618855117e 0x2ae454c4039801a)))) (q (q (q (w 0xab414985b500e6 0x2b4c2f485a90472 0x23444e380390286 0x8c294800d005a) (w 0x5340e18844805b 0x6b408481f3104a 0x221c21286c501de 0xe414780588073)) (q (w 0x1d8468088ad1002 0x1c6401182f300e2 0x248c443800d0076 0x9b4108403990ca) (w 0x1bfc3a6809d0aca 0x22c04883830a16 0x12c0e781ff012e 0x219c052838a8097))) (q (q (w 0x1cc402085d50096 0x1c644688979045e 0x3401c81ff0076 0x1632025c02d0032) (w 0xac41578d7f175a 0x25c021808b010a 0x1c64468897905e6 0x10e15681ff0076)) (q (w 0x294415882af0ef5 0x12c021884f10c2 0x8c17980190cd2 0x7fc01688d112f2) (w 0xc5200cc00d0072 0x10411c81eb0592 0x50c0ff803b0e32 0xb5c00f82748087)))))) (q (q (q (q (q (w 0xe2c18a8319007e 0x184427886110ce 0x6434080430562 0x8c179803903fe) (w 0x34016803b0e32 0x8f418581f88033 0x1d414a80ef048e 0xec3d988d1138e)) (q (w 0x23444bc80ae8073 0xabc0fc4043918a 0x21cc17986690162 0x1cb4026404b917e) (w 0x6c02588c9090e 0x3bc0d680390616 0x1b1417988cb0086 0x1ecc46889c7084a))) (q (q (w 0x230c45f88730076 0x10e462857310aa 0xedc2e580790715 0x2a6422e845f07fa) (w 0xf4179803900e6 0x230c45f88d115fe 0xe6462857310aa 0x13ec0fc801f0b21)) (q (w 0x3bc0d6830b0036 0x23444bc84250d8a 0x1642025c03b0f66 0x12c147828d007e) (w 0x1a0401c82af1a02 0x21542b988c50086 0x6443988bf1186 0x3401688d112f2)))) (q (q (q (w 0xaac00cc02305e6 0xb651d86228047 0x273c2b480cb033d 0x1cf40b780c9108a) (w 0xedc01680211a86 0x200470a845f1232 0xbcc011807300fe 0x221c2948acb0b7e)) (q (w 0xa9c47d893d1246 0x8e00c814b001a 0x8bc016c62b008d 0x87415580631276) (w 0x248c49e80231d9a 0x342948257110e 0x5c440340238032 0xe603f87eb0ffa))) (q (q (w 0x15d40b881c91055 0x117c1db8ac703a6 0x1cc0ee80530072 0x23444bc85bf006a) (w 0x3427e81110212 0x21ec0b88ac08073 0x8401c890311ee 0xd427e81190222)) (q (w 0x52c00682a70046 0x144a011c5bf0032 0x143c01080358a46 0x35d41fe885f1456) (w 0x21bc00c814b0bb6 0x1cc03d40398a52 0x8e4020821b055a 0xe6432800d0072))))) (q (q (q (q (w 0x176c20f8173004d 0x2b2c10d82390ba6 0x8bc39885290032 0x219421287750072) (w 0xc62013c023001a 0x10643281ff0d2e 0x340418a82d709f5 0x1040108657057a)) (q (w 0x9c3648089011e 0x1c6462b803910b6 0x7fc212803b0eea 0x8c427886110ca) (w 0xd423f4023801a 0x117445e83fd0a1e 0x21bc0d680731c2a 0x109445c86c50eea))) (q (q (w 0x340118855054e 0x8e00c814b0a52 0x117c013c07300e9 0x12ac156813318f6) (w 0x16a428b843708ea 0x8e4120869d0d32 0x2b4c2f480151346 0x640118529001a)) (q (w 0x268c12084c0802b 0x8e2718ad30bd2 0x248c49e8171152d 0x1dbc0d6800d110e) (w 0xd60a584250d8a 0xc2c01a809b0129 0xec3d9814b09fa 0xd600c800d002a)))) (q (q (q (w 0x335430a82d704e9 0x332410d809f0c56 0xe2c1f3803b0f66 0x23444bc8df903fe) (w 0x218442787190092 0xe60ff838b0076 0x172c14686570579 0x216c226844b0042)) (q (w 0x2bfc01c807308be 0xedc468886d14a2 0x21940ff88670716 0xd60068015006a) (w 0x18201cc03f0715 0x4240c581ff0d02 0x260c0a584fd00aa 0xe201fc00d007a))) (q (q (w 0x13ea020c1ff00ce 0xc5418c82d7003e 0x315c02082951a02 0x91c01e871f0e16) (w 0x1060ff838b0072 0x2194427886110ce 0x6401a8681007e 0xc201ac015001a)) (q (w 0x50c211862f079a 0x2cd416f845f08ba 0x22e409480ff00ae 0x52c0d68073054e) (w 0x3401e89830032 0xfe01a8855002a 0x1cc46280a31185 0xa9c0d688b9007e))))))) (q (q (q (q (q (q (w 0xf44c1803510aa 0x3400c80150296 0x260c3b78466802b 0xa3c18c4019807a) (w 0x640d08397006b 0x8bc01e87310e3e 0x119a00cc015001a 0x5400c80ef0232)) (q (w 0xfe33080b48033 0x10045168e8f0fd2 0x64006822f0e62 0xb241b84043802a) (w 0x8fc1af80430876 0x1fc2021c00d0802 0x540778761007e 0xfe006804310aa))) (q (q (w 0x5401f854f1531 0xfe00680430252 0xf4038871f0069 0xfe256803e806b) (w 0xb2021c6bf0019 0x218442782bd0562 0xa5a023c86b045e 0x1954023404984ea)) (q (w 0x3bc01a800c808f 0x11c43640358232 0x542c2800d0032 0x1d843f84019807e) (w 0x1afc3308ec70392 0x215400a800d1172 0x7245c540478032 0x54423888150a1a)))) (q (q (q (w 0x20dc45e85231852 0x3cc08e85611192 0x84465800d0caa 0x1942025c1290cc2) (w 0x1dd45e98561093e 0x1984010804b084a 0x4a442a88cb008e 0x5600a803f0032)) (q (w 0x199400a40198cc6 0x11e32c8014807f 0x115a025c36d12cd 0xa2c058404d809a) (w 0x33c2b2801b00da 0x14601e870b0cd6 0x22b437982070091 0x1bcc28340498562))) (q (q (w 0xac468088ad09f6 0x170c30a40538cd6 0x7410c863b052e 0x22b4024870f003e) (w 0x15e10882968093 0x14c37b8001003a 0x615780cf115a 0x1ecc21289af0091)) (q (w 0xf4385866b0076 0x354554401d8122 0x13f4077817101ae 0x12c2024c03b0f66) (w 0x33202cc0d101a6 0x24ec4d18ecb07fa 0x3404885291292 0x180416d81fa80c3))))) (q (q (q (q (w 0x8e415685e706be 0x3456980230b52 0x44c0d1406384ae 0xa9c21280f5022e) (w 0x199448983bd0d7e 0x18c49e8933112e 0x34294809100c2 0xb6c17240618b7e)) (q (w 0x271405040639d5a 0x18c0f482c50bfa 0x17a42d48239055a 0x1844818ad30046) (w 0x14a4023801504ae 0x142011c00d0032 0x250449d856d055e 0xf404882a70d7e))) (q (q (w 0x218c29a846c80a3 0x2112030c49904ba 0x1d842178801038e 0x141422b40639232) (w 0x2434482856507c6 0x3d41e9896480cf 0x19ac11787bf00ce 0xf4385800d0122)) (q (w 0x2434636890480cf 0x45c00b891a80f3 0x32d403c80f51cb2 0x18b468086bd0f52) (w 0x15b415782b100ce 0x2c4421289af0ec2 0x1c2c048866b0766 0x1afc15380cf007a)))) (q (q (q (w 0x19942298235001a 0x10944d7806100c6 0x52c048803b0f66 0x5e0068051054e) (w 0xa2c1c583c10005 0xabc158801b00da 0x24cc4a1856d0aca 0x33c0288017127a)) (q (w 0x24435f82a70cd6 0xf4385873b0622 0xe006803b0f66 0x7c30a862d04e9) (w 0xa2c102838b0592 0xabc158806d0472 0x15b40a580cf0036 0x1b1401e80ef035a))) (q (q (w 0x159401d87b3084a 0xa341478038802f 0x240447e801700e2 0xc47d88f710f6) (w 0x6400680150046 0x22ac0004003808e 0x1cec491893b0ada 0xaa2000c70b0cd6)) (q (w 0x3b2c00bc0cf077a 0x3404885bf0a06 0x247c21782d2803f 0x26bc3b08807003e) (w 0x4385866b084a 0x16fc04886bf054e 0x7e0068311007a 0xe9424a86ed0971)))))) (q (q (q (q (q (w 0x1c3c10c8aa908f2 0xac468088ad0dfa 0x1c2c335856d055e 0x241a011c73b1156) (w 0xc4400b80230cca 0xec3d98425135e 0xf438580910cd6 0x5e35f82a7019e)) (q (w 0x22b40fc86f700ad 0x1c2c335856d055e 0x162c1e083f28073 0xe42bb85750af6) (w 0x7c4558017010e 0xa9c33580cf0002 0x1b1418880910d7e 0xf4385873b084a))) (q (q (w 0x3401d87b31662 0x161c24640018b7e 0x8645548615096e 0x13c3878023052e) (w 0x15b401c88ad02c2 0x1c2c21286c5035a 0xec3d9822f0f7e 0x16401e873b1156)) (q (w 0x1640b880178092 0x21ec48085c10092 0x16fc00088fb11ee 0x6340800d0622) (w 0x2c40fc836f047d 0xfa42b6801b055e 0x19ac49789411276 0x33c01e870b0122)))) (q (q (q (w 0x15b200fc6bf054e 0xf44918937003a 0x7635f82a7019e 0x19ac00b85650099) (w 0x5e315803d0e16 0x38ec00d820107e5 0x15dc2ba89270af6 0x18ac455801d002e)) (q (w 0xa9c33580cf003e 0x1c2c39d80910d7e 0xec3d98b31007a 0x12402c81708037) (w 0x24042e08017003b 0x6c47d88f710f6 0x6400186810002 0x54188800d008e))) (q (q (w 0x21744ac880c8003 0xacc3f486650392 0x3400a822f00e2 0x6000804710d6) (w 0x3402d842d06a9 0x244c733801c8007 0x14c038401b9222 0x44c08b8171035a)) (q (w 0x1c2c21286c50092 0x7601e873b1156 0x7440e983ed10fd 0x25640e4882c803f) (w 0x3a011c9131012 0xb8c19f86e71a72 0x11740eb80b302fe 0x3420a85d71aea))))) (q (q (q (q (w 0x3e668802904ae 0x17a414480450f05 0x5c400b4039801a 0x201c63182d2809b) (w 0x252448f876108e2 0x3c3ba80391222 0x14a433284250d8a 0x5400080470032)) (q (w 0x6c00b404f801a 0x13400e40179216 0x18ac0248059002e 0x13c00f87610046) (w 0x199400782350072 0x8bc2948311001a 0xec3d984250d8a 0x5400080470032))) (q (q (w 0xc9c0e48338801f 0x7540f081010022 0x5fc01884fd00aa 0x16c001842d0296) (w 0x5e21286c5001a 0x1504138864f035d 0xa0c60883990a96 0x18142ff83a90ac2)) (q (w 0x3cbc6d083dd00ee 0x3c01f8029002e 0x400a800d0032 0x177c436400f808e) (w 0x1fa4144882f0566 0x256440681c9038a 0x1964435866510ba 0x54007800d045e)))) (q (q (q (w 0xc0bf872e802f 0x2cd4059401b80b6 0x150440682050392 0x2a440cc819712b2) (w 0xb24309865910d6 0x6c42f82cb08e2 0x2c44332885d0052 0x8bc01d83b30f66)) (q (w 0x219c00c886514a2 0x54000800f002e 0x75c1d34001801a 0x3405b8192801f) (w 0xe8c11c8026802b 0x7b41324017835e 0x661aa83a705e2 0x2dc007812d0371))) (q (q (w 0x6e0008347001a 0x76006801506a9 0x7e0eb81d903d5 0x3e0008347001d) (w 0x1984011c2b3099d 0xf403a870b052e 0x4c404c81b900e6 0x1c1d38239001a)) (q (w 0x8c14b40278002 0x2ba4271402380ea 0x5e36180168063 0x124c5ed80651395) (w 0xd7c15081af04ca 0x1b0a01cc65712ce 0x34008801f0566 0xfe1598068803f))))))))) (q (q (q (q (q (q (q (w 0x209c412880f0081 0xcbc32640419042 0x1741d3404786f6 0x70400d40498032) (w 0x2da00dc6650002 0x13e6c4804d8382 0x5a028c1c10001 0x5410285d1042a)) (q (w 0x3c027838f00a2 0x400d817b001a 0x13602681b8802b 0x5421682051dba) (w 0x4006801b02f6 0x6e29484e2802b 0xd1c02880b70065 0xce000800d001e))) (q (q (w 0x13e21681d70409 0x17c029c3230371 0xe046a982850bb2 0xc4027815d06ba) (w 0x2dc0dc40558002 0x14402a800b0256 0x400680150066 0x59200ac001037a)) (q (w 0xce000800d0cae 0x10341028f2306b1 0x15411c802280ab 0x3401e870b0066) (w 0x1cc33085290382 0x8e000812d0372 0x2a400081650019 0x94c6d086068067)))) (q (q (q (w 0xe141a884ef1706 0x105452a80eb041a 0x15e0078001165a 0x20243f5802d100d) (w 0x195400b87610562 0x1b9a016c22f0b0a 0xab410a86170ba2 0x14a402a801709de)) (q (w 0xec3d98235005a 0x704006803300ae 0x5400780230002 0x3342007c001037a) (w 0x5941a8401790a2 0x13c0de812b067e 0x196400b842d0696 0x40068015001e))) (q (q (w 0x8b419b8134801f 0x1cec38f8b110cc2 0x404078803d0766 0xe9c0dc823900ca) (w 0x419e81c10092 0x202200ac00d001e 0x5e3b0823f0e12 0x6f400a800d00a2)) (q (w 0x1240dc40158002 0x3c00080150272 0x14400e4015801a 0x3c00080150016) (w 0x14a00ec04f002b 0x8e0cb804701f6 0xb24016c03f0815 0x1740d7820506be))))) (q (q (q (q (w 0x164c04681010372 0x2f843d986630046 0x3432c84250076 0x5a011c0010382) (w 0x7040118033837a 0x3c00a8665003a 0x13200ec00d0002 0x5400e800b0256)) (q (w 0xe200ac001001a 0x57a00ec03d0e76 0x7c053801d0cae 0x704007800d0cc2) (w 0x7a011c001002a 0x704011813917b6 0x5a011c001002a 0x3c00681bd003a))) (q (q (w 0x7600080150382 0x1d843f8855d0fc9 0xa1c16480210382 0x3c000800d0016) (w 0x32005c01d0046 0x2c00081c10066 0x4044c6836a8017 0xc00f8bdb014e)) (q (w 0x19642c9842517c2 0x540e0800b0cca 0xe006800f0002 0x2c00182511cc9) (w 0xe000800f002a 0x2ccc151400b804e 0x5c27185390bd2 0x14a40e0800d037a)))) (q (q (q (w 0x2fa007c0010caa 0xc00780158afe 0x1400680190002 0x22007c003000e) (w 0x6542778b0100d6 0x192c007800b0bd2 0x5c0018007074e 0x40e0800d037a)) (q (w 0x260018001002a 0x62005c1c10065 0x1c002800d0012 0x149457240098006) (w 0x5c01888630a6a 0x2fc0e080070cca 0xc004812f037a 0xb2003c00d0002))) (q (q (w 0xb2433181af06be 0x1ecc0cb828704ca 0x11c2c9800b0076 0x2fc0dc80070cca) (w 0x140e08009025e 0xe000800d0006 0xe00181bf0001 0x75c0f2838d0355)) (q (w 0x59c0bc81d903c6 0x16000800302ea 0x3400b86550035 0x4001816702fa) (w 0x9042ec400780a2 0x65420f8b010bfa 0x5f40bc84990bd2 0x1e00380010006)))))) (q (q (q (q (q (w 0x1c004c167002d 0x4001800d00a2 0xcdc0878134800f 0x195c01083bb0082) (w 0x1cec02886810caa 0x10943ba803d0e3e 0x52c000817d000e 0x3400b800d0006)) (q (w 0x4001816700a2 0x148c181400f8cb2 0xd7c701840106e2 0x8fc40187f70ff6) (w 0x52c21287750ec2 0x34003817d02ea 0x1e000800300a2 0x34008c7610021))) (q (q (w 0x4001817502f2 0x1fec01b827c802b 0x8d40a587e5100e 0xc0be803b0f66) (w 0x19942c987610002 0x3400380150026 0x1440048051001e 0x6fc0008003001a)) (q (w 0x195c05440078002 0x40068165000e 0x5d40bc80108013 0x110c05c826e801f) (w 0x6d47134011800e 0xc0be81790932 0x2400880070002 0x1cec515807c8013)))) (q (q (q (w 0x84212803d0eea 0x3c3b2865707fa 0x240e0814b001a 0x4001816702fa) (w 0x13ba001c659000e 0x35ac22f83d50052 0x240008005015a 0x954000c0070006)) (q (w 0x1600083528007 0x6da003c00105a1 0x3cc0d240098002 0xabc037400f9196) (w 0x22e2009c0710023 0x8445080430abe 0xc6200ac00d000e 0x940ff8455020a))) (q (q (w 0x1c7c157800910ca 0xf433c8071047e 0x2184427800d0002 0xd4c00a8855101a) (w 0xcac43140158002 0x7fc037401982fa 0x203c416882506e6 0x14da00dc23f1042)) (q (w 0x100401586030382 0x400685e902b6 0x6f40ff89ce803b 0xf411f871f0632) (w 0x7400d800d021e 0x340db80070042 0x7e00180150002 0x3a011c5e912bd))))) (q (q (q (q (w 0x2a7c70d802308f6 0x4001801f1192 0x364402f825e801f 0x158428083a90842) (w 0xbc00c853501e2 0x5a00cc00102fa 0xc0de80190382 0x5e006800f002a)) (q (w 0x10ec18a810f16fd 0x3420083710592 0x22b200cc03d0e3e 0x3342d98523088e) (w 0x230c202827d0096 0x20544648837117a 0x21cc45f88b9118a 0x1dd41af81bd0032))) (q (q (w 0x1094038823f0e62 0x3c0038021045e 0x40db8017001a 0x340058003002a) (w 0x72a002c005002a 0x15843c180450a96 0x17a400380a9024a 0xf2a005c0050012)) (q (w 0x80c0b98671073a 0x117c06181cb05f6 0xfd417f830707de 0x98429a8cc10a02) (w 0xb7c2b780071656 0x2400280010016 0x6a4464400f8006 0x6a44354015902a)))) (q (q (q (w 0xedc00a8035101a 0x24001800f1e5e 0x2c00380211142 0x16000800506a6) (w 0x13f409180d702e1 0x232474888cb01de 0x228401a8873117e 0x1400680070042)) (q (w 0x2e00083530006 0x218442780110af9 0x7fc42a8001001a 0x2154432886b10da) (w 0x3400180090016 0x16002800106a6 0x12005c4450f09 0x62007c003003a))) (q (q (w 0xb44010823f06be 0x24007800106a6 0x3c0868070801f 0x41a98005001a) (w 0x3b3c0098948801f 0x4006892f1126 0x48c06c84548023 0x13942ae8923110e)) (q (w 0x4006800b021e 0xac400380210036 0x4411f8071055e 0x3c00083530006) (w 0x20da004c009001a 0x8fc3f883750376 0x3c00488cb0ec2 0x140008353001a))))))) (q (w 0x2634187f0800b 0x1fa415980030579 0x8401a80088007 0x724003803d001a) (w 0x340e48003000a 0x60008353000a 0x81bf0009 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h28 h31 h32 h55 h59 h61 h80 h95 h96 h97 h104 h112 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3912,(R u1 Z8 1),(R u1 Z8 1)⟩,Z936,Z1855,(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨Z309,Z3996,Z309,Z309⟩,(R u82 Z1114 82),Z2097,Z3177⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,(R u82 Z1322 82),Z2273,Z3524⟩,⟨Z664,Z1536,(R u98 (R u82 Z2586 82) 98),Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3932,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),(R Z1901 u97 97),(R u123 Z2952 123)⟩,⟨⟨Z335,Z4022,Z335,Z335⟩,(R Z1176 u95 95),(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨⟨Z543,Z4132,Z543,Z543⟩,Z1381,(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z735,(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119),Z3809⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3953,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1032,(R Z1955 u104 104),Z3001⟩,⟨⟨(R Z377 u16 16),Z4043,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u120 Z1218 120),(R Z2191 u59 59),Z3333⟩,⟨⟨Z567,Z4160,Z567,Z567⟩,Z1464,Z2365,Z3633⟩,⟨(R u112 (R u80 Z812 80) 112),Z1765,Z2707,Z3859⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3973,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1070,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,Z2227,Z3462⟩,⟨Z633,(R u32 Z1501 32),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3716⟩,⟨(R u82 Z901 82),Z1799,Z2762,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,Z1868,Z2912⟩,⟨⟨Z316,Z4006,Z316,Z316⟩,Z1129,(R Z2112 u97 97),(R Z3199 u61 61)⟩,⟨⟨Z518,Z4117,Z518,Z518⟩,(R u82 Z1331 82),Z2294,Z3540⟩,⟨Z670,(R Z1549 u96 96),Z2604,Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3937,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z998 82),(R u34 Z1910 34),Z2965⟩,⟨⟨Z342,Z4027,Z342,Z342⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z547,Z4144,Z547,Z547⟩,Z1423,Z2337,Z3595⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1735 98),Z2657,Z3817⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3958,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1043,Z1963,Z3012⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,Z1235,(R Z2196 u59 59),Z3341⟩,⟨⟨Z615,Z4167,Z615,Z615⟩,(R (R Z1473 u31 31) u61 61),(R u112 Z2370 112),Z3641⟩,⟨(R u112 (R u80 Z821 80) 112),Z1777,(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z261,Z3978,Z261,Z261⟩,Z1076,Z2064,Z3071⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,Z2243,Z3467⟩,⟨Z648,Z1507,Z2512,Z3722⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R u120 Z2781 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3921,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,Z1881,Z2932⟩,⟨⟨Z320,Z4012,Z320,Z320⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3221⟩,⟨⟨Z524,Z4122,Z524,Z524⟩,Z1341,(R Z2302 u61 61),Z3559⟩,⟨(R Z695 u16 16),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3941,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1008 82),(R u34 Z1918 34),Z2972⟩,⟨⟨Z346,Z4032,Z346,Z346⟩,(R u32 Z1187 32),Z2166,Z3319⟩,⟨⟨Z556,Z4150,Z556,Z556⟩,Z1440,(R u112 Z2356 112),Z3614⟩,⟨(R Z750 u31 31),(R u98 Z1740 98),(R u120 Z2679 120),Z3835⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3962,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,(R Z1982 u55 55),Z3017⟩,⟨⟨(R u1 Z420 1),Z4054,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1245,Z2205,Z3417⟩,⟨Z622,Z1490,Z2380,Z3682⟩,⟨(R u18 (R u1 Z838 1) 18),Z1782,Z2736,Z3875⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3982,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1087 18),Z2076,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z460,Z4101,Z460,Z460⟩,Z1285,(R u112 Z2255 112),Z3493⟩,⟨Z653,(R u32 Z1514 32),(R Z2538 u97 97),Z3737⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z2788,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,Z1894,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,Z1156,(R u34 Z2126 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z531,Z4127,Z531,Z531⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨(R u80 Z701 80),(R u32 (R (R Z1632 u16 16) u28 28) 32),Z2630,Z3803⟩⟩,⟨⟨⟨Z146,Z3945,Z146,Z146⟩,Z1023,(R u98 Z1937 98),Z2991⟩,⟨⟨Z356,Z4038,Z356,Z356⟩,(R Z1205 u56 56),Z2175,Z3325⟩,⟨⟨Z562,Z4155,Z562,Z562⟩,(R Z1446 u96 96),Z2361,Z3618⟩,⟨(R (R Z776 u95 95) u111 111),Z1751,(R u120 Z2691 120),Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3967,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1063,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z426 1),Z4059,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1254,(R u123 Z2216 123),Z3452⟩,⟨Z628,(R (R Z1497 u95 95) u125 125),(R u63 Z2399 63),Z3688⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1794 u97 97),(R (R Z2750 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨Z304,Z3986,Z304,Z304⟩,(R u82 Z1103 82),Z2086,(R u123 Z3100 123)⟩,⟨⟨Z488,Z4107,Z488,Z488⟩,(R u18 Z1305 18),(R u112 Z2262 112),Z3505⟩,⟨Z658,Z1532,(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨Z924,(R u98 Z1841 98),Z2799,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3913,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z937,Z1860,(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128)⟩,⟨⟨Z310,Z3997,Z310,Z310⟩,(R u82 Z1115 82),Z2102,Z3194⟩,⟨⟨Z513,Z4113,Z513,Z513⟩,(R u82 Z1323 82),Z2276,Z3528⟩,⟨Z665,Z1545,(R u98 (R u82 Z2587 82) 98),Z3784⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3933,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z983 18),(R Z1903 u97 97),(R u123 Z2953 123)⟩,⟨⟨Z336,Z4023,Z336,Z336⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),(R u63 Z3235 63)⟩,⟨⟨Z544,Z4141,Z544,Z544⟩,(R u123 Z1383 123),Z2329,Z3591⟩,⟨Z737,(R u34 Z1719 34),Z2647,Z3810⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3954,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,Z1958,Z3003⟩,⟨⟨(R u80 Z387 80),Z4044,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u120 Z1224 120),(R Z2193 u59 59),Z3335⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4161,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R (R Z1469 u31 31) u61 61),(R u112 Z2367 112),Z3635⟩,⟨(R u80 Z814 80),Z1768,Z2719,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3974,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1071,Z2015,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4079,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1267,Z2231,Z3463⟩,⟨Z634,(R u32 Z1502 32),Z2488,Z3718⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),Z2773,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3918,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,Z1872,Z2920⟩,⟨⟨Z317,Z4007,Z317,Z317⟩,Z1130,(R Z2114 u97 97),(R Z3200 u61 61)⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3543⟩,⟨Z671,(R Z1550 u96 96),(R (R Z2615 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z999 82),(R u34 Z1911 34),Z2966⟩,⟨⟨Z343,Z4028,Z343,Z343⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z550,Z4147,Z550,Z550⟩,Z1428,Z2338,Z3596⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1736 98),(R Z2670 u56 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3959,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1044,Z1971,Z3013⟩,⟨⟨(R u1 Z408 1),Z4049,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1236,Z2198,Z3372⟩,⟨Z618,Z1478,(R u112 Z2371 112),Z3644⟩,⟨(R (R u80 Z824 80) u96 96),Z1778,(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3979,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1077 18),Z2065,Z3085⟩,⟨⟨(R u65 Z452 65),Z4093,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,(R u112 Z2250 112),Z3488⟩,⟨Z650,Z1510,Z2513,Z3724⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),(R u120 Z2782 120),Z3898⟩⟩⟩,⟨⟨⟨⟨Z88,Z3922,Z88,Z88⟩,Z962,Z1886,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z323,Z4013,Z323,Z323⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z3222⟩,⟨⟨Z525,Z4123,Z525,Z525⟩,Z1355,Z2307,Z3560⟩,⟨(R Z697 u16 16),(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),Z2624,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3942,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),(R u34 Z1922 34),Z2977⟩,⟨⟨Z347,Z4033,Z347,Z347⟩,(R u32 Z1190 32),Z2170,Z3321⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,(R Z1441 u96 96),(R u112 Z2357 112),Z3615⟩,⟨(R u80 Z751 80),(R u98 Z1742 98),(R u120 Z2680 120),Z3837⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3963,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1052,(R Z1983 u55 55),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4055,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1247,(R u123 Z2210 123),Z3434⟩,⟨Z624,(R Z1494 u95 95),(R u63 Z2394 63),Z3683⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,Z2745,Z3876⟩⟩,⟨⟨⟨Z300,Z3983,Z300,Z300⟩,(R u18 Z1089 18),Z2077,(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z471,Z4103,Z471,Z471⟩,Z1288,(R u112 Z2256 112),Z3495⟩,⟨Z654,(R u32 Z1515 32),(R Z2539 u97 97),Z3738⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R u120 Z2793 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3928,(R u1 Z101 1),(R u1 Z101 1)⟩,Z969,Z1898,(R u123 Z2940 123)⟩,⟨⟨Z332,Z4017,Z332,Z332⟩,Z1158,(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z539,Z4128,Z539,Z539⟩,(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3577⟩,⟨(R u80 Z713 80),(R u34 (R u1 Z1663 1) 34),(R u123 Z2634 123),Z3805⟩⟩,⟨⟨⟨Z158,Z3949,Z158,Z158⟩,Z1025,(R u98 Z1938 98),Z2992⟩,⟨⟨Z360,Z4039,Z360,Z360⟩,(R u120 Z1212 120),Z2177,Z3327⟩,⟨⟨Z563,Z4156,Z563,Z563⟩,Z1447,Z2362,Z3619⟩,⟨(R u80 Z805 80),Z1752,(R u120 Z2692 120),Z3849⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3969,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,(R (R Z2006 u104 104) u111 111),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,(R Z2218 u111 111),Z3456⟩,⟨Z630,(R Z1498 u125 125),(R u63 Z2401 63),Z3690⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1795 u97 97),(R (R Z2752 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨Z305,Z3993,Z305,Z305⟩,(R u82 Z1107 82),Z2089,(R u123 Z3105 123)⟩,⟨⟨(R Z506 u66 66),Z4108,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u18 Z1306 18),(R u112 Z2266 112),Z3515⟩,⟨Z659,Z1533,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨Z926,(R Z1850 u104 104),Z2804,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,Z940,Z1866,(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128)⟩,⟨⟨Z314,Z3998,Z314,Z314⟩,(R u82 Z1120 82),Z2103,Z3195⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,(R u82 Z1325 82),Z2283,Z3536⟩,⟨Z666,Z1546,Z2594,Z3786⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z995 u28 28),Z1905,(R u123 Z2954 123)⟩,⟨⟨Z340,Z4024,Z340,Z340⟩,(R Z1178 u119 119),(R u98 Z2154 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z545,Z4142,Z545,Z545⟩,(R u123 Z1387 123),Z2335,Z3593⟩,⟨Z739,(R u34 Z1723 34),Z2655,Z3813⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3955,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,Z1960,Z3004⟩,⟨⟨(R u80 Z393 80),Z4045,(R u80 Z393 80),(R u80 Z393 80)⟩,(R u120 Z1227 120),(R Z2194 u59 59),Z3337⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4165,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R (R Z1470 u31 31) u61 61),(R u112 Z2368 112),Z3637⟩,⟨(R u112 (R u80 Z816 80) 112),Z1769,(R (R Z2721 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3975,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1072,Z2018,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4081,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1268,Z2233,Z3464⟩,⟨Z643,(R u32 Z1503 32),Z2499,Z3719⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R Z2776 u56 56),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3919,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,Z1877,Z2921⟩,⟨⟨Z318,Z4008,Z318,Z318⟩,Z1132,(R Z2115 u97 97),(R Z3201 u61 61)⟩,⟨⟨Z520,Z4119,Z520,Z520⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3546⟩,⟨Z678,(R Z1552 u96 96),(R (R Z2616 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3939,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),(R u34 Z1916 34),Z2969⟩,⟨⟨Z344,Z4029,Z344,Z344⟩,Z1182,(R u98 Z2161 98),Z3317⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,Z1430,Z2339,Z3602⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1737 98),(R Z2673 u56 56),Z3830⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3960,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1046,Z1976,Z3015⟩,⟨⟨(R u1 Z411 1),Z4051,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1239,(R u123 Z2199 123),Z3385⟩,⟨Z620,Z1479,Z2374,Z3651⟩,⟨(R u18 (R u1 Z833 1) 18),Z1779,Z2732,Z3873⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3980,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1081 18),Z2070,Z3088⟩,⟨⟨Z455,Z4097,Z455,Z455⟩,Z1280,Z2253,Z3489⟩,⟨Z651,(R u32 Z1512 32),Z2525,Z3733⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),(R u120 Z2783 120),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3923,(R u1 Z89 1),(R u1 Z89 1)⟩,Z964,Z1892,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z329,Z4014,Z329,Z329⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),Z3223⟩,⟨⟨Z529,Z4125,Z529,Z529⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2309,Z3572⟩,⟨(R u80 Z699 80),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u123 Z2628 123),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),(R u34 Z1924 34),Z2978⟩,⟨⟨Z348,Z4034,Z348,Z348⟩,(R u32 Z1196 32),Z2171,Z3323⟩,⟨⟨Z560,Z4152,Z560,Z560⟩,(R Z1443 u96 96),(R u112 Z2358 112),Z3616⟩,⟨(R u80 Z752 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2683,Z3840⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3964,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1053,(R Z1984 u55 55),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u1 Z423 1),Z4057,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1248,Z2211,Z3439⟩,⟨Z626,(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3684⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,(R (R Z2747 u119 119) u125 125),Z3879⟩⟩,⟨⟨⟨Z302,Z3984,Z302,Z302⟩,(R u18 Z1095 18),Z2080,(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,(R u18 Z1293 18),Z2258,Z3496⟩,⟨Z656,(R u32 Z1516 32),(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨Z917,(R u98 Z1839 98),(R u120 Z2794 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3929,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R Z1899 u97 97),(R u123 Z2941 123)⟩,⟨⟨Z333,Z4018,Z333,Z333⟩,Z1161,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,(R u123 Z1371 123),(R (R Z2325 u111 111) u125 125),Z3578⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R u123 Z2635 123),Z3806⟩⟩,⟨⟨⟨Z159,Z3950,Z159,Z159⟩,Z1027,(R u98 Z1948 98),Z2997⟩,⟨⟨Z363,Z4040,Z363,Z363⟩,Z1214,Z2181,Z3328⟩,⟨⟨Z564,Z4157,Z564,Z564⟩,Z1452,Z2363,Z3620⟩,⟨(R u112 (R u80 Z807 80) 112),Z1763,Z2697,Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3970,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1259,Z2223,Z3458⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),(R u63 Z2402 63),Z3704⟩,⟨(R u18 Z890 18),(R Z1796 u97 97),Z2753,Z3883⟩⟩,⟨⟨⟨Z307,Z3994,Z307,Z307⟩,(R u82 Z1109 82),Z2091,Z3111⟩,⟨⟨(R Z507 u66 66),Z4109,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1316 82),(R u112 Z2267 112),Z3517⟩,⟨Z660,Z1534,(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨Z934,Z1852,(R u120 Z2898 120),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,Z1867,(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨Z315,Z4005,Z315,Z315⟩,(R u82 Z1121 82),Z2109,(R Z3198 u61 61)⟩,⟨⟨Z517,Z4116,Z517,Z517⟩,(R u82 Z1329 82),Z2289,Z3538⟩,⟨Z669,(R Z1547 u96 96),Z2598,Z3787⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z997 82),(R u34 Z1906 34),(R Z2963 u125 125)⟩,⟨⟨Z341,Z4026,Z341,Z341⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),(R u63 Z3265 63)⟩,⟨⟨Z546,Z4143,Z546,Z546⟩,(R Z1388 u95 95),Z2336,Z3594⟩,⟨Z742,(R u34 (R Z1729 u2 2) 34),Z2656,Z3816⟩⟩,⟨⟨⟨Z194,Z3956,Z194,Z194⟩,Z1039,Z1962,Z3010⟩,⟨⟨(R Z402 u104 104),Z4047,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1229 u96 96),(R Z2195 u59 59),Z3339⟩,⟨⟨(R u80 Z610 80),Z4166,(R u80 Z610 80),(R u80 Z610 80)⟩,(R (R Z1471 u31 31) u61 61),(R u112 Z2369 112),Z3639⟩,⟨(R u112 (R u80 Z818 80) 112),Z1770,(R (R Z2722 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨Z249,Z3976,Z249,Z249⟩,Z1074,(R (R Z2032 u48 48) u56 56),(R u123 Z3068 123)⟩,⟨⟨(R u65 Z449 65),Z4083,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1271,Z2239,Z3465⟩,⟨Z647,(R u32 Z1504 32),Z2511,Z3721⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R Z2779 u56 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,Z1880,Z2922⟩,⟨⟨Z319,Z4011,Z319,Z319⟩,Z1135,(R Z2116 u97 97),Z3220⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,Z1337,(R Z2300 u61 61),Z3553⟩,⟨(R Z694 u16 16),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3940,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1007 82),(R u34 Z1917 34),Z2971⟩,⟨⟨Z345,Z4031,Z345,Z345⟩,(R u32 Z1184 32),(R u98 Z2163 98),Z3318⟩,⟨⟨Z555,Z4149,Z555,Z555⟩,Z1436,Z2349,Z3613⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1739 98),(R u120 Z2678 120),Z3833⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3961,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1048,(R Z1979 u55 55),Z3016⟩,⟨⟨(R u1 Z417 1),Z4053,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1242,(R u123 Z2204 123),Z3395⟩,⟨Z621,Z1481,Z2375,Z3665⟩,⟨(R u18 (R u1 Z836 1) 18),Z1781,Z2733,Z3874⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3981,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),Z2074,(R Z3092 u59 59)⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,Z1282,(R u112 Z2254 112),Z3491⟩,⟨Z652,(R u32 Z1513 32),(R Z2537 u97 97),Z3735⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2787,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,Z1893,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z330,Z4015,Z330,Z330⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z530,Z4126,Z530,Z530⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2311,Z3574⟩,⟨(R u80 Z700 80),(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),(R u123 Z2629 123),Z3801⟩⟩,⟨⟨⟨Z139,Z3944,Z139,Z139⟩,Z1021,(R u98 Z1936 98),Z2990⟩,⟨⟨Z349,Z4036,Z349,Z349⟩,(R u32 Z1199 32),Z2174,Z3324⟩,⟨⟨Z561,Z4153,Z561,Z561⟩,(R Z1445 u96 96),(R u112 Z2359 112),Z3617⟩,⟨(R u80 Z755 80),Z1746,(R u120 Z2690 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3965,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1058,Z1997,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z424 1),Z4058,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1251,(R u123 Z2212 123),Z3445⟩,⟨Z627,(R (R Z1496 u95 95) u125 125),(R u63 Z2398 63),Z3686⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,(R (R Z2748 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨Z303,Z3985,Z303,Z303⟩,Z1100,Z2083,(R u123 Z3099 123)⟩,⟨⟨(R Z483 u2 2),Z4106,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1296 18),(R u112 Z2261 112),Z3498⟩,⟨Z657,Z1525,(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨Z922,(R u98 Z1840 98),(R u120 Z2795 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),(R Z1900 u97 97),(R u123 Z2942 123)⟩,⟨⟨Z334,Z4020,Z334,Z334⟩,Z1167,(R u98 Z2148 98),(R Z3228 u125 125)⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,(R u123 Z1376 123),(R (R Z2326 u111 111) u125 125),Z3579⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),(R u123 Z2640 123),Z3808⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,Z1031,(R u98 Z1950 98),Z2998⟩,⟨⟨(R Z374 u16 16),Z4042,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u120 Z1215 120),Z2183,Z3331⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,Z1453,Z2364,Z3632⟩,⟨(R u112 (R u80 Z810 80) 112),Z1764,Z2700,Z3858⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3971,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1260,Z2226,Z3460⟩,⟨Z632,Z1500,(R u112 (R u80 Z2474 80) 112),Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1798 u97 97),Z2761,Z3884⟩⟩,⟨⟨⟨Z308,Z3995,Z308,Z308⟩,(R u82 Z1113 82),Z2096,(R Z3123 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4111,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1319 82),(R u112 Z2268 112),Z3521⟩,⟨Z663,Z1535,(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨Z935,Z1854,(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
