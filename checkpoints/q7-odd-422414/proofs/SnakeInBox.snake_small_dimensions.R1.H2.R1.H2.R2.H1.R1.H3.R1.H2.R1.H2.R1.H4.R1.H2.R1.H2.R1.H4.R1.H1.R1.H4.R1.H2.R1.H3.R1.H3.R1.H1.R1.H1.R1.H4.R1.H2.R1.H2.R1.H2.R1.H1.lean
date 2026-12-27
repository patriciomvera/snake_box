import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2398072 : Store4 := (node (node (node (node (node (lf 155655) (lf 7852171315) (lf 990912328639266970) (lf 3293515)) (node (lf 13892706439) (lf 614467) (lf 127558852591782) (lf 3473791)) (node (lf 10537361547) (lf 129207314768011) (lf 132506990543024) (lf 16107462768)) (node (lf 6912663591) (lf 102158438020455122562727954) (lf 139104597409980) (lf 16643981413))) (node (node (lf 13355786375) (lf 1396146674501828630) (lf 139103053766813) (lf 3375457)) (node (lf 3422740499) (lf 56630687948871) (lf 136905372803273) (lf 138548129792016)) (node (lf 8117414157133615939724) (lf 13758980237) (lf 134156727763122) (lf 16241279030)) (node (lf 15637881001) (lf 6241853525) (lf 3383707) (lf 136355683172466))) (node (node (lf 2885902347) (lf 136901614182553) (lf 1585318752055656528) (lf 3359083)) (node (lf 117108525703317) (lf 1035945575865442438) (lf 129758144315562) (lf 138548666662936)) (node (lf 2214797329) (lf 114912858300615) (lf 139104933028053) (lf 15369617486)) (node (lf 11879686315) (lf 12617996333166656798742) (lf 3457325) (lf 11879686315))) (node (node (lf 95118293049483) (lf 8389107765) (lf 893029) (lf 3309941)) (node (lf 14429642887) (lf 50033081294923) (lf 139104396091597) (lf 442403)) (node (lf 1859747) (lf 114912858316945) (lf 136905641238713) (lf 14630559834)) (node (lf 132503030833297) (lf 5973286937) (lf 3350935) (lf 132503030833297)))) (node (node (node (lf 1335431) (lf 12416622771) (lf 6241869901) (lf 3490127)) (node (lf 79724190736521) (lf 696393) (lf 62129454243881) (lf 85771570872336)) (node (lf 14698111123) (lf 1053962173263995018) (lf 64329148555315) (lf 16644333688)) (node (lf 92370185240710) (lf 133605361361107) (lf 1139544861982818492) (lf 128658296356966))) (node (node (lf 13355901063) (lf 3825655861) (lf 995415378645057692) (lf 3539297)) (node (lf 5570453523) (lf 118211393167559) (lf 8855486620552901755048) (lf 10200989720)) (node (lf 1319063) (lf 15906611405) (lf 66528306159701) (lf 14362001475)) (node (lf 7181017131) (lf 16443416787) (lf 3293455) (lf 7181017131))) (node (node (lf 13624254603) (lf 4094058523) (lf 1859683) (lf 3244397)) (node (lf 1237015) (lf 5973352521) (lf 62129722712141) (lf 10469531676)) (node (lf 10805813401) (lf 114363102445710) (lf 9298276040563618513076) (lf 133054732320846)) (node (lf 12685025453) (lf 14430126230) (lf 3457327) (lf 12685025453))) (node (node (lf 918828892453707914) (lf 8389107757) (lf 1941733) (lf 3424633)) (node (lf 101715094462613) (lf 58829979607051) (lf 9298226494919463764140) (lf 14362001443)) (node (lf 1482915) (lf 132505178579089) (lf 136905574121656) (lf 131956025983066)) (node (lf 1466419) (lf 51133398278171) (lf 3473729) (lf 1466419)))) (node (node (node (lf 89070240874630) (lf 12685090997) (lf 8389369941) (lf 3408215)) (node (lf 6493974569610265067656) (lf 1876169) (lf 108807456308923179341512744) (lf 117657408552976)) (node (lf 103914386186389) (lf 6241755211) (lf 1666395641519816754) (lf 13825065014)) (node (lf 11879653543) (lf 120410953375891) (lf 3195139) (lf 138553901154406))) (node (node (lf 92919001391241) (lf 66524279136297) (lf 778327) (lf 3342691)) (node (lf 10403111059) (lf 118210990497927) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 1237135) (lf 1695823) (lf 112434676543674628493180980) (lf 15704342595)) (node (lf 128654404575394) (lf 16443416725) (lf 3293463) (lf 128654404575394))) (node (node (lf 11476885643) (lf 172627352502298) (lf 106994141370980030466244642) (lf 3408241)) (node (lf 10256632912558071889926) (lf 14027399367) (lf 110016824868412175078228012) (lf 10469810204)) (node (lf 1335331) (lf 5436465225) (lf 2039929) (lf 14362124374)) (node (lf 15906349229) (lf 5973401685) (lf 3408183) (lf 15906349229))) (node (node (lf 5301723143) (lf 103915929829532) (lf 1612345848116297798) (lf 3375485)) (node (lf 828750302635278484) (lf 120410416455883) (lf 202317723697256) (lf 1876003)) (node (lf 1482925) (lf 1080978823225868432) (lf 1711436585663037532) (lf 15435874405)) (node (lf 7717969971) (lf 12765570287955625000986) (lf 3178821) (lf 7717969971)))) (node (node (node (lf 2617368583) (lf 16443220149) (lf 139103053766869) (lf 3391835)) (node (lf 7674638256168252850312) (lf 125358554317000) (lf 132506789404873) (lf 128652524994576)) (node (lf 121508719730837) (lf 7315628109) (lf 134706483716275) (lf 1876022)) (node (lf 12416589993) (lf 1089988771796639890) (lf 3449251) (lf 138554169589866))) (node (node (lf 1138699) (lf 3825541145) (lf 6376054863) (lf 3539303)) (node (lf 14161240211) (lf 127008023044231) (lf 130307900334283) (lf 128653061865496)) (node (lf 2214830105) (lf 12322848423588720623686) (lf 136905641320629) (lf 16912449603)) (node (lf 3020251149) (lf 48934106587159) (lf 3260709) (lf 3020251149))) (node (node (lf 1155085) (lf 499765) (lf 1089999767986790562) (lf 3391859)) (node (lf 10268893319) (lf 14027399305) (lf 132507057873069) (lf 131951865233436)) (node (lf 811043) (lf 7583965261) (lf 1693419988130267224) (lf 131955757547606)) (node (lf 20267221030) (lf 66526426882073) (lf 3359035) (lf 20267221030))) (node (node (lf 9731956871) (lf 175925887434784) (lf 128108608643271) (lf 3359103)) (node (lf 6107144219) (lf 120410282221707) (lf 132507057856689) (lf 15436374118)) (node (lf 1368103) (lf 50033618214931) (lf 139104664527069) (lf 16107044965)) (node (lf 133052988022946) (lf 120410684874907) (lf 3211591) (lf 133052988022946))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094107701) (lf 120410617757850) (lf 3342667)) (node (lf 927820697673220230) (lf 680003) (lf 127008761233574) (lf 3506559)) (node (lf 14698127515) (lf 1053962173398221003) (lf 132506722107568) (lf 16241279011)) (node (lf 6912532487) (lf 120410953392339) (lf 139104597278908) (lf 16644874360))) (node (node (lf 10134610055) (lf 1396146674501730326) (lf 139103053717661) (lf 3408225)) (node (lf 5570224147) (lf 47834057990151) (lf 136905372803241) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 133605831098546) (lf 16643981366)) (node (lf 15637749897) (lf 7852466261) (lf 3293449) (lf 138554706460786))) (node (node (lf 5033385995) (lf 101716906541208) (lf 1585318752055656480) (lf 3391851)) (node (lf 117110136348821) (lf 1646665) (lf 129207784521898) (lf 10469269532)) (node (lf 2214797329) (lf 113813078204559) (lf 139104933028021) (lf 126457662455886)) (node (lf 12684992683) (lf 12617996332616565440534) (lf 3359023) (lf 12684992683))) (node (node (lf 95118293082253) (lf 8389107741) (lf 958565) (lf 3342709)) (node (lf 963853893275631750) (lf 58829174317131) (lf 139104396091565) (lf 1335350)) (node (lf 10773348927599370633250) (lf 132505178595529) (lf 16712106216) (lf 15369715802)) (node (lf 132503030800529) (lf 8120901657) (lf 3375425) (lf 132503030800529)))) (node (node (node (lf 1204363) (lf 12685058227) (lf 8389369947) (lf 3162451)) (node (lf 114908697059469) (lf 11953940565911115726914) (lf 66527500754985) (lf 10939924496)) (node (lf 14698111115) (lf 1053962173398212746) (lf 64329148424243) (lf 16912449571)) (node (lf 1384489) (lf 120410819158163) (lf 3129438) (lf 131956831289446))) (node (node (lf 13356032135) (lf 3825655849) (lf 1135028616763703452) (lf 3162467)) (node (lf 10403094675) (lf 127007486189767) (lf 9150634525732254580904) (lf 10201096216)) (node (lf 1319055) (lf 14832738445) (lf 68727597867093) (lf 14630469699)) (node (lf 352267) (lf 14295916693) (lf 3375377) (lf 352267))) (node (node (lf 10403045515) (lf 4093992987) (lf 63229100089443) (lf 3342701)) (node (lf 47832447000599) (lf 7047094345) (lf 62129722712109) (lf 113260167282716)) (node (lf 10805813393) (lf 113813011087502) (lf 9150688575524852891828) (lf 136353267253326)) (node (lf 11879686285) (lf 118211594469526) (lf 3506479) (lf 11879686285))) (node (node (lf 1171471) (lf 8389107741) (lf 2007269) (lf 3449251)) (node (lf 101715094462601) (lf 99739700883462732043010058) (lf 9298240007367613317292) (lf 14362632278)) (node (lf 1417385) (lf 132505178546321) (lf 16712007864) (lf 133055537627226)) (node (lf 3691421747) (lf 51133398212635) (lf 3506497) (lf 3691421747)))) (node (node (node (lf 1105927) (lf 12416622741) (lf 8389369933) (lf 3424599)) (node (lf 7674566190327676371080) (lf 1745101) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 121506572230805) (lf 7315497035) (lf 1666395641519685682) (lf 14362001462)) (node (lf 12416524455) (lf 133605092909203) (lf 3293443) (lf 131957099724906))) (node (node (lf 110511187435657) (lf 66524279136281) (lf 778319) (lf 3359079)) (node (lf 12013723795) (lf 127008023109831) (lf 1630362445917470762) (lf 10201374744)) (node (lf 87971266216078) (lf 44535523139655) (lf 112434676557187076642734132) (lf 16107044931)) (node (lf 128654337392778) (lf 1098999269653364884) (lf 3178789) (lf 128654337392778))) (node (node (lf 13624369291) (lf 172627352436762) (lf 133606435250403) (lf 3457393)) (node (lf 10256777027746147745798) (lf 15638012103) (lf 110016824881924623227781164) (lf 15369207836)) (node (lf 319523) (lf 62127843434569) (lf 66528306077753) (lf 15369683030)) (node (lf 15906218125) (lf 5973401673) (lf 3424567) (lf 15906218125))) (node (node (lf 9961593089371192508422) (lf 138551150149804) (lf 1612345848116297766) (lf 3391869)) (node (lf 828750302635278472) (lf 129206509478091) (lf 202317723697232) (lf 1335397)) (node (lf 1876141) (lf 1728595) (lf 1711436585663037500) (lf 15436914790)) (node (lf 7717937171) (lf 12765570287955624935450) (lf 3227973) (lf 7717937171)))) (node (node (node (lf 4764852231) (lf 16443154581) (lf 121510733455517) (lf 3490139)) (node (lf 7674638256168252833928) (lf 1630279) (lf 132506789404841) (lf 131951059927056)) (node (lf 6936696433977169445004) (lf 14027432139) (lf 134706483585203) (lf 15435874358)) (node (lf 11879653513) (lf 1089990970819895442) (lf 3482023) (lf 133057014022256))) (node (node (lf 1812062219) (lf 8120639529) (lf 6241853473) (lf 3211625)) (node (lf 14161436819) (lf 963883583378350214) (lf 129758144512202) (lf 131951596797976)) (node (lf 2214830097) (lf 12322848423588720623630) (lf 139104664576213) (lf 117661569302606)) (node (lf 7315234859) (lf 47834326425623) (lf 3309861) (lf 7315234859))) (node (node (lf 86321394720907) (lf 499757) (lf 1876069) (lf 3424627)) (node (lf 14429659287) (lf 15638012041) (lf 139104127639757) (lf 133051376877596)) (node (lf 1368227) (lf 7583965257) (lf 1693419988130267192) (lf 133055269191766)) (node (lf 20267221006) (lf 8120901717) (lf 3391803) (lf 20267221006))) (node (node (lf 113809185431687) (lf 21475328032) (lf 127558852821190) (lf 3383707)) (node (lf 6107127827) (lf 129207314800843) (lf 132506789224625) (lf 15704342563)) (node (lf 3691323431) (lf 63227757748243) (lf 139104664395965) (lf 16108003440)) (node (lf 1089970077883973778) (lf 120960977617098) (lf 3342663) (lf 1089970077883973778))))) (node (node (node (node (lf 1138823) (lf 7852204085) (lf 1810525) (lf 3359055)) (node (lf 10035389081661512728588) (lf 811075) (lf 1908841) (lf 3539327)) (node (lf 120407060603027) (lf 981897982156300426) (lf 1085497268139327664) (lf 16241680498)) (node (lf 88859811120682653817520134) (lf 133605092925651) (lf 139104060407996) (lf 16912449637))) (node (node (lf 13355835527) (lf 1396146124410372118) (lf 139103053652125) (lf 3490145)) (node (lf 3422773267) (lf 56630687883271) (lf 132506789159081) (lf 10200834072)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 2007157) (lf 16912449590)) (node (lf 1400875) (lf 7852499029) (lf 3162383) (lf 138555109113976))) (node (node (lf 9597722763) (lf 136351858458792) (lf 1585318752055590944) (lf 3457387)) (node (lf 954862087250813074) (lf 5973286983) (lf 1941613) (lf 10940022812)) (node (lf 270361) (lf 114363102478534) (lf 136905641074869) (lf 128656685744206)) (node (lf 11611234445) (lf 118211661586583) (lf 3408175) (lf 11611234445))) (node (node (lf 112710479126669) (lf 4094074909) (lf 1876195) (lf 3252619)) (node (lf 1253401) (lf 58829979639883) (lf 132507057627309) (lf 13825064995)) (node (lf 1384611) (lf 114912858284177) (lf 136905574121656) (lf 126458467762266)) (node (lf 97318323159184) (lf 1794139) (lf 3408193) (lf 97318323159184)))) (node (node (node (lf 1335435) (lf 12148170901) (lf 6241869853) (lf 3293523)) (node (lf 97316511015049) (lf 1679561) (lf 66528037642313) (lf 9664118800)) (node (lf 981870491076804746) (lf 1679437) (lf 63228563054643) (lf 16912769148)) (node (lf 3825541159) (lf 133604958691475) (lf 3162371) (lf 133056342933606))) (node (node (lf 9740205152083657170950) (lf 3825655833) (lf 1135028616763637916) (lf 3260771)) (node (lf 12013707411) (lf 113812943986823) (lf 9150666052578913616040) (lf 113259898847256)) (node (lf 1269911) (lf 15906480269) (lf 68727597867061) (lf 1876035)) (node (lf 876587) (lf 16443482325) (lf 3490065) (lf 876587))) (node (node (lf 11476787339) (lf 3422904347) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 47832446984211) (lf 7047159881) (lf 68727060930637) (lf 117658213859356)) (node (lf 10805780625) (lf 1712209) (lf 9298262528114529304756) (lf 138552290541646)) (node (lf 15906250925) (lf 14430027926) (lf 3522863) (lf 15906250925))) (node (node (lf 5301739535) (lf 139100905971869) (lf 1892455) (lf 3187075)) (node (lf 6789122479188201341064) (lf 99740291179273090748661770) (lf 1974385) (lf 14630469667)) (node (lf 1482921) (lf 1080978823360118984) (lf 136905574121656) (lf 136354072559706)) (node (lf 7717953587) (lf 50033349713947) (lf 3522881) (lf 7717953587)))) (node (node (node (lf 2617319431) (lf 16443187381) (lf 8389369885) (lf 3490135)) (node (lf 7674638247921714299016) (lf 1876173) (lf 108807751488355205353373736) (lf 15369109520)) (node (lf 121508719730843) (lf 6241787981) (lf 1666395090623021106) (lf 14630469686)) (node (lf 11342766217) (lf 133605361344659) (lf 3326211) (lf 133056611369066))) (node (node (lf 900812294115631238) (lf 3825639449) (lf 6376087639) (lf 3424615)) (node (lf 14161207443) (lf 118211393151111) (lf 1630362445917274154) (lf 15369175064)) (node (lf 1318945) (lf 44535523139599) (lf 139104933028083) (lf 16241279043)) (node (lf 1417261) (lf 1761367) (lf 3195173) (lf 1417261))) (node (node (lf 13624500363) (lf 172626681348122) (lf 1053968771944571042) (lf 3482023)) (node (lf 10268893331) (lf 13490512009) (lf 139104396091627) (lf 126454307012636)) (node (lf 352291) (lf 7583965263) (lf 66528305946681) (lf 126458199326806)) (node (lf 8707709976289488486540) (lf 8120901719) (lf 3506487) (lf 8707709976289488486540))) (node (node (lf 9731956875) (lf 4094107681) (lf 1612345848116068390) (lf 3416479)) (node (lf 828750302635262088) (lf 113813212455051) (lf 202317723664464) (lf 1876131)) (node (lf 1876149) (lf 50033618231379) (lf 1711436585662906428) (lf 15704342629)) (node (lf 133602810945683) (lf 12765570287405265141786) (lf 3293509) (lf 133602810945683)))) (node (node (node (lf 4764917767) (lf 31339772796967) (lf 139103053766861) (lf 3244381)) (node (lf 1204243) (lf 47834058006599) (lf 136904835915977) (lf 133050571571216)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 134156727894226) (lf 15704342582)) (node (lf 15637815465) (lf 1089990970954113170) (lf 3514795) (lf 136355548954736))) (node (node (lf 2885804043) (lf 8120639513) (lf 6241787937) (lf 3309929)) (node (lf 86321931657363) (lf 1035941177416278150) (lf 129758144512170) (lf 133051108442136)) (node (lf 2214830097) (lf 12322848423588720590862) (lf 139104664576181) (lf 119860592590926)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 3326245) (lf 7315365933))) (node (node (lf 95117487743115) (lf 499741) (lf 827491) (lf 3539315)) (node (lf 118207768879239) (lf 1044949476249747592) (lf 139104127639725) (lf 136349911810076)) (node (lf 1400995) (lf 7583965201) (lf 1693419988130136120) (lf 136353804124246)) (node (lf 20267188238) (lf 5973385241) (lf 3506491) (lf 20267188238))) (node (node (lf 13892722831) (lf 21475295264) (lf 127558852821158) (lf 3408255)) (node (lf 6107127819) (lf 120410416439435) (lf 132506990739664) (lf 15704809578)) (node (lf 6912548903) (lf 63228026183699) (lf 139104127525053) (lf 16241279077)) (node (lf 133052920774802) (lf 120960977617050) (lf 3162443) (lf 133052920774802))))) (node (node (node (node (lf 1204359) (lf 7852236853) (lf 6241869909) (lf 3457359)) (node (lf 10035389081661512728584) (lf 630857) (lf 66528037642343) (lf 83572547584016)) (node (lf 120407060603019) (lf 1053955576194228362) (lf 1990771) (lf 16643981347)) (node (lf 127004935774343) (lf 118211795902611) (lf 1139544861982818492) (lf 16913309820))) (node (node (lf 11208417415) (lf 1515577) (lf 1135028616763703500) (lf 3514795)) (node (lf 5570256915) (lf 98531217785703672605851654) (lf 136904835670185) (lf 10939990040)) (node (lf 1319067) (lf 14027432077) (lf 68727597867123) (lf 13825065027)) (node (lf 368683) (lf 14832804051) (lf 3211535) (lf 368683))) (node (node (lf 10403029131) (lf 4094058539) (lf 1585318751787155488) (lf 3539307)) (node (lf 954862087519248530) (lf 7047028807) (lf 68727060930667) (lf 10469425180)) (node (lf 270353) (lf 114363102478478) (lf 139104664330421) (lf 131955220676686)) (node (lf 15906218155) (lf 14430126278) (lf 3440943) (lf 15906218155))) (node (node (lf 918828891648401546) (lf 8389107765) (lf 1908965) (lf 3375481)) (node (lf 84122774184073) (lf 50033081278475) (lf 8855504637150434525356) (lf 13825761358)) (node (lf 1417379) (lf 132505178595473) (lf 16712106168) (lf 128657491050586)) (node (lf 131953275011240) (lf 51133398278219) (lf 3440961) (lf 131953275011240)))) (node (node (node (lf 1335443) (lf 16443154611) (lf 68725718605853) (lf 3359063)) (node (lf 114908697059465) (lf 1745097) (lf 66528037642281) (lf 113259361976336)) (node (lf 86322065875085) (lf 5436448843) (lf 1666395641519816786) (lf 548918)) (node (lf 7046897705) (lf 133605361377491) (lf 3187075) (lf 136354877866086))) (node (node (lf 84122371432583) (lf 8120639543) (lf 778331) (lf 3309923)) (node (lf 14161191059) (lf 127008023060679) (lf 1925227) (lf 117657945423896)) (node (lf 1269903) (lf 8707854109071898132620) (lf 112434528969722038816768052) (lf 15435874371)) (node (lf 94569476931722) (lf 14832803989) (lf 3162391) (lf 94569476931722))) (node (node (lf 13624270987) (lf 172627352502314) (lf 106994141352965631956762658) (lf 3375473)) (node (lf 47832446984199) (lf 5973286921) (lf 68727060930605) (lf 119857237147676)) (node (lf 88521223381137) (lf 5436465229) (lf 9298276040562678857908) (lf 119861129461846)) (node (lf 12684992653) (lf 118211594469526) (lf 3359031) (lf 12684992653))) (node (node (lf 5301723147) (lf 139100905906333) (lf 57731273482279) (lf 3219847)) (node (lf 720660063086346376) (lf 99740291233316286277107722) (lf 1657386792527921232) (lf 14631067738)) (node (lf 1876137) (lf 941365585509941392) (lf 2072701) (lf 138553095848026)) (node (lf 3691405331) (lf 12765570287955625001034) (lf 3547567) (lf 3691405331)))) (node (node (node (lf 1543626759) (lf 12685058197) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 7674638256168252850316) (lf 1876181) (lf 136905372803303) (lf 126453501706256)) (node (lf 121506572181645) (lf 7315529805) (lf 134706483716307) (lf 827446)) (node (lf 15637749927) (lf 981902380739747986) (lf 3350935) (lf 136355146301546))) (node (node (lf 900812294652502150) (lf 8120639541) (lf 6376087631) (lf 3457383)) (node (lf 12013756563) (lf 127007486173319) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 2214830105) (lf 43435743043599) (lf 136905641320661) (lf 16643981379)) (node (lf 4094009387) (lf 48934106587207) (lf 3227941) (lf 4094009387))) (node (node (lf 7453250302387237781643) (lf 1548349) (lf 1089997568963535010) (lf 3359091)) (node (lf 118207768879251) (lf 15638077641) (lf 132507057873101) (lf 128653330300956)) (node (lf 417827) (lf 5436465169) (lf 66527500640313) (lf 128657222615126)) (node (lf 2886000655) (lf 5973401625) (lf 3522871) (lf 2886000655))) (node (node (lf 113809185431691) (lf 21475328056) (lf 1612345298024710182) (lf 3506557)) (node (lf 1269787) (lf 129207314784459) (lf 132507057856721) (lf 15435874339)) (node (lf 1026919682631073954) (lf 63228026216531) (lf 1711436585126035516) (lf 15705350250)) (node (lf 98968060313746) (lf 121510733439179) (lf 3342661) (lf 98968060313746)))) (node (node (node (lf 11208302727) (lf 1396146674501828646) (lf 121510733389981) (lf 3318163)) (node (lf 1812127763) (lf 56630151028807) (lf 136904835915945) (lf 136349106503696)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 134156727894194) (lf 16107044918)) (node (lf 12416524425) (lf 7852433491) (lf 3547567) (lf 138554572243056))) (node (node (lf 5033287691) (lf 136901614280857) (lf 5973352481) (lf 3342697)) (node (lf 99516339658901) (lf 1035945575462789254) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 270365) (lf 12322848423038629232654) (lf 134706483601589) (lf 13825253454)) (node (lf 11068532865973856059404) (lf 12617996333166656897046) (lf 3162407) (lf 11068532865973856059404))) (node (node (lf 112709673787531) (lf 1024061) (lf 860261) (lf 3277173)) (node (lf 14429642899) (lf 1663051) (lf 130307900154029) (lf 138548935098396)) (node (lf 1466531) (lf 132505178595533) (lf 1693419987324829752) (lf 138552827412566)) (node (lf 166029074677774) (lf 8120901705) (lf 3522875) (lf 166029074677774))) (node (node (lf 13892706443) (lf 581699) (lf 1044962122311188646) (lf 3441023)) (node (lf 10537361555) (lf 129206509461643) (lf 132506990739632) (lf 16107044899)) (node (lf 3691307015) (lf 102157552558725185994768402) (lf 139104597410012) (lf 16242221170)) (node (lf 4094074931) (lf 120960977551514) (lf 3244363) (lf 4094074931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13423d3c38f078d 0x10cc19c47a988c2 0x11c23d6c3550f57 0x11ca3d7c27f050a) (w 0xd1a3d8c15302b2 0x18ca3d9c34b05a2 0x19ac2e347b58cf6 0x178a3dbc6350b8f)) (q (w 0xf8c35d47b98cf6 0xd841a347bb8f3a 0x17b62cf85ec8f7b 0x19ac33447bf84fa) (w 0x1f06229847a8cd3 0x15623e1c67b0b85 0x1a0c2c547c5890e 0x162a3e4c59d0f8f))) (q (q (w 0x199c3e5c5a10cf2 0x1f3e11e855c8f9b 0x162c310867b0cf1 0x17623e9c4470fa3) (w 0x187c2dd45d98cf6 0x1f5614581630bea 0x18da3ebc7cd0ab9 0x1f343e246378b36)) (q (w 0x170e3dc85c28f8b 0xd223ecc2fb07f5 0x19ec32747db8046 0x162c27a86790fbb) (w 0xd9414c47df890e 0x69425e47e186c2 0x1f9633286488fc7 0x1f9e0b184d10b6e)))) (q (q (q (w 0xa2c26887e50be5 0x16b631385ac89a3 0x1b623f2c18103b1 0x1a123f4c769081a) (w 0xd2a3f5c58b0b3e 0x97436c47ed8536 0x37606e83cc8fdf 0x1fc621784310e9d)) (q (w 0x76a3f9c48709e9 0x155c27a47f5835a 0x193c13e84470aaf 0x87a3fbc5e30c42) (w 0x97c13b47f9845e 0x1ff616883cc8ff7 0xa62319c7dd0c65 0x1f7616882bd06be))) (q (q (w 0x16023ffc20903ed 0x178a400c1c3038e 0x135427e48038bb2 0x201e29a8520900b) (w 0x188a404c4d50975 0x158a311c6730cea 0x1bac008480b8942 0x203e06d80ee901b)) (q (w 0x17ac312c6270c49 0x181a409c4451023 0x189c30448158caa 0x174a40bc5cb0c13) (w 0x19d42f245998b32 0x19ec30b45e58ce6 0x177240dc6211033 0x19d42ed481d8b3a))))) (q (q (q (q (w 0x207640e861a903f 0x42377c6ef0021 0xacc1a248218e1a 0x19fe33f858a9047) (w 0xffa3f5c7eb0bad 0x9ea412c41d05e2 0x1fc39e48279022 0x166c2e448298dde)) (q (w 0x20b62f481dd1057 0x11a423582710b01 0x42417c17302ea 0x10c4375873b00fe) (w 0x1bd400848318866 0x1d8a419c2990deb 0x10bc3b74835885e 0x173e33d85ce906f))) (q (q (w 0x20ee11188398bc6 0x15fa2cec59d0ba9 0x184a41ec46908d6 0x19ec30746138cd6) (w 0x4241fc6670c1f 0x195434046e38dc6 0x7742e4c58b0b92 0x17362cf85cc9083)) (q (w 0x210e389822f0eb9 0x1c8a422c41d0531 0x1882423c71307aa 0x19d433948498c1e) (w 0x1d4c37581769097 0x21362f8828a8dd7 0x213e234846b0b01 0x1c363c3870d02ed)))) (q (q (q (w 0x165e0b185970b79 0x159a2dec0b507f9 0x11ac28f48518a6a 0xf141a5485388ca) (w 0x215e1c883c890ab 0x12f242cc5350a3d 0x19ec302485b88a6 0x186633a86188c0b)) (q (w 0x1d5242ec5350ac5 0x140242fc759092e 0x171c2e9486189c2 0x174e17e83fa8b8f) (w 0x218e12f825d0dbd 0x162c13d87b90cf1 0x1ee612e86d48cf3 0x42432c25d0db5))) (q (q (w 0x11ac28e46e78dce 0x139427e486788ca 0x6440cb850290d3 0x13fc16b84aa90d7) (w 0x189c341486d8a02 0x119c23585648d07 0x21c62cd865290df 0x21ce0e181d10981)) (q (w 0xd22320c67b0c81 0x20b413e4875856e 0x21de1b98402905b 0x195a32dc66b0cb5) (w 0xc9427446578cf6 0x5bc0d0850309fe 0x5ac0b882448cf7 0x100c18e830690f3)))))) (q (q (q (q (q (w 0x6640f2487b87fa 0x21fe0c0882c90fb 0x9ac2ba85e504f1 0x6043b2426b882a) (w 0x4fc13548818e2a 0x220e333855e84d7 0x942442c46909d1 0x20b2443c2791006)) (q (w 0x19b42c6482d828e 0x58c00185b31113 0x2236242855a9117 0x1e5a32cc6750cb1) (w 0x170c13d488f845e 0x224612f85c383b6 0x16362c7858d0005 0x19422c7c2d1057d))) (q (q (w 0xa41a446519096 0xd2c2c783469127 0x225633a85c48b1f 0x225e116822f0d7d) (w 0x200e13c880304a5 0x10cc365822f04d5 0x10cc3a4426b8a4e 0x226e21987109133)) (q (w 0x1d3244ec4330e95 0x10cc39e489f8866 0xd8c14c48a1885e 0x167e2cf85de9147) (w 0x1aba293c5270ae9 0x60423b45df845a 0x5842328456914b 0x14402984c288af)))) (q (q (q (w 0x22a617d834a914f 0x22ae026804f0985 0xbec456c4310e75 0x9f2457c4330fe2) (w 0x121c44148b1845e 0x22ce26a84bc9107 0x221a2cdc59b0bd1 0x166c329488784ba)) (q (w 0x149412b85828b37 0x22de26a857e916b 0x145245cc1f1110d 0x106442248bb83e2) (w 0x22b621988ac908b 0x22f613c88390441 0x942322c6550c89 0x6b425a48bf83e2))) (q (q (w 0x230e33a86429183 0x1b9a2e8c4b70ba2 0xea41cc48c58866 0x23261b18348918f) (w 0x95c465c4c50b09 0x233e2cf824e919b 0x190a468c49909f9 0x10bc4144643912a)) (q (w 0x20a645083310102 0x1d9a44ac42f0ec9 0xeb42c248d3885e 0x235e219874291ab) (w 0x182a46cc22f1139 0x19b42fe460b8cda 0x236e17d84028bfb 0x15da46ec5410b05))))) (q (q (q (q (w 0x12142b148df898e 0x238e155834891c3 0x100a472c2a90799 0x131c27948e7871e) (w 0x18d6335863491d3 0x19ae0ec87b708e9 0xd1a3dbc2b30695 0xaa41a2404b8096)) (q (w 0x23b605883c891d7 0x12aa477c31d07f9 0x23c627e8501033a 0x762479c2b5079d) (w 0xa622e3c2230b8e 0x8542a648f5874e 0xf2247bc5630ad6 0xaa41ff832311ea))) (q (q (w 0x23ee242856a91f3 0x68425448fd844e 0x11d247fc5630ace 0x12d2319c4f50c66) (w 0x4c41a449018c8a 0x1a9e35380109207 0x16862d086710aed 0xa2c00188890be1)) (q (w 0x7ac0f7888a8be3 0x15ec10c854e9113 0x5960b28010920b 0x241e2b1846b11ed) (w 0x1d1222ac46508a9 0xa4c21649098866 0xe3c1e4442b8856 0x242e1d6851c885b)))) (q (q (q (w 0x158a486c38907fa 0x6842b3490f894e 0x20e413e49118ac6 0x23bc20148398442) (w 0x244e3e8844291df 0xfbc48ac6190cf9 0x10bc20589178b16 0xb8417385f09233)) (q (w 0xb5c16884809237 0x247e229851c923b 0xff41fd8053060d 0x13a619484e89243) (w 0x16861f785a10c2d 0x185e01082d5006d 0x17c2491c4970a05 0x162a2f8c37906ea))) (q (q (w 0x249632a86818d02 0x13a2493c23d04f9 0x13a628184fd039a 0xc123e4c7c90c35) (w 0x12a494c2990706 0x19f42c5404b80a6 0xfc440d84428cfb 0x24ae0cf80349037)) (q (w 0xbb42ca85e10c05 0x136c25d46038006 0x882497c2f3125b 0x167430a47eb8fd6) (w 0x181e49286068b3b 0x11f2277c35509dd 0xd4422349318936 0x24d61f184429267))))))) (q (q (q (q (q (q (w 0x1a0e2c586830c29 0x19cc33ac6750cf9 0x24de20589128ce7 0x24c22fbc5f70515) (w 0x61e0bb84eb030e 0x15da498c4490985 0x13dc2b145e58bca 0x194e492865289ef)) (q (w 0x1a1230ac6270c29 0x24962c582550b3e 0xf222ebc5ef0bad 0x244a2f7c3c70052) (w 0x941a24939828a 0x1f44220493b868e 0x24fe2eb8224927b 0x25062f782bd078d))) (q (q (w 0x250e1a2893b057d 0x15aa4a2c35509e5 0x251e24f847d0326 0x24f22f9c5f30515) (w 0xac15d493d86aa 0x176a4a4c47b08fa 0x19d612985db8cea 0x15fa4a5c4970ac5)) (q (w 0xb7c260494d8a6a 0x21cc138494f834a 0x2546017809284e3 0x153a145c5f50515) (w 0x17d628e8523041e 0x48a30dc6270c35 0x3041d9462780ce 0x176e2ed82508767)))) (q (q (q (w 0xc1220cc4190afd 0x254e25e84bb00aa 0xfc23e8c7d10889 0x1eb248ac58b122a) (w 0xacc1e349558542 0x256624b84fc92af 0x11524adc22d04f9 0x57c0fd445582c2)) (q (w 0x6260ad818883f7 0x15322a5c46b0a95 0x58422c454d88d6 0x6be0ae81ae88b3) (w 0x7f20d8c15d0361 0x11ac2a441fd82be 0x7e60af81f88a93 0x153a0fbc15f03ed))) (q (q (w 0x5740d9454f88d6 0x139e23484e68367 0x12b2254c4670951 0x11a427544ad88ce) (w 0x12ae23384aa89d7 0x24123ffc15f0ffd 0x117c2484905875a 0x14c623185308923)) (q (w 0xbb2177c28105dd 0xa0417542ed8502 0x124e22f849285d7 0x14ca24ac45f0929) (w 0x118c297453388c6 0x134e23084d28a5f 0xdfa1c0c2830701 0x54c0c2437f8506))))) (q (q (q (q (w 0xa9e13f82a6830b 0x1132227c159089d 0x564228444d82b2 0x180e140860288a3) (w 0x24da48dc2811235 0xa0c2f84937885e 0x206e217881a8be3 0xa0c3c009030d)) (q (w 0x165400145938b26 0xe2c880028b2b 0x58a2c8c5b302c5 0x16dc0b145b38b6a) (w 0x16de2dc81628b6b 0x6fa0b1c5bb02c5 0x1a142c541bf8b82 0x6fe32a81be8b17))) (q (q (w 0x16922dcc66d0c55 0x19b42d745a58cda 0x16ee33685be8b5f 0x16ca001c66f0005) (w 0x19942da45b38cde 0x16fe33285f28b6b 0x16da2e0c64d0c59 0x187c2d145b78c9a)) (q (w 0x16a630f85a88b47 0x18022d8c61f0b61 0x187c30645f38c3e 0x164e30f85928c03) (w 0x1652145c61f0515 0x56c00845958bc2 0x5a60b4801082b7 0x420b0c1610021)))) (q (q (q (w 0x574008415182a2 0x57e0af801082bb 0x420b3c1670021 0x1be400845e18de6) (w 0x187e38280108c1b 0x42315c7010021 0x1c24008462d8d8a 0x195637e80108c9b)) (q (w 0x5da008c68b0021 0x340bb40098012 0x3e0078176801b 0x11320bbc285089d) (w 0xa14228444d850a 0x5de22e8176889f 0x113a226c45d0899 0x119422c444f88ba))) (q (q (w 0x1166235890488a3 0xd120c3c469030d 0x240af46658536 0xc741a3466d801a) (w 0x1a1612e82788cdf 0x1a2e1cb80bb0a3d 0x23c2362c3290a01 0x1f2c2f146f389c2)) (q (w 0x194e32984f28df3 0x148a37ec3a71215 0xc22380c51f0752 0x1c161a48345009e) (w 0x1c262c181d109cd 0x9ea134c2690b2d 0x255a482c25f0b36 0x1be413e490b870a)))))) (q (q (q (q (q (w 0x257e2f2827a92bb 0x18c24b0c4490a45 0x181c19d49638b2a 0x25961b985208c0f) (w 0x25860f4837312c1 0xfca0d4c1a90fa9 0x13144af47c98f92 0x194a4afc49709fa)) (q (w 0x19cc2ba4653898e 0x25a637c827892cf 0x13c00282bf0691 0x15d215fc9430612) (w 0x95c33c450b8a16 0x25ae0e384ea9287 0xf324b6c4bb0986 0x32c1df496f8192))) (q (q (w 0x25ce145863c92e3 0x11324bac4d512a5 0x9744b4497792c6 0x133c26687d492f3) (w 0x1c26384857e92f7 0x15042bf497d8a82 0x25b617d896c92ff 0x159a4c0c4971291)) (q (w 0x19e24c1c2270a4a 0x8642c2498584be 0x262610c854a930f 0x49409080ab0189) (w 0x245e17289168157 0x26262bf89890b09 0xfbc14d8373078d 0x263618e84ba9317)))) (q (q (q (w 0xf224c7c18f0921 0x109414c499181b6 0x26562c289938846 0x1eb24cbc14504f1) (w 0x2d41cd498b9316 0x11ea4ccc3cd078e 0x2676157899b8932 0x26724cfc4490a21)) (q (w 0xb4427e49a188a6 0xb5c27f49a385a6 0x36c1e649a58a02 0x26a622985f4934f) (w 0x14c24d5c4530975 0x14724d6c55f040a 0x15624d7c53b070a 0xabc24049ad935a))) (q (q (w 0xc5418883389363 0xfc00b85949367 0xe024dac33d0672 0xe061de83c10146) (w 0x15724dbc10307fd 0x105a4c7c559131e 0x12ea20bc5bf0c3a 0xbba2dfc4d705ee)) (q (w 0xbbe19e8339007e 0xf3230ec3210125 0x165c31f49b98536 0x26f615783c69377) (w 0x26fe2ba86230885 0x270613c88110885 0xffa4e1c10711cd 0xb4c23e49c58602))))) (q (q (q (q (w 0xc744a949c78906 0xf324d5c4531356 0x268c1e349c98572 0x145c2c049cb89aa) (w 0x2e41cc49cd92a6 0x8ec3fd49cf87fe 0x274e15083bc93a3 0x14ac4bd823b04ed)) (q (w 0x27562bb85750a5a 0xffa4ebc3730a25 0x22d413c4307860e 0x106c14c49d98fae) (w 0xca44b549db883e 0x15924b5c4bb0986 0x3844e449dd8a4a 0x278607083cc93bf))) (q (q (w 0x15aa4f1c3550fa1 0x17f442649e58332 0xac41e645fd85de 0x25ce4b9849293cf) (w 0x11f423d802b0311 0x27ae15783cc93d3 0x27a24f6c2270acd 0xda427e49ef928e)) (q (w 0x135c25d49f189ae 0x27d6250829893e7 0x130c26f8051035d 0x127423d44df8976) (w 0x10441e8844093ef 0x27ee1d688f693f3 0x23da4fec4971296 0x9e24ffc28f0942)))) (q (q (q (w 0x280612f85751306 0x9e24e7c9cf07f5 0x4141fe4a0384be 0x281612f827a820b) (w 0x24b2503c49713dd 0xb5c47b492d85ee 0xdcc4c848f7851e 0x282e24284749413)) (q (w 0x1612506c2190a99 0x284626e8a0f84de 0x135425189e509fd 0x284e22b84ba93cb) (w 0x274a482c90509e9 0x2532341c68306ee 0x78428249d3908a 0x28560e885828a0b))) (q (q (w 0x262e30288191315 0x285e10480b703ed 0x2866194831f07f5 0x24250dc3230531) (w 0x138c2c04a1d80c6 0x1a2e345851c943f 0x27ba510c09f0b25 0xb7c3324a2388a6)) (q (w 0x2896159847a8ccb 0x180c2fd8287054d 0x74021809f0b2a 0xefc1de83ef07e2) (w 0x180e0e381ae8bf7 0x1f6e15a87db0799 0x289e147854111fd 0x1f62514c3a90531)))))))) (q (q (q (q (q (q (q (w 0x25c2515c3ad0752 0x1ac3f6497187ae 0x25f64be82988fdb 0x25fe422897f0531) (w 0xa9a516c9db07fd 0xa9e1df83bd003a 0x26622fdc3770bf5 0xd1a517c28f0552)) (q (w 0xbcc4f94a31809a 0x28ce147842893e7 0x14be14586610a5d 0x87a51ac4790ac5) (w 0xbfc1a34a37844e 0x28ee29b851c9473 0x228a3dec2f30f79 0xd8c47548a386be))) (q (q (w 0x28f61c983c891d7 0x140a511c4971445 0x82c0fb4a3f8332 0x290e18e88f49483) (w 0x17ea3e6c7cd0abd 0x110c310860f1032 0x183e24e85628bf7 0xff2522c28b0cc1)) (q (w 0xe540824a478716 0xf3405a8956820b 0x95c13d4a498566 0x293629285129497) (w 0x293e14984e11311 0x294624f82410ad5 0xa624fbc2ab13ed 0xddc1df4a53864a)))) (q (q (q (w 0x28de2eb8a3694ab 0xef252bc0ff0265 0x1f2c4414a5986ee 0x296e40e82529107) (w 0x159a2bcc5790ac5 0x14f42c04a5d8a86 0x29862eb822294bf 0x14ae296852b12f5)) (q (w 0x56a531c0f907e1 0xf32532c027016a 0x17b413d4a67856a 0x29ae12e882694d3) (w 0x1b8a504ca0907e1 0x97433c4a6d81fe 0x29c6263871c94df 0xe441e783430805))) (q (q (w 0x29d611e872294e7 0x281253bc0db0d51 0x29da409c40b1026 0x29de391884707c6) (w 0x1fea53cc4530985 0xd8418446f98df2 0x98c2bb4a7b8696 0xad41fc834a94fb)) (q (w 0x40453648f391e6 0x29fe2cd88e894db 0x27061f1823d1381 0x99c13c82050ae9) (w 0x96411a8278840b 0x237621188dc846b 0x1b8a430c36910c1 0x2438c800f001a))))) (q (q (q (q (w 0xffc05c83fa9503 0x12f418f83049507 0x26b652289ac950b 0x185a522c7191501) (w 0x185e04980970336 0x2a060e481cd0b09 0x19a543c1c90a01 0x2a2608e811f039e)) (q (w 0x2094545c2ab0531 0xad403d8348951b 0x2a4642283fc951f 0xff24fdc9fb0ac5) (w 0x17343fa48ed91da 0x17fe2da85fe9527 0x2a561e38a650799 0x22f254bc31b06dd))) (q (q (w 0x2a6612e88bd845a 0x9f241cc22d1071 0x2cc0af4a9b9076 0xffc1d38a1a953b) (w 0x83c0fb4a1b8806 0x2a86291851d153f 0x974116883b04f1 0x2a8e1c785229077)) (q (w 0xe3c28e820f0a45 0x6de0db888a954b 0xe3c55281f70a45 0x2a9e263889e954b) (w 0x228408581091189 0x29fe53f8a049553 0x1bba54dc22d1535 0x622555c0e101be)))) (q (q (q (w 0x65e23d8483032e 0x2284556c2b30799 0x1efc3234aaf8fe2 0xbfc3b381ad096e) (w 0x11240a2822d05be 0x4c40cb86b10696 0x2abc07080db1556 0x1fc445082b30e2a)) (q (w 0x173c4b782228f7f 0x514116827d0bc6 0x1c540c089a70d62 0x7c44b1844e92df) (w 0x6b40d580170142 0x774111821f08ee 0x1f0c2e787b503b2 0x258e0c0827d0bc6))) (q (q (w 0x2abe14d872b0dda 0x1bbc06381010265 0xea4057821b1052 0x1ac406d899101e2) (w 0x1c54113822d0ace 0x1efc44a896f056a 0x1bba414c8a10fe2 0x264409980b90202)) (q (w 0x1ac4367807d01b6 0x51c0a2813f0d26 0x8bc414876c9563 0x25bc15a8ab1155e) (w 0x22543f888a10e2a 0x51435847bf8f7e 0x2abe0d681d89053 0x4ee12e813b04f5)))))) (q (q (q (q (q (w 0x3c2558c0bd01e1 0x258a559c9910756 0x1efa0a0c22d0282 0x112425b47bf885e) (w 0x2ade0f888bc956b 0x15aa55cc08110e9 0x9406e4abb85ae 0x2afe1578196957b)) (q (w 0x18e4560c5ed04ed 0x12ea31cc18108ee 0x12d2301c4c30c06 0x9742e146438c86) (w 0x941e64ac3835a 0x2b1621984310e76 0x1d3412e84210d95 0xa62563c8910b86))) (q (q (w 0x130c194845713d6 0x2b1c0d689090982 0x13434783ff028e 0xe443738075009e) (w 0x1d0403587bf0706 0x10cc09784310e76 0x1efc1e4838f158a 0x4c421884330e76)) (q (w 0x1abc06f86a6825f 0x2b16159848293d7 0x5840ad887f0c1a 0x20403f806b1062) (w 0x3cc1548034958f 0x51c5638227079a 0x20c40b2807d0022 0x1fc371807f0102)))) (q (q (q (w 0x1a9c098812f0102 0xd6097808100fe 0x195c3ab89310a29 0x22442f181a5035a) (w 0xb540774831940a 0x7c4418875f108a 0xdcc1ca80af0eb6 0x1ac1a18a830806)) (q (w 0x3ba418c7130ea6 0x1b32498c34505b2 0xbec54487571586 0x1d4c14c893107ee) (w 0xd12498c38b015e 0x2a2614682f11436 0x1d7c12e84210d99 0x1d5c0d688910b86))) (q (q (w 0x2b0e20183fd05f6 0x1abc4188a891261 0x1d4c34881471586 0x1efc01a810914e6) (w 0x1f403f806b0862 0x25da01ac131025e 0x76c28a81ad0356 0x1d6c3e1865703e2)) (q (w 0xdcc1ca817f0bc6 0x2b0c416887f04fa 0x1a4438981430bbe 0x42453986e90e52) (w 0x1ac21887bf013a 0x394098812f00fa 0x8b456340e5806a 0x50c040807f0dc6))))) (q (q (q (q (w 0x20401a80e50022 0xd6097807f00fa 0x26440788383018d 0x396113822d0d4e) (w 0x187c072813f1171 0x18b40b08169154a 0x18e446b40e58dc6 0xf3c224829b0572)) (q (w 0x22e444c838f154a 0x3ca097c25d1136 0x8b435683cd0042 0x1b2c09f812f044e) (w 0x10cc07288f31136 0x4cc085810301ee 0x31a072c0350f7e 0x3c42b383b10436))) (q (q (w 0x40c11388430bbe 0x10c438987bf0266 0x5ec14d8476825f 0x58c1a584490eaa) (w 0x164c17d84c308a6 0x6b40d381ab0eae 0x17643da8253034a 0x1d6c0f581ef0bc6)) (q (w 0x4bc45c888704f2 0x1b34009813f04ba 0x1ca43a8880d0e26 0x42c07288ad0dd2) (w 0x1efc09980f70206 0x2ad2072c0350862 0x1d542f184830c82 0x20ec12e818104f2)))) (q (q (q (w 0x1d5c16f8139035a 0x22b43df834b05f6 0x177a097c0350862 0x6042e341398862) (w 0x2ada2e3c91d0eaa 0xe2408f875b04ae 0x276c14c83fd0756 0x5143ab81ad0b8e)) (q (w 0xd241a58a8905f6 0x4e409786cd0206 0x36401380290d5e 0x22b406480350f7e) (w 0x286a097c4310ea6 0x4e61a5834705a2 0x1c4a2e3c2fd0216 0x1d4c2e3880d025e))) (q (q (w 0xd421887bf115a 0x112c2e8412f81ca 0x8b40d6861f0446 0x1b8c0c08161154a) (w 0xb7c17d860d0caa 0x56c0b0834b0906 0x276c31645d18b8e 0x4b41fe81451076)) (q (w 0xaa41e2860d0302 0x27ac06485d10566 0x171c371843101b6 0x215420145c781c2) (w 0x177e17e810b0ba3 0x3842ef86f50b8d 0x177e1e3812e8b8f 0xeb431cc2af0531))))))) (q (q (q (q (q (q (w 0x23bc2ef830108aa 0x239c552852107fa 0x7a40f88899071e 0x226c35681451072) (w 0x171c3a086e71552 0x32409780db01c2 0xd421987bf01ca 0x88c0bc891c81cb)) (q (w 0x191c15585d70692 0x11541d684b70532 0x4be29185210892 0x1b3412f84210ebd) (w 0x1d6c0f88a99117a 0xbec3ab81ad025e 0x23bc0a2822d05be 0x1c4c357840307fa))) (q (q (w 0x2cc05a88ad0ea6 0x4cc06480df01aa 0x1efc01a80e50212 0xacc0cb40358862) (w 0x60c0be888a81cb 0x171e0938034825f 0x160c2c083290851 0x191e0f885128bbf)) (q (w 0xd23dfc4c50981 0xa6c4b1482d8252 0x11dc14289629063 0x7640aa83cd0536) (w 0x1ed43e181290302 0xd409a827d0bc6 0xd1c47c834a9073 0x299c35382fd1077)))) (q (q (q (w 0x1ac435a83c90722 0xa6415489a690ab 0x1e0a43fc83b05e2 0xe0c43f488790de) (w 0x23ec482487f8792 0x1dbc349876d06ba 0x21540a6888710fe 0x20e4113822d045e)) (q (w 0x171c01a81350252 0x60454d4839885e 0xe4417e86e2910f 0x22e61e48a671076) (w 0x20e438c8715105a 0x22e241cc5c7085e 0x10bc38a81290e32 0x144a45cc5c7006a))) (q (q (w 0x4d454d48bd8cb2 0x171c17e85d091e7 0x23e621786928ba3 0x60401a80c911e5) (w 0x10bc35848f39172 0x36c2e888f3120b 0x174444386a68ba3 0x32406f80db01c2)) (q (w 0x174645c8035026a 0x299c1e4838f0c3d 0x173c10f81f110ae 0x4d4116827d0bc6) (w 0x524417887e91e7 0x24c60f8821e90ff 0x239c41d85cf0efe 0x23cc13e82fd0bc6))))) (q (q (q (q (w 0xf9443f8855045a 0x20c44b74855826a 0x1f0c0ec81550e56 0xd409a827d0bc6) (w 0x8b421788318302 0x1db447d863290ff 0xd74113822f0536 0x23e4217883112de)) (q (w 0x215443f8905029a 0x22e441c80350302 0x271a2e8c5c70ba2 0x114414c860d02b6) (w 0xe4417d82f105fa 0xf2441d838f0706 0x28943b9463394ce 0x18ca418c46508ce))) (q (q (w 0x171c01a88310252 0x10bc38a46338ba2 0xacc41683cc9073 0x17462e88633112a) (w 0x1daa319c42f0ed1 0x160c41b4855885e 0x9ea41bc25704be 0x1db243fc035026a)) (q (w 0x215245cc22f085e 0x158c45c821f03e2 0x173c3da8475090a 0xe9c41b887f0bc6) (w 0x1ed60c083850752 0x13f40d684850cd5 0xd1c179831f11a6 0xaa43da82990fba)))) (q (q (q (w 0x6041e483cd0536 0x20d45338aad112a 0x18ce2e886331072 0x19ae142845d1115) (w 0x18ce01a81290c65 0xf241c188e51065 0xd9c0f284fe8f6b 0x5cc23384690ef6)) (q (w 0xbc441d47dd82de 0x20ea37ac7b50dea 0x1bd417e83470fba 0x20b453383c90722) (w 0x171e2e385d10c66 0x286a2e8c4330e81 0x257c50946338ffa 0x15c44e81c10362))) (q (q (w 0xca4195826b0a02 0x276c14c889f10c6 0x17444508135108a 0x226444d8035024e) (w 0xb4c1e646f5880a 0x89c2b588d88f6b 0xa6c15788d712c6 0x4d437a87b5079a)) (q (w 0xe0c1ff88e71136 0xd409386330806 0x1b9439388a10ba2 0x242237ac5c70866) (w 0x6042df87c3155e 0x281446b84570bc6 0x218c135889d12be 0x21144ed8299113e)))))) (q (q (q (q (q (w 0x1d1c37a88c513ce 0x226444d81350866 0xe0c1ff840511ce 0xd409386330806) (w 0x9ae2e388a10ba2 0xae414c82f90dcd 0x60446b8483133a 0x18ce2e888a102f2)) (q (w 0x87c113856711b1 0x144c22485250c66 0x18ce2e786570a2a 0x97435681490d95) (w 0x1bd613e827b045a 0x1d1c0f886330bc6 0x226c09a826b0866 0xe3c44c838306e6))) (q (q (w 0x171c45080350792 0x18ce09a86f484d7 0x6b426284bd1211 0xd7412784f3034a) (w 0x534365868f04ba 0x1bd621980350292 0x12ec4228aa71211 0x1b9c17c84c507fe)) (q (w 0x121415c829909e2 0x235c23e8483138e 0x8b410f81790302 0x145422486f50d5a) (w 0x173c2ec865710e2 0x7c431985e30bd2 0xe0c1b9889b0866 0x17441e4838f1132)))) (q (q (q (w 0x9ac4508035024e 0x171c45088570b8e 0x15ec506426b905a 0xd4095826a8b8f) (w 0x17463df84f284d7 0x6943ab8871115e 0x28144488a7f0bd2 0x10c41358035026a)) (q (w 0x86c062463386ba 0x161c09183a9015e 0x108426280591586 0x12d404281030292) (w 0x97446185ad0d9a 0x170c2e285cb04ae 0xbec3ab81ad03b6 0xffa10dc13505be))) (q (q (w 0x1d5a2d6c1030842 0x6940d688710ba2 0x97409d85c30bd2 0x1d7c10d85ad0d9a) (w 0x22b401a81350c66 0xd74218826b0fe2 0x13141a684f28437 0x22bc26083470b8b)) (q (w 0x6940d688710eae 0x97413d85c30bd2 0x9ac4568035026a 0x1a4403e814b0d9a) (w 0x9ac45680350436 0x2c071421b8862 0x171449d45c3800a 0x6b43ab88af0982))))) (q (q (q (q (w 0x17644388253034a 0x97413d85e30bd2 0x42c08486cd101a 0x22b409a80f70206) (w 0x9ac01a84310fe2 0x22b445781388b97 0x1d522e8c26b0fe2 0x1124237848508fe)) (q (w 0x76425b84f502f2 0x17a43e1864110e2 0x15ac3ae446f8bc6 0x1abc1b8823d05ae) (w 0x89c36681490296 0x11bc13d827d04ba 0x13b409a834d0682 0x172c2e88757035a))) (q (q (w 0x10c43a9821b00d6 0x22b417882df006a 0x20321b8c26b0fe2 0x1d5443a8a8d0716) (w 0x1abc34883fd0282 0x1d7c0a4814b0842 0x1d4c12e825f0d9a 0x1c4c14d87290dd2)) (q (w 0x7ac265866a8283 0x640bd803b014a 0x94c12784b5096e 0x1f0c2ec864103b2) (w 0x1c4c0a0827b0bc6 0xb7c17e83710692 0x1fc445681350272 0x17443ab81ad0dd2)))) (q (q (q (w 0x1d4c10d806b0b96 0x29613580350862 0xe620a0c3d90f9d 0x10c43ac421b874e) (w 0x9ea052c0a504d6 0x4d412785d90bc6 0x2bc313437183e2 0xff42c288c709c6)) (q (w 0x1b340a584210b06 0x95c12f825d0ebe 0x189a1b8c75b06e2 0xea429e84e3018a) (w 0x160c1fe8585020a 0x1b340a4814b0842 0x2322082c25704ba 0xa64406838b855a))) (q (q (w 0x1124291890d072a 0x190412784b703d2 0xdc443f85e30bb2 0xbf42e88757035a) (w 0x1d4c09c82df05e2 0x22b409387130256 0xd413587f1014a 0x97c082875e87b3)) (q (w 0x1d5c0d6837107b2 0x4e42e882f105fa 0x22b405287530e26 0x1fc401a81270256) (w 0x11f201ac43104d6 0x98412740a5892e 0x364377410583d6 0x112c3b3412781aa))))))))) (q (q (q (q (q (q (q (q (w 0x7ae22585108257 0x159a130c4a109f9 0x147c28e80bb0ffe 0x130a1b8c53504d7) (w 0xcf21ecc4bd063e 0x17240ef446f8542 0x1e2c150833e88ff 0xb5c2b445cb8e8e)) (q (w 0x17a6467858a8ba3 0x2430f462784be 0x113a319c77f001a 0xc9444246578b72) (w 0x120a335c4ff0a06 0x114c23e469188a6 0x1f0e1d383968deb 0x15fa3e7c8d50a95))) (q (q (w 0x1f3c2a447dd942a 0xd5c1ae87468a93 0x102c20686de8f9f 0x1b741f186a28fe3) (w 0x1db41f186b0901b 0x20d6302833a905b 0xcea19cc2e50671 0x10543b7483785ca)) (q (w 0x16023f8c7f10d9e 0x112c38d48398a6a 0xb9c17085f09077 0x139e19484e685cf) (w 0x160a42ac52512c9 0x10a2273c58109ce 0xeb44c98323108a 0xc0408383fe90ff)))) (q (q (q (w 0xb3c00a802c820f 0x542d18162802b 0x5604280870372 0x13fa016c26f0b01) (w 0xd5422240858332 0x854104851e810f 0x82624384f08373 0x11f423d82d110d5)) (q (w 0xcc07742cf894a 0x13544c388b6894b 0x160443f85848b47 0x224624b84fe90ff) (w 0x181a44ac0350fa1 0x1112303c43705ca 0x145244cc40d14d6 0xd449c489b8cb6))) (q (q (w 0x227e2518a3e913b 0xfca450c4d50b01 0xdac14c48ad85ca 0x22e64258610915f) (w 0xe6c4cc80070579 0x23261368582918b 0x6ba467c1ad0965 0x205c0ee48d380aa)) (q (w 0x17262e481d8902f 0x235626b84990531 0xd1a46bc4050b09 0x9bc2c448d985f6) (w 0x8b44ae48e59326 0x3e43e448f3828a 0xf541eb86be8f93 0x24161f186ae91f3))))) (q (q (q (q (w 0x83c28d80bb03f5 0x23e4482875c83f7 0xf1c16989408a37 0xbb62ff82ec91f3) (w 0x2a7a033c32d00cd 0xe141e4851d0166 0x128c33549058e02 0xf1c169856a9213)) (q (w 0x11ac233856292bf 0x9fc14e897292c7 0x136c2c2496588be 0x1c7c1aa871092df) (w 0x25de05f80f492e7 0x46a2a3c5470531 0x25dc0778211025a 0x3643714987817e))) (q (q (w 0xeb42e3499d81aa 0x106629d84188b8f 0x982336c00f0cd9 0x10d452a49e786c6) (w 0x27e621889f8941b 0x23524ffc29113fd 0x219c2fa48d588d2 0x284e14b8a268beb)) (q (w 0x1a0a297c4630a5d 0x5cc4724683886e 0x24260b5890891cb 0x261a4b2c2a112c9) (w 0x11844bd49878292 0x204e217881292f7 0x4ba295c4610a55 0x10bc2fd412f82a6)))) (q (q (q (w 0x25c621889708bf7 0x21a21ac43514b1 0x10cc49e40878866 0x245e21b8916927b) (w 0xcf24e0c1451381 0x10c4150835700da 0x1c042a7851e8863 0x285620283fc8a9f)) (q (w 0x4e23eac1bd0fa9 0xd5c3504a2785f6 0xa344424a3f8e9a 0x2966150847494ab) (w 0x254a535c31b0609 0x11a427f4a7388d2 0xaf41e64a7f88ce 0x12ae52a84aa9513))) (q (q (w 0x295623e89c70959 0x234e25e88d30975 0xe2a4ddc9bb0925 0x121c3cb438b8102) (w 0x3c3264a8d8f12 0x1e0e3c18009001a 0x163e00282ff0b1d 0xda54cc2e5096d)) (q (w 0xcb40344a9b85b6 0xcb61bb850e80d3 0x287e2718549143d 0x24006800f02c1) (w 0x3c0ad4a9f88ca 0x15361d4854c954f 0x23a2554c38f0bdd 0x19aa328c8df0ca2)))))) (q (q (q (q (q (w 0xdcc50a44ab8956 0xfc442a85748cd7 0x1f1c3e5861b0ce2 0x110c311852690ab) (w 0x28560f8822091d3 0x2ad61da80e113d5 0x1ad4006800f0d4d 0x195255bc6b50012)) (q (w 0x1ddc007800d0012 0x3c004815c9587 0x3400486e6958f 0x1c42564c741001e) (w 0x1fd2565c7430302 0x27a2321c1ad0c86 0x23d42f74acd892e 0x2b3e036874891eb))) (q (q (w 0x42568c1ad0e39 0x3c004862d027a 0x20dc388413d801a 0x2430648378e3a) (w 0x1dce3b9800d001e 0x1722319c00f0c65 0x6043c74ad38302 0xd9c2814ad58e46)) (q (w 0x2b6616887a695af 0x7740ec803d036d 0x2b6e0f78224836f 0x1942134add813e) (w 0x191a56fc11f0236 0x10842c1464786ee 0x2b863af874f0d9a 0x1fd438e81810f11)))) (q (q (q (w 0x17943fd4ae383ba 0x2b960cc81e68bcb 0x7da573c4c7119d 0x66c0f34ae98016) (w 0x2572575c0970126 0x296c1f94aed845e 0x74c0e6809694b7 0x2bc6208828a95df)) (q (w 0x9a2579c23d132d 0x10442fb426784ce 0xf7c49942698826 0x104e2098af09267) (w 0x7640ed80190309 0x2bc602d811a830b 0x61257ac9c70531 0x21d20c2c5910b76))) (q (q (w 0xc64268407b80f6 0x16ee32284b289a3 0x24ea43ac2fb1505 0x8fc2b34af785f6) (w 0x131c2dd868095f3 0x2bf617984c095f7 0x1c041cb4aff89ae 0x14944464b018a46)) (q (w 0x2c0e4d28844911b 0x298a582c5351221 0xd433c4b07881a 0x2c2e1cf85329613) (w 0x48c2c4814f00cd 0x2b40b8820f023e 0x7f40fc800b016e 0x53c0e9806683f3))))) (q (q (q (q (w 0x2dc056811f0246 0x14640fd8aa10016 0x19e0fc85830b0a 0x24920fcc52513ad) (w 0x14d42c141fb81fa 0x83e0f885da83fb 0x163228cc85f0ad5 0x1124467485f8356)) (q (w 0x1d7c42186f893af 0xbec4db4b0d806a 0x102c20a874f0d9a 0xa6c5054415880a) (w 0x14944f686f8936f 0x19c412f84150aea 0xb1c24a49ed8f96 0x176a24ac47308ee))) (q (q (w 0x162c2eb81ef15ba 0x69c038888a9417 0x77411582290356 0x162c2e686f903b2) (w 0x1cec12f81811416 0x1ba43a8872913da 0x2abc3ab49ed8eaa 0x6042c585cd13da)) (q (w 0x89c3fd49ed8eaa 0x10542ba85250ace 0x11b428c441584be 0xd5447d84f48a33) (w 0x193c37c82270a32 0x17b420a873b0f96 0x27b43e586710b16 0x8740ec44158ebe)))) (q (q (q (w 0x189c2c585cd0df2 0x1d7c20a8757035a 0x146624e856a882b 0x105458646f98532) (w 0x87a20ac713006a 0x2222118c23102f6 0x69c0d5817f02f6 0x2b761ef844093db)) (q (w 0x222a2f4c1ad0bd1 0x162a445c17f02f6 0xd44218ac19582 0x11cc2248370961b) (w 0x60429a8565090a 0x2c3e389867f0c6a 0x58c2c9801703b9 0x93c11281ab034e))) (q (q (w 0x8a4587875b03e2 0x175c13b82270456 0x282c40f85ed0b9a 0x1d44394867d0b16) (w 0x1c4c0c080350dd2 0x2b02505c415161a 0x89c4284ac1806a 0x228a587c4151582)) (q (w 0x2c2c28a4b118a82 0x198c2268b0b8a22 0x2c4e2c885970b72 0x2c5e1158b158452) (w 0x17b412781a704ee 0x19f42c5881f0cb2 0x2c3c3ad81f10bd2 0x15bc38986e90ea2))))))) (q (q (q (q (q (q (w 0x2c3e2a88035082a 0x2c3258cc45306e1 0x762505ca0b161e 0x175c586c7f9048e) (w 0x2c3e0c0858b0b9a 0x114c28f888d08f9 0x12dc01f87f4911b 0x91c444888d0eae)) (q (w 0x96c3a8872903d2 0x19c28d4b1b8dd2 0x271c24289930abe 0x1d4c229888d08fa) (w 0x282c12e86cd04ae 0x19e20a88430eba 0x12dc49280431441 0x1fac0338757035a))) (q (q (w 0x16442dc81771636 0x5e40bf817b02c6 0x17342eb8669161a 0x19f42c5867f1186) (w 0x1d5412c825b0a0e 0x282c3ae8843161e 0x1d443748713006a 0x6ac0fd40678e52)) (q (w 0x14a4051837f0b26 0x19f432c85110a2a 0x5144ad41fb8c02 0x6b4492809f01a6) (w 0x16c42dc81fb089a 0x8c40bf81630b22 0x1fac2f685d71262 0x19c3ad81f10b16)))) (q (q (q (w 0x1ba43a88729161e 0x96412d80350e26 0x19e421875d1416 0x1a2c22488e108e5) (w 0x14d40fe84230842 0xe9440d40d38302 0x14942998ae10746 0x5c2c980a30a26)) (q (w 0x77433181ab0496 0x9d40b1859703b2 0x7c449882250456 0x175c31a80d30eb6) (w 0x162c33f86590b9a 0x1d4439481810cfa 0x95c01a856f0dd2 0x974366825904b6))) (q (q (w 0x183c4c940a38aa2 0x1d543a9853503fa 0x87c5578b1681a7 0x232a0fdc1f104b6) (w 0x10c3a784b50842 0x2934570423181fa 0x8c42c980fb014e 0x2c2c22681ad124a)) (q (w 0x16442cb85b90cc6 0x7ec0bf817b02c6 0x230c32c85cd0bae 0x1d6c0f8867d0b16) (w 0x1d4439480a301a6 0x95c01a856f0dd2 0x974366825904b6 0x1c4c50580670aa2))))) (q (q (q (q (w 0x24744684067882a 0x34e0d381d88147 0x160a05dc0bb03ed 0x135428041fb8a76) (w 0x114c29d8af48463 0x22ac028813886ff 0xd44c244158986 0x7040e684c08a67)) (q (w 0x140c27289f48b63 0xda445744e58a02 0x93a272c4e50c03 0x18c04b460f835a) (w 0x85410885808d9b 0xd4113895c8dd3 0x1d4e036833a8e27 0x23423aac0351285))) (q (q (w 0x136c1bf475786d6 0x157c1d1853086ff 0xc4c269475d8ab6 0x12641b5850289a7) (w 0x131447d84f09037 0x139e2a184e69087 0x2652446c2270ad5 0x230c25b47578eae)) (q (w 0x2302457c44b0cfa 0x1b40ed48c185ca 0x238611786c69197 0x23ee3d2840b0ed9) (w 0x2b5a4cac29b0901 0x128c38f49f58936 0x8ac13e4a0b948a 0x293620585749443)))) (q (q (q (w 0x15aa557c2a11149 0x2b5e14c84a7894e 0x2b860e881c91121 0x2bd638d84970e3d) (w 0x1f3c34783550d35 0x259e20589668f9f 0x29d644b8a750d51 0x2be2563c00d158d)) (q (w 0x136c57e4af98a86 0x21060c0884095fb 0x18ca586c19113d1 0xd543e946338efe) (w 0x1a7c117868c961f 0x1a842058692962f 0x1cac48b87309637 0x9942cb4b1d8506))) (q (q (w 0xfbc053858c84cb 0x1c4037833507e6 0x60440b846e866b 0x2c7e0f485da902f) (w 0x2c8639e80f90d95 0x1562591c19d03c9 0x76a2acc46308be 0x125c2b54b258496)) (q (w 0x1b360f086cc964f 0x1f4430c830f07e5 0x482594c4090cfa 0x99c1344b2b80c6) (w 0x9a61b386cc84cf 0x472596c9370e49 0x9bc5954b2f80ca 0x2cc6060811c9657)))))) (q (q (q (q (q (w 0x2fc0764b338836 0x2fc136811e966b 0x2ce60d68796966f 0x2cee26e826f1071) (w 0x14ba59ec0bf01e1 0x78c4fa4b3f8596 0x2d0602d809293eb 0x2d0e03980030b4d)) (q (w 0x1a2609f81470d11 0x159a56ec35115b9 0x29625a2c23f0a72 0xf542af4a598302) (w 0xa8423b455f845e 0x77e03581de968f 0x2d263a284c70e8d 0x1d2a470c8e10db9))) (q (q (w 0x1e0a5a5c711045e 0x15925a6ca45045e 0x29ba2b2c241093e 0x10842c24b4f827e) (w 0x24007862a96a3 0x4fc3654b53801a 0x7c41bb851496ab 0x1e64205876696af)) (q (w 0x9cc0e7811c96b3 0x3ec07e8592839f 0xd3c1a885f096b7 0x2b5e5098ad68be3) (w 0x2b1a200c3730801 0x2d7e0ce8b5d8382 0x1d125b0c66d1601 0x6b43c94b638fea)))) (q (q (q (w 0x2d9e0a286ba96cb 0x2d860078a9f16c1 0x1d2a3bdc77b16a5 0x1eea5a9c6ad07c6) (w 0x110c2228b5306aa 0x1cf403686928f77 0x1d345a4857696d3 0x4841d780c49693)) (q (w 0xbec3014b6b8236 0x2dbe336885896db 0x234a4d6c3a51359 0x6b43cc4b7189aa) (w 0x18841ab883496e7 0x340048aa6906b 0xd641ad89ac954f 0x1f4c48987c50cce))) (q (q (w 0x1ab24d6c4870f96 0x5742614b7586aa 0xbdc4b589ce96ef 0xf5c3ac4b798526) (w 0x237c3b44b7b8d76 0x25c16c803696fb 0x2b3c34e40378122 0x2a6e0d18a9a85b3)) (q (w 0x2ad2034c1d300d1 0x10e42374ab581b6 0xce621b83388873 0x24ca237c42f160d) (w 0x29fc43649338866 0x23de14888f690db 0x287a4ddc45f1375 0x11842684a1f82e2))))) (q (q (q (q (w 0x27b60ab89ec89a3 0x22221bfc46b06fd 0x5cc272415782ae 0xcd621b833489cb) (w 0x2b7200ac1550029 0x10dc45644338866 0x179612f85e4886f 0x259a272c1e109c9)) (q (w 0x16fc5bc442f885e 0x22b61ab833a9113 0xe641d38293060d 0x8243b4430790f6) (w 0x71e0e38ac692cf 0x176c567c0f90dad 0xa843b24add8bd2 0x1d9a583c3c1141a))) (q (q (w 0x1d9256ec5e915ba 0x21b25bcc6d501f2 0xf543af44ab8956 0x21b61c783fa8ebf) (w 0x1db24dec9bd0531 0x1e0a4b3c76512ce 0x1d62375c6eb07aa 0x2bca5bfc79d07aa)) (q (w 0x2bce3cf86bb04be 0x161a5c0c14f15e1 0x1dc51c4587898a 0x8dc23087d49473) (w 0xd643d787b10476 0x1fdc31a827d0412 0x19fc33c85e30c9e 0x2caa33cc4870f96)))) (q (q (q (w 0x24c57580331326 0x264c59882988fab 0x1dc3ea836506c2 0x14a43e247d580b6) (w 0x19e423083db135a 0x18d41ad82090f5e 0x1f2c33f87df0c9e 0x9b40074529890e)) (q (w 0xcc4c98b2b023e 0x1f5233cc0bd0062 0x3fc3f447af829e 0xe1429047c58212) (w 0x1fa60a7811a8fab 0x24a598c42107f9 0xa3c5444b838066 0x1545184a898736))) (q (q (w 0x2a2654483c89463 0xa625c2c23b04f9 0x70c50f46f38de6 0x153a5c3cb711166) (w 0x5740b4815f1166 0xd7c3794b8982c2 0x178c4ec4b8b8526 0x70c5b849d98f96)) (q (w 0x15f45814b8d9166 0x2e3e12f85749607 0x148a1a2c8a30689 0x1a1a5c8c0b70172) (w 0x28e2343c147028a 0x1ed44024a3986ce 0x4fc3164b938de6 0x2e560c181dc8c5b)))))))) (q (q (q (q (q (q (q (w 0x109a5cbc44b1531 0xadc22b4b998dfa 0x1417d88a90c06 0x13042d881ae9737) (w 0x218c3074b9d8a02 0x1f5629d87d4973f 0xf225d0c04f0691 0xe0c4a04ba3870a)) (q (w 0x2e9e1d580ee974b 0x11d2523c109148d 0x11a427e49b99372 0xb4c15e4ba988ce) (w 0x2a540b08ac49757 0x13c524c2b31492 0xc041fd4a958692 0x7c0c449219242))) (q (q (w 0x126424082dd10d6 0xb760c087f8803f 0x1e2a5d6c07f0265 0x28f25d7c71f05ba) (w 0x2ae40b04bb181be 0x59452a4bb388aa 0x42c4e24bb582b6 0x18e631c87a6938b)) (q (w 0x242215ac2b513c1 0x2b3424b847d0322 0x2ee616883c6976f 0x2a822cdc59b04ed) (w 0x55a5ddc94108a6 0x31a5dec1ab034e 0x31e07780f30426 0x1f2a5dfc3250975)))) (q (q (q (w 0x6b435c4bc1806a 0x1d3421b876e9787 0x2df43b34bc58f32 0x9401183cc96fb) (w 0x1ac4416889c804b 0x2f1e01282bc913b 0x1ab45a981431225 0x17225e4c0350d1e)) (q (w 0xd43a28acb035a 0xd409a84449797 0xd40a38444979b 0x1a3e0a3868e979f) (w 0x97c0a388df0d35 0x1a4e0a3869297a3 0x1da25e9c1470d31 0x98c52d49e393c6))) (q (q (w 0x1f3252dc03501f2 0x1b7435186c70466 0x92c46f4233806a 0x186c33884b5086e) (w 0x1a043e387cb0c8a 0x1ae246fc035098e 0x97c5be4bd5828a 0x2f5e01a891296fb)) (q (w 0x215601a8b1f10a9 0x97c42a4b1f81f2 0x29ce2328a7297b3 0x23d4577807502cd) (w 0x22162808329110a 0x2f6e146828f084d 0x2b2423c81b91679 0x22140f181e11796))))) (q (q (q (q (w 0xf345d8874109d2 0xe9c213832301b6 0x1a3c0a286ad1322 0x2f6c2158533026a) (w 0x12dc4b083ee8373 0x176417281ad0c1e 0x13a601a86411032 0x4b40fb820b15e1)) (q (w 0x1bf41e4852102c2 0x23d41d383af075a 0x29fc4428323084e 0x17665d88bdb0856) (w 0x159c320c147162d 0x9dc2ba82270a4a 0x2f4c27485e30ce2 0x2cf2274c25f080a))) (q (q (w 0x159c53a8b4d01b6 0x9dc2ba82270a4a 0x20663e585e30ce2 0x1764442c1e303c2) (w 0x6e4215840509d2 0xd4299813504be 0xd412f88848373 0x4d40dc86930bb2)) (q (w 0x6e621584050a66 0xd5c03688350889 0x14e44a544e9806a 0x13f40e08b228bb3) (w 0x109c19484c10a02 0x2ea45ed83a71486 0x22165d88bba906b 0x14042d881e31031)))) (q (q (q (w 0xc8c194831d106a 0x101444283a7084e 0x97c0dc8bdb0856 0x6e601a8533026a) (w 0x1b0240cc1a515a5 0x245c47983731322 0x1dbc20287990e4a 0x20d601a81b90e9a)) (q (w 0x26ac26088190f21 0xe9c52184270652 0x2f6c41a8725110a 0x6e601a81b90f0e) (w 0x1e1e51f8bcf0d41 0x1d3451f87530d41 0x60423f4753806a 0xca45cc447f806a))) (q (q (w 0x14ba40cc9ab08a6 0xe8c1a78351040a 0x24dc3e885ed1096 0xd42c5867d085e) (w 0x1b1619186c4906b 0x2216191832911e1 0x1b1618e85b10d89 0x237a47ac25f1691)) (q (w 0x237e36c86d705ca 0x2df24b0c8671379 0x2f445e946738ce6 0x19f442587cf0fa2) (w 0x26445b349bd806a 0x28fe48b84c706e6 0x1e4c3cb843313a9 0x29fe2bb84610df6)))))) (q (q (q (q (q (w 0xdcc3ce899115e5 0x15dc53f8917098e 0x189447a8b1d04be 0x19f43e385ed1096) (w 0x19cc20280350b16 0x19ce01a81b9080a 0x4ca53fc263163d 0x524578c3cd178e)) (q (w 0xbb2579caf301b6 0x10cc29542ed8dca 0x10ca295c6f70867 0xbb429584870f62) (w 0x25041b983ef0502 0x133c296846101fa 0x2bcc4e88035099a 0x21542bb857501ee))) (q (q (w 0x212c30c858b0bda 0x18d43e386250cfa 0xbb612f80350cfe 0x1afc219c0db15e1) (w 0x215409a814501ee 0xbb401a825f130a 0x10142158bdb1032 0xbb633984af0372)) (q (w 0x1d942f9829f05dd 0x133c29689ab02c6 0x15d41438353098a 0x18244e889d50aee) (w 0x19f43e385ed1096 0x1cac25784050b16 0x97c39e86ed0ec2 0xbb43b68769006a)))) (q (q (q (w 0x20d2143c1b90ce6 0x15dc2838793147e 0xa7e01a867d1096 0x4cc176c0750ca9) (w 0x51435c80db1392 0x52c14f84c7130a 0x212c12f85771762 0x237c4de80350cfa)) (q (w 0x3dc42588f5163a 0x10145ec867d14fe 0xd414385510372 0x2f6c47f429f9032) (w 0x14741b989170eee 0x23d412f85750a4a 0x212c202828708aa 0xd40dc829f0cfa))) (q (q (w 0x23fc28b896a85df 0xfbc21382df052a 0x10144a08373074e 0x2f6c177867d0c32) (w 0xd40dc8287053e 0xa7e05987fe850f 0x1d9a177c96311fd 0x101440c83550ca2)) (q (w 0x97c0dc87690e7a 0x944a84353850e 0x20a406d83cd057a 0xcac44a81350d26) (w 0x25041d384270646 0xd545ed8353080a 0x6e414387690e7a 0x9f41168724850f))))) (q (q (q (q (w 0x2f3436086290bda 0x1d341aa81350292 0xcae01a898a857b 0x51409980db0d81) (w 0x18843c3808700ea 0x208408082bd0656 0x1e641728bb113be 0x1d34202842b1032)) (q (w 0x6e4143879f0ede 0x1b0407b8432857b 0x186409a814507e2 0xd4202867d0fa2) (w 0x2f6c4a0835506e6 0xa1c3cf874d0ede 0x13020dcc2bd0372 0xd543b44287835e))) (q (q (w 0x6b440142bd8e7a 0x1d1412e8137047a 0x1d2c59086cb0d5a 0x245c53186d68657) (w 0x2ec45504353806a 0x19f430c83528857 0xabc00f4353806a 0x1ab411e89788867)) (q (w 0x133e01a874b0d96 0x11ba06ec2b101b9 0x94c1b985dd0c36 0xcac12e81ad1322) (w 0x1cf459086cb0e8a 0x974406823284a7 0x1b3a119ca7504ee 0x26441b98353169e)))) (q (q (q (w 0xca427e84850466 0x10145e085e30646 0x9743634233806a 0x32453a8add0fd6) (w 0x1f541e4899103d2 0xd41198429074e 0xdac5e4423384a6 0x264c1578433134e)) (q (w 0x1ae2129c4050e82 0x245c3128797126a 0x244a195c0350f8e 0x14ae1958035105a) (w 0x11940b7846713d1 0xdac343852a8a5b 0x264c1578433134e 0x25841b982530a5a))) (q (q (w 0x8cc2118425080a 0x1ac5b142538372 0x10ce0a480db0266 0x14ae5a989390d59) (w 0x17341f880f70866 0x1cf433e858b0c32 0xcaa219c035080a 0x245c5ea432b880a)) (q (w 0xcae202889d0656 0xac409982ed0d31 0x11144c980f706ae 0x1864312877707e2) (w 0x101433e87c7122e 0x2bb438a452d806a 0x177601a852d0eda 0x2f4c09982b105d9))))))) (q (q (q (q (q (q (w 0xfc43bb80f71326 0xbb601a8405122e 0x1d9438a81ad15a5 0x18642ee82ed0ece) (w 0x52406d83cd0cfa 0x10ac1b984330656 0x6e4119825308aa 0x1b2a119c0351762)) (q (w 0x1eea129c035169e 0x10ce01a87c70c4a 0x10cc4c8837306a5 0xd412989e304a6) (w 0xa6c3d686d88867 0xdcc21b83c701f2 0x1f1c1a986190c12 0x10de01a82e50cfa))) (q (q (w 0x10dc1b9899117a9 0x4fc367435386a6 0x94c2198353086f 0x1cf423786ca84a7) (w 0x8cc202825286a7 0xabc4d3852a84a7 0xd420287411326 0xabc4d38bd48867)) (q (w 0x1ddc3c98993010e 0x10143e389170c4a 0x108c4b08373006a 0x2272219c433084a) (w 0x1d8c4c982af134e 0x94c11984050866 0x14a43a544338372 0x1b9a294c0350e8e)))) (q (q (q (w 0x269c09982b100ea 0x1a3c0a286ad01b6 0xfc407b8529026a 0x1d0c4c9867d0c32) (w 0xd42b784050e82 0x14b430c82ec8a53 0x36c1e680350cfa 0x6e4294832b0292)) (q (w 0xdcc12982331762 0xbb621984550856 0x1a4c08b80750125 0xac43e8880f0dde) (w 0x52406d87fd05aa 0x22744c989a706aa 0xbb43b1873d0ed2 0x10145d8823304a6))) (q (q (w 0x3ba119c0350372 0x2d3a06bc0bd01ae 0x2afc14c4253806a 0x277c2348329135e) (w 0x133a176c9ab08a6 0xcae01a8b211412 0x10a2215c4d51349 0x26ac2298329135e)) (q (w 0x21c37986d88867 0x1864312832b14c6 0xa54191867d0f8e 0x25041b983a70852) (w 0x28ca195c035080a 0x21c3b444cf851a 0x17ac06d86251726 0x8bc4e082790d62))))) (q (q (q (q (w 0x1db4367871504ba 0xa54202832b0e7a 0x25041d384290646 0x6e41198433099e) (w 0x7dc28f4295806a 0x264c0ba846508d6 0x272c4a189cc8657 0x26a295c03509aa)) (q (w 0x3cc08b887915ca 0x36c019880f0137 0x14ac3dd87cf0292 0x1f443e3834d0c4a) (w 0xcac01a8425080a 0x6e414a82331762 0x22141d38428822f 0x20bc4d584cf1282))) (q (q (w 0xd543f9429589aa 0xd4c36e86d90daa 0x1f1c327861b14c6 0xdcc21b80350f96) (w 0xa5421984cf1282 0x6e41198117080a 0x78c07a8686852b 0x9bc54f81990336)) (q (w 0x10ac4e6826d0232 0x254c53982991396 0x108c212813509aa 0x66e5d8832a8233) (w 0x1a1c195c05b0c2d 0x26444f5813105a2 0xed41e483c70bde 0x29d413b4353826a)))) (q (q (q (w 0x6bc026813301b6 0x45413782df0982 0xdcc4e683ef04ae 0x109409a840506a6) (w 0x4ca08ac035028a 0x36c0c0824d03be 0x1e2c5b3871f175e 0xfc44a280f70f3a)) (q (w 0x4541b984c50a52 0x2ec4202814506a6 0x186c3e5864f0bc6 0x162c2eb85cd0f8e) (w 0x4640cd82ed026a 0x8cc0dc8117052a 0x26c0774115806a 0x1a4c06d80330ffa))) (q (q (w 0x4640cd81151052 0x4d411981b9052a 0x36c121409b822e 0x11e42ef83cd0422) (w 0x21443ff88590faa 0x2ec429a89110ac6 0x11543ff851e822b 0x214429a8bb1022a)) (q (w 0x1ffa08ac1b90136 0x115447c851f0726 0x214408a8993093a 0x26c29a856312c6) (w 0x84413841158372 0x14d426785df1486 0x45e1d3885112c6 0x1a1c01a87cf0fa1)))))) (q (q (q (q (q (w 0x84c080811b00b6 0xdc4121816104da 0xe4c4d380e10252 0x264c25082d30f6a) (w 0x45458c88f9022e 0x24444b18851080a 0x6e404d85350ac6 0x45653a827c8137)) (q (w 0x250208bc03512d1 0x8b43584119874e 0x1d2c57687108337 0xd442041b9806a) (w 0xb941aa879283bf 0x8ce01a833f067a 0x9c63c581810e3d 0x19fa14ac0e90235))) (q (q (w 0xd457642ed806a 0x10ce09f86d886a7 0x23c2294c0351229 0x14ae42784d510fe) (w 0x13f2296ca9f16dd 0x46446245dd8946 0xef208cc09b1282 0xd422343bd806a)) (q (w 0x110e01a8442888f 0xfc21f9c03507e5 0xd41f743f1806a 0x111601a844487df) (w 0xf02220c0350881 0xd41e143c1806a 0xefe01a83be8787 0x1fda1fac03507e9)))) (q (q (q (w 0xd419d45df806a 0xcf601a833c8677 0x168219fc035067d 0xd43f545a1806a) (w 0x19ce01a87d68ca3 0x19f22c5c0350b15 0xd43e3467d806a 0x1a0601a86808cff)) (q (w 0x249234cc0351369 0xd41c046cb806a 0x1b3e01a89b28703 0xa9a2fec0350bf9) (w 0xd42e542a7806a 0x1bce01a87d28b97 0x1f22313c0350c4d 0xd44794787806a))) (q (q (w 0x1eee01a8a6e8f63 0x176a3e3c035106d 0xd457d45db806a 0x17a601a85e88f93) (w 0x2262329c0350ca5 0xd445747cb806a 0x172601a85c88fa3 0x2ca23e9c035102d)) (q (w 0xd433a47d5806a 0x83e01a820e8ceb 0x220a3ebc0351359 0xd458347eb806a) (w 0x1fde01a88ac8fe7 0x23a23e6c0350f99 0xd44ae4803806a 0x203e01a89be901b))))) (q (q (q (q (w 0x1f7a40bc035161d 0xd44ec47df806a 0x15e62508578806b 0x15fa40cc1990c65) (w 0x18541e0482d89ee 0x103e2078a5a905f 0x20d626c85b10a01 0x13d427981bd1375)) (q (w 0x209e4138444906f 0x252c59382150a99 0x210602d811c8a9b 0xf761ee83e10bed) (w 0xcf2121c2150485 0x204422343e18536 0x111418c84f290ab 0xd661ac86210c9e))) (q (q (w 0x15ac2b384a11451 0xd3c20484449107 0x12a63da84a8910b 0x76240cc1c11031) (w 0x138c543418d831a 0x22762a0894a9133 0x7364ac81cd1245 0x1ea242ac85504f9)) (q (w 0x26ea456c1ad140a 0x6340c248af831e 0x8a412c8276831b 0x69c0d5859302c6) (w 0x7740ed817b02fe 0x162c462c5ed0b9a 0x23a6099806b11bf 0x1df4479c09d01fe)))) (q (q (q (w 0x1b6c39087030e6a 0x187a47ac135027e 0x3ba47fc07900ea 0x2f0431049118226) (w 0x24561a689138882 0x13f433484850abd 0x24d63008092924b 0x1dfc07780c1021e)) (q (w 0x24c2e285849273 0x2444077810f0222 0x176c1158bbc8b8b 0x1e8c12f87fb0cea) (w 0x2f042f6864f0b8a 0xbc49c879b0b16 0x3dc080861f0026 0x1df447a88ff0266))) (q (q (w 0x51c34e87210e6a 0x51435e813f0db6 0xb1c1e045c5826a 0x13cc4fc897b07a6) (w 0xe7c4bd42c789ea 0xd6c2bb8575077e 0x8ac163843d087e 0x185412f87fb0452)) (q (w 0x162c2f6867f0c4a 0xb1e5e086710c9e 0x89c117856b0f41 0x96c0f7888a91eb) (w 0x9dc110822304b2 0xd5427a848511ea 0xb1c3d187af0e92 0x2f042f685d70c9e)))))))))) (q (q (q (q (w 0x1cd43be877f0b16 0x36c3ad80c90e06 0x4040a3869d0072 0x1af406a80d90c3e) (w 0x1e6c09f86db028a 0x1c0e18085ac858f 0x1cd607380c11269 0x108c4c986011705)) (q (w 0x179c26289248f37 0x1e8411787fb0bca 0x179604980eb0ace 0x18dc3c6848514b1) (w 0x1e84340894b13f6 0xd9c48a874907aa 0x1e6c2e387a30bca 0x1cd408e811b080a))) (q (q (w 0x1d6c02d8101058e 0x36406d88ff0c3e 0x1a7439085c501aa 0x4fc0a386bd0db6) (w 0xb1e09a877f028a 0xfca2e2c3d51225 0x1dc5a045e585ce 0x187e5e085e28bcf)) (q (w 0x4723adc84b0cf9 0x1b2a3d7c05b0202 0x18641f7488b835a 0xddc29446118c22) (w 0x23d61a687aa8c33 0xc1247fc37707e9 0x1240344911863a 0xafa034c347012a)))) (q (q (q (w 0x248c28184e10942 0x160204ac2310a02 0xafe04a84f90ac2 0x258c422857913cd) (w 0x244e44f856a8af3 0x24563b3860f159d 0x158a492c0830265 0x24e64a5893591f2)) (q (w 0x250e26a8451140d 0x13da4a8c4e304c1 0x138c50744f78a82 0x251c4f2845092bb) (w 0x11124b0c4a310ba 0x9f42f5862511ae 0x1394570834d0d1e 0x227456484e3039a))) (q (q (w 0x89c4a5854312c2 0x27dc41945eb964e 0x3c006800909c2 0x228c0e68959153e) (w 0x258423585430bd6 0x233a2f5c94b113a 0x1dcc225867d1186 0x227c2a18ac30c66)) (w 0x15ac2b184c509c6 0x20ce42e880509fa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,3033037474736217297268485768767508926985019406),(15,1085494517749588166),(18,14429577351),(22,1139544861982433437),(26,9335043359741414146080),(27,435805674616520401644369838214),(37,114363102093451),(51,1753174),(52,586846450401634976841080094856),(61,1040445877024596103),(66,1085497268139139241),(67,1585329197416046624),(74,626472924402985975673557475504),(77,1094496220117393614),(81,1085497268072161446),(82,1121528813870399654),(85,544757697290793403921059741836),(93,14161445043),(99,64078972100324597892792456),(105,20267245606),(107,7932820613957418115208),(110,118210990121095),(114,1040455773166624902),(130,1414199006162493482),(131,1058466873409249419),(138,175938504687648),(139,4026990624),(140,8486497689285240144072),(147,981868841540862042),(149,8634058074443668545626),(151,255045873673483131460744527882),(156,8412701699742960402574),(157,21475074065),(158,68915413320611903751454753),(160,1693419988130127897),(168,80273610948643),(171,247607957162471252242194317318),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,194621209362531),(194,6125540270295956658545212006924322),(195,623993417178057513059625566343),(196,11275657350),(198,6125540270296067348021251699720226),(203,127008761233542),(205,981868287690743863),(212,17780452892580513814275791073520713762),(215,11544125578),(216,15704883371),(217,15704875146),(219,50180385245267462592221979176201240582),(220,136353266909216),(223,15680218884401243963404),(227,1067478468093370536),(230,1121528813870252205),(231,623988277693590458920372224148),(239,6912663566),(245,13651113095330943262770),(251,12081062034),(252,1666466566462398514),(253,1139544311153205436),(254,1139547611231649980),(258,14020966716625668972576),(260,1657391190910009447),(263,63225945579546),(269,1089992620221554834),(280,1139543212648169648),(281,100954161428869262558674958),(282,175925417476121),(289,134702590918808),(297,29),(304,1121528814205796553),(306,123616354679154344234074141),(307,309515236398254127625273671714),(308,72845418363038630533013646),(309,136905574211810),(312,131956831289383),(323,1062978718233100426),(325,14942313105852063088706),(330,465521373494125413362618785932),(335,12416606359),(339,846849518089030855946956030024),(346,14430101639),(350,1080983771161509969),(351,42041886283446800654808606618464780473),(355,16241279009),(359,1085494518957547689),(364,1089984369185931279),(366,1396182411850997810),(371,2028466291749516073564784185065478),(373,12175256455500821782538),(374,420),(375,1121530463741853896),(387,599233709255209296722970951818),(405,515043206305909274460646654091),(406,13651113095330339184727),(410,7890714018136336801458602056630287),(412,12322906976431257542726),(413,1504246261309063182),(414,1504246261309030414),(415,1504245711217672206),(418,8892357580805170086086),(425,8120623136),(428,226506979254304),(440,139104933011682),(447,76473598089726430331855014),(448,846853145309220565352855535686),(453,132505044328583),(473,9003002017000365203609),(478,1540279456911474758),(479,1540279456911474710),(480,1540279456911376406),(481,1540278906820018198),(492,129207784546474),(494,15052993573043099418649),(496,1504311682318065678),(503,1558296054712647754),(504,1558296054712647706),(505,1558296054712582170),(506,1558295504352788506),(512,990912328102002771),(519,562999986166775837),(521,14942425704639981224002),(522,71032804635591001771688075),(523,2515266406971510306941989988876316),(524,1139544312226996437),(533,1139543212648112304),(534,133605361377430),(535,68727262109756),(536,1504258906229694481),(537,131951865233441),(538,12618090910408166268998),(539,119857237147681),(540,12322888959833724805134),(544,193520221225040),(545,193520221224992),(546,193520221159456),(547,193519952724000),(550,194620672491619),(551,194621209395299),(552,16242262243),(554,15705358563),(555,16242229475),(556,136355885326525),(567,190221619183645),(575,56628540162062),(584,13282160193960348811304),(585,13282196222757367775272),(586,891425031574052344718489354278),(594,7416311777694326096017),(595,136902688047273),(596,8855486620552029077654),(597,623996742093032377854448730280),(598,1117024664621220008),(615,121510666248348),(616,307042076882487431396084695084),(617,13429788193594314154028),(623,1058470171004977307),(626,1121528812594897041),(627,76473745650166568704188588),(628,414374601393700881),(629,1135039063399170220),(631,1657386792527921231),(635,9335174030111306064081),(642,8892393620597372199057),(645,114852565067372739238002739),(652,136904701452472),(653,136353804386393),(659,14020088512500852293692),(660,50583642456090),(661,76473708761182573486997692),(662,76473745663674068514472104),(663,297140974714950986839901093940),(664,13724936101522781667380),(665,1024032),(675,9335156008563756302517),(676,9150688575525389566132),(677,1117027414004367540),(678,9298280542513911357651),(679,9298276039463032750258),(683,13577348635933522133049),(684,206716307021912),(687,1693419987324821559),(690,1121530463137374361),(700,9335174030110232371407),(707,1139544860908814445),(709,432),(710,14351864145614343323654),(711,8671005660219421343883),(712,14315123789751604543522),(713,14942159955973048975366),(714,15089733908562725388294),(715,15089887040847405711394),(716,3449143),(717,24763662392),(718,2810167),(719,3547451),(720,37782916774058281973399612),(721,1139543212648267957),(722,3186959),(724,3318031),(726,139102919409821),(727,3186967),(728,129206173704365),(729,14499591230488700059682),(730,14647165183078376472610),(731,14794739135668052885538),(732,3187043),(733,1914089222441812010),(734,990912324880752787),(735,1085496717980950733),(736,3285347),(737,117657945956491),(738,66526628208720),(739,134706416558269),(740,344102),(741,827016490278240978391219650574),(742,3547439),(743,3383607),(744,1121530461661241528),(745,990912328639307915),(747,3547447),(748,1121529914053157045),(749,4026941466),(750,1121528814205796521),(751,1855549574514081824),(752,80273610948709),(754,470967413034733159802024464445375066095622),(755,62871780292669494613074056),(756,7181140018),(757,1139547611097522254),(758,3547457),(759,14430126215),(760,2028466291749516082574179912728582),(761,3318091),(762,9298276039463033012434),(763,15052993570294320398402),(765,156547503123609431374476603121202731696160),(766,454634856505781752285016908601761049657410),(767,12212194965348715659298),(768,1085492868750647441),(769,129207784521866),(770,3383631),(771,481935193277063182),(772,3514703),(773,3187027),(774,1035908187906162790),(775,172630506700850),(776,1544785255830536266),(777,3449175),(778,3514711),(779,62871485144761566481203340),(780,517964540790104090),(781,3514715),(782,62871706699349633019265160),(783,321),(785,3121505),(786,3514721),(787,8389017642),(789,1080944184179867760),(790,702641815480746017),(793,1089970077414260850),(794,3449191),(795,3481959),(796,73450766964291902170104012),(800,136349105987617),(801,59380809154574),(802,3481963),(803,13651113095329869389879),(806,1116972981198831736),(808,30790016974870),(809,68727060914256),(810,1053922586415644778),(811,213862662881379),(812,3416435),(813,3449203),(818,114363101438023),(820,3449209),(821,120406858768467),(822,1026919683100868776),(823,995409880751382670),(825,66528238829624),(826,4026875930),(828,5132014178744612506526785484234889),(829,76171219020309195453202601),(830,416),(831,428),(832,424),(833,4243215057748501389391),(834,175925618802717),(835,10201727009),(836,10470162465),(837,9003105606939157643476),(839,113259361976353),(840,1094503917571063974),(841,119856431841313),(844,8296332496021207130562548075782162),(851,684627416971264024),(866,1085496717645291693),(869,3355787290),(870,72845455256526777952116878),(871,1504253408134668358),(881,80273610948662),(883,927821796849270862),(884,139104060121269),(885,9150548929847785488473),(887,981864992377716826),(889,5906235424),(890,1094503917638443174),(892,9187519005579833606328),(894,133605831188693),(896,133605831123122),(897,1139539913039126667),(898,8634058125577939419334),(900,9335151511563212128460),(902,1135006073687965820),(905,1515552),(922,40047618158598491807209221849269518476),(937,12323560061603440197706),(938,1548320),(939,626470506366937860168507170961),(941,381),(942,931043344219167655751412285492),(943,1135024762164027481),(953,1035926881885814886),(957,1080962878159519856),(961,1116991675178483832),(963,50583642390557),(973,42041723991979901502487436035754147980),(979,133605361377478),(980,13429788191944845393964),(981,1504246261309063238),(982,1504264403250921542),(983,8117288054694178070667),(984,450585),(985,113813011112078),(986,128107534688406),(987,1040449725315760270),(988,126454307012669),(989,262173),(990,1058459725644046478),(991,129206173646957),(992,1094503917638443206),(993,995415378779332754),(994,1080949132585992285),(995,100953939941839588544659470),(996,563012083009732650),(997,50033148035101),(998,66527433523256),(999,131955220938833),(1000,517972787932512298),(1001,3800421136337516027918),(1002,50032946708506),(1003,2515318406800869481699317691990048),(1004,1058466873409683663),(1005,118211460325511),(1006,139104597278893),(1007,66528037625936),(1008,1026937277300465809),(1009,129758144512043),(1010,166033168457770),(1011,2515288693821595256373964144181282),(1012,56825306493165181198278796),(1013,544997684231733304),(1014,113813010046991),(1015,131951865233469),(1016,138553096110173),(1017,846820508149126327687409426454),(1018,20267753486),(1019,1504245711217238030),(1020,1396182408629731366),(1021,21475860536),(1022,118211527385238),(1023,12416606354),(1024,139104596893867),(1025,37783396492987540009615392),(1026,1139543212648366288),(1027,1139547611231568050),(1028,1139543212648317130),(1029,136905574195401),(1030,458784),(1031,4612208486567603830816),(1032,2892097),(1033,68725584298016),(1034,3481935),(1035,62128313196576),(1036,8929057396574412693618),(1037,1085494517279621265),(1038,2842939),(1039,3416379),(1040,1134987379708313724),(1041,1040449725382910154),(1042,1139531116141191322),(1043,50582904078368),(1044,119856968712225),(1045,3481903),(1046,9335174031760841998545),(1047,1932092624492609558),(1048,125908511481958),(1049,9335174030110970659024),(1050,1085496716772851885),(1051,61146921975063847792725458119500824610),(1052,1139547611231781052),(1053,1035891143395270710),(1054,16980418780),(1055,3088727),(1056,66496823744058005491163275),(1057,1657461567976308849),(1058,1139536064883155144),(1059,136353803870262),(1060,2892119),(1061,3416445),(1062,14315123807345938333762),(1063,16980418748),(1064,139104933011640),(1065,16309330098),(1066,48383880790048),(1067,120410952876179),(1068,1139547611231699122),(1069,1094504467595583658),(1070,139104933011688),(1071,14351864150563219456006),(1072,1139543210634641553),(1073,16912711741),(1074,133051376877629),(1075,16309330130),(1076,1085495067505434797),(1077,132505111175335),(1078,1094495670428688586),(1079,16711983288),(1080,3481969),(1081,129206173802669),(1082,1058466873409659027),(1083,120410080493651),(1084,16644513965),(1085,8634062630277010899082),(1086,101716705247376),(1087,9335115476167445512380),(1088,126458467663911),(1089,9187564041576040202424),(1090,1585317101915709472),(1091,463901000336613398),(1092,76171255918323485374070989),(1093,7181058074),(1094,16712007737),(1095,1117021357562339383),(1096,1121528814205984944),(1097,936862532081139847),(1098,6174670880),(1099,136349642858551),(1100,1139543210836074669),(1101,1896078671618916402),(1102,1139547611097522389),(1104,1139544862318485692),(1105,1085492868750647503),(1106,1612345298024710199),(1107,129207784136843),(1108,1058466322848465038),(1109,129207784038539),(1110,110024055992072572789678112),(1111,297137347494716231541116469282),(1112,175929981067296),(1113,1139543212648317098),(1114,139102985822269),(1115,1139544862318485724),(1116,3121495),(1117,1666395090623021111),(1118,1878064824006098994),(1119,1414193508939915290),(1120,1630362445917413455),(1121,3416427),(1122,130869909619366164330332174),(1123,1103514963975757970),(1124,1139544860908757149),(1125,166031557738513),(1126,139102985756733),(1127,199018853261410),(1128,1085497268072218825),(1129,129758144512172),(1130,8892398125847945208020),(1132,1058466322915647630),(1133,1058466323049865370),(1134,1139547609218121885),(1135,3689646082556168388622),(1136,136349911293980),(1137,1040445877025054862),(1138,9335151509361906786461),(1139,1094495120404332698),(1140,396187361749850469554123456530),(1141,1085485721589465289),(1142,990912328974876819),(1143,120410617782426),(1144,74962293209726508034818248),(1145,396188268444426868400926941218),(1146,1504317179809054790),(1147,1135044011537080521),(1148,1049465171444646094),(1149,1135043460169924701),(1150,16710967353),(1151,12765664862997775466522),(1152,1914089222441615402),(1153,114363102445719),(1154,133605831139541),(1155,1135044011537268948),(1156,9298280541963685331113),(1157,1094501717474189519),(1158,1094498968963555482),(1159,136905573867689),(1160,995415378242396298),(1161,1121528813937361065),(1162,777497074875149304400747839515),(1163,481935743771099215),(1164,68725584314442),(1165,2028466290842674116885172300431366),(1166,127007620407462),(1167,1099011915513651410),(1168,8117553796213143863435),(1169,1121528813870252208),(1170,62265583361893805205831814),(1171,175929980878873),(1172,564565645462391544464620978314),(1173,900821639964467334),(1174,1139539913509396685),(1175,1139539913509298381),(1176,1396179110161997862),(1177,1585333594590093344),(1178,9187577553474702426318),(1179,68725584363552),(1180,9187577559522016379086),(1181,114363102478471),(1182,62128581705807),(1183,1950088878576943126),(1184,1035946125889749192),(1185,9335174030661330510055),(1186,202317723697231),(1187,136904701657257),(1188,8560329705974331457736),(1189,136905574195431),(1190,1139547611231781084),(1191,129758143275051),(1192,9335174030109359808685),(1193,8707921672962785788108),(1194,12322934004626561294410),(1195,127008023134415),(1196,1121528814205984976),(1197,175925551693849),(1198,1139543211641249949),(1199,1121514518809747640),(1200,1139547611097522345),(1201,2040037),(1202,297137346941367964621597106216),(1203,111230326070596813047300186),(1205,9298240006267967611082),(1206,76171182131347190535807180),(1207,1139539913106628796),(1208,1540278906819895321),(1209,131955220422710),(1210,76473450479738995181469900),(1211,6789217058629136621704),(1213,2535581007851665260734022372622370),(1214,626472924366164552817562976456),(1215,76473745632148873740386504),(1216,75264524642109967228846280),(1217,16711065657),(1219,815237854485643400),(1220,9335169527061367455956),(1222,1062978719844114637),(1223,931039717331005828323848421448),(1224,14430126233),(1225,1139536064882999453),(1226,127558852329543),(1227,175925887434777),(1228,1089990971021230278),(1229,1085494518957547718),(1230,84122774093878),(1231,1666456664482406450),(1232,8966203116541158547657),(1233,132506990485703),(1234,132506990485680),(1235,14430027929),(1236,623996742166823858302160109778),(1240,1044962121573015718),(1243,1612416773058781222),(1244,13208837113166275862566),(1249,8966104026352293486731),(1250,129207382007947),(1251,127008761258150),(1252,127008022642823),(1253,9335137998014275797193),(1255,8929215044004330766538),(1257,76473745663678469782593736),(1259,199026839224427),(1261,1026942225773822109),(1262,136904768422005),(1263,15503908999),(1264,14430027911),(1266,1139547611097555113),(1267,1121528814205788361),(1268,127558852821160),(1269,5608490317826732245016),(1270,3689646082557309444135),(1271,136904768807138),(1272,1085496718383489169),(1273,1085496717980852429),(1274,1085494517682217105),(1275,1121523315976560841),(1276,1585335794150318160),(1278,76171514204273961842016477),(1279,1135044011537342665),(1280,14020966784797604806688),(1281,175930249510944),(1282,21475860512),(1283,136905372786914),(1285,9187527986388124172342),(1286,12618090910408166268950),(1288,1139539913106366621),(1289,1139547611030405333),(1290,1396179110161997846),(1291,12416606363),(1292,130306826453197),(1293,8412701700842472407194),(1294,53199119357155448965939336),(1295,9335169527061702738093),(1296,175925551767584),(1297,1121529914053189863),(1298,1044962122311327951),(1299,8670996655768945770638),(1301,1103511116020621519),(1302,8412701696994047139994),(1303,1089990971021189321),(1304,114363102224523),(1306,1121530463137849543),(1307,1950160347168391206),(1308,1085496716705276043),(1309,1121529913046376658),(1310,133605092409491),(1312,12685041810),(1313,1026942225236975816),(1314,98967590600758),(1315,120960977641619),(1316,1040449725315235974),(1317,21476384800),(1318,1711436585662898236),(1319,9335169527061703000269),(1320,136904701190297),(1321,1067478470241165512),(1322,9150666051479267508390),(1323,720662262109593742),(1326,139104932528309),(1327,1139544312226742453),(1328,1950089428668301334),(1330,116009685147786),(1331,118211392749703),(1332,29058629664),(1333,981899631557959818),(1334,86322065752118),(1336,1053911039865626678),(1338,16644243513),(1339,136349576011830),(1340,1094503917571096746),(1341,579421832554398342737652990090),(1342,1711436585126035485),(1344,139102986313901),(1345,120960977551507),(1346,71032730812578762820239498),(1347,1085497266528559277),(1348,599232500292500697545736077446),(1349,8523422699330979070151),(1350,9150639029324163661929),(1351,968388282986668167),(1352,9335079442422691332250),(1353,29059014670),(1354,69823399119559065517736070),(1355,941365585442832528),(1356,13355924648408021327914),(1357,128103306305670),(1358,98416425255046),(1359,124806650757288),(1360,133605831098514),(1361,1094498968963571890),(1362,1094498968963571858),(1363,1026919682631073959),(1364,133605361377415),(1365,981902926401323098),(1366,127008023109782),(1367,13208332681419566997559),(1368,6789122481387425939603),(1369,7933059319581545537686),(1370,118207634554904),(1371,810742502202212376),(1372,127007553347719),(1373,136903225057464),(1374,118207768813703),(1376,491576),(1377,1053941280395296874),(1378,1040455773166624934),(1379,1026919682631098536),(1380,927840490828922958),(1381,126457662259239),(1382,1121528813870399656),(1384,15703916587),(1386,136354877866023),(1387,626472924366146538417979588777),(1388,1094495120404390089),(1389,1396146123604934675),(1391,5111707026057354508643886771110033),(1392,1121528813870096557),(1393,166041961152526),(1394,131953811923116),(1395,1630371792169033826),(1396,12081062027),(1397,72543223797119520225738892),(1399,8744693534779314937998),(1402,1121524407836917814),(1403,1058466322915647623),(1404,139104932503705),(1406,1139539912234213546),(1407,1085496716705767594),(1408,8966135553199758000274),(1409,76473450448211049077776560),(1410,139104933011625),(1412,491552),(1413,921139219441970303187357696050),(1414,1044962122311016615),(1416,76473745672688417816322255),(1417,4125806661722910743014263376384913609589063714),(1418,33798608172834084806772845579529702251787645681698),(1419,136349105987600),(1420,1139547611231772903),(1421,1135026962529230864),(1426,166030349656078),(1427,136905372786872),(1429,76472675437228434505547921),(1430,1134957139782451232),(1431,66498483964537087903039633),(1432,1139531116342124698),(1433,66196547657538609962229900),(1434,55617266144289887205113992),(1435,76472675473257231524511897),(1436,136355146301483),(1437,9335174031210683146397),(1439,2434178864865653283477311055216692),(1441,193138594659002634868287946758),(1442,136905506594969),(1443,13208332681419566997542),(1445,136353266909241),(1446,1116991675178483769),(1448,1139540462795194525),(1450,113260167282721),(1451,13651108582384393183287),(1452,1135035763588415581),(1453,14942272563556993163270),(1454,1026919682966642856),(1455,1049464069583937707),(1456,73450656238788712510881960),(1458,131957099724843),(1459,131951596797985),(1460,981897978128842767),(1461,465519862336850895076083253388),(1462,1058470171944542346),(1464,1139543212648317100),(1465,138554169589803),(1466,927825093705998360),(1467,8670987639219748421766),(1468,1035947771532460059),(1469,1080981568514555993),(1471,1117024663345430617),(1472,56825306493165181198278795),(1474,175929980952608),(1475,9335169527061703123170),(1476,74962367019223544285446278),(1477,626472622171585122908306514120),(1478,1139543212648317117),(1479,208915598835804),(1480,133605830647955),(1482,166033168121863),(1483,109412029908202684592807978),(1485,8929282597998270988423),(1486,8892393622246639878282),(1487,1414268831929294898),(1488,936862535571259531),(1489,133605092925590),(1490,8486488680436583743688),(1491,7859263322892843270280),(1492,16175112400),(1493,1049465170840576134),(1494,932333094131908747),(1495,11438062316062449205298),(1496,16309215379),(1497,8634098657974585278602),(1498,74962256293718157952106630),(1499,9298280541963685781730),(1500,118211594559689),(1503,1058470171273437386),(1504,413),(1505,128653061349400),(1506,856730678146176996341057290266),(1513,128652524994593),(1514,128653061865505),(1515,6174736416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398072,get4 s2398072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230c23886650961 0x112c176867d0c6a 0x2b0c3b988590c66 0x138c26a8a9f0cda) (w 0x128c2428ba9098a 0x1ac3fa44b19066 0x18d4238829b0692 0x12142c582ed0b9a)) (q (w 0x19b442c86330896 0x1dcc4598655153e 0x3c0068009158e 0x20cc2518ba9153e) (w 0x15043378298801f 0x2b8c03585810b0a 0x12845d486811056 0x20e422b88b31066))) (q (q (w 0x140400781c11132 0x1a1c13e400f8962 0x4c40348bc10bc6 0x264c1d380950792) (w 0x84411385830af2 0xa6427c85430ace 0x2a6c5d484a109c2 0x1a6419800f15f2)) (q (w 0x1ba204ac8450b05 0x25415f87db00d2 0x3c2a185670422 0x3e5d488330942) (w 0x3a034c3770785 0xd3444a400f8bd6 0x21fc27b88a2857f 0x159a258c363109e)))) (q (q (q (w 0x11ac58844f78422 0x95c0a3882689f3 0x20f44278695080a 0x128c042856c8af3) (w 0x264c09e8894810b 0xd9c2bc836309ee 0x15f42bd8085069a 0x9bc3448894810b)) (q (w 0x12c41a68367010a 0x4f626a887e810b 0x214258c4f91059 0x21420284b0810b) (w 0xc6c4a9400f801e 0x70c2c240858976 0x12c627188b30d8a 0x3241dd83cb0e75))) (q (q (w 0x89c23886510536 0x18d42b18567090a 0x1454292837305da 0x196c3a181f10a22) (w 0x3c2f5871105da 0x13de389856c8797 0x1d0442284a116aa 0xf2c3a4456d801e)) (q (w 0x2d5415f43cb801e 0xf2a2bcc42104c2 0x11541b887490896 0x17ac0078743095e) (w 0x2444210856c8797 0x135425d8055116e 0x3c1e587451166 0x24442bc82988adb))))) (q (q (q (q (w 0x15e63a08405063a 0x1774300868f1611 0x161412b81c31592 0x15b42a185410af2) (w 0x1d0445984bb00aa 0x3c1e5874509aa 0x2a7c4728b548adb 0x1ba4250825704f2)) (q (w 0x217429a8839044e 0x15b422b89e510a2 0x178c1e5874509aa 0xf2e2f5800f1782) (w 0x15b627a8bc10c9d 0x15e64a482d108f5 0x1a0440688710aad 0x15f632c867c8aaf))) (q (q (w 0xf0a2eec1f10ca1 0x1d6c2b945eb8c2a 0x19be30a867e8ccb 0x1a0234ac8bd0cf9) (w 0xd9c28046c5902a 0x1d0616f83f28e77 0x140a3a4c9010d01 0x2f408e45038936)) (q (w 0x5b40b881e6904f 0x158c121856a905b 0x20ce32286808487 0x1a02332c4c70cc9) (w 0x227e239883d8c6e 0xd1c1a482f11515 0x14ec38448bd8fc2 0x24061aa844691af)))) (q (q (q (w 0x139a4a4c40d07e5 0x87424a44e782e2 0x25a643e8b26892b 0xd224bcc22f022d) (w 0xb943a4498580fa 0x1d6e3ad85768e93 0x17da187c30f05d5 0x249a4c5c3d107a6)) (q (w 0x3e44a449278bc6 0xa84417867e9293 0x1d6e12f875a905f 0x26ae227818308ed) (w 0x184621a83770c21 0x162a419c833096d 0x6b4419493f927e 0x26be0f886ca935b))) (q (q (w 0x26ce39082c706a5 0x14ca4dac61f1405 0x17224ddc7a3058e 0x6044dec795035a) (w 0xc142158844937f 0x1540e084b10b0a 0x22cc5b884bb171a 0x115c3c689bf09aa)) (q (w 0xf2c19887210efe 0x1564dd89b30f42 0x178c16f86050fed 0x9f4260869d05b2) (w 0x85422888190c02 0x250c27f84fd044e 0x125c5938a071296 0xf2c1988055113a)))))) (q (q (q (q (q (w 0x1e84163877f1376 0x70c25e40559366 0x237437c42d98b0a 0x95c432822712de) (w 0x1e843bf8b09101a 0xb1c29987a31366 0x89c28c89928c0b 0x1814584880d10ca)) (q (w 0x1e8c4d987a10efe 0x161228cc2c70a66 0x3dc090863303a6 0x9540a4849f1326) (w 0x139c35e847d138e 0x167c1168179043a 0x20342e486db04ae 0x6b43dd8b090b16))) (q (q (w 0x1dfc28c84510f2a 0x1e8c4d987a10e42 0x15616380550a66 0x150c14c84a70c65) (w 0x160c4b788dd1422 0x203412b8865044e 0x26cc3d0877f1612 0x26f416385330f46)) (q (w 0x1c8402a878d0302 0x130c3a0876a83a7 0x186c0d2824b0842 0x2c2433f85c910ca) (w 0x6044de81d3080a 0x1e8c02a84570f1a 0x15616387210a66 0x22da0e9ca930b15)))) (q (q (q (w 0xd8c45188451456 0x105617d8414858f 0x16f2253c31b0c39 0xf841e645198162) (w 0x12960a784a48a87 0x88a2dec7e111c5 0x19ac1df4605845a 0x1876176861317ae)) (q (w 0x1b5a034c2a100d1 0x1fcc39e41eb83d6 0x19ae0a28b748c67 0x1a762b383a90735) (w 0x2b143db82ff08a1 0x1402e80368d7b 0x1be616588ae8db7 0x1c861a5831b0691))) (q (q (w 0x25614785410129 0x2a42221c3d50885 0x3a39ec28f0706 0x11a40e3400f8662) (w 0x147629a851c838f 0x1eba3a0c41d149d 0xa5c04a476b8296 0x174e2e98920812b)) (q (w 0x1cf236dc16b0db5 0x2ea44784297852e 0x1dfe427887e8e7b 0x16f23c6c92d1111) (w 0x13842c245bd851e 0x1cd60a787348f2b 0x22b23cdc14f0f35 0xa442de47a18376))))) (q (q (q (q (w 0x160c19488388523 0x1ecc52983468b7b 0xc0e18d83028f47 0x254a14fc29f0a41) (w 0x2d7c27e47af89d6 0xf6426b80850a02 0x73e0e7811e810b 0x19b23d9cae9035d)) (q (w 0x21640fe894d03a2 0x1c7c117879c8f6f 0x1fde04289748fe7 0x20663a588170f39) (w 0x21960fe81d11299 0x35a43fc22f1405 0x14f44644889829e 0x22b615083bc8a7b))) (q (q (w 0x86e1ff821b0805 0x2326176863508ed 0x130a471c06b08fd 0x1bca0e3c4bb038e) (w 0xa6c30841438286 0x18461a3834905be 0x9aa478c3011385 0x58429145398a72)) (q (w 0xf241fe8a9d0162 0x21b41c785ef0602 0xbc0a680ee9243 0xc4414085fc925b) (w 0x2dc40345fd8f56 0x2e8447549438172 0xa62475c2a91146 0x28323cac9930f2a)))) (q (q (q (w 0x207445f49b38cde 0x22c64588796903b 0x7c434a49bb8e3a 0x3cc10980ee937b) (w 0x27060d68674937f 0x207c45f88b50c8d 0x2c1429646478cb2 0x1db40a086b08cb3)) (q (w 0x166c27941418e9e 0x1f6c54a88228b37 0x1f6e0a3869e8e9f 0x164245ac50713fd) (w 0x34e114822b01a6 0x11fe0d5806f08fd 0xb624e1c0cd15b5 0x285c2b342d989ba))) (q (q (w 0x286c29b83890a42 0x273617d83631146 0x2c144b182110a59 0x2e424b1c1fd10a2) (w 0x225c4cb49d188a6 0x108c0fd49978d7e 0x2162df808483f7 0x17242f1821d0ff5)) (q (w 0x97c0d68bc10bd2 0x276610e85c893ab 0x2f042f187fb0c4e 0x1a8e09f86a293c7) (w 0x20ec38e49e5828a 0x27ee1ea86f29077 0x258a4ffc1ad0fc9 0x26344ba496390ca))))))) (q (q (q (q (q (q (w 0x644566498d89aa 0x19d2501c0a51122 0x20124f6c5db13da 0xc8c1fd4a07827a) (w 0x2b641c7836f152e 0x1e406c81329413 0x31410b8120941f 0x50a062c00b00b6)) (q (w 0x17fc175414386ae 0xbae2308313037a 0x1d843be832d0ea1 0xef2189c46308ba) (w 0x14d42de432d87aa 0x17fe17986028b7b 0x2aec2b383b10531 0x1df6313879e8ea3))) (q (q (w 0xa1a449c0231125 0x28c42604a1790e6 0x2c446d4a1b85fe 0xbd41a24a29816a) (w 0x21bc1e388830752 0x17c5188056868b 0x12e03b804b05ea 0x10ba02fc5570de5)) (q (w 0x1de08b8bd70aaa 0x68623e81a114a9 0xb6e16d81a30959 0x148217ac3d50fd5) (w 0x4ca22cca4108b2 0x18e2256c10100ea 0x4b447789390a6e 0xe3c433838f085a)))) (q (q (q (w 0x2a9c54f80a48aab 0x1fae39082988aaf 0x26c3a7c2b30e9d 0x219c48588a290cf) (w 0xa7c2b348678136 0x23be1c285370792 0x2bfc1798835035d 0x128c489490b86be)) (q (w 0x244e5dc89408947 0x208249cc14b0959 0x20c43f549418a66 0x1fae4ab83850566) (w 0x15a2418ca35078d 0x2cfc278429f853e 0x41425986270a12 0x167c340864510e2))) (q (q (w 0x97c33283a50b16 0x1426263875b062a 0xc5428482cb0351 0x1fec32984f10456) (w 0x162c2f6868110e2 0x1d6c12f8665074a 0x1e0439b8707098e 0x2ce408241a98f2e)) (q (w 0x4162c5859f0352 0x20320d4c41516d9 0xd442fb42cb845a 0xf745eb86f3080e) (w 0xf7633f8625110a 0x215211cc2391019 0x8f60a2823d07c6 0x22da20ac3170fcd))))) (q (q (q (q (w 0x10ac09e45099606 0x10ae1f387aa827b 0x15e201ac4050069 0x8c22b4c1cd092e) (w 0x1b1419c413d827a 0x199625d86b88463 0x2156113856b14e9 0x275a442c3a90e11)) (q (w 0x1a4402a49d7898a 0x10fc17387aa8d23 0x20bc1e18a2b87a6 0x19fc30a86090542) (w 0x1aec33584f49463 0x12142af86bf092e 0x28d635b8a338902 0x2f04518864f0cce))) (q (q (w 0x10ec1dc83f0947f 0x1c4151833c87e3 0xf4421d83ef1236 0x213248dc3d3087e) (w 0xfc2204c4070812 0x22b448d83c3013e 0x1c451843f18542 0xfc421f83b90872)) (q (w 0x19fc30486150c36 0x10ae215844087e3 0xcfc17289ab05cd 0x10f442685b9066a) (w 0x18dc2158351069e 0x19fc340861b0c4a 0xcd6150837506ee 0x1aac352867f0c12)))) (q (q (q (w 0x2a42c643758d66 0x11fc111822501a6 0xf2435480c90302 0xdcc35986ab0d4a) (w 0x1abc2c585d70b9a 0x1c45ca40a986ea 0x2a62c585cd0152 0x244c55a81310655)) (q (w 0xfc435783c9078e 0x1acc352846d0152 0xdcc09a86870d46 0x96c0ab40a98662) (w 0x172433a86cb02f6 0xfb40388057034a 0x18243d5833d05be 0x1daa195c0390cfe))) (q (q (w 0xd3419540c5818a 0x1acc355829b0c2e 0x1d408081350d52 0xf1c351868700b6) (w 0x114c301432b86e6 0xcfc16f82e50d72 0x1a9a1bac67f0c12 0x2ad41e782b911e6)) (q (w 0x1aac35286a90656 0xdcc09a86a30d66 0x24e2195c0a90d6e 0x17c421543cf8b86) (w 0xdd4038806f1456 0xddc02a86b30d4a 0x19fc3048bc10c42 0x34c42f85c886eb)))))) (q (q (q (q (q (w 0xeec51981790446 0x1a941ba829b0546 0xde419886b30d56 0x175c2e680a90d6e) (w 0x2f04333864f0b16 0xcac1e786af0d52 0x2312054c6870d46 0xccc220432b80de)) (q (w 0xa742c6840907de 0x246c1df83bd003a 0x188430486150c36 0x162c5e0867f0656) (w 0x1aac35288de803b 0x16f402a429d8d66 0x4cc035829c8657 0x1a9c04e801d13d6))) (q (q (w 0x4d435986ab0d4a 0x9c51f86ae853b 0x4cc0648ab50052 0x1a9414e801300f2) (w 0x4d419886a90d66 0x7c444b8650853b 0x84c02a839b12be 0x46c04d89930846)) (q (w 0xf3c064812116d6 0xa74005893900b6 0xf9409a86a90d6a 0x251435d411b8662) (w 0x1ae42c284c509aa 0x186c20283f505ca 0x2f0433f85290c9e 0x26f208dc11b01ee)))) (q (q (q (w 0x25342bf80550a4a 0x251413b84c514ea 0x2f04327858b0bda 0x126c1d489128427) (w 0x14042bf84ff0532 0x230435c429d934a 0x218414e84c509aa 0x1ad410986bb03c6)) (q (w 0x1a0432283310d52 0x243c44b82768427 0x84c04d89930b8e 0xcc41f286a90d6a) (w 0x9bc1368ab704ae 0x176a109c58b0bda 0x1abc00e81ef01f6 0x1acc35586a50426))) (q (q (w 0x2a408d82570d52 0x14a208dc6870d46 0x278a109c01d01f6 0x1ae426284c1034a) (w 0x246448b875b05be 0x2a408d86c10816 0x23bc14c40a98d52 0xa7603286168237)) (q (w 0x1ada1b0c3610e42 0xdd614d82b3114a 0xe144828449078e 0xaa44c243bb8d52) (w 0x1a9a1fac7e10532 0x185c02d8ab514ae 0x10e603e8985151e 0x1adc22b844b0cc9))))) (q (q (q (q (w 0x15415983750682 0x1f943f186b88567 0xdd651286b713fe 0x115c17f8ab51559) (w 0xacc1a5837508a2 0x15b42798485098a 0x10e41a683670d76 0x1aa435a83f50776)) (q (w 0x2f04327858b0b9a 0x1f41b086810c6e 0x1b044c988d68567 0xd1c1b386bb15ce) (w 0x114c14c86b90612 0xdd622486b50522 0x7640ef81ab1685 0x6044e18477054a))) (q (q (w 0x2d5c02a83750d6e 0xf9435586a50892 0x175c2e686ad00fa 0x1a0432286370b16) (w 0x1521bac2ed0cb6 0x1844275837186e2 0x10f421f86bf15de 0x13142798209069a)) (q (w 0x27fc0d286b9097a 0x1f409a84ed03b2 0x1d6a1ddc6a90302 0x12f436084c50816) (w 0xd1c0d783091166 0xd841f2836704d2 0x32421f83c084d3 0x3fc262813309e6)))) (q (q (q (w 0xc24353806311a6 0xd1c03d829b0c2e 0x4d403e8361130a 0x76425d8bc28873) (w 0x11f423d81790682 0x15b42798485098a 0xeec35b8439069a 0xf3c1ba82690d76)) (q (w 0x51c1b082b30d5e 0x162c2e6807d0d52 0x19fc30a8bc10c9e 0x1a1c35180a90d5a) (w 0x22f2054c3e5026a 0x1adc2108b31110a 0x13b426389ff0d82 0x9a635a8a270d72))) (q (q (w 0x1a9c14c89db148d 0x13f44c2889305a6 0x131413486bb06ce 0x1a042e68645096a) (w 0xd840d682df0b16 0x289c09986b90272 0x1ac408186b500fa 0x1a8c35483cf0152)) (q (w 0x28d2134c1350d0e 0x29941e1829b0542 0xace06486ad06e6 0x131413088970ff5) (w 0x10144ed875b06d6 0xacc59883fd0d82 0x17b432786670c2a 0x1ad42c58bc10cfe)))))))) (q (q (q (q (q (q (q (w 0x2312159c6a90206 0x1ac03c86a7013a 0x1a942c582b30266 0x1aa408186b30d56) (w 0x2d4436042b3826a 0x215413b87fb04ae 0x193c2428945098a 0x162c5e0856d0bda)) (q (w 0xacc35d866b0d76 0x1abc1e780a90d62 0x9a435686870d46 0xe4403c86a684d3) (w 0xace55a83c90266 0x69436081f10c4d 0xc0402b842100aa 0x1b021b0c10711e2))) (q (q (w 0x3121bac6b913aa 0xd841ba8421052e 0x9a4159807500b6 0x1aa405486b10206) (w 0x9a609a86870d46 0x1c7a14bcaa300a9 0x152159c6bb0196 0x26943bf43618a46)) (q (w 0xddc1f743758a02 0xf3e0ab824e8777 0xdcc224850d06c1 0x10fe586847c8873) (w 0x191a25dc65b1625 0x201c02a450d880a 0x16f604d894c8a47 0x1522f8c86f15ad)))) (q (q (q (w 0x19c42854611947a 0x142e5e085db0a52 0x17660e685d90aad 0x9a231bc5330e99) (w 0x51c00846478196 0x19ae03081208ccb 0x72e0e581c90155 0x247a351ca8d0f25)) (q (w 0x15229fc9a90a7e 0x114c29c46a590b6 0xe3e1c780548d57 0x1520fac1f500a9) (w 0x148402a451f8a3e 0x114e22980548a43 0x11422a5c5070a95 0x145c02a44518a0e))) (q (q (w 0xe6e283839a8a2f 0x15229ac53500a9 0xe1402a453b8a76 0xe261c48054870b) (w 0xe621c6c38d00a9 0x141c1ce43998a0e 0xe561ca8054873b 0x1521c9c39300a9)) (q (w 0x239c02a45378a6e 0x1abe28388c68d5b 0x241a22bc50708ad 0x243402a46b18a0e) (w 0x17d62fa80548d67 0x262235ac9a900a9 0x141c4cc46bf8a0e 0x1f8e4d080548f57))))) (q (q (q (q (w 0x1523e0c7c100a9 0x1c0402a46fd8dfa 0x106620c80548e03 0x152403c50713f9) (w 0x1e9c02a48559446 0x216e28389ce8f4f 0x15242fc50711ed 0x141c517468b8d16)) (q (w 0x2216552805490df 0x171a135c26b00a9 0x141c2a445c78a0e 0x216642c80548a93) (w 0x1522a7c54f00a9 0x141c50f48c79552 0x20e641c805491af 0x15246fc90500a9))) (q (q (w 0x274c02a48e79542 0x10b6216805491e7 0x1520fec1fd00a9 0x2c0402a485190a2) (w 0x241658c805491ef 0x152483ca7900a9 0x141c3c6437f86fe 0x24362838b868f1b)) (q (w 0x1523a0c5070e81 0x141c544490f9712 0x245e2838b9a9227 0x15204dc09b00a9) (w 0x2cec02a486d90da 0x18e631c80549237 0x153248fcbb100a9 0x141c183454d8a0e)))) (q (q (q (w 0x25365b08054860f 0x15228ec51d00a9 0x1bd402a485d90ba 0x1a76283869c8deb) (w 0x15235ec5070d79 0x28ec02a485390a6 0x86e283821a92bf 0x152432c86500a9)) (q (w 0x14b402a49439286 0x196632c80548a5b 0x152490c92100a9 0x14e402a453d8a7a) (w 0x1ede3db80548a73 0x152478c8f100a9 0x219c02a4989939a 0x7ee0fd805490cf))) (q (q (w 0x1524ccc9d100a9 0x116402a45558aaa 0xc4e283831288b3 0x15214fc29f00a9) (w 0x258c02a45078fd6 0x23be47780548fd7 0x1524b1cba300a9 0x46c02a49a19412)) (q (w 0x26a652f80548237 0x1522dec5bd00a9 0x2d1402a45d98bb2 0x14fe29f80549357) (w 0x1f9202ac6ab00a9 0x18f40b184930376 0x13d418c82cd0516 0x1c1c438882b09e6)))))) (q (q (q (q (q (w 0x9ea0ddc7810e6e 0x5ac33d431984b6 0x18f611681168927 0x151a33dc1f1127d) (w 0x5d42c2858309c2 0x1aae3a487108a8f 0x16ee340844b0b75 0x1c72415c1790b91)) (q (w 0x81c34a46ab8d56 0x162c2cf81ed0c1e 0x21c623786dc840f 0x1be627986f909e1) (w 0x1772054c1450151 0x1aec38f893f845a 0x273e0f8888a939b 0x274629085250ce5))) (q (q (w 0x216a4e9c7550b09 0x216e14982f7083a 0x1b8a4f1c1450d51 0x36c44484ad01ba) (w 0x2f437148898066 0xa524f5c4ad094a 0x1c8c2b18abb0af6 0x24c1a682d70b8a)) (q (w 0x27ac4ce807500b6 0x19c019840514da 0xa5638c89931112 0x283c06c81130949) (w 0x44e38c8993052a 0x4cc049805b1339 0x51c089868c852b 0x4d44f1813f0d8e)))) (q (q (q (w 0x29b441386e285af 0x22e045807500f2 0x185438d89950781 0x19c423867f105e) (w 0x36c0ce81910ad6 0x4cc0f38ae50192 0x1c44300808b1656 0x64638c80c10fc2)) (q (w 0x26745408ae501e5 0x30430081910202 0x66407641918e32 0x9b4137899d148a) (w 0x2440c881250ed6 0x43c49641918116 0x16c4ce813314da 0x24b2045c08b0322))) (q (q (w 0x16c536810f133a 0x22e0458093052a 0x267437180bd01dd 0x22e045807500f2) (w 0x29b45958b371489 0x4d4045802f0062 0x4fc363419185ae 0x6464f1819103cf)) (q (w 0x64416bc1470d19 0xebe1d780f08323 0x4d4076c99d01d9 0x20bc0878294905f) (w 0x79c09a809300b6 0x2f450786e2852b 0x16c09a882f821e 0x16c09a80ed03ce))))) (q (q (q (q (w 0x4d407a40ed83ce 0x26560e482729113 0x1d4403385c50e45 0x4cc202832301b6) (w 0x79c09a87190242 0x26740794751869a 0x2fc4ca87510202 0xa5407680911112)) (q (w 0x3b60f38191026a 0xa5603a80790dc5 0x3b40f38889017a 0x24c3008ae481db) (w 0x20bc07747518122 0x79c02d8135133a 0x261c4ca87e8905f 0x267403a81010122))) (q (q (w 0x20bc0f38191026a 0x29c2444c0ed01d2 0x97c535859b0b62 0x1c7c25681330206) (w 0xd343f08601148a 0x1c6404880930332 0x3b411381910e4a 0x3bc06089bf105e)) (q (w 0xa540f381351112 0x4d444480ef017a 0x35455840ed83ce 0x4d40b88245052a) (w 0x35407844ad83ce 0x2fc3f48211052a 0x79c09a84ad148a 0xc401781e714da)))) (q (q (q (w 0x190a05fc0ed0112 0x1c7438f84c705ca 0x8460e888730a02 0x844522823f01e1) (w 0x4744ed89110e2a 0x35405e87110fd2 0xa5403a807d14da 0x1c9409a8719017e)) (q (w 0xbc01981e70322 0x234047806b0062 0x25a046c0ed0112 0x291414c81c90646) (w 0x148422c82190a6e 0x2832047ca410e32 0x1c8c53b85271172 0x1f0c04785c70ace))) (q (q (w 0x16c20289db0e2a 0x267406a80670ed6 0x32407580e701b6 0x1c6412b8a6d0266) (w 0x79c0c88725026a 0x3b4018802f0066 0x2e044ce408f811a 0x4d4536813301ce)) (q (w 0x234076802f03ce 0x2364f182d7011e 0x23e04689b50e49 0x93a05fca751019) (w 0x288413240eb9672 0x1c1c36e898b04f6 0x178c1ea87370f02 0x3b63448bc117ae))))))) (q (q (q (q (q (q (w 0x219441c81c91605 0x79e1ea8bd68323 0x1a241a987bb0db9 0x138c4d2842103c2) (w 0x1712108c173108a 0x1a245254219869a 0x5cc44c860112ba 0x138c20c82110b0a)) (q (w 0x5cc0c8858b0bda 0xd34130419189c6 0x5cc2028845112a 0xdac282421189c6) (w 0x994344821084cb 0x138c0b988450942 0x3dc10742118842 0x144c07b8400852b))) (q (q (w 0x226418d81f1041e 0x25fc176865b0a4a 0x138c2c282570942 0x8443ee81730322) (w 0x8442c281c909fe 0x8bc13b421189c6 0x167c12785ed1672 0x235c12b858b03e2)) (q (w 0x2a4216bc1910422 0x142414c83a9052a 0x95c0e489a505ae 0x644108874111ae) (w 0x17720c8c4e302e6 0x91407882118192 0x50214ac16b02e2 0x173c30a8667141a)))) (q (q (q (w 0x146c3238a150baa 0x5060338135052a 0x50214ac26f099d 0xa5435f41418322) (w 0xa5614784e311ae 0x78428042d78322 0xa64472868906d2 0x138c0b981710a96)) (q (w 0x100609f86dc86d7 0x19cc2ee83b91379 0xdac1d888e50802 0x19c271814105ae) (w 0x1f7420285c48283 0x10040f08501069a 0x19c27188e50d12 0x64414a81410a4a))) (q (q (w 0xa5613788d68283 0xbb433483d50ab9 0xdae03581de85af 0x160429282d700cd) (w 0xdd216bc7db09c6 0xb5c1bac1e109c6 0x2cc1d789e485af 0x15fc1d384590a42)) (q (w 0x1a2454386010a76 0x50416b826f048a 0x138c0b9816b02e2 0x4d45594141826a) (w 0x2a1c4f2860101b6 0x9bc27181730d12 0xb5e0b58171048a 0x13f43da89a31205))))) (q (q (q (q (w 0x219c29d88a30e7a 0x235c2c285810136 0xb5c1d7c4e302e6 0x11520a0c1910282) (w 0x28c46b88f70982 0x4cc4c9804d009e 0x40403081f70242 0x136271817302e2)) (q (w 0x62402683750d11 0x6441d7816b02ce 0x8bc200404d826a 0x6cc0ea806300c3) (w 0x138c0b981e1027a 0x1a22031c1410016 0x225c11380631562 0x1712031c1350282))) (q (q (w 0x264c1c5868f06ae 0x1a243ed895d080a 0xebc0338173162e 0x4320d9c1410322) (w 0x283c03c802f143a 0x13400281b303c2 0x4d444b819100c6 0xcc3bf404d8282)) (q (w 0x1d402e8091012e 0x59c32084e303c2 0x225c02680d901aa 0x20ca026c1350282) (w 0x9bc030405d82ee 0xcd2026c04d0282 0x1b2436a821307e2 0x10dc09f86c30da2)))) (q (q (q (w 0x16f4202806700c3 0x2d54340881510ca 0x2e342f4891480c7 0x18c22b81f1041e) (w 0x1a2439d858b0b3e 0x2b8412b819109c6 0x18e02681c904de 0x133c030811900cd)) (q (w 0x20542c28b55080a 0x78439d88910d02 0x64402680630d12 0x1284132406189c6) (w 0x25c4c9895c812f 0x19a04bc4e302e6 0x1a541b983771322 0x9a40f885810a4a))) (q (q (w 0x1a4c2718839028a 0x6440308063012e 0x5ac566404d809a 0x5cc4a8899280c3) (w 0x101444a406392ba 0x134031834d0233 0x268c4cd406392ba 0x6ce4ff878e8283)) (q (w 0xd4a0e4c0630529 0x17344ff41d5809a 0x1e5c132c78f0b16 0x23420eac06303aa) (w 0x7ec0b98795057e 0x9bc2718585080a 0x7560e4804d03aa 0x228c27e8485113d)))))) (q (q (q (q (q (w 0x1a7c56a84e90e96 0x1a9422483530f1e 0x7845ae82df1166 0x5c40ea813d0b62) (w 0x18c026817302d6 0x7242c2840503f6 0x1db2031c4e304de 0x97410741c990e2)) (q (w 0x18fc24a8b0a83ab 0x8ac2db85970cbe 0x3c4ba426f8452 0x75436a42958962) (w 0x4ac13741d596f2 0x5540d287611166 0x22fc127822f01f2 0x15bc276825d0d0a))) (q (q (w 0x7c422b804d036a 0x18d42c5859f0bda 0x18c0ea82ed0cb6 0x112c36b40f98322) (w 0x149414a81ea8257 0x7ae271858111ae 0x22cc117812b04dd 0x7ac12b81c3022e)) (q (w 0x75407c86c30da2 0x7c417686350cb6 0x6d42b784ed08ae 0x3e60c88063009a) (w 0x235c292899f00c1 0x15fa030c4e30b02 0x112428885250232 0x4ae1a682ed0cb6)))) (q (q (q (w 0x4ac45989791671 0x2b840e18899049e 0x138c0f8806104ae 0x162c2cf80f9009a) (w 0x2c22030c2ed0cb6 0x3b4033404d809a 0x214207cc86701db 0x26c076412b844e)) (q (w 0x10140da81731716 0xc8c28081e1061a 0x133c2c083ad0852 0x20e403185850322) (w 0x184271804d04ae 0x10140da817301f2 0xc8c28081e1061a 0x6442c083ad0852))) (q (q (w 0x95c41c80630b0a 0x13603084e3009a 0xf22030c617078d 0x51413440638736) (w 0x3e609f86d481db 0x221414b80b30859 0x1b8c058842c8167 0x21b41fe8053118e)) (q (w 0x42c3714191871e 0x115446d8a2903ab 0x231c059838f12ae 0x2c40ea41eb885a) (w 0x582058c42d118e 0x2c4356830101be 0x2c621688c70166 0x21c38f855514ed))))) (q (q (q (q (w 0x15d440786770c4a 0x1c442168405011a 0x276c363826303d6 0x115415788450e4a) (w 0x64438c87a70166 0xa7c53b8bd683ab 0xe3c04681d50a4a 0x115423c842d080a)) (q (w 0x2c40c887a70166 0x23cc29a880a8163 0x135c197419189aa 0x3f607e89ae83ab) (w 0x111a0f5c25b1625 0x2074237426f9092 0xa5636c871f0fde 0x19fa13cc22f04f1))) (q (q (w 0x66c11142978bd6 0x1814360419b8e2a 0x22d44c0429f8e4a 0x9e4408844285af) (w 0xcd62028588861b 0x234c3bb89d50e31 0xdd6386846908ca 0xebe2f481f10e31)) (q (w 0x11f21dcc257109d 0xf1e23384651056 0x10840b18b5b0ec5 0x1b4c0be81830b12) (w 0x172412b825904b6 0x1dcc2f482531116 0x234c3bb81ad078e 0x11a422d846b08ca)))) (q (q (q (w 0x214c0f4872d0de2 0xf1e0b9817502de 0x234c3bb83b9075d 0xf1c0b9846908ca) (w 0x5cc0ba816f06ea 0x5ce1ae84f282df 0x11b435e891d0a0d 0x24741c4829882eb)) (q (w 0x22a4449872108a2 0x8e0b780230906 0x12602480530239 0x22520a7c14f1081) (w 0x1de45848a2104ce 0x162c2f686530e3e 0xdd63af87a484cf 0x226a1d7c453032d))) (q (q (w 0x112c1dcc2ed03e2 0xa5a1e3c6550c1a 0x65c1e343f18536 0x112e1f88348888f) (w 0x11661b980c9052d 0x9ba1fbc3f70f85 0x146c44983bf069a 0xdcc064806701c6)) (q (w 0x1c84441426f816a 0x2d407180810052 0x8b4353445b82de 0xf142b383450dc6) (w 0x89c53a845b01c2 0x18321a2c0b5101a 0x292455a86e3110e 0x116e07080b50192))))))))) (q (q (q (q (q (q (q (q (w 0x119605a869d10a1 0x89c53a8919053e 0xdcc06482230336 0x6044ad86b68337) (w 0x1194392419b8336 0x203448c822714ea 0x16641b9819b0e2a 0x66e5e085e305da)) (q (w 0x64c2f185d10229 0x145c28381891782 0x1d3c0ba80e508a2 0x1fc070819b08da) (w 0x116c17e82ff08b6 0x8c184417585be 0xa404080270e42 0x5d405a80e30b86))) (q (q (w 0x1e4444386c08047 0xb2c35c419b8e4a 0x1e4a14fc6530e3a 0xa7c39986ff04ce) (w 0x1fac14c82c30336 0x66e0b7834d0712 0xe64357828f05dd 0x3241a4826f0336)) (q (w 0x38c014808107ee 0xc241a28023016a 0xe5a011c1750b86 0x9ba0cdc29305e2) (w 0x1a4414783a905de 0x8c17d839d072e 0x38c01380290336 0x8e05a834502ea)))) (q (q (q (w 0x59c0b281691299 0x2d417d82ff073a 0x5bc01180db01b2 0xefc1ea81c8804f) (w 0xa633f86150c36 0x115423c82bf0e09 0x1fac2b1826b0fe2 0xea409480490052)) (q (w 0xe741cb83090756 0xfdc03383730192 0x2d401180db0336 0x111c28f4029804e) (w 0x2502071c1610dc6 0xa6c07186af0a6a 0x5a430e82970dd6 0xfe40b38165153a))) (q (q (w 0x19c013802905fa 0x32401180db01b2 0x4e2011c0b506e6 0x9e0b7812d0262) (w 0xa6c1e283c300cd 0x1162014c3730192 0x38e1e280670536 0x8c07181310695)) (q (w 0x604064867a8047 0x1992094c023011a 0x2a7401187010fc2 0x5bc09480b502c2) (w 0xa630a80288253 0x4a409880e30691 0x19c1f8819681c7 0x324071860d01ca))))) (q (q (q (q (w 0x38e05a816106e6 0x9a433f861512e1 0x38c07080d900ce 0x38e011808d06e6) (w 0xfd452183ab0091 0x1c8434389e506ca 0x170c1e2834b0692 0x38c03f8023026a)) (q (w 0xfbc21b412982de 0x1c2433f87f10c36 0xbfc024868906ce 0x1fc09a834b05be) (w 0xa4c1d583a907e2 0xdcc06483970f86 0x36c03380e3016a 0x9a011c0230252))) (q (q (w 0x8c225402785fa 0x4a406d8067004e 0xdcc06480e300fe 0x9e1cd809a8047) (w 0x173419e8acb03b9 0x12633f858b0c12 0x2d6149841f004d 0x2164f9816f0109)) (q (w 0x2112071c16f0531 0x5bc494412982de 0x4c60b786b4825b 0x22006c16f0019) (w 0x5bc403400982de 0x66e0b7897e82eb 0x276a0e4c16f12f9 0x5bc4c9426782de)))) (q (q (q (w 0x4e60b7813884df 0x228a147c16f0cd9 0x5bc3ab429982de 0xafe0b78a2c853f) (w 0x1802165c16f0c71 0x5bc4a642ef82de 0xbfe0b7873485e3 0x220a184c16f0f35)) (q (w 0x5bc3f0434582de 0xd960b788bc8697 0x2a9a163c16f058d 0x5bc3d1439d82de) (w 0xf160b7852c8787 0x23aa1f7c16f0cb1 0x5bc3db43f182de 0xfe60b7879487ef))) (q (q (w 0x289a223c16f1311 0x5bc3fb444b82de 0x116e0b78a0688b3 0x6a2232c16f0aad) (w 0x5bc08d41a982de 0x119e0b7853e8237 0x176209ec16f0279 0x5bc1fa446982de)) (q (w 0x11ae0b7867887eb 0x642237c16f0ea1 0x124c255416f82de 0xccc06783c08323) (w 0xd4429483f305ce 0x19fc30d8615087a 0xfce3898b2685cf 0x120e14282811359)))))) (q (q (q (q (q (w 0x124e4ab80231559 0x15f414182851175 0x2140b888d2892b 0x1f8c46f80e309ae) (w 0x12ae241873108a6 0x48c395840f0d91 0x2b405b86fd0d66 0x153c39c80e303ee)) (q (w 0x1340e181c5010a 0x280c46981a502e2 0x114c14086a50282 0x21aa05bc4830e62) (w 0xb3c15d86f50682 0xa3c0cb89070936 0x114c2a781870f66 0x48e26c84d709aa))) (q (q (w 0xe24395840b0b41 0x5b423389e911aa 0x1ce412f88550246 0xa0405b84c509aa) (w 0x120c39884530506 0x1caa05bc4950956 0x1b1419f41239232 0x9fc0c088c88283)) (q (w 0x2dc0c3c72f050a 0xa1413f88a4816f 0x1a0440a87ac8387 0x2dc399828104fe) (w 0x71622981a8816f 0x24140d481230e71 0x18d40e1872f08a6 0x1c9c141828105da)))) (q (q (q (w 0x120c3988495016e 0xa0c13f832c8247 0x114c4ef80e48387 0x1cdc0e18729030e) (w 0x125433787310246 0x1c3c05b87270906 0xbdc09683fc816f 0x4b61c6895e8247)) (q (w 0x61e15582f301c5 0x70e34a89830ca1 0x2bda13fc4c50e91 0xa064b682fb177e) (w 0xa0e21383a70791 0x153a142c3e317ad 0x4dc342428f88a6 0x1c7c43f879c826f))) (q (q (w 0xd543ef42cf8f3e 0x6ea196c7230e36 0x20641aa80870742 0x80c19683530456) (w 0x19fc3128681101a 0x16320ddc1b91612 0xcb605b807100de 0x1c7c1a0c3530f39)) (q (w 0x52c52b41bb8376 0xf7411c8596871b 0x26342d143dd816e 0x7a4292851e87c7) (w 0x5645a386f6881f 0xf8c22c446782a6 0x11663da89b087c7 0x26c21483230095))))) (q (q (q (q (w 0x120e06f842c8853 0x187224acb8f0f3d 0x1d6408482b316f6 0x10fc04c449b8906) (w 0x114c019814d00d6 0x1f3c15d833f093a 0x1c3a382c110f6 0xe5420182df0016)) (q (w 0xb0614d834d0212 0x10fe0a487ef04f5 0x100c16083430266 0x225424d80d50906) (w 0xe5408483fd080a 0x2f042f18681102a 0x14740f4877c8583 0x2d94419844906c2))) (q (q (w 0x172a1a1c8db0f26 0xd3c426832d075e 0xb041a1874710f6 0x2f5c40a82c907a2) (w 0x2c0038681112a 0xb7c3bc86ff013a 0x1d641fe84050806 0x2dc1ca81090906)) (q (w 0x149429a84948583 0xe5408483fd080a 0x99c25280828593 0x4cc5b384330686) (w 0xb2429080ad153a 0x2c003867d1096 0xe5420182df07fa 0x20e16081350212)))) (q (q (q (w 0xb3c1868b310fdd 0x110c31485ed0e3e 0x4241fe84050f3a 0x20c2418759072a) (w 0xe540848b310866 0x1a0440a85ca815b 0x1f42fa887b08a6 0x35434d813300d6)) (q (w 0x10cc20d8b67028e 0xb7c1fe800b026a 0x45c08483950806 0x1fcc056879f04be) (w 0x20e04184830eb2 0x2312056c1d30f25 0x2dc09a813300d6 0x74e05b88e8822f))) (q (q (w 0x74c0a482530db1 0x1d620e9c7790dfe 0x2740e942c190ae 0x42638f810901aa) (w 0x273406482b30581 0x4ca041c0830212 0x10fa084c14d00fa 0x2f042f188e9026a)) (q (w 0x3543bc86ff013a 0x1f140a6c0b70e3e 0xb7c3df8a7c83a7 0x1e1c0d28b650ce2) (w 0x3dc3b486751782 0x247a131c2630106 0x3fc07b87ef041e 0xb0638f8759029a))))))) (q (q (q (q (q (q (w 0x1e744a183770529 0x1fbc131830d0f3e 0x1b6407b80830ed2 0x10cc160871f01fe) (w 0x20e0a681d301fe 0x20c35d87b10e3d 0x53611a83dc8107 0x16520e9c0b70b25)) (q (w 0x2dc20b4235816e 0xa2e05b828a84c7 0x17da14ac0b71099 0x2dc2c642c1816e) (w 0xe05b80028593 0x14ba167c0b70d31 0x2dc4bd430d816e 0xebe05b85fa8687))) (q (q (w 0x104a097c0b7025d 0x2dc0db43dd816e 0x55e05b8156836f 0x2d6a201c0b709a1) (w 0x2dc3eb4413816e 0x10fe05b88c4882f 0x27b2241c0b71315 0x2dc1094495816e)) (q (w 0x7605b801c8427 0x10221e7c0b7079d 0x29842c540b7816e 0x1f0a204c71f04e2) (w 0x5c40e54027804e 0x7ce0f9888a8397 0x4e224dcb2504f5 0x15341fd413985fa)))) (q (q (q (w 0x24ac07842fd82ea 0x1e5a1fdc3ab174e 0x12ae3cc871d10fe 0x4e6085807f0271) (w 0x58409c887516ed 0xff2256ca830272 0xac441044b1871e 0x131e06080af01c6)) (q (w 0xd7c26b8a1b1215 0x63c12c883686bf 0x15b44068b090c9e 0x104128418f9782) (w 0xb242c844cf849e 0x138e155801e89a3 0xe32274c45311cd 0x2a7c0e344f381aa))) (q (q (w 0x285413a824e89ff 0xbb42c585990b3e 0xa840a0450183e2 0x14160f8871e8283) (w 0x240410182cd115d 0x178c310827b04fa 0x15c431184448a0f 0x9b41378546888b)) (q (w 0xa1601a82848a13 0xd3c19d83111129 0x140a188c67f0c12 0x102c222434f83c6) (w 0x22441a68725098a 0x14940cc84a312c2 0x2bd44a58b270486 0xaf419e44458e3e))))) (q (q (q (q (w 0x118c2c842338466 0x69c0d585110592 0x55a15ec15503e2 0x94433a81a70356) (w 0x27a2128c58b0b3e 0x2e9c1e4450388a6 0x10ec33940c7818e 0x149e15780e28a27)) (q (w 0x584294837306c1 0xe6e5d3839a86c3 0x17ba296c1470d41 0x1c1e680210736) (w 0x2af409986890206 0x7da1cdc13501c2 0x259a297c7ff166a 0x13143e786a30672))) (q (q (w 0x156c2c283f912de 0x1a2434787db0a9e 0x2c6c294433981c6 0x1f3a294cb6900da) (w 0x14a419e834d10d2 0xcac12085610012 0x38c29285170672 0x199c327867f0c12)) (q (w 0x89c1b9868f1782 0x1f3c16f81d48657 0x14a419e833f069a 0xcac28f858308aa) (w 0x3cc077810f0222 0x14bc2f78373137e 0xae4010867f0c12 0x3dc00381350536)))) (q (q (q (w 0x38c04d868f0d12 0x1a5a0eac0dd12c6 0x7541e642b9828e 0x4cc34481030736) (w 0x4d40708abd14ce 0x7fc05081b683ab 0x56422e8b650912 0x1f9423a821f0446)) (q (w 0x1e22050c18108ee 0x2843a187650462 0x17342eb86351582 0xd342d8858b05da) (w 0x244253887909ca 0x40c071846f0126 0x2e9c14d810f044e 0xf3449680f3018e))) (q (q (w 0x4cc00980071322 0x299c0ea802f01ba 0x4d40708abd011a 0x8ac3c082508143) (w 0x242063c22f04ea 0x28204cc099064e 0x273c5ea40a193be 0x4cc07b808d0142)) (q (w 0x37609a80e1004a 0xc120eac0a10d0d 0x7fe1e68a6b053a 0x180c0ea89e50206) (w 0x940998a6701ba 0x384002813508ae 0x7fa012c9df0142 0x2844f28103000a)))))) (q (q (q (q (q (w 0x38403c8a670266 0x27045ea40dd826a 0x6bc05584c104ae 0xc9404c81cb105a) (w 0x4d41b6829300ca 0xe142f740ab93ca 0x24c17780aa8397 0xac40e580e300ca)) (q (w 0x26c06e89e10042 0x299c07b89e50206 0x1409a80790266 0x75401280a101c2) (w 0x9606f88568043 0x28619f829b134d 0xafc30189c7078d 0x19fc30480a105be))) (q (q (w 0x1b9c035837302b6 0x2ad408481330792 0x2cc046801104d2 0x840b08147028a) (w 0x642008c135004a 0x1f3c455887910fa 0xb5419e845701e6 0x1ac4304829b055e)) (q (w 0xafc3da867f134e 0x13c1c1868f0b5a 0x4cc1e4893900d6 0x4d409c80db085a) (w 0x24e4064893e8143 0x1152055c2690d0e 0x23c420d841f0596 0x23405584b10166)))) (q (q (q (w 0x18b2008c0110142 0x1a2406d813300ea 0x94010801113ca 0x40c3164011826a) (w 0x8401280110216 0x2e44c889e48023 0x45a050c011021a 0x162c09f86c30da2)) (q (w 0x284046862d013a 0x2864f280db0042 0x112415e837d0a29 0x24c4453817b02fe) (w 0x4fc12c82750dae 0x162c17685d70cb6 0x273c0f8820f135e 0xd2c1a340ab81ee))) (q (q (w 0x186c2bb8bc48173 0x19fc43187f10ce2 0x2bac26b84e11782 0x38c19784c515de) (w 0x1b5a06ec0930066 0x95c086c9c104a6 0x218c08641918b0a 0x38c19284c10322)) (q (w 0x10a405c80dd0ffa 0x4421b80ab12c6 0x11c02980f7011a 0x28403a813300a2) (w 0x4d44f280db0d12 0x6c40e086da808f 0x1d402d80db00ae 0x20a2028c1011272))))) (q (q (q (q (w 0x3ec08b40538152 0x17840a88655139e 0xf241c383850dde 0x15e00880210b16) (w 0x58432a89cf11bd 0x8402b80f701fe 0x2aaa02bc047011a 0x13c2050c0db0152)) (q (w 0x2f04242862b0c9e 0x13144898563159a 0x5740b484bf048a 0xc41c383a902c2) (w 0x30407780f11322 0xc14010813512c6 0x15c02980a10526 0xc602380110142))) (q (q (w 0x24e402bc0db00a5 0xc602380110062 0x28da02bc01100ad 0x162c06080f103e2) (w 0x5840c080a911be 0x2ab41c6860d0dde 0xc403e80571272 0x2340088021026a)) (q (w 0x1ef432a4031808e 0x6042e483f5035a 0x24e4556838d0c1a 0x2ae03e808d0042) (w 0x2841a5804b07e9 0x312025c0110156 0x4402940a18202 0x2e607f88268157)))) (q (q (q (w 0x2d34292851306c1 0x83c1e2851f0c9a 0x49407b825704e6 0x1bbc0468135023a) (w 0x31601081610022 0x195419781ad04fd 0x57437383d90616 0x4d405c86ef02c2)) (q (w 0x24e402580110042 0x17a432a40dd80ca 0x208425f81f104be 0x162a078c16102ba) (w 0x1bec3ba810d822e 0x285c092c1f10bd2 0x3fc05e87e904ae 0x109419480f1013a))) (q (q (w 0x2ac06e89110136 0x15c49c808d0042 0x19400880310096 0x4442c240ab808e) (w 0x275403588210266 0x12fc0628ac30c0e 0x5a40af816702ca 0x1bbc0b0815d0dce)) (q (w 0x2340088021026a 0x2e402940c59272 0xc8c18d8325018a 0x4d403280ab069a) (w 0x44018804b00ae 0x112444d4053808e 0x95c092860305da 0xe4c05781f1023e)))))))) (q (q (q (q (q (q (w 0x27407f83c906e6 0x44182808d026a 0x4403140ab9272 0xfdc3fd84c680c7) (w 0x89c1228bc10bc6 0x59416a80f3094a 0x269c1e480e302d2 0x1bbc0b080a900c6)) (q (w 0x4401081350156 0xc402b89390096 0x35a055c053008e 0x3b403180ff08d6) (w 0x14c055809b084e 0x4409a804b00ae 0x2eb2018c031008e 0x124c15c404b8202))) (q (q (w 0x3fc099806b03be 0x4d4025808d0cca 0x14e34380db0042 0x8409a80ff1249) (w 0x1a1c06d80210cca 0xa0c05a899080af 0x244c1e682af04de 0x14c04d80570016)) (q (w 0x14e34380db0042 0xa6c33f86090465 0x9cc26d84e1079a 0x85c035868f03a2) (w 0x4cc022811d0242 0x44029868701b6 0x4d401880570202 0x18242a14063808e)))) (q (q (q (w 0xd34035868f0cfe 0x1140278063065e 0x36c09a81010266 0x11c02980570d0e) (w 0xae2027c0310022 0x38c4d382af03be 0x11408e80c1009e 0x404099808d00d6)) (q (w 0x1a1c06d813500ae 0x44023803100a6 0xaa41fd80e2808b 0x8409a89a70792) (w 0xdac1a3404f81b6 0xc8419388230572 0x23402786650172 0x36c02980450096))) (q (q (w 0x4d402380310d0e 0x1e92008c0110042 0x9d42ee4021820a 0xb1419e4031841e) (w 0xd4c1aa8817031e 0x2ad2022c67f0c12 0x178c0a640478f62 0x2eac1e6404b9782)) (q (w 0x89c5a6856b159a 0x216434e83c8809f 0x2034410864d044e 0x44081853306a6) (w 0x14e0af81610dc6 0x77c022804f0c55 0x5843718011101a 0x5940b486e702a2))))) (q (q (q (q (w 0x14c099806b02ce 0x116371814b008e 0x11e06486051569 0x15ac027c9b70799) (w 0x11c4068227169a 0x162c17685d70c6a 0x5a40b281670302 0x58402280e50c1a)) (q (w 0x9f2022c0110dc6 0x27c2023c61f0022 0x13042398305090a 0x2dc426a81af0892) (w 0x262029c181009a 0x12a40d185f1033a 0x89c00881bb111a 0x18d40c0804e80af))) (q (q (w 0x15ac4dd404f85da 0x15c029804f13fe 0x178c113846d0022 0x18d42c585cd1782) (w 0x40c533804705da 0x1e40a580e10266 0x15ac3d2404f808a 0x117c242825104be)) (q (w 0xbb431a804f1372 0x11c113822f0456 0x4cc07b80130302 0x11403c814b01c2) (w 0xd441d1830c808f 0x29342858077040a 0x97c2058813126e 0x178c33e884b0faa)))) (q (q (q (w 0x44584404f9782 0xbc089808a80a7 0x14c12d804b0d52 0x1b8438b804f0e4a) (w 0x4402387150e22 0x4cc08180f714ce 0x11403c814b01c2 0x1e4404d88cc808f)) (q (w 0x273c0d687491382 0x1d0c3b28789009e 0x3dc081801113be 0x1e4533814b0266) (w 0x13540dd404b81c2 0x94412b858503fa 0x14f450880090316 0x2600980110136))) (q (q (w 0x115c0d28a850c05 0x13c3c88009135e 0x443a187710eca 0x40c023804b1392) (w 0x299c0a5813301ee 0x2602280e100f2 0x11c00489df0e35 0x24445974009808a)) (q (w 0x180c5714045860a 0x2bc2c585cd008a 0x9430883c908ae 0x1f403580ff0296) (w 0x9ba022c0df071a 0x5e408f8adf08b2 0x173458481dd04ae 0x52c01280110b16)))))) (q (q (q (q (q (w 0x37c1c6806b01fe 0x2402280af070e 0x2600480df0792 0x2a6c2b5819f0485) (w 0x78c27d8242804b 0x9601280910126 0x1c8c53b8285011d 0x36c53a80110d52)) (q (w 0x842022c0091272 0x2449c80db14ea 0xeac0504045808a 0x9a023c14b0ed6) (w 0x11c1d38045071e 0x24e406d800b0046 0x4408c40278012 0x265436d8272808b))) (q (q (w 0x142023c0750296 0x30c02388b70606 0x1dac1fe81210762 0xd341778367008a) (w 0x1d40a5802700c2 0x24e406d805b0202 0x140a580250012 0x24e406d805b00ea)) (q (w 0x1d545b540258012 0x2c080805b0022 0x9e49c80db0296 0x9c0b6882d006d) (w 0x24e402d80db004a 0x52c004800500ea 0x126c01d812e8013 0x17345e085e30b92)))) (q (q (q (w 0x2e9c1cb40258b16 0x2742013c011026a 0x2d642918797111e 0x1dd437d82e70882) (w 0x18943a287670e3a 0xde00880670cfe 0xf4c21d85e50425 0x1d1433f861b006e)) (q (w 0x19c38e87750df6 0x29ea01bc7670022 0xdc5d98045856e 0x4c00288f708aa) (w 0x9c07b852f00f2 0x4d40088a0f0206 0x2f4c017813f0dae 0x1ea023cbd501b2))) (q (q (w 0x24c2022c005008a 0x162c10785d704ea 0x72025c7890302 0x1143a28031019a) (w 0x1d9c02383770096 0x1e450780f70206 0x1b5c38e87750df6 0x19c5ea8bd3027e)) (q (w 0x72023c1350022 0x19c1bb803101f6 0x87412740318022 0xcb42c880d3034e) (w 0x8ac1148275087e 0x92413b404b8b9a 0x207c07d804b0ca2 0x162c5e085e30cfa))))) (q (q (q (q (w 0x7a40bf8036809f 0x12c1b986510446 0x175c33e881f003a 0x1d9c3a280310b16) (w 0x1dd400880670e3a 0x9d4110401d8df6 0xc64e181ef092a 0x162c2eb804f003a)) (q (w 0x1c743ba86fb0e8a 0x4fc36b89390192 0x1d9c008806717a6 0x440188066803b) (w 0x1fa2018c58b0bae 0xde52081f7041a 0x304073834b0125 0x15ec2ba8798809f))) (q (q (w 0x14612b84050a4a 0x7c42ee81c3111d 0x1fa4028852106ee 0x19f4425804f029e) (w 0x1c743b3801d0046 0xdc49c80c900ea 0x11c32a810100b6 0x1b5c09a801100ce)) (q (w 0x765ea8bd3027e 0x244177882d1329 0x108413380330126 0xf5455d87968047) (w 0x3a41df80e30126 0x53c1b982f901ce 0x32403a83fd07fe 0x40402d8b331272)))) (q (q (w 0x195400e867f0c2a 0x2f4c09f86d7008e 0x4409a806717aa 0x2aec2e28796806f) (w 0x1fa404980e9069a 0x101413380230066 0x24e400e8b33006e 0x1954080805b00ea)) (w 0x2f4c09f86d7008e 0x4d4008806717aa 0x3b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769933346462318598),(4,14429692049),(6,98967590600843),(7,139104932995279),(8,1761313),(10,3033037474736217297268485768767508926985019406),(14,128652659212321),(15,1085494517749588166),(16,9298276034508116336695),(18,255045873156938267499876802578),(19,65894242384129611611045921),(20,235859405758615),(22,1139544861982433437),(24,3689596530865102569491),(26,9334597487985141678112),(34,70730683825116388485349511),(36,1035941169362157582),(37,8783060814951904845046589545521170),(38,139104395567159),(42,1121525515335147634),(46,13060808273374600577066),(47,66528037437472),(51,1753174),(52,103367400792108542871592982),(61,1040445877024596103),(65,16107331696),(66,1085496717980836020),(67,1585329197416046624),(70,442401),(74,1139547609620979900),(75,9335174030107010637969),(77,995415378846400626),(81,1085497268072161446),(82,1121528813870399654),(84,10201292833),(86,131957099724814),(88,120410952581174),(89,124259512541298),(91,1747451637243011144),(92,8117288054694513631372),(93,14161445043),(95,16644243488),(99,9149841795977482289158),(105,117276946786430853025415202),(113,14228750536),(117,11585672299648100302898),(118,1245217),(124,126454307012641),(126,517963988618002443),(131,1058466873409249419),(132,932329795529916561),(134,46549178528775537680457746),(138,175938504687648),(139,1072102623199668093600322035730),(141,1121514518407086194),(145,4766911016672049768654339180806282),(147,981868841540862042),(148,139103053766856),(149,139104931954745),(150,1121520566324584562),(151,31133529438102815655477258),(152,76171477279255118197964914),(155,175925618778137),(156,14698537099),(157,21475074065),(158,1139543212648005808),(160,463918595677175822),(161,48383813427217),(171,30225174861921610354475014),(173,91819019944070),(176,124804368777350),(177,14905419600110310195234),(183,9335174030111171895410),(185,202317723697169),(186,9298280541963484373107),(187,194621209362531),(194,6125540270295956658545212006924322),(195,8671010162719537586375),(196,11275657350),(198,6125540270296067348021251699720226),(203,127008761233542),(205,9335174027361318961352),(208,9150666051479267647654),(212,129207784661199),(215,11544125578),(217,11142950439680048193591),(219,6125535306748698934758688518455302),(220,136353266909216),(221,1117024664419942432),(223,15680218884401243963404),(225,9186996507748172447766),(226,1058472920723611762),(227,1058470170803470504),(228,76473745650166570851860680),(230,1121528813870252205),(231,76170444013849974603464852),(233,1823976541990764550),(239,6912663566),(243,66526628208672),(245,4125806661722910743014263376425447106149679138),(249,63229099458579),(250,99517816004722),(251,12081062034),(252,1666466566462398514),(253,1139527816330846322),(259,63229099917365),(260,1657391190910009447),(263,63225945579546),(268,114907086028887),(269,8080637785666051260531),(282,1841990940500246534),(284,2751725593),(286,8120827929),(289,136904768290968),(296,3689619060958806884358),(297,29),(304,1121528814205796553),(305,307039356319764441765379637276),(306,1117019159479017527),(307,121510733349021),(308,10200817688),(309,136905574072434),(311,139103053611165),(312,131956831289383),(316,1441218405239021600),(320,76171182131347190535807111),(323,1062978718233100426),(325,1824012830304206920),(327,76171477279255116050219122),(328,1040445326866129038),(330,1747451636638908488),(331,47834259308566),(332,132505379938511),(335,76473450484245341574242449),(339,846849518089030855946956030024),(345,1080947480969535511),(346,14430101639),(348,126453501706273),(350,7504776309180865650941055413141510),(351,986399382491603098),(352,1837523629186318408),(355,9335137998014544224463),(356,1751918947952836614),(359,1012735900393213761052850970642),(363,623997044324473768516387455091),(364,1139539913509404845),(365,136355549880457),(366,1396182411850997810),(373,2211005499581924213504224828604426),(374,420),(375,132505379938449),(376,8043744285425212391538),(378,544997684231725112),(382,76171514199764863850987635),(383,596734554919356978718689050764),(387,579422134970316159343226077299),(388,626470505813202230350223360140),(390,36272091640008665385730100),(391,12175256457150223441930),(392,43435876941838),(393,1666451723256750181),(396,21475205152),(406,1751943688038268943),(410,1139544861982556253),(413,1504246261309063182),(415,1504245711217672206),(416,1117024656499859488),(417,309519165997517732022256468002),(418,1121528812528042168),(423,1085494517749325969),(425,8120623136),(428,226506979254304),(431,132506923425997),(434,8523382166934332252302),(440,139104932872306),(442,1135043459901522009),(447,76473598062703732787036274),(448,846853145309220565352855535686),(452,120410819158130),(453,132505044328583),(454,707147614735442062),(455,120410953375858),(458,120410684416114),(460,963886882650996851),(462,98967590600871),(471,19109802627393729415829663466943430688),(473,9003002017000365203609),(476,63228495937591),(477,12765664863547799822410),(478,1540279456911474758),(480,1540279456911376406),(481,1067469673812541582),(485,139104932995150),(487,6368924221690398223423438432845830),(494,1824026575273435208),(496,1504311682318065678),(497,9335137998015014060238),(503,1139547607003398258),(504,8892299034010014261387),(505,136905372786720),(508,9335137985368885264541),(512,136349911810081),(513,37480722275694266527842348),(516,1080990361922764822),(519,124252666609715),(521,1824007879146037254),(522,2515288693821595278891962281033762),(523,307045703955184262902748741664),(524,1139540462795399282),(533,871610736320549318882520326214),(535,68727262109756),(536,1504258906229694481),(537,131951865233441),(538,12618090910408166268998),(539,119857237147681),(540,97863179329587),(543,15975330758034060361742),(544,193520221225040),(545,1585333595462623264),(546,616563960638516779381772697632),(547,75264524660120517112094834),(549,1058466322848104590),(550,194620672491619),(551,194621209395299),(552,15705333875),(553,129208120270962),(554,15705358563),(555,15436898419),(557,9335137998015416565948),(562,9187564043223227007144),(563,1612415116274950179),(564,9187564043225106022514),(567,524942495822559030177147486344),(575,56630150881291),(577,1837523629521952844),(584,13282160193960348811304),(585,15503909071),(593,136905372598441),(594,7416298266895443984529),(597,11807051250635356586016),(598,8670960626971927199878),(600,990912328974418034),(605,4694475664285441633123424192337446827991564322),(615,172627352502283),(616,247603725516224686323537100806),(617,13429788193594314154028),(623,1058470171004977307),(625,1085494517749637321),(626,1121528812594897041),(627,9335174029561348718773),(628,1058472920119132274),(629,1135039063399170220),(631,1657386792527921231),(633,707149264002883726),(635,136905574121504),(636,9335174032310597722319),(639,1058456975187476648),(640,517944196536213526),(641,1058473471284412530),(642,131949113770035),(643,8356649896469945385711592165097504),(644,1139543210299138205),(646,1032518461565267796313330081818),(652,120960977133715),(653,136353804386393),(654,1139547610090717298),(655,134155586650226),(656,134154512908402),(659,1040449725651321031),(661,76473708761182573486997692),(662,138548129792033),(663,54105334093007506828837000),(664,13724936101522781667380),(665,1024032),(666,139104933027954),(667,136905641074802),(668,136904365744242),(669,139104664330354),(670,1139531664151781490),(676,9150688572223633391731),(678,9298280541963484291187),(684,206716307021912),(687,1693419987324821559),(690,1121530463137374361),(692,75264524642109967228846253),(694,7584153680),(700,8560329705974331482318),(707,1139544860908814445),(709,432),(711,8671005660219421343883),(712,14315123789751604543522),(715,15089887040847405711394),(716,3449143),(718,2810167),(719,3547451),(722,3186959),(724,3318031),(726,139102919409821),(727,3186967),(729,14499591230488700059682),(730,14647165183078376472610),(731,14794739135668052885538),(732,3187043),(733,517973337956999210),(735,1085496717980950733),(736,3285347),(740,344102),(742,3547439),(745,990912328639283339),(747,3547447),(749,4026941466),(751,1855549574514081824),(755,62871780292669494613074056),(756,7181140018),(758,3547457),(759,14430126215),(761,3318091),(766,55497419007054343473973257905663180870),(767,1058470171139219594),(769,129207784521866),(772,3514703),(773,3187027),(774,1035908187906162790),(775,172630506700850),(777,3449175),(778,3514711),(780,517964540790104090),(781,3514715),(786,3514721),(787,8389017642),(789,1080944184179867760),(793,6937153602761000305435512970862614),(794,3449191),(795,138552290164768),(798,32989040082969),(802,3481963),(806,1116972981198831736),(808,30790016974870),(811,213862662881379),(813,3449203),(821,66497856833787026402918539),(823,343),(825,66528238829624),(830,416),(831,428),(832,424),(833,4243215057748501389391),(835,10201727009),(836,10470162465),(837,9003029041347177382002),(841,119856431841313),(842,63779392602162),(853,8634004027399043727402),(856,1135044010866016371),(857,1017933926604423282),(866,335),(869,3355787290),(870,72845455256526777952116878),(871,1504253408134668358),(881,80273610948662),(884,139104060121269),(889,5906235424),(890,1058473471284396146),(892,7464223873909382567510261274869794),(894,124259646742642),(896,124259109585010),(897,1139539913039126667),(900,9335151511563212128460),(905,1515552),(926,9150670557827942711496),(928,9335169526510470668403),(937,12323560061603440197706),(938,1548320),(941,8389492828),(942,931043344219167655751412285492),(957,1080962878159519856),(961,1116991675178483832),(966,8670987648570161209459),(976,13430670897469796474912),(979,120410953269362),(980,13429788191944845393964),(981,981902930495455347),(982,1504264403250921542),(983,623994324019996184319509495980),(984,450585),(988,126454307012669),(989,262173),(992,1058473471284658290),(995,100953939941839588544659470),(996,563012083009732650),(997,50033148035101),(998,66527433523256),(1000,517972787932512298),(1001,3800421136337516027918),(1004,1058466873409683663),(1005,136349106503713),(1010,166033168457770),(1011,2515288693821595256373964144181282),(1013,139104932823154),(1014,113813010046991),(1017,136355548889145),(1018,20267753486),(1020,1396182408629731366),(1021,21475860536),(1024,139104596893867),(1025,37783396492987540009615392),(1026,1139543212648366288),(1028,1139543212648317130),(1030,458784),(1034,3481935),(1035,62128313196576),(1037,1085494517279621265),(1040,1134987379708313724),(1042,1139531116141191322),(1044,119856968712225),(1048,9187577554025263587538),(1049,58830449360938),(1050,1085496716772851885),(1052,1139547610761625714),(1053,1053968764360220726),(1054,359),(1055,3088727),(1057,1657461567976308849),(1059,136353803870262),(1068,1139547610090455154),(1069,9335110967620351402099),(1070,139104932921458),(1071,1135044009322422387),(1072,1139543210634641553),(1079,981902930159935603),(1083,120410080493651),(1084,16644513965),(1088,126458467663911),(1093,7181058074),(1094,16712007737),(1095,1117021357562339383),(1096,1121528814205984944),(1098,6174670880),(1099,136349642858551),(1102,1139547611097522389),(1103,57181517660198),(1104,1139544862318485692),(1106,1612345298024710199),(1107,129207784136843),(1110,12618036865563303231567),(1112,11807033228531675357216),(1113,1139543212648317098),(1114,1135044011469906035),(1115,1139544862318485724),(1120,1630362445917413455),(1121,3416427),(1125,166031557738513),(1127,199018853261410),(1129,129758144512172),(1131,9335169526508390031475),(1132,1058466322915647630),(1134,1139547609218121885),(1136,136349911293980),(1137,78621994049578),(1142,990912328974876819),(1143,136903627808882),(1146,1504317179809054790),(1147,8338910223695174844530),(1148,1049465171444646094),(1149,1135043460169924701),(1150,16710967353),(1151,12765664862997775466522),(1152,1585329197147611168),(1154,1139547610694869106),(1156,9298280541963685331113),(1158,9335169526511544582259),(1159,74962293205176722878677106),(1163,8670956116770867437683),(1164,68725584314442),(1165,9335174026808475754610),(1166,127007620407462),(1167,14429610098),(1168,1058466873409724530),(1169,1121528813870252208),(1171,226507515756569),(1174,689133216293068935),(1175,1139539913509298381),(1176,1396179110161997862),(1177,1585333594590093344),(1178,9187577553474702426318),(1179,68725584363552),(1180,86321730297995),(1181,114363102478471),(1182,62128581705807),(1186,202317723697231),(1187,136904701657257),(1188,190221619118109),(1189,136905574195431),(1191,129758143275051),(1193,8707921672962785788108),(1194,12322934004626561294410),(1196,1121528814205984976),(1198,1139543211641249949),(1200,1139547611097522345),(1201,118211795402866),(1202,297137346941367964621597106216),(1203,111230326070596813047300186),(1204,9187564043223025680528),(1205,9298240006267967611082),(1209,131955220422710),(1211,6789217058629136621704),(1217,16711065657),(1218,114363102445713),(1223,931039717331005828323848421448),(1224,14430126233),(1227,11807033183452638183479),(1228,1058472916428152946),(1230,84122774093878),(1232,8080642293117458972786),(1236,1139540460714762354),(1237,136901345615986),(1239,63225609928730),(1241,517963990832963606),(1245,1441288235904745504),(1247,815239503753166984),(1249,1396163716931960851),(1250,129207382007947),(1253,9335137998014275797193),(1255,63229099696154),(1257,139104060407840),(1258,8389484599),(1259,199027511287915),(1260,31339772796970),(1262,136904768422005),(1263,15503908999),(1267,1121528814205788361),(1268,127558852821160),(1271,136904768807138),(1274,1085494517682217105),(1275,1121523315976560841),(1276,1585335794150318160),(1277,66526292607008),(1279,166033437286455),(1280,14020966784797604806688),(1282,21475860512),(1285,9187527986388124172342),(1287,720660613043462279),(1289,1139547611030405333),(1290,1396179110161997846),(1291,1062978718233239690),(1292,130306826453197),(1296,175925551767584),(1308,1085496716705276043),(1314,98967590600758),(1320,136904701190297),(1322,9150666051479267508390),(1326,139104932528309),(1332,29058629664),(1334,86322065752118),(1338,16644243513),(1339,136349576011830),(1356,13355924648408021327914),(1359,124806650757288),(1367,13208332681419566997559),(1372,127007553347719),(1373,136903225057464),(1376,491576),(1378,1040455773166624934),(1381,126457662259239),(1382,1121528813870399656),(1384,15703916587),(1386,136354877866023),(1392,1121528813870096557),(1404,139104932503705),(1406,1139539912234213546),(1412,491552),(1413,921139219441970303187357696050),(1417,4125806661722910743014263376384913609589063714),(1418,33798608172834084806772845579529702251787645681698),(1421,1135026962529230864),(1427,136905372786872),(1430,1134957139782451232),(1432,1139531116342124698),(1435,76472675473257231524511897),(1436,136355146301483),(1445,136353266909241),(1446,1116991675178483769),(1448,1139540462795194525),(1450,113260167282721),(1451,13651108582384393183287),(1458,131957099724843),(1459,131951596797985),(1464,1139543212648317100),(1465,138554169589803),(1471,1117024663345430617),(1474,175929980952608),(1478,1139543212648317117),(1483,109412029908202684592807978),(1486,8892393622246639878282),(1487,1414268831929294898),(1490,8486488680436583743688),(1495,11438062316062449205298),(1498,74962256293718157952106630),(1499,9298280541963685781730),(1504,413),(1513,128652524994593),(1514,128653061865505),(1515,6174736416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc035843f0b15 0x1b5c38e801d013a 0x1bec5ea8bd3027e 0xccc4a4401d8eea) (w 0x80432840238f96 0xce14586610a62 0xde5e085e31161 0x10602080431065)) (q (w 0x10e2021c25f0c79 0x604557822503d2 0x1c54341871a808f 0xd45eb404f8e22) (w 0x14612d818c806b 0xa52029c45307c5 0x10441a883810c16 0x1bcc30988150d9e))) (q (q (w 0x15e176868117ae 0x32c30989b30c65 0x1442027c04f05da 0xd6c379406183e2) (w 0x1c5c20b872280c7 0xa3415d40778e36 0x22b4150842a8117 0x1db43ce878f06aa)) (q (w 0x223c38e408f8e96 0x15a048c833101a 0x18c2049c7110e2e 0x1e0204cc44f046a) (w 0x5b40f240a18ab2 0x4f4450829f0a92 0x1dba055c4d511ae 0x124c03340af8a66)))) (q (q (q (w 0x143c534865c816b 0x1e62061c52504ae 0xa6427140c58a66 0x73a065c42304de) (w 0x61c37e870103ea 0x65c3018999017a 0x1ec2298a39121e 0xd742ef407b86ce)) (q (w 0x3761ea80b481af 0x37e1aa850709e9 0x3960b184070515 0xafa073c1ad0319) (w 0x37a074c1070246 0x14cc3d240f18c9e 0x178c18c80f081ff 0x13541638b9c81e3))) (q (q (w 0x19a080c13905f6 0x13a2082c49303ce 0x114c35983891332 0x117c23084ee820f) (w 0x1424161898e8223 0x1b1c5a685250c76 0x97446b85830b66 0x284276825704b6)) (q (w 0x44e11b823b0dc2 0x147a032c065065d 0x54c0ec41198892 0xaac1b1801e8243) (w 0x1fcc1178020803f 0x49622b81a88247 0x1e243b886f701cd 0x52e1a9871a81cf))))) (q (q (q (q (w 0x91c25984d31065 0x165c32586631616 0xbb432d825904b6 0x13d40de8414829b) (w 0x121c11b823b0412 0x546169873c829f 0x576154896301c5 0x54626a81511009)) (q (w 0x57e26a89cb0e79 0x101449041659342 0x11842b94167810e 0x5741e6416988c6) (w 0x5961c7816482bb 0x22b20c3c5b9016d 0x12c41b9806707aa 0x1db20c5c4211662))) (q (q (w 0x248a034c78f00d2 0x2aec22d418d92d2 0x2034584822704ae 0x1504177418f900a) (w 0x6320c8c8050ac6 0x63624b85790ad2 0xbba0cec34f1599 0x11a20cec19d113a)) (q (w 0x1504071419f8946 0x5360a68b088347 0x6c60ba854d07f9 0x4f20e5c96b07fd) (w 0x2e344598b710382 0x70614d87a6827b 0x73e1c785351269 0x672095c12b1019)))) (q (q (q (w 0x67624b819108a2 0x7462b5834511f1 0xa8440688fd08e1 0xbb431a871b1076) (w 0x796313879083ab 0x1bdc49888fd08e5 0x18d42cc815302b2 0x174c0b041e785da)) (q (w 0xf242f783ad0a32 0x38a0f7c3831062 0x7bc35881f5893a 0x1bec3e4870a83df) (w 0x149a0fec15502b2 0x7fe1e483cd0706 0x1f62100c5370acd 0x72102c1750a9a))) (q (q (w 0x149434a42098fea 0x41c2df80e2841b 0x1f24392421188a6 0x20ec38e871f15a2) (w 0x2660ac80988427 0x112a031c3df00c5 0xc2d3415980fa 0x85e00b800380e6)) (q (w 0x161a110c03b013e 0xfac34a84b50a4a 0x19f4461840507d2 0x81c1f682548463) (w 0x7b62c5859f03da 0x58c097841303e5 0x12dc26582e903da 0x1b8438b883b0b76)))))) (q (q (q (q (q (w 0x60c0be867d1186 0xd340cf41ed8e36 0x7ce5eb8895108e 0x21c15081110bf9) (w 0x81e1e983d106aa 0x2c08583010435 0x8ce1c888ec8437 0x2640678047052d)) (q (w 0xa84557847f1386 0x162c2eb84af0302 0x172023c2ed0c6a 0xf7419982a10c5e) (w 0x27ec1ea844300ae 0x15e33f86251266 0x147202ec44d0a29 0x147a05dc8590176))) (q (q (w 0x143430c423583ee 0x9160678098846f 0x19a0b0c1611769 0x128407142498022) (w 0x9ce03f858e84ab 0x916557847f0489 0x159a0e1c3770385 0x114a13fc49d0346)) (q (w 0xc12141c44916ae 0x22e30181970116 0x93a05ac3d70169 0x3342684285857a) (w 0xa3620981628517 0x162c0a585d705b9 0x23fc4b3429783e2 0x12f426184c505be)))) (q (q (q (w 0x45c07b89af034a 0x3343fc831302a6 0x186c2eb865b0192 0x162c17686510c9e) (w 0x8bc22b8bc10cfe 0xa660f882490022 0x5ca092c125052e 0x169425e8073098a)) (q (w 0x34c00b803d034a 0x6040ef87e5044a 0x178c0f8833104fa 0x175c2e68bc10c9e) (w 0xf410b42978b16 0x77c3f282251386 0xa5c12481470302 0x7c42c585cd0bae))) (q (q (w 0x1c1c3c0879d0f1e 0x49622b8331024a 0x1dc407c81030219 0x6ec12480cd0302) (w 0x54c11786510192 0x7c42c585d70ff2 0x43414c81ba821b 0x334167410d824a)) (q (w 0x23c03482e10906 0xa8416f85ad0eda 0x6ec124840112aa 0x19fc31086090c2a) (w 0x1e743c78bc106aa 0x43438387810e96 0x1a622b890d024a 0x17e4298839f054d))))) (q (q (q (q (w 0x23e2db85b30cbe 0x9dc37b825b04b2 0xf5417a848d091e 0x40c013410d88be) (w 0x7a40178a0f0a42 0x1a6c5d7862b0192 0x43404184330812 0x18542f185d70a4a)) (q (w 0x2f042c587cd0ce6 0x51c09a83310cfe 0x514134824907aa 0x44139822f0ade) (w 0x1ca013c06906a6 0x192400b87a102e6 0x34c2da82250b4a 0x175c12d82470356))) (q (q (w 0x178c32783590b9a 0x77c2e4822b0452 0x20345e0858b1612 0x1e743c087070662) (w 0x12240ab821e824b 0x31c2eb81ab034e 0x11242c585c9113e 0x14bc07b810311ee)) (q (w 0x4c0178a0f01b2 0x1f413484f30c9a 0x1f6c200814504e6 0x2b5409281350022) (w 0x9c3c0879d0f1e 0x81c033402780d2 0x9c0dd40c782ce 0x24f41d28402824b)))) (q (q (q (w 0x9dc086825b128a 0x9120b3c3d5091a 0x9c43a384091386 0x175c31a81670f16) (w 0x19cc30a85e30c9e 0x2f042c582ed0f9a 0x15bc1ea822f0cfe 0x1a401381250492)) (q (w 0x2645574125895e 0xbb42eb86351386 0x1f4c038806f0b16 0x2b541aa81bb0492) (w 0x4943a5879d0f1e 0x9e03484af004e 0x5941c782ef02bd 0x14aa04cc4d50832))) (q (q (w 0x20141b18b0904ae 0xbb431a8473090a 0x26c4e941258f1e 0x18d455780670132) (w 0x4943a584d505da 0x1a41a9878f15aa 0x1a6013813d0892 0x86204cc83d155d)) (q (w 0x121445b8805080a 0xf5433987cd0a4a 0x1f40a88348824b 0x8bc092415186ce) (w 0x4960348249004e 0x1f6c0a880990e95 0x1a412481250f1e 0x9e013813d0892))))))) (q (q (q (q (q (q (w 0x572034c10302b1 0x113c452409985e6 0x9344718132824b 0x91c128415181ee) (w 0x32406781510b92 0x175c24587f90446 0x1e440c0858b0f9a 0x8bc12481350f0a)) (q (w 0x5661178ac082a3 0x9c0a8815d84be 0x5461a9824907aa 0x13cc00180130c99) (w 0x1d2c03581ab04e6 0x2b0402581df0b92 0x4fc0a389c30dba 0x14cc00882490fb6))) (q (q (w 0x178c2eb859f132e 0x97c56a8bc10b16 0x1c1c3c087a50f1e 0x87a013c02702a2) (w 0x7e447c4151881e 0xfba0afc56b0ace 0x26a0b2c91b1356 0x6da04dc7eb039e)) (q (w 0x8944e18155019e 0x91c0b3c1810fca 0x21bc50980e282e7 0x59c37b8b12836f) (w 0x203410181f104b6 0x2f042f18b091442 0x196c2c585d70b9a 0x19c18981bb85da)))) (q (q (q (w 0x115c0d4892f036e 0x196c2b78551095e 0x9c095802705da 0x118c22e8510839f) (w 0x19240f385b483f3 0x11840de83170f52 0x2234242856d09e2 0x80c5e0864f0ade)) (q (w 0x178c5848a21101a 0x33c16441bd9782 0x57c03389c303cf 0x894069847f044e) (w 0x9c43a385051262 0x6f437f87790f16 0x196c2c585d70b9a 0x12bc0e7812b05da))) (q (q (w 0x604498415f804e 0x9640bd8b12837b 0x1bdc0f8825b1262 0x12f20e7c277037a) (w 0x81e3f281a51086 0x85e12781a71625 0x8a410386f703e2 0x73c11382750456)) (q (w 0x193c2f1856f095e 0x167c2eb85cd1782 0xbb432d83130b16 0x115c0d4815f0022) (w 0x10fa103c0270aa2 0x270c11282370442 0x9c42828769028e 0x6a418982070dfe))))) (q (q (q (q (w 0x162c2eb867d08ae 0x92400882ed0cb6 0x227a103c33102be 0x59413442198302) (w 0x8640b2c0f9028a 0xdc4224885d090a 0x81e0af8027040e 0x7e411281e70b21)) (q (w 0x8a40f889c3034e 0xf40aa81bd0456 0x79e0c081df0fca 0x9d41158229042d) (w 0x1bdc3b881f1039e 0x9c2a884af03ce 0x2f042f182490ade 0x162c2cf85d70b9a))) (q (q (w 0x79e0af82ed0cb6 0xf44e181470005 0x77c3f286e5054a 0x17340c08aaf114a) (w 0xbb431a858b0bae 0x11240b2803d8492 0x79c0b2c02706e2 0xb220afc15f040e)) (q (w 0x77c4e18225002e 0x69c58985910302 0x8a4267824f02aa 0x9240e782750456) (w 0x277200bc1f103f2 0xdcc23a8695090a 0x3241e683c90536 0x18d42c585d7044a)))) (q (q (q (w 0x25ac25641e785da 0x19a103c2fb0502 0x6ec0c0821783ce 0x203429982270f22) (w 0xbb432d81f90aa2 0x3dc084421f83e2 0x12bc0af821e8213 0x178c00b4221804e)) (q (w 0x162c2cf85d71782 0x45a11bc2ed0cb6 0x91612480c9019a 0xb24318837b00b9) (w 0x5fc02ec5970b22 0x89411582290302 0x69c07b82450ca2 0x189c10784cf02aa))) (q (q (w 0x7c40fc823704be 0xbb42eb859f0cb6 0x12bc11082490b16 0xb22110c0270aa2) (w 0x8944e180cf099e 0x31c40b423781a6 0x12bc3c8879f0e9a 0x18245e0864f0c42)) (q (w 0x77a063c3e50cfe 0x1e44126c8a50fda 0x2814138c2ed0c6a 0x57c0d482fb0892) (w 0x31a140cbc10bc6 0x8840af82810a66 0x32404c8270818f 0x59c112844f00ce)))))) (q (q (q (q (q (w 0x34c11482470b72 0x7644068b091442 0x1c2c3c287910302 0x17345e085e3095e) (w 0x266299858b0bae 0x1b403380091635 0x77c02380870dbe 0x1e443cf874d04a6)) (q (w 0x2642998bc10c42 0x21e110815f018e 0x26617686350499 0x26415c806901f1) (w 0x21c0d482fb0892 0x266262894e80d3 0x31e3c880470e99 0x1b9406986570079))) (q (q (w 0x12bc0c080471582 0x97c0b4858b0b9a 0x21c1248069018e 0x2f04338815f0442) (w 0x33416683c0807b 0x8a4025834312ca 0x27e427a84cd0456 0x1d0c1aa894504ee)) (q (w 0x5a401e86f70f16 0x154403480c704be 0x21c124822102be 0x19c432786210bc6) (w 0x18542c5859f1782 0x208201ec0270cfe 0x6ac27980030026 0x1f405486df1386)))) (q (q (q (w 0x51c0c087e503be 0x1e44296876f04a6 0x175c2e682490e16 0x492009c3310b16) (w 0x34c00185b90036 0x1f940ef81550356 0x9240c089c31582 0x18d42c585d70b9a)) (q (w 0x260c217401b85da 0x51c00d876504ee 0x5a419885e3095e 0x44139801304be) (w 0x8840af8bc10ce2 0x4e01e8027010e 0x92425780470035 0x8a41e9830c808f))) (q (q (w 0x10bc4fc8441099a 0xd544a282770816 0x11c3c587650e86 0x178c1248551028e) (w 0x97c0b4864f0c42 0x4c0638bc10ce2 0x8840af8027007a 0x3f2009c0870492)) (q (w 0x270c06782c90356 0x34c11381e700ce 0x1dbc0c08931044a 0x175c2e6870b0f22) (w 0x196c0f881f90b16 0x102c500403d85da 0x1a65e086710bc6 0x6a4043c5330079))))) (q (q (q (q (w 0x9c0098457001e 0x247c1f8882081fb 0x46e477811b056a 0x1f94101822b02e5) (w 0x175c2e68b09101a 0x46c092c0670b16 0xd7c1e587850f22 0x14cc01380130662)) (q (w 0x9542b540fd81fa 0x424107411b8402 0x20a4349825f024e 0x246404c875a8213) (w 0x9241bb81f10c4e 0x4413981090816 0x115c00781a9007a 0x266013801301fa))) (q (q (w 0x13fc03e89ab0d0d 0xbec46c84a3106a 0x1f43664109888e 0x4d415c80f906ce) (w 0x158c22484850432 0x279c071853704d6 0x90411f82f109b2 0x3b408480110236)) (q (w 0x4c07e809906be 0x2e940714099804e 0x23d413040fd916a 0x1354404819b05be) (w 0x1ec436041098b7e 0xcb406941278a66 0x6040a089311386 0x34e3a6870b0f22)))) (q (q (q (w 0x17340f881f90a66 0xbb432d858b0bae 0x19c10d860305be 0x26401385bf01fa) (w 0x21c0098457027a 0x4c22b813d004e 0x75c19d8aca810f 0x9143ad8225087a)) (q (w 0x83c25e80f7098a 0x189c12f8155034a 0x86c30182df01a6 0x175c2e681f103f2) (w 0x196c33f86090b16 0x4f4124801105da 0x21c009809908ae 0x5fc146888081a7))) (q (q (w 0x2854112822b0452 0x69c10780f7048a 0xf4313825f02aa 0x175c069831303e2) (w 0x44176865b0b16 0x4c22b813d010e 0x704452403d804e 0xbb431a80b30892)) (q (w 0x10c4c886b6810f 0x10e1c780870f22 0x14e4042871303a1 0x1d4c19b81de810f) (w 0x229401186df0012 0x1e443b780870892 0x19fc30d86090e9a 0x14cc04d82ed0c6a)))))))) (q (q (q (q (q (q (q (w 0xf4009809b0086 0x31a011c0270132 0x19c01e80990a66 0x1d5441c40238046) (w 0x9c009802309aa 0x6c3a14023807a 0x594011401b8e7e 0x192021c099007a)) (q (w 0x135c17b841f06d2 0x19656082270236 0x12c00080fb04a1 0x1943b28ac10456) (w 0x11c23382b901f2 0x167c25781470036 0x92417686350b16 0x2f04338825f02d2))) (q (q (w 0x8c1248043018e 0x2640098027007a 0x4e08483e28003 0x8ac114825b0975) (w 0x20342998b0905da 0x12bc1a987070f02 0x6e0f8800108da 0x3dc4d781d7087d)) (q (w 0x24c40fc8153022e 0x175c32d80c9019a 0x9242c582ed0ca2 0x8bc00d802383e2) (w 0xf62f687fa804f 0x11340e9837b0a29 0x164411285b902fe 0x3dc0d3824502c6)))) (q (q (q (w 0x196c2ed824f099e 0x8ac11485d70b3e 0x8c2c582ed04ea 0x9c383878103e2) (w 0x11b4257801b0492 0x94c36e401b8002 0x10e0408916804f 0x11e067817f0449)) (q (w 0x65a025c1a700b9 0x32406c83c10536 0x96c3f386f880cb 0x2c2432783590103) (w 0x1e743c087071782 0xd4c406822b0452 0x4f42b7846d095e 0x21e000801b08a6))) (q (q (w 0x21c04cc35301fd 0x26e0fb828e810f 0x12641ca89e902da 0x114c08382110262) (w 0x19cc2eb81508167 0x121437a40c78b16 0x114c06387cd02f2 0x1bd40ca89e8818f)) (q (w 0xe72067c45305b6 0x3cc4df88790326 0x1942ce822281a7 0x3e60bc80d30192) (w 0x3cc2af883f00c9 0x3e437a81a1090a 0x114c0a283d504d2 0x8bc0678249026a))))) (q (q (q (q (w 0x65c01485d481f3 0x35406c822309d2 0x4d40bc80d30192 0x114c09e80cf010e) (w 0x8d2014c0010036 0x3cc46980d506fe 0x29540d0816d02d6 0x33c04381350052)) (q (w 0x400d8453027a 0xa428d80c68053 0x40438011045e 0x1c0c1cb40d38036) (w 0x36406084e902c2 0x89c07980f501aa 0x10040a282690052 0x21c008813501a6))) (q (q (w 0x6c229813d019e 0x3e404340298002 0x26a069c0010036 0x89c079897701aa) (w 0x97c13486dd1582 0x34c3d28145027e 0x21c0148135019e 0x31a04dc01b0002)) (q (w 0x21c117824907aa 0x1a2a063c0010036 0x149403d89530526 0x1d6c21786dd098a) (w 0x23ec09f825f0152 0x31c3ed87a50eda 0x6c229809b0166 0x21c00881350002)))) (q (q (q (w 0x11e43d5401b8052 0xa62b3856b0a82 0x285a03dc27f0ad5 0x107417b8585138a) (w 0x89c03d408789b6 0x1ee000801b101a 0xacc0e14087810e 0x13c43bd876915f2)) (q (w 0x2f0432789e9090a 0x234c26d807a8137 0x12740d188008153 0x71c4f484bd063a) (w 0x5c40b584dd05b2 0x6c00080a9018f 0x33e3748a5c8153 0x440682270051))) (q (q (w 0x149427b40298036 0x2a7c24f81f10a22 0x196c03d84db019e 0x6c000844905da) (w 0x288458a407b8152 0x7c414186ed101a 0x196c189846d095e 0x45e082ed0bc6)) (q (w 0x19c2b7801b0aa2 0x2a4014807b036a 0x2be43bd4029810e 0xb6426284f116ce) (w 0x2f04094819b0c9e 0x251c4f48485093a 0x26a03dc0110f1a 0x27a424284f10a0a)))))) (q (q (q (q (q (w 0x92446984c5128e 0x6c0008bc10c9e 0x400d807b018e 0x2be4076407b8052) (w 0x5145288268810f 0x26e01480010036 0x12742b1852500c1 0x26c54f84dd0336)) (q (w 0x1124008885b010e 0xa403d82ed0cb6 0x10da04dc01b0002 0x2a612480010506) (w 0x186176865b00c1 0x159454f84dd0059 0x51413480610a4a 0x196c04d80a9010e))) (q (q (w 0x6c03d844905da 0x182016c0290002 0x149427c818d0892 0x125c40281910ac6) (w 0x6c0148011005a 0x13ac46940298002 0x56a030c029005b 0x5d40d88233114e)) (q (w 0x81423d82d70056 0x6c0308497014a 0x72a015c0010052 0xac2df82f709be) (w 0x3dc43b402b8052 0x196c0f889af0a2a 0xbec143406185da 0xedc480407b8272)))) (q (q (q (w 0x28143cf40878f5a 0x18842f18637010e 0x145433f86091782 0x21e176865b03e2) (w 0x9d4114822b0509 0x196c2c5859f0046 0x14541bd81f105da 0xb7c0f88087008e)) (q (w 0x1ec10d81af0982 0x162c17685d70cb6 0x7bc03384eb0892 0x400d80290056) (w 0x21e25c82fc80f7 0x38c54f85451295 0x224442f836f03c6 0xac03d820512b2))) (q (q (w 0x21c000801b0052 0x4014801b00f6 0x694030407b8056 0xbdc01584490982) (w 0xdcc1dc406180f6 0xac22480611432 0x8a40f5402b80f6 0x1864068b091442)) (q (w 0x1ee0f881f90e16 0x178c32d80af00d2 0x11b42578bc105da 0xa400d80010aa2) (w 0x133c0aa804a810f 0x9d4114822b049e 0x196c02381f90046 0x162c17685d70b3e))))) (q (q (q (q (w 0x12bc04381f10492 0x1ea025c00108da 0x423684af0a66 0x2f042f180290aa2) (w 0xa600d82ed0cb6 0x1192015c02b0095 0x12e5938a51047e 0x1ee06d854d0791)) (q (w 0x7e4127815500b9 0x8a41158047099e 0x175c2cf865b04ea 0x12bc2c582ed0046) (w 0x6d423681f10492 0xa600080290056 0x28841ac82590101 0x1e143cf8b09101a))) (q (q (w 0x2f0432785e30e16 0x154423684af0a66 0xa4000801b120a 0x4b42ff80e28057) (w 0xa4c016405d8016 0x23dc0fb839702e2 0x81c4fb805d09d2 0x72a02ec453120a)) (q (w 0xb2040c3010216 0x38c24e850302d6 0x41c040860305ee 0x1eba016c453120a) (w 0xe5c0fb829302e2 0x20622984e911ee 0x204003800b0115 0x4402e802d08a6)))) (q (q (q (w 0x400d89050056 0xb440cf400b8052 0x1f04042853701c6 0x2c24b805504d6) (w 0x400d802908a6 0x178c13c80ea8003 0x42c5859f1782 0x89c10b400b83e2)) (q (w 0x1e240e781bb0302 0x7e42eb8bc10bc6 0x162c176865b03e2 0xd4c3cb85510002) (w 0x2d44440401b8002 0x58c0bf84c50826 0x203451081d90df2 0x27fc3c5814b0f72))) (q (q (w 0x48412b825904b6 0x6c0d689cf0bd2 0x193c2f181f103f2 0x196c2c585cd1782) (w 0x6f200dc56f05da 0x178c3c48017045e 0x162c2cf85d71782 0x15bc00082ed0cb6)) (q (w 0x3dc12240178036 0x6b44e785010242 0x6c0f881f9002e 0xbb432d858b0b9a) (w 0x178c10f84aa802f 0x6e00b80011782 0x7c40d689ff03c9 0x60411b82488053))))))) (q (q (q (q (q (q (w 0x1e2400d803d04be 0x7e401486fb0f32 0x167c32d801703e2 0x162c17685cd0bae) (w 0x55409040178002 0x4a441281c88037 0x19c24180648053 0x6e4562802b8266)) (q (w 0x5e4035814906b2 0x4542cb88e101be 0x9f41a981d90fea 0x193c2f1846d1442) (w 0x6c33f86151782 0x96412e858b0b9a 0xd040d68b0904b6 0x11444dd89cf01ee))) (q (q (w 0x7c40fc8bc10bc6 0x182016c2ed0cb6 0x7c40fc8bc10bc6 0x173400d82ed0cb6) (w 0x8342c0403d8b16 0xec26282c9014e 0x1fd42c886f902fe 0x178c510827d03b2)) (q (w 0x196c0fc8bc10c9e 0x162c2e6801b05da 0x96412b89cf035a 0x1560f885e904b6) (w 0x52459b866b0019 0x2ae44a386bb0c56 0x22545eb834d016a 0xa413787690462)))) (q (q (q (w 0x20c07b845113ee 0x2541cc8b30801b 0xb9411883ba8053 0x2403380290ed2) (w 0x343a388cb0d36 0x97402a86d90106 0x273c2f480f704ae 0xb42a8803d035a)) (q (w 0x186c2c585cd08da 0x5c2b781f10cfe 0x124c015400d8002 0xd64093874d0292) (w 0x1144016855101be 0x1854327801708da 0x3dc2cf8b9f0cfe 0x1e7c5108597139e))) (q (q (w 0x196c0fc8bc10bc6 0x17a412d825905da 0x189c3fa806b0036 0x3406281f1035a) (w 0x36000858b0b9a 0x47c1d580bd0731 0x134200bc4211662 0x96412d80cd02f6)) (q (w 0x17a401d850103b2 0x7410481ad139e 0xbb432d81f90b9a 0x162c2eb81f1008e) (w 0x6c00682490002 0x139a006c58b0b9a 0x442c80bb0416 0x6cc01b402b801a))))) (q (q (q (q (w 0x42c585cd06a6 0x24f42628334805b 0x14940868257128a 0xf54117867304ee) (w 0x15bc00681b30abe 0x2f04333864f0bc6 0x19fc30a858b0b9a 0x4016801d0492)) (q (w 0xdc4ff878a806f 0x162c2e6802d003a 0x104c17540378002 0x5dc44580910082) (w 0x58c318817f043a 0x165c07881d90df2 0x1e0459c822904b6 0x203458489bb1442))) (q (q (w 0x193c2e6801b06a6 0x45e0858b0bc6 0xd0401b846d001a 0xa4c18f83c2807b) (w 0xa4413787090afe 0xb8c131404180fa 0x1560d688c1096a 0x1fd402ec0cd0659)) (q (w 0x1542648033052a 0x1f34339848d074a 0x19f4461858b0b9a 0x19cc246808e8067) (w 0x199c1ea855f0142 0x8bc33f86151782 0x17340d681d902f6 0x9dc12d82590b16)))) (q (q (q (w 0x1565e085e3045e 0xf5408880331279 0xce02a8bc10c9e 0x6c117827704ba) (w 0x178c124846d0ade 0x742c585cd1782 0x1cc54c876c80ab 0x12dc16f803f0b5a)) (q (w 0x164431885a502ee 0x1e0412c825b0b2e 0x87430740618e0e 0x5ec0bf806104ee) (w 0x10040ec81470fea 0x167c46181ad00aa 0x162c33e85e30b9a 0x3401b846d1782))) (q (q (w 0x156000803d003a 0x55c2c8805d0ca1 0x5ec12c825b00bb 0x1724560807100de) (w 0x14940208747015a 0x51c34d8b650ce6 0x10cc3ce87f316fe 0x92402a86ff0ef2)) (q (w 0xdc000803d0022 0xdc006812a806f 0x183c4ec8276807b 0x233c262883904ae) (w 0x19f42f1859f1186 0x740d68bc10b16 0xdc0158449007a 0x2032015c00d0002)))))) (q (q (q (q (q (w 0xde000802b0246 0x8417a89d50f21 0x5743ce403d8002 0x4091803d0f3e) (w 0xac01b801d0492 0x2754019403d8002 0x6c09182490042 0x11b409f858b0b9a)) (q (w 0xac000801d007a 0x1e7a010c037001a 0xdc00e802113aa 0xeca010c0010056) (w 0xce29b841b0712 0x1e6401bc9ff0f21 0x162c2e68533007b 0x1bca020c0010056))) (q (q (w 0x12dc01d8413061e 0x19c0bb86cb0906 0x17cc2dc817f043a 0x16442cb81d90926) (w 0x2dcc3fa874d02c6 0x96c11587990f0a 0x173446180f104b2 0x2c24406853306b2)) (q (w 0x2f042c5867d03fa 0x842a8802b001a 0xee020846d0002 0xec3cf89d50f25) (w 0xd9201dc0010056 0x3ec01840338066 0xe449c80030192 0xcc3b780451042)))) (q (q (q (w 0x1ac27987850662 0x96414586508007 0x132c1e7815704ea 0xc3a6894500de) (w 0x27fc0bd817f0f22 0x14b436f81d90412 0x740d687850f3e 0x6c2cf8bc10c9e)) (q (w 0x84124858b0b9a 0x51c000800d0056 0xec0a28269027e 0xec000801d13aa) (w 0x364eb847c8007 0x2d2a00dc3d50069 0x1a7c40688cb0926 0x862c585cd0012))) (q (q (w 0x5c0b184130ed9 0x203444b822b0292 0x3dc0108067008e 0x273c12b825b04b2) (w 0x1e5c3c0800b03e2 0x162c2eb8b390e0e 0x2e016800106a6 0x95c0fd801f07f1)) (q (w 0x5e5e085e304f6 0x1fd42e4801900c1 0x5c3a588cb1612 0x1e5c005880d0456) (w 0x230c2c585cd1672 0xc00083530cfa 0xd4c013802d08da 0xab42f3860c8017))))) (q (q (q (q (w 0x26141fc84f305aa 0xae435b806b06ce 0x7ec4ff87f50f62 0x173409a815904ae) (w 0xc11780230b16 0x5e000800b003a 0x64037817b00b9 0x1bdc3b88743003f)) (q (w 0x9644ff87f50b92 0x8bc124815904b6 0x740d6858b0b9a 0x5c4ff87b88043) (w 0x162c2e6802102b2 0x5e000800b003a 0x17a446781e90231 0x160c2bf8257098a))) (q (q (w 0x126400680a28043 0x7ec2e483f902f2 0x19f4461815904ae 0x1d72006c01d035a) (w 0x2b04242865f04b2 0x13140bb84fd0b82 0xd1c16f84b51066 0x2f04333836700fa)) (q (w 0x7a013c67d1186 0x1fd42e486d10d86 0x56412d825d04b2 0x34344802716aa) (w 0x5c23681ad0046 0x74124856f045e 0x2c001858b0b9a 0x9d42f4400d8002)))) (q (q (q (w 0x7e01181f1002f 0x32c4fa853d0f05 0x38c29d8020804f 0xae40d886104de) (w 0xc242628059037d 0x18413689a9079e 0x64037817b0a7a 0x1fd42e4878300d6)) (q (w 0x9c3a5802b03c6 0x9a4132846d003e 0x1f6c2008145028e 0x230c00687811672) (w 0x19f434085cd0b3e 0x4005801d0b16 0x2b32005c003009a 0x114442e400d92c2))) (q (q (w 0x492006c497001a 0x7c40fc818103ce 0x7e11382ed0cb6 0x36c06a80290ec9) (w 0x1ac00c81330826 0x58c3fa85c90292 0x3dc12b825b0f72 0x1adc0d6888b0bd2)) (q (w 0x8ac00f87890dee 0x7e44068229045a 0x162c2e6800103e2 0xdc400582ed0cb6) (w 0x34005800108aa 0x3600580030002 0x740f880170046 0xdc4006c00d0002))))))))) (q (q (q (q (q (q (q (w 0x5e005800108aa 0x5c24b800d10b9 0xf2005c0030016 0x4005858b0b9a) (w 0x275401b400d8a66 0x2c2c585cd003a 0x262006c00d0002 0x5ec2e440178016)) (q (w 0x124414485308033 0x9642cb863f0cc6 0x157400c8ac104b6 0x1c2c3c283750abe) (w 0x6b41178bc10cce 0x13b4117802313aa 0x2c001800d08da 0x400e82490022))) (q (q (w 0x27543d24011802e 0x4005801d0022 0xfcc0014011802e 0x9a200bc011001a) (w 0x14b40a281e10096 0x233c262889113aa 0x5c00e867d1186 0x2c0018bb70892)) (q (w 0x6008800d0002 0x4001c5330e49 0x2f04327814e8017 0x1c6c2998b09101a) (w 0x1c5c046871f0e46 0x3625780010dc2 0xf6c01f87d100ed 0x18c06b82c100e6)))) (q (q (q (w 0x58c3fa84c90b52 0x193c2e684f10b2e 0x60c0be825904b6 0x17245e0858b090e) (w 0x1c6c38e8b090a66 0x23438f8ad10e46 0xcc400086e10e2e 0x131439e400d801a)) (q (w 0x4649d82df096a 0x29b40998149017d 0x97413d40178002 0x178c00080170d8e) (w 0x36c03340179782 0x249c14d86a90782 0x29dc379834d0692 0x19fc30a8bc10e46))) (q (q (w 0x5e00080170192 0x76c0ee81ab025d 0x1b8c12c825b013a 0x5c035807f04f6) (w 0x2f042c585e30b9a 0x5e000871b0e2e 0x281412b852b0e49 0xe2c5e085e304f6)) (q (w 0x27ec15a80668033 0x1c74008834d0e46 0x230c1c5801915a2 0x34000867d002e) (w 0x46000808c801b 0xc5c3d0400d801a 0x14442a984f10ada 0x91c318864b089a))))) (q (q (q (q (w 0x173432d81850b2e 0x96c11d85e30c9e 0x2f042c582ed04b2 0x200a00bcb09101a) (w 0x964028401984be 0x162c584880d0b9a 0x5a00fc46d003b 0x5e00087170dc2)) (q (w 0x96411d831501c9 0x18c02f8105034e 0x1c5400e8b09101a 0x12bc2368017038a) (w 0x1c8c00087170dc2 0x5e00680010e3e 0x12b439284050031 0x37402182fb0202))) (q (q (w 0x660008723001a 0x22dc05584490185 0x1c9420286c7027a 0x24dc1d78377081a) (w 0x124c03380190e2a 0x1b84257846d0662 0x4391800d01ba 0x4f459687148033)) (q (w 0x37400c8453038a 0x5c0008723001a 0x1c5c370801e802f 0x45688001001a) (w 0x36000808d002e 0x3ec01240178256 0x180c16f88ff0496 0x96c0db806704e6)))) (q (q (q (w 0x2c24497861b04b2 0x1c6c38a800b0cfe 0x6a400680010e2e 0x16b438a401988ae) (w 0x20cc36381ed05be 0x2b4438e87bb0b92 0x438f883b0426 0x5c00540198032)) (q (w 0x23740fa40178032 0x95c3638afd0ad6 0x2c2412981a5044e 0x11b4005801d101a) (w 0x438b86e1001a 0x2b4400e400b802e 0x11b400086e10e2e 0x32005c00b002e))) (q (q (w 0x2c0008003001e 0x98a005c001011a 0x23f42b6400d8742 0x25cc02f8723101a) (w 0x44000871f0016 0x5e12986c6801f 0x2e5c16f87150b5a 0x20ec38e8ad1096e)) (q (w 0x19142998725121a 0x4388871b0d02 0x660058457001e 0x9ea00ec0db03fd) (w 0xd34202834f0226 0x211c4fd84430036 0x199c00c846d00ce 0x19fc31285330e4a)))))) (q (q (q (q (q (w 0x43918bc10bc6 0x4dc354401b801e 0x2400e86c714ea 0x14cc39287410036) (w 0x3c0008bc10bc6 0x24cc006401b8032 0x14cc09d86f3112a 0xd5c2f186210622)) (q (w 0x1c8c3468bc100da 0x2c00087170e22 0x342006c3e50036 0x249c2d788ff013e) (w 0x26cc05b82a30666 0x211c4fd8443086a 0x186c30a871700ce 0x2f0431089330cfe))) (q (q (w 0x4391800b0e22 0x95c05587c68037 0x1a3413d806d06ae 0x14cc392801b0012) (w 0x94c2f188150d8e 0x1c4438a8bc10d02 0x3c00c800b0002 0x36000808d001a)) (q (w 0xf34036835707c1 0x19c00480db0d1a 0x66000800b0e22 0x129404482670171) (w 0x267405e838d01de 0x99a00dc1490dc6 0xbfc08e8309116a 0x6c03a893900b6)))) (q (q (q (w 0x29b40a4800d001e 0x4c0ea401b8002 0x6c38a80690e4a 0x6415084310d1a) (w 0x1c6c22b800f0022 0x1c440068681102a 0x1c72009c0010016 0x1c9409e883b029a)) (q (w 0x4c35482390a66 0x13b422b86810c8a 0x1c5c37080110aa2 0x4e000800f001a) (w 0x247422d807b0575 0x11440e68ae10902 0x29444f784650312 0x252c10a84970016))) (q (q (w 0xaea00dc00f164e 0x5d4484848101d2 0x25840cc8193116a 0x6c22282430e2a) (w 0x4c2368497164e 0x44276800b14da 0x4e000800f001a 0x30408784e508dd)) (q (w 0xbc4968a0f01e6 0x3640a4800f00f2 0x6636280188037 0x2c9c07384d50b09) (w 0x96c39284050862 0x2054113820304ae 0x2c2429988950b9a 0x642c58681101a))))) (q (q (q (q (w 0x4400d868d06ae 0x2c388800f001a 0x12200cc0130002 0x1a3414d806d06ae) (w 0x244ef80e1079a 0x4005871100ce 0x2dc408183068037 0x67404b8457009e)) (q (w 0x50c299868d0e4a 0x1aa400d83b507ae 0x4c00280070032 0x4400580010e22) (w 0x400b800d001e 0x40c337818a800b 0x14000800b0e22 0x8f400a86f2800f))) (q (q (w 0xd5c465825903ba 0x1a3413d806d170a 0x16ac2f187230e2e 0x362c585cd1782) (w 0xde41f3832d067d 0xa8422183bd016e 0x340048067108e 0x188440a86151266)) (q (w 0x1c545e086810cfe 0x2c38887170dc2 0x24a008c0010e46 0x19c42387250542) (w 0x441f280b1000e 0x1c8c0058711000a 0x1c6c00080170002 0xd341a740078002)))) (q (q (q (w 0x257452289fb001a 0x1c4400784210a7a 0x2c403387230016 0x460038001000a) (w 0x1c9438e8ad100ad 0x1c4438b800f0166 0x19c1f287230016 0x5a009c0010162)) (q (w 0x1c00280130022 0x61c0bb40118002 0x24419893303e6 0x19fc00682e50c4a) (w 0x14029871d15a2 0x1c5c007800708da 0x1c54391800b0e22 0x2cb2003c0010022))) (q (q (w 0x1b1c0048007108e 0x4438a8253001a 0x234000800b0e22 0x5bc00140078002) (w 0x140038001011a 0x10840104003801e 0x14cc32287250a6a 0xc38e808d0d02)) (q (w 0xe0008005000e 0x33c48d8a0b031d 0x13b4034872509aa 0x140078001011a) (w 0x260008715000e 0x216441c820b0175 0x20cc39284c50892 0x1400380690d56))))))) (w 0x1c4438e82e5011a 0x2456880010016 0x5c00080030e2a 0x2)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h29 h32 h48 h55 h59 h61 h91 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u79 := (R (R u95 (R (R (R Z1600 u87 87) u91 91) u93 93) 95) u96 96)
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
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s2398072 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1297 18),(R Z2327 u125 125),Z3668⟩,⟨(R u79 Z344 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨(R u79 Z646 79),Z1898,(R (R Z2909 u119 119) u128 128),Z4010⟩,⟨(R u23 Z935 23),Z2089,(R (R Z3225 u125 125) u128 128),Z4149⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1364 u31 31) u59 59),Z2365,Z3758⟩,⟨(R u1 Z420 1),Z1763,Z2690,Z3917⟩,⟨Z721,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),(R Z4047 u91 91)⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3341,Z4165⟩⟩,⟨⟨(R u1 Z211 1),Z1440,(R (R u48 Z2456 48) u64 64),Z3801⟩,⟨Z498,(R Z1798 u97 97),(R (R Z2750 u119 119) u125 125),Z3939⟩,⟨(R u32 Z794 32),Z1985,Z3003,Z4107⟩,⟨(R u82 Z1103 82),(R Z2195 u59 59),Z3531,(R u82 Z1103 82)⟩⟩,⟨⟨Z281,(R u29 Z1507 29),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨(R u79 Z556 79),Z1854,Z2793,(R Z3983 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2041,Z3112,Z4125⟩,⟨Z1224,(R u48 Z2241 48),Z3613,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1316 82),(R u48 Z2331 48),Z3686⟩,⟨Z380,(R u34 Z1720 34),Z2654,Z3896⟩,⟨(R u79 Z657 79),(R Z1903 u97 97),Z2921,Z4014⟩,⟨(R (R Z964 u87 87) u91 91),Z2096,(R Z3229 u128 128),Z4153⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1395 32),(R Z2377 u112 112),Z3764⟩,⟨(R u1 Z426 1),Z1777,Z2696,(R Z3923 u91 91)⟩,⟨(R u95 (R u79 Z756 79) 95),(R u98 Z1948 98),Z2968,Z4081⟩,⟨(R u29 Z1032 29),(R u98 Z2151 98),Z3388,(R u29 Z1032 29)⟩⟩,⟨⟨(R u65 Z227 65),(R u29 Z1453 29),Z2488,Z3813⟩,⟨Z512,(R u34 Z1810 34),Z2756,Z3947⟩,⟨(R u79 Z804 79),(R (R Z2009 u111 111) u119 119),Z3013,Z4111⟩,⟨(R u82 Z1113 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3540,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1515 32),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨Z594,Z1872,Z2804,Z3995⟩,⟨(R u82 Z903 82),Z2053,(R (R Z3121 u108 108) u123 123),Z4129⟩,⟨Z1235,Z2283,Z3617,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1325 82),(R u48 Z2341 48),Z3718⟩,⟨Z400,(R u98 Z1737 98),Z2670,Z3907⟩,⟨Z703,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),(R Z4038 u91 91)⟩,⟨(R u82 Z997 82),Z2103,Z3319,Z4157⟩⟩,⟨⟨Z184,Z1403,(R u63 (R u48 Z2388 48) 63),Z3774⟩,⟨(R u65 Z443 65),Z1781,(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨(R u95 (R u79 Z767 79) 95),Z1958,Z2990,Z4093⟩,⟨(R (R Z1071 u87 87) u93 93),(R u98 Z2163 98),Z3428,(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2513,Z3827⟩,⟨(R Z533 u15 15),(R u98 Z1826 98),Z2778,Z3953⟩,⟨Z830,(R u48 Z2016 48),Z3071,Z4116⟩,⟨(R u82 Z1120 82),(R u48 Z2224 48),Z3574,(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z319 23),(R (R Z1547 u93 93) u96 96),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨(R Z614 u108 108),Z1880,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4002⟩,⟨(R u82 Z910 82),(R Z2063 u112 112),(R (R Z3198 u61 61) u64 64),Z4141⟩,⟨(R u29 Z1248 29),(R Z2299 u61 61),Z3632,(R u29 Z1248 29)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1332 82),Z2361,Z3735⟩,⟨Z404,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z3913⟩,⟨Z716,(R u34 Z1922 34),Z2947,(R Z4043 u91 91)⟩,⟨(R u82 Z1007 82),(R Z2114 u97 97),Z3333,Z4161⟩⟩,⟨⟨Z194,(R u32 Z1411 32),(R u63 Z2399 63),Z3792⟩,⟨(R u65 Z450 65),Z1792,Z2732,Z3935⟩,⟨(R u48 Z790 48),(R Z1979 u55 55),Z2995,Z4101⟩,⟨(R u18 Z1082 18),Z2174,Z3493,(R u18 Z1082 18)⟩⟩,⟨⟨Z247,(R u32 (R u29 Z1501 29) 32),(R Z2539 u97 97),Z3835⟩,⟨(R u79 Z543 79),(R u98 Z1838 98),Z2783,Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2025 48),(R (R Z3092 u59 59) u64 64),Z4120⟩,⟨(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2233,Z3589,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z331 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2623,Z3880⟩,⟨(R u29 Z628 29),Z1887,Z2898,Z4006⟩,⟨Z917,Z2077,Z3220,Z4145⟩,⟨(R (R Z1283 u91 91) u93 93),Z2320,Z3644,(R (R Z1283 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3670⟩,⟨(R Z349 u87 87),(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨(R u79 Z648 79),(R Z1899 u97 97),(R (R Z2910 u119 119) u128 128),Z4011⟩,⟨(R u23 Z936 23),Z2091,(R (R Z3226 u125 125) u128 128),Z4150⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1366 u31 31) u59 59),Z2374,Z3759⟩,⟨(R u1 Z421 1),Z1764,Z2691,Z3918⟩,⟨Z722,(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),(R Z4048 u91 91)⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3357,Z4166⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1441 u91 91) u96 96),(R (R u48 Z2458 48) u64 64),Z3803⟩,⟨Z504,Z1799,(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨(R u48 Z795 48),Z1997,Z3004,Z4108⟩,⟨(R u82 Z1107 82),(R Z2196 u59 59),Z3536,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,(R u29 Z1510 29),(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨(R Z562 u91 91),Z1855,Z2794,(R Z3984 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2043,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4126⟩,⟨Z1227,(R u48 Z2242 48),Z3614,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1319 82),(R u48 Z2332 48),Z3697⟩,⟨Z383,(R u34 (R Z1729 u2 2) 34),Z2656,Z3899⟩,⟨(R u79 Z659 79),(R Z1904 u97 97),Z2922,Z4015⟩,⟨Z970,Z2097,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4154⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1399 32),(R Z2378 u112 112),Z3765⟩,⟨(R u65 Z437 65),Z1778,Z2697,Z3926⟩,⟨(R u95 (R u79 Z758 79) 95),(R u98 Z1949 98),Z2977,Z4083⟩,⟨(R u29 (R u23 Z1037 23) 29),(R u98 Z2152 98),Z3392,(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨(R u65 Z231 65),(R u29 Z1455 29),Z2499,Z3817⟩,⟨Z522,(R u34 Z1811 34),Z2757,Z3949⟩,⟨(R u79 Z805 79),(R (R Z2010 u111 111) u119 119),Z3015,Z4112⟩,⟨(R u82 Z1114 82),(R (R Z2220 u108 108) u123 123),Z3542,(R u82 Z1114 82)⟩⟩,⟨⟨Z300,(R u32 Z1516 32),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨Z599,Z1874,Z2805,Z3996⟩,⟨(R u82 Z906 82),Z2056,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4130⟩,⟨(R u29 Z1236 29),Z2285,Z3618,(R u29 Z1236 29)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1328 82),(R u48 Z2343 48),Z3719⟩,⟨Z401,(R u98 Z1739 98),Z2671,Z3908⟩,⟨Z704,(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),(R Z4039 u91 91)⟩,⟨(R u82 Z998 82),Z2106,Z3325,Z4158⟩⟩,⟨⟨Z185,Z1404,(R u63 (R u48 Z2390 48) 63),Z3784⟩,⟨(R u65 Z446 65),Z1789,(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨(R (R u79 Z772 79) u111 111),Z1959,Z2991,Z4095⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z2166 u108 108),Z3488,(R (R Z1075 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2525,Z3829⟩,⟨(R Z534 u15 15),(R u98 Z1828 98),Z2779,Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),Z2017,Z3086,Z4117⟩,⟨(R u82 Z1121 82),(R u48 Z2228 48),Z3575,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z1548 u93 93) u96 96),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨(R Z616 u108 108),Z1881,(R (R (R Z2883 u24 24) u55 55) u64 64),Z4003⟩,⟨(R u82 Z912 82),Z2064,(R (R Z3199 u61 61) u64 64),Z4142⟩,⟨(R u29 Z1254 29),(R Z2300 u61 61),Z3635,(R u29 Z1254 29)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1334 82),Z2362,Z3739⟩,⟨Z405,Z1746,Z2680,Z3914⟩,⟨Z718,(R u98 Z1932 98),Z2948,(R Z4044 u91 91)⟩,⟨(R u82 Z1008 82),(R Z2115 u97 97),Z3335,Z4162⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1412 32),(R u48 Z2448 48),Z3794⟩,⟨(R u65 Z452 65),(R Z1794 u97 97),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨(R u32 Z791 32),(R Z1982 u55 55),Z2997,Z4103⟩,⟨(R u18 Z1083 18),Z2185,Z3495,(R u18 Z1083 18)⟩⟩,⟨⟨Z275,(R u32 (R u29 Z1502 29) 32),Z2541,Z3837⟩,⟨(R u79 Z545 79),(R u98 Z1841 98),Z2787,Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2028 48),(R (R Z3093 u59 59) u64 64),Z4121⟩,⟨(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R u48 Z2235 48),Z3591,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z333,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨(R u29 Z637 29),Z1892,Z2904,Z4007⟩,⟨(R u23 Z922 23),Z2080,Z3222,Z4146⟩,⟨(R Z1286 u93 93),(R (R Z2323 u111 111) u125 125),Z3651,(R Z1286 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1303 18),Z2329,Z3680⟩,⟨(R Z377 u24 24),(R u34 (R u1 Z1669 1) 34),Z2647,Z3886⟩,⟨Z651,(R Z1900 u97 97),(R Z2911 u128 128),Z4012⟩,⟨Z941,Z2093,(R (R Z3227 u125 125) u128 128),Z4151⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1367 u31 31) u59 59),Z2375,Z3762⟩,⟨(R u1 Z423 1),Z1766,Z2692,Z3920⟩,⟨Z723,(R u98 Z1943 98),Z2965,(R Z4049 u91 91)⟩,⟨Z1023,(R u34 Z2134 34),Z3382,Z4167⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1442 u91 91) u96 96),(R (R u48 Z2459 48) u64 64),Z3806⟩,⟨(R Z509 u66 66),(R u34 Z1801 34),Z2753,Z3942⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2005 u111 111) u119 119),Z3007,Z4109⟩,⟨(R u82 Z1108 82),Z2211,Z3538,(R u82 Z1108 82)⟩⟩,⟨⟨Z288,(R u32 Z1512 32),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨Z565,Z1866,Z2795,Z3993⟩,⟨(R u82 Z901 82),Z2044,(R (R Z3119 u123 123) u128 128),Z4127⟩,⟨(R (R Z1229 u87 87) u96 96),Z2276,Z3615,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1322 82),(R u48 Z2333 48),Z3704⟩,⟨Z385,(R u98 Z1735 98),Z2664,(R Z3901 u91 91)⟩,⟨(R Z669 u93 93),Z1905,Z2932,Z4016⟩,⟨(R u18 Z972 18),Z2100,Z3317,Z4155⟩⟩,⟨⟨(R Z165 u2 2),(R u32 Z1400 32),(R Z2379 u112 112),Z3771⟩,⟨(R u65 Z440 65),Z1779,Z2699,Z3928⟩,⟨(R u95 (R u79 Z762 79) 95),(R u98 Z1950 98),Z2978,Z4088⟩,⟨(R u29 (R u23 Z1038 23) 29),(R u98 Z2160 98),Z3397,(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1464 29),Z2511,Z3823⟩,⟨Z528,(R u34 Z1813 34),Z2767,Z3950⟩,⟨(R u79 Z808 79),Z2011,Z3016,Z4113⟩,⟨(R u82 Z1115 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3543,(R u82 Z1115 82)⟩⟩,⟨⟨(R u23 Z310 23),Z1545,Z2594,Z3866⟩,⟨Z612,Z1875,Z2859,Z3997⟩,⟨(R u82 Z907 82),(R Z2058 u112 112),(R (R Z3123 u108 108) u128 128),Z4131⟩,⟨(R u29 Z1242 29),Z2294,Z3619,(R u29 Z1242 29)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1329 82),(R u48 Z2345 48),Z3722⟩,⟨Z402,(R u98 Z1740 98),Z2673,Z3911⟩,⟨Z707,(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),(R Z4040 u91 91)⟩,⟨(R u82 Z999 82),Z2109,Z3327,Z4159⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1406 32),(R u63 Z2394 63),Z3787⟩,⟨(R u65 Z447 65),Z1790,(R (R Z2724 u55 55) u61 61),Z3933⟩,⟨Z777,Z1962,Z2992,Z4097⟩,⟨Z1076,Z2170,Z3489,Z1076⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2537 u97 97),Z3830⟩,⟨(R u79 Z539 79),(R u98 Z1829 98),Z2781,Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2019 48),Z3087,Z4118⟩,⟨Z1126,(R u48 Z2229 48),Z3578,Z1126⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1618 32),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R Z617 u108 108),Z1882,(R (R (R Z2884 u24 24) u55 55) u64 64),Z4004⟩,⟨(R u82 Z914 82),Z2065,(R (R Z3200 u61 61) u64 64),Z4143⟩,⟨Z1271,(R Z2302 u61 61),Z3639,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1343,Z2363,Z3745⟩,⟨Z406,Z1751,Z2681,Z3915⟩,⟨Z719,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),(R Z4045 u91 91)⟩,⟨(R u82 Z1009 82),(R Z2116 u97 97),Z3337,Z4163⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1413 32),(R u48 Z2450 48),Z3799⟩,⟨Z486,(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨(R u48 Z792 48),(R Z1983 u55 55),Z2998,Z4104⟩,⟨(R u18 Z1094 18),(R Z2191 u59 59),Z3496,(R u18 Z1094 18)⟩⟩,⟨⟨Z276,(R u32 (R u29 Z1503 29) 32),(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨Z547,(R Z1850 u108 108),Z2788,Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2031 48),(R (R Z3094 u59 59) u64 64),Z4122⟩,⟨(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R u48 Z2236 48),Z3595,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z335 79),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3882⟩,⟨(R u29 Z638 29),Z1893,(R (R Z2906 u119 119) u128 128),Z4008⟩,⟨(R u23 Z924 23),Z2083,Z3223,Z4147⟩,⟨(R (R Z1287 u91 91) u93 93),(R (R Z2325 u111 111) u125 125),Z3661,(R (R Z1287 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1306 18),(R u48 Z2330 48),Z3684⟩,⟨(R Z378 u24 24),(R u34 Z1719 34),Z2652,Z3895⟩,⟨Z653,(R Z1901 u97 97),Z2912,Z4013⟩,⟨Z953,Z2094,(R Z3228 u125 125),Z4152⟩⟩,⟨⟨(R u65 Z128 65),Z1394,(R Z2376 u112 112),Z3763⟩,⟨(R u1 Z424 1),Z1769,Z2693,Z3921⟩,⟨(R u95 (R u79 Z753 79) 95),(R u98 Z1944 98),Z2966,Z4079⟩,⟨(R u29 (R u23 Z1025 23) 29),(R u98 Z2148 98),Z3384,(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨(R u65 Z225 65),(R u29 Z1452 29),(R (R u48 Z2460 48) u64 64),Z3809⟩,⟨(R Z510 u66 66),(R u34 Z1802 34),Z2755,(R Z3944 u91 91)⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2008 u111 111) u119 119),Z3010,Z4110⟩,⟨(R u82 Z1109 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3539,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1513 32),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨Z593,Z1867,Z2802,Z3994⟩,⟨(R u82 Z902 82),Z2047,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4128⟩,⟨(R (R Z1230 u87 87) u96 96),Z2281,Z3616,(R (R Z1230 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1323 82),Z2339,Z3716⟩,⟨Z386,(R u98 Z1736 98),Z2665,Z3906⟩,⟨Z702,(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),(R Z4036 u91 91)⟩,⟨(R u18 Z985 18),Z2102,Z3318,Z4156⟩⟩,⟨⟨Z172,(R u32 Z1401 32),(R u63 (R u48 Z2385 48) 63),Z3773⟩,⟨(R u65 Z441 65),Z1780,Z2700,Z3929⟩,⟨(R u95 (R u79 Z764 79) 95),Z1955,Z2989,Z4091⟩,⟨(R (R Z1070 u87 87) u93 93),(R u98 Z2161 98),Z3422,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2512,Z3826⟩,⟨Z532,(R u34 Z1814 34),Z2768,Z3951⟩,⟨Z814,(R u48 Z2013 48),Z3017,Z4114⟩,⟨(R u82 Z1119 82),(R (R Z2222 u111 111) u123 123),Z3572,(R u82 Z1119 82)⟩⟩,⟨⟨(R u23 Z316 23),Z1546,Z2598,Z3868⟩,⟨(R Z613 u108 108),Z1877,(R (R Z2880 u55 55) u64 64),Z3998⟩,⟨(R u82 Z909 82),(R Z2059 u112 112),Z3177,Z4132⟩,⟨(R u29 Z1247 29),(R Z2297 u61 61),Z3620,(R u29 Z1247 29)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1331 82),Z2354,Z3733⟩,⟨Z403,(R u98 Z1742 98),Z2678,Z3912⟩,⟨Z715,(R u34 Z1917 34),Z2946,(R Z4042 u91 91)⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z3328,Z4160⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1407 32),(R u63 Z2396 63),Z3789⟩,⟨(R u65 Z449 65),Z1791,(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨(R u32 Z789 32),Z1971,Z2994,Z4099⟩,⟨(R u18 Z1081 18),Z2172,Z3491,(R u18 Z1081 18)⟩⟩,⟨⟨Z244,Z1500,(R Z2538 u97 97),Z3833⟩,⟨Z542,(R u98 Z1837 98),Z2782,Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2020 48),Z3091,Z4119⟩,⟨(R u23 Z1141 23),(R u48 Z2230 48),Z3579,(R u23 Z1141 23)⟩⟩,⟨⟨Z330,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3878⟩,⟨Z618,Z1886,Z2897,Z4005⟩,⟨(R u82 (R Z916 u66 66) 82),Z2076,(R (R Z3201 u61 61) u64 64),Z4144⟩,⟨(R (R Z1282 u91 91) u93 93),Z2307,Z3641,(R (R Z1282 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1363 u31 31) u59 59),Z2364,Z3756⟩,⟨(R u1 Z417 1),Z1752,Z2682,Z3916⟩,⟨Z720,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),(R Z4046 u91 91)⟩,⟨(R u82 Z1010 82),(R u34 Z2125 34),Z3339,Z4164⟩⟩,⟨⟨(R u1 Z207 1),Z1436,(R u48 Z2453 48),Z3800⟩,⟨Z497,(R Z1796 u97 97),(R Z2749 u119 119),Z3938⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1984 u55 55),Z3001,Z4106⟩,⟨(R Z1100 u24 24),(R Z2193 u59 59),Z3498,(R Z1100 u24 24)⟩⟩,⟨⟨Z277,(R u32 (R u29 Z1504 29) 32),(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨(R u79 Z551 79),Z1852,Z2789,Z3960⟩,⟨(R u82 (R u65 Z864 65) 82),Z2040,(R (R Z3096 u59 59) u64 64),Z4123⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u48 Z2240 48),Z3596,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z341 79),(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3883⟩,⟨(R u79 Z645 79),Z1894,(R (R Z2907 u119 119) u128 128),Z4009⟩,⟨(R u23 Z934 23),Z2086,(R (R Z3224 u125 125) u128 128),Z4148⟩,⟨(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3665,(R u18 Z1293 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
