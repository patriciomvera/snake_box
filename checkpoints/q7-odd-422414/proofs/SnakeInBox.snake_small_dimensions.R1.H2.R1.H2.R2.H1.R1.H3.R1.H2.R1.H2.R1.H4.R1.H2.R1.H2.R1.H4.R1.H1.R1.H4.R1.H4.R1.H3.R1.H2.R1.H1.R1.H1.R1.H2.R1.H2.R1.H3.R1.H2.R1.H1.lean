import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2574600 : Store4 := (node (node (node (node (node (lf 90119) (lf 7583703087) (lf 118761685926038) (lf 3277107)) (node (lf 783713206178758790) (lf 1515577) (lf 128108608413863) (lf 131951596797976)) (node (lf 102815008776339) (lf 516155) (lf 1974385) (lf 15369355310)) (node (lf 8486285992611741450374) (lf 1663051) (lf 66528440295481) (lf 138552827412566))) (node (node (lf 10134560903) (lf 32439284424723) (lf 136903762043033) (lf 3260771)) (node (lf 14161240211) (lf 136901614297241) (lf 136904835670185) (lf 136349911810076)) (node (lf 10671546511) (lf 70372771168304) (lf 65428660183091) (lf 131953610063926)) (node (lf 32438747504683) (lf 423382350740144142) (lf 8389615723) (lf 131957099724906))) (node (node (lf 900812294115631238) (lf 8929061901273685835922) (lf 6376054815) (lf 85771570872336)) (node (lf 118207768879251) (lf 4501284809600976371738) (lf 15906726115) (lf 133051511095326)) (node (lf 1368227) (lf 1745097) (lf 133605831098546) (lf 639043)) (node (lf 8633913990596238000266) (lf 63227757764691) (lf 1056891) (lf 8633913990596238000266))) (node (node (lf 25840603766799) (lf 1499191) (lf 1908965) (lf 138548129792016)) (node (lf 7896026202252887867526) (lf 4094074909) (lf 139104127639757) (lf 15704809578)) (node (lf 30239724216359) (lf 1035937878814244998) (lf 9150688575524852891828) (lf 14362001486)) (node (lf 1433647) (lf 16443416787) (lf 1056881) (lf 1433647)))) (node (node (node (lf 1204359) (lf 7583703057) (lf 1777753) (lf 3178821)) (node (lf 7674638247921714299016) (lf 8120639543) (lf 1044962122311188646) (lf 86871887822876)) (node (lf 12550660251) (lf 4228341807) (lf 576522881958805552) (lf 133052584837166)) (node (lf 7046832169) (lf 15772246155) (lf 4722911483303528431672) (lf 16107044965))) (node (node (lf 11208351879) (lf 102816619602099) (lf 16711885001) (lf 3244397)) (node (lf 46731190542357) (lf 1116994424628740248) (lf 9150634525732254580904) (lf 95668115193886)) (node (lf 10671562897) (lf 680003) (lf 4501537042520553046098) (lf 12482797626)) (node (lf 58827831894059) (lf 62127843434573) (lf 8255266875) (lf 133057014022256))) (node (node (lf 13624254603) (lf 7852204085) (lf 1859683) (lf 100065222246416)) (node (lf 100615582834823) (lf 102816351084699) (lf 15772442827) (lf 11678277678)) (node (lf 10773348927599370633250) (lf 1876181) (lf 68727329415253) (lf 1876163)) (node (lf 7315365933) (lf 16309199059) (lf 1007735) (lf 7315365933))) (node (node (lf 43432789794827) (lf 4353710855362368028694) (lf 65427989127239) (lf 10939990040)) (node (lf 14563877015) (lf 8389107741) (lf 139104396091565) (lf 16241680498)) (node (lf 88859811084653856798556166) (lf 4899528713) (lf 8121147495) (lf 15704342606)) (node (lf 279249018239107086) (lf 1761367) (lf 3326211) (lf 279249018239107086)))) (node (node (node (lf 1335435) (lf 132503030849705) (lf 14564384981) (lf 3293511)) (node (lf 5570453523) (lf 3825541145) (lf 62129454243881) (lf 10469531676)) (node (lf 1286173) (lf 4228243487) (lf 16175145169) (lf 12214362166)) (node (lf 11342766217) (lf 7315529805) (lf 136905641107641) (lf 16644874360))) (node (node (lf 13356032135) (lf 102816619585683) (lf 9150562459341049888920) (lf 3342709)) (node (lf 1237015) (lf 33539064487979) (lf 67627280850987) (lf 13087522846)) (node (lf 1286297) (lf 1728707) (lf 134706483716307) (lf 12483076154)) (node (lf 102815948431499) (lf 16174948557) (lf 4722929499900524331068) (lf 138554706460786))) (node (node (lf 11476885643) (lf 12148170901) (lf 133606435250403) (lf 9664315408)) (node (lf 118208171532435) (lf 103366643761306) (lf 1941613) (lf 12483584058)) (node (lf 1417385) (lf 56630151028807) (lf 139104933028083) (lf 15705071722)) (node (lf 15906218155) (lf 133605092909203) (lf 974911) (lf 15906218155))) (node (node (lf 96216999387275) (lf 101717107859607) (lf 531481937547378726) (lf 10201096216)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 9298240007367613317292) (lf 16912769148)) (node (lf 100616656707719) (lf 14564270279) (lf 7986896983) (lf 16912449614)) (node (lf 11745452199) (lf 4353854988144777674774) (lf 3195173) (lf 11745452199)))) (node (node (node (lf 873787397950750854) (lf 1080961229026328744) (lf 16711885015) (lf 3277139)) (node (lf 10403111059) (lf 101717107974297) (lf 136904835915977) (lf 126454307012636)) (node (lf 846763051944411276) (lf 576494841190875184) (lf 1990771) (lf 12214640694)) (node (lf 15637881001) (lf 15906513101) (lf 136905573990584) (lf 131956831289446))) (node (node (lf 92919001391241) (lf 6863008549520194945170) (lf 1720474) (lf 3219847)) (node (lf 30238650327059) (lf 67623924883483) (lf 549498535348551754) (lf 15369224222)) (node (lf 319523) (lf 1646787) (lf 134156727894226) (lf 131953878499386)) (node (lf 129205167022219) (lf 14027399313) (lf 16980541628) (lf 129205167022219))) (node (node (lf 95118293049483) (lf 16443187381) (lf 827491) (lf 128652524994576)) (node (lf 118209782210711) (lf 4094124085) (lf 68727060930637) (lf 14362001443)) (node (lf 1876141) (lf 118210990497927) (lf 139104664576181) (lf 16643981379)) (node (lf 12684992653) (lf 7852433491) (lf 8658067569) (lf 12684992653))) (node (node (lf 96217938911367) (lf 101167352135830) (lf 128108608643271) (lf 10201374744)) (node (lf 10537361555) (lf 851282596235411612) (lf 1925351) (lf 13087653934)) (node (lf 127005875364007) (lf 15638077641) (lf 7986667575) (lf 128657222615126)) (node (lf 1450033) (lf 119311441649815) (lf 3326245) (lf 1450033))))) (node (node (node (node (lf 155659) (lf 62125695688721) (lf 972895731106496662) (lf 3211577)) (node (lf 1187857) (lf 3825655861) (lf 15504007367) (lf 133051108442136)) (node (lf 10671579283) (lf 516151) (lf 62129722695761) (lf 126455514972206)) (node (lf 8486322021408760414342) (lf 12175328511995280900106) (lf 66527500640313) (lf 15435874405))) (node (node (lf 11208302727) (lf 63225878470707) (lf 16711885013) (lf 3309923)) (node (lf 14161436819) (lf 136901614280857) (lf 9150666052579048063176) (lf 138548935098396)) (node (lf 87421510402190) (lf 1597507) (lf 67627683438643) (lf 133053121708086)) (node (lf 58827026571307) (lf 423382350740111374) (lf 8389615675) (lf 133056611369066))) (node (node (lf 900812294652502150) (lf 1482805) (lf 6375989279) (lf 86871082516496)) (node (lf 87421443301511) (lf 103916399648939) (lf 15906726091) (lf 136350046027806)) (node (lf 1400995) (lf 1876169) (lf 2007157) (lf 1597518)) (node (lf 1417261) (lf 12470512450370236071954) (lf 1056887) (lf 1417261))) (node (node (lf 43432789811215) (lf 65424767508519) (lf 1941733) (lf 85772107743256)) (node (lf 1253401) (lf 8389107765) (lf 139104127639725) (lf 16107044899)) (node (lf 56628003282983) (lf 1646665) (lf 9298262528114529304756) (lf 827470)) (node (lf 279249568330498086) (lf 16443449557) (lf 3162371) (lf 279249568330498086)))) (node (node (node (lf 1335431) (lf 97318524526737) (lf 66526426882133) (lf 3195205)) (node (lf 1204243) (lf 66524279136281) (lf 1908841) (lf 95667980976156)) (node (lf 12550627475) (lf 4228341791) (lf 576522881690370096) (lf 136351119769646)) (node (lf 7046897705) (lf 1053954476615417994) (lf 4722911483302723125304) (lf 16108003440))) (node (node (lf 13355835527) (lf 100617462112403) (lf 14564270233) (lf 3285391)) (node (lf 954862087250813074) (lf 1116994424628641944) (lf 9150666052578913616040) (lf 100066161770526)) (node (lf 1302681) (lf 811075) (lf 4501537042520553046066) (lf 13087752250)) (node (lf 90068884532266470469812234) (lf 62127843434569) (lf 13946297033705831350330) (lf 136355548954736))) (node (node (lf 10403045515) (lf 7852236853) (lf 63229100089443) (lf 102264245534736)) (node (lf 118207768879239) (lf 846779546229620890) (lf 15772442795) (lf 12214255651)) (node (lf 1384611) (lf 1026937276964864194) (lf 68727329415221) (lf 15435874371)) (node (lf 11879686315) (lf 14295916691) (lf 1007711) (lf 11879686315))) (node (node (lf 25840603750407) (lf 4353710854812276670486) (lf 65427989127207) (lf 95667712540696)) (node (lf 119307280507017) (lf 95509714816837451367415836) (lf 132507057627309) (lf 16643981347)) (node (lf 88859811120682653817520134) (lf 7047094345) (lf 8121147479) (lf 16107044942)) (node (lf 11879702699) (lf 4353854988144777773126) (lf 3350935) (lf 11879702699)))) (node (node (node (lf 1597579) (lf 132503030833297) (lf 136903762043093) (lf 3162443)) (node (lf 10403094675) (lf 8120639529) (lf 108807456308923179341512744) (lf 10469621788)) (node (lf 270231922305826828) (lf 4094107697) (lf 16174948529) (lf 13087719478)) (node (lf 15637749927) (lf 14027432139) (lf 136904835801273) (lf 16912449637))) (node (node (lf 7305658333200028598407) (lf 133603213631667) (lf 14161633435) (lf 3252619)) (node (lf 30238650343447) (lf 67624059232307) (lf 59930564976683) (lf 10603839518)) (node (lf 1286289) (lf 1859779) (lf 134706483716275) (lf 15369453626)) (node (lf 129205167038635) (lf 14027432081) (lf 139104664527037) (lf 138555109113976))) (node (node (lf 13624369291) (lf 16443154611) (lf 8634112179769926238370) (lf 117657408552976)) (node (lf 118209782145171) (lf 846779546229620890) (lf 68727060930667) (lf 1597603)) (node (lf 1482921) (lf 56630687948871) (lf 136905641320661) (lf 16107044931)) (node (lf 12685025453) (lf 16309182611) (lf 778303) (lf 12685025453))) (node (node (lf 96216999387271) (lf 100617327796375) (lf 531481937547149350) (lf 13087473688)) (node (lf 1269787) (lf 139100906021021) (lf 1974507) (lf 100067235512366)) (node (lf 127005875314855) (lf 15638012103) (lf 7986896951) (lf 14362124374)) (node (lf 11745452175) (lf 4353854987594686316566) (lf 3227941) (lf 11745452175)))) (node (node (node (lf 1105927) (lf 1466419) (lf 14564384921) (lf 3342675)) (node (lf 12013723795) (lf 136901614297269) (lf 136904835915945) (lf 128653330300956)) (node (lf 1302559) (lf 70372905418808) (lf 67627817787491) (lf 15369420854)) (node (lf 15637749897) (lf 15906480269) (lf 136904768684216) (lf 133056342933606))) (node (node (lf 110511187435657) (lf 8929061901273753084066) (lf 1654938) (lf 3277179)) (node (lf 30238650327047) (lf 4501284810151336230954) (lf 549498535348551722) (lf 126454441230366)) (node (lf 352291) (lf 1679555) (lf 134156727894194) (lf 133053390143546)) (node (lf 6862972516324592599178) (lf 16174948497) (lf 16980476092) (lf 6862972516324592599178))) (node (node (lf 918828891648401546) (lf 12685058197) (lf 860261) (lf 131951059927056)) (node (lf 118209782145159) (lf 4094124077) (lf 110016824868412175078228012) (lf 14362632278)) (node (lf 1876149) (lf 127007083520135) (lf 139104933028053) (lf 16644595832)) (node (lf 15906349229) (lf 7852466261) (lf 1056893) (lf 15906349229))) (node (node (lf 783705509597364358) (lf 828762948696850582) (lf 128108608643239) (lf 15369175064)) (node (lf 102814874558603) (lf 1135011022429913244) (lf 1925295) (lf 11677581358)) (node (lf 127005875298439) (lf 15638143177) (lf 113038991888536552793096246) (lf 131955757547606)) (node (lf 3288719405) (lf 118211661586583) (lf 3162407) (lf 3288719405))))) (node (node (node (node (lf 9518817198302440800262) (lf 7583703085) (lf 118761685827734) (lf 3277117)) (node (lf 360314359609671688) (lf 3825655849) (lf 15504007335) (lf 136349643374616)) (node (lf 102815008776331) (lf 516143) (lf 576522881959002192) (lf 128654538260526)) (node (lf 3288670247) (lf 15772262603) (lf 4722911483303528562776) (lf 15436914790))) (node (node (lf 13355786375) (lf 63225610002451) (lf 14564368537) (lf 3211625)) (node (lf 7748434236364146507923) (lf 136901614182553) (lf 9150666052579048063144) (lf 10603487262)) (node (lf 10671595665) (lf 581699) (lf 67627683307571) (lf 136351656640566)) (node (lf 58827831877675) (lf 423381800648753166) (lf 8255332459) (lf 136355146301546))) (node (node (lf 1138699) (lf 4094074931) (lf 1777873) (lf 10939924496)) (node (lf 100615985504407) (lf 103916399648923) (lf 15906726059) (lf 138549069316126)) (node (lf 1466531) (lf 1745101) (lf 68727597867123) (lf 14362001475)) (node (lf 4094009387) (lf 14430150867) (lf 1056863) (lf 4094009387))) (node (node (lf 43433863553039) (lf 4353710855362368127014) (lf 2007269) (lf 86871619387416)) (node (lf 396347555212083220) (lf 4094009373) (lf 130307900154029) (lf 16107462768)) (node (lf 30239724199943) (lf 5436416071) (lf 9298276040562678857908) (lf 1876046)) (node (lf 279249568330498062) (lf 14564368533) (lf 3187075) (lf 279249568330498062)))) (node (node (node (lf 1597575) (lf 132503030849709) (lf 66526426882121) (lf 3293509)) (node (lf 3422724115) (lf 3825639449) (lf 66528037642343) (lf 100066027552796)) (node (lf 12550627467) (lf 4228309039) (lf 16175177937) (lf 138550143057966)) (node (lf 11879653543) (lf 1679437) (lf 136905641238745) (lf 16241279077))) (node (node (lf 11208417415) (lf 133602945179827) (lf 16711884953) (lf 3195253)) (node (lf 954862087519248530) (lf 1116994424494424216) (lf 1925227) (lf 102265185058846)) (node (lf 1302673) (lf 1630403) (lf 4501537042520552914994) (lf 12482887738)) (node (lf 102816082665643) (lf 62127843434513) (lf 2072701) (lf 138554572243056))) (node (node (lf 11476787339) (lf 12416622771) (lf 106994141352965631956762658) (lf 9664225296)) (node (lf 118209782161559) (lf 103366643826858) (lf 15772246187) (lf 12215148598)) (node (lf 1417379) (lf 1630279) (lf 112434528969722038816768052) (lf 15436636262)) (node (lf 12684992683) (lf 16309215443) (lf 1007679) (lf 12684992683))) (node (node (lf 43432789794823) (lf 101717107957927) (lf 57731273252903) (lf 100065759117336)) (node (lf 14563877013) (lf 139100906021045) (lf 139104127393965) (lf 16644333688)) (node (lf 100617059377319) (lf 7047159881) (lf 8121147447) (lf 16241279054)) (node (lf 11879702695) (lf 3468384250458863616022) (lf 3293453) (lf 11879702695)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 119311441764505) (lf 3293521)) (node (lf 12013707411) (lf 8120639513) (lf 108807751456828358694338600) (lf 117658213859356)) (node (lf 12684861595) (lf 8657510449) (lf 132507057856721) (lf 12214452278)) (node (lf 12416589993) (lf 15906480331) (lf 136905574121688) (lf 16913309820))) (node (node (lf 110510650499207) (lf 133602945163411) (lf 1720522) (lf 3342711)) (node (lf 47830836387863) (lf 67624059232299) (lf 67627146567755) (lf 117658348077086)) (node (lf 1253521) (lf 696393) (lf 134706483585203) (lf 126456320278586)) (node (lf 102816082649227) (lf 132505178579089) (lf 16980541676) (lf 102816082649227))) (node (node (lf 13624500363) (lf 12685090997) (lf 8929260084949279064226) (lf 15369109520)) (node (lf 100615985488007) (lf 102816283967642) (lf 62129722712141) (lf 639011)) (node (lf 1876137) (lf 98531217821732469624815622) (lf 136905641320629) (lf 16107724912)) (node (lf 11879686285) (lf 8929188018558074372242) (lf 576527830432333886) (lf 11879686285))) (node (node (lf 96217938927759) (lf 828762948696850582) (lf 531481387455791142) (lf 10201186328)) (node (lf 32437673631771) (lf 139100905971869) (lf 1974503) (lf 102266258800686)) (node (lf 127004935774343) (lf 13490512009) (lf 7986798679) (lf 15369683030)) (node (lf 11745419407) (lf 119311441748167) (lf 3260709) (lf 11745419407)))) (node (node (node (lf 2617368583) (lf 32439284441139) (lf 136903762043081) (lf 3318163)) (node (lf 14161207443) (lf 101717107875993) (lf 136905372803273) (lf 131951865233436)) (node (lf 10671579287) (lf 70372905418800) (lf 67627817787475) (lf 126456051843126)) (node (lf 8560118009301034123400) (lf 44535523139655) (lf 1121530463204868280) (lf 136354877866086))) (node (node (lf 110512261243017) (lf 8929043885775664726162) (lf 14094516378) (lf 3342715)) (node (lf 47832447049751) (lf 4501284810151336230938) (lf 549498535348355114) (lf 128653464518686)) (node (lf 417827) (lf 1745091) (lf 134156727763122) (lf 136351925076026)) (node (lf 8633913991695816810658) (lf 1080978823225868432) (lf 139104597409980) (lf 8633913991695816810658))) (node (node (lf 918828892453707914) (lf 16443220149) (lf 958565) (lf 133050571571216)) (node (lf 6715326495144419672198) (lf 4094124061) (lf 139104396091627) (lf 15435874339)) (node (lf 1026919682631073954) (lf 127008023044231) (lf 139104933028021) (lf 16912449603)) (node (lf 15906218125) (lf 7852499029) (lf 8658034801) (lf 15906218125))) (node (node (lf 783713206245908618) (lf 101167352037526) (lf 15638257863) (lf 126454038577176)) (node (lf 10537361547) (lf 1135011022429847708) (lf 1892527) (lf 117659421818926)) (node (lf 6715398561535624495238) (lf 14564270217) (lf 2039929) (lf 133055269191766)) (node (lf 3288719401) (lf 118761685926086) (lf 3211559) (lf 3288719401))))) (node (node (node (node (lf 1138823) (lf 7583703081) (lf 118211594469526) (lf 3350935)) (node (lf 14026940559) (lf 3825655833) (lf 127008828350631) (lf 138548666662936)) (node (lf 10671579275) (lf 516127) (lf 576522881959002160) (lf 131953073193006)) (node (lf 3825541159) (lf 13758980235) (lf 4722911483303528562744) (lf 15705350250))) (node (node (lf 10134610055) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3342697)) (node (lf 29139004497941) (lf 833265998702641304) (lf 8855486620552901755048) (lf 10940039198)) (node (lf 1302685) (lf 614467) (lf 63228563054643) (lf 138550679928886)) (node (lf 32438747488267) (lf 1712209) (lf 8255332411) (lf 138554169589866))) (node (node (lf 2885804043) (lf 4094107701) (lf 1769680) (lf 95667175669776)) (node (lf 118208171548823) (lf 103916399583387) (lf 130307900137643) (lf 11677319203)) (node (lf 1859747) (lf 1876173) (lf 66528306159701) (lf 14362894422)) (node (lf 4094042157) (lf 133605092925651) (lf 1056831) (lf 4094042157))) (node (node (lf 25840603750411) (lf 4353710855362368126998) (lf 1892455) (lf 10200834072)) (node (lf 12416393367) (lf 8389107757) (lf 139104396091597) (lf 16241279011)) (node (lf 56628540203047) (lf 7047028807) (lf 8121147507) (lf 15435874382)) (node (lf 279249568330465294) (lf 16443416725) (lf 3293443) (lf 279249568330465294)))) (node (node (node (lf 1204363) (lf 97318524493969) (lf 66526426882073) (lf 3342661)) (node (lf 5570224147) (lf 8120639541) (lf 62129454243913) (lf 102265050841116)) (node (lf 6862900449933387776138) (lf 4228309023) (lf 16175177905) (lf 102266795671606)) (node (lf 12416524455) (lf 5436448843) (lf 136905641238713) (lf 16242221170))) (node (node (lf 13355901063) (lf 133603213615283) (lf 136903761928345) (lf 3277173)) (node (lf 954862087519273109) (lf 1531963) (lf 67627280851019) (lf 10603749406)) (node (lf 10537345169) (lf 1663171) (lf 4501537041969656250418) (lf 117660227125306)) (node (lf 96218878664843) (lf 12396576851988690042896) (lf 4722929499901061333052) (lf 136355683172466))) (node (node (lf 13624270987) (lf 12685058227) (lf 106994141370980030466244642) (lf 13087408144)) (node (lf 100615985488019) (lf 103366643826842) (lf 1062978719843958954) (lf 12482723875)) (node (lf 1482915) (lf 47834058006599) (lf 112434676543674628493180980) (lf 15704342595)) (node (lf 11611234445) (lf 14430134419) (lf 974943) (lf 11611234445))) (node (node (lf 43433863667727) (lf 101717107957911) (lf 531481937547378758) (lf 102264782405656)) (node (lf 14564139161) (lf 103916399599773) (lf 8855504637150434525356) (lf 16912449571)) (node (lf 96218610196615) (lf 14027399367) (lf 7986896999) (lf 16643981390)) (node (lf 96218744414351) (lf 4353854988144777773078) (lf 3178789) (lf 96218744414351)))) (node (node (node (lf 1597587) (lf 797232803100295312) (lf 14564384969) (lf 3162451)) (node (lf 14161191059) (lf 94300641405253634983526424) (lf 136905372803303) (lf 15369207836)) (node (lf 12684861589) (lf 34088887451696) (lf 1085497268139327664) (lf 117659958689846)) (node (lf 15637815465) (lf 13758980237) (lf 136905574121656) (lf 128658296356966))) (node (node (lf 92919001325703) (lf 133603213598867) (lf 14094516378) (lf 3187075)) (node (lf 47832447000599) (lf 67624059232283) (lf 67627146371115) (lf 10604027934)) (node (lf 86871888822416) (lf 11953940565911115726914) (lf 133605898215603) (lf 128655343566906)) (node (lf 129205167055019) (lf 16174948553) (lf 139104597409980) (lf 129205167055019))) (node (node (lf 9887797121270329483274) (lf 12416622741) (lf 8929278099347788546210) (lf 126453501706256)) (node (lf 118208171532423) (lf 1548349) (lf 62129722712109) (lf 1335374)) (node (lf 1482925) (lf 127008023060679) (lf 139104664576213) (lf 16241942642)) (node (lf 15906250925) (lf 5973385299) (lf 8658067577) (lf 15906250925))) (node (node (lf 96217938911371) (lf 101167352135846) (lf 15638257891) (lf 117657945423896)) (node (lf 10671595675) (lf 139100905906333) (lf 1974447) (lf 11677491246)) (node (lf 100617059360903) (lf 14564335817) (lf 7986798647) (lf 126458199326806)) (node (lf 792729753094504590) (lf 119311441748119) (lf 3309861) (lf 792729753094504590)))) (node (node (node (lf 4765048839) (lf 63225610018867) (lf 119311441666201) (lf 3162467)) (node (lf 12013756563) (lf 136901614297257) (lf 136905372803241) (lf 133051376877596)) (node (lf 10671579279) (lf 70372905386032) (lf 67627817787443) (lf 128655075131446)) (node (lf 1400875) (lf 423382350740144198) (lf 8389615731) (lf 138553901154406))) (node (node (lf 900803498022609030) (lf 8929061900174174208146) (lf 6376054863) (lf 83572547584016)) (node (lf 100615582834835) (lf 4501284810151336165402) (lf 549497984988561450) (lf 131951999451166)) (node (lf 811043) (lf 1679561) (lf 1099011914909499570) (lf 138550948364346)) (node (lf 8633859947400709554314) (lf 1728595) (lf 139104597409980) (lf 8633859947400709554314))) (node (node (lf 1171471) (lf 16443154581) (lf 1876195) (lf 136349106503696)) (node (lf 7895918115861830975622) (lf 8389107771) (lf 132507057873101) (lf 15436374118)) (node (lf 1368103) (lf 963880284776317062) (lf 9298276040563618513076) (lf 16913031292)) (node (lf 8707709976289488486540) (lf 14564368595) (lf 1056889) (lf 8707709976289488486540))) (node (node (lf 783713206245908614) (lf 100617260679318) (lf 15638257831) (lf 128653061865496)) (node (lf 12550643867) (lf 1135011022027194524) (lf 131957100691630) (lf 11677769774)) (node (lf 8486322024707362447522) (lf 8560262142083443769480) (lf 66528440393833) (lf 136353804124246)) (node (lf 3288719377) (lf 972895731106496662) (lf 3162411) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191a3dac3cd07f9 0x197a3dbc2090402 0x15a423747b98412 0x1ef603081e48f77) (w 0x11d23dfc1ff063d 0x82418f47c182ce 0x1f1620f834a8f87 0x1f1e18283030de5)) (q (w 0x9e23e4c295063d 0xa2413247cb831e 0xa0413c47cd8606 0x17cc31986288f9f) (w 0x8cc13c44db89b6 0x18a611982cc8be7 0x1a72319c201063d 0x32c20247d185ba))) (q (q (w 0xc04181870e8fa7 0x15a42b587768fab 0x1e742ba877e8faf 0x15ac37e47d78fae) (w 0x15e439247d98e16 0x15b438b47db8ad6 0x1c723eec7db0efe 0x1e723efc5690ada)) (q (w 0x1f7e3ef87250aee 0x1ab43f0c1a903c9 0xc0437a47e38d52 0x8dc00c47e5860a) (w 0x36409147e7828a 0x1fae16f83188fd3 0x78a3f6c2590ac9 0x8c02147ef8402)))) (q (q (q (w 0xdbc1bb84048fe3 0x15a424684728fe7 0x1fd6246858a88e7 0xc6a3fbc24d0471) (w 0x10842cd47f985be 0x1ff62a8853c8ff7 0x623ffc3070639 0x62400c7470db6)) (q (w 0x1bcc38986cd00ee 0x2016180831c9007 0x201e378875f0031 0x1b4639586d10031) (w 0x17e419b85eb0c1d 0x105620a87c49013 0x1f1635984410ec1 0x202e0098017021d))) (q (q (w 0x1f14221843f0d69 0xcbc19884348f8b 0x118c23285b4901b 0x1e042b587b2901f) (w 0x1dbc2b687149023 0x1aac2bc86b49027 0x1c4c3668018902b 0x1c5c144877e8d9b)) (q (w 0x20662bc8726902f 0x166240dc17904fd 0x18e42f8481d8842 0x9e2301c1490c06) (w 0x1b6c0ae481f8542 0x182419b46db8eea 0x118c23285b68c13 0x1e54378815c9043))))) (q (q (q (q (w 0x1cbc2b5873c8de3 0x1ad42b586c29047 0x1aac2b686c2904b 0x5242f585f8904f) (w 0x17e618186aa8bd7 0x10b4414c5510b31 0x20b608682d09057 0x117c417c4650a75)) (q (w 0x20ce02882cc9063 0x100241ac1090245 0x1dc37d4837879e 0x5040a2827e9073) (w 0x20f603b81229077 0xcc4203483f820a 0x136c0a44841865a 0x210e2a8853a89b7))) (q (q (w 0x111a422c5df0d85 0x156c24e834b0762 0x1dfa423c5990b36 0x15442ca48498bbe) (w 0x21361d186fa9097 0x213e35484410df9 0x1bd2428c3f10df9 0x1ab2429c6a90616)) (q (w 0xc2642983110612 0x214e37d84430d51 0x168c36082330d59 0x1a8a42ac6c50b3e) (w 0x175242bc2df05ba 0xb7434c48598b3e 0xb7439d485b8e6a 0xba4386485d8d3e)))) (q (q (q (w 0xba43d3485f8d16 0xc1435448618d36 0x110c3b74863860e 0xc1c18f48658d86) (w 0xfc41d1876090cf 0xa5e301829690d3 0x180e36486f90031 0x20ee420883b0031)) (q (w 0x1b5e3a186d70031 0x21ae360844b0d79 0x14e2436c2510159 0x79a437c45f08ca) (w 0x5040c048718622 0x15d42b7877c8303 0x1aec07a869890e7 0x11942cb48758e6a))) (q (q (w 0x8c413c487788c2 0x162243dc0bf10f3 0xba418d487d8a8a 0xaac0a982a890ff) (w 0x174c2e287be8553 0x220620785888557 0x1412441c2230579 0xb3a442c4d3091a)) (q (w 0x65410b48878462 0x222e1e2834a9113 0x1422446c21b0a55 0x1714442488f8406) (w 0x93412a82ce910b 0x174c0d481e89123 0xb540e681be9127 0x18dc2f14895859e)))))) (q (q (q (q (q (w 0x225e0a480050bde 0x11d244cc5450d85 0xb5c2d7489b82be 0x227e14487a4913b) (w 0x1244cc8990d89 0x9aa2f1c5e50bc6 0x134c2d845e58436 0x228e14382689143)) (q (w 0x1fe62e985c50ff1 0xb3c452c2d70635 0x22a60fc831e914f 0x22ae14382890d09) (w 0x1c2a0bfc14102fd 0x1bca456c73d0352 0x42421c48af8512 0x22ce14585889163))) (q (q (w 0x174c2e582230581 0x22de0b381e8916b 0x11560a3845f08a9 0xc7a45cc4d10b5d) (w 0x150c29548bb8512 0xb7418d48bd8b6e 0x23062e985c5117f 0x16e2461c22304c9)) (q (w 0x16d2462c54305ae 0x134428448c789ba 0x232e10181e49193 0x233608583cf0879) (w 0x158245bc5d3116d 0x59c0f348cf87c6 0x234e059826691a3 0x88c13348d58516)))) (q (q (q (w 0x2366085843891af 0x16d245ac1a91169 0x158246dc5bb04ba 0x23762dd85b504ba) (w 0xf5246fc3bf0a5d 0x13442dd48e187c2 0x239610d826491c7 0xb44473c2d70639)) (q (w 0x23ae08482d491d3 0x23b619783310879 0x162230bc6370c2d 0x18dc30948ef8a86) (w 0x22560a188948c27 0x17143e148f185aa 0x7fc32d48f38ba6 0x78410088f58e0e))) (q (q (w 0x23d63db88f491ef 0x23e62e785c50fe9 0x142247dc5430b0d 0xbfc16748fd8f6e) (w 0x95c1f280ae91ff 0xf3421e4257814a 0x240e26985089203 0x161a3e5c7cb0301)) (q (w 0xc42034905891a 0x40c0914907805a 0x242e1b884009213 0xd2a486c0651125) (w 0xd2a487c3e306fa 0xbe2488c411082e 0xdbc1a5491383a6 0x245622384050726))))) (q (q (q (q (w 0xab248bc4290695 0xf3c21c491982a2 0x166c12c85629237 0x93c17c491d8b2a) (w 0x24860298434923f 0x248e140848b0b35 0xa9a492c48d0a0d 0x6642534927849a)) (q (w 0x4da494c5950b32 0x10ea495c0ff0196 0x134c282492d823a 0x24c63e5827e925f) (w 0x19a633986690031 0x114a499c8ef0a79 0x225a49ac4fd09f6 0x6249bc21d0442))) (q (q (w 0xedc1a5414b8296 0x1654232891c9273 0x24f6119827e9277 0x1d9249fc48d0a15) (w 0x20024a0c775087e 0xb524a1c6d7087e 0x20240a449458466 0x251e27c87769013)) (q (w 0xeb428449498ef2 0x24fe1d6893e9297 0xd2c4a6c3e30b69 0x1d0a4a7c3b10a1a) (w 0x19424a8c747087e 0x1bf24a9c653087e 0x1daa4aac6fb087e 0x16d24abc77b087e)))) (q (q (q (w 0x7fc4aa49598aa2 0x117c229495b92a6 0x25761b8835e88a7 0x10ea4afc3cd0801) (w 0x10543e94961870a 0x258e16e88048fa7 0x25962e685c10635 0x259e250841d0b29)) (q (w 0x25a62ca81990b31 0x1922485c90b080d 0x17241f7496b80c2 0xb14087496d8b96) (w 0x8cc2a0496f813e 0x25ce115827892e3 0xafa4bac5670ba9 0x1064200497781ea))) (q (q (w 0x10d4029838a92f3 0x176c43f497b8872 0x94c29a856090ff 0x25fe2ef831a92fb) (w 0xd0422381330779 0x4241674981868a 0x26162f085d49307 0x261e2d084d30971)) (q (w 0x10e01283750085 0xdd621584250695 0x24e248bc423122d 0x97416649398762) (w 0xcbc445498984a6 0x26363db831e9317 0x1c324c7c2330a75 0x17742eb870709ba))))))) (q (q (q (q (q (q (w 0x264e0dc89449323 0xfc24cac48b08dd 0xa7413e499786a6 0xcda4cdc1711333) (w 0x168c2ea460f8c1e 0x267e18786f2933b 0x1c1c4d0c48d0f75 0xc3c46949a38e06)) (q (w 0x269628a859491a7 0x111c4d3c1350779 0x11244d149a989e6 0x26b609588629357) (w 0x10024d7c3a70a09 0x1bea4d8c3fd005e 0x130c21a49b386a6 0x26de42f897e936b))) (q (q (w 0x26e64d8836107f9 0x26ee018802f04f9 0x14124dec5750ba9 0x106449449bf8916) (w 0x270e20c84469383 0x9dc13c802d0301 0x271e05a83f0938b 0xe5421a49c98cd6)) (q (w 0x27361f089289397 0x1bec4e7c35307d5 0x274e1cc844693a3 0x27561e384190696) (w 0x111c4ebc40907d5 0x255437e83bf0732 0xd2c48b89cc93b3 0x15d44d989d8939b)))) (q (q (q (w 0x25544e749b38dfa 0x27544d989cc93b3 0x1c0c38086f9136a 0xf844d284469367) (w 0x26cc26f834b122e 0x137e4da86f90e02 0x10241e689d90df9 0x26d41df84470df6)) (q (w 0x26ce1cc870b0ad2 0x26ca4e6c1350cd5 0x111a4d9c70309be 0x1c0437c834b07be) (w 0x12344d789b51366 0x1c2c4c884d10e0e 0x137e279870309be 0x137a4c8c09d04f1))) (q (q (w 0x125c2ca44df89f2 0x26ce1f08594935f 0x26d62ec89590e19 0x129a4eac3850869) (w 0x276e2cd89d98326 0x1c0437c89d50695 0x1836306833693bb 0x14e42a082530ac9)) (q (w 0x1eee1a987ba93bf 0x16124f0c2950635 0x278e24685690bba 0xe824f2c4191371) (w 0x18c1d149e780c6 0x27ae264843493d3 0x16524f6c10d0879 0x27ac29c49ef932a))))) (q (q (q (q (w 0x27c64ee855313d7 0x26e24f9c35308dd 0x103c2c249f58df2 0x1c1c335848d0b0b) (w 0x1bf42b484f31352 0x27c4385834513ea 0x27741f185430e06 0x136626c85049353)) (q (w 0x268a4d4c9a913d5 0x12343dd49a386a6 0x1f9411987c68f77 0x267e4cf86a893d7) (w 0x27d643181090fc9 0x175c38685570b69 0x27744f8870b1352 0xe041cf49a989be))) (q (q (w 0x13e44d449dd886a 0xf344d186fc9353 0x26a422486fb0e06 0x15d44e749a389e6) (w 0x270420486fd12aa 0x14c44d1870b1252 0x1c0c4d483bf0e02 0x25fa4d1c4f30df6)) (q (w 0xc413f49cf852a 0x27de143831e93e3 0x19ac35480b507e5 0x15d43f289ad0212) (w 0x26f438149f986a6 0x7342dd870c93f7 0x42437a81bb0b46 0x191c4fd89e90d52)))) (q (q (q (w 0x1b2422383a70766 0x275c028870306a6 0xe14267843b13f2 0x25541a5857506a6) (w 0x1c041e683c90dfa 0x26a41df84df0df2 0x1b264d186fb0e06 0x268e4da85dd0e15)) (q (w 0x137c27987070d92 0x115619984548d93 0x21b23f8c1910fe1 0x51c229486d812a) (w 0x8fe0a2823e88a7 0x15820bec14102f9 0x11942b1456188ca 0x115e0a384568ac7))) (q (q (w 0x8f21afc32d06bd 0x50c0dd423d828a 0x6f60a181bc8377 0x6fa0e0c1430381) (w 0xcc41ea41bf8286 0x60e0a0818287ab 0xd82120c1450481 0x11942af4361865a)) (q (w 0x8ee0a2823a8abf 0x1fb211cc1450471 0x11942b247ed88ca 0x13be23184ee8acb) (w 0x12921c5c32f0715 0x118425144a588c2 0x129e23084a68947 0x13c2255c4610955)))))) (q (q (q (q (q (w 0x118425444f188c6 0x1fde0a287f68953 0x2382487c465121d 0x119446748e18662) (w 0x24d60a38934919f 0x25f24aec32d12b9 0x116c249497d88ca 0x153e22e854e8927)) (q (w 0xe0a1aac32506a9 0x4ec0d54383864e 0x6ae22d84948277 0x89a24ac45d0a99) (w 0xca41e1413d827a 0x5ae09c816a844f 0x11320b4c13902d1 0x4fc22743c3827e))) (q (q (w 0x113e064899a889b 0x1f8a2a6c3010fd5 0xc3c13347e38612 0xc2e18589768fd7) (w 0x211a4bbc44313d1 0x176c42c484790ee 0x26a62bc85d49337 0x2142426c8531099)) (q (w 0x1f14434484f909e 0x179e2f3800490a3 0x522002c5e90009 0x17c40a445e98bde) (w 0x17c62fa81488bdf 0xcda0a4c5f70291 0x18d42bd43378c16 0x17d631d85aa8af7)))) (q (q (q (w 0x187a2d5c63d0b55 0x18dc2fd45f78c6e 0x17fe31b85fe8bf7 0x17ba305c6390c59) (w 0x18e419b45ef8c72 0x187e3158620866f 0x17b22f8c62b0be1 0x187430845ed8c3a)) (q (w 0x185630e86148c23 0x18322f3c61d0bcd 0x181c002460d8c3a 0x5060a08018800b) (w 0x620a7c14f0031 0x50c00c4147828e 0x5160a280188287 0x620a6c14d0031))) (q (q (w 0x1b7c00c46078d4e 0x188637480188c3b 0x62315c6e50031 0x1b8400c462d8dda) (w 0x6632280188c6b 0x572005c00b02b9 0x540ae40118022 0x576369815c802b)) (q (w 0x11321e1c32b0785 0x11641e1444d8656 0x113622c844c8787 0x115a22cc33308a5) (w 0x117c49a445788be 0x18e61f0897c8c6f 0x5720a3c333028d 0x1ac4303415d8e92))))) (q (q (q (q (w 0x18763a6861c8c0f 0x18aa310c7570c41 0x1d6c316462b8eaa 0x18d63a886348c5b) (w 0x153200cc64f0031 0x15b43e6454d8bb6 0x18f61db894e8c77 0x1916206840b0c19)) (q (w 0x1b22311c6230899 0xc4c2c3464f89f2 0xd2c1e4897a8d4f 0x1b2632786f90e02) (w 0xd82369c0230301 0x2c0a246df8056 0xa5446046e18022 0x1ba614a887e8dcb))) (q (q (w 0x13fa376c4e70b69 0x1440df47498762 0x2404e89308f9b 0x24d60e681be90d3) (w 0x253e00780a111e1 0x111a4bec2df1009 0x273c33547498e92 0xb1408a810f0256)) (q (w 0x1c2c4ef85bb05ae 0x26d62a0809f0e02 0x1bf44aa85a11379 0x26d42a889c30e1a) (w 0x27ac1c383950726 0x10e429c8541086a 0x1c1438186f908a6 0xe1c21d49b5868a)))) (q (q (q (w 0x111c0958430937b 0x27462ba89d093af 0x8cc37980b707dd 0x10244aa89d093d3) (w 0xefc1e686fd0e92 0x1b243278703136a 0x26d62ef870a8e93 0x268c38349f98e92)) (q (w 0x1c324d1c3990762 0x14e42a889fb8bb6 0x27f41df89d093fb 0x111c4e184090dfa) (w 0x1d242e289f91346 0x193c37c84530e06 0xe1c49a47498d92 0x1f9421d82d5059e))) (q (q (w 0x52249ac9f513d6 0xf842a049a38c8a 0x2f43f549d18a76 0x27e6096886293d7) (w 0x1c1a4fec4f50e0d 0x13ba4ffc705130e 0x28062da85b903b6 0xc72501c5a10ba9)) (q (w 0x1752502c7b710be 0x154c4d74a078fb2 0x282e3db87c89413 0x150c29c4a0d8cd6) (w 0x279e1d689e6941f 0xc72508c04d037d 0x284e09687b705d2 0x4400a800b0c05)))))))) (q (q (q (q (q (q (q (w 0x285e45285ba942b 0x286611a80cf04f1 0x1f3a23dc47b04ed 0x103c1f74a1b8436) (w 0x24f405880c90cd6 0x2876086860302f6 0x43413b817b0c05 0x193c49a4a1f8466)) (q (w 0x28862d485d4926b 0x22bc4334a238dea 0x288c0848a1d0d52 0x1d2432787050f6e) (w 0x1bf43ec86c9126a 0x1c1c1df83cd07a6 0xe4c1d884350876 0x287638586c90766))) (q (q (w 0x280e3828a030e19 0x1bd418f85f3115d 0x13d447a85d50b52 0x10c407780e9026a) (w 0x1d2432787050fb2 0x111c3858935068a 0x27fa077c6c9143a 0x1c344ef844909ea)) (q (w 0xb5c4bf45f38e02 0xe542f989ff8b76 0x19ac21a82950702 0x111c077841b079a) (w 0x24d41a287490c9e 0x3be50e870b0d92 0x1a2c16f80ff0de9 0xa542f9c87f0636)))) (q (q (q (w 0x28960c68276943b 0xec438388f51205 0x1c3438283a70766 0x6941ee8808944f) (w 0xb7c15f85b10b5e 0x287c37d86f5069e 0x168436386f70dfe 0xa04146829101e6)) (q (w 0x17ce05a83ed0be6 0x20260938a130d15 0x10ec1df83d30be5 0x283c2d745f3886a) (w 0x4cc4c3885f0892 0x134c2d089e70c8e 0x22544a24a0f8e1a 0xf7430448958466))) (q (q (w 0xb7c2d885af0bee 0x261c1f683c3069e 0x16841c686f70dfe 0x1bd22d8c0b509a6) (w 0xefc21985b1112a 0xe041c386fb141e 0x1bcc40486a90be6 0x1c1c2698a030af2)) (q (w 0xe3423387050a32 0x13d422384090e1a 0x289c223842d0cd6 0x17ce1c984348b63) (w 0x1752404c9c3079a 0x288a44ac0b512da 0x1c1444a86a90212 0x12e41ce83ae9407))))) (q (q (q (q (w 0x17dc28283c306ca 0x5242f4848b0c2a 0xa3414882050b2e 0xfb418d831d0502) (w 0x46c05a81370106 0x5ec14d827c86cb 0x42408e860305f2 0x1bcc1b286a9020e)) (q (w 0x19ac50185c90af2 0xefc1e98409085a 0x10ec22382d7022a 0x13b42dc8707086a) (w 0x134427383950732 0x1bf42d889590aa2 0x1bfc49a80ef1012 0x193c38285190d8e))) (q (q (w 0x1b241c6874908ce 0xd961ae840681df 0x214c081860301ae 0xf3421c8435070e) (w 0x1d2436480ef12aa 0xe762118a0881df 0x1d244fe85e101dd 0xebe225852881df)) (q (w 0x14121f6c28710fd 0x2d41f745b189a2 0x180a327c40f0c2b 0x16e2363c0d5019e) (w 0x4c450646c987c2 0x1c0c14a87f48dff 0x24d62a185288feb 0x27f618d88c50b11)))) (q (q (q (w 0x124e2f786250925 0x280e4fc83bd088d 0x10e2504c54513c5 0x280c4fac3df13ea) (w 0x280e37c87010696 0xfaa506c3c51371 0x103c1a989dd077e 0xe9c3358a0d0dfa)) (q (w 0x1be422386fb135a 0x1c0c07787090ace 0xd2c50189f509ea 0x26b638586f90e02) (w 0x277638285a50ba9 0x269e20789a70cd5 0x10044d880990c05 0x27d621a843900a6))) (q (q (w 0x1c041a58a03878a 0x14742c44a0f8df2 0x284e2b388950baa 0x4d4354866b052a) (w 0x3bc38483bd025a 0x111c50786fd134e 0x283e140831e934f 0x269e4d689a70e15)) (q (w 0x288e37c84f312f5 0x1c342da84dd13b9 0x1c242b38858944f 0x159c51380ef10b3) (w 0x288c1f080ef0e12 0x269c37c87010696 0x16e24d3c9ad0e16 0x28743868a23914a)))))) (q (q (q (q (q (w 0xf8c3358439052a 0x26b44d383df084a 0x1c2c37c87010696 0x19ac37286f4934f) (w 0x49c09581090d16 0xa54479468b90a6 0x1a2e34584388dcb 0x269c34583c512a9)) (q (w 0x1c2c37c87010696 0x41c08186028d17 0x111c27983bc934f 0x287628889b2935b) (w 0x111c4d683bd12f6 0xd2c34589f90846 0x28524d6c6f90e02 0x16d42dc84e304aa))) (q (q (w 0x1c042ad89690b32 0x289e140887e93f3 0x1752514c55b1401 0x280c37e8571135a) (w 0x108c4fc870d0b3e 0x1be4380834b0d16 0x26b44ee80ef0e12 0x108c50186fd0ae2)) (q (w 0x1be4380834b0d16 0x16d24d6c0ef0e12 0xe0421a49f98ab6 0x280c4aa4a2b877e) (w 0x1be4380834b0846 0x21a2345c68b135a 0x9742b048698146 0x1bfe09986fe935b)))) (q (q (q (w 0x26b62da89ad0b75 0x2852516c12710c5 0x31c2004a158e02 0x25364a689ac945f) (w 0x14e2518c38d0c19 0x1012519c557078e 0x156429d4a35819a 0x89a51cc22d146f)) (q (w 0x23e1f583f1011e 0x13c51dc3950715 0xd740658406947b 0xd9606d8364947f) (w 0x189a4fac3cd13e9 0x7340dd46278bd6 0x290e1c4843a9483 0x13cc3824a45821a))) (q (q (w 0xb5417881be948f 0x16e429a82ce9493 0x293602a838a9497 0xb3a527c2810635) (w 0x9742b24a5181fe 0x29561ae840494a7 0xb4452bc24f0479 0xd2a52dc2d514b3)) (q (w 0xb142dd4a5d86b2 0x291e2d08a4694bf 0x29862ac822f0a75 0x298e21d80a107a9) (w 0x29961a2838513aa 0x102421586150cd5 0x102421589c88c2b 0x253e051894e9393))))) (q (q (q (q (w 0x217c4f04a6787aa 0x1bfe37f8a05139a 0x217e3868a47140d 0x13624e6c4090b15) (w 0x1bfc38543a98752 0x1a2a26cc85f0e0e 0x1bfe22383b70762 0xff41a683571355)) (q (w 0x1c2c38083cd13be 0x2164386485f8682 0x13cc42f48598e16 0x277c1fe835708a6) (w 0x3bc1a08417079a 0x1c0437c84d910b2 0xe641a289ac88a7 0x26b427089dc89b3))) (q (q (w 0x1c2c384856708a6 0x139c4d64859868a 0x216642c868a90bf 0x1c1c1d383b911f9) (w 0x26b426886ff088e 0x26ae42c834108a6 0x284502c38b0875 0x291e4bd83d5001e)) (q (w 0x4b432383ad11f9 0x134414a8a130d52 0x19ac1a08453135a 0x26ac20488590856) (w 0x137438387090e16 0x114c37c89ad148e 0x1bf442c8341067e 0x26b426888fc9357)))) (q (q (q (w 0x1bfc38383a70682 0x26ac20b84470772 0x9da229c85908a6 0x1fd438348598466) (w 0x23f61a989c88feb 0xc6a3fac40f0fe9 0x105c50349ab918a 0x114c07786ff1393)) (q (w 0x27a61df89e89427 0x42421d8a4d05a9 0x293444a86a8949b 0x1bd44bd83bf13d2) (w 0x19ac3828a130b52 0x10ac27986fd0fb2 0x1be437f8409082e 0x1f6622980ef067e))) (q (q (w 0x272422989f5140d 0x19aa4e4c45301de 0x21323fac12b0fea 0xd4c3fa86a900c6) (w 0x1f6438584f90e06 0x191c1d389c90b92 0x1fd622980ef0772 0x8cc1678a1f09fd)) (q (w 0xc7414088af05ae 0xf4c37a87b7063e 0x1fd4382897b0b52 0x1c2c37c84470772) (w 0x1c1c22980ef067e 0x1bf23fac9c90fb2 0x1fd622987f513ea 0x1aa2426c12d1415))))))) (q (q (q (q (q (q (w 0x27242e4884d11fa 0x1bf438587d90e0e 0x1fd4215866b082e 0x1852457c45301de) (w 0xcfc37c897b077e 0x13e407784170dfa 0x213435488af0e06 0x17243fa842b0cd6)) (q (w 0x1c2c3ec87071392 0x2952229c45301de 0x35c202461581ae 0xe244c5860306b2) (w 0x1c0c2b785d48fb3 0x21361b9891c8feb 0x1fd638484f90fe9 0x1f62457c3590809))) (q (q (w 0x10e421d8961079e 0x93411f47d98e02 0x231a47ec27f04fa 0x104c1a549c987c2) (w 0x1440dd4413883a 0x27d606d8a5493d3 0x109e21784270695 0x281e1a0849d1239)) (q (w 0x9f2505ca630869 0x3342cd84050902 0x287e07c84389427 0xb40c7827102f9) (w 0x165a0bec4050912 0x166a526c55d0536 0x16ea531c35702fa 0x29ae2718a6985e2)))) (q (q (q (w 0x29b62ae82ed0b71 0x133a02ec05d0111 0x258427085bb058e 0x27c11e4a6f870a) (w 0x1152538c2cd05a2 0x29d65378a7389f2 0x29de1a083791239 0x1a2c1a289bf1239)) (q (w 0x111c1d3870114ee 0x1fd438284d308a6 0x26fe37f87070e1a 0x13fa3ecc11d0fb1) (w 0x269e08e89a714aa 0x101453cc0cd026d 0x25dc2b9834d0de6 0x4544d386a90baa))) (q (q (w 0x191c2dd843b1416 0xd141d983990726 0x1bfc22383a70e12 0xeba4d3c7f5137e) (w 0x150c0be87030ade 0xefc52385950b36 0x25ec1a0837906de 0x1c1422b89a70d16)) (q (w 0x1c2437c84470fea 0xa044c647f588a6 0x111c1dc86ff0e0e 0x16943828a650d16) (w 0xde42cd87090fea 0x16943828a650d16 0x114c38487f5088e 0x1aa43db8866934f))))) (q (q (q (q (w 0x1fcc2cd87d90502 0x29d434583790772 0x1bfc2238707134e 0x169438686f50e0a) (w 0x1c243fa859f0b4e 0x29944ee46f588a6 0x245c20c86fd0ae2 0x114c38086f90dea)) (q (w 0x8c413f46f58e12 0x138c17b85ba8fb3 0x269e14f859a8feb 0xd1434549bf8936) (w 0xe4c4e149dd8682 0x129c0a9856294f7 0x19ac05b86f294fb 0x16ea53fc29f054a))) (q (q (w 0x6cc1664a8189da 0xf4c2a04a838466 0x13ac1098516950b 0x2a260ed85b8950f) (w 0x2a2e1e689cb0825 0x2562546c233059d 0x13a42db4a8b9516 0x2a4611989c4951f)) (q (w 0x10a4549c379088d 0x2a5622986f501de 0xa0422383b91319 0x3bc2148a950b36) (w 0x1c1a4c6c4530dea 0x3bc214898d0dfe 0x129a229c4530dea 0x156c49446f5832e)))) (q (q (q (w 0x125c0c046ff8682 0x28a41a5498d893e 0x2a564fc834a9453 0x26b254bc25d059d) (w 0x16f254cc34b09c2 0x81c2f54a9b8c72 0x60413e4205840a 0x2a7e0868992953b)) (q (w 0x2a861e880d30801 0x1002551c5530a71 0xb1421c4aa587a2 0xf242dc853f154f) (w 0xf2c21c453f8aae 0x287e1e98a1e9553 0x14b2555c3950b75 0xd1442f452d8a86))) (q (q (w 0x126c152859a90bf 0x2abe05e896c955b 0x1752558c34509dd 0x2d44274ab38fae) (w 0x2ad620c8a0a909f 0x1662229c4530df5 0xf7c4bd4ab78aba 0x2ae627384dd0696)) (q (w 0x213e37e884f0d51 0xb5455dc0a307a9 0x49c17c81090872 0x74c1a981bf109e) (w 0x1c1c27a85170e06 0x16d42ae858d0bc2 0x19ac1ca83870b76 0x3bc37e8a651416)))))) (q (q (q (q (q (w 0x245c20c842d0846 0x170c38086f90852 0x1bec2ed870d0812 0x2ae44a6484f88a6) (w 0x2ae638086f901de 0x213e229884f1369 0x106421183931415 0x17743834abd922e)) (q (w 0x3bc55e870b1572 0x176c386884f06ee 0x213e22987010df2 0x27ec2294ab9888e) (w 0x114c2f0870693f7 0x285453f83f2957b 0x16741a983bf04aa 0x13a428a870312f6))) (q (q (w 0x26bc2dc88c70dfa 0xedc2ad8a03152a 0x27ec55e89390762 0x114c2e187010df2) (w 0x26d455c86fb109e 0xf8c2b1445388a6 0x213e12e85968a2b 0xf524dac5c70a11)) (q (w 0x27ee1a580ab083e 0x280e016809d0281 0x79253fc1b505a1 0x106c2024ab9833e) (w 0x2afe14a8724957b 0x258a560c1b705a9 0x6e416a4ac38412 0x2b1e104831c958b)))) (q (q (q (w 0xc72450c5a11141 0x7f42f44ac98402 0xa3418d4acb83f6 0x7f40a44acd85b2) (w 0x93c16a4acf83f6 0x443664ad185a2 0xb42569c71b002a 0x2c5694ad581fe)) (q (w 0xf8c1ef853895a7 0x2b6627c871c95af 0x16e256dc1ff12f9 0x28421a4add849e) (w 0x1c6c5694adf8876 0x2b8611b82ce95a7 0x74c571c1d70b75 0x1b343f38a8495cb))) (q (q (w 0x155429d4ae78e26 0x27c1664ae9845e 0x6a425d4aeb85a2 0x2bbe0af81e695db) (w 0x29f648e8a7d1251 0x18ca578c2530479 0x8242854af3852a 0x2bde0d484be95eb)) (q (w 0x171457cc2870635 0x93c17f4afb8ba6 0x2bee16e8afa95fb 0xb5257fc28704cd) (w 0x26c0a24b0184e6 0x14e412982389607 0x112c23a4b058a82 0x2c261b88360960f))))) (q (q (q (q (w 0xf3c585c4070802 0x2c3e1e68540961b 0xf3429c82530a81 0x225e0e288969623) (w 0xf3458882390a81 0x2c560da8a5a9627 0x2bfe2e785d315fd 0x9f258bc20912f9)) (q (w 0x17144fb4b1982f2 0xe0425f4b1b8ba6 0x174c2e2831c963b 0x19dc0688668963f) (w 0x2c8e1ab834a9643 0x54c0c7823f04f1 0x2012592c8fd0302 0x17fc2f44b278402))) (q (q (w 0x2cae10089f69653 0x2cb61bd83730809 0xa9a597c48308b1 0x2cc62cc896904aa) (w 0x101c200802b1611 0x13c60ed84f09613 0x2cce592802911f9 0x16d259ac20103c9)) (q (w 0xe544d68b378b1a 0x1224596834b0876 0xac014884108ae 0x2740914b3994aa) (w 0x3dc21d4b3b8206 0x3540678800967b 0x292652482ce967f 0x2d06003800f01c1)))) (q (q (q (w 0x12f25a1c5c51009 0x35458144bd8702 0x25fa5a2c27d04ee 0x1b2421c4b4785d2) (w 0xaee10d82ba8d93 0xb745a4c1ff0639 0x2d360ff83189697 0xebe2e585cf075d)) (q (w 0x2d3e14385d310fd 0x1f225a8c2dd12fd 0x166a5a9c5d30b8a 0x112c2954b55941e) (w 0x2d662a8898e96af 0x10ea5adc4e10b69 0x16d426185b9058a 0xd2c1bd85970fee))) (q (q (w 0x14e40518b5b0662 0x2d7656b85510a76 0x15445ae84630b69 0x138c17885b696bb) (w 0x1fdc12684610dc2 0x2d742cc89690b2a 0x14ec29c83310146 0xeb457a4b5d8aa2)) (q (w 0x25da5afc5e115eb 0x192c3568b61875a 0x1bc3214b638e5a 0x1843284b6580ca) (w 0x114a5b3cb650d66 0x10643e24b6990a6 0x2db61a983a296d7 0x25825b7c3ad0a15))))))))) (q (q (q (q (q (q (q (q (w 0xcc456b834b0592 0x129c0a9823908c2 0x14ec29c80a306f6 0xc4418686aa96e3) (w 0xdec4b0834a96e7 0x118429c833115ae 0x15dc1a989c696eb 0x1afc3cc86810ef6)) (q (w 0x2dde3e2876b0e42 0x2de605e857907dd 0x19dc5bdc5e11655 0x2dec3324b7d96f2) (w 0x15d44e34b7b96fa 0x1aac38e866d06a6 0x2ddc5bd87150e2e 0x218c26f842d16ef))) (q (q (w 0xf3408484cf0f8a 0x8e420483bf070a 0x14ec29c80a302a6 0x129c5b88b7509f6) (w 0x14e41988ad70696 0x245a26fc37b08c2 0x2dac4a0810912c2 0x2dc629c83310832)) (q (w 0x15dc0b380b704d5 0x1e1433d8775061a 0x2dcc5bb4b758e36 0x2dd448b89610212) (w 0x10a421684fb0e92 0x10241df83310436 0x137c2cb87f716e2 0x14e41e6853b0146)))) (q (q (q (w 0x1afc07a869c89bf 0x13e426f47498e72 0x17843d644df89e6 0x2dd61e6853896e3) (w 0x1dac3cc83530749 0x13e4549892896ef 0x137c2ca846109e6 0x44005862089bf)) (q (w 0x2c3684a938f1e 0x60a5bdc7330022 0x2dea0c1c1f709fa 0x2dcc4cf4b7b802a) (w 0x2dce08482d0933f 0x181a2fcc3070bf1 0x5435c800b0022 0x22642c34b7d8d72))) (q (q (w 0x17442e382330d82 0x171c2c34b7f8d86 0x14ec3604b818ba2 0x2dfc5c085431132) (w 0x190a5bfc6c3091a 0x181c0398505075a 0x13440eb81f70096 0x23ec35985c70b6e)) (q (w 0xb3457582d104da 0x1afc2468b7f05e2 0x13f427b86370d76 0x1ac43618b7d035a) (w 0xa042e885c70d5a 0xa8414c88630602 0x218a5c1c5f9053a 0x32413f4b8589fa))))) (q (q (q (q (w 0x27443f64b8782ee 0xc1c5c14b898a76 0xd4c23a4b838256 0x2e3613688ea9717) (w 0x29c25c7c2550599 0x13dc2774b9185e2 0x2a2654485b49727 0x2e5616a81b3129d)) (q (w 0xb525cbc0790245 0x2e3a5ccc0a303e6 0x63c0fb4b8f849a 0x16ec2af4b9b832a) (w 0x2e7620c82ac8abf 0x2e7e584817900f5 0x2e8606c81031075 0x2e825d1c6370a75))) (q (q (w 0x2cb42544ba1820e 0x2e9e27e8b0a974b 0x1fa403b883b079e 0x2ea63f28ba101b2) (w 0xab40bb824d04fd 0x2ea406c8b830fca 0x7dc27d81c09757 0x6540c787e500f2)) (q (w 0x2ea45d5800702a2 0x10042c885389757 0x23f431b83cd175b 0x245d587e502ee) (w 0x1f5406c88411752 0x2ea61e88b0a8fab 0x620c1cb9b0305 0x2eae03c807500ee)))) (q (q (q (w 0xb2a5d7c3030d99 0x2e6c153824d04aa 0x4745d781b51763 0x1f545c180d701b2) (w 0x1f545d588351756 0x9fc0f782d49757 0x95c2004baf8462 0x2ece181864884af)) (q (w 0x3440918075175e 0x2eae3ea8bab0202 0x50a5d7c0d7172d 0x4244768baf1236) (w 0xc0c38f4bb5836a 0x2ee606c883a976f 0x1f525ddc17704fd 0xc0c4014bbd976a))) (q (q (w 0x2ec2401c1e100f2 0x2ec608280770fd2 0x200c5cd8b8f054d 0x2efe5c187d5177a) (w 0x20ec5e0c109175d 0x2ef45d88bbf01b2 0xb425dfcb830faa 0x2e7c3ec411f823e)) (q (w 0x10641544bc38012 0x2eac04184011786 0x4040918bbd1762 0x2e0c5df80d10faa) (w 0x2ec605182d49757 0x2ef45df81011756 0xc1450a4bab8faa 0x1f1c5c687d4977b)))))) (q (q (q (q (q (w 0x28f446e4b8d9756 0x55417f84f90876 0x24ea51ec2ad02a2 0x2ef420282f108fa) (w 0x24f451e829f0832 0x2e0c13f82c5049a 0xdcc36f4a3d8f8e 0x2ef420282f11276)) (q (w 0x93449e829f0832 0x244236fc7c704fe 0x237448a8bbf872a 0x5440aa82ff0876) (w 0x28b451e86df055a 0xb14126893d1082 0xf143e38b8304fe 0x36413f82c50246))) (q (q (w 0x1b7e5d587c70faa 0xac41d804f13d9 0xb1409186df080e 0x36413f87d50fb2) (w 0x2e3408f8bab0f8e 0x4243f4411f8faa 0x1f1c3ea811f0dbf 0xac41d411f9756)) (q (w 0x241c13f49ed809a 0x1fa408282c91076 0x28b606c840713da 0x95c0918125173d) (w 0x3c08082310fb2 0x49606c8a2d0012 0x8c45ca88911779 0x4043ec818f0f8e)))) (q (q (q (w 0x1f1c08f812501b2 0x4965c187d51756 0x244212bcb831739 0x5440aa81bf12c2) (w 0xa413f824d04ae 0x1344f6883b080a 0x47c06c88410246 0x4240928bab0f8e)) (q (w 0xac091411f8faa 0x122427f412581ae 0x13cc27a845884af 0x27b611e82d48fab) (w 0x28b638b830d0df9 0x1c7251ec5510b6d 0x27421c4b8d8896 0x2e76181871c972b))) (q (q (w 0x16ba5cfc30315a5 0x3725d5c5cd0b8e 0x1af206ec4011362 0x1cc0fb4bc389f2) (w 0x2f1e107816f178b 0x2f261d983b90695 0x836108820d16f9 0x165c2cc837b13b1)) (q (w 0xf8c1a089da9797 0x10ea4edcbcb0ac6 0x24925e6c38901fa 0x8545be4bcf8402) (w 0xbcc56a4bd18426 0x2f4e029810e95ab 0x2f5628b84f50951 0x2f5e2ae82ed0b6d))))) (q (q (q (q (w 0x291a5ecc939088d 0x21ac2954bdb8d62 0x139c2098bda97bb 0x2f7e27b886297b7) (w 0x16ec5e882f3026d 0x10b41d884e70a2e 0x127c35c86b1122e 0xefc1fe86b497c3)) (q (w 0x11d4294834d06a6 0x1acc35d886b02ce 0x169427b84f50d52 0x1aac36085730d7a) (w 0x166c2a18551053e 0x2f8423ac4f312d2 0x2f865368b7d093e 0x16e223ac49f08e9))) (q (q (w 0x2f962ae8be384aa 0x2df45f3c55d0b32 0x1bb448b447588ea 0x16345f4c6b90d62) (w 0x9542cb4beb88ea 0x2fbe273891697db 0x1ae43588bdb0a2d 0x2d9c0f24bdb89e6)) (q (w 0x6a45ed81f917a2 0x1af427b86a90612 0x15442ad86ad09e6 0x1ae4358863d17d2) (w 0xc265f5847517c2 0x16e223ac55d0b69 0x2fac184855d17da 0x1aa607f84388613)))) (q (q (q (w 0x12aa497c5d9125d 0x12ae2c9819906f6 0x17522c9cb8904f1 0x168c3624bd18f8a) (w 0x55c17e4bdb8d5a 0x103c33742fb85f6 0x103c33642fd8e7a 0x28c11f4be98e4a)) (q (w 0x2fb6129853517d7 0xef24dac4d31369 0x111c5f8c341068a 0x40c083814097e7) (w 0x2fde129827697eb 0x181a5fcc83b1001 0xdcc4dc4bfb81a6 0x26c11f4bfd87fa))) (q (q (w 0x111a5ffc27d04ee 0xe6c02d4c01874e 0x300e27c86ba80b7 0x1fa4082810117f1) (w 0x8242844c0581b2 0x166a604c5e1180f 0x21e2605c3fd06e6 0xd4c5834879819e)) (q (w 0xb440da8b02981b 0xc0c38b4c0f859e 0x304e47185089823 0x1c5260ac0f50579) (w 0xbe42dd4c1780de 0x115e19984569833 0x280a31bc3330c6d 0x11844ec4a038662))))))) (q (q (q (q (q (q (w 0x2cfe06c8b3e93b3 0x2a1a4bec5db12f9 0x17644814a87876a 0x1b8600a86e09207) (w 0x2de2450c5d91141 0x200c3e34b798882 0x2eee06d8bba9007 0x2b32503c343140d)) (q (w 0x16a45764acd8602 0x2f3e2ee8bce95db 0x1f4a605c41d1815 0x20344bd47d3801a) (w 0x277e43789de9837 0x2c5a37fc3490dfd 0xc0c5954b178bc2 0x2cd61828b349657))) (q (q (w 0x25ea5e5c8771795 0x175c4ba4c1d89f6 0x279e22189e692eb 0x792327c4410c9d) (w 0xc0c4fb4c1f860a 0x2676180899c93ef 0xfaa4e3c441138d 0x10fc4cb4c21887e)) (q (w 0x291e4068a469847 0x18ca55ac4231569 0x210448a4c25860a 0x11062208894922b) (w 0x1fa44ac0271671 0x1b8203ec07d000e 0x200c2fc407f82ba 0xea62ec83a88dc3)))) (q (q (q (w 0x2c52401c5db15b5 0x17845954adb801e 0x25d62cf8974962b 0x267259cc56b0c9d) (w 0x1784612499d8bb6 0x309e0e884ee984b 0x14ea5bdc73316f5 0x23f2614c9d10aca)) (q (w 0x240874c2b82ee 0x13dc390410f800e 0x25ce0678972985b 0x8fa617c4f70fc9) (w 0xd4c6104c31813e 0x1dc41a9879e9843 0x30d6013827c9867 0x150261bc1791795))) (q (q (w 0x94c6184c398142 0x10e2618c12304f2 0x18aa61dc0a3013e 0x17444cb4c3d80f2) (w 0x12343d949978ba6 0x33c4844c3f8f3e 0x189e31381aa9213 0x165a620c4850a75)) (q (w 0x5dc0a04c43892e 0x94c13c4c45968a 0x12343d74c478b2e 0x12343d24c498f36) (w 0xbe42dc4c4b8f2e 0x4400a862c989b 0x2102627c7910016 0x31460068801167e))))) (q (q (q (q (w 0x1002629c11f04f1 0x9b41664c5587c2 0x316604c82ce98af 0x9e23e6c7cd059d) (w 0x8cc5c44c5b819a 0x30a40b9845898bb 0x2eaa62fc23310b2 0x157c5474bab85ae)) (q (w 0x103c4cb455f89d2 0x318e1d6890298c3 0x3196548818d10b1 0x12c62bcc5703ed) (w 0x4400a814698cf 0x1fa634c45f0016 0x540a04c6b8452 0x31be1f0856298db))) (q (q (w 0x31c632e83ad0ed9 0x1ea2639c44b0a5d 0x2d5a63ac7ad0a8a 0x181263bc5d10b9a) (w 0x13f422c46058be2 0x31ee5f4871698f3 0x1ad435d886b13e5 0xf344d84c7d8ba2)) (q (w 0x320607f843a98ff 0xb52641c54316e9 0x2f7c35f4c85821a 0x31ac17782d097bf) (w 0x29cc2674c8785aa 0x2164016827894e7 0x31ac13c4c898466 0x9da645c02d02e2)))) (q (q (q (w 0x1ae45be8c6b0536 0x7e42e38b6e991b 0x218a647c20b0c86 0x2dbc321420d841a) (w 0x324e0fc820b1923 0x31f2647cc8f0d65 0x31f6245826f165a 0x9c04c804b0c0d)) (q (w 0x31f464ac27f05aa 0x13ec31b8599131e 0x129c1bd8c8f03ee 0x218c0d684fd0d66) (w 0x1afc18086ad0916 0x32543564c7d82a2 0x240c3624c8f8602 0xbc41d68209192b))) (q (q (w 0x12c03882d10c86 0x325e18086ad035a 0x1cc57acaf50c85 0x323c1188c970c0e) (w 0x171c0fb84fb0d7a 0xc0435686b3035a 0x1acc35f85c71926 0x240c45e86c49927)) (q (w 0x112c35f85d10b9a 0x86c1d688bd8d7a 0x13f416686bb0d66 0x1afc0eb81f909f6) (w 0x82c3218157041a 0x6b42fc86290d82 0x75e18086ad03a6 0x7d4647821b1179)))))) (q (q (q (q (q (w 0x1424268850103e6 0x240c3628b590d82 0x18dc2fc84fb0d7a 0x142c24686c310c6) (w 0x1ab42e383ad0412 0x21ac25d48bd8602 0x326635e84d30b9a 0x323264dc2590a75)) (q (w 0x323618086ad053e 0x326264ec6390b71 0x7c46358c8d1712 0x1ab435c819f035a) (w 0x18dc27d85ad0602 0x13f435d84f70d7e 0xb5c1664b8990c6 0x22743144c8d8436))) (q (q (w 0x323e64781f6913b 0x1ab42e685c71139 0x13ec35e84d30602 0x2eaa44ec4f70d7e) (w 0x22341664bab89a6 0x2274360886b1756 0xc0435685d10b9a 0x13ec35e84f70d7e)) (q (w 0x223643184fd0d76 0x190c5d5c20918c5 0x7dc633860700e6 0xb44575826d03ae) (w 0x1afc18086ad059a 0x1acc27d86bd09ee 0xe3448b4c6390c6 0x181c2f5800d0c1e)))) (q (q (q (w 0x325c2ca848f0922 0x9b40fb8c7d1926 0x1a9435786b90462 0x218c18086ad0d6e) (w 0x123e0e186bf0d76 0x5dc086810b0c0d 0x74c24782d5191e 0x1b042a4854b18c6)) (q (w 0x2df44468543131e 0x1acc5c48b8f16fe 0x13f435f86bd0d76 0x1ab427b84fb0c6e) (w 0x16b443182810602 0x9541788b7c891f 0x1cc45e86428923 0x1afc62b8c670c0e))) (q (q (w 0xb4435d84f703ae 0x31ac0d684fd0d66 0x124443186b90462 0xc04356848f0d8a) (w 0x2df412c85b883af 0x12440eb82cd035a 0x1ab4431848f0d8a 0x318435a41d78602)) (q (w 0x16e42a18b80891f 0xa0418086ad16fe 0x13f435d848d0c6e 0x13dc35f829f0d86) (w 0x111a248c1d710c6 0x237c58445498862 0x1b0443587bb0d6a 0x7dc10d823304de))))) (q (q (q (q (w 0x1ab42e885cd191e 0x13ec0ca818f0602 0x1b0c27e86bb0d66 0x218c27b86bf053e) (w 0x2eec5fd488d83ae 0xb0c13f80b1091e 0x1acc248888d036a 0x218c36184fd0d76)) (q (w 0x1ab40eb818f053e 0x75e5c186650602 0x16e42dd8ab10ac1 0x75e0eb85f8891f) (w 0x124600680130c0d 0x17442e684e117b9 0x2f72446c21b0d82 0xd2c2508c6b09c6))) (q (q (w 0x173435c859b111a 0x18a436081d70ba2 0x1244166821b0bf2 0x16e42ad854315d6) (w 0x1aec18086ad0b76 0x245c1ca8ab4911b 0x17e431486b9111a 0x1ab42dd8aeb0922)) (q (w 0xa461a488d8602 0xde41bb859a917b 0x2ac648b859a91bf 0x75c35c834b0932) (w 0xbc1fc835e956b 0x26fc0b9827d0912 0x138463584570936 0x223455a833f09da)))) (q (q (q (w 0x12442dc85bb0ab6 0x1ae431482cd15d6 0xc0435685f903ae 0x2236027843a86bf) (w 0x1acc303807115e9 0x122c0cb81f7004e 0x26c5f086bf0b8e 0x218c0b6827704fa)) (q (w 0xd7c17682f116fa 0x75c2fc83010d5a 0x173427d8bdc956b 0x37a57ac6c10ba2) (w 0x2bd25bfc419085a 0x5b413b821b10b2 0xbb41788b7d10c6 0x2e1435d83010d5a))) (q (q (w 0x75c55a85970a86 0x14521afc35f0bf2 0x37c13c8c470466 0x1ab42cb8419085a) (w 0xd7c2fc81d70602 0x8cc1148562956b 0x55c645827695eb 0x165c1f1851515ea)) (q (w 0x1ab435c8ab51912 0xd7c2fc81d70602 0x2e060bb8862956b 0x13f40fb820d0de9) (w 0x2e0413b822910c6 0x75c18086ad117a 0x83655a837b0bf2 0x17e40eb8b7f04f9)))))))) (q (q (q (q (q (q (q (w 0x13dc61b420d841a 0x2ad4431858d03ae 0x158a106c20d0bf2 0x150c4c48341113a) (w 0x13f42cd8599094e 0x17e40eb83010d5a 0x83427b835f0d8a 0x1aec2a18bdc86bf)) (q (w 0x86c27e84fb0b32 0x5b442c82770d82 0x1ab42e885cd06be 0x8342fc81d70602) (w 0xd7e0868606841b 0xb52106c20d10c5 0x227613c86f58132 0xc04356820d0462))) (q (q (w 0x2272106c5f903ae 0x1ab42fc823103ae 0x1344283489d8602 0x9e4016835e956b) (w 0x22740eb85f904ee 0x2e0618086ad05aa 0x8240fb80710c85 0x1c46484b8583f2)) (q (w 0x83c64840718b8e 0x1acc2e3807103ee 0x12342fc816d170a 0x1c610686c30d76) (w 0x1ad4359886b0f75 0x1c430380db09f6 0x227410686c30d76 0x17e40b681d704fa)))) (q (q (q (w 0x31ac27b86bf09fa 0x17e411986b905e2 0x1c618086ad1702 0x1af23ddc8bd0c0d) (w 0x13f427d86bb18ee 0x1b0403888990436 0x1ab42fc8b810466 0x2dba038c20d0602)) (q (w 0x1c44314b858406 0x2b8e571848e80e3 0x2f745c4c4fb10c5 0x17442e68b810436) (w 0x17e403886290d82 0x1eea5c0c3010d5a 0x1eee2fc81d70096 0x1224332848b0b09))) (q (q (w 0x36c01780c90d6a 0x17442e3817b04fa 0x1aec10686c303ae 0xb441af85f91702) (w 0x1c43148457113a 0x13e418086ad0bf2 0x1ad21afcb810d76 0x5dc1398b0b13e6)) (q (w 0x2b8c64e86b303ee 0x8a444e85d10f76 0x21ac361848d0a02 0x13f435d82cd1712) (w 0xd7c44c82d110c6 0x8342fc86290d82 0x2f7c03883010d5a 0xb404c860680e3))))) (q (q (q (q (w 0x144164827704f2 0x17e40eb83010d5a 0x7c4431420d80e2 0x17e40eb827706bf) (w 0xd4c4ca458580e2 0x8443586b5033a 0x31ac35d86b301b6 0x6dc0f584fd181e)) (q (w 0xd7c13e8863035a 0x8cc11882c30922 0x174435c820d0b0a 0x17e40eb83010d5a) (w 0x34c13c407180e2 0x8360bc827683af 0x9e413e817318d5 0x124606d827c86bf))) (q (q (w 0x166a2c2c3530d65 0x14aa3ddc5970a2a 0xa7c63448998b3e 0xf844d8489d8536) (w 0xb3a2b1c5150ac6 0x2a5c4c7499585da 0x14402a890093e7 0xfa406b8b20952f)) (q (w 0x33c06a86689643 0x4400a86689703 0x2e2633d800b0cf6 0xc0421d80f30581) (w 0x44005863497bb 0x9f25efc787002a 0x2c0a14be182da 0x2c36b4bfb802a)))) (q (q (q (w 0x30d63b280150022 0x311e3b381670e29 0x114a62bc301057d 0xc043f04c638fca) (w 0x31de2a8859698cf 0x220a15fc5a9057d 0x156c49c48838b4e 0x31f628b85b508ca)) (q (w 0xc342bb81671185 0x323e032876c9187 0x324e2d385a50e6d 0x19da64bc5770f35) (w 0x1cba64cc0bd0166 0x327e33786ad016a 0x326433680b50e2d 0x328618081e49933))) (q (q (w 0x187200cc0110031 0x1e1400880150016 0x2a4e00a8a929947 0x1e72652c0611941) (w 0x3292653c72502ce 0xf3421c4ca58352 0xdbc1bb87b49953 0x32b622183a49957)) (q (w 0x225a657c0bd04d1 0x225e0f381e3008e 0xc62658c3010579 0x146c2384cb38402) (w 0x1bc1a98cac8a37 0x32ce16b8cb2996b 0x21c265bc0cf1889 0x7fc4334cb980de)))))) (q (q (q (q (q (w 0x32f618380709977 0x1e0265fc31100e1 0x15e43be4cc18b72 0x3d46584cc38ae6) (w 0x1652663c6b5198b 0x1eaa664c46508c2 0x277a665c5e10bbe 0x33361998331067a)) (q (w 0x333e15182a51869 0x133c53784fb13d1 0x3346119853c93d3 0x334e31b84cb037d) (w 0x141a48cc1571231 0x1ad266ac5c30b02 0x6dc56a4cd780c2 0x79c023813a99b3))) (q (q (w 0x14645ff404783c6 0x337640b831a99b7 0x78c0f2801d02d5 0x337e0b686da803b) (w 0x762f485fb0039 0x20b2670c2d70631 0xf4c46c4ce38372 0x339e1808cdc99cb)) (q (w 0xc6a674c42d0b31 0x2be433b4ceb8602 0x33be38b830119db 0x2f42678c3010ba9) (w 0x1cbc2ed85a30602 0x15dc27e877697a3 0x22e25e8c71717a2 0x13dc3bd48b98a86)))) (q (q (q (w 0x33d62ed831a99e7 0x1a5224ac6310929 0x2ec2f14631982a 0x33b40958bd08177) (w 0xb7c2ed87170602 0xbdc36d45e38e5e 0x28843bc4bd185ea 0xc044ac8cdc9443)) (q (w 0x17842f187810e5e 0x33742d98ba299bb 0x178c3c082d70e8e 0x1dda66ec4f70ef6) (w 0x1f7440b84fd120a 0x16e42a185510efe 0x1dec2f085e30f02 0x33ca66eccdd09ee))) (q (q (w 0x3cc21d4cf78bc2 0x33ee2f0831e99f3 0x139c24f84270b35 0x13a436d4cfd854a) (w 0x33f63a3877519fa 0x1df411185a7198d 0x3052663c2dd0e2e 0xc04098869505ba)) (q (w 0x1df411185a70d6a 0x3056397871719ba 0x16e448fc1db123d 0x331c673855112b2) (w 0x30543c081310d2a 0x18c2673c72f0bc6 0xc0467385c10262 0x305410d86b50e5e))))) (q (q (q (q (w 0x16fc097805a8c63 0x2540ab82530232 0x90411d800f013e 0x16e0ee805a8477) (w 0x27c04a8119025e 0x14cc5f68b05001e 0x1a5411d85b90b76 0x305431882d705ba)) (q (w 0x4be2f187810e5e 0x86c1118cdd0ef9 0x99a0eec7170e5e 0xa1c1808cef0b86) (w 0x19dc38b86b51932 0x1df466188d68477 0x464099805a8483 0x2c14007809f012a))) (q (q (w 0x16e42dd853317da 0x1a5416b878119ba 0x774097823b05ba 0xa1c120872f0bc6) (w 0xc0409786771932 0x16e35a87170e5e 0x256140882b102d 0x16a097c5511745)) (q (w 0xc0444141dd824e 0x9062d487788477 0x77434a8ac319e5 0x16c09486530e5e) (w 0x4bc48f895880b7 0xc0402d8cec825f 0x77434a82dd0e2e 0x15442dc405b8e5e)))) (q (q (q (w 0x16e67b805a83bb 0x33c2299c2231961 0x8044be45e38b52 0x20ae27a877a8c63) (w 0x26742bb86310eee 0x1cbc37e87810e2e 0x33d2441c7c500b6 0x13cc3bd48d785be)) (q (w 0x4b4329491f8402 0x20aa66ec1ff182b 0x4ac33b482b8402 0x33742a68ce7850e) (w 0x16c37e87171106 0x9922a6c72f0f02 0x32643f548838602 0x2ee05c80ba99df))) (q (q (w 0x69c0b28161126d 0x247c18c41658342 0x69e678872e8343 0x20ac49bc3010631) (w 0x33de2288b5c99eb 0x19e03580670bcd 0x33c22f3c0a30471 0x6843bc4cff8bbe)) (q (w 0x1ad20d0c5df0602 0x1b643a28067025a 0x7fc5678653116e 0x8840d081a90632) (w 0xc0436c8773043a 0x59c4418cff0bbe 0x7fc099865280cf 0xc0415881a183c6))))))) (q (q (q (q (q (q (w 0x19c16e869502ce 0x33d2033c1670c76 0x205c03387770bbe 0x16c37e877f0fba) (w 0x251a0f1c72f0e2e 0x1dfc3ee881700ce 0x1cbc38b805b0dfa 0x68618081a0843b)) (q (w 0x17a42fb83c315d9 0x8743bc81a102c2 0x88c15885bb09a2 0x205c03386d90ee6) (w 0x16c37e877f0fba 0xb6416d82d70e2e 0x1cbc0f182dd0d2a 0x19c4a441a18a9a))) (q (q (w 0x134425e8bdc80cf 0x326435a421d8b76 0x19c0d4821c8443 0x205c0f182d70342) (w 0x16c37e87170e5e 0x19e3ee877f0a9a 0x1de20d0c167128d 0xc0416081a909e6)) (q (w 0x25a41ca891683c7 0x33045e8895919f2 0x1d1c3ba80f50d2a 0x33b210ec5510b5a) (w 0xc045a68653026a 0xb5c0ee42b18e2e 0x16d2158c2b105b3 0x154467482a319fa)))) (q (q (q (w 0x315c0b2826885b7 0x17843bd82db1932 0x1dcc3a282b10b86 0x87438b83010db2) (w 0x19da0b2c2d90d6a 0x25638b8287012a 0xb6404a81650579 0x59635a8301043a)) (q (w 0x19dc64c8aff0ba9 0x33ac16e86950262 0x1c5c11186b50602 0x3d40988694843b) (w 0x1c5c1118cee8563 0xaf415881e2857b 0x1ad410e85e10ef6 0x1a520f1c7170446))) (q (q (w 0xa1c33b8131198e 0x5943be8cc303c6 0x16c37e87170e5e 0x1a52033c0670a9a) (w 0xc5a0b2c2dd024e 0x59437e8cdd0602 0x1c5c397806719ce 0x115c244406780b6)) (q (w 0x170449b41e389f2 0x8762d48779123e 0x16c37e81a10e2d 0x1cbc03385a90ef2) (w 0x874159863a8343 0x1c5c3bf88170342 0x16c37e872f00ce 0x2d74260895880b7))))) (q (q (q (q (w 0x1df42d4877900b6 0x1cbc033854d0b4e 0x19e03088ca80b7 0x68614d829f0db5) (w 0x8762cb88b90a2d 0x84e10a82130db5 0x276a158c6310df9 0x1cba15ecbcb04a6)) (q (w 0x337c5ff42db900a 0x12f62b3877c8787 0x1662260c3011565 0x29342ae84a706f6) (w 0x18c62ae8adc8a9b 0x1ffa31dc4511471 0xf6c2a7488385ae 0x16e21edc5870b16))) (q (q (w 0x10bc2cd454f8aba 0x9da217c2a10932 0x1cba127c24f04aa 0x19da45bc78112fa) (w 0xb7414a86950262 0x177c1808805063e 0x178e2ef85e29173 0x2a1245cc91f1171)) (q (w 0x23842da48cb846a 0x245c0d08846926f 0x1d1c3ba84e709d2 0x123435389248eeb) (w 0x2ffa353c5df0ad2 0x6841e1494782da 0x13d455941a180b6 0x1cbc2ed85a30602)))) (q (q (q (w 0x176c2d184c08787 0x2c9c37e49498e5e 0x1cbc16f85db09fa 0xf0e1e1877b1292) (w 0x1f144be812d12b5 0x30524a4c78109ee 0x2a163e2897d0412 0xf0c4a4877b0e5e)) (q (w 0x27121e1c7810e5e 0xa0410e849f0576 0x7fc32983bb0636 0x1de40d4897d03f2) (w 0x13dc27a84f30dfa 0x176c2d1805b0602 0x1cbc3c083c305be 0xac627d82b0843b))) (q (q (w 0x16bc10283dd0929 0x26742b78acd1142 0x176c2d186d90ee6 0x1de4269857d05be) (w 0x1ddc3c0872f0562 0x19dc10086fd09fa 0x82432983c3026a 0x87610e877b116e)) (q (w 0x194c158c12d0f89 0x2a143bd42bb8412 0x1cbc3c0821d1292 0xf0e45c877e843b) (w 0x13ec1eec7d71441 0x1dfc2ef830109fa 0x13d427983dc892b 0x1dfc2ef872f0602)))))) (q (q (q (q (q (w 0x12541e186fc87bb 0x178e2f1872e8787 0x13442f18cd5063d 0x1de459382d70b76) (w 0x1bf41ee877b0786 0x8743978301092a 0x161a1e1c77f0bbe 0x19dc14a831b118a)) (q (w 0x8242468653026a 0x13f43bd87770fae 0x1dfc2ef830109ee 0x13d42d484c087bb) (w 0x80448f877b0ef2 0x177c1e183dd0dfa 0xf0e10e872f0efe 0x156c2258b1d1415))) (q (q (w 0x16d42d481a90efa 0x1bf43bb877912b2 0x13dc27a84f30eea 0xb6a1eec05b0e5e) (w 0x13b40d042db8bc2 0x16ec2ad855d148e 0xb6c16b82d90b72 0xf0c1ee877b09f6)) (q (w 0x130c50541a1843a 0x16e42dd855b092b 0x1dec16d82d705b2 0xb6610e83c307ba) (w 0x1bc0328c150d69 0xb643bc87610fc2 0x1cbc18081a10dfa 0x14442c684468343)))) (q (q (q (w 0x1d1c3ba8c7d0b6a 0x4be09781dc85b3 0x1de42d481a710e6 0x13f427d81330eee) (w 0x82410086530dfa 0x7e416c877b0bc2 0x1cbc3a383c30342 0x307a0d0c21d00b6)) (q (w 0x59440241a780ca 0x1cbc0d085c50f8a 0x13dc158895a82cb 0x87415d877a843b) (w 0xc6a0b2c1a102ca 0x15c43d741a18512 0x7fc45d421d8ad6 0xaee07f8c868563))) (q (q (w 0xb3c16a81cd05fd 0xb6e086814085b3 0x30221e1c1ff0ffd 0x181417543dd89a6) (w 0x16842cf87a285d7 0x178e1a987c08983 0x86c302c57913d5 0x1dd62d087268ee7)) (q (w 0x1f862bc85750e39 0x228632482870c7d 0x19b245bcc170d55 0x199245cc8ab157e) (w 0x23161f48c99016e 0x2f8248fc4970b35 0xc143354949853e 0x5740088bfa933b))))) (q (q (q (q (w 0x157415185989443 0x2ace15280f0950b 0xa244f540398072 0xa3c172814893d7) (w 0x804319831d0526 0x2b361448632957f 0x1db2576cab90599 0xb3257fc7690b4a)) (q (w 0x1e3c54947cd8f9a 0x69e0ff81a69527 0x2c7632f82890c91 0x131e02a84c71475) (w 0x1e1a51dc14104ed 0xc1430147878b4a 0x24c1f380ac964f 0x1a7417487ac8127))) (q (q (w 0x7140c382ea87cf 0xa042cd42eb848e 0x2f2e10d8cb0969b 0x9f259bc4e7166d) (w 0xf9a5e8c15f0502 0x26525eec31b0c66 0x1b5a5f0c01118d6 0x307a5fdc10d0216)) (q (w 0x5400c4c09833e 0xb5c0ef40198016 0x1eb42d1873883bf 0x305e2ad8598982b) (w 0x16ea51dc1451475 0x22b43d248839106 0x307e1318cb8915b 0x1db263ec307063e)))) (q (q (q (w 0xb743204c878ace 0x2b362ef8acc9983 0x1b024f5c56b13d5 0x29b411e4cc78b4a) (w 0x87425e877e99ab 0x12f605f8606843b 0x337622c817b028d 0x1662601c5771805)) (q (w 0x1e8266fc2a30aaa 0x178a673c7ad0b42 0x17dc56545e38af2 0x1c54144876e8bef) (w 0x2b4c1448c4e9597 0x206640c878095a7 0x1f843bb85770e2d 0xbdc17a8b7a99db))) (q (q (w 0x1ddc2b8879a85eb 0xc1418e487390e6 0x1b0c2b486ba99df 0x2c00a862a99eb) (w 0x64436940158022 0x1b4e24f8c768323 0xb3267cc4a10695 0x72c51045e58bca)) (q (w 0x1b042b986aa8397 0x15cc2b7871c99fb 0x33fc64b872299ff 0x2dec2d48bde992f) (w 0x1cec2d487a29a03 0x16943bc4d039926 0x16943d34d058efa 0x1cb42d487689a0f)))))))))) (q (q (q (q (q (w 0x1ce4482873c9a13 0x6a43d24d0b8e6a 0x16a43d24d0d8e7a 0x16a43564d0f8e7a) (w 0x97429d4d118d7a 0x34562d187369a27 0x345e2d485a10e7d 0x346638785a90e3d)) (q (w 0x346e39c81a90f41 0x347635e85a10d89 0x347e396806f0d59 0x1aaa690c5a70d81) (w 0x168c3784c039806 0x168c3d84d2396f6 0x167c39d4d258b4e 0x1cf2692cd250e7e))) (q (q (w 0x1dba693c70f0ada 0xe240a54d298ad6 0x15b43d54d2b865e 0x1e2c00a4d2d8e42) (w 0x34be1a98798802b 0x2ada663ccc70d79 0x195400c4ab78536 0x34a669487608033)) (q (w 0x34c63c085750f3d 0x34ce3bd856b0f55 0x1ea269ac24f17fd 0x345c68a4d3789ea) (w 0x34e603f88429a2b 0x34ee3d085a90e71 0x24f269ec353138d 0x341c3d84d3f804e)))) (q (q (q (w 0x34543d344c18982 0x16a43cb4d079a2e 0x1b2455d4d178e6a 0x2aee07f86a9059e) (w 0x9f420380311615 0x350e56b89de9a83 0x101a6a2c2031205 0x16408c4d47890e)) (q (w 0x1cd42b4873c80b3 0x352e24284589a93 0x353606980db028d 0x353e2b385690f35) (w 0x2226a8c56f0f5d 0x159c32f40438086 0x1e9a6aac65d1aa7 0x2c926abc73f0352))) (q (q (w 0x356643488fd0062 0xe5421d4d5b880a 0x353c6a8879c9abb 0x354625584889a9f) (w 0x1ea46afc5670f55 0x321e643876e9ac3 0x1ea46b1c56f0f31 0x1d9c2b7876c9acb)) (q (w 0x906120872e9acf 0x31b26b4c1a918ad 0x576008815d0016 0x158427683e11835) (w 0x1582636c5b90b76 0x257262ac8cf18aa 0x2ffa1fcc02f07f2 0x2d5a6b5c87713b6))))) (q (q (q (w 0x31d63d487a118ea 0x353a509c4211425 0x13d43404d6d89ea 0x35c62cf86f09adf) (w 0x1ad26b9c59f0f01 0x15d43bc4d758ae2 0x15d43bd4d778f2e 0x15d434a4d798f32)) (q (w 0x78427f4d7b8d32 0x28ec0bd8b449afb 0x36060838ca89aff 0x1ea6c1c5690f49) (w 0x1943b74d85809e 0x323c32e4d878cbe 0x24e12f8092991f 0x314a12fc5ad1a29))) (w 0x31c5904c5381b2 0x2e060628b809643 0xbd2462c2611189 0x2f585e6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1080962878159519856),(12,810742502202146832),(14,138851822311333313209921278889463568990242),(28,75263602025642968384438417),(33,515043206896254624415253381260),(35,737844302235963931822813184038),(44,6936754980772325261451),(45,117660227911766),(46,4219246330294658328979492876402824),(51,4169243409676597714961),(56,10603716638),(62,95668115996815),(63,1026919683100868776),(71,836883134074876732947563184198),(73,134700644655253),(74,9335146993666442838073),(93,117570471175457090184601610),(110,65289927304997658451706002),(119,133604085973038),(135,837756402579759239),(143,118209916428351),(146,968383331963191431),(151,76473745663655377219477660),(157,10994736881380184383498),(158,11289920815357093109778),(160,873790146729820294),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,14905419600110310195234),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(174,1026919682631073959),(178,14362820694),(180,10847144907794660253702),(181,10847144912192706764806),(190,574474002033400409435051335854),(191,1035927981531660455),(192,1035923583082487942),(193,55919534564749182701256838),(200,126455515504777),(208,576527276918145079),(211,43433863757841),(213,13282196222757367775272),(221,837765199746654346),(222,1053944579064430763),(223,1053937981860438154),(224,1053944578930204810),(229,1026919682966642856),(235,968375087236792467),(238,139104933011644),(239,8707655931444491026493),(241,1089998668676251814),(258,15089945614031377539106),(262,1040432681274720431),(265,8892294512816187121750),(270,136355683942519),(272,7896026205551489368087),(275,1522279351851835410),(284,837769598330101906),(285,517946946456313882),(286,1089971177462849682),(287,1089973376486105234),(288,1053959973032124502),(295,103916131229862),(299,72544183298063618205401254),(303,128655343722619),(331,2434136757675242939008448914014232),(340,136351858475160),(341,52230560800785),(344,4722911452513108877329),(349,8412557571358597644445),(350,5111783787408652626005323712716967),(351,3947882487940049616922),(364,9298001285247925452954),(365,7158178965549248299142),(373,2515266397298923036788905084207132),(378,1139514620849135674),(381,138551150198940),(382,9150422813659485626426),(388,9335174030106943537182),(389,4501275802401184669725),(411,14499591248083033849922),(426,12027736550504451858438),(431,69823878640316744065187990),(432,126457260597382),(434,1040449725516931207),(442,1026940025743884441),(449,1486246156249423882),(453,128656552321162),(462,1121529914053157077),(468,563012082808250445),(471,4280162597888548659282),(481,576493740806627345),(490,1089988771796639890),(493,7545373322689643506665528953864244),(494,563012083009585169),(499,1135039057962598461),(502,562984041972998169),(508,14564253847),(521,9187505488733838868674),(522,8412692696941886718105),(531,9187505488733100589209),(535,1121523314298642585),(544,316948316615754797159429693465),(550,194621209395299),(551,100616656593031),(553,95663820357678),(554,16242229475),(555,16242262243),(556,15705358563),(569,544997684231585830),(570,139104932954293),(573,8597223194669492920498),(583,626472622208523650349258932396),(584,968375087236694151),(585,2271889873848535090615370251567138),(586,1090001417723887828),(593,1117024664621465800),(594,1117024664621465768),(595,1080992019110232232),(596,1117020816129196200),(597,131957033476281),(606,55314186107630342338822174),(608,138554707361915),(611,15906463915),(620,1139547061408637133),(621,2515288693821595256373964144181282),(623,9187577560622870315190),(631,1080994218401956012),(632,1135039063399170237),(650,1135041812513890484),(653,37178822911735627877507110),(662,9039454100151123722290),(665,4501523500931586908186),(671,1139544311555858619),(676,9150548947442387714200),(678,626472924366146514227314466984),(679,139104932561077),(687,76473708765689468830515373),(688,1117027414004367540),(689,9298262528113656627335),(690,1135043461982617780),(701,123314861355260900778098742),(706,711625371812421662),(713,76171477315281164491440278),(725,15053101678128404447290),(728,1067423488015138896),(753,3800470679781707800623),(754,465521978325794411181817249814),(755,950361788171845811),(756,14315123789751604543522),(757,15089887040847405711394),(758,3318029),(759,14499591230488700059682),(760,14794739135668052885538),(761,14094573773),(762,14757953772949051621434),(763,13097638680887109738530),(764,12215107647),(765,3186983),(767,3186987),(769,783706608773414958),(770,391843957598208031),(771,711649014735487006),(772,14315123807345938333762),(773,3219829),(774,14942313105852063088706),(775,15052993570294320398402),(776,3318087),(777,3187019),(778,1040450275608092807),(779,3187027),(782,1035908187906162790),(783,3285347),(784,1089951383434608754),(785,222109000089699),(787,2434149150677748454006948261855266),(788,1094478076094898346),(789,1080944184179867760),(790,1116972981198831736),(792,139104932503731),(793,576522878871601199),(794,1053922586415644778),(795,1859759),(796,136355885244595),(797,9335147005214604058805),(798,9335137994166119309506),(802,122408203798455938494070850),(807,4464643538428000198681),(820,684627416971264024),(837,918844286824349742),(851,4464634545524142039101),(852,14094393501),(867,6752292044734167334958),(868,139102516641946),(870,819735405792378934),(872,837749804301860922),(873,9335174031211085889705),(875,80273610948686),(877,963869287847886934),(879,968376736504078478),(880,100065357193279),(882,544997683694346257),(884,563016478035779609),(886,139104597450957),(888,1135006073687965820),(890,842270998262898835),(895,9335174029561080512725),(932,8855274911783164182555),(953,806192165813674015),(954,1135007169910759478),(963,128658229387379),(986,133605160050886),(987,95667176218673),(988,1116971880479072305),(989,9298280542513306992820),(990,2287612463763440263185),(991,576494840922365969),(992,4353895526037841174575),(993,576522878871601169),(994,14362591327),(995,12215238719),(996,576527276918046745),(997,69519986937908557633470598),(998,8633923006042299809964),(999,100617260548153),(1000,1080949679992578107),(1001,8412683683694915035271),(1002,1974499),(1003,136354878636151),(1004,842273746773524627),(1005,136351656632407),(1006,136353804632183),(1007,136354878374007),(1008,126456051982423),(1009,56221470790645475765895182),(1010,12483674175),(1011,8965991420966902775942),(1012,968374535870169230),(1013,4353683833214512390166),(1014,1135043461982617785),(1015,508940845907787814),(1016,109962371203209),(1017,118211527385238),(1018,139103992914077),(1019,837771247731761298),(1020,68725852561464),(1021,1121523864993988761),(1022,1139547611231568050),(1023,70372771102751),(1024,963850593868234838),(1025,68723436544017),(1026,70372771192880),(1027,1134987379708313724),(1028,136905506873549),(1029,878304192523108507),(1030,195),(1031,2072805),(1032,1135043459901522039),(1033,136351656632398),(1034,963870386419589150),(1035,1117010367546572857),(1036,1135024766056366199),(1037,1040432131183337622),(1038,1121530462063755417),(1039,1121496924475826326),(1040,16980418748),(1041,1117010367815278650),(1042,1117010365936230430),(1043,1116992773750186014),(1044,1139547611231617208),(1045,1040449167438520367),(1046,103366643761291),(1047,133606032556210),(1048,16309330098),(1049,846779546229497995),(1050,102815008735374),(1051,118761685434515),(1052,716150965162065966),(1053,7932924192900087103622),(1054,788217356300238987),(1055,842269348257251467),(1056,14430003350),(1057,1139547611231699122),(1058,136350046101534),(1059,9335174030109896622264),(1060,136353804197974),(1061,1139547611231748312),(1062,623997044361353740367232049351),(1063,1121523863249158325),(1064,529886093737845497657051758606),(1065,95668115595310),(1066,9297983270298317709342),(1067,138548934582331),(1068,1094477526137757862),(1069,1035930179346415677),(1070,1089973374874959933),(1071,1139547061408899277),(1072,1135035759427665981),(1073,11678236735),(1074,136350046027871),(1075,70372502667295),(1076,1035943925054292115),(1077,8929278060856559296542),(1078,116560246309013),(1079,16309330130),(1080,216198623187427342),(1081,133056343752823),(1082,8486340030308973068315),(1083,16711983288),(1084,842274297670262931),(1085,842274297670213779),(1086,38690238458686994794610744),(1087,68723637944349),(1088,38690090871222504845148185),(1089,1139540456687140895),(1090,37783396483988588099002448),(1091,846779546565034131),(1092,833263249520951440),(1093,8412683687543608770754),(1094,10335936651),(1095,4722875449006535073809),(1096,102816753819802),(1097,3948031106177191690254),(1098,42041744289247810449149895093815206023),(1099,1115127104774152607910333941118177508008804358),(1100,4612217506962810355762),(1101,752166015869927494),(1102,1121521114201645228),(1103,1117021357562339383),(1104,819738704729284624),(1105,4353710854811471257622),(1106,103912439267384),(1107,6899884008972030033976),(1108,97315369500728),(1109,136349642858551),(1110,9150639005139001606187),(1111,972895730502123655),(1112,14094393503),(1113,38690090871222504912248857),(1114,34760565345026766501437466),(1115,819741997224288271),(1116,136351656902713),(1117,576527276918104112),(1118,101167351849095),(1119,576494841123766301),(1120,52230762201117),(1121,4243215040154167599151),(1122,711652309847171095),(1123,139104597450987),(1124,1067423488014942256),(1125,133605830877331),(1126,118211057508499),(1127,1117027414004408500),(1128,3800308532600855977998),(1129,4353683833214512390169),(1130,36574359754197344811474969),(1131,68723637968952),(1132,14094393491),(1133,16980476085),(1134,9335169527061367521492),(1135,136903225057464),(1136,1103514963975757970),(1137,16980082797),(1138,6604465837232668205094),(1139,103912439267376),(1140,6899847980175011070000),(1141,102816283967647),(1142,1597594),(1143,9039481123398356762680),(1144,8633918497494601515146),(1145,62128782770193),(1146,131953073455153),(1147,131951059410991),(1148,4464621029226829250616),(1149,9039481123398356893752),(1150,8929061901822569136274),(1151,76169226528751006384357530),(1152,133605092835482),(1153,563012083009585200),(1154,38690090871222506590363704),(1155,118211594215559),(1156,100615985455246),(1157,118211594494102),(1158,32342270911882144547913745),(1159,1103501219409182857),(1160,1026940026482163906),(1161,851282596235452572),(1162,8412688193342796292246),(1163,1121521666105114818),(1164,136351858401432),(1165,14429667475),(1166,76171514204269013838266580),(1167,1121528813870317752),(1168,14094131339),(1169,136903694032953),(1170,4722911480554212614192),(1171,833265998635532440),(1172,75264635363109006095352008),(1173,64986662598223848923070599),(1174,13557293207),(1175,563012083009781840),(1176,8486326530506415587462),(1177,601702334265841999153923293240),(1178,9039454100151123853394),(1179,9335142502163591880850),(1180,1085492868750647490),(1181,9298280542513307254996),(1182,1094477526070509718),(1183,38690090848697359345778705),(1184,15369683039),(1185,963850593868234847),(1186,1094477526070542490),(1187,73146875104243433854066857),(1188,1121496924274630806),(1189,4722875449006467973137),(1190,1139547061408858329),(1191,1053958323832209555),(1192,14362894431),(1193,117657408626704),(1194,117659421892654),(1195,131955757547615),(1196,139104933011692),(1197,963865987433357361),(1198,119311374540934),(1199,133605160050838),(1200,15772262554),(1201,70372703993885),(1202,8254881848),(1203,1121530462063894697),(1204,136905573990569),(1205,6715263390866586460175),(1206,553991138517336086),(1207,6973675491067398676618),(1208,1094498968359362743),(1209,828762948898119827),(1210,563016481593081918),(1211,360331405596811281),(1212,136903627784342),(1213,128656954982594),(1214,8389091376),(1215,66524614721592),(1216,131955892592797),(1217,103366643826847),(1218,549504033309311038),(1219,563012083009732682),(1220,134702725243050),(1221,8412683687543608795336),(1222,9187564044322335940742),(1223,1099011914909311159),(1224,950360688727310483),(1225,8966176068551893532811),(1226,1139513522210095258),(1227,3800425643785434161174),(1228,824251651682672790),(1229,563014832325640254),(1230,95667712679960),(1231,100067236364351),(1232,544997684231815238),(1233,20106601897586841678289148997976522786),(1234,9187577559523492823249),(1235,1121523865061089449),(1236,4722915973707069898807),(1237,1139481082321158200),(1238,1139547061408858324),(1239,1121530463808970968),(1240,118761685926023),(1241,1121523865061335251),(1242,4612194984014522081328),(1243,76168746805287355414937646),(1244,8486475169637500256450),(1245,109413756493959),(1246,13758578827),(1247,1121523315305275561),(1248,75264635363109006095343816),(1249,16711868624),(1250,8486331036855090659496),(1251,4353827965996116467737),(1252,1139543212648210643),(1253,15906521293),(1254,8006463455270622003256),(1255,66524614721561),(1256,133605831123122),(1257,15906570445),(1258,15772303565),(1259,9150548947442387714207),(1260,1080992019110232231),(1261,5111783787408652626005323712725159),(1262,117109666349102),(1263,9298276039463033012434),(1264,576527276918145049),(1265,544999334170386520),(1266,9187514494833246404802),(1267,508950193568473105),(1268,626468995172747323093038760091),(1269,544983387359035423),(1270,73146911988722732079726738),(1271,75264635254961033997729862),(1272,896316943107276935),(1273,73450582312183786861117594),(1274,1040450275608289415),(1275,70372435558425),(1276,139104932954325),(1277,40213771799213395639936278293376049298),(1278,76469281002108596949336120),(1279,1139540456217493560),(1280,1139544862251368652),(1281,116009685147786),(1282,128656551919754),(1283,9298280542513911234761),(1284,4612231017211802476632),(1285,133055269994698),(1286,8486475169637701583042),(1287,101713416011824),(1288,1053937981860438159),(1289,9187518998431128805529),(1290,810743601982406702),(1291,1139540456687255608),(1292,1094475876803010707),(1293,100615380738099),(1294,9187564034979104710865),(1295,16308740243),(1296,1026919682631098536),(1297,1139544854733766712),(1298,828762948696940713),(1299,101713214685213),(1300,626472924366164552816489201858),(1301,680011),(1302,963870387493060671),(1303,972895731106177177),(1304,14942785992609566883906),(1305,1139544311555875029),(1306,972895730301067417),(1307,1139544311555596466),(1308,1139544311555612853),(1309,7158165463545855164550),(1310,1139547611231781052),(1311,1040449725516685447),(1312,851282595832750218),(1313,15771844747),(1314,15772115083),(1315,1089999767047143628),(1316,76473192009122789901680778),(1317,9335146992017578877082),(1318,1139547610493149365),(1319,101713416011836),(1320,103366643826845),(1321,1135043461982617789),(1322,1040450275608019079),(1323,1089975025887764626),(1324,73146911988722182323912850),(1325,8929066404872709161106),(1326,68916704772860842610278535),(1327,1139540460647637147),(1328,1139544311555645621),(1329,616564265785070719723181252782),(1330,133056679297229),(1331,73148646126798443791212718),(1332,139104060137645),(1333,139103993028781),(1334,139104932552885),(1335,1139539913509281979),(1336,8929070911221921120426),(1337,1090000867967975594),(1338,1139543762403958971),(1339,76171514204266814009647305),(1340,7932924197298804809872),(1341,136903627743435),(1342,5111783787408652626005325860470984),(1343,846779546028163211),(1344,139101979771053),(1345,8966176069101918019757),(1346,1139547609419391129),(1347,1085495067303846033),(1348,16980541613),(1349,76473745663674070997852354),(1350,1094478076094898330),(1351,1139544862318100653),(1352,73450729886136926427529384),(1353,1089970077414260850),(1354,76473745632148872733720770),(1355,133605092581515),(1356,626472622208501129054197973186),(1357,9335169523761154588851),(1358,69520023853914703256535174),(1359,1094503914618151051),(1360,1094493471136735379),(1361,1121529913046376658),(1362,1094493471136465043),(1363,115461406023859),(1364,14295449747),(1365,139101979893948),(1366,1121523315305160857),(1367,4538295406734017486879),(1368,9187523509178924023992),(1369,75263602025642968384438408),(1370,1067423488015138864),(1371,1139547609419407541),(1372,770149624362426382),(1373,9335142490067218948253),(1374,118210788794518),(1375,8194410429099507366522305340784669),(1376,1058448728716075162),(1377,576522878670053393),(1378,1058448728715903115),(1379,576522878871633937),(1380,576522878871633967),(1381,136351656296505),(1382,544997681479999535),(1383,14905419600110645796898),(1384,102816485294234),(1385,9150404814659709632569),(1386,139100771664029),(1387,133605831155925),(1388,129204830912566),(1389,8929066404873044705419),(1390,139104596959411),(1391,1654931),(1392,1094478076094660755),(1393,626472622208523650349258932401),(1394,16979992749),(1395,73450582312183234219262006),(1396,1121529913046163637),(1397,103366643761299),(1398,56826413405845960337514510),(1399,752135225852944398),(1400,1103514961828012178),(1401,4722911480551125147673),(1402,9298262511619103187123),(1403,4501487493026295537711),(1404,576494841190866969),(1405,427874403884441625),(1406,1135011021960085660),(1407,133056611442766),(1408,6899906535768877908119),(1409,873796744135131270),(1410,8966135548799832473746),(1411,4353949574183386660902),(1412,1035946125889290383),(1413,1035946125889290374),(1414,1035946121862733958),(1415,133605831139506),(1416,133605831139509),(1417,8966135551548611543186),(1418,62126098341913),(1419,68727060520977),(1420,1040432681274695830),(1421,52230493700121),(1422,1116992772810154000),(1423,6375833648),(1424,968361341193633816),(1425,69823878766432928203858114),(1426,599232499111764944048062873734),(1427,783706608773414975),(1428,11031603344631304355874),(1429,576522878401765401),(1430,128107534688406),(1431,15705333959),(1432,9187577545776375971992),(1433,599232499111764944048062873743),(1434,62125561430030),(1435,9335174030111037661389),(1436,544983389170819097),(1437,116009148244110),(1438,13557293213),(1439,824246153117778006),(1440,963870386017198219),(1441,52230829334576),(1442,7158165463547197513866),(1443,563016478036000797),(1444,576494841190801425),(1445,4722645738485289558033),(1446,136904768684089),(1447,563002183914856473),(1448,544969643732172829),(1449,66526829215769),(1450,9187523502576752902192),(1451,36876591452328371157786674),(1452,9335174031210079281335),(1453,139104597401805),(1454,9335174031210683580598),(1455,62129386938385),(1456,508950193300037649),(1457,6862900443333498814522),(1458,711647911263723535),(1459,86871082655759),(1460,95668115324974),(1461,136903761576031),(1462,3800452665383265624078),(1463,4722875446807444717585),(1464,138554572284028),(1465,103366643761311),(1466,134156727894231),(1467,72544035183606498027192334),(1468,396364601467789343),(1469,837768498281513018),(1470,810742502202261534),(1471,9187455916698049331334),(1472,824246153117777944),(1473,12416393279),(1474,4722875446807444709393),(1475,824256600088977543),(1476,810742502202212376),(1477,4353895526038982221862),(1478,8486321992267675230262),(1479,102816753819818),(1480,76473487157030168680571050),(1481,1067481768238899372),(1482,10336002195),(1483,788217356300238983),(1484,7785368268453352464527),(1485,833262149740863630),(1486,126456051843135),(1487,819754099772031039),(1488,968374535870177414),(1489,1099011912761753775),(1490,9150634525731381903510),(1491,968389380350853254),(1492,8966153565944704819334),(1493,563012083009576977),(1494,75264598406562216347639958),(1495,968370137823658119),(1496,950362337122140307),(1497,100065222320144),(1498,968376735967305887),(1499,128655075131455),(1500,7932924197847889428614),(1501,968374537145409671),(1502,810743601982406719),(1503,8744783630964809621698),(1504,968376735967207559),(1505,127004197077022),(1506,6494042137350181625991),(1507,788223404620783751),(1508,1026937277300359313),(1509,806211407535628314),(1510,15771869323),(1511,544997684567400495),(1512,100615380738087),(1513,7490215850328657715346),(1514,74962293209714411527602344),(1515,1139547610761617589),(1516,1085492869019107522),(1517,1135009371282956318),(1518,76171181775508933366448175),(1519,1053941280395296874),(1520,626466575550026989830371754123),(1521,139104596992181),(1522,139104932536501),(1523,139104932790453),(1524,9150404799260976144438),(1525,1089987120784113843),(1526,134704335896755),(1527,76473745654671820283650242),(1528,131955691233424),(1529,131955892592784),(1530,873790147602374790),(1531,1103483076057931942),(1532,6752183951195412414550),(1533,102814740168782),(1534,8597218685024632193218),(1535,8929061902373466046630),(1536,1769553),(1537,1058445978594369566),(1538,64986662710816038026526806),(1539,576522881958805521),(1540,94011465785358),(1541,1121514518809747640),(1542,35667554911710304667295782),(1543,58639839069350577686372486),(1544,117659958689855),(1545,9334899248403306905648),(1546,1135039059975954544),(1547,1139547609419653304),(1548,9335115453075754942620),(1549,15705194700),(1550,115462412714159),(1551,35968457975834282608156703),(1552,4353895520541424107599),(1553,4353895520541424082966),(1554,7583760431),(1555,1080994218401956011),(1556,9298276039463032750258),(1557,73146875099735434166681735),(1558,100067303096374),(1559,16174759999),(1560,606663766124940578133015445646),(1561,1135033558256771143),(1562,98967590600782),(1563,75264635363083714307678375),(1564,1094498966211616915),(1565,1466515),(1566,72542006253456163523870832),(1567,9298276032309361516649),(1568,1099011915244781735),(1569,1121530463808970936),(1570,58639691477383589835980938),(1571,1035927975088218151),(1572,9150675058121249792105),(1573,9150639029324163661929),(1574,9335151481872773906588),(1575,1116991675178483832),(1576,7195054434899507363926),(1577,968374537145278527),(1578,9150688575523980214422),(1579,549472143847800858),(1580,846779546229465235),(1581,968375087236792473),(1582,76171477315281164759933111),(1583,5111781311830583955540573393682601),(1584,36573806464478319221088278),(1585,102266259095598),(1586,73450729886136926427553966),(1587,481917598943272974),(1588,124806650757288),(1589,8412557571359201657000),(1590,76473708765685620539818157),(1591,1135041812513841332),(1592,1089950282312196177),(1593,36876591447820373215297586),(1594,41875590804630879219693059810687508530),(1595,1139547611231748280),(1596,15705333935),(1597,9150548930945954291766),(1598,38690016908572286817525791),(1599,133605160050823),(1600,13557522589),(1601,133605831139445),(1602,102816283967627),(1603,136355683164238),(1604,1094477526137757831),(1605,68915671629080378624761991),(1606,102815746203699),(1607,1089950282311655439),(1608,391232578466561740325857394718),(1609,128655343706227),(1610,76168156315814517358854174),(1611,133056343490679),(1612,963870386016215063),(1613,1094498966681591986),(1614,1139547059328090291),(1615,7896044219949998620695),(1616,265738769448386574),(1617,1035926881885814886),(1618,3947868970543292342289),(1619,9150620988537844391975),(1620,16309215386),(1621,133605092892873),(1622,355825057190371342),(1623,35666521691354353029660703),(1624,549472143847866394),(1625,6973445782741082112047),(1626,3800421135787424604191),(1627,58639691477383589836021898),(1628,355810761995763743),(1629,576491541783371793),(1630,1294399),(1631,10603716655),(1632,702640710801121296),(1633,133055269232695),(1634,4501275802401721540637),(1635,1089999763288317982),(1636,16711983320),(1637,16644964481),(1638,138555110088899),(1639,1121498023584800846),(1640,1099011913835569335),(1641,124806113878154),(1642,76473745659147929033007250),(1643,7895918079570966880271),(1644,1139539910891790493),(1645,6863017558368784269427),(1646,8634098644228005576842),(1647,1121529912375025817),(1648,851250702478409776),(1649,129205234262155),(1650,16308986003),(1651,1135039063197180016),(1652,136905573728409),(1653,70372771192888),(1654,126458199982199),(1655,70372771102767),(1656,576527830432333883),(1657,117659489140822),(1658,1117019162029252638),(1659,9335174031210683621558),(1660,75264229480686291741327529),(1661,62126568177712),(1662,1089971175985963038),(1663,126456051982451),(1664,8633913994994351669371),(1665,133056611958907),(1666,1089999767046414422),(1667,138554170097787),(1668,128655343706190),(1669,5030631862444568640833098671931448),(1670,9150639005135377129515),(1671,1117021362931589240),(1672,1053944577990287390),(1673,1094498966950027442),(1675,1053968769125146726),(1676,1053944579600900150),(1677,8855491099955487432747),(1678,1135035759562022942),(1679,837756396002205711),(1680,1089957979497127966),(1681,9297996781647895527547),(1682,138554706968699),(1683,1116994974384054330),(1684,136353804116046),(1685,1058457524204880006),(1686,1117024661198004336),(1687,8855473044873370263623),(1688,1135033564296872055),(1689,1117024663345487984),(1690,8929075414271926919334),(1691,133056410042480),(1692,626472924476817994559859818664),(1693,1080992565912625264),(1694,35667112104275346087731225),(1695,8965959893569615552647),(1696,8486470663287348846742),(1697,9298276039463033053394),(1698,4612194984014521950225),(1699,8523418197380820164758),(1700,1117019163908300858),(1701,15705333927),(1702,1022435325195247754),(1703,136355684073591),(1704,72544072590572630381633702),(1705,1116971880411979792),(1706,1117025758159495184),(1707,9298212957725321977899),(1708,599232500034174211926862971030),(1709,4908912641791702827025147188592790),(1710,15906480282),(1711,1117024656970113136),(1712,1117025764601946224),(1713,1080990362393010288),(1714,1090003066655006832),(1715,133056342974542),(1716,4501487472134567878682),(1717,5111783787408652625982233968566452),(1718,136355684163703),(1719,127003794472984),(1720,9297969755651815989363),(1721,1135024762096869462),(1722,963857189662777374),(1723,1053968771004162154),(1724,1080990368768385136),(1725,1035945572509343772),(1726,131957100691503),(1727,69822624248208381566926986),(1728,133605092483211),(1729,1117021358435156071),(1730,914326391532675206),(1731,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574600,get4 s2574600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3142160c3010581 0xfa46024c518026 0xafe18082be980b 0x31625b6c43f16d9) (w 0x15e46574c598136 0x22062b58880995f 0x2be24f9c22913e5 0x17843194d158606)) (q (w 0x24962ee89249b13 0x29da6c5c3050f7d 0x116c3134a778686 0x157e0ab855e8c4f) (w 0xac25f9c3df17e5 0xc3446842b1860a 0x2b361868acc9b1b 0xc62509c2a11425))) (q (q (w 0xc0c45d4d8f860a 0xc3618681e89177 0x2aea6c8c4430ba9 0x21dc4ed4abb85e6) (w 0x317e0a98c5e93b7 0x31d215ec8770579 0x178455f4c758ad2 0x314600b8c50957f)) (q (w 0x2802657c30f195d 0xddc53b4d938aae 0xac62ef82b086ef 0x364245dc5df1175) (w 0x13844f44a778622 0x31d66738c7493d3 0x50a55fc305157d 0x1e626c8c0d5019e)))) (q (q (q (w 0x281263ac7ab18ea 0x281621c83d5068a 0x319a6cac1d11441 0x2fac6a04d978406) (w 0x30cc4e34beb84f2 0x1aea6ccc6c50d0e 0xd4c39645858b0a 0x168432c4d9b8e6a)) (q (w 0x19742d3864a9b3b 0x1a0c2d3866e9b3f 0x19fc2d4866e9b43 0x36961a98b609b47) (w 0x14e26d3c3bf0881 0xbf43974da98662 0x24fe49f87608e5f 0x19fa6d5c3ad16d9))) (q (q (w 0x5126d6c779081e 0x15143434daf8462 0x36666cc87809b63 0x1ea46d9c59f0f59) (w 0x36de2cf87b29b6b 0x31140bb80771809 0x314c08f823104fa 0x36e61f48c5101b2)) (q (w 0x22662a2844b1131 0xf344ea89111371 0x251e0a989469b77 0x16ea6dec3cd0869) (w 0x1f8c35e4dbf9396 0x289651289c48fc7 0x2a4a690cd210d59 0x1cd26e0cb7b0b4e))))) (q (q (q (q (w 0x169c39c4dc38b4e 0x1cf26e3c7a91b8b 0x372e3d78dc98b4e 0x1cbc68785a91b59) (w 0x373e0328c669b9b 0x20da6e8c23103ad 0xa54612483781a6 0x3756083843a9ba7)) (q (w 0x30a442c81f11311 0x8cc31b8ba318ba 0x27cc6144dd7999a 0x264e119899308b2) (w 0x27ce11987cb1279 0x1c1a6ecc38909fd 0x28244034707860a 0x28ea504c6210c3a))) (q (q (w 0x3336666814718ba 0x376e13f80a311f9 0x1f2e11887cb0fb1 0xb546eec0550875) (w 0xb441788be09bbf 0x378e0da8c849bc3 0x8cc6ef4de58466 0x37840d88be09bbf)) (q (w 0x302660482d497c3 0xb4416782310285 0x1e1e3c3878e9bc3 0x18aa25ec0c50979) (w 0x37a60868de78216 0xb060d4821b0581 0x160618f85810a15 0x1cb26f5c3c70a79)))) (q (q (q (w 0x1fcc1b04ded8b4e 0x2d461408b509bdf 0x1fa26f8c9451a9d 0x2f2c5874df380ee) (w 0x404082862c9797 0x8d443485409beb 0x37e614a88809bef 0x23b45b98ddd1bc1)) (q (w 0x29fe53f8de09bf7 0x23b46f08ddd05a1 0x37f60a28a489bc3 0x2c924c8c0a31321) (w 0x94c56e4dff90d2 0x264e4c98ccc95bb 0x8cc2798ddf1491 0x19fc2d286829c03))) (q (q (w 0x1e6c2d287969c07 0x264e67289929c0b 0x366e61985a31b35 0x30e2703c25505f1) (w 0x168c3b84c39813e 0x2f6c68f806f1c13 0x382e1ef834a97b7 0x32b24c9ce011325)) (q (w 0x286c6584e018702 0x10644fa4a1b8636 0x383e08487c49c1b 0x10fc34988c10e59) (w 0x3dc1408e1182ca 0x383470787c51afe 0x38360068009000e 0x2d0c16b81dd10ad)))))) (q (q (q (q (q (w 0x31365448c4c9c27 0x1a4c3968b4b0ca1 0x17140b2843f025a 0x25543e280f70ba6) (w 0x10fc709872c9697 0x13dc4ab81650412 0x2d2c4a9817711fa 0x1f1406a80f7025a)) (q (w 0x16ea5a5ce0f0012 0x2f641a58a7d13a6 0x384e00488fc9c1f 0x383c70982c504fd) (w 0xf1401883591992 0x10642008c7f080a 0x38340068b4b01b6 0x25546c589529697))) (q (q (w 0x48c45e80790502 0x2d2c2e280d5025a 0x29ec21d4e0d8f8a 0x33241e283590696) (w 0x36c20c8401080a 0x2d2e5a5800d1c1a 0x2d4c706c12b0ce9 0x384e21f89570412)) (q (w 0x384c27b895b163d 0x1dbc349872d05ba 0x254c5a58165087e 0x1a4a58fc0f7025a) (w 0x48c09388bd16a2 0x10fc3b7872d163e 0x3545a585d302ca 0x2d465f983d4963f)))) (q (q (q (w 0xa044aacd8b12a9 0x42409188bd00f2 0x254c06a85c5163e 0x215c5a14b1f825a) (w 0x17144b186a09687 0x38562698bce9c27 0x1f1270bcc5d1911 0x246417c4b1f963e)) (q (w 0x16ec08a810f168a 0x24442b284391396 0x21bc483841b0822 0x31fc5888b7512e2) (w 0x2d2c0068007079a 0x2f241de4907963e 0x101422383c506b2 0x386600689111836))) (q (q (w 0x45464e8bbb09fd 0x272c1ca843b021e 0x203c70c8345135a 0x241c58f80db1696) (w 0x110c3b24e1988b2 0xf1452e4e1b8d72 0x3448889b1080a 0x1afc6e9866494bb)) (q (w 0x1dac70a87709c3b 0x385670e84430ed2 0x387e35d84430ecd 0x26c270ac41b1c29) (w 0x219406d8e151ab6 0x30ac4298e1f1696 0x2c7c06d80091c32 0x32726adc459120e))))) (q (q (q (q (w 0x10ec27f8bbb058a 0xd144d689cb072a 0x36c5a5880f14ba 0x356c22c8907163e) (w 0xa0447c8c74993b 0x5dc5dd827d0436 0x219406d840909fe 0x1daa70ace1f1696)) (q (w 0x7da70cc6bf0886 0x245421d82c91152 0x9fc13e828109fe 0x385420280310056) (w 0x327470d8a5d068a 0x36c2e985c51ab6 0x327622c8907163e 0x5dc03c86df11f9))) (q (q (w 0x13fc36fc0db0012 0x11644838b1f193a 0xe544548516993b 0x22a61d885d30b8a) (w 0xaac32c88930c95 0x10ec087813316ce 0x110c33a48939152 0xa5444948a98cca)) (q (w 0x2f6420d88a910ca 0x3470d8a5d068a 0x5c45d2815f193a 0x2422c890711fa) (w 0x214c58f8b4b01b6 0x1b145a386889127 0x1db444c87709ab7 0x3fc6ad84430ed2)))) (q (q (q (w 0x65428b83950876 0x86c11482ad0332 0x173c2e9827f04fa 0x22a414a885f0762) (w 0x3fc08c4d5b90ca 0x145c09b81d303aa 0x8a42758a870156 0x36c00482791916)) (q (w 0x6fc5c741d5868a 0x2e940ea8919055a 0x1c4498d5b02e2 0x387c22c89071696) (w 0x345ec841b0762 0x2c7c06d8a5d068a 0x2faa0eacc9d1c36 0x226434344eb855a))) (q (q (w 0x224e2e786830cfe 0x226639d88c10d3d 0x2a1e39f88c10d45 0x173c2e2889910fa) (w 0xa54449867c9133 0x7fc70948939132 0x2e3e32f873d0e16 0x1e9c3b8890d0cc1)) (q (w 0xba4347490d8e7e 0x174c486897f05be 0x86c13c8281136e 0x297442f8b8f1126) (w 0x3dc20484eb02b6 0xc43f4812b080a 0x23f4599815f02e2 0x36c5a580090ba6))))))) (q (q (q (q (q (q (w 0x7540968459120e 0x13ae58f8c9d09ee 0x6641c583950a2d 0x224422282ad0876) (w 0x22f420289191112 0x42409181250256 0x13dc0ea812d09d6 0x36c5a58007193a)) (q (w 0x12ac13e41d5963e 0xf3422b848909ea 0x5ec1b289f506ba 0x75658f80db03aa) (w 0xf344ea886f14b9 0x2d9c47b81e68957 0x23f4099885302be 0x386c52e8961021e))) (q (q (w 0x75425580090ba6 0x2972275cb1f01b6 0x139453948899c36 0x36c13c8c8b0592) (w 0x27344e944e5868e 0x9f4164828114e6 0x224e2e785c504fe 0x139420282811399)) (q (w 0x219424688930062 0x25841c28e1f1c32 0x173c2e284eb1112 0x36c0ea84ab1696) (w 0x13960ea84fb163e 0x1d94275c48d16bd 0x1e443c2878b0caa 0x1e16272812d1696)))) (q (q (q (w 0x1cf433782951131 0x2af420284091686 0x2a6408480f71ab2 0xcfc1a2896113aa) (w 0x1b7c47a878514ba 0x2d2c00684e5025a 0x2c7c06d81d50956 0x75427c81d509e6)) (q (w 0x756074844681ef 0x1b5a255c80d0289 0x139607b8b3f087e 0x10fc34989630e59) (w 0x82409385c502ca 0x1f1436fc12d12a6 0x6d416a478592ae 0x41c27f87851113))) (q (q (w 0x1f1422c88cb09ca 0x224c11987849127 0x250c083883c8f0b 0x232c3e2878509fe) (w 0x37523c2c0f708b2 0x33c27288938712 0x13ec49844e58f8a 0x250a44cc0f7046a)) (q (w 0x1f1427288991126 0x1b5a272c0f70f0a 0x32a23c2c6070886 0x2c2c06c87851242) (w 0x22661e680f71196 0x241e36284430ee1 0x51c486c3890869 0x275448880f71542))))) (q (q (q (q (w 0x21bc44c833308b2 0x269a272c4e5079a 0x155c6f549218942 0x29762a989c0939b) (w 0x2c7e11a83d10a81 0xc6c4798cc10c95 0x2d2e04c8b949687 0x2e3e08582311491)) (q (w 0x10ea5d2c8e11401 0x3dc3c24c9d821a 0x2c360698b0c9983 0x33063e280f71982) (w 0xfdc48889cb1299 0x76c6364d59901e 0xf144d684ef02ae 0x111c26c8c6d92f6))) (q (q (w 0xbdc02c44d99ab2 0x4dc055801101fa 0x1660078a4d134e 0xe1c21d80fd026d) (w 0x2f2402c83791452 0x13645b586ff1386 0x33044078013019a 0x4da055c4e50f8a)) (q (w 0x376c0f687f10112 0x12c07e80f71bfe 0xe6421d841b021a 0xcfc1c3839b13a6) (w 0xf140098c6d135a 0x330407b80ab1616 0x10120f6c7c509ca 0x7b45b589c31bde)))) (q (q (q (w 0x2ae3e280f70156 0x10d20f6c4191991 0xfdc48884d9870e 0x110c3b647f18026) (w 0x1af42218768949b 0x293652686c096d7 0x29f2442c88516d5 0x22144328377141a)) (q (w 0x387c70d8447074e 0x1fc4442c9071c32 0x386c66080130f8a 0xeba6acc4e50156) (w 0x221420c88650a8a 0x3dc6ac8b0b077e 0x241c66080130f8a 0x2dac2728a4d0156))) (q (q (w 0x2f2409b40ab9c3e 0x37fc06687f1088e 0x10ec1e280fd09f6 0x4c07b8a45086a) (w 0x2ac2728e1b0712 0x222055c7c51982 0xcb41fe42198432 0x233c2dc432d8662)) (q (w 0x233e4a6815703b6 0x282a554c1031551 0x250a660c345072a 0x356656f843b020e) (w 0x13ba5a9cb530ce9 0x25344678cc10986 0x3dc27280ab1ab2 0x82446489ac9ab7)))))) (q (q (q (q (q (w 0xe9c096895317e2 0x255c2e28d5b088e 0x1dba464c4e50156 0x20ea6adc77f087e) (w 0x48c21d83cf009e 0x375606c8ba11616 0x164408189910871 0xe541c385b51286)) (q (w 0x3564407880d122e 0x1ec4844deb81ee 0xe2427d89099286 0x1bfc1c9812d148e) (w 0x35644648deb088e 0x2ac27280f71baa 0x9fc06282ac9193 0x52c0a081451476))) (q (q (w 0xe4c2a44deb829e 0x2d4c3b74549867e 0x24fc3bf4b53887e 0x254c1048b530eee) (w 0x2ac2e2812b025a 0x246454e493f92ae 0x24c46fd8afd02a2 0x49c6f58df3164a)) (q (w 0x314458583cf0256 0x24fc1f480d91742 0x232405584e501ee 0x24fe08384389263) (w 0x24fa54ec3770779 0x24fe4a1812d16a2 0x7d421c87d91bb5 0x40c091812d00f6)))) (q (q (q (w 0x3dc49f800f019e 0xd8249fc0ab09ca 0x332420283c5109a 0x24fc06c84191616) (w 0x139407b88c91262 0xb5c67740ab8156 0x213642d897e89cb 0x23262e985c51685)) (q (w 0x41c4c98b5302c9 0xf7c4348a471286 0x256c40680f712f6 0x13dc27987c5025a) (w 0xd1421849318156 0x1f140958931067e 0x24fe08389bc9263 0x24c448b89099212))) (q (q (w 0x3dc27b812d101a 0x24c63e289410156 0x1dbc33a86e90d25 0x49c0b2843f0ee2) (w 0x264e3e285d30256 0x250a4dec8e71bf5 0x111a5a1c013002e 0x26f44c949319262)) (q (w 0xf8408385950b6a 0x1434554897b1286 0x13cc27b895b0a22 0xeec1d885d30b8a) (w 0x25044988939088a 0x1f1405580f71686 0x256e1c38c9c9263 0x111c3f88911164a))))) (q (q (q (q (w 0x2c343c280131c36 0x1f5444c84f701ee 0x9ea3f8c9310156 0x37543f8489990da) (w 0x28323f8c93101ee 0x1e1400989391222 0x24c407b8e1b161a 0x2ac3f883b1076e)) (q (w 0x2ae07b89311baa 0x2d4236fc6df12ad 0x15241c58055128a 0x10e421d8bf3129e) (w 0x13f427c86df0212 0x1b7e096812b0156 0x2ac07b84fd1211 0x4b436f89170fe3))) (q (q (w 0x2d0c4a087c5088e 0x242605584f501ee 0x1e1446cc3cf11b1 0x2bcc454493192b6) (w 0x174c2e284470836 0x214c4328e191212 0x1e124c9c0ab09fa 0x1ab24dec013002e)) (q (w 0x306a554c72d0886 0x361421d44d989b2 0x1fa40968af389fa 0x2ac48489931742) (w 0x242648489c301ee 0x2aa4c9c1ff19dd 0x24264848b2589ea 0x2d0e32884430c85)))) (q (q (q (w 0x1e145a9c90d1835 0xd2c48883c5106e 0xec43e28e1b137a 0x361648480f7076e) (w 0xf145e4888f1685 0x214c5b584d909a6 0x20dc27e878509f2 0xe9c05585c5088a)) (q (w 0x26f470d87c51212 0x241c6c28e1901ee 0x23745098058911f 0x142c284848b09a2) (w 0x2d0c10183a70b8a 0x1e1426c83c51792 0x386c27c8445106e 0x386407b89bd1212))) (q (q (w 0x223c27e88531b0a 0x2532447c0ab0f8a 0x284e20c89110732 0xe4c3c28911106d) (w 0xf3421c843500a6 0x386c3e28909111e 0x2fe2447c0f7137a 0x1fa42228837111a)) (q (w 0x36448480f71742 0x291a6c2c88f07d2 0xe4c0968bf109f2 0x2ac07b8b251ab2) (w 0x35666c2888f1212 0x48a6c2cba11951 0x14c4579848904e2 0x237c4a18595020e)))))))) (q (q (q (q (q (q (q (w 0xef41e9837906de 0x13e436f87f11836 0x3dc6c28445025a 0x2c9444789090156) (w 0x283c13e40ab9ab2 0x1aac221871481ef 0x22cc45442718156 0x344de44438a8a)) (q (w 0x106c22188648dbf 0x241a221c4090832 0x171442f87f190fa 0x24442048a4d0b9e) (w 0x22a41458e1b0dbe 0x270c43284470836 0x1fc243ec2710f8a 0xa2c20485cf0b8a))) (q (q (w 0x21943e2841b1152 0x22d4138488f84e2 0xa40118218916b 0x162c245848902ea) (w 0x2aa449880ff026e 0x3cc27e8853116a 0x272c1cd843b07ea 0x223c46789ad072a)) (q (w 0x17145b5845710fa 0x10442048a4d0b9e 0xa2c70d86df1222 0x2194223841b1152) (w 0x8e13887c51386 0x17140118a990fe1 0x10442048a4d0b9e 0xa2c70d86df082e)))) (q (q (q (w 0x2194223841b1152 0x8e13887c51386 0x102443e88f91c31 0x111c20d88a90516) (w 0x9c43e289c310ca 0x387a011c0231c3e 0x25343f84219920a 0x219445483990516)) (q (w 0x102420c841b1222 0x386c3e285cf0b8a 0xa2e36f8271149a 0x31b21fac5f312f5) (w 0x365a2f9c9ad13a6 0x387a3f8cb4316ce 0x1fc45b484fd18e6 0x172c2e785d30446))) (q (q (w 0xefc5b58271149a 0xf1449c8e191792 0x8c36f87c507ea 0x171422145cb9c36) (w 0x110e13887c50b9e 0xe9c27e8d4510a5 0x24e470c8bc91686 0x110c4428e1b0dbe)) (q (w 0x24e45b58a4d0b5a 0x386c3e283f5078a 0x2952221c6df0046 0xe4c498843b1256) (w 0x5f446f47f18f8a 0x1fc41a5835706f2 0x386c5e487c509fa 0xdc078417d8dbe))))) (q (q (q (q (w 0x4dc00580cb054a 0x10ec17982f10126 0xe4c4988e0f1382 0x284c5e48939067e) (w 0x1f1470d86df0046 0x150c1d747f194da 0x1fc41a583790b2a 0x284c2f9817d1c3e)) (q (w 0x172c5548443120e 0xefc22b8b6b149a 0x1f141fa83c51272 0x5f636f80231c36) (w 0x1e12145c28b0045 0xebe21c8b530132 0x24e41e289b10802 0x1b7c70d87c50762))) (q (q (w 0x10044ea83ae8887 0x9c21d7c7c51362 0x13e410c45cb8512 0x171443285450b96) (w 0x110c70c8a4d0b9e 0x866011817d0516 0x8641bb84f914f9 0xa2c22183af078a)) (q (w 0x5f40118e1b0f8a 0x80c46842198b5a 0x13e44298e1f16ce 0xf145e48b4309f6) (w 0x284c22183af1c32 0x8c0be8219120e 0x9c470d87c50ba6 0x24e42f940238dbe)))) (q (q (q (w 0x261c27a8e1882fb 0x8c1e684350702 0xd144ef844908b2 0xf345b589071836) (w 0x23ba10cc7c50046 0x111c2da84090b96 0x219460d83f51396 0x86440685cf0b8a)) (q (w 0x88210cc023079a 0x8643e24221918a 0xf341fa89c28433 0x8643e28271901a) (w 0x24441d742198046 0x20341e6886f13aa 0x8e3e282190046 0x105c3c8875b0695))) (q (q (w 0x21343ce42198832 0xebe4db870a8517 0x19b2221c8ab063d 0x1c9c392868d0dd2) (w 0x8c09380ab0ba6 0x1a645a3879e8a8b 0x19845a386408b97 0x4b409385d30556)) (q (w 0xaac32f45cf8046 0xebc011812d0b9e 0x49c2e985451156 0x244442f84f70046) (w 0x47421b42ab8836 0x8c198832f1082 0x2f5427b8216875f 0xaac0aa815908c6)))))) (q (q (q (q (q (w 0x85e1d78023025a 0xe1c3158a090c59 0x192458b870e8557 0x25fa2e7c7210e4e) (w 0x8c09385d307ce 0x23d422185448be7 0x4b420d85d30b8a 0x23e42f944438046)) (q (w 0x17ce460873c8a8b 0x22ac14585450d42 0x2ac2e981090b9e 0xa2e011812d024e) (w 0x10ec1e780790555 0x13f414584390246 0x106c20480230886 0xaae08e84388517))) (q (q (w 0x19b2221c02307ee 0x1c8439286490dca 0x173e011812d0156 0x49c34e88c10e71) (w 0x173c45588c90046 0x23741ca843b0212 0x106c48884430516 0x8c09681270822)) (q (w 0x2b4c479428b875e 0x5540ac878b0caa 0x2ac10b828b02b6 0x2c1210bc023025a) (w 0x4240818407165e 0x85c1e684390886 0x172a10bc0230156 0x8c09385d30a8a)))) (q (q (q (w 0x2752145c40909f2 0x203c54c8911079a 0x13cc14544438822 0x258408485f28517) (w 0x110c14582190d42 0x22e44068411024e 0x2ac20d8023042e 0x1a744798640842f)) (q (w 0x85e10b84468517 0xaae01182ab0801 0x15161a283c91835 0x172e10b89d70045) (w 0x10e445c81091c21 0x49c09583c90b9f 0x85c01180ab0b96 0x195657d872c8be7))) (q (q (w 0x306a36fc43f0ee1 0x172c1a286e987be 0x49c2e745cb888e 0x2ac223837507be) (w 0xd2c4a889410046 0x25442f985cb14ca 0x30a210bc2171282 0x19822e5c145029e)) (q (w 0xa24011812d11e6 0x21fa2e7c0ab0e4e 0x2ac2e9812b1172 0x34455245f38046) (w 0x51c2e547858046 0x2d0409145cb8f0a 0x1b7e36f87808f0b 0x1a4a3e2c8f312ad))))) (q (q (q (q (w 0xa2a34ac695087e 0x105c223428b8be6 0x13dc4aa4217842e 0x22e43e247f18b8a) (w 0x85c4a987f10156 0x8c09588b9025a 0x22e418f42178156 0x1ed41968b228f8b)) (q (w 0x29e05380e48fe3 0x2ac38b843f0e29 0x19d421f8676909b 0x213409583ed10a7) (w 0x8c09386950ba6 0x219610b89c30dbe 0x16644b489270a75 0x554153887690fb))) (q (q (w 0xb5c57c488582b6 0x270c0ee884d10a6 0x8c09585d30b8a 0x1c82432c865042e) (w 0x223e38a864916be 0x2ac02d843f0ca9 0x28c453443f909a 0x10fc084843907aa)) (q (w 0x21344298423050e 0x17144e184470d2a 0x4ac09382170ba6 0x8a10bc8650046) (w 0x4ac01145c58c2a 0x154459881dc8cab 0x2cc44d285be90cb 0x85c05589390ab6)))) (q (q (q (w 0x404082862a914f 0x24e41e283f49153 0x1a721d7c217075e 0x8c09383af0be6) (w 0xebc2f98696875f 0xaaa1d7c023024e 0xec449c8911078a 0xebc3af87950f5a)) (q (w 0xdbc1fe43af842e 0x2ac45c828a8763 0x8c096812b024e 0x1eca145c3af0a02) (w 0xa2e1d7828b0b9e 0xf341e28a1302f9 0xa2c406880f07ea 0x13d41de417d842e))) (q (q (w 0x100408e843714f6 0x4b4196821713ca 0x8a145c0230832 0xcb41a58393125a) (w 0x85c1bb828b078a 0x5f413884191992 0xebc23e8404875f 0xcb449c8a7d123a)) (q (w 0xddc14583c51992 0x5f420c8271042e 0x63c5cd82568517 0xde446f855d054e) (w 0xe2c02a83bd1402 0x4841fd843b14f6 0x9c422b80ab023a 0x19544538023025a))))))) (q (q (q (q (q (q (w 0xcb410b828b07ea 0x9c60be84191992 0xa9c2e284a70b35 0x97417c8151029a) (w 0x24fc08485bb0b6a 0x2454514843b0732 0x2fc41e782710fe6 0x4b414588a707ea)) (q (w 0x33241968655024e 0x8c055817d0832 0x1d541a5417d842e 0x13c09142718f16) (w 0x10ec1c9838b1682 0x4240be82170156 0x10fc34a428b8046 0x8c1fac127075f))) (q (q (w 0x4ac145817d10a6 0x31fc2e5417d8046 0xe141c4886f1222 0x5f44068dbd079a) (w 0xfee09380228517 0x1fe221bc4f902f9 0x1a3a21fc0ab1172 0x22e42e9843f10fe)) (q (w 0x2a1c01181270156 0x2ac45c8023024e 0xf3420c82aa887f 0x1a545a7884c88fb) (w 0x1b7c429847d07f6 0x383a1fdc43f08fa 0xaac21b82fb078a 0x8c20c8377024e)))) (q (q (q (w 0xfd417dc80d042e 0x8642ca43f58046 0xd1c1a484611282 0x214a21bc57d08ca) (w 0xfec21b82fb07ea 0x1b944a942fb887e 0xf2449c8bc912ae 0x10e44a088531ab6)) (q (w 0x8c08488ed0516 0x50a145c2fb042e 0x2ac52b82d50372 0x133406b8b7302fa) (w 0x42447682170fe6 0x23b41a5817d0046 0x5f4011810912c2 0x23fa1fac3cf078a))) (q (q (w 0xfd40ad8159047a 0x8c08480ab024e 0x42421d8439079e 0x17cc34a43f58046) (w 0xfd436f8023024e 0x363a145c2fb0516 0x14d426f43f585ae 0x10ec26684c905aa)) (q (w 0xa2c05581090872 0xfee0be802305f6 0x1a5221fc3771315 0x213442986df07da) (w 0x10ec21c8127087e 0x10dc1fd810912c2 0x8c2e982fb0516 0x8c095817d042e))))) (q (q (q (q (w 0x85c6558dba8517 0xa2c0be880f101a 0x255c3728d5a85f7 0x214c05584f310ca) (w 0x4b44a98217088a 0x5f414584f905f6 0x2c6c36642fb8046 0x35c21d83891642)) (q (w 0x8c0be80ab023a 0x27a40e68a728157 0x10ec707839907db 0x1fcc48a8a99077a) (w 0x4b410b8bf11426 0xa2c0be880f101a 0xf3c05584550046 0x13ec27c82ab11ea))) (q (q (w 0x4b410b8a1309e6 0xa2c0be880f101a 0x2d42055c2fb0046 0x282c21c84cd1762) (w 0x4b41d78bf10212 0x5f42798217024e 0xbec05588530046 0x1754011c0230256)) (q (w 0x17742eb87ac8157 0xac013840482fb 0x175c2ec87aa8057 0xa2e0318660842f) (w 0x192c104828710cd 0xaae09881330cde 0xbee3b785690ecd 0x1fa4202802b06c1)))) (q (q (q (w 0x6a40d343af81b2 0x10de2bb80aa87f7 0x269a21fc02319e1 0x15dc38a447d893e) (w 0x332449444df8ece 0x165423c85388b8b 0x1e642bb872088f3 0x173e2bb86488b97)) (q (w 0x1e620bec17d0f65 0x1946c645d38ad2 0xb742b486a08bab 0x360c3cb45f390b6) (w 0x1a562ef876e8cab 0x150236fc3590fa5 0x1b962008b050136 0x17ca2e9c5d30f55))) (q (q (w 0xb7467545f3855e 0x1fe61a689768fa7 0x1eca426c0db115d 0x792429c5db0bbe) (w 0x2b22437cb6711ee 0x85c0be48a7860a 0x8bc0d6807e82fb 0x24f210bc2d1059e)) (q (w 0x2dc2457c17b01b6 0x6d40a148b58bb6 0x1c82462c2d51183 0x219a464c79902ce) (w 0x2d8432448cf8412 0x23ce355872111a3 0x342a47ccc691a71 0x14431448ff9a92)))))) (q (q (q (q (q (w 0x15cc3d74907951a 0x159c39249098ada 0x50a48ec9090e46 0x249e13f8bbb01a6) (w 0xfc21f5c02307d5 0x8c1f943f18046 0xfbe01183ee87e7 0xe8a1d0c0230741)) (q (w 0x8c1cf43a38046 0xe9601183a4873f 0x25d2494c0231335 0x8c4d4492b8046) (w 0x23e011808e925b 0x2dda229c02308a5 0x8c63149318046 0x8e01189849283))) (q (q (w 0x16642dc82551525 0x13a41a5855b12d2 0x250e3ab878f09ce 0x1df24a8c5c3138d) (w 0x250c2da49539386 0x2db43cd49558ab6 0x25d653388b092af 0x271c360812705f2)) (q (w 0x1df40e9868306a6 0x16ec2048423085a 0x143c22389c308ea 0x13cc3b685c30a26) (w 0x1ec427b84f50f36 0x2fbc28b450f8bb6 0x2552289c93917b2 0x245a4aac3410846)))) (q (q (q (w 0x25545ec8513166e 0x1d5c2ed87b10a1e 0xccc6d4450f8f1e 0x1544273834b130b) (w 0x36624c5c80f12b2 0x1f5429c499b8bb6 0x326411086aa934b 0x26a62ed87808443)) (q (w 0xfaa4dbc5db0d0d 0x176c61949bd8b86 0x106420489a9137a 0x262c4d283bf09ea) (w 0x176c3ca49a58852 0x28262ed875e93d3 0x170c509c0b707e1 0x29561df83ee949b))) (q (q (w 0x7924cdc5c31335 0xb62543c5c71aae 0x216457a8c8917ea 0x7fc5268727150e) (w 0x10242ed8c330cc2 0x1943304aa59352 0x2a94554c5db0ee2 0x26dc204899b024e)) (q (w 0x30cc4e386c49337 0x4b42ed8aa58b86 0x28244d489b71336 0x102427a84f701de) (w 0x10a44c5842d0832 0x13cc4d285910aaa 0x33244068bd881df 0x108c22340ef81de))))) (q (q (q (q (w 0x14442ca455581de 0x3bc21185530aaa 0xd4c1f940ef8a1e 0x1aec302871c8aab) (w 0x26cc60d498b8eee 0x2f6422383450a22 0x144640684f31992 0x23b24cdc5c307e1)) (q (w 0xe041d0480b9016 0x29324d9c435134b 0x170c6114a4d86a6 0x2bce66b86529593) (w 0x142c28481c90c4d 0x2bee467865c95eb 0x31c4647834d0745 0x1db40638129080a))) (q (q (w 0x1ea44848cc30842 0x325c27e870909ea 0x307c61240c784c2 0x31c67e89098402) (w 0x13d427e87a90e12 0x31e3b68261192e 0x229a582c2090ffd 0x13f42294b1b85ae)) (q (w 0x325c2e88b151647 0x34dc063868304c2 0x21ca063c261192e 0x24e2592c4f51386) (w 0x1d5c3c78b2512aa 0x24e450e89e492ab 0x255450387570f1e 0x254c27a88730832)))) (q (q (q (w 0x254e27a879b0aea 0xe8a4aac8a71645 0xa4457a808506d2 0x170c46783c3048e) (w 0x2d7a042c20100de 0x10b41b4c59b0916 0x31c404286830542 0x31c39186e70cba)) (q (w 0x1db44a987a90afa 0x6c06f40858d82 0x67c13e8aeb02d6 0xa042f4801d0bf6) (w 0xb5c17082e510ba 0x1ffc433815f030e 0x4d4099869f1972 0x170c373878d010a))) (q (q (w 0x1db406387230ba2 0x254c3d482010d82 0xa442f5401d88ce 0x1ffc433824705ca) (w 0x226407840858b86 0x10140208bf10902 0x33415081350ff6 0x1a7c0428683085e)) (q (w 0x1ea410086e70f1a 0x15f41f4857b12a6 0x1c8c4df89f508ce 0x270c3608419018e) (w 0x122c5aa4085803a 0x214099865d16be 0x170c100801d0832 0x1db44a987a90ba2))))))))) (q (q (q (q (q (q (q (q (w 0x166200ec5d11646 0x1972042c29b17ee 0x2ff41f08b851792 0x16642cd84470916) (w 0x1ea42e187570f1e 0x74439841912a6 0xa046c7442f8eda 0x1ea42e18201085e)) (q (w 0xc6a217c2d712a6 0xa0416b85d10b86 0xbcc4ad896e8af7 0x251c13b8a7b0876) (w 0x31bc25389d90696 0x9745fe837907c2 0x15ec2cc859b088e 0x1d5c3c7842f08a6))) (q (q (w 0x254c06387230ba2 0x10be00e88730832 0x29f41a583990b75 0x270c3ab878f11be) (w 0x16642cd8bfd07c2 0x21cc20c89530eae 0x2bea217c42f003a 0x19722bdc5c30772)) (q (w 0x27041f08bc90f86 0xa044e1857b13ca 0x1b0400e8873085e 0x17442e187570f1e) (w 0x23f200ec9530f52 0xd8405080310212 0x100420287f3075e 0x74063872301b2)))) (q (q (q (w 0x21cc4e188730832 0x2d5424080f68063 0x1014096865d0412 0x17442e1841901b2) (w 0x31c39189530f52 0x197207bc031003a 0x4b400e43af825a 0x17442e18a0e885f)) (q (w 0x79a373c2090af7 0x2c640af8709191e 0x174410486e704fa 0x10bc32e80c70e46) (w 0x1b9e01889530f52 0x1e3617481270d3d 0x126c4df895d0911 0x30245f082730fff))) (q (q (w 0x115c093811d10ba 0x229c3c687b109f2 0xc42e1878f191e 0x354067862101ee) (w 0x19744a987a90412 0x31c39186e7085e 0xc42e88b23003a 0x353c1048d36803b)) (q (w 0x1a0a018c3af003a 0x1744018812b0f92 0xc62e1801d0f5e 0x3de2dd89d30779) (w 0x1ec41ab84f5088e 0xba4066841b157a 0x8746a7869f026e 0xc40638723003a))))) (q (q (q (q (w 0x1efc591403185ae 0x1ebc2e88683052a 0x31e2e1801d1a9e 0xebe00e84fd1a9d) (w 0xc41d78b490e11 0x35542e880c70262 0xc609a85c3003a 0x2c8a063c01d1ad9)) (q (w 0xa546a785d1184a 0xd5200ec01d0f5e 0x7434143558756 0x7606387a90062) (w 0x1ea2018c22b03ad 0x34c31040c789ee 0x43458081f683af 0x4345f043ab836a))) (q (q (w 0x75e06d81d6875f 0x1972217cb2d094d 0x3c06f469f8412 0x21a458546e7800e) (w 0x62c313478d8012 0x1ec65e881e68c4f 0x2b123dfc6a91a49 0xe64539485d820a)) (q (w 0x226653284c090d3 0x1a0c3d782d713c1 0x170421284230b72 0xf7c3df83e30b9a) (w 0x1e3c04b89fa8f7f 0x13842dd40978eae 0x257626682d492a7 0x1e6c1d08c711a6d)))) (q (q (q (w 0x1db403189c706a6 0x27ee32e8409003a 0x17342e089ab1101 0x27ec34149ab852a) (w 0x1b043be81330262 0x27f24fdc381024e 0xa544fec5cd0b82 0x1a0c3d78409003a)) (q (w 0x1e3c4a68395082a 0x340a507c9fb0eae 0xe542dd82f3070a 0x1d5c3c78a0f0826) (w 0xe144884a0f93f6 0x1e3c4fd8a0f0982 0x320469249fb8eae 0x1a0c6e987a8941f))) (q (q (w 0x1d5c3c7841509e6 0xc7c175831c94fb 0x80403781e503ce 0x114a175c5cd0b82) (w 0x27ec6404ac589f6 0x104c53e87ae95eb 0x29ca53ec7570f1e 0x1c240dd8a7d09c2)) (q (w 0x282c3fa84fb1a06 0x27ec5078af51a06 0x94404b47bf8f7e 0x12402a811905a6) (w 0x256c3548c8107be 0x130468180fb05e6 0x8a024c7bf179a 0xfb42dd4023860a)))))) (q (q (q (q (q (w 0x10ec1e2834b09c2 0x25e3c78757086a 0x32b207dce010869 0x9461c0811980de) (w 0x142426888e70b79 0x8041ef83e11802 0x29ca169c5c10b9a 0xe0425787a31572)) (q (w 0x7453b84d10622 0xc621f6c3a10a12 0x1ebc34182d7052a 0x80421184250b72) (w 0xc661f183050bc2 0xc643d488c70dd1 0x229a18cc34507c6 0x32fc03345bd85d2))) (q (q (w 0x30041cf40678236 0x1e8e084843a8dd3 0x1bd23dfc63712e1 0x103c1f846f58462) (w 0x8c41648a0493f7 0x29f60858b94941f 0x321255cc3ad0745 0x8c40a04af58466)) (q (w 0x2bee13e827902ee 0x12e027804b0875 0x274a58cc5431101 0xeb41d04b258862) (w 0x2cde2868446965f 0x2d1e1ef8b438b6a 0x49c17f8ba509b1 0x2d4602a8c9c969f)))) (q (q (q (w 0xb54118888d0289 0x2d4e0848dfb039a 0x22c25aac2c304fd 0xa7c13c4b6991c2) (w 0x2dc6051843896d7 0x2aa40ff8975150d 0x114c552812d0cc2 0x3bc28c85c709ee)) (q (w 0x10b44db84230812 0x10644d488b509ea 0x3bc28c8a6510a6 0x214c50489170832) (w 0x29924d4c8b513d2 0x2cec1ea49b78a32 0x176e2ed89a893d3 0x1442012c0250111))) (q (q (w 0x176e42988b50bb6 0x26e45ec8a1d088d 0x177c39e485389ea 0x26a62ef87ae916b) (w 0x52504c5e10f51 0x10a46654a1d8bc2 0x2a1e2ef87a48853 0x18b2552c5df189d)) (q (w 0x17841384aa98bbe 0x2f462f0873896ef 0x1afa5eac5e10d39 0x17843404bef8bc2) (w 0x2fde2f0877a97eb 0x306a5a8cb51037d 0x307e1ef8c0989e6 0x245a287c50f1351))))) (q (q (q (q (w 0x26a62ef879d0e9a 0x3400980171551 0x307e1a28c1e9553 0x308e5548911148d) (w 0x56c0aa81591549 0x31b62ef872498c7 0x318c42f84f31845 0x291a611cc1f0bb6)) (q (w 0x31ce6118419183e 0x63469a8a67154d 0x74c1a38a2500fe 0xbcc4588136990b) (w 0x266a64bc5db14ce 0x325c17c81270442 0x144c21681d3190a 0x16441a3833b0b1a))) (q (q (w 0x236c2dd84f70dda 0x31cc2ed84f509ce 0x102460f8c230832 0xc244e38b889337) (w 0xd4c4cd812d042a 0x236c21684090b86 0x1bb42c6851303a6 0x307c61183470676)) (q (w 0x176c63984e70b76 0x325c461872c9337 0x19d438a8215050e 0x74c2e38453186a) (w 0x5941098c969187 0x32144cd88c28427 0x143c27a85910426 0x13dc376858d0a26)))) (q (q (q (w 0xcec27388db0b76 0x10b42ed8c73068e 0x84e60f8c230832 0x1c7411182871315) (w 0xbe45ff8735024e 0x19f410a818d192e 0x144c0e982131946 0x16ec27b858d0b22)) (q (w 0x13d427386ed11b6 0x176c63983470676 0x10b420c850f183e 0xbe2109c4f31846) (w 0x32a4162850f822a 0x236c60f8431161e 0x54422c85db0b76 0x146407784670952))) (q (q (w 0x2b22289c37b0426 0x211413e8c6d017a 0x106c09580e91092 0x12a40cc81930a26) (w 0x3bc34a840908ce 0x12a61bd82130a32 0x13d4289c5df0f39 0x84c28c80ef0952)) (q (w 0x22d663388b48953 0x171c22981f918ca 0x230c65381e69187 0x8540ca85df1b0e) (w 0x7e40e98453154a 0x12a428b84f509ee 0x176c2e388db0b76 0x14640778a87088a))))))) (q (q (q (q (q (q (w 0x13d44d444458426 0x31b434a8409149a 0x2aa463189111092 0x12a6109851901de) (w 0x361c037812d1089 0x12a434248c38d2a 0x3bc5548c6306ea 0x2112254c2130a32)) (q (w 0x144c0968353138e 0x170c0ff84f50cbe 0x244442486950812 0x2aa463183750d0a) (w 0x2116109851901de 0xfac1df89711169 0x13d43ea851306a6 0x170c46184a9108a))) (q (q (w 0x212454386950812 0x176c22284e71222 0x14640778aa918c6 0x177c2e384530426) (w 0x1e62077c4f309ee 0x319c5e842138bc2 0x4b447b87a3088b 0x3bc22244a981de)) (q (w 0x12a41ca895912ea 0x10640f088f700ca 0x176c096865b095a 0x332c211842916ee) (w 0x2e644f4444581de 0x4241ca895907aa 0x1c82254c7a31162 0x3cc0818c450a66)))) (q (q (q (w 0xd4c4de83bf0872 0x164416b84fd0426 0x25642da85bb1412 0x2fdc20485c1072a) (w 0x12a45e8893f0676 0x171c2f0844508a6 0x1064211842916ee 0x144e07785db1996)) (q (w 0x144c5058b3d025d 0x171c22284530952 0x108c5bb833b0832 0x176c07784291996) (w 0x29544e5412f8bc2 0x2fd405a8a54888b 0x2fdc0978bef085a 0x332c2e184090832))) (q (q (w 0x29c56744a981de 0x114c65c860d062a 0xfbc27e815f0782 0xd4c1a782130912) (w 0x4544a88bd5069a 0x115c2c684a90872 0x25642da85bb1412 0x4bc5f780b5088a)) (q (w 0x178437187530f12 0x2fdc20485c70b86 0xe342168bf50832 0x10a4665842316ee) (w 0x29e2ed80ef095a 0x2992097c5e10ed5 0x17843d084e112b2 0x332c2118b770832))))) (q (q (q (q (w 0x4bc05385db0852 0x18c1d040a781de 0x16e4111852c81df 0x1704640811517a2) (w 0x176c21a83bf0b86 0xc5603283a08447 0x28721a7c0651589 0x176c53685b905e2)) (q (w 0x163c02c43c19996 0x36c50e862b1512 0x332c2ed80d90536 0x1d54223878b1792) (w 0x2e8202cc0a701ce 0xbc45f7823f13e2 0x10ec4e985bb12ee 0x1fcc48a834d077a))) (q (q (w 0xe9c41b8059080a 0x111c3c58bc90cb6 0x15442f08755014e 0x176c5f28a1d1512) (w 0x1fe455e40599996 0xa9c09580e717de 0x2f2432d83a700b2 0x1d5405384470f16)) (q (w 0x176c6658be50bc2 0x13ec47a831680b3 0x29ac5ea8bd105ba 0x282c1c98a470fea) (w 0x2874544855100b2 0x332c2e3828117ca 0x111c3c58bc90bb6 0x1662f08755014e)))) (q (q (q (w 0x39e49f86150c55 0x3c4066823b0e41 0x39c09b810f0082 0xbc4079809317a2) (w 0x2b7c50582d705ee 0x274c1c985bb0876 0x15741de84a7143a 0x16642cd88df1412)) (q (w 0x176c66580591052 0x29c223878b1792 0x52a020c5e10eaa 0x24c4ad80f10196) (w 0x10ec56f8a0b05f2 0xef44e983930b76 0xa942cd88df0336 0x5440a984470262))) (q (q (w 0x176c05389690aa2 0x1fcc07b40599996 0x10ec3d1811d05f2 0x24e2ed80a7088e) (w 0x115c02a818304ad 0x34ac3158195031e 0x35c1b7837911be 0x9c406c80d10242)) (q (w 0x4dc0498393122a 0x25a42a8815102a6 0x2f2402c8ccb0bb6 0x1d5405384470f16) (w 0x39e03189a48127 0x101406d82230e41 0x3f44bb814b069a 0x2fbc073843b15be)))))) (q (q (q (q (q (w 0x196c1d38093024e 0x1d54223878b1792 0x25a42a88a090bc2 0x332c2ed80a70082) (w 0x13ec0b384528127 0x13e405b821304d2 0x237c4d382810e42 0xe4c1388a4706f2)) (q (w 0x2fd40498bf71416 0x1044b4855100b2 0x332c2e385c31792 0x111c2f0878b0eaa) (w 0x381a020c5db014e 0x2a242cc89690782 0x1044c0855b0b72 0x10666580a70bb6))) (q (q (w 0x165202cc32d0e8d 0x3022049c9af17fa 0x29c21a84470726 0x3c02a89ec81cf) (w 0x29c288804081ef 0xf8428685b4821f 0x2aa4073844717b2 0x29c020810f18c6)) (q (w 0x2d440de40418bb6 0xfcc51583a481cf 0x27e45ec410f817a 0x29c2ed87650e86) (w 0x1434020812f0d2a 0x29c020812f088e 0x29e0828be08083 0x2aa08ec5a50155)))) (q (q (q (w 0x104055412f8aea 0x6f63e384528307 0xb5c1788ceb0e59 0x30d42cc8281151e) (w 0x10fa109c47d156e 0x13a42dd42238b4e 0x88c396823b85e2 0x84c2a88d670eda)) (q (w 0x13d423e8ab7186a 0xc0c05542138082 0x13d410984df0e2a 0xbc411c42238082) (w 0x2a1466780a3151e 0x154443e85390a76 0x116457f82131052 0x84e27a822309e6))) (q (q (w 0x88e0cc8a891869 0x20a4425855115d2 0x8fe22c8aff1a12 0x15445ae829b0445) (w 0x1fba111c8291096 0x67c0db86fb188e 0x95e2d3872d0b9a 0x13ec37d8cb314e1)) (q (w 0x2f5c2e6828104ae 0x166c3b685a70e5a 0x10461a84a1134e 0x2a545eb82130ed6) (w 0x1cb453787650e86 0x8fc111876d0b4e 0x1db42d3872d14d6 0xd2a12bc23f0446))))) (q (q (q (q (w 0x156c5788c351242 0xb3457585b914da 0x138c53787650e86 0x88c3b685a70e5a) (w 0xbb44b48c3484e3 0x169c39682710b66 0x95c27182230eda 0x8fc12b84c5047e)) (q (w 0x2ad46708a3c8447 0x11542e680410402 0x1bea11fc48b0502 0x20a4425823f0c6e) (w 0x84c3b5822308aa 0x2a245368c348427 0x342442585510936 0x84e10984f915fe))) (q (q (w 0x2a02111c289195d 0x32f4055423f85e2 0x21cc05542578082 0x1de42bc871e84e3) (w 0xc5e12a884e854f 0x134c3c082f11479 0x170c63e436f89a2 0x1e121dec7170ec2)) (q (w 0x252a1e0c1bf1422 0xa9c1e0865306de 0x13e4096812b0ef6 0x33b42e1876109ea) (w 0x1c5c66182d10fba 0xef435a81e100b6 0x17442e188e6854f 0xdbc08482a686df)))) (q (q (q (w 0x2c8c02d83bd0d6a 0x114a153cced0ba2 0x33b415385d11056 0x50a153cced09fa) (w 0x1684055436f87a6 0x10a62d08022877b 0x1bf421fc041114d 0x1e02254c2d709fa)) (q (w 0x13e43bc842903ba 0x13f425482a70dfa 0x12a615380aa8853 0x2ac28484b100cd) (w 0x309437e40678406 0x10a6214881709fa 0x19da262cd050155 0x104579812b13ee))) (q (q (w 0x4d433b450d8402 0x1c5c020850d1656 0x8046c6450d8dfa 0x143628686fd0e2e) (w 0x1312289c59f0155 0x1764289452d89f2 0x14ce051823c8a27 0x10451682a70a59)) (q (w 0x143628687770852 0x13442a186a70efd 0x143627d850c8a5b 0x12a660880410951) (w 0x170e2a184d10d4d 0x7742dc852d0b75 0x1ddc04a831b05ae 0x168468287810852)))))))) (q (q (q (q (q (q (w 0x12b460880410952 0x10a61628d5c812b 0x15440ee89591402 0x25428687788953) (w 0xbb44c485b6812b 0x6260c484928a1b 0x33ca249c4270b39 0x145448f452d812a)) (q (w 0xa244bf45b79886 0xa9c27984c48b8f 0x14b451680950ef6 0x1b4c40b44c58082) (w 0x131404a877b0502 0x1c5c47287cc8bb3 0x2294608805b054e 0x29840b386db0bb2))) (q (q (w 0x13d427987d50eee 0x1dec38b852d0dfa 0x10402d84c5012a 0x2543bd823b1822) (w 0x28b41de405b80b6 0xa9c27984f70ef2 0x1dec02d87810082 0x344c3e6405b812a)) (q (w 0x8bc0ab84f30faa 0x8ee4e386aa812b 0x8f2153c12b1979 0x110a262c3cf079a) (w 0x2f4c21c4443882e 0x32f445f452d886a 0x43431545d98236 0x1d5453f8aeb0bb7)))) (q (q (q (w 0x6d46f3460d82ee 0x5dc3aa8a7f0c1a 0xbb417880148c1b 0x18360b6860d0d2b) (w 0x31ac00a825504f1 0x9e2353c16d0f16 0xb144548cbd144e 0x1a7430687ad02ee)) (q (w 0x2aa369c6a705de 0x1e166da87179aca 0x1e1465e8b530245 0x73402086d3128a) (w 0x5e40bb87550d4e 0x1d5453f46a78c1a 0x5f2369c6a702ee 0x359413680ab057a))) (q (q (w 0x1a9c3148db502f2 0x6b416681ad0c1a 0x20cc6f3417d8d4e 0x5b43c5817d18d6) (w 0x32f40bb86d30d4e 0x5f60bb86d31152 0xa04306c0410635 0x4743d046a785ae)) (q (w 0x1ea427e84fb1aca 0x1b4e020817d127a 0x1b4e369883f1979 0x7dc3c2c7d91879) (w 0x5f400a81d3039a 0x2e6a3fcc2550da6 0x2d54369817d0f0a 0x2bec0be8cbd0ff2))))) (q (q (q (q (w 0x1e165b986d30eaa 0x8c41648b970c55 0x32f43c2827f0da6 0x2b8c63a46d382fa) (w 0x169427e87168f0b 0x1b4c49e87a90f42 0x5f627d817d0082 0x1b4e14c829d0029)) (q (w 0x35431588a91111 0x1dea38bc17d019e 0x150458783bf0c9e 0x174c12b85a50f52) (w 0x1e843d584fd0c6e 0x9bc38b86bf09f6 0x193e369868102fa 0x52369cda70f7d))) (q (q (w 0x193e327829b053e 0x1c5c1668cbd0d4d 0x5f4137864f035a 0x176a353c2770c9f) (w 0x1bd416a86a702ee 0x358412b45db82fa 0x1ea427d87a10b4a 0x32741c38b4e8d4f)) (q (w 0x1dc0fb871783a6 0x13ec35380d9168a 0x8a437a864f0eaa 0x176c119817d04e6) (w 0xb4408282568d4f 0x9c3c281f68f7f 0x1e842d287bf1606 0x1ea46b084fd09f6)))) (q (q (q (w 0x18a410d822904e6 0x5f43aa86a7059a 0x280c22c8970804f 0x6d40db885902f2) (w 0xb2406d8a048d4f 0x7c413b82311606 0x9c0db81b50d4e 0x9e327817d0eaa)) (q (w 0x322435386f50c55 0x1ea20f8c64f02fa 0x1e163d081f1023a 0x1efe06980db0c55) (w 0x13ec0208cbd0f09 0x5f43df877b0ae2 0x1d5465b81f10f52 0x30da0f8c64f02fa))) (q (q (w 0xb2c5f089db04ba 0x5f43c5827302da 0x22a44a280270c9e 0x7c40da84fd000e) (w 0x165c47084d88597 0xb440e98015032e 0x9dc27d81f70452 0x22a403b89450596)) (q (w 0x9c327817d01b2 0x7c40da800f000e 0x1e162d28b568597 0x1e646b284fb0f42) (w 0x150c13b821b0f52 0x1b9a3dfc64f10b2 0x165c1bd80e91382 0x1e2c27e87bf0b32)))))) (q (q (q (q (q (w 0x9c16581f102fa 0x6d42ed40278c9e 0x9c0be827303e2 0x1c8c56687ae804f) (w 0x21740dc8a5881d3 0x7c60ff85d482fb 0x1d3a165c40f1425 0x1756193832b0972)) (q (w 0x89a2edc56f0039 0x89e1f883f307ae 0x1ea21ebc01d14ed 0x2f41f9464f8046) (w 0x79415a88048f7f 0x1c23fcc5c100de 0x2cc4514817861e 0x20ce10087f89057))) (q (q (w 0xc040f282b5114d 0x20ca422c2010b82 0x255c3be48338602 0x42c4a784389093) (w 0x21f64a9834a909f 0x13ec38488330ed9 0x1ea459e86c10e76 0x22266818a7309ba)) (q (w 0x1fd40ddc4fb0375 0x1972444c8891a06 0x1b043b6813301de 0x30044448381024e) (w 0x13744c040498092 0x203443e40ef87c6 0x3bc681487d8e66 0x340c43e85bb0b72)))) (q (q (q (w 0x10ea077c0490b4e 0x21f608a8d030986 0x45421c83e10b69 0x29ca43ec0ef10fa) (w 0xd2c27083850376 0x340c07782f710fa 0x1242d38733101a 0xbac279873881df)) (q (w 0x1cb436787310b5a 0x1c3c68a8da08377 0x241ea86df1776 0xd0419f87330b82) (w 0x34544a4870e85d7 0x109c55942f78b82 0x27417b8da1007a 0x6ec22982eb0296))) (q (q (w 0x45c2da89ad17da 0x1ccc40681110b9a 0xb5c0778341067e 0x340c08a843905ea) (w 0x348201ec0490b4e 0xf62dd803d024e 0x1f22088c0cb01e1 0x36840998d9f0412)) (q (w 0x17342e08dcb0262 0x169c68184dd0e72 0x1c3a0ddc03d0092 0x49c4d38d210556) (w 0x1ccc40685c1122e 0x15746e084a1067e 0x1ce407787f50376 0x169c681803d09ba))))) (q (q (w 0xcfc36f41bb8092 0x259c4f08dca8557 0x12546d085cd0b82 0x3bc1a082d705ea) (w 0x1242d38d03007a 0x6ec2dc81310376 0x1266038d9e807b 0xfb2077c5c913f9)) (q (w 0x234a0ddc5c100de 0x173457642eb850e 0xbd610085c11636 0xbde212842b1531) (w 0x2f5c2ae84e10925 0x173441543ed8546 0x4258b92 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1080962878159519856),(12,810742502202146832),(14,16241320050),(17,67078129066031),(18,62871485216815312027091079),(19,1080966727188471920),(21,118761685377159),(24,968375087236817043),(28,75263602025642968384438417),(30,9335142474671975383163),(32,129),(33,515043206896254624415253381260),(35,737844302235963931822813184038),(36,599219199377974954916003545168),(37,1171595),(44,14497112150),(45,14362787926),(46,4219246330294658328979492876402824),(51,2596440617272787531677230591893521),(56,10603716638),(62,95668115996815),(63,1026919683100868776),(66,1121515066753458342),(71,102158585702496302587871302),(73,75264635367604908268863682),(74,1094507213153018030),(75,626470808561476750534359187570),(83,76472970648196653763518603),(85,70376932425790),(93,117570471175457090184601610),(99,133052651946096),(110,65289927304997658451706002),(115,128654538801323),(116,9150675031732970725423),(119,1139478333810737208),(123,73147502307052189104947339),(125,945799357154975758),(135,35666521767923243276296206),(136,65289927187888124550250631),(140,355825057190502431),(142,576525631207858238),(143,118209916428351),(146,968383331963191431),(151,576527829425643582),(157,10994736881380184383498),(158,11289920815357093109778),(160,873790146729820294),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,14905419600110310195234),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(174,1026919682631073959),(178,14362820694),(180,10847144907794660253702),(181,10847144912192706764806),(190,599234010305928438636254216331),(191,1035927981531660455),(192,1035923583082487942),(193,8188248126),(196,2271889873848535090615370587144226),(200,126455515504777),(208,576527276918145079),(211,43433863757841),(213,13282196222757367775272),(221,4908647691791923629651853954113567),(222,12215238702),(223,1053937981860438154),(224,1053944578930204810),(229,1026919682966642856),(234,13959897239),(235,8929192506210756149362),(238,139104933011644),(239,8707655931444491026493),(241,1089998668676251814),(246,16711983319),(248,463914196019830801),(258,15089945614031377539106),(262,1040432681274720431),(265,1139547609418915918),(267,73450656103665879947215002),(268,977399330868134008),(270,136355683942519),(272,963870386419859479),(273,544983387358937119),(275,102158585702495751690698770),(284,837769598330101906),(285,450657931223581163911798767641),(286,1089971177462849682),(287,139101979762861),(288,1053959973032124502),(295,103916131229862),(296,914274159763513375),(299,10604200054),(303,128655343722619),(312,8929260077246053302334),(325,9297807599670978142223),(331,2434136757675242939008448914014232),(339,1253439),(340,136351858475160),(341,1026938926030594183),(344,66524144853009),(349,8412557571358597644445),(350,623997044361407791257462661287),(351,481918149437243418),(352,6604483876370390573082),(357,4464643538427195088921),(361,9335011884024395079727),(364,9298001285247925452954),(365,7158178965549248299142),(373,531454995955179545),(378,6899883991928593047566),(379,626472622208501129054533468313),(381,136354877857870),(382,9150422813659485626426),(388,9335174030106943537182),(389,4501275802401184669725),(390,247723820847513614),(394,360331405865377809),(395,136904768463029),(396,9335142491718163513391),(406,14497276099),(411,14499591248083033849922),(423,1058389347302252559),(426,807171061531995197648639942662),(431,69823878640316744065187990),(432,126457260597382),(434,1040449725516931207),(436,9187451427389522436113),(439,8966067986008321900678),(442,1026940025743884441),(443,1135044011537080521),(449,1486246156249423882),(453,128656552321162),(462,1121529914053157077),(463,43985767317574),(464,43985767317518),(465,43985767284750),(466,43435675926542),(468,563012082808250445),(469,56524034368044643432644747),(471,9335079424828693086347),(472,972895731106586825),(478,576529479699882046),(480,4746613740603850056077746822660248),(481,576493740806627345),(490,1089988771796639890),(491,73144735002669766718906399),(493,7545373322689643506665528953864244),(494,563012083009585169),(499,1135039057962598461),(501,531473140380483654),(502,5132066194896388955172599804371097),(503,531473140380483606),(504,531473140380385302),(505,531472590289027094),(506,851250702075691055),(508,14564253847),(509,481928594797748241),(521,9187505488733838868674),(522,8412692696941886718105),(530,553972993286725657),(531,9187505488733100589209),(532,1067465824313761971),(535,8855486620552029077654),(539,576527829425438775),(543,7583793199),(544,316948316615754797159429693465),(545,9335169523211801649346),(546,8744679993739030749206),(550,194621209395299),(551,100616656593031),(553,11677450286),(554,16242229475),(555,16242262243),(556,15705358563),(569,544997684231585830),(570,139104932954293),(572,75264635376620353927921863),(573,8597223194669492920498),(574,1121528812863414441),(583,626472622208523650349258932396),(584,968375087236694151),(593,1117024664621465800),(594,1117024664621465768),(595,1080992019110232232),(596,76473745663680669208240307),(597,98416089710726),(606,6752197464743073595422),(608,138554707361915),(610,968389930576674995),(611,15906463915),(620,15705194635),(621,2515288693821595256373964144181282),(623,126456051982414),(626,103912439152687),(629,544997684231659537),(631,1080994218401956012),(632,1135039063399170237),(646,1139540460647653546),(647,851282596235411611),(648,16712081624),(649,563014832325795902),(650,1135041812513890484),(653,37178822911735627877507110),(662,945858186933665938),(665,1089987120515678387),(671,1139544311555858619),(674,16309371093),(676,9150548947442186412184),(678,626472924366146514227314466984),(679,139104932561077),(682,4353895519991332724758),(687,9335169527061702738093),(688,1117027414004367540),(689,9298262528113656627335),(690,1135043461982617780),(701,12416114736),(704,38690090875724454735364144),(706,1035914781552861214),(713,76171477315281164491440278),(725,15053101678128404447290),(728,1067423488015138896),(731,76171514204273961841655988),(734,576529479363846173),(737,9039972015757404725309),(738,9187577558973267247304),(739,66524614721591),(741,1080990366620901488),(743,819734305005428752),(745,1117024664419229808),(746,128651048616003),(748,576493191654793245),(749,16241320039),(753,3800470679781707800623),(754,465521978325794411181817249814),(755,950361788171845811),(756,14315123789751604543522),(757,15089887040847405711394),(758,3318029),(759,14499591230488700059682),(760,14794739135668052885538),(761,9150620974244126236731),(762,14757953772949051621434),(763,13097638680887109738530),(764,12215107647),(765,3186983),(767,3186987),(769,783706608773414958),(770,391843957598208031),(771,711649014735487006),(772,14315123807345938333762),(773,3219829),(774,4161241144),(775,15052993570294320398402),(776,3318087),(777,3187019),(778,1040450275608092807),(779,3187027),(782,1035908187906162790),(783,3285347),(784,1089951383434608754),(785,222109000089699),(787,297137347494716231541116469282),(788,1094478076094898346),(789,1080944184179867760),(790,1116972981198831736),(792,139104932503731),(793,576522878871601199),(794,1053922586415644778),(795,1859759),(796,136355885244595),(797,9335147005214604058805),(798,9335137994166119309506),(802,122408203798455938494070850),(807,8929305062664120975407),(810,1117021365884346474),(820,684627416971264024),(837,918844286824349742),(842,9335133469124001595504),(847,1089950282312196145),(851,73449143452635238231269527),(852,14094393501),(867,6752292044734167334958),(868,139102516641946),(870,819735405792378934),(872,837749804301860922),(873,330785535063667934066914871226403603603481),(875,80273610948686),(877,963869287847886934),(879,8412683683695116361863),(880,100065357193279),(882,73450582442805770187129014),(883,963857191877664907),(884,118752558006342),(886,139104597450957),(888,1135006073687965820),(890,842273747041968275),(895,9335174029561080512725),(899,131953073193023),(907,329433212765955722828683625987119919546507),(919,9150548933144977547322),(932,8855274911783164182555),(953,806192165813674015),(954,1135007169910759478),(962,4353954082181329248306),(963,133056612311163),(966,8486470648443270512787),(977,13557522591),(984,55313890549845913808265230),(986,133605160050886),(987,95667176218673),(988,1116971880479072305),(989,9298280542513306992820),(990,2287612463763440263185),(991,4353823459647710224415),(992,4353895526037841174575),(993,576522878871601169),(994,9150404799263593185328),(995,12215238719),(997,69520134534379144305860742),(998,8633923006042299809964),(999,100617260548153),(1000,1080949679992578107),(1001,70372704059421),(1002,1974499),(1003,136354878636151),(1004,842273746773524627),(1005,136351656632407),(1006,136353804632183),(1007,136354878374007),(1008,126456051982423),(1009,70729023419964426476044302),(1010,12483674175),(1011,8965991420966902775942),(1012,968374535870169230),(1013,4353683833214512390166),(1014,1135043461982617785),(1015,508940845907787814),(1016,73450766964290252902662348),(1017,118211527385238),(1018,139103992914077),(1019,837771247731761298),(1020,37177383817969108942970911),(1021,1121523864993988761),(1022,1139547611231568050),(1023,616563963369094313988234461318),(1024,963850593868234838),(1025,68723436544017),(1026,70372771192880),(1027,1134987379708313724),(1028,136905506873549),(1029,107214867251356),(1030,195),(1031,2072805),(1032,1135043459901522039),(1033,136351656632398),(1034,963870386419589150),(1035,10603716663),(1036,1135024766056366199),(1037,1040432131183337622),(1038,1121530462063755417),(1039,1121496924475826326),(1040,16980418748),(1041,1117010367815278650),(1042,1117010365936230430),(1043,1116992773750186014),(1044,1139547611231617208),(1046,103366643761291),(1047,133606032556210),(1048,16309330098),(1049,4538407992325111668767),(1050,102815008735374),(1051,118761685704851),(1052,716150965162065966),(1053,7932924192900087103622),(1054,788217356300238987),(1055,842269348257251467),(1056,14430003350),(1057,1139547611231699122),(1058,554004880533348366),(1059,9335174030109896622264),(1060,73148498552791969252892686),(1061,1139547611231748312),(1062,972895730502393991),(1063,128655411232915),(1064,529886093737845497657051758606),(1065,75264524628593670855655618),(1066,9297983270298317709342),(1067,138548934582331),(1068,1094477526137757862),(1069,1035930179346415677),(1070,1058448728715944075),(1071,1139547061408899277),(1072,1135035759427665981),(1073,11678236735),(1074,9335174031209408151704),(1075,70372502667295),(1076,8929282592500579123370),(1077,8929278060856559296542),(1078,116560246309013),(1079,8855148803290707648554),(1080,216198623187427342),(1081,133056343752823),(1082,8486340030308973068315),(1083,16711983288),(1084,842274297670262931),(1085,842274297670213779),(1087,68723637944349),(1088,4722911482202070384665),(1089,1139540456687140895),(1090,136904567079064),(1091,846779546565034131),(1093,8412683687543608770754),(1094,10335936651),(1095,1080963975791575094),(1096,102816753819802),(1097,15771885707),(1098,42041744289247810449149895093815206023),(1099,1115127104774152607910333941118177508008804358),(1100,1135040161367302267),(1101,752166015869927494),(1102,1121521114201645228),(1103,1117021357562339383),(1104,819738704729284624),(1106,103912439267384),(1109,136349642858551),(1110,9150639005139001606187),(1111,8966158069546815512711),(1112,14094393503),(1113,38690090871222504912248857),(1115,819741997224288271),(1116,136351656902713),(1117,8120623152),(1118,101167351849095),(1120,7158178969948368552070),(1122,58639802135330033620893830),(1123,139104597450987),(1124,8855473083357954695207),(1125,133605830877331),(1126,118211057508499),(1127,576522878468743185),(1128,55011437963709049100222495),(1130,36574359754197344811474969),(1131,68723637968952),(1132,14429937811),(1133,16980476085),(1134,9335169527061367521492),(1135,136903225057464),(1136,1103514963975757970),(1137,16980082797),(1140,6899847980175011070000),(1141,102816283967647),(1142,1597594),(1143,9039481123398356762680),(1144,8633918497494601515146),(1145,72542264503368492023070774),(1146,131953073455153),(1147,131951059410991),(1148,76473745663674068514472104),(1149,9039481123398356893752),(1150,8929061901822569136274),(1151,614090803521065507914061922360),(1152,133605092835482),(1153,563012083009585200),(1154,38690090871222506590363704),(1155,1094478076094898315),(1156,4390834039735166820383),(1157,118211594494102),(1158,15772303499),(1159,1103501219409182857),(1160,1026940026482163906),(1161,851282596235452572),(1163,1121521666105114818),(1164,136351858401432),(1165,14429667475),(1166,136355683680375),(1167,1121528813870317752),(1169,136903694032953),(1170,544997684567400496),(1171,532372856547274895651708911754),(1172,68727396524094),(1173,68727597850686),(1174,576527828351696951),(1175,563012083009781840),(1176,8855473044873370222606),(1177,601702334265841999153923293240),(1178,9039454100151123853394),(1179,9335142502163591880850),(1180,1085492868750647490),(1181,9298280542513307254996),(1182,1094477526070509718),(1183,13758619787),(1184,12483674158),(1185,626472924439983059257326633074),(1186,1094477526070542490),(1187,8929061902373466005673),(1190,1139547061408858329),(1191,1053958323832209555),(1194,1040401890250571836),(1196,139104933011692),(1197,13758849163),(1198,1058457525413101722),(1199,133605160050838),(1200,15772262554),(1201,70372703993885),(1202,8254881848),(1204,136905573990569),(1205,6715263390866586460175),(1206,553991138517336086),(1207,6973675491067398676618),(1208,1094498968359362743),(1209,828762948898119827),(1212,136903627784342),(1213,128656954982594),(1214,8389091376),(1215,66524614721592),(1217,103366643826847),(1218,16376553667),(1219,563012083009732682),(1222,9187564044322335940742),(1223,1099011914909311159),(1224,116010826260627),(1225,70372771094545),(1226,1139513522210095258),(1227,3800425643785434161174),(1228,824251651682672790),(1230,95667712679960),(1231,100067236364351),(1232,544997684231815238),(1233,20106601897586841678289148997976522786),(1234,111605799575566),(1235,1121523865061089449),(1237,1139478333810728985),(1238,1139547061408858324),(1240,118761685926023),(1241,115454090272782),(1242,4612194984014522081328),(1243,129206979240051),(1244,8486475169637500256450),(1245,109413756493959),(1247,1121523315305275561),(1248,75264635363109006095343816),(1249,16711868624),(1250,8486331036855090659496),(1252,1139543212648210643),(1253,15906521293),(1254,1139544310817661106),(1255,66524614721561),(1256,133605831123122),(1257,15906570445),(1258,15772303565),(1259,9150548947442387714207),(1260,1080992019110232231),(1262,117109666349102),(1263,9298276039463033012434),(1264,576527276918145049),(1265,544999334170386520),(1266,9187514494833246404802),(1267,508950193568473105),(1268,8929188018558074085518),(1269,544983387359035423),(1271,75264635254961033997729862),(1273,73450729886136376067539078),(1274,1040450275608289415),(1275,70372435558425),(1277,4464643538427194843158),(1278,9334606510579572736056),(1279,1139540456217493560),(1280,1139544862251368652),(1281,116009685147786),(1282,8929278091646307811466),(1283,9298280542513911234761),(1285,133055269994698),(1286,8486475169637701583042),(1287,599233709070620246153230639242),(1290,810743601982406702),(1291,1139540456687255608),(1292,1094475876803010707),(1293,453131393819600685320202838042),(1295,16308740243),(1296,1026919682631098536),(1297,1139544854733766712),(1298,8486331036855090684078),(1300,626472924366164552816489201858),(1303,972895731106177177),(1304,14942785992609566883906),(1305,1139544311555875029),(1306,972895730301067417),(1307,1139544311555596466),(1308,1139544311555612853),(1309,7158165463545855164550),(1310,1139547611231781052),(1311,1040449725516685447),(1312,851282595832750218),(1313,15771844747),(1314,15772115083),(1315,1089999767047143628),(1316,76473192009122789901680778),(1317,9335146992017578877082),(1319,101713416011836),(1320,103366643826845),(1321,1135043461982617789),(1322,950324398467506198),(1323,1089975025887764626),(1325,8929066404872709161106),(1326,616567590663134074275762970824),(1327,1139540460647637147),(1328,1139544311555645621),(1329,616564265785070719723181252782),(1330,133056679297229),(1331,73148646126798443791212718),(1332,139104060137645),(1333,139103993028781),(1334,139104932552885),(1337,1090000867967975594),(1338,1139543762403958971),(1339,4722915986900672438303),(1340,7932924197298804809872),(1341,136903627743435),(1342,12550594707),(1343,58639839069354977142194310),(1344,139101979771053),(1345,8966176069101918019757),(1348,16980541613),(1349,76473745663674070997852354),(1350,1094478076094898330),(1352,73450729886136926427529384),(1353,1089970077414260850),(1354,76473745632148872733720770),(1355,133605092581515),(1356,626472622208501129054197973186),(1357,9335169523761154588851),(1358,76171514204273410609610896),(1359,1094503914618151051),(1360,1094493471136735379),(1361,1121529913046376658),(1363,115461406023859),(1365,139101979893948),(1366,1121523315305160857),(1367,4538295406734017486879),(1368,9187523509178924023992),(1371,1139547609419407541),(1372,508950193299922958),(1373,1139543760994525341),(1375,122105972402105120985464861),(1376,1058448728716075162),(1377,576522878670053393),(1378,15771090990),(1379,576522878871633937),(1381,136351656296505),(1382,66528037232687),(1384,102816485294234),(1385,9150404814659709632569),(1386,139100771664029),(1387,133605831155925),(1388,129204830912566),(1389,8929066404873044705419),(1390,16980025523),(1392,1094478076094660755),(1394,16979992749),(1395,73450582312183234219262006),(1396,1121529913046163637),(1397,103366643761299),(1399,752135225852944398),(1400,1103514961828012178),(1402,1094477526070542475),(1403,4501487493026295537711),(1404,576494841190866969),(1405,58639802162356030840946826),(1406,1135011021960085660),(1407,133056611442766),(1408,6899906535768877908119),(1409,873796744135131270),(1410,576522878737178641),(1411,4353949574183386660902),(1412,1035946125889290383),(1413,1035946125889290374),(1414,1035946124077326470),(1415,133605831139506),(1416,133605831139509),(1417,8966135551548611543186),(1418,62126098341913),(1419,68727060520977),(1420,9039481123396276125721),(1421,103912439685167),(1422,1116992772810154000),(1423,1094498968694874259),(1424,968361341193633816),(1425,15502655534),(1426,74962145536684829408034968),(1427,783706608773414975),(1428,11031603344631304355874),(1430,128107534688406),(1431,508950193568358414),(1432,9187577545776375971992),(1433,599232499111764944048062873743),(1434,62125561430030),(1435,16175177944),(1436,544983389170819097),(1437,116009148244110),(1439,824246153117778006),(1440,963870386017198219),(1441,139104597450968),(1443,1139544862318305491),(1444,576494841190801425),(1445,1237139),(1446,136904768684089),(1447,329433212765955727362229236515525383831691),(1452,9335174031210079281335),(1453,139104597401805),(1454,9335174031210683580598),(1455,62129386938385),(1456,508950193300037649),(1457,6862900443333498814522),(1458,711647911263723535),(1459,86871082655759),(1460,9039994584887798784146),(1461,1121496924475957398),(1462,463918595744325646),(1463,4722875446807444717585),(1464,12013748371),(1465,103366643761311),(1466,134156727894231),(1468,396364601467789343),(1469,837768498281513018),(1470,810742502202261534),(1471,9187455916698049331334),(1472,824246153117777944),(1473,12416393279),(1474,4722875446807444709393),(1475,824256600088977543),(1476,810742502202212376),(1477,4353895526038982221862),(1478,8486321992267675230262),(1479,76473192009125538680692874),(1480,76473487157030168680571050),(1481,1067481768238899372),(1482,10336002195),(1483,788217356300238983),(1485,833262149740863630),(1486,126456051843135),(1487,819754099772031039),(1488,968374535870177414),(1489,1099011912761753775),(1490,626470808745980219519321866386),(1491,968389380350853254),(1492,8966153565944704819334),(1493,563012083009576977),(1494,75264598406562216347639958),(1495,968370137823658119),(1496,950362337122140307),(1497,100065222320144),(1498,968376735967305887),(1499,128655075131455),(1500,7932924197847889428614),(1501,968374537145409671),(1502,810743601982406719),(1503,8744783630964809621698),(1504,968376735967207559),(1505,127004197077022),(1506,6494042137350181625991),(1507,788223404620783751),(1508,1026937277300359313),(1509,73450582438251033201696794),(1510,15771869323),(1511,544997684567400495),(1515,1139547610761617589),(1516,1085492869019107522),(1517,9297996769549978296335),(1518,76171181775508933366448175),(1519,1053941280395296874),(1520,76472970648196653763477643),(1521,139104596992181),(1523,139104932790453),(1524,9150404799260976144438),(1525,599232500181689616621871988886),(1526,134704335896755),(1528,131955691233424),(1529,131955691249808),(1532,6752183951195412414550),(1533,102814740168782),(1534,8597218685024632193218),(1537,1058445978594369566),(1538,7932942225441410891910),(1539,576522881958805521),(1541,1121514518809747640),(1542,35667554911710304667295782),(1543,58639839069350577686372486),(1545,9334899248403306905648),(1546,1135039059975954544),(1547,1139547609419653304),(1548,9335115453075754942620),(1549,15705194700),(1550,115462412714159),(1552,4353895520541424107599),(1554,7583760431),(1555,1080994218401956011),(1556,9298276039463032750258),(1557,73146875099735434166681735),(1558,100067303096374),(1559,16174759999),(1560,606663766124940578133015445646),(1561,1135033558256771143),(1562,98967590600782),(1564,133605830647955),(1565,1466515),(1567,9298276032309361516649),(1568,1099011915244781735),(1570,58639691477383589835980938),(1571,1035927975088218151),(1572,9150675058121249792105),(1573,9150639029324163661929),(1574,1139544858627047580),(1575,1116991675178483832),(1576,107214665932886),(1577,968374537145278527),(1578,9150688575523980214422),(1579,549472143847800858),(1580,103366643605651),(1581,968375087236792473),(1582,76171477315281164759933111),(1583,623996742166819330510323900585),(1584,36573806464478319221088278),(1587,481917598943272974),(1588,124806650757288),(1589,8412557571359201657000),(1591,1135041812513841332),(1592,1089950282312196177),(1595,1139547611231748280),(1596,15705333935),(1597,9150548930945954291766),(1599,133605160050823),(1600,13557522589),(1601,133605831139445),(1603,136355683164238),(1604,1094477526137757831),(1605,68915671629080378624761991),(1606,102815746203699),(1607,1089950282311655439),(1608,391232578466561740325857394718),(1609,128655343706227),(1610,76168156315814517358854174),(1612,963870386016215063),(1613,1094498966681591986),(1614,13557522571),(1615,7896044219949998620695),(1616,265738769448386574),(1617,1035926881885814886),(1618,3947868970543292342289),(1619,9150620988537844391975),(1620,16309215386),(1621,133605092892873),(1622,355825057190371342),(1623,391843957598109727),(1624,549472143847866394),(1625,6973445782741082112047),(1626,3800421135787424604191),(1628,355810761995763743),(1629,576491541783371793),(1630,1294399),(1632,133056813514957),(1634,4501275802401721540637),(1635,1089999763288317982),(1636,16711983320),(1638,623996742166607659126263726214),(1640,1099011913835569335),(1641,124806113878154),(1642,76473745659147929033007250),(1644,1139539910891790493),(1645,6863017558368784269427),(1646,8634098644228005576842),(1647,1121529912375025817),(1649,129205234262155),(1650,16308986003),(1651,1135039063197180016),(1652,136905573728409),(1654,126458199982199),(1655,70372771102767),(1658,1117019162029252638),(1659,9335174031210683621558),(1660,75264229480686291741327529),(1661,62126568177712),(1663,126456051982451),(1664,8633913994994351669371),(1665,133056611958907),(1666,1089999767046414422),(1667,138554170097787),(1668,128655343706190),(1670,9150639005135377129515),(1671,1117021362931589240),(1672,1053944577990287390),(1674,70372771160089),(1675,1053968769125146726),(1676,1053944579600900150),(1677,8855491099955487432747),(1678,1135035759562022942),(1679,837756396002205711),(1680,1089973375009251358),(1681,9297996781647895527547),(1682,138554706968699),(1683,1116994974384054330),(1684,136353804116046),(1686,1117024661198004336),(1687,8855473044873370263623),(1688,1135033564296872055),(1689,1117024663345487984),(1693,1080992565912625264),(1694,35667112104275346087731225),(1695,8965959893569615552647),(1696,8486470663287348846742),(1697,9298276039463033053394),(1699,8523418197380820164758),(1700,1117019163908300858),(1701,15705333927),(1702,1022435325195247754),(1703,136355684073591),(1704,72544072590572630381633702),(1705,1116971880411979792),(1711,1117024656970113136),(1713,1080990362393010288),(1716,4501487472134567878682),(1717,5111783787408652625982233968566452),(1719,127003794472984),(1720,9297969755651815989363),(1721,1135024762096869462),(1722,963857189662777374),(1723,1053968771004162154),(1724,1080990368768385136),(1725,1035945572509343772),(1726,131957100691503),(1727,69822624248208381566926986),(1728,133605092483211),(1732,62126568177711),(1733,70372502659089),(1734,463901001410535438),(1735,576493741410746415),(1736,7158160953350030549130),(1737,9335147007963584700620),(1738,1067478468093370536),(1741,9298194943326745714759),(1742,1053921486031511568),(1744,1089973374606598168),(1745,1053944577587634200),(1746,4169428079254035488785),(1749,4169428079254035374094),(1750,8634040080387332194393),(1751,7158178974346951868550),(1752,9297843626821280489496),(1753,1135039055748030576),(1754,1135040163111460976),(1755,1135043453794582643),(1756,7932942225442484772927),(1757,73450914547256638903484610),(1758,16309215434),(1759,139102315454652),(1760,8929061900173704495227),(1761,1035930177131929702),(1762,1080966173405634672),(1763,1090003063702249584),(1764,1116994970424639603),(1766,74962034856206089942163545),(1767,3947959048583220944913),(1768,968376736571383955),(1769,66528037167129),(1770,1035946124077424774),(1771,9298276039460415529135),(1772,1080990368030638219),(1773,8929174493463661822102),(1774,11476877451),(1775,1094477526070411403),(1776,846779546565034118),(1777,102816284008587),(1778,1094477526070583435),(1780,1080966725309087856),(1782,102262836715598),(1784,74961887160654662267519095),(1785,7932924206644854997131),(1786,9150427321111833264248),(1787,8966153571994233585811),(1788,576527280542244889),(1789,6936818045461095202950),(1790,5132029044302060292531397067882630),(1793,1089999762885664792),(1794,1089999768120156262),(1795,851282596570955932),(1796,138546720129083),(1797,8412692694742863511746),(1798,10670948376),(1803,76171477315281164759916679),(1806,8855148807692713582622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37a249c5e11609 0x125628a841919d2 0x1af2255c2310955 0x10443986c1023a) (w 0x21cc12b411d997a 0x1b3e65e886e8a2b 0x16623e4cc910d7d 0x20ae63783d507be)) (q (w 0x1a0a437c2011205 0x7243ec6870b3e 0x228e05588898ae2 0x32f402084d30ef2) (w 0x1bf2453c0410a0e 0x21cc444820109fa 0x32f402088a70156 0x8cc451877a9113))) (q (q (w 0x35465e804101b6 0x228c3c048a78956 0x32f402088a71112 0x130425580db01aa) (w 0x9bc11987bb0916 0x8fc51448898452 0x78c24d84990016 0x2a9c6df48a9801a)) (q (w 0x22fe1a283d5116b 0x22fc48b86ff148d 0x8c411988891152 0x36c00682730452) (w 0x12ac1378877005e 0xd2c46f84469113 0x21dc00689170dfe 0xe4c43448a994ca)))) (q (q (q (w 0x10444c80aa90d3 0x13e44548873197a 0x12ac06a80db1112 0x145245fc26f0466) (w 0x222411980db09f2 0x36d2461c4ab01aa 0x32f422988c30402 0x222427d84f91152)) (q (w 0x9bc11980d501b6 0x80435f48c38956 0x22a46da88a691a7 0x13e411984ab01b6) (w 0x230c285826f1112 0x22fc48b8447074e 0x13e445487bb0916 0x3411482331112))) (q (q (w 0x104137887701b6 0x16dc28a48898956 0x36c11482330982 0x13cc25580d504de) (w 0x85409b45159112 0x163403f82f30a2e 0x139c376823f0b76 0x21dc42389170c7a)) (q (w 0x35406488890a2a 0x9bc11484ab001a 0xd4451881488957 0xefc0b183fd0826) (w 0x1acc1b083d90a96 0x14bc2378471023a 0x114c279886b0a56 0x1fc2ed81c309ee))))) (q (q (q (q (w 0x122c24e849f0d76 0x1eec2db88550d8a 0x4c00382290436 0x1a9413788770956) (w 0x1b0403886b70d5e 0x5441d7411d8466 0x12ac08e83090387 0x70a08ec26f10ee)) (q (w 0x106443941c390ee 0x43447443af88fa 0xf6602081e5033e 0x196432e87850cad) (w 0x7e410a83d900c2 0xed428b4215997a 0x3ac487803f09ce 0x85201fc19d06fa))) (q (q (w 0xfc1088453075e 0x127c23e85970a86 0x8cc10d81c300fe 0x4c00382730452) (w 0x47413788770956 0xfe27984f5197a 0x3ae209842701bd 0x8c425580070929)) (q (w 0x8a41378233007e 0x1044f28270823b 0x13cc260849d197a 0x4c08e859918de) (w 0x8a401f85b70f76 0xfe255826f0466 0x1a6432b82e90785 0x10e208ec0410f3e)))) (q (q (q (w 0x8c441581c3820a 0x8a4255803f01b2 0x2aa108c23304de 0x2da42cb4215860a) (w 0x36410880a7093e 0x8c41198877007e 0x85201fc4ab04de 0x8c38442118082)) (q (w 0x20ac45842158f52 0x21dc6ec87ff014e 0x9cc13782290462 0x290c22b803f000e) (w 0x8cc06c8c9d020a 0x74c5a742718956 0x32741c382710756 0x4145218dfb111a))) (q (q (w 0x8a4118823301b2 0x9c601f84ab000e 0x3aa025c04b0955 0x1fc0cb859b12b6) (w 0x29fc02583ab03a6 0x1c1148231021a 0x21dc13884ab0026 0x218c229404b84de)) (q (w 0x13fa025c2710096 0x16ec2c684e103c6 0x1c07583f90b72 0x26fc27f41978026) (w 0x21dc11484ed00fe 0x9bc01f804b03c2 0x78c613882c83c7 0x21dc02581e1032e)))))) (q (q (q (q (q (w 0x9cc255803f04e2 0x78e13782330462 0x29ac2708cf900fd 0x166c00985bb03c6) (w 0x8a40cb85990ab6 0x9c443b804b03c2 0x8c413984ab007e 0x13fa0cbc26f0466)) (q (w 0xfc02581e10936 0x65c114826f0f76 0x6c441641978466 0x12ac114819700fe) (w 0x12ac671826f10ee 0x141c1f3831c832f 0xdf610087ac83c7 0x31ba1d5c2010ed5))) (q (q (w 0x3ac4df859917c2 0x256c522843909fe 0x8a443b8013000e 0x12c0f08197058a) (w 0x9bc255803f04e2 0x305a01fc2330462 0xf0c32b404b8846 0x2aa075c0410d76)) (q (w 0x168c3cf41979a0e 0xdac31342718e6a 0x63c4488a2086d7 0xed61d3886e875f) (w 0xf66150842d0b35 0x23c21f3c4f50e41 0xc1437d43f99bba 0x125618187148847)))) (q (q (q (w 0x1e40fa87d90dad 0x1c4180872d106a 0x20d224ec4950846 0x784038849d1072) (w 0x1276180872d0846 0x13dc53f824f0e2d 0x36e43a184fb03ee 0x1cb40da8105128a)) (q (w 0x33c36b88390602 0x78424a849d01aa 0x6d458080710846 0x35406786d7020a) (w 0x108c24a872d093a 0x32f2038c30100e2 0x16ea038c0710236 0x12044ec442383a2))) (q (q (w 0x125601f827c8903 0x145c2c784231851 0x14ec31481d10396 0x72e1198151138a) (w 0x74c28b858f1851 0x27140e581db05e2 0x72e119853b02a2 0x66461485b30a2d)) (q (w 0x65629d8195053e 0xbfc5ec812716fd 0x64c28b85b318be 0x322442c8279144a) (w 0x72c3e68c35032a 0x13d46fb809509e6 0x274449c853b09ee 0x1d0c3b282330faa))))) (q (q (q (q (w 0x6660148d3e832b 0x72e37a81cd18b1 0xebc24ecc69105d 0x63c1198945039a) (w 0xcc44b844ab84aa 0x316428ac143028e 0x334c4b8452b8c52 0x3c37a809d0396)) (q (w 0x9fc2558a8c8a5f 0x27ca255c23304f2 0x12ac61c8637090a 0x8cc004852f04fe) (w 0x18a410083f48a5f 0x114c22c84cb0ed6 0x1040388637090a 0x9fc13c8281032a))) (q (q (w 0x133c27f43f58466 0x12ac16381db0866 0x1194005817b12e2 0x9e40c7853b04b2) (w 0x13fa265c23304fe 0x5ec00584cb1506 0x964232827f031e 0x132e11982790a76)) (q (w 0x12ac297819505b6 0xfd44b8833104fe 0x5dc5fd42db8466 0x8cc13f84ab05b6) (w 0x2fec1408c8885b7 0xb640208071114a 0x55c178823305de 0x2e8c620818085df)))) (q (q (q (w 0x54c12e824f130a 0x152e6ef851487eb 0x14bc36b458d928a 0x1636297858d021a) (w 0x30d414f897f0edd 0x1634644828104aa 0xbbe03882d705de 0x2ac6eb89ab0edd)) (q (w 0x9642ba8a21053e 0x1d9c3b286750ec2 0x1c427e81ad1746 0x3431482330082) (w 0x14ac06d80c91912 0x163616d82ef120e 0x24641568cd31935 0x114c319876a8b1f))) (q (q (w 0x14ac64482810b1a 0x65416d82ef120e 0x2fe216dc04100e2 0x2cb442689a717c2) (w 0xbbe1f4834b0826 0xbba2c6caab0875 0x16e2177c231007e 0x1b2416782290ac2)) (q (w 0x283a2d9ca8d0982 0x16cc1778de1000e 0x1e1c47686c90b1a 0xb4454682cf0982) (w 0x21b40c880f085df 0xa842138abb04fa 0x172469e40f1807e 0x306c1f08a468323))))))) (q (q (q (q (q (q (w 0x2b7411e458d90be 0x16de02a8a490b67 0x4243d1894f14b6 0x253c2db46279162) (w 0x2e422dbc4390876 0x189c260463382ae 0x2f62313cd0309ee 0xf1442f863d9222)) (q (w 0x3643f48b090d93 0xc6459b46fb8eae 0xe1c523858d0b6a 0x1e1c37d8a05193a) (w 0x213c27a85cd08a6 0x1304084862709ee 0x22f46ea46fb9a06 0xc644588a670fd2))) (q (q (w 0x2a4c37d847d053e 0x189c17782ed05e2 0x114c2608d030212 0x189e27a85cd09ee) (w 0x256c13e8c8b0c41 0x11f414f841307ee 0x1e1c17782f11526 0x29b427b884f0eae)) (q (w 0x1bee21c8d030982 0x130437d85b714b5 0x16de68184f7109e 0x197431980391525) (w 0x7fc0cf84210196 0x10940f381e90d06 0xe62e6872302ce 0x2134549894314d1)))) (q (q (q (w 0x9d237dca6d08fa 0x164417882c51916 0x104c27386ed0b76 0x188401c81d70df6) (w 0x16dc07f810d015a 0x38143ab878714da 0x1bc681884f09ea 0x114c57f8627198e)) (q (w 0xe626085cd09ee 0x28320ebc10d0c41 0x1d5c01c83410632 0x13d42e684f708a6) (w 0x24dc07d40398982 0xd0452345b79286 0x13042db86fb867e 0x331c0378d03109e))) (q (q (w 0x173427b84530c4e 0x2bfc01c8d0506a6 0x3ea2dbc4f51c0a 0xd4c2db831914ce) (w 0x340c26080391a0a 0x331c03784f51c0a 0x13dc2298aff0c4e 0x382c07d40398b9a)) (q (w 0x1e1c26086fb10be 0x189c663806f0eae 0xe42e684f708a6 0x381457f8d0506a6) (w 0x16345a1431989ea 0xc6601c84c10632 0x16de42f888b1835 0x16dc19f83410c79))))) (q (q (q (q (w 0x1e1c3ab83190072 0x80443840398982 0x122424c80e88633 0x98401c87a908ae) (w 0x57c0b38e0506b6 0xc6601c87a90632 0xc641adc06f15fd 0x6b40f5805c8633)) (q (w 0xd407f833f0772 0x197416782cd00e6 0x3454467821b05ae 0x17242e082eb050e) (w 0x340c00380390f52 0xcfc3c386df1c06 0x1762e6831908a6 0xc66613863309dd))) (q (q (w 0x176130805d00b5 0x1741f4833f148d 0x2444426405d8682 0x1e1c02e87230df6) (w 0x13fa02ec33f0eae 0x48c03c8a05112a 0x424004800701aa 0x6fc0ab823c8c4f)) (q (w 0x18ce00480071492 0x296c3198bb51409 0x17436081090c4e 0x340c3c384c10682) (w 0x17600480070072 0xc643d78289142d 0xe42e685c11452 0x1d5c260878700ba)))) (q (q (q (w 0x1302313cd030e46 0x2f1c549463d935a 0x16ec36fc2f1058e 0x197431e8bd70df7) (w 0x22c41c08cc713ce 0xf545058aff140a 0x340c31383451982 0x2400380390f52)) (q (w 0x80444146278982 0x33041ea88b1198e 0x1ea468185c1068a 0x18f626080090072) (w 0x24084863314b5 0x18f451480e88c67 0x1ea42e6862708a6 0x13043c3805d0072))) (q (q (w 0x335417a46278eae 0x1ea468184c101d2 0x114c004835b0072 0x340c3198cc70b9a) (w 0x29ec2b040e98982 0x241a28af1132a 0x130421d83950b6a 0x23ea1adcd030c4e)) (q (w 0xa2427e85b91892 0x17041768a6d0f5e 0x130401c87a90b92 0x18f668180e90e46) (w 0xb5c36f869f0639 0x17342e085b90d3f 0x130401c87a90ac2 0x18f4681834501d2)))))) (q (q (q (q (q (w 0xe644e146df86b6 0x18f436f869f0b76 0xe43d485cd0b82 0xd6c07486270982) (w 0xf1460e435b9a06 0x189c074835b0696 0x3a63ab878700ba 0x15844d684290b71)) (q (w 0xd6e5dd8229068a 0xd6c14f823f1525 0x36c5dd8afb0452 0x3a43ab84c1000e) (w 0x236c37d435b9a06 0xe0466389e70cba 0x28146608a0b0212 0xe43d4834506b6))) (q (q (w 0x340c2608009000e 0xf145d2435b95fe 0x2401c834b1836 0x1d5c260878700ba) (w 0x354413e435b86b6 0x13fc4fa817b06ba 0x1bc17a439981b6 0x16ec66382c50853)) (q (w 0xe645028cc10212 0xe43d4845715fe 0x3a42608009000e 0x17341ad84531a06) (w 0x1ea41698c1a81d3 0xd2c2e6835b08a6 0x1e1c3ab805d01d2 0x188202ec4c10072)))) (q (q (q (w 0x18e416a40e9971e 0x10ec4ad80551402 0xbba169c10d0872 0xe43d485c11636) (w 0x1740f080e9021a 0x39a074c4c11a06 0xd6e0078a5b0362 0x340c1ad884f0c41)) (q (w 0x3a607481e100ba 0x3a40ebc10b03ad 0x28a2074c05d1a06 0x18e4500435b92b6) (w 0x13c5cd827d007e 0x5b426c895b0876 0x2b6c0da8be105aa 0x75c01c87870982))) (q (q (w 0x1734074845300ba 0x1efc66343999a06 0x38140f983531676 0x34141df85c909fa) (w 0x2dac39182d511b2 0xbc44ca8a93013a 0x3a422984c1059e 0x188421c80a30b9a)) (q (w 0x1740eb839915fe 0x26541e585611a06 0xe6431084390146 0x340c02e81d70982) (w 0x280466085b4813b 0x236401c84c1013a 0x1741cc86211a06 0x16ec6608a468073))))) (q (q (q (q (w 0x16e202ec5b90ab6 0x16e4260409d8ab6 0x75e24a827681d3 0x23821ccc00f171d) (w 0x28ec26c895b0826 0x64c2cd85970732 0xa7c0eb816d1916 0xbc45ef87510f0e)) (q (w 0x130417680390b4a 0x16345a341939a06 0x4341698a470872 0x13040c98c9d070e) (w 0x1b2421c43cb9a06 0x1e1c26083cb05a6 0x64c01c85a50ea2 0x380a24acd03021a))) (q (q (w 0x12540a5844f13c2 0xb5c3a885cd0b82 0x1e9417682f117be 0xe6401c85a50326) (w 0x380a1ccc4c11a06 0xf1421c4495939e 0x17342e089e08b1b 0x16940c987a505ae)) (q (w 0x3344cc45978072 0xe640b685970cfe 0xe42d282f117be 0xe6668184c105da) (w 0xf2c227887b0295 0x2f7c14e83990ea2 0xbb401c85a505e2 0x173424a8d030982)))) (q (q (q (w 0x16940c987a505ae 0x170457c41938072 0x64c38f82d70b9a 0x37f21ccc0390b4a) (w 0x22c43d1894f01ee 0x2e4a07bc1090c66 0xbc420d85b513a6 0x17342e387a48797)) (q (w 0x16940c9871f05ae 0x2b408844958072 0x66c1ad88d90c6a 0x13f427b86ff0942) (w 0xbcc3a884210ff6 0xbb41788bdf054a 0x4462e08992815b 0x2f41a9806310a1))) (q (q (w 0x114c0568d050ed2 0x4ac1d38cc70222 0x2ab422386591c0a 0x173424a842d026a) (w 0x2f7c16b87870b92 0x340c26082ed05e2 0xe6433f81930e3e 0x43a088c0390b4a)) (q (w 0x2fc2087c5c906a6 0x2b42b083410b6e 0x1e1c087805b0796 0x1c7c68182ed0ea2) (w 0x16941cc867f0326 0x44420484470072 0xe42d287690982 0x17342e081a0815b)))))))) (q (q (q (q (q (q (q (w 0xe6409a867e8337 0x1e920d0c0390b4a 0x2b4702819b155a 0xbc45ef82d70342) (w 0x1c7c2608d0305da 0x16941cc867f0326 0x2b608884090072 0x4d432c80630ed1)) (q (w 0x16941cc867f015a 0x4ac66340ad8072 0x16941cc867f015a 0xf0c66340ad8072) (w 0x170409a80f70cb2 0x114c0c982d70ea2 0xbb41cc867f015a 0x130401c85a51a06))) (q (q (w 0x35409140ad8b9a 0x44608480f780f2 0x9d40648df91c05 0x16e43d2854304b2) (w 0x5dc26085c10a9e 0x55c3e68bbb1a0a 0xb3c086810b0c6a 0xe42d28d03015a)) (q (w 0x110428e88808327 0x17047018dad052a 0xe42d285c90b9a 0x34146818109198e) (w 0x5c414e82748337 0x36542dd41a18192 0x18d416681a104eb 0x686167810d0216)))) (q (q (q (w 0x340c05682750599 0x1e921adc4c10f0e 0x2dac3e689270336 0x1d441ad815102e2) (w 0x4340858635059a 0x2b40c981a1059e 0x1e1c68180390b4a 0x1743d2435b8982)) (q (w 0x6841ad80db0336 0x42c08686350326 0x16943c384c1059e 0x64e68180ad0072) (w 0xfc3d2819b05dd 0xe42d28d0301b6 0x340a0d0c193015a 0x16e21adc0ad05de))) (q (q (w 0x1e941ad819b18aa 0x2b401c85a50982 0x68468181930452 0xd2c209884c8337) (w 0x5c414f81d68343 0x27454081a086b7 0xd6c5ef805d0343 0x1d443c384c10336)) (q (w 0x8a405680390b4a 0x3c20cdcd030326 0x2bec5ef817b1502 0x1d4404e835b03ae) (w 0x3c606480070452 0x1e844f1848d0a35 0x57c0bd855f1c0a 0x1724227827d17be))))) (q (q (q (q (w 0x1e9406480ad0982 0xa0407880390b4a 0x1e1c01c85a50336 0x2b468181930452) (w 0x150c07443998982 0x17242e087a50b12 0x3a605680390b4a 0xe6407482a101e1)) (q (w 0x2b401c85a50f0e 0x130468181930336 0x274c31c897a81d3 0x13042dd85b900ba) (w 0x2b401c85a50ea2 0x17607484090326 0x16e45ef81a118a9 0x66c064805d089e))) (q (q (w 0x16943a887870982 0x64c11480ad0072 0x434177405d9a06 0x64c118805d0c6a) (w 0x2b401c85a51a06 0x22e44fe87a480bb 0x1724204841b0832 0xe42d2805d0982)) (q (w 0xf145ec831881d3 0x17407489d312f6 0x1d440568d030b76 0x13043c380390b4a) (w 0x2384660897a81d3 0x1694085875101d2 0x16e468185bb0072 0x16ca01cc4c1015a)))) (q (q (q (w 0xe421c82cf0146 0x1740568d030982 0xa6c14c858e8073 0xe4314890702a6) (w 0x2b6353827880bb 0xe431487cd00ba 0x32241fa405d82ae 0x17601c805d04aa)) (q (w 0x2592074c2c707f1 0x42c31a8c890502 0x3a44a282d7021a 0x43431a40e98072) (w 0xe464482790dea 0x74c5ef40f1858e 0x6640bb8b9b03ee 0x3c4086810b0c6a))) (q (q (w 0x3a402e8039058e 0x251452786a681e3 0xb5c07480f10956 0x3a601c85cd0b82) (w 0x1de46d686d30d79 0x249c3d2867f1b22 0x5b414f829d127a 0x17040d680ad17be)) (q (w 0x1743a885c90b9a 0xe40748629120e 0x3fc43f869a815b 0x17341568a3d0f4e) (w 0x14ac06482810072 0x3c601c8907151a 0x17340f4806f0ed1 0x3c449e815f033e)))))) (q (q (q (q (q (w 0x1f340a8862903a2 0x3a42e680ad08a6 0x1af202ec03900ba 0x3a4546805d0212) (w 0x14ac13c405d8072 0x3a4483805d1912 0x241c295405d8072 0x1bd40e581be815b)) (q (w 0x25c422c814702f2 0x3774074c0391406 0x322405682c710b2 0x3a457a803904f2) (w 0xe4644885904f2 0x18a416b896481d3 0x3c607482810072 0x6fc378829f1bad))) (q (q (w 0xeec0444179800e 0x114c65d8bdd0cc2 0x7e40bc81cf035a 0xa042e685c1063e) (w 0x22668e80390332 0x2240a9829b0b1d 0x3a402e85a101fe 0x32401c800701e2)) (q (w 0x6fa044c0d50042 0x1c0ab8a370c6e 0xcfc59241938072 0x13dc2dd819b89de) (w 0x1c0df863713a2 0xb1c04480c90072 0x3a448c80f101b6 0x118c6ca41a18192)))) (q (q (q (w 0x64c0d0835b147a 0x3c401c82c70112 0x10ec2a4838a8113 0x5e431b89d11086) (w 0x2a3444888f1039a 0x1c06d80c90112 0x3a402e85a10072 0x14bc28a408981e2)) (q (w 0x3c401c8089036a 0x23c454b86e682f3 0x2b407882c702f2 0x28820bcc0390112) (w 0x33c2a54193893a 0x64c14e82c702f2 0x2240568255039a 0x226074803901e2))) (q (q (w 0x164c2c885110995 0x5dc0bd84590a76 0x1d7c086810b0282 0x24f4074805d0b42) (w 0x17601c80890956 0x18a2078cc250d7d 0x50400582f104ea 0x14ec530833108ca)) (q (w 0x4340858cdd12e2 0x22449e818f0956 0x17602e80e90072 0x341c01c8d4b1085) (w 0x2c64620408980ba 0x170414a80d902ca 0x343c13c80c51b46 0x17401c82770112))))) (q (q (q (q (w 0x116458c853a81d3 0x224687829501d2 0x36406281651b46 0x170401c827704f2) (w 0x352c51b40e980ba 0xe4683818f055a 0x38c2be80e900ba 0xfbc1df893282f3)) (q (w 0x59407482810b92 0xe40bc827f01b2 0x2f8a0bcc05d0b82 0x9fc0c782ad0ab2) (w 0x3a401c805d1a0e 0x3646e6817881d3 0x17407180e90162 0x351c22c40e98afa))) (q (q (w 0x368a0bccb0f079a 0x3a602e80e90256 0x5940c7c40907dd 0xefc1e680b11096) (w 0x116429e827f08ee 0x343c42185510112 0x341c01c85c901d2 0x2d44b6408980ba)) (q (w 0x15442c48d0e816b 0xefc074c53d0a86 0xe42e485c1016a 0x1740448d111a0e) (w 0x5941e680e88343 0xe42e485c10342 0xa0402e8da31a0e 0x31fc26c814681d3)))) (q (q (q (w 0xe458783cd1542 0x1544544889c8397 0x10240e58dcd1086 0x174683803901d2) (w 0x210c23d845881d3 0x341c01c827598ee 0x682074c0e900ba 0x368c1208dcd052a)) (q (w 0x68602e80e91a1e 0x90629e840911dd 0xa540d083cd0396 0x17242e080e91a1e) (w 0x3a602e8da30072 0x341c01c82a104e9 0x14f20d0c0e900ba 0x9da0e5c5570792))) (q (q (w 0x196213ac459090a 0x25ea177c64b0b52 0xe419f8a010a62 0x13b44ff43198666) (w 0xe6622f83330696 0xe642158bd90631 0x340422f83330b9a 0x9d4140829d0532)) (q (w 0x68468780390396 0x9d602e8d0701d2 0x34ec68b82811209 0x170427b881b04f2) (w 0x150c0d08d0f0b92 0x17401c82750a76 0xe662e483ea8633 0x17242e087cf0b11))))))) (q (q (q (q (q (q (w 0x32ec5e482ee8797 0x22468882790502 0x14ec2328d070396 0xe413a85410662) (w 0xc64229805d0b82 0x10241e543198b9a 0x150c0d08d0f088e 0x17401c82750a76)) (q (w 0xb5c60941a18632 0xbbc69d82090926 0x7541d38bc91272 0x22468885c10342) (w 0x17468381cb01d2 0x1504198853b08ca 0x1a6a02ec03904ea 0x2942044c68f0b52))) (q (q (w 0x168440340e985e6 0x32425e41a18c6a 0x86620882188397 0x25213ac5510a71) (w 0xd146c9409589ee 0xf2e0048b0c8633 0x16f21fac0090f95 0xc143f7442b8bc2)) (q (w 0x113e2bc87be8883 0x2ff223dc32d1371 0x42465e432d865a 0x12764cb8070892b) (w 0x79225ecc6100e1 0xc440f441e58622 0x132e1a08a5c8983 0x233a276c30f04d1)))) (q (q (q (w 0xc443de45158bc2 0x62622d81888623 0xfb228dc3010ff1 0x10b417b43ed82b6) (w 0x14762ee858a85ef 0x5f2295c5e112a9 0xc145ee417d801e 0x152e2e885808a93)) (q (w 0x2aa2afc3011435 0x10418e45818bbe 0xaaa183c3070b1f 0xd2426542ab8686) (w 0x153614d854c8997 0x110a2c9c10d1119 0x34c3c644438832 0x16ce20d8c7e8b2f))) (q (q (w 0x2c8a210c42118fd 0x173448f8ce70402 0xfcc1a987688b6f 0x1e5c2a083bf0b7b) (w 0x2f421685b708b2 0xa243d2842100b6 0x19fc18e831b0502 0x1a6c38f82e91a2a)) (q (w 0x17242e685c10f4e 0x68407f805d0072 0x16de683810d0216 0x15041df8c3307e5) (w 0xe42e485df88b2 0x16842f0c727017a 0xdf2313c05d0b6e 0x189c27e845309ea))))) (q (q (q (q (w 0x189e2db85a10b9a 0x794319c06f0ee1 0x17342e081e30962 0xdb404741e38b42) (w 0x23e0d5833506ce 0x23c0f184fd0e19 0x14642e48467123e 0x1864140857d0072)) (q (w 0xb842f786250be2 0x3fc351831d05ca 0xa1437787931a0e 0x16842e085cd063e) (w 0x6ae02e85e0811f 0x189c0d5842d011d 0x1684393842100b6 0x42c0d0805d0b6e))) (q (q (w 0x23e01c8d07021a 0x4f4204808d01c9 0x17c402d860118fe 0x71c17081850c4e) (w 0x10940598267063e 0x23c34382871a2a 0x14642e485cd0b82 0x3fc35182af0072)) (q (w 0x168439387930dde 0x42c0d0805d0b6e 0x31fa046cd07021a 0x5a2047c3cd0482) (w 0x103423681890402 0xf6c0488b7907e6 0x180431785fd027a 0x18140c285f10bde)))) (q (q (q (w 0x23c02d80bd195e 0xc7c18d81c705c2 0x1e4c04687b30512 0x168435187270dde) (w 0x17242e685c10b6e 0xabc01c851900ba 0x42c0d0801b01fe 0x1c7a046cd07021a)) (q (w 0x13f4478408f8eea 0x18cc17a40919a0e 0x6d422984f519ce 0x23416a85cd0122) (w 0x18cc26040919a0e 0x172404885de81cb 0x1740478039017a 0x170427282ce8123))) (q (q (w 0x1e5a09ec08d1a0e 0x1bc260816709ea 0x341c16a819f0ed2 0x168402e808f011a) (w 0x4f41008ce70122 0x16f209ec5cd1646 0xe42a083bf0b92 0x2f409e84590f2e)) (q (w 0x17404780910b42 0xf3404684388123 0xe402e809100b6 0x17242e088b2811b) (w 0x2ed454b88f08123 0x347408482d50072 0x2e5a09ecd07011a 0x6d40d080c38186)))))) (q (q (q (q (q (w 0xfe40d5cd070212 0x23468e810905aa 0xf4c21c41e39a0e 0x3474084803903c6) (w 0xb620f1cd07011a 0xf0463c8ae9024e 0x260c0e6803903c6 0x23468e810905aa)) (q (w 0x78e02e813d1a0e 0x17342e088ab0635 0x34744588d068483 0x6ac12042e1811a) (w 0x42416a808f11e2 0x23468e898305ae 0xf4c0f1805d1a0e 0xf020d5c03905c2))) (q (q (w 0x1740d581b50256 0x42416a8983039a 0x4f4683808d1a3a 0x1e942d087b2811b) (w 0x6ae5d18038827b 0xe2c0ce833f0945 0x13f427b87a303d6 0x6d417884651442)) (q (w 0x265402e82a90356 0x3404682cf05aa 0x860918021005a 0xe40108cd31085) (w 0x6d404682cf05e2 0x1741f480e105aa 0x860918b950246 0x23b4016c36f0871)))) (q (q (q (w 0x6d401c802100f2 0xf02010c10905aa 0x4244c182d505e2 0xfa4046805d0042) (w 0x2346ee8a488043 0xb2070c10905aa 0xb5407081b50186 0x8401c810911da)) (q (w 0x17042a88a228043 0xa1c04680390b9a 0x8468c812b1b46 0x1704440402d80ba) (w 0x295429e40e1850e 0x343c6e680e10a86 0x4ac6d180b7005a 0x34641f480390b92))) (q (q (w 0x1ca2010c05d0042 0x2d2016c74f0b52 0x145469d40b5881e 0xbbc1f7840917b2) (w 0x203c05a8da3026a 0x172419883bf0792 0x344405e808d0072 0x17468c82890042)) (q (w 0x111c1c9897a816b 0x3734098880b086a 0xfa405a80210812 0x14f42a185890afa) (w 0x17242e08289016a 0x2d602e8d190072 0x256412a81db1a01 0x102441489690b72))))) (q (q (q (q (w 0x154429e83bf155e 0x346468880b51a1e 0x84046805d0072 0xbc41768c68816b) (w 0x25a40d5c5b901c3 0x23401c88430aa2 0x15543ce41e3816a 0x1dbc05e83bf09fa)) (q (w 0x13d417a87aa83d7 0x1bc22783530f3a 0x17342298725077e 0x1b0c39281eb0ede) (w 0x1742e4840903c6 0x1c920f1c0b50042 0x8402e86c316f2 0x1c520f5c1e3077e))) (q (q (w 0x9065bc87210852 0x6ae2a8849b0355 0xaa601c81dd0119 0x384152822112d9) (w 0x11640d58c770552 0xefc0f181eb1086 0xfa4046805d0072 0x6720f1c0b50042)) (q (w 0x7e41408477006e 0xc7418d81750d0a 0x16ec16b80e11a2a 0x136467289cb028e) (w 0x1c9405a85cd0b82 0xd2c2a0845900ba 0x1e443ad853d0aae 0xe404681e30ffa)))) (q (q (q (w 0xcfc0f18c1a833b 0x1f4019419d833a 0x10c409a81d5006e 0xe4c0ba8483088e) (w 0xcfc21a8c69028e 0x8fc27e810d0216 0x1164199843912f6 0x155c01080b50ab2)) (q (w 0x15f41f4853d011a 0xde01c8541033a 0x62203ec2890d55 0x162418d836d048a) (w 0x4e40fd82010b0e 0x2f427688670c0a 0x117412589a282eb 0x219c0ba831b038e))) (q (q (w 0x2f427681610272 0xcdc22d83da82c3 0x5840b485fd0c16 0x914410834b071a) (w 0x7c1a9818505ae 0x18141f9831f0636 0x17242e685c1195e 0x103420580bd0b5a)) (q (w 0xc94227401f96f2 0x6740468519003e 0xdc1e483bf0662 0x4d4479401f8072) (w 0x1c6c2048be917b2 0x114a0b0c57d07d6 0x173427a84fd0482 0x192428a872082d3))))))))) (q (q (q (q (q (q (q (q (w 0x2fa409a84f502eb 0xd4c38e857d02d2 0x1742e4801f02c2 0xcc40ce80b50042) (w 0xe401b83c9077e 0x2d6077808c803f 0x2f640ba4161833a 0x5842048be9026a)) (q (w 0xcc40ce857d00ba 0xd0c01c80370792 0xefc2274161803e 0x13b20b4c161006e) (w 0x1e620bac48902be 0xee40ba86570a2a 0x102405e848b088e 0x5a42c38353069a))) (q (q (w 0x170450085430a62 0x67404680390b92 0x58400f833f006e 0xdc1e4833117b2) (w 0x102400f83430072 0xdc1df816116f2 0x1afc3e18642803f 0x103c3328bd9026a)) (q (w 0x7c35c80ef0812 0x8404685cd0b82 0xdc1e48331033a 0x2f64447401f8072) (w 0xa2438d84090b06 0x13f4033845282c3 0x17041cc83530e3a 0xf9c1d685c90b9a)))) (q (q (q (w 0x5841cc83530e3a 0x4d4144857d163a 0xefc19882890e3e 0x22e401c80370792) (w 0x67400f807d0afa 0x33ea00fc05d0042 0x24e4328876b0412 0x2b2c22381350a8a)) (q (w 0x103c40787430cea 0x17401c85cd0812 0x7c0ce857d011a 0x17456580ee8043) (w 0x7c0ce857d011a 0xd740a3401f8042 0xe1c04c81468043 0x11643f88439086a))) (q (q (w 0xf345878c7f0802 0x16c418808d139a 0xde01c805d003e 0x51a033c0b50812) (w 0x10544ad88d9147e 0xf34587803708b2 0x22e41448d190e26 0x17400f805b1062)) (q (w 0x8201bc57d0072 0x360465484070206 0xdc0334021879a 0x1dbc21487aa806f) (w 0x22c427a84530d86 0x1ff422c8d0f09fa 0x2342e683cd161e 0xe402e801f00b6))))) (q (q (q (q (w 0x2efc21d4037806e 0xf1423d405d929a 0x23657781d680cf 0x1b1205ac3730901) (w 0x1946d541618516 0x5d623f859a82d3 0x61635d85750d69 0x1d9a0c4c4f31a0d)) (q (w 0x3aa0cec65707f6 0x154c23c40eb8aea 0x19bc14a873c838f 0x78e2e7865683ab) (w 0x7ae1e882370a81 0x1fa120c0b309d9 0x210c0ee895903b6 0x1f603e86c28497))) (q (q (w 0xa2e39082890f55 0x1592152ce1d0d85 0x15dc39a42a987c6 0x76c4ac42cf8e1e) (w 0x82432142e183ba 0x1bc3b542e58d7e 0xba439f431d8d7e 0x1daa19ac8570d1e)) (q (w 0x169c39143379a5e 0x5646e043438e1e 0x25a1b3c15b02aa 0x104c20e8455070a) (w 0xe204bc75709f2 0x1d5c04b891714ca 0x25e1b38d250072 0x349401c8bcd0079)))) (q (q (q (w 0x29cc2708412807b 0x10ec1ef80511416 0x29ca1b6c389086a 0xe1427085bb1482) (w 0x13ec48b836d06df 0x1cac1b38d250072 0xdba04bc0970b4e 0x29cc4b0805109f6)) (q (w 0xe41c28d2509c2 0x1cac2d3875680a3 0x349404b8be686db 0xde42d88a9486df) (w 0x34942e08447074e 0xdb4028809706ce 0x16ea1b9c48b1b8e 0x34942e685c11966))) (q (q (w 0xe66426814c86f3 0x173427d837908a5 0xdbc6e084e31b8e 0x166c14080391a4a) (w 0xe21b7c373012e 0xe9c024437989f6 0x13442e084470772 0xd2c04b8dc70b76)) (q (w 0xf40a88e07013a 0xd9c1b680511a4a 0x25c1b9859b06de 0xd3a01ec03909e6) (w 0x33da024cd070b9a 0x54c18b84a70c76 0x25e1bd882880a3 0x366c0b2841d0f69)))))) (q (q (q (q (q (w 0x341c01e834d09f2 0xd3e704872c813b 0xd9e3af85a30e55 0xd346cd87b502c9) (w 0x5540ac8d2286db 0x3084138436f82b6 0x245c4ea83bf0b92 0xd9c1b7834f0812)) (q (w 0x9c668384f91a0e 0xdce32585a30cc1 0x5946de83850825 0xd9c683803d04e2) (w 0x51c2a0427186de 0x100421c8b030132 0x36f41e689b10712 0xf062648d068773))) (q (q (w 0xd3c1c082710dd1 0x2a8c04ec34b013a 0xf41b3836f0782 0x2721e0cd07070a) (w 0xd9c1b783c10792 0x2766838385007a 0xdcc1a780491571 0xf245ec8bc9182a)) (q (w 0x9c41b78447086a 0x12604e803d06ce 0x9c402484f906d9 0x10ea024c03d1a0e) (w 0x127c51483950a1e 0x7744ac8c7706f6 0xdc56e807f12d2 0x15444c2880f05c2)))) (q (q (q (w 0xbe204ec03d0092 0x27414f87f7143e 0xb8401b8add00fe 0x124407803d03ba) (w 0x203c48b8968813b 0x2742708551130a 0x9c601e804912b2 0x95418b809700a1)) (q (w 0x27426e827111f2 0xb844ac81dd101e 0x147201ec03d0092 0xa543614049891a) (w 0x316c06c80518cca 0x27ca04bc28104f2 0xe4055409d9912 0xe42b380aa84e3))) (q (q (w 0xd9e1508ce8862f 0x32f21b6cd4f0155 0x1f74055436f823e 0xdee2a8896886e7) (w 0x6421e0c21b006d 0xb7434943db881e 0xfe60d4876887c7 0x23e21fdc2dd0a55)) (q (w 0xeb4603442586f6 0x28a448b839888b7 0x156c406810d148e 0x29ac544823f02b2) (w 0x7441688aeb09d2 0x25ea1ccc2f10b76 0xb3431c8a6b047e 0xcf417885bb03a2))))) (q (q (q (q (w 0x55c54483990ac2 0x744211862883a3 0x73c31441d185e2 0x2ea43eb41cf83b2) (w 0x245d441d99a9e 0xe6628c8a06867b 0x8be01c822f006d 0x108e1c783910971)) (q (w 0x62e0c5818708e1 0xdec664825511f1 0x206a12ac1dd1052 0x30e222ec2350132) (w 0x2d6417c445188a2 0x11b651c82e103ba 0x11de39b844b0e69 0x1e8a23ccb8d0e3d))) (q (q (w 0x308223fc7e9009e 0xb8412a44818aea 0x1e7c174869884ab 0x126e3eb82108913) (w 0x77a251c0091855 0x77e18f831b03f2 0x11ca18dc4e505a1 0xb4419a447382be)) (q (w 0x350c4d844b985ae 0x35c068862c8993 0x40c0848b1289bb 0x1372010cca90042) (w 0x1f7c2b680211b02 0x15e402d8573003a 0x13762b686c304c2 0x11ea272c3a71385)))) (q (q (q (w 0xede49c83b7078e 0x11621d8c3b108f5 0xf3420c86e50772 0x15cc00e857900b6) (w 0x1d3413087df055e 0x41c0a344e98aee 0x8421c80d701a2 0x15cc00e84e9079a)) (q (w 0x86130857900b6 0x10e2287cb170c7d 0x841e68b130206 0x16c2b9801d055e) (w 0xff2010c2610af2 0x71e209834b038e 0x1eba28ec12b0e5d 0x1e942d484591796))) (q (q (w 0x32f4020836d0a32 0x32a21b6c7a50b52 0x134422d453181e6 0x1eac09985bb0cbe) (w 0xb5c02084f70ede 0xb7c3d982dd0d42 0x60a1b6c53106da 0x2122298c039003a)) (q (w 0xc0c39184fd1b72 0x1d43b68c710a62 0x1c8c6c8812300be 0x8541818ac11bc6) (w 0x14042e6801d0eae 0x32f4180873b05aa 0x1e403b862080eb 0x1ebc25e8682842b))))))) (q (q (q (q (q (q (w 0x2c4062803f0f36 0x1df410a883509fa 0x1c243918db90462 0xc0439d83050606) (w 0x1cea03accbd00ea 0x31c03a8301092a 0x1d4182870880eb 0x1d400e827080eb)) (q (w 0x13cc10ac041018f 0x1c2400e864f0a03 0x15560208d8a8a63 0x23401e45578e12) (w 0x2ac046c70900ea 0xa1c14a87230f5e 0x7464785570502 0x1c240ff804100ea))) (q (q (w 0x1ea200ec6830cba 0x1d638484f3184a 0x1ea403782010119 0xa0438484f30eda) (w 0xa1c39182950f5e 0x1c2203ac68300ea 0x1d43b6804107ae 0x1d409686c080eb)) (q (w 0x7602080c7003a 0xdd420d82f71131 0x6ec3b640758072 0x4ac22386c1074e) (w 0x1c2428087a90402 0x1d5c00e853100ea 0xe4426d401d8f1e 0x23616f852a80eb)))) (q (q (q (w 0x89a063c0411a29 0x13ec10a41bb8c36 0x15145e4401d803a 0x15fc05542158f22) (w 0x1d6c10a43918082 0x24bc24583910b2a 0x16bc2a1812d197a 0x134c2d084ad0082)) (q (w 0x311210ac44705d2 0x36c44f14391927e 0x105c6dd43d79532 0x7226dc67b0ce6) (w 0x1a14339867b07ae 0x104420b840909b6 0x1a021ebc4190cfa 0xf5e27c83d709e6))) (q (q (w 0xef220bc4fd1339 0xc5226dc5dd0ada 0x184455f4315875a 0xc5e18b801c8a03) (w 0xf344d9835501f5 0x19940378501062e 0x17741f486790cce 0x32a402e43558cc6)) (q (w 0x2b541aa81090a03 0xb4c33481bf0036 0x19ac342823f109e 0x105c27e84f50d02) (w 0x244433a83d708ce 0x6e20c867b0ce6 0x334462083f71279 0x14bc334890714a6))))) (q (q (q (q (w 0x24ac00e88af0466 0x6c34384db0cda 0x1a1420884f50d02 0x105c1eb867f0832) (w 0x6c6d180aa8037 0x35a211fc3d7082e 0x10e433580f305be 0x159c00e83cd09fa)) (q (w 0x19fc20c8685047e 0xf5c00d8da30cde 0x4dc0a88042847f 0xbe448984070102) (w 0x19a404c8ba1022a 0xd9421c85bb11b6 0xe1c1c98397072a 0x19b46de83cd09fa))) (q (q (w 0x24442b3856d003a 0x19cc00d84190d0a 0x106428040438cf6 0x105c02180aa8103) (w 0x1a1c1eb801b1b46 0x17746b7401b847e 0x6e20c86850036 0x11642048c8313c5)) (q (w 0x19f420c868507ae 0x297a021c6810036 0x8cc26280811396 0x244401b8da3045e) (w 0x20633d867307ae 0x19b427f8db91979 0x2ac00d83d70606 0x1a1434085dd0ad2)))) (q (q (q (w 0x19f402180390832 0x12ea08ac3d70036 0x183c2f584d7034a 0x62c2a389a106a2) (w 0x19bc2c589e30492 0x7401c844b022a 0x1a042ee848d0086 0x102433c86710cce)) (q (w 0x19ec3398911071a 0x15a433a83d70cfe 0x1064342801b0cfa 0x4564ce80aa8087) (w 0x217c27b80810082 0x6c33e85691222 0x19cc02184190d0a 0x15a408a40818cf6))) (q (q (w 0x175c33f85a10cfa 0x6c27b86850d0e 0x106404083d70086 0x10e1db84468037) (w 0x19cc33d801b17b1 0x4561e289b28103 0x6c040834100cd 0x36e44ce406789ea)) (q (w 0xc0c337866d197a 0x10418f80818602 0x8243398afb0502 0x19c340812d0c7e) (w 0x62e33680d9107e 0x8fe56d83cd1161 0x23643344249820a 0x62c1308249175e)))))) (q (q (q (q (q (w 0xac03d418b8212 0x48c004807a8493 0x62c59080830212 0xd44015866886a3) (w 0x2c8400d81090246 0xd44096863e86a3 0x15cc480801c86a3 0xe1e4808a5a86ab)) (q (w 0x13410080410635 0x3c1c3431b820a 0xe0418a8674870f 0xc560338681070e) (w 0xe21aac3550cd9 0x6e41aa80ab152e 0xc6c602831500aa 0x1c082812d0c7e))) (q (q (w 0x1a040c5866b06a2 0x62e020808100ce 0x49c31f8ac30cc5 0x1040338681025a) (w 0x2aa0c5c18b0cde 0x1a1a18ac0410102 0x2040338681011a 0x7418a856f0cfa)) (q (w 0x13f4652866a811b 0x1a04104818b0cca 0x18fc3fa867f00ce 0x26fc55b8b890266) (w 0xfec331431b8036 0x19f4342808d0636 0x15cc2b785670cda 0x2040338681062a)))) (q (q (q (w 0x2363378da1003a 0x19d4419854b0155 0x9543428447074e 0x1994337808d0102) (w 0x80400d80410316 0x19c34084fd0cd6 0xc6c4be86868637 0x19bc27e866b0402)) (q (w 0x368a18dc0670d02 0x23433983150772 0x19f434285690036 0x2f2428743518636) (w 0x132c12a89c30d0e 0x1a0400d86730cf6 0xc6c046866f00ce 0xee433f408d86a2))) (q (q (w 0xec41f08a008637 0x1bc22984fd09f6 0x2f241d98675022a 0x20403386730cf6) (w 0x6c22383a70cca 0xbcc47141158316 0x18fc09b83a7180e 0x62c0208115088e)) (q (w 0x6c0338681011a 0x168418d887c811b 0xec208ac6870ce6 0x19ec5e483c709f2) (w 0xc6e00d84470ce6 0x19f45c284690745 0x18c27d84f90cd6 0x1994020831b0c7e))))) (q (q (q (q (w 0xe9c03386810316 0x23408a83150cea 0x198a0c5c01b088e 0x19c3408133042a) (w 0x111c1d3808d0d0e 0x8560c5867f0036 0x134c10a8c070c7d 0x19c340818b0cfe)) (q (w 0x111c1d386870082 0x25520c5c01b011a 0x18fc099866305d2 0x19f427c867f07ba) (w 0xe9c18a818b0bb6 0x1a040408041088e 0x23408a868700ce 0x2d7400e401b8036))) (q (q (w 0x206587801c80cf 0x23632480630e29 0x59c260819f0bc9 0x123c12985b8822b) (w 0x30ec11c418b8f9a 0xe8210ac03715ba 0x2cc00d42398966 0x150400e42538442)) (q (w 0xc6e2a2801c862b 0xefc22485270629 0xd5620c847a86a3 0x32b21c3c0990871) (w 0x1ff400e438d869a 0xede614801c872f 0x721e3c53b0039 0x1041b943d793a2)))) (q (q (q (w 0x18b406981d886e7 0x353c3eb82331776 0x76608684fd0fbe 0x1f7a1eec0cd0559) (w 0x7660ec84fd1be2 0xb4c02083bd0f65 0x251439281d9061e 0xc3e27b84fb0f4a)) (q (w 0x2d040948ac70cbd 0x251465480410f56 0x20fc27b82d105ae 0x1c94181830f0d86) (w 0x1ee43d54129928a 0x7e40fb84f700e6 0x13ec178813c80e7 0xc1a0b7c16f189e))) (q (q (w 0xb5c568816f00e6 0x1b0c0ec818305a2 0x1ce4a28725102e 0x2ac06188b912c9) (w 0x1cc02087250606 0xb4416b81290fce 0x7643ad894505aa 0x30e27d827080e7)) (q (w 0x3dc0208cbd03b2 0xb44004807314ae 0x1040ec80aa8253 0x1c94181807306f2) (w 0x2ae094862d0462 0x49c0e982d305fd 0x20fc27b827303ee 0xb4456d8cbd00ee)))))))) (q (q (q (q (q (q (w 0x1cc05584fb15a2 0x10403981d90186 0x28c475407385aa 0x1f9c01c40a38872) (w 0x2ae0078009006e 0x72061c5931409 0x16843434129867a 0x16843b4416f8cfe)) (q (w 0x16843cb41d98ee2 0x7641a98c3304e3 0xbc6020892c85a7 0x142a097c041025d) (w 0x10453b430f8082 0xde662587a0867b 0xef639c89a10e69 0x1d0a1f0c3c50869))) (q (q (w 0x721fdc6b100de 0x8b400e43cd879a 0x105e29c801c845b 0x72225c53d0039) (w 0x146422b44698fce 0x12ce29b801c88af 0xc8218fc041063d 0x146411e43218082)) (q (w 0x12ee2a8801c847b 0xf521e4c3c90039 0xf4c00e43d58a32 0xf461e8801c87a7) (w 0x1422260c5350039 0x10428244cb8082 0x136e020850689af 0x72119c2330039)))) (q (q (q (w 0x8dc00e44ff8aa6 0x8d611a801c846f 0x219a280c0411009 0x146447045058082) (w 0x115628c84548a0f 0x72284c5191275 0x277c00e450b92e2 0x149e4ac801c8a1f)) (q (w 0x2372298c93d0039 0xc6400e45358a32 0x14de404801c8633 0x7229cc5191359) (w 0x28cc00e439d873a 0x14f6020868a8a77 0x27722a0ca190039 0x146452345458082))) (q (q (w 0x152e545801c8a8f 0x29d22a8c5191415 0x14641bb45538a32 0x155e548801c86ef) (w 0x2a622acca4b0039 0x14644a6455b8a32 0x159656b801c8ac3 0x7229fc53f0039)) (q (w 0x2c4c00e457f943e 0x161e588801c8b07 0x722c4c51911f9 0x2ba400e458b96b2) (w 0x16c628c8ada8b5f 0x2cca2dbc04112c5 0x2b9c00e45bd8a32 0x173e5d6801c8b83))))) (q (q (q (q (w 0x2dba2ebcae10039 0x210c00e45db8082 0x177e0208d8e8bbb 0x722f0cc5d0039) (w 0x2dd400e45e598fe 0x17c6644801c8bdf 0x722fec98f0039 0x216400e46018c52)) (q (w 0x184651e801c8c17 0x158a30cc5191861 0x146424745638a32 0x186e668801c891f) (w 0x72310ca830039 0x32a400e46259956 0x7760ee801c8c4f 0x72314c8290039))) (q (q (w 0x146415e462d9472 0xf0e02083c2857b 0x872317c0411975 0x104677421d8a32) (w 0x18ee28c88728c67 0x35aa31ec04111fd 0x14646a7464f8a32 0x199e28c8bea8cbb)) (q (w 0x321a334c51918a9 0x310400e466b8a32 0x19ce28c8d248cdf 0x7233ccdbb0039) (w 0x14644a3467b9b02 0x1a0e58f801c8cff 0x2a72342c8cb0039 0x1042af468b8a32)))) (q (q (q (w 0x1a3e28c8cc08abf 0x348234fc5191bb5 0x385c00e46a38a32 0x1ae6666801c8d4f) (w 0x72360cde50039 0x146448e46c99872 0x1b7e457801c8da7 0x72372c0410f89)) (q (w 0x241c00e46e99b7a 0x85e10b801c8ddf 0x7237ac7f10039 0x251400e46fb90ca) (w 0x1c2628c8a048dff 0x72386c04113ed 0x14644f4427584ea 0x176602085d88e2f))) (q (q (w 0x1f4a254c4a90039 0x2a3400e47238082 0x25604a801c8e77 0x228a0bec51902f9) (w 0x723a6c5190082 0x65400e42db85b6 0x6ae0d5801c832b 0x1720c9c1930039)) (q (w 0x12ac00e405d8a32 0x2b6056801c8957 0x21a23a8c0410f91 0x146452d47578a32) (w 0x5e60bc801c8ecb 0xbda01cc5190071 0x108400e42f78a32 0x1db628c887c8843)))))) (q (q (q (q (w 0x720cbc041032d 0x1045a4452f8a5e 0x152602085488eeb 0x720ccc1990039) (w 0x2a8c00e477d9062 0xb86170801c8f0b 0x72212c4250039 0x92c00e43b98772)) (q (w 0xd0e28c83428497 0x7222dc04108b5 0x7ac00e437b86f6 0x27604e801c83d7) (w 0x720e7c1cf0039 0x10421b445188a2 0x71e0e3801c886f 0x128a1b6c36d0039))) (q (q (w 0x16cc00e44a38a32 0x95612a801c8b67 0x723c3ca9f0039 0x117400e478d92be) (w 0x77e02081de88bb 0x72299c5190a65 0x11b400e44c98992 0x1464020831688db)) (q (w 0xc5e28c885e8083 0x62a021c0430039 0x1464061418b8a32 0x7666f801c8187) (w 0x60a28cc7d10e71 0x15cc0c1478f8606 0x45c12d80ae8f27 0x100405280ed07ca)))) (q (q (q (w 0x7cc5d88ba6814b 0x175c1e880a4815f 0x1872052c0d1046e 0x15dc2b980a509fa) (w 0x2960848bc10f1e 0x2ba076cbb90d99 0x42406881231782 0x45e16b860c815f)) (q (w 0x2f0405280af01d9 0x13ec01c8626814b 0x8fa052c109014a 0x29608480a51be6) (w 0x2be107820b0021 0x2ebc420883d0281 0x132c1b584da841f 0x8fe2b78182846f))) (q (q (w 0x28a12dc1530a99 0xf7c38b80a383e6 0x13ec2d884390e12 0x1f1c180870f0212) (w 0x2942fc436b8bf2 0xc04387836b0f8e 0xf96392892b06d7 0x16042b9c4fb0071)) (q (w 0x10641b587250da6 0x1c8418b87268b03 0x16042298dd307ca 0x106c00d84190e4a) (w 0xdac389871b1222 0x62f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1080962878159519856),(12,810742502202146832),(13,14429650968),(14,1121515066619011186),(15,128654806835287),(16,87419160846391),(17,67078129066031),(18,62871485216815312027091079),(19,1080966727188471920),(21,118761685377159),(22,128655343706179),(24,968375087236817043),(27,15704932475),(28,15704481907),(30,16711630971),(31,1121499123834839191),(32,128650981564478),(33,72846267160994790896058482),(35,737844302235963931822813184038),(36,4464643552723061112888),(37,139104932765880),(40,1116979579207491614),(44,14497112150),(45,14362787926),(46,626472621691911223049003942003),(51,9335174026812032729202),(56,639039),(57,9150427329908933083256),(58,2515288693821595278891962281033762),(62,1116992773749678110),(63,1026919683100868776),(64,124259243802738),(66,1121515066753458342),(68,1053944577856069660),(70,819734300642762767),(71,1135035761172635702),(72,4538444041465041969177),(73,75264635367604908268863682),(74,132503701987442),(75,9150553435097082044446),(78,69520134538887693346193522),(81,6899870500923672518799),(82,118210050777247),(83,76472970648196653763518603),(85,1053948977983152251),(86,6936818045460558168178),(87,8412526042863006523531),(90,131957033328807),(93,117570471175457090184601610),(97,70730056496177156921090163),(99,4026982425),(110,65289927304997658451706002),(112,1139535512979595432),(114,9297717485344750092319),(115,128654538801323),(116,139100771729565),(117,69519064447552242886082607),(118,7932816104309470052406),(119,1139478333810737208),(120,1080950775745994782),(123,824254949747802247),(125,945799357154975758),(135,37178269374285633271619598),(136,842273747377578119),(138,31240651003726387274457554590114168846),(139,12684083256),(140,355825057190502431),(142,76170812840636257952718879),(143,118209916428351),(146,968383331963191431),(148,1035946121862733938),(151,67077122220094),(157,10994736881380184383498),(158,1135043461243691128),(160,873790146729820294),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,14905419600110310195234),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(174,1026919682631073959),(176,9297870661063897899023),(178,14362820694),(180,4169428079254035619857),(181,10847144912192706764806),(183,1135035759159369752),(186,1121523315305283751),(188,8634044598283698094194),(190,71031291804385585078034547),(191,1035927981531660455),(192,1035923583082487942),(193,8188248126),(194,1035945572643561502),(196,138554639859835),(197,5132063720527541265758797054705779),(199,977345996164579350),(200,37178269378793632556113945),(201,6641629601838587510898),(202,1085470326815342670),(203,1135035761441030206),(204,842273745229897842),(205,614090803779536145013552808088),(206,8486150851083452768303),(208,9298212935736029659259),(211,43433863757841),(213,76473745618639724662448242),(221,123314787545751762248056850),(222,12215238702),(223,1053937981860438154),(224,1053944578930204810),(225,115461271576715),(227,5050891988524120545103512388255858),(229,824242854582894622),(231,842273747243212914),(232,139100771770541),(234,1116994972370288697),(235,1121499123901980838),(236,138554169581646),(238,139104932561010),(239,8707642418994327568440),(241,1035927979517992976),(242,216198623455862798),(245,1017931725836279922),(246,16711983319),(248,463914196019830801),(258,15089945614031377539106),(262,1040432681274720431),(263,64986219916900675764797586),(264,8188248111),(265,1139547609418915918),(266,1139539361068925051),(267,68915708536074926610923634),(268,119311441690744),(270,136353804116083),(272,963870386419859479),(273,544983387358937119),(275,102158585702495751690698770),(278,100617462112370),(279,128655411290235),(281,102816619585650),(282,100617327632498),(283,2434168959531839468935591106019362),(284,4021872137214577958926),(285,450657931223581163911798767641),(286,819754100241612915),(287,67077927657534),(288,4353683833213707083801),(292,7969961809429587419274),(293,76473745596118974592254066),(295,103916131229862),(296,914274159763513375),(297,6715326495137976279063),(298,139104932790386),(299,10604200054),(301,9335174029561080242357),(303,128655343722619),(312,1053968765031506022),(314,1139547610090717298),(325,1117024661197946937),(331,2434136757675242939008448914014232),(338,9150666011342126047262),(339,1253439),(340,1135043461982658740),(341,118210990121095),(344,66524144853009),(349,8412557571358597644445),(350,623997044287575753677247668339),(351,481918149437243418),(352,6604483876370390573082),(357,4464643538427195088921),(359,1035930181091385402),(361,9298212981914511007815),(364,9298001285247925452954),(365,102816619053134),(368,139104932438130),(370,1080950781651591198),(373,531454995955179545),(375,1053944577050763280),(376,67076048273463),(378,6899883991928593047566),(379,76473229087279963861885043),(381,136354877857870),(382,9150422813659485626426),(387,4026925087),(388,9335174030106943537182),(389,4501275802401184669725),(390,247723820847513614),(391,62129386946608),(392,216198623455862801),(394,124258908258418),(395,977399328854138934),(396,1139542662825287794),(397,15705219186),(398,1080950779504091151),(399,4161208368),(400,4026990640),(406,1049465171511795922),(410,138550948626493),(411,1080990361923018823),(414,549504031027224607),(417,837769594504372278),(423,138550948356174),(424,97863179329587),(426,1121522765482574024),(429,1121499123834757255),(431,69823878640316744065187990),(432,126457260597382),(434,1040449725516931207),(435,136905573720217),(436,9187451427389522436113),(437,977381182415560758),(438,5030617007165167339117248024297531),(439,14429921343),(441,1117010367546867774),(442,1026940025743884441),(443,1135044009322422387),(444,9150666053128802877545),(445,1139547609419292786),(446,1135039055814598703),(449,1486246156249423882),(451,14094098579),(453,128656552321162),(454,896259761522335758),(456,61964606420713293005185170),(459,1139547609016713330),(460,9298280541962477576307),(462,1121528813870293106),(463,43985767317574),(464,43985767317518),(465,43985767284750),(466,43435675926542),(468,563012082808250445),(469,131946630225967),(471,68915671633577930871070874),(472,1035946675981140177),(474,941321049181347887),(475,9298276030114096889970),(476,1058464674117861490),(478,72544035516887714597748794),(480,15704481843),(481,32988503203857),(483,134155586650226),(484,14295916658),(485,126458267099283),(486,14430134386),(488,118211661160562),(489,14161174642),(490,963886882650996851),(491,124259109585010),(492,136904768413849),(493,37178933529134280510529561),(494,74961333749325252397432983),(496,14430150858),(497,85767141957691),(499,127005807738934),(501,531473140380483654),(502,626472924181688086187300266137),(503,531473140380483606),(504,531473140380385302),(505,531472590289027094),(506,8486344547653704138899),(508,1053885197717987371),(509,107212987293711),(521,9187505488733838868674),(522,8412692696941886718105),(523,134155586912370),(528,1121514514984001650),(529,549497984988618829),(530,76473745596113477034147954),(531,9187505488733100589209),(532,56523849661879036393414687),(533,68727060422685),(535,8855486620552029077654),(539,67077122015287),(543,7583793199),(544,62125561430054),(545,1139539912905384130),(546,8744679993739030749206),(549,134154512908402),(550,194621209395299),(551,391858252256043039),(552,1058472916428152946),(553,11677450286),(554,15436898419),(555,15705333875),(556,15705358563),(557,62129655373841),(558,8523220017003292156018),(564,7158178972145177116786),(566,9335174021861344510066),(569,752167665808498758),(570,139104932954293),(571,8634112156672665083962),(572,8634112154473641828406),(573,1035946675981140168),(574,1121528812863414441),(575,7932942225441410990219),(576,463919145969926223),(580,1135033560404377661),(583,626472622134709627167352127603),(584,968375087236694151),(585,62126433755153),(586,12550627391),(589,1117019165787373615),(590,463919145969770518),(593,6863013050369096867955),(594,1117024664621465768),(595,1080992019110232232),(596,76473745650166568637063282),(597,842273745968218226),(601,124808731189362),(604,1135000575055970365),(605,139104933027954),(606,4464575984432314523670),(608,134704335839346),(610,968389930576674995),(611,15906463915),(612,76171477238713925323776114),(613,62129655382064),(619,62129655578704),(620,15705194635),(621,62129655578672),(622,136347428249630),(623,126456051982414),(626,16711868497),(628,126451823632439),(629,544997684231659537),(630,4353683833213707083798),(631,1080994218401956012),(632,1135039063399170237),(639,136905641074802),(640,4027015216),(642,3758489631),(643,1103499570611110003),(644,9298280537014675341427),(645,1017928977057505394),(646,1139540460647653546),(647,9298276030116244635762),(648,16712081624),(649,563014832325795902),(650,62126165319697),(652,1080966175620202557),(653,4538254858941926596639),(654,9150548933145447309370),(659,139104932954226),(661,127001176817724),(662,945858186933665938),(663,102816619323506),(664,842273746773524594),(665,950359589014364275),(666,9335169523762295636083),(667,136903627743346),(668,1139547061006008435),(669,1139534964968824946),(670,112163609231406),(671,1139534964834394226),(672,828762947421626482),(674,14295613486),(675,1053959974777618547),(676,1135039057962139695),(677,76473745596114029138952306),(678,76473745650164369345388712),(679,139104932561077),(680,117661972906099),(681,1139539912099848307),(682,3758481425),(683,69520134538887693346340978),(684,9335002864185051922546),(685,626472621950215178027974279283),(687,6752183937996037775386),(688,1139547061006049395),(689,9298262513267900473459),(690,124259378307186),(697,11745058931),(701,12416114736),(703,10537295986),(705,8338896697503398379634),(706,1035914781552861214),(707,124259243827314),(708,6863013045421294633075),(709,9335174021861613166706),(710,14430150810),(711,4161241136),(713,12550529163),(715,1035946124077547667),(725,15053101678128404447290),(727,1121520564580032626),(728,6899902034917157068915),(729,118207768748146),(731,3959816221),(734,569508639874179046496250486899),(736,68311208710241123220471862),(737,9039972015757404725309),(738,9187577558973267247304),(739,66524614721591),(741,1080990366620901488),(743,75263971167721363864731762),(745,1117024664419229808),(746,128651048616003),(748,32439351369757),(749,508963937799503889),(750,1139547610090455154),(751,32989107322927),(752,76171477238698530483658866),(753,3800470679781707800623),(754,118761685311602),(755,950361788171845811),(756,14315123789751604543522),(757,15089887040847405711394),(758,3318029),(759,134155586953330),(760,842274297670066290),(761,9150620974244126236731),(762,14757953772949051621434),(763,13097638680887109738530),(765,3186983),(766,1099002566443196530),(767,3186987),(768,846779546565165170),(769,783706608773414958),(770,391843957598208031),(771,711649014735487006),(772,14315123807345938333762),(773,842274297670320242),(774,4161241144),(775,15052993570294320398402),(776,1139547610761625714),(777,3187019),(778,1040450275608092807),(779,3187027),(780,606646841089674480235360403571),(781,1098993770350174322),(782,1035908187906162790),(783,3285347),(784,8670816494190054449266),(785,222109000089699),(786,118211527385202),(787,14429667442),(788,1139547609419415666),(789,1080944184179867760),(790,1139534962821079154),(791,30789479948305),(792,139104932503731),(793,4026925103),(794,1053922586415644778),(795,1859759),(796,136355885244595),(797,126458199466099),(798,74962256289192566078259256),(802,122408203798455938494070850),(807,5111783786803820583133962007117939),(810,1117021365884346474),(814,136354877857907),(819,569517404697096771140521738355),(820,9150688560678224183411),(821,136347428741198),(823,1099005314618155122),(825,138550948356211),(828,71032878431572296371552370),(829,118208171434098),(831,6863017558368448749683),(833,1017931725567844466),(834,124257096065138),(837,76171514195249168588603507),(839,130306490867827),(842,9335133469124001595504),(847,7785363769252576936051),(849,837756400364838942),(851,76171477238698530349047922),(852,14094393501),(860,623996740100554288130782445682),(864,842273747377414258),(867,6752292044734167334958),(868,124255217016946),(870,819735405792378934),(871,1080950781651574826),(872,837749804301860922),(873,136351656632435),(875,80273610948686),(877,963869287847886934),(879,8523364138790316728434),(880,100065357193279),(882,1116992773347065904),(883,963857191877664907),(884,14430060658),(886,139104597450957),(887,846779546564911218),(888,1135006073687965820),(890,69823878770938177635582066),(893,9335174016363719229554),(895,842273747041992818),(899,131953073193023),(900,8634040081488521805939),(902,3691380761),(913,3959881757),(919,9150548933144977547322),(925,846779546565034098),(932,8855274911783164182555),(934,67077927526462),(936,72541378996580568948670494),(939,1058460825155879027),(946,6899902032168378056819),(950,1134990677236408344),(953,806192165813674015),(954,34088887377937),(958,15369388146),(962,1121520566325100658),(963,1058448729051324530),(966,118761685434482),(969,67077927321655),(977,13557522591),(984,55313890549845913808265230),(987,95667176218673),(991,4353823459647710224415),(992,4353895526037841174575),(995,12215238719),(998,8633923006042299809964),(1002,1974499),(1003,136354878636151),(1004,842273746773524627),(1005,136351656632407),(1006,136353804632183),(1007,136354878374007),(1008,126456051982423),(1009,70729023419964426476044302),(1010,12483674175),(1012,968374535870169230),(1013,4353683833214512390166),(1014,1135043461982617785),(1017,118211527385238),(1024,963850593868234838),(1025,68723436544017),(1027,1134987379708313724),(1030,195),(1031,2072805),(1032,1135043459901522039),(1033,136351656632398),(1034,963870386419589150),(1036,1135024766056366199),(1038,1121530462063755417),(1039,1121496924475826326),(1041,1117010367815278650),(1042,1117010365936230430),(1043,1116992773750186014),(1049,4538407992325111668767),(1050,102815008735374),(1051,118761685704851),(1053,7932924192900087103622),(1055,842269348257251467),(1058,554004880533348366),(1059,9335174030109896622264),(1062,972895730502393991),(1065,75264524628593670855655618),(1069,1035930179346415677),(1070,1058448728715944075),(1072,1135035759427665981),(1079,563012083009585199),(1080,216198623187427342),(1082,8486340030308973068315),(1083,16711983288),(1084,842274297670262931),(1087,68723637944349),(1090,136904567079064),(1091,846779546565034131),(1094,10335936651),(1095,1080963975791575094),(1096,102816753819802),(1097,15771885707),(1099,1115127104774152607910333941118177508008804358),(1101,752166015869927494),(1103,1117021357562339383),(1104,819738704729284624),(1109,136349642858551),(1110,9150639005139001606187),(1112,14094393503),(1114,1139526168204501171),(1115,819741997224288271),(1116,136351656902713),(1117,8120623152),(1118,101167351849095),(1120,7158178969948368552070),(1122,58639802135330033620893830),(1123,139104597450987),(1124,8855473083357954695207),(1126,118211057508499),(1128,55011437963709049100222495),(1129,1080950775276232734),(1130,36574359754197344811474969),(1131,68723637968952),(1132,14429937811),(1133,16980476085),(1137,16980082797),(1141,102816283967647),(1142,1597594),(1144,8633918497494601515146),(1146,131953073455153),(1147,131951059410991),(1153,563012083009585200),(1156,4390834039735166820383),(1157,118211594494102),(1158,15772303499),(1160,1026940026482163906),(1163,1121521666105114818),(1164,136351858401432),(1165,14429667475),(1169,136903694032953),(1170,544997684567400496),(1171,532372856547274895651708911754),(1172,68727396524094),(1176,8855473044873370222606),(1178,9039454100151123853394),(1180,1085492868750647490),(1183,13758619787),(1184,12483674158),(1197,13758849163),(1198,1058457525413101722),(1200,15772262554),(1202,8254881848),(1204,136905573990569),(1205,6715263390866586460175),(1207,6973675491067398676618),(1209,828762948898119827),(1212,136903627784342),(1213,128656954982594),(1214,8389091376),(1217,103366643826847),(1219,563012083009732682),(1222,9187564044322335940742),(1224,116010826260627),(1226,1139513522210095258),(1230,95667712679960),(1231,100067236364351),(1232,544997684231815238),(1234,111605799575566),(1235,1121523865061089449),(1237,1139478333810728985),(1240,118761685926023),(1242,4612194984014522081328),(1243,129206979240051),(1245,109413756493959),(1248,75264635363109006095343816),(1249,16711868624),(1250,8486331036855090659496),(1252,1139543212648210643),(1253,15906521293),(1257,15906570445),(1258,15772303565),(1259,9150548947442387714207),(1260,1080992019110232231),(1265,544999334170386520),(1267,508950193568473105),(1269,544983387359035423),(1271,75264635254961033997729862),(1274,1040450275608289415),(1277,4464643538427194843158),(1280,1139544862251368652),(1281,116009685147786),(1290,810743601982406702),(1296,1026919682631098536),(1303,972895731106177177),(1306,972895730301067417),(1314,15772115083),(1321,1135043461982617789),(1329,616564265785070719723181252782),(1333,139103993028781),(1334,139104932552885),(1340,7932924197298804809872),(1342,12550594707),(1354,76473745632148872733720770),(1357,9335169523761154588851),(1368,9187523509178924023992),(1371,1139547609419407541),(1372,508950193299922958),(1376,1058448728716075162),(1378,15771090990),(1381,136351656296505),(1382,66528037232687),(1384,102816485294234),(1385,9150404814659709632569),(1386,139100771664029),(1388,129204830912566),(1394,16979992749),(1403,4501487493026295537711),(1405,58639802162356030840946826),(1406,1135011021960085660),(1408,6899906535768877908119),(1409,873796744135131270),(1411,4353949574183386660902),(1412,1035946125889290383),(1413,1035946125889290374),(1418,62126098341913),(1419,68727060520977),(1422,1116992772810154000),(1425,15502655534),(1427,783706608773414975),(1428,11031603344631304355874),(1430,128107534688406),(1431,508950193568358414),(1432,9187577545776375971992),(1434,62125561430030),(1436,544983389170819097),(1437,116009148244110),(1439,824246153117778006),(1440,963870386017198219),(1445,1237139),(1446,136904768684089),(1453,139104597401805),(1455,62129386938385),(1456,508950193300037649),(1457,6862900443333498814522),(1458,711647911263723535),(1459,86871082655759),(1462,463918595744325646),(1464,12013748371),(1465,103366643761311),(1469,837768498281513018),(1470,810742502202261534),(1471,9187455916698049331334),(1472,824246153117777944),(1473,12416393279),(1475,824256600088977543),(1477,4353895526038982221862),(1485,833262149740863630),(1486,126456051843135),(1487,819754099772031039),(1488,968374535870177414),(1493,563012083009576977),(1497,100065222320144),(1499,128655075131455),(1500,7932924197847889428614),(1501,968374537145409671),(1502,810743601982406719),(1505,127004197077022),(1506,6494042137350181625991),(1508,1026937277300359313),(1511,544997684567400495),(1516,1085492869019107522),(1517,9297996769549978296335),(1526,134704335896755),(1529,131955691249808),(1533,102814740168782),(1537,1058445978594369566),(1541,1121514518809747640),(1542,35667554911710304667295782),(1543,58639839069350577686372486),(1546,1135039059975954544),(1548,9335115453075754942620),(1549,15705194700),(1554,7583760431),(1558,100067303096374),(1559,16174759999),(1561,1135033558256771143),(1567,9298276032309361516649),(1571,1035927975088218151),(1573,9150639029324163661929),(1574,1139544858627047580),(1576,107214665932886),(1577,968374537145278527),(1579,549472143847800858),(1581,968375087236792473),(1587,481917598943272974),(1588,124806650757288),(1589,8412557571359201657000),(1597,9150548930945954291766),(1600,13557522589),(1605,68915671629080378624761991),(1606,102815746203699),(1609,128655343706227),(1610,76168156315814517358854174),(1612,963870386016215063),(1615,7896044219949998620695),(1616,265738769448386574),(1617,1035926881885814886),(1619,9150620988537844391975),(1622,355825057190371342),(1623,391843957598109727),(1624,549472143847866394),(1626,3800421135787424604191),(1628,355810761995763743),(1630,1294399),(1634,4501275802401721540637),(1636,16711983320),(1644,1139539910891790493),(1645,6863017558368784269427),(1651,1135039063197180016),(1652,136905573728409),(1654,126458199982199),(1658,1117019162029252638),(1661,62126568177712),(1663,126456051982451),(1667,138554170097787),(1668,128655343706190),(1670,9150639005135377129515),(1671,1117021362931589240),(1672,1053944577990287390),(1675,1053968769125146726),(1676,1053944579600900150),(1677,8855491099955487432747),(1678,1135035759562022942),(1679,837756396002205711),(1681,9297996781647895527547),(1683,1116994974384054330),(1684,136353804116046),(1686,1117024661198004336),(1688,1135033564296872055),(1689,1117024663345487984),(1693,1080992565912625264),(1696,8486470663287348846742),(1700,1117019163908300858),(1702,1022435325195247754),(1705,1116971880411979792),(1711,1117024656970113136),(1713,1080990362393010288),(1720,9297969755651815989363),(1721,1135024762096869462),(1722,963857189662777374),(1723,1053968771004162154),(1724,1080990368768385136),(1725,1035945572509343772),(1726,131957100691503),(1727,69822624248208381566926986),(1732,62126568177711),(1734,463901001410535438),(1736,7158160953350030549130),(1741,9298194943326745714759),(1742,1053921486031511568),(1745,1053944577587634200),(1746,4169428079254035488785),(1749,4169428079254035374094),(1750,8634040080387332194393),(1751,7158178974346951868550),(1753,1135039055748030576),(1755,1135043453794582643),(1756,7932942225442484772927),(1761,1035930177131929702),(1762,1080966173405634672),(1764,1116994970424639603),(1767,3947959048583220944913),(1768,968376736571383955),(1769,66528037167129),(1770,1035946124077424774),(1774,11476877451),(1777,102816284008587),(1780,1080966725309087856),(1782,102262836715598),(1786,9150427321111833264248),(1798,10670948376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19221f2c0390305 0xf7c2a84581826a 0x26ac02d43df886a 0xdd40c1866d0e4a) (w 0x1c4c38d85610d1e 0xc5c02d857106d6 0x245c4db83e48aa3 0xdac389871b0aa2)) (q (w 0xf9618b805b0ae2 0x1c9a2a8c12b1171 0x16c2b883e51252 0xee218bc36b062e) (w 0xe4c60d834b0822 0xdae3748625079a 0x105a1f2c09f0895 0x22e446b4411877e))) (q (q (w 0x175e2aa86f2882f 0x49c355862f1645 0x174409986491172 0x13f42eb45f98fbe) (w 0x45e45c81168baf 0x2b6211dc23b00b5 0x102402d823b06a6 0x24441c286e88477)) (q (w 0xc5c389871b0476 0x1aa468c81828477 0x25ea312c317079a 0x10c459c833f077e) (w 0x8ec18d862500b6 0x1c54392866d0e26 0x49c65e86ab062e 0x32f4289423b8bf2)))) (q (q (q (w 0x1c9c3908cff024e 0x16ec26884ca8a27 0x8240c1834305e6 0x4cc2238649074e) (w 0x49c65e87210a26 0x1c9a289ccff062e 0x167c5ec86a91392 0x1c4c38d83430072)) (q (w 0x49c12b45f9862e 0x144c2fc8cff04af 0x189618b84468a27 0x336426887b70995) (w 0x1c8409982f30b76 0xe42cf85f90e4e 0x18941d382570686 0x122c24b888e84af))) (q (q (w 0x82461686f28687 0x166c140831f0aaa 0x1b4c09986490686 0xc5c0938cbd04ae) (w 0xb5c24942578a26 0x1aac58b872703ba 0x4cc3248257024e 0x1c721a1c70f0e42)) (q (w 0x124e02d835309ea 0x32f40c184f519d9 0x125e0938343007a 0x10645ec839d0085) (w 0x1c4c38d8497073b 0x105a1a1c34304ae 0xd0c0938cbd0262 0x26ac0c144178e1e))))) (q (q (q (q (w 0x32f43ed81310cda 0x105c39381270e4a 0xdac22344178686 0x1c4c1a182570476) (w 0x4c420b805b0e36 0x1c6c2eb80428687 0x13ec04740438e26 0xdcc31786f31356)) (q (w 0x8ec45c804300b6 0x49c65e86ab0e4a 0x19b4099864904ae 0xe0464040438262) (w 0xe742498343074a 0x1c4c38d8715011a 0x10c09981270d56 0x2694640404384ae))) (q (q (w 0xeb4355808d0686 0x192402187210e2a 0x33b2021c1270266 0x1f7a046c7df0832) (w 0x13cc01c423b89ea 0x160c364862684af 0x244445a850e8687 0x159404083cd0832)) (q (w 0x4342e085e506e7 0x1c6c38983430872 0x261c1f3439d879a 0x1c9c08b85ba882f) (w 0x13f44cf4117882e 0x101c0658419022e 0xe1438f845906ba 0xe041ce84491396)))) (q (q (q (w 0xf3445885e50dd2 0x105e2798720822f 0x1c4c38d81171221 0x19e422c41178bca) (w 0x1c4c203835906ba 0x124e1ce83cd0e36 0x124c06b80430a59 0x45e1e68009022e)) (q (w 0x1e341b8848306c1 0x45c3668099080e 0xf34374843900a6 0x160463d4053873a) (w 0xcf401e83f11b56 0x16c38e835319da 0x4d4468411780de 0x1bcc1a981170442))) (q (q (w 0x13ec38e87150e42 0x46c02d84f909e6 0x4142d8411780a6 0xdc614a855486c3) (w 0x151427c819b0a69 0x6f427a8701053e 0x2c9a0cdc4531706 0x1b1c080827f02f6)) (q (w 0x285463580a71122 0x6f438084530336 0x5ee16b83208203 0x4b427c88f50316) (w 0x5cc0eb870b052a 0x314363899d014e 0x1c0427a810106be 0x40627e81bd08a6)))))) (q (q (q (q (q (w 0x2dcc475812715f9 0x13e408084fd01ce 0x40c08386d081cf 0xd241a385468203) (w 0x13ec6dc84650bfa 0x2ef4180873308be 0x5640ad8155173e 0x66e0c1818b997a)) (q (w 0xb5c16f85bf0f29 0x620dec46308ca 0x7e40ff85170776 0x11840ac815502b6) (w 0x66100878b08c6 0x56c140887715a5 0x33221a3c15902aa 0x28ba1a4c885085a))) (q (q (w 0x159c0cd435f8836 0x60a0cdc1ed0f22 0x35c40cd41ed8ace 0x117c23285ef101e) (w 0x66e0ac815502b6 0x1df21cec18b0b8d 0x5640aa8d710ee6 0x49c5be818302b6)) (q (w 0x1bc41ce82e90d2e 0xd1c1a48791101e 0x1b6c0c582610af2 0x5540ad81590336) (w 0x15c40c58928868f 0x55440786f10db6 0x11942fe815b02b2 0x66c1a3871b08be)))) (q (q (q (w 0x6f40c5858e868f 0x328a0dec3470e66 0x6422984fd025e 0xd1c4078d23037a) (w 0x56c0aa819b0db6 0x128a00cc18b02b2 0xb9464a415581b6 0x80426d41598d7e)) (q (w 0x62e16e843e82b7 0x60a0cdc8f50b1d 0x13a416741bd9a3a 0x1afc03e8d88868f) (w 0xe7614082768693 0x10521a5c0190695 0x6448843bb8032 0x117e00c8938882b))) (q (q (w 0x245a230c0191381 0x641ba44638032 0x4600c801086eb 0x2a52005c0190015) (w 0x6420944658032 0x120e00c854a8827 0x109a249c0190ab5 0x6403f44278032)) (q (w 0x125e00c8bc880ff 0x31aa289c01917b1 0x6464545358032 0x152e00c8a208a8b) (w 0x85a2adc0190cf1 0x6437a42178032 0x160600c88528acb 0x29a15dc0190575))))) (q (q (q (q (w 0x640ae40a78032 0xebe00c83ae82bb 0xbda02ec01900b9 0x6421242f78032) (w 0x92e00c824a884b 0x71a2c1c0191561 0x6405741c78032 0xdae00c836a815f)) (q (w 0x90200cc01906e5 0x15140eb4241850e 0x25021b9c1570536 0xb4195832715ee) (w 0x1aba2d8c729095a 0xc9408c45bf8232 0x17063a08119864e 0xc9427b87c10ded))) (q (q (w 0x13d43a585770656 0x17e64d087588baf 0x189619583251341 0x122c26d46798ea6) (w 0x1936096864c89b7 0x46435783a500ca 0x1bdc19383250e82 0x1a3e01e85f8874b)) (q (w 0xe7c28184fb0ba9 0xcac193832508de 0x1d4c3a58741074a 0xc94347846f8bae) (w 0x175c3a9874b0656 0x1a3e27d83a48a07 0x1d742fc84a9006d 0xcac192874f0b42)))) (q (q (q (w 0x1d2c34785d70ea6 0x11bc2b9850308de 0x11be1d284fd074a 0x15dc254c4fd0e95) (w 0x1aba237c3a508de 0xf3421c8ba10b82 0x13f423787110dee 0x11bc38883cd06ca)) (q (w 0x1ca42db86908a07 0x16c207ec10d01fa 0x3f421d80550dfe 0xf2428987530402) (w 0x11bc388832309b2 0x15627c874f0dee 0x1aba07ec2af0b61 0x170647881090232))) (q (q (w 0x3f439482db0466 0x1d3c37b846f0e22 0xfaa02ac05509f2 0x170207ec329064a) (w 0x1c4416d823312b6 0x1ca22e0c6f708de 0xcac19385c115ee 0x118c2e4874f0dee)) (q (w 0x102407e856b0eb2 0x1d1419184f900aa 0x19e202ac4fd0a06 0xb42ea40fd89ee) (w 0x1d74293858b09a2 0x1c441958327130e 0x15422c874f08de 0x1d4c07e802d8eb2))))))) (q (q (q (q (q (q (w 0x13ec02a874b09ee 0xc8e312874a81fb 0xc941cf83ad0c99 0xc9c3a085bf064e) (w 0xe7e07e83250dee 0xe7e1cf84f30ea5 0x12fc357819f11d5 0x65411980370232)) (q (w 0x1c4419583270b62 0x1d3c07e86f708de 0xc8c01640fd873e 0x1541cf80fd0ea6) (w 0x1562428530805b 0x1d2a07ec2dd1989 0x13e401c4119847e 0x7b60f6802c832b))) (q (q (w 0xa9c338840f07d5 0x32f43948db90e8a 0xca419281ed0602 0x159c1d2846f0e22) (w 0xe920f6c02d0eb2 0xc0408c823f89fa 0x12a208cc02d0e52 0xc8e1d2802d0ade)) (q (w 0xb4194832b0a51 0xfac20489ee864f 0x1d2c3a283270a86 0x60c65e823f1b72) (w 0xe94194832b064a 0x7b408c846f0e22 0xb41d285730646 0xdcc1ad854a805b)))) (q (q (q (w 0x1600281ba8233 0x2f12005c35b0015 0x9c39c41bb8416 0x4340dc8764804f) (w 0x32c58a876c83db 0x36cc2cf8727100e 0x1b141a682508197 0xf3c06883fd087a)) (q (w 0x114c20487710196 0x167c2e6803909f6 0x82e20484008197 0xd6411fc9610695) (w 0xf14204875f080a 0x201c2cf80390416 0x167c065820b079e 0x101401580248197))) (q (q (w 0x133c3ab86610736 0x79c0cf81f90406 0x102401c85cd03d2 0x6543cf816708aa) (w 0xd641a540258b3e 0x942008405078a 0x1bc6d984090ebe 0x13ec229859f0ee2)) (q (w 0xffa012c5cd0072 0x941c08433071a 0x114c3b8806f0812 0x1b142e6803909f6) (w 0x962cf86730212 0x13b42458b4d187d 0x2c4135852308e2 0x42440386c5004a))))) (q (q (q (q (w 0x114c0b380cb0216 0x17242e68db309f6 0x1e7c20486730072 0x95c2cf8727032a) (w 0x32e0868764804b 0xe4012800f03d9 0x13c426740258ce6 0xe24279896105a2)) (q (w 0xf1411f41ed8372 0x7b4403884d1362 0x11542cf875f0072 0x9441b8673032a) (w 0xdf418f42038812 0x114c4dd828104ae 0x201c06d8573080a 0x9441b8203021a))) (q (q (w 0x167c33985cd0812 0xdf43d88548804b 0x15cc229806f09e6 0x42440386c501b6) (w 0x173407f810b021a 0x167c3b886730072 0xb5401f8db68407 0x201c3b681b9052a)) (q (w 0x167c01c80db019a 0x19cc1408dd10406 0x6cc2a281428417 0x13cc1be423f8372) (w 0x9f411f84b90c66 0x1d7c1408dd10416 0x19cc10180390b3e 0x201c22a81ec8647)))) (q (q (q (w 0xc8c15d817102e6 0x3744105827d047e 0x167c3af80390502 0x36ca0b8c2030ce6) (w 0x5c401c8c2509e6 0x5c601c85cd158a 0x5c433988d90ec9 0x1d7c20a89b083db)) (q (w 0x201c2cf8039070a 0x19cc0f6810b0866 0x7b62cf80390712 0x32a048c51f0121) (w 0x19cc0f688cd02e2 0x31c64682ea8197 0x1db406b86c50b92 0xd2c1ac82ab080a))) (q (q (w 0x32c40389b1078a 0x167c0b887270ebe 0x32e33981ed119a 0x424362809111a9) (w 0x19cc2cf85c90b9a 0x1db46db87650123 0x1d7c06583bb0826 0x167c0b88727004a)) (q (w 0x32e33981ed119a 0x244343841b088d 0x1d5c21d89c31b6e 0x167c0b88727004a) (w 0x9606581ed0072 0x1e7a048c3c50695 0xc32065c16709f2 0x42406b812300be)))))) (q (q (q (q (q (w 0x17340db8453033e 0x6e43af88cd0286 0x1c9c01280390ce6 0x7a20dcc59f02e2) (w 0x6e436241ed8b9a 0x114c0cf81ed00de 0xe43398025036e 0x114c065859f0b9a)) (q (w 0xe433985cd036e 0x167c0b88727004a 0x92065c59f0ee2 0x9601c80cb099a) (w 0x192a065cc251b89 0x37b40328171825a 0x169c41a85cd08a6 0x114a0dcc57300be))) (q (q (w 0x15cc2d385cd1a3e 0x181a101c1b903db 0x1014109835900de 0x16d4334841308ca) (w 0x133426188d90a1a 0x942e684fb08a6 0xe1419782030372 0xf841a5420b8072)) (q (w 0xd420a837e8557 0x343f98b2d06b2 0x342a982ab16ce 0xe427d84530372) (w 0x94101820b0b9a 0x181c03786d6806b 0x233427d8453006a 0x17340dc82030416)))) (q (q (q (w 0x50c3b240358072 0xe1a0dcc10911da 0x80e2d386d1079e 0x2fec581895d1199) (w 0x46c03783fb0dae 0x233404d895c8417 0x2ee40dc409b8216 0x114c105809b0c0e)) (q (w 0xe42e6820309f6 0x133421d409b806a 0x111c1e284968373 0x34012844307fa) (w 0x173427d845316ce 0xd404d802f01ae 0x125c223402f8072 0xe444981ec806b))) (q (q (w 0xe40178a45005e 0x26e1008306805f 0xf341dc89d50829 0x86c27c803683db) (w 0x1c1a101c56d04ce 0x192a013c301004e 0x1cbc24e420b8bb6 0xaee27e87e48557)) (q (w 0xc361a985d11135 0x754024432380e2 0x1262e883010e7a 0x134439f817b0b75) (w 0xeb410484cb1206 0x13ec39b802700e2 0xc043f283030e1e 0xe44067861882f7))))) (q (q (q (q (w 0x313466d854703ea 0x49c395854d0096 0xc0438787e509f6 0x160a0faccbd0606) (w 0x25cc26b83910916 0x7d439f864f09a6 0x4b432583ad0e56 0x13ec39b802700e2)) (q (w 0x32f43f283030e1e 0x26d439f41f58602 0x5ec14081f4864b 0x4b4095864b0092) (w 0x9c39a83e9197a 0xc0c180870f185e 0x3b4083820e82f7 0x128c333822b04fa))) (q (q (w 0x32f406c8c5306de 0x1f9418183010e1e 0x32f4180851c81db 0xc8c34f8438820f) (w 0x40439a84fb08ee 0x1f9407681650946 0x32f418083030e1e 0x1c4186816483eb)) (q (w 0x24fc34584468457 0x13dc0d781f715ca 0x4b4115808516f6 0x48436884fb08ee) (w 0x32f40fa80cf01aa 0x41c20487350fca 0x1c3c076816502f6 0x1cf2042c3030602)))) (q (q (q (w 0x192c39a807109d6 0x30bc0138cbd025a 0x3b618183010e1e 0x9c1d682090649) (w 0x4b43258071185e 0x32f43f284fb0e6e 0x41e18183010e1e 0x1164083862d0495)) (q (w 0x1c3c04280ed09f6 0xaec3f283030602 0x3540808438810b 0x5b465e829f04fa) (w 0x1f94181870f010a 0xaac0b240ed8602 0x9f405880c501b2 0x1c3c042816d197a))) (q (q (w 0x40618087e50606 0x9a083c3010e6a 0xdbc3978c2f0092 0x1cd40768107053a) (w 0xc0438780850576 0x12439a40ed8606 0xa7439787e509fa 0x214181870f053e)) (q (w 0x1c3c013836f0602 0x404024c3030602 0xe442314101985e 0x9dc4c88bed12d2) (w 0x1cac65e87350202 0x1c3c3f2808502da 0x30bc02483030602 0x1263f284fd01da)))))))) (q (q (q (q (q (q (q (w 0x6c40c9825d0cdd 0x8cc30586ff02e6 0x26446bf81050e76 0x21665e80490662) (w 0xd041a284fd0a79 0xc144c8808507aa 0x8c40e18d7e810b 0x1be40248cbd010a)) (q (w 0x6c447540ed860a 0x39c07682790d8e 0x13f40248305197a 0x2c040d8815c81db) (w 0x180c056810504ba 0x17c413c820d02e6 0x186c119860b0a82 0xc1465e808501da))) (q (q (w 0x42423f40858092 0xfa46e88c511afe 0x2160248cbd010a 0x4243f480291ba9) (w 0x12465e80d904fa 0x164c41a40ed810a 0x1c12080c049197a 0x404139885d160e)) (q (w 0xd4c0248cbd0ba2 0xc1438180ed0dfa 0x4060af8071010a 0x41e02488351979) (w 0x4043638b27117a 0x2672080c305197a 0x1c2c05880c513f6 0x174408081d704fa)))) (q (q (q (w 0x1bf41a98049197a 0x214182870301da 0x377437f410180e2 0x32f42f88603020a) (w 0x20d2090c049060a 0x12465e81090186 0x406080812082bb 0x32f408080cf07e9)) (q (w 0x10e2080c0850092 0x20fc57d8331092a 0x48665e80490202 0x187431a8c0d0a15) (w 0x1c42e88a03167e 0x57c65e80d510f2 0x1240808ac108b2 0x5ee042812104e6))) (q (q (w 0x1240bd81b511d5 0x4841398101197a 0x5ee65e80490212 0x2cfc5c084bd0c39) (w 0x21e404281051bea 0x32f409080d50162 0x4160bd804903ae 0x48406a88ed1605)) (q (w 0x4140bd8277197a 0x12f45af863e8327 0xc820d7c071091a 0x7e40d7867d052a) (w 0x13ac32941af85ae 0x9c60781af0eee 0x7dc27b8073015e 0x64c00981b500ee))))) (q (q (q (q (w 0x75c13b8229020a 0x214024807102f6 0x354058810101da 0x21665e8121018a) (w 0x122005c3730015 0x32f2057ccbd0212 0x2002062c0af01ee 0x9bc46240ed8fb2)) (q (w 0x2bc0248107019e 0xc1437e80c50e8e 0x3de65e8085023e 0x3b2080c4c70a71) (w 0x31407b8077167e 0x47c02483050dfa 0xb52076ccbd010a 0x3dc03b8daf015e))) (q (q (w 0x1bf406280490e8e 0x32f4042811f060a 0x1dc0f780ec80ef 0x47c18286fd01ee) (w 0x50a03bccbd010a 0x1c2076c0af11da 0x33c3ec40f79572 0x6d40628cbd01da)) (q (w 0x377436340c58092 0x2bc65e83050246 0x4b432340ed818a 0x3de1828cbd01ee) (w 0x9e07b84f3004d 0x1dc182870306a6 0x221c06140f780e2 0x21408f81bf039a)))) (q (q (q (w 0x3b402686c70956 0x1240628305197a 0x3b402f80f7015e 0x6cc06140f7818a) (w 0x21408f80e70fb2 0x3b402686c70956 0x1240628305197a 0x9a026c0f7015e)) (q (w 0xd4c65e883500be 0x1c403b83050e06 0x2bc02682d504de 0x122013c0850092) (w 0x32f4042811f0186 0x1bfc65e8123015e 0x1343ec80af0092 0x122013c0270092))) (q (q (w 0x13e4061407785aa 0x8c413780270246 0x1bfc65e811f00ee 0x12404280af009a) (w 0x9bc27d815c804f 0x21408f88eb0462 0x12402686ff197a 0xeba013c027015e)) (q (w 0x9b403b8983039a 0x32f404280af004e 0x4b465e40278092 0x13dc22d8720809b) (w 0x1c401387c70606 0x20d405186e080e3 0x9c3e380490212 0x149c3924077997a)))))) (q (q (q (q (q (w 0x29f45a084bd0e12 0xa9c33680770162 0x1c426884d30e4e 0x13f45ce804d1766) (w 0x13ec27b8bb70e42 0x29402d83030212 0x9c0248cbd0f8e 0x60a024c12f004f)) (q (w 0x9c178404d804e 0x1de01e804c80e3 0x4e409f8b8b0db9 0x28e0138266810b) (w 0xe401b82331a75 0x30e485855a815f 0x114c1c08d1b097d 0x1a0c22e86e90892))) (q (q (w 0xdc02685671a5a 0x10543d589d50f42 0x28400b840112f2 0x286013810b013e) (w 0x11443d08d1b057d 0x42c28c873901e6 0x316013845301f2 0x2642b880a10ef5)) (q (w 0x2860628195009a 0x26413c82810bb1 0x42c39c86bf013e 0x27e07c81030d3a) (w 0x9c062cdc50305 0x172c08580c481cf 0x4a2062c027013e 0x1b400240ed8132)))) (q (q (q (w 0x2f43b5833700d2 0x1b8c04580ed0ef6 0x172c39081030d7e 0x1601680c5013e) (w 0x1dea034c10f0ed5 0x140c180690252 0x1e6408186bf0132 0x31404f85cb0e42)) (q (w 0x13f40504005804e 0x246c3bd4005800a 0xf4c21c40698ae2 0x1a6002806880db) (w 0x1a4036c00500d9 0x22e002843880d3 0x1d3204cc4f90f31 0x1a4073409f804e))) (q (q (w 0x3160028b708143 0x10ec1c08cb50131 0x9c56084530ef6 0x17c1c089308133) (w 0x1dec59d87a309f2 0x5c055808b079e 0x39c04c86be81cf 0x1dac00280170156)) (q (w 0x1a40c1808b079e 0x1b405080c5004e 0x1a66b1804c800b 0x171a036cd1b034d) (w 0x304200408b804e 0x28601381e68133 0xc7a060c02703d1 0x9c2c740c5804e))))) (q (q (q (q (w 0x3b6013826881cf 0x99207bc0270c19 0x9c13540f9804e 0x416013887e8207) (w 0x1822083c02d0c89 0xb4307410f805a 0x4860138452823f 0x225a023c027008d)) (q (w 0x2ea094c027005a 0x9c67d402d805a 0x4be01386e48177 0x65a09cc0270a55) (w 0x9c3ba413f804e 0x5ee013843682bb 0x4520c1c02703bd 0x9c0204115804e))) (q (q (w 0x64e01383488083 0x66a0cbc0270379 0x9c3c9419b804e 0x9e0138202835f) (w 0x1bfa0d8c5cb0099 0x1431541bd81fe 0x7366f486268387 0xd742ad84590031)) (q (w 0x1320efc90b080e 0x22ac6968459004e 0x106439081ed0f56 0x17942d980db0032) (w 0x2c43aa86271bd2 0x7340ef878c8033 0x663aa83cd0032 0xb2a0e6c261068d)))) (q (q (q (w 0x46c12941df8ad6 0x176406805c83cf 0x1320f4cd790099 0x18ec02641f5830a) (w 0x80e32e804c83f3 0x1a22106c09f00b5 0x23a115c6c50856 0x23c026424b889e)) (q (w 0x97601c804c84a7 0x33b2132ccff0099 0x40a133ccff0686 0x7ac1a14225844a) (w 0x9a62b7804c83d7 0x9ae22c84b306c9 0x9ce187846b0141 0x9e213ec4fb0241))) (q (q (w 0x9e611985f1015a 0x312153c7d70099 0x2fcc1ea42ab8502 0xafe09a8dac8577) (w 0x278c24085430821 0xbc627b81208597 0x50a180c0bd0205 0xd543ad4303901a)) (q (w 0xc362cf804c860b 0x15d42b483051001 0xc1630e83310672 0x77a18fcced0099) (w 0xc0a190c681066e 0xc0e4938bbb002e 0x112a191c6d30099 0x132126c259049a))))))) (q (q (q (q (q (q (w 0x86402c425989ba 0x13202cc33b07d2 0xdc0264219842a 0xc9e27e8120864b) (w 0xd2a194c0250099 0x514040432b86ae 0xf441f2432f828e 0x51c0a283b68673)) (q (w 0xd1e6a4804c8677 0x4821a4c1cd0099 0x1f7c02641f783ee 0x166c05a858886af) (w 0x2d60668a350542 0x10020a7c14f0675 0x28a1adc3cf01a2 0xd042b240b7816e))) (q (q (w 0x6ba0e3c413038e 0xe413443418072 0xdbe0ec804c86bb 0xd420d6c1ad0241) (w 0x59c2f181030436 0xe1610e804c86a3 0x1e121c3c2df0271 0x18ec03b43898792)) (q (w 0xe6e16b80e68723 0x2c7208bc0bd022d 0xe7e07380f70412 0xe9621384e10a4d) (w 0x132038c07100b5 0x4c18243af904a 0xee63028164876f 0x1a321e8c2090189)))) (q (q (q (w 0x176435043d38b6e 0xf5609a81331172 0x15fc26c81470a1d 0x136419741478636) (w 0x14a197c3cd0afe 0x2cd21f0c7dd0ada 0x4841f2c8ad00de 0x13d43d584fd07d7)) (q (w 0xe402685670cd6 0x246413d43fb89f2 0x25bc17c80d302f2 0x236c2dd841b0a5a) (w 0x13644e58447065e 0xdac313897b06ca 0xf92069c80d079a 0x5946948d330ad6))) (q (q (w 0x13e427e812101a6 0xbe627a811b07f6 0xce40bc87ed04f5 0x143c2968d4d046a) (w 0xc6c31384d9028e 0x20420a3c3cd06ca 0x51c4118d33070e 0xfec27c84f505f2)) (q (w 0x4d434041478236 0x8d6090820111ea 0x3be17e81d501dd 0xeb422d84af0741) (w 0x1cdc077813505de 0x3424057806f1066 0x48427a804d1a1e 0x13e406984fd02ca))))) (q (q (q (q (w 0x4fc0a3811b07f6 0x197a069c4f9028e 0x1ba41c089e707aa 0x1f7469383e11a5a) (w 0x13d41fd80d31026 0xd62048034828f 0x51c27c80d30431 0x51c27c813e81a7)) (q (w 0x51e10180d381a6 0x13213dc4f304b9 0xbe6069865d1b92 0x249418781c900e9) (w 0x123414782930626 0x726099865680eb 0xa4e21184d509ad 0x150c2d381d50c79))) (q (q (w 0x192a17ec6730b72 0xb5c17e813516be 0x371424685a70e5a 0x8d410542fd9b86) (w 0x75414a8573026a 0x371424682fd01ee 0x169c6e1872d09e6 0x34c17c81470072)) (q (w 0x82e0698346828f 0xbe62dd85c30b71 0x34c0798627054d 0x32d409042fd828e) (w 0xc6e27d872d0627 0x189a19cc83304f9 0x94421d434781e6 0xd4c07984f70242)))) (q (q (q (w 0x51c1a381650e5a 0x2802128c0d30e6a 0x13042da8387872a 0xe0418d80370743) (w 0x3cc12884390876 0xd1c0b287350e7e 0x946069814705fa 0xbba18dc4f30429)) (q (w 0x1a6c3b48133034e 0x16a427b812109e6 0x1eaa15cc2b901ea 0xd1e687876f0672) (w 0x22604483390d39 0xf563cc83391a2d 0x3dc09882951b45 0x2241ea831309f6))) (q (q (w 0x4c433a40898702 0x1a4c27d81211ba6 0x5940448d090ed6 0xd1c21c83cd0876) (w 0xae415b80f501e6 0x94417e814701a6 0x3d616b82f88113 0x9ca128c3d10c95)) (q (w 0xade026820100de 0x16e215cc5f3087d 0x9f217cc2d70982 0xacc051431380de) (w 0x202159c5c901ee 0x13cc22c86550582 0x13dc090804d0fae 0xd1e0f687d68583)))))) (q (q (q (q (q (w 0xdb608d836d07d5 0x36c1c0838d080d 0x3f434c832f0dd2 0x1164040821b079a) (w 0x3f40e48698865f 0x18c22c80810436 0xd1c1b68569065e 0xb042e9880d05f6)) (q (w 0x13640a240638fae 0x18c0264145862a 0x2240a380d30416 0x512031c0d306ae) (w 0x22622c83cd01b6 0x224203834d01f5 0x13dc090806f09e6 0x14b2044c3cd101a))) (q (q (w 0x2d7c32580db8266 0x22439c848d0236 0x1cd439e83cd0796 0x4d407740898e5a) (w 0x1cdc25b81a70c96 0x4840378cad09e6 0x5941a9873d09ee 0x3be39a872d0112)) (q (w 0x12d4226861f0be9 0x368a07dccad077a 0x48427d81351356 0x1ce45b180fb1a3e) (w 0x2240b2835301de 0x46c39e87350e5a 0x7fc06d86588113 0x46c2798d090a36)))) (q (q (q (w 0xf3427b81210b52 0x13cc68440db8796 0xad428040ef80de 0x4d46d140fb9942) (w 0x345c68482bf0322 0x7fc27986591a1e 0x4842d480d301f6 0x36c077816509ee)) (q (w 0x18c04484f70242 0x9f206dc0d3028e 0x5163d580ef908a 0x10d41df8b390469) (w 0x20cc07d89310702 0x5940a284fb0242 0x1daa07dc80d03da 0x1402077c0fb01de))) (q (q (w 0x4841008c2500ea 0x1d9c3b186d509f6 0x3bc189876f0ed6 0x278a077c0890b52) (w 0x17bc29d8543006a 0xb2a01acd1708b2 0x196401a8165057e 0x342468b845916be)) (q (w 0x3bc68780af06f2 0x34c04485a901b6 0xd60a3880d00c6 0xd3c0c483390f59) (w 0x18c01a873f1a0e 0xd418d8062806b 0x2be4ea83ba8113 0x2c7206dc80d03d9))))) (q (q (q (q (w 0xacc6d288ab026a 0x1e7439e87ab0e4a 0x22401a806301a6 0x3d409a839e81df) (w 0x3d638e87210cda 0x1ce42d582450409 0xacc30280c50e62 0x26ac07a82890116)) (q (w 0x59408b808501de 0x18c2e480d301b6 0x12b40448147006a 0x1e340578674810b) (w 0x1cb415980b10166 0x20341e680530512 0x2b2c08b82b28113 0x5940a387150e5a))) (q (q (w 0x18c042876f0112 0xee2042c147006a 0x34641a1821b0512 0x22622c8d0f006e) (w 0x594343841b0f19 0xacc05880bd0166 0x1cfc3d987270512 0x18c01a8089010a)) (q (w 0x188a01ac14701a6 0xfc41de83a9020e 0x305439a848d0e62 0x36c12f406389ee) (w 0x2160a380350416 0x185c1c18003044d 0x2db41c7810f0c26 0x18c0904003995a)))) (q (q (q (w 0x1034205800317b6 0x1cd4398811b07e2 0x16b46cd872d0b42 0xcd40ae864a8007) (w 0x13ec0908131026a 0xc64f825f0b5a 0x3524105808502ca 0x51c01a80d30e7a)) (q (w 0x168c17e40038236 0x1162031c0350006 0x32c410d808103da 0xb7c40680858b46) (w 0xc2d18063054e 0xe01a814701a6 0x30a01ac04902c9 0x1dc0014049879a))) (q (q (w 0x22610380c480c7 0x222045c2d7087d 0xa6c0184089850a 0x2be01e82688063) (w 0x347c10082730099 0x992059c7390236 0x107453140c3807a 0x36e20e839881a7)) (q (w 0x24a077c29f0cfd 0x24e1e684bb0906 0x12ec241832d0b29 0x99c02640f5879a) (w 0x24d2083c45501f7 0x11ec2e2810f877e 0x51624c834a822f 0x34620a3c2151a0d))))))))) (q (q (q (q (q (q (q (q (w 0x71a0aec04d09f2 0xcaa0c4c3cd0a6e 0x6462008405078a 0x99a07dc45901f5) (w 0xf3c04c41c788b2 0x13427a8cfe8133 0x71e27a81c68393 0x8162ee85e704e9)) (q (w 0x77a103c03d0691 0xcdc3e0420b8b0a 0x5b60b68120842b 0x4820bfc1e102fd) (w 0x5dc09041b7836e 0x1e603c812082ef 0x6fa03dc1e100f5 0x6d409041bf83c2))) (q (q (w 0x7ce0f98120836b 0x6020f7c1ef0241 0x18dc090418183c2 0x9160f08556844f) (w 0x48212fc1e10b79 0x2e6c0904267970e 0xa165dd812084e7 0x2712159c1e11319)) (q (w 0x7843f142bf83c2 0xb2e0f083f48583 0x48217dc83f0241 0x7844784217842e) (w 0xc0e181812085fb 0x1f32189c1e10b2d 0x378c090431583c2 0x44608881208637)))) (q (q (q (w 0x48204ec1e10139 0x1b04090407380e6 0x9260f082488657 0x482197c8c10241) (w 0x7840cd420f841e 0x29605281208337 0x48219bc3610241 0x15cc09041bb8376)) (q (w 0x34e0f080d28673 0x8d2077c0ef0241 0x55409041e183c2 0x55639186a08243) (w 0x2ea11ac17b0d75 0xb74344813305ca 0x1ce2172c6bf01ee 0xc8402d425184a2))) (q (q (w 0x23dc3aa813503da 0x98406588bb0402 0x13cc1a4827d0512 0x49c2a881548197) (w 0xc361873d04c2 0x32e0e680770196 0x32a0aac2150f31 0xf410840cb89f2)) (q (w 0xc8658b8656842b 0xd0e0658c93035d 0xd1e26982e7046d 0x9842ee86310409) (w 0x8240b842058686 0xc39e86ad1176 0x95420c807082e3 0xd0c130814702e2))))) (q (q (q (q (w 0xb3a038c7390196 0x32c09f4171864e 0x5c6130817100e2 0x32c68381cd0045) (w 0x15e40c4805a839b 0x2b3439e81cd0046 0x9840b880711a0e 0x1ce4065872b0686)) (q (w 0x1941d6823880e3 0x8620b8c1a708b6 0x9620e6c0cb04c2 0xc9c22c42198006) (w 0x137409f4205840a 0x106412a42398006 0xb3e0c484e884b3 0x98406581470431))) (q (q (w 0x8160658205028f 0x4fa10cc0cb0472 0x622102c0cb040a 0x15e4274805b00b2) (w 0x98410c857d040a 0x64a102c0710686 0x64e10282610006 0xb3c038420580ee)) (q (w 0x64c1a1857d00b2 0x984102857900b6 0x32c0e6813e8327 0x1e9c0b886608197) (w 0x64c01080ca827f 0x81c0a3402180e2 0x772010c02109ea 0x91c1a340718736)))) (q (q (q (w 0x51e19a843e8197 0x64e021818b0d19 0x736010870f0e42 0x83a069c49901a5) (w 0x1a7c06c83cb1742 0x81606c81211616 0x81e6128923061d 0x1402107c3f90e59)) (q (w 0x157a10cc72d07c6 0x70413940f381e6 0xa120e0c919055a 0x2c2c2e7827d04d6) (w 0x2e8211cc3cd1a82 0x9ae1e6862706ca 0x9ce13e8d3b0099 0x1974156c3390099))) (q (q (w 0x94409581d4859f 0x1cd4275864a83ab 0x2802128c73d0e5a 0x111c1bb83b1021e) (w 0x43e20c8117067e 0x44a057c0af059d 0xd8c08f80570152 0x122c25385210526)) (q (w 0x17ac2cd8cb10bda 0xa0414682910292 0x1a6462b80f7034a 0x20c099887510b6) (w 0x1b7439a8419007a 0xda202bc0770f06 0x15c32b85150502 0x1d9c30e8797008a)))))) (q (q (q (q (q (w 0x6c13e80af0d76 0x10640778837016a 0xb3c01e81070242 0x1a4167803d03f2) (w 0x43a02bc2cf007a 0x81413e8cff08f2 0x15c167803d0042 0x1da02bc2cf0722)) (q (w 0x1aac029800319da 0x33d402640838042 0x160a057c0030153 0x14dc040832d04de) (w 0x89c20c8239079a 0x3be2168254816b 0x203405780b50069 0x344201ac0570106))) (q (q (w 0xd401e800304fa 0x18e03186ba806b 0x86c06f817704ed 0x176407e855f0502) (w 0x4d443a8d7b10b6 0x8438e87350266 0x20e35d8003007a 0x82458b80710f3d)) (q (w 0x1a1403180830cae 0x1cd400180b5044e 0x8401a871d0d76 0x7a201ac057101a) (w 0xc01e8063816a 0x203401a87210d7e 0x70201ac0570042 0x2c24024867b049a)))) (q (q (q (w 0x364628835f1a82 0x841f48053079a 0xd409681d480e3 0x34246258b5e8107) (w 0x20c02685a905de 0x1c43eb827d025a 0x1f5c139803500ae 0x1c601a805700e2)) (q (w 0xc82041c03d01f5 0x15d46988735025a 0x2d4093816508da 0x341db40b5844e) (w 0x89c3428077016a 0x2d43aa8062816b 0x1c401e827d0106 0x73401ac03500ae))) (q (q (w 0x1afc351802280af 0x18e01a80030cba 0xe9c103407180ee 0x18ec20c89c30402) (w 0xd403180711ac6 0x14409a875080c7 0x1afc246820105ca 0x1b0c35d86ad0d66)) (q (w 0x1c603b80350006 0x270a041c00319e9 0x10641e680b58762 0x192c1d680b281bf) (w 0x1ce4356872d0e6a 0xb5c07540b3806a 0x4cc07a81dd02ca 0x25f43cf80eb8106))))) (q (q (q (q (w 0x2cc06f81650aea 0x20c2e4813311ee 0x2ce01a806300e2 0x15d41d389c302c9) (w 0x1ab43968735056e 0x1c404185c90e72 0x3d40a340fb806a 0x3f40c58d7a81fb)) (q (w 0x2143d640fd8106 0x14646bc874901ea 0x2cc038808300c6 0x18c03880fd01f6) (w 0x18e07d80b3006a 0x1d0c18288330099 0x5c39587550d62 0xd4031800d0026))) (q (q (w 0x4e1288738801b 0xf8c07b82951c19 0x4b4009876f024e 0x19459a4017801a) (w 0x10fc15a82dd0c82 0x4c00b8035009a 0x4e006812d024e 0x49c00985190335)) (q (w 0x4e0068035025a 0x4a00bc39d1849 0x49c006401380ee 0x174c6a482b900c7) (w 0x10fa032c013006a 0x3643c6407190b6 0x15bc2ba81650832 0x20c03180708107)))) (q (q (q (w 0x15c006801300ca 0x1940418799006a 0x3600680570026 0x840ae4013864e) (w 0x13e46884035801a 0x4a02bc003009a 0x13e464940638422 0x1c627c800c80cb)) (q (w 0x10d419f839313ad 0x49c62684c11836 0xdc18c826b045a 0x18c03280711a0e) (w 0xd6006803500ae 0x15e32581710e6d 0xd600982150069 0x14434482dd0bbd))) (q (q (w 0x319a031c1350266 0x8045e1806316ce 0xc00686bf0d5a 0x64c38740638026) (w 0x69c6a940658042 0x19ac27c812d1a1a 0x9ac41140858ace 0x4b4031406580ca)) (q (w 0x3d62db869a8167 0x10fc16e8dcf0c81 0x49c100821901ea 0x21403280710166) (w 0x18c0098035001a 0x357c1358d3280cb 0x8403180650e42 0x190a031c035001a))))))) (q (q (q (q (q (q (w 0xf1460d40659572 0x18c4e184970766 0x15c40b2800d09f2 0x13941034085806a) (w 0x59420c808511ee 0x4c03180350ae2 0xb5c0ee8334810b 0x4cc07ac43f0167)) (q (w 0x3ee04280630026 0x3f610783110ca1 0x77409f405780ae 0x15c09c897d05ae) (w 0x23dc5b382c101fa 0x4c04284f901f6 0x315a02bc00d00c6 0x172409987490a32))) (q (q (w 0x1c468d80350e72 0x346c367801300ae 0x15e02b801300e2 0x1c601083d30e1d) (w 0x3645dc893f0321 0x4b447b812700e2 0x59420c861506b6 0x15c03180350ae2)) (q (w 0x15a01ac013001a 0x3d41934071825a 0x15c031800d024e 0x13e40364035806a) (w 0x1c432d876b001a 0x1d7a009c013006a 0x15c421f827505be 0xf402c8165009a)))) (q (q (q (w 0x1d5419380630afa 0x4c19983310e56 0x2d9c032400d801a 0x13cc68840138d66) (w 0xe001800d015e 0xc01ac4f50019 0x15e178800c8007 0x106400683c50a25)) (q (w 0x1660018419016a 0xc01e863b0421 0xa031c05900ae 0x200c6984065842a) (w 0x18c09980eb0cae 0x15c03285750e6a 0x1e5a036c05902ca 0x2cc18581a909e6))) (q (q (w 0xc01e806d1af6 0x15d439a8063001a 0x1640b2805700ca 0xc0c2807680c7) (w 0xc22001c06300b2 0xd4001405985c2 0x18e279800c8007 0x19740318c930421)) (q (w 0x18e00684f500ae 0x49c00140658186 0x1c603b806280db 0x216c12f80f30fd1) (w 0x15bc06c83130e6a 0x1b401e80710c76 0xc032806300ae 0x13cc68c4035806a))))) (q (q (q (q (w 0x843ef800d009a 0x368c1b88d0e8043 0xbc4279804d05de 0x34001812d0256) (w 0x139c48c8c1880c7 0x161c20a8d410552 0x4ac3c683cd0bde 0xd42798459024e)) (q (w 0x1f5c00180d9001a 0x3427a802100c6 0x13cc0e3804c8043 0x18e0068021007a) (w 0x3641e685cf1a81 0x1cd4041804c80cb 0xc03184f5007a 0x35da036c00d0042))) (q (q (w 0x1b40268083033a 0x4b427a87d500ca 0x18c02b84f3007a 0xd400680210006) (w 0x361578003901a 0x3a421c84c71535 0xc07f82f31902 0xd667f82ac8043)) (q (w 0x2b4416a85330871 0x8a4001403d8006 0x18e176800280af 0xa032c1b30005) (w 0x11a4001406d836e 0x1de086800280e3 0xa041c10b0005 0x424001408581fe)))) (q (q (q (w 0x2ce1648002815f 0xa05ac2c50005 0xb4400140c3859a 0x3ae16a800281d3) (w 0xa079c00d0275 0x6b400140f58466 0x3f60da800281f7 0xa07fc2310005)) (q (w 0xb1c00141078586 0x42e29880028213 0xa086ca450005 0x29ac001410f848a) (w 0x45e53680028227 0xa08fc5590005 0x162c00141218a7e 0x4ee2d780028273))) (q (q (w 0xa09fcad50005 0x14d400141478bc2 0x5762fe80028293 0xa0b2c6010005) (w 0x3402341718c16 0x11e4ca8002801b 0xa0c2c6210005 0xb2c001418b9ba2)) (q (w 0x64e35380028323 0xa0cdc6b90005 0xbec001419d92b6 0x69e36f8002834b) (w 0xa0d4c6ef0005 0xb6400141ad842e 0x6d617e80028367 0xa0dbc6ff0005)))))) (q (q (q (q (q (w 0xc5400140a7814e 0x71e39d80028383 0xa04ac0950005 0xb6c001417d82fa) (w 0x75618d8002839b 0xa070c0e10005 0x75c00141118222 0xfe01f800283af)) (q (w 0xa0d5c1ab0005 0x2b400141e98956 0x8163b28002815b 0xa103c3ed0005) (w 0x10a4001420985ea 0x8562978002841f 0xa0ccc1990005 0x8bc00141d183a2))) (q (q (w 0x27604e8002842f 0xa0e7c1cf0005 0x2ac00142198f0e 0x1ce03980028157) (w 0xa114cad10005 0x23ac001422d8656 0x8c62f88002845f 0xa08ac1150005)) (q (w 0x2940014233865e 0x8e619b8002814b 0xa122c3730005 0x36bc001405580aa) (w 0x46608c8002849b 0xa005c00b0005 0x8fc00141bd837a 0x94641a8002847f)))) (q (q (q (w 0xa12fc6950005 0x9e400140198032 0x161c264833a8007 0x7720f5c3cd03d6) (w 0x13640f5426b816a 0x3d401b41eb879a 0x9ce101826f8072 0x9d614f816d03ad)) (q (w 0x9e613e826f0099 0x74c0bb819903ed 0x5360ea82ff029a 0x75a073c2e901cd) (w 0x3ec0f7854b0536 0x464119417784ea 0x7cc59d411981f6 0x2bc21c803d0e12))) (q (q (w 0x666052827d0472 0x9420eac0a5063d 0x5de07e81771b22 0x8bc01f81a50499) (w 0x972088c11102ee 0xf601e87df00da 0x10e2036c1010875 0xb4c12541018792)) (q (w 0x1f7c1df804d1a3a 0x47c083832482ef 0x5dc21c411f8872 0x189c02d827d023e) (w 0x10ea08fc7df007a 0xbc40bbc5b5070e 0xb4c3df808e83df 0x18e40f783571a3a))))) (q (q (q (q (w 0x10e41df811f01d6 0xf4313805b04fa 0x41c247403d8fbe 0x1a340738726823f) (w 0x294c1e340e78086 0xe41ab4107820e 0xdc1ab41f384fa 0x2d419242398166)) (q (w 0xf413e8238816b 0x1ba41ca8c1a8473 0x2040f5896f0b76 0x92e03b8085079a) (w 0x16ec26089cb1835 0x1dc042896f0b72 0xa463ef8325051b 0x13409e89eb011d))) (q (q (w 0x1f7c05a80c30436 0x92c11c829100b6 0xf40f9827d08b2 0x1aac68e817a816b) (w 0x9f414880b50d76 0xd5201ec03d03e6 0x177205ac3cd1816 0x10643c640c384d6)) (q (w 0x7ba0bdc0b10442 0x89c13e84bb0186 0x5845b08d9c8187 0x76467382d30746) (w 0x56435e4161809a 0x33b41d3849702c2 0xbc406f844700b6 0x30c113838904fa)))) (q (q (q (w 0xfc20acc03d006a 0x5ec02d804d05a6 0x102420c842d011a 0xd413e80c302b2) (w 0xf60cc8035807a 0x7ba046c1d50069 0x5ba061c4390982 0x4f404782d303be)) (q (w 0x4ac04680370186 0xf413e80a500b6 0xd201ec035015e 0x2cc40d640c38256) (w 0x2c41f7840912d2 0xefc260807904a2 0x29402d843900e2 0x2945a081a480e3))) (q (q (w 0xe4038803680f3 0x33b40618079011a 0x9f401e8035014a 0xaf201ac035015e) (w 0x47c07a403d84da 0xc0c153405780ae 0x15c023854b02da 0x3ec13e803504de)) (q (w 0x9f4139404781fa 0xf5c0834057806a 0xd402b80f5038e 0x11e023827d08b2) (w 0x11c0db804100e5 0x7e2023c27d006a 0x4642a582150062 0x9d413e826f01f6)))))))) (q (q (q (q (q (q (q (w 0x10bc2844031806a 0x7da038c4190b1a 0x10ec384804f007a 0x5240e881d300e2) (w 0x3a407580ff007e 0x75a01ec1b704ea 0xc401e403f857a 0xbc413e8035008e)) (q (w 0x9fc12783dc807b 0x99c218404784ee 0xa1419f834513a6 0x20c2dd823309de) (w 0x2cc07d827d006a 0x66a038c03d0212 0x1c402b81930d92 0x3f413e8459006a))) (q (q (w 0x11a038c2f1007a 0x11e14281410296 0xa9a039c0970d69 0x594364822d008e) (w 0x9bc22c805701ea 0x9f401a8071007a 0xd2018c031008f 0x1dc30e405784f2)) (q (w 0x18ec2b782850106 0x15e01e803500ae 0x17740de86c90299 0x116402b81650276) (w 0xd4023803d04fa 0x6ec09b40578062 0xc40428077049a 0xfc13682a1007a)))) (q (q (q (w 0x3d413a814903a2 0xbc402b8035008e 0xc408880468063 0xc3a018c327006a) (w 0x30cc55c4035874e 0xf66d986610ee2 0x6e401c8cff0421 0x14cc07540478062)) (q (w 0x1c6566803080af 0x1e66538cb90edd 0x11e02380570871 0x360e28b290019) (w 0x15e10f828301f1 0x56c33e848b040d 0x134426d859c811b 0x1d439284750aba))) (q (q (w 0xa0438c86cb0b5a 0x29605c822480eb 0x11d4268870d0119 0x1e72046c7990062) (w 0x1e64018808d159a 0x8043cc40b389e6 0xc43cf80b309e6 0x2e66c680308167)) (q (w 0x1dac58a81350ce9 0x2e403780610ca2 0x45c03e40b98062 0x2e435f86c5184a) (w 0x167c059803104ae 0x1f602382650072 0x167c114819f01c9 0x16c05e81148173))))) (q (q (q (q (w 0x90434082a3103a 0x18c01881670aba 0xcc043837e80c7 0xec022862b06b2) (w 0x1a04058802d083e 0x16341a5824109da 0x1eac145822300b6 0x142f48063094a)) (q (w 0x7f40fd86e30f12 0x54c0bf82430402 0x23dc4b080b302ce 0x1bc1d5402d8062) (w 0x33fc12b80b9005a 0xe42cf80b302ce 0x1f4018804704ca 0xb427988d2805b))) (q (q (w 0x99401c803100fa 0x18cc03a8c24805b 0x169401880338e42 0x8042cf8727062e) (w 0xb438e84f30e42 0xc402382650072 0x113c2928102805b 0x1c9c6198167017a)) (q (w 0x167c0128d730f3e 0xee67f803104ca 0xec022c30d0d89 0xd441f9403b99fe) (w 0x15c0528128808f 0x1b5421f82010112 0x1ac18e8c470ec6 0x2343ce406380de)))) (q (q (q (w 0x83c1008071047a 0x20c01887990ece 0xb401d826509e6 0xeac29185e280d7) (w 0x1ac0b380a10206 0x9942798cff0062 0x33fc0188063017a 0x9040f0406389e6)) (q (w 0x1ac0b380a10062 0x13cc031805b005e 0xbe67f803104ca 0x224220800d087d) (w 0x13cc35f400d8402 0x12b402b800d00c7 0x1aec0b386b70d4a 0x3667f8031005e))) (q (q (w 0x12b4019823d0411 0x1c84100871d062e 0x99404188b70062 0xc401d800d09e6) (w 0x3667f825d005a 0x238c11b402d89ea 0xc1c0d182d7048e 0x119c10081e50a0a)) (q (w 0x13401885670d96 0xb401c871f0e42 0x22dc1a086ab001a 0xc2016c0310682) (w 0x13e4016402f8046 0x4079402d801a 0x17a42fd85ff02d6 0x7940c3828f038a)))))) (q (q (q (q (q (w 0x665c8505060e 0xce0068195035d 0xc4021842b0d19 0x3427a87270e42) (w 0x4fa006c02d0066 0x5cc0eb40218042 0x15ec0c5402d853e 0x75c25089d88067)) (q (w 0x5a01dc29f134e 0x2c0c0801500fe 0x106401d825b03a2 0x158c23040178062) (w 0x15e20c8245109a 0x43402b82690c39 0xc41898017004a 0x125c53c87f2802f))) (q (q (w 0x111c1d883c50926 0x5c010c0210886 0x197419484f9001a 0x5e27c800d002e) (w 0x70c126820f0425 0xc44db810d08c6 0x3402681d10016 0x9627c80170c76)) (q (w 0xdf410782ab007d 0xc42cf8db30ee2 0x18ec0068025009a 0x111a012c4f9002e) (w 0x2db41c083a707be 0x1584223403f996a 0x56c18784d1074e 0x8043bf8777091a)))) (q (q (q (w 0x1e0c000879c80af 0xc403782010dba 0x9840378057007e 0xd422340018062) (w 0x12346e9867505ee 0x80400087670ede 0x5c27c84ad0062 0x1e62000c00d004a)) (q (w 0xc743b5877b007e 0x5c27c80310002 0x198409a876c8003 0x30cc0378ab91ba6) (w 0x36cc6db8d730ee2 0x402680310b3e 0x13e400b863b004a 0x181c5a581908003))) (q (q (w 0x43401881130016 0x199409a8012802f 0x8435a8dd30b0a 0x1afc27c80170d86) (w 0x1140008031001a 0x13e400086bb0ade 0x18cc0658c248003 0x1043d540138402)) (q (w 0x70416b809a802f 0x242010c1d10292 0x201c012c4d9033a 0x270c1da8634806b) (w 0x21ba01fc031004a 0xfc01a404589ca 0x1064069803313ea 0x80401c804d08ae))))) (q (q (q (q (w 0x1b6400940338062 0x15c401987790f02 0x119c2be8039009a 0x34000802d0042) (w 0x40188d7d0062 0x54c1cd848e8067 0x8610081d10042 0x1bac01080130f65)) (q (w 0xe402685670f4a 0x4018800d08ce 0xe401982030066 0x153c00a40138002) (w 0x18aa00ac1d104be 0x106406989f5004a 0xc402685710ef6 0x5c002803908ae))) (q (q (w 0xe4006801300d2 0x45c5be40058002 0x1146ba401383a2 0xb400986c50046) (w 0x1afc00086bd0072 0x5e0068031000a 0x400b80410d85 0xd7435d4017800a)) (q (w 0x60008005002e 0x139c28b400589ea 0x11f455b8010802f 0x15bc18984190c3a) (w 0x1340e8800b0c76 0x400684f30072 0x1602006c0050062 0x9ec31d80db0832)))) (q (q (q (w 0x360008005001a 0x197412e84f30001 0x1982000c00d000a 0x75a002c687026a) (w 0x50c102400d8542 0x8f40ab81be8023 0x198a010c1b5040a 0xa1c34386810856)) (q (w 0x5f400840338a92 0x13d40fc40118002 0xfe0df80e8806b 0x1ea020c353008d) (w 0x10e459d8045825a 0x444980310022 0x11602281228023 0x4412680eb1b22))) (q (q (w 0x4600080311126 0x846be80d30049 0xe40e484570062 0x4401c83230022) (w 0x23dc01980e6804b 0xe4012820c8067 0x34402240258022 0x941068047801e)) (q (w 0xc400880390002 0x364446883a804b 0x2002023c7e9008e 0x940238039013e) (w 0x15e01880010022 0x63422f801708c5 0x75c0258847093e 0xc4016829f1afa))))))) (q (q (w 0x401c80a7070a 0x1e045d58652802f 0x15c43b0877b0ef2 0xe401a8039009a) (w 0x15c0968017006b 0x40088025008e 0x33c02240118062 0xc40128011001e)) (q (w 0x1064015400f8002 0xf1403683288023 0x4944b084150806 0x81401880070042) (w 0x48c00886d30012 0x5e007800101ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,13020414067),(1,103366442541170),(2,138546786795536),(5,136901479989383),(6,136901479940249),(7,106662963757171),(8,136903627235463),(9,9335173998220837896222),(10,9335174029557926002800),(11,968380584727625843),(12,131955824672880),(13,14429650968),(14,1121515066619011186),(15,128654806835287),(16,70728875755933253222948911),(17,67078129066031),(19,8522949771332191445014),(22,136904701305001),(23,106660816142449),(24,1589294),(25,76171181892617922881388591),(26,1135035763320291443),(27,15704932475),(28,15704481907),(29,9187559539076259831977),(30,5111761500857625778015046277455886),(31,8633922997794351693871),(32,35667112099767346803367958),(33,12215099446),(36,8671005660768304808050),(38,999542),(40,1116979579207491614),(41,118209714733110),(42,1040456320774488178),(44,9335174030106003652638),(45,14362787926),(46,9335169513316062281843),(49,129203220381726),(50,15772000427),(51,9335174026812032729202),(57,74960153126165587390046238),(59,1269899),(60,74961887138102021326233631),(64,124259243802738),(66,1286299),(69,12684501039),(71,1135035761172635702),(73,9335174030109829513330),(74,16174719090),(75,9150553435097082044446),(76,118761685459091),(78,8486331036853211119663),(80,26391433494542),(81,531455546046693398),(84,1117019162029277214),(85,128655880773755),(86,846777345394131058),(87,1302683),(90,1121522765482360946),(91,4353823445353052389401),(93,7583760432),(96,25841342136334),(98,458800),(99,4026982425),(110,65289927304997658451706002),(111,136904634458226),(112,139103456174248),(115,138550679355440),(118,531455546046595094),(119,139104932274290),(120,1080950775745994782),(122,12282388594),(123,491576),(128,14295449714),(129,531454995955236886),(130,8389066781),(133,100616455241842),(135,8486331036854419079215),(142,76170812840636257952718879),(144,139103389261938),(151,136351656902704),(156,1139547610090496114),(158,1135043461243691128),(162,9187528014428355788994),(163,9298276030114432475250),(167,76171477094560799264915570),(170,594280736445546431564753592367),(174,134155586691186),(178,103366375325810),(180,4169428079254035619857),(183,1135035759159369752),(184,101167352037490),(186,1121523315305283751),(187,1139544862251368602),(188,8634044598283698094194),(189,9187298290711158210583),(193,1062944631224893496),(194,1058449278807416946),(196,1121523315238256754),(199,977345996164579350),(203,1135035759561981982),(208,9298212935736029659259),(211,1040449723704598642),(212,103366375071858),(213,9335174025712857014386),(216,1080990366620926064),(217,1135006074090520730),(218,1053940179675463727),(222,100616723734642),(225,131950657454192),(229,824242854582894622),(230,12281856078),(231,100616924930162),(232,16980041901),(236,138554169581646),(238,139104932561010),(241,1035927979517992976),(242,216198623455862798),(243,819738698756382743),(244,100615649935474),(245,623996741834741923780366876786),(246,129207046258802),(248,463914196019830801),(250,1035945572643586078),(260,801708361220743182),(261,69519064343951857122787353),(264,8188248111),(266,12282126450),(267,15704957051),(268,129204898324594),(270,136353804116083),(272,963870386419859479),(273,544983387358937119),(277,9297870667660229206046),(279,11946770591),(280,101167351783538),(282,1035914783901540382),(283,2434168959531839468935591106019362),(285,136355616571511),(287,71031550067823011547111570),(292,7969961792936845852719),(296,10671538318),(297,1135035761172594742),(298,139104932790386),(300,139104932782194),(311,15704973435),(312,1053968765031506022),(325,1117024661197946937),(326,9335106442026732970098),(331,2434136757675242939008448914014232),(338,9150666011342126047262),(344,66524144853009),(345,9187564044321865908271),(349,8855401041709117866099),(351,8486331036855090610223),(373,531454995955179545),(380,1139526716214886461),(384,4353823444802960932895),(387,4026925087),(398,1080950779504091151),(414,549504031027224607),(435,136905573720217),(437,118211527327858),(439,138554169540686),(440,66523607801873),(442,119310703411353),(445,1139547609419292786),(450,136353804140659),(453,128656552321162),(459,1139547609016713330),(461,1548336),(464,76473413581739000790933618),(466,76473745627639225120923762),(471,1117010365936255006),(472,1035946675981140177),(480,15704481843),(481,32988503203857),(486,14430134386),(492,136904768413849),(493,37178933529134280510529561),(499,127005807738934),(522,119311441690818),(523,129204830994486),(528,1121514514984001650),(530,9335174016363585175666),(533,68727060422685),(546,8744679993739030749206),(550,194621209395299),(556,15705358563),(561,136903761952962),(569,752167665808498758),(577,9335174016915689980018),(580,1135033560404377661),(584,968375087236694151),(589,1117019165787373615),(605,139104933027954),(608,134704335839346),(610,968389930576674995),(622,136347428249630),(623,126456051982414),(626,16711868497),(630,4353683833213707083798),(639,136905641074802),(642,3758489631),(643,1103499570611110003),(648,16712081624),(649,132505648398530),(659,139104932954226),(676,1135039057962139695),(682,3758481425),(706,1035914781552861214),(729,118207768748146),(763,13097638680887109738530),(770,391843957598208031),(771,711649014735487006),(776,1139547610761625714),(787,14429667442),(788,1139547609419415666),(791,30789479948305),(797,126458199466099),(871,1080950781651574826),(883,963857191877664907),(886,139104597450957),(893,9335174016363719229554),(950,1134990677236408344),(1002,1974499),(1003,136354878636151),(1006,136353804632183),(1007,136354878374007),(1008,126456051982423),(1013,4353683833214512390166),(1030,195),(1033,136351656632398),(1034,963870386419589150),(1036,1135024766056366199),(1039,1121496924475826326),(1042,1117010365936230430),(1043,1116992773750186014),(1072,1135035759427665981),(1079,563012083009585199),(1080,216198623187427342),(1103,1117021357562339383),(1104,819738704729284624),(1116,136351656902713),(1123,139104597450987),(1124,8855473083357954695207),(1147,131951059410991),(1153,563012083009585200),(1156,4390834039735166820383),(1158,15772303499),(1164,136351858401432),(1200,15772262554),(1202,8254881848),(1205,6715263390866586460175),(1237,1139478333810728985),(1269,544983387359035423),(1306,972895730301067417),(1381,136351656296505),(1382,66528037232687),(1406,1135011021960085660),(1431,508950193568358414),(1434,62125561430030),(1440,963870386017198219),(1453,139104597401805),(1458,711647911263723535),(1459,86871082655759),(1462,463918595744325646),(1471,9187455916698049331334),(1511,544997684567400495),(1537,1058445978594369566),(1554,7583760431),(1571,1035927975088218151),(1581,968375087236792473),(1588,124806650757288),(1612,963870386016215063),(1619,9150620988537844391975),(1623,391843957598109727),(1652,136905573728409),(1654,126458199982199),(1678,1135035759562022942),(1689,1117024663345487984),(1721,1135024762096869462),(1726,131957100691503),(1736,7158160953350030549130),(1749,4169428079254035374094),(1755,1135043453794582643),(1774,11476877451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574600 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4b427982bb0871 0x40078009002e 0x2400380310042 0xf46b94017801e) (w 0x13cc31d804d0b3e 0xd4091805f09f2 0x4b4005801103a2 0x1052005c0d50246)) (q (w 0x48c018824912c2 0x231c15d40118002 0x1982010c4390a0e 0x167c6db876d06e2) (w 0x4410e8021009a 0x3540968009000e 0x400780170016 0x2bf401f40098062))) (q (q (w 0x124413f805d1232 0x49c09680070492 0xe1406a81230052 0x5c00580090072) (w 0x1e0008031001e 0x2bc003812b0001 0x2d6c23140018002 0x1e00084bb04aa)) (q (w 0x88a004c00103d9 0x30943d587211192 0x16c27988b901e2 0x1c01884f90012) (w 0x3e14082308017 0x1e62008cc250061 0x1eac340877b07b6 0x3d4037804d0412)))) (q (q (q (w 0x1f5c0188001039a 0x13cc27c8009054a 0x1e01880070016 0x2633a82870e29) (w 0x8043d580270e41 0x2e018833d0a0a 0xc414380410cf9 0x10c082868c802f)) (q (w 0x13cc46440218e4e 0x86612802109da 0x840f380531931 0x6c2010c0010062) (w 0x17240188c2509e6 0x8627c80070042 0x3b405880490441 0x1aac60186bb02ce))) (q (q (w 0x13e401880010042 0x5c00d86768043 0x80420b4017850e 0x5ec018801701ce) (w 0x33b200bc8b90002 0xa040038017016a 0x8445c80010012 0x67c0de401789f2)) (q (w 0x5440af82ff0182 0x43c0b8800302a6 0x18a001c0310002 0x309400c40118022) (w 0x1524099865a8043 0xc1408c250aaa 0x40e6803100de 0xec10a8b7e804b))))) (q (q (q (q (w 0x144087809d0462 0xc401280110502 0x5c279800709f2 0x120c45c40078002) (w 0x86c26280a301ba 0xcf401b82170156 0xbaa008c0010062 0x23c00f816f0436)) (q (w 0x7641084017867a 0x4200bc031002e 0x46000805303ce 0x6427a8c4709d9) (w 0x1c5400481e7184a 0xc400380010022 0x64049823a8023 0x14c00080311212))) (q (q (w 0x96440940258002 0x460008011004a 0xdbc17583c10679 0xc4003800100a6) (w 0x1222012c0110036 0x6427a81e30266 0x24242bb80c70c5e 0x14c0008031050e)) (q (w 0x62440940278002 0x44012802709be 0x118a008c0010036 0x18a42938409088a) (w 0x43f582811172 0xc419e801f0436 0xefc0c786fa8037 0xa344d584390e4a)))) (q (q (q (w 0xcf400f801b0cda 0x6e00b80010062 0xa344b282f90871 0x6c0048211003e) (w 0xc40038001002e 0x5e008822100b6 0x13d40ee808b0e41 0xf9a00dc0010062)) (q (w 0x1a3400d88190856 0x1f843ee85790086 0xc4008805b002e 0xdc14686268023) (w 0x82a00bc001009a 0x1afc02c86c309ea 0x400b805b184a 0x1aac33282870062))) (q (q (w 0x62435d4017832e 0x5c41388150aee 0x1c00886ab0002 0x6ac1fb85948023) (w 0xe5c25d845900aa 0x5e00080f50272 0x284140815f02e1 0x40188201184a)) (q (w 0x963ea80808037 0x9e3eb84f51a65 0x9600080f50049 0x734018806f0035) (w 0x25c612401b8002 0x6400d80f5002e 0x5e0188001004a 0x69c303839b0351)))))) (q (q (q (q (q (w 0x6c10082151afa 0xc400080250032 0x6d200cc0070022 0x3d401881e90dce) (w 0x3c0e140298002 0x5404280770a92 0x40188d7d005a 0xc2c88510801f)) (q (w 0x13d43ea815d0272 0x64014801b001e 0x734018806f000e 0x9a007c0010022) (w 0x9bc007804d0036 0x3e00380110032 0xb400980850455 0x4e01886bf1afa))) (q (q (w 0x9bc00984f503e9 0x3c00380110052 0x6400783af0032 0x1e003801104de) (w 0x952007c0af0c4d 0x425d86ed08c6 0x8bc6c881e88023 0x4e00080f5015e)) (q (w 0x49c23182550065 0xc4057812d12c2 0x56003800109e6 0x4b401888f7025d) (w 0x562798007002a 0x6600084bb02ed 0x2bc01880150066 0x9e0038127025a)))) (q (q (q (w 0x5ba014c4f501bd 0x19f2015c04d016e 0x2414388a103e2 0xa402d8ced0056) (w 0x4404a81b30436 0xc400a802709ea 0x1c093812d015e 0x21bc39340098002)) (q (w 0x2bc39083ad0032 0x1c5409686490e3e 0x33b412940198062 0x14c00c84f50022) (w 0x1c00a80010012 0x1341d0801e8013 0x3c21d843900b6 0x1c05780150002))) (q (q (w 0xac10d801e8023 0x46c26e8011009a 0x5402d80091172 0x440474019800e) (w 0x5400c87dd009a 0xc400080210012 0x942008c0091172 0xcfc1c58b41009e)) (q (w 0x3c21d85130862 0x4400080af0202 0x2600a80070012 0x2bc0098ddd045d) (w 0x400480f5000e 0x166c27f8144800f 0x65a004c0010b32 0x9c43cf400f904e))))) (q (q (q (q (w 0xc465381028023 0x138c30840138fbe 0x741bd842501c2 0x19c1d280070002) (w 0x17da00ac0070002 0x32bc438844d0506 0x1b8c464878902aa 0xc400086bf063a)) (q (w 0x7610880308033 0x7e43882630a09 0x58c17182e7052d 0xc443883070a0a) (w 0x1e2010c00701c6 0xbfa013c201159a 0x8fc0a98151037a 0x2fc06480ad057e))) (q (q (w 0xc440f82a1001a 0x13e400080f5000e 0xc4098811c8053 0x21c2015c007026a) (w 0x4d401888f716ce 0xac0b384f3000e 0x82015c4f90062 0x1c74324896b03fe)) (q (w 0xac36587190e4e 0x4d427c857d0062 0x6200ac015000e 0x1c5200cc031004e) (w 0x1c7432487211b56 0x13e42798b670032 0x4d40f6805b0fba 0x12b400380010062)))) (q (q (q (w 0x24340a74015802a 0x16cc20d83cd0132 0x18a00cc0070002 0x7b4321805b02d2) (w 0x1aec0038031026a 0x54359800109f2 0x59416b8306802b 0x23dc00086cf033e)) (q (w 0x12ec1b340218062 0x2ea013c0070002 0xeb40138b6d00e6 0x8435d86bf0c86) (w 0x4d427c8b6511ee 0x73427980f5000e 0x860188001002a 0x1940c281db0305))) (q (q (w 0xa640a38c69039e 0x1bc0018281053a 0xc400081cd000e 0x11ca001c02909f2) (w 0x72c35a810b0b0a 0x1b0c00382190032 0x1aec00084f30d7e 0x84014800309f2)) (q (w 0x12c411b4003802a 0xc1c0f28283038a 0x7200ac2010c0a 0xc0402d40198af2) (w 0x1bac0378014803b 0x31444f82891596 0x5601b821b0402 0x543b5828b0015))))))) (q (q (q (q (q (w 0x2f42e4803108ce 0x56144813c8017 0xdc10d80bd0025 0x4e01b821b13d6) (w 0x42a007c003001d 0x3d400380cd02f2 0x407740218002 0xdac2234027800e)) (q (w 0xa600380010836 0x192438a8381165d 0xa3400587210876 0xa402d84f516ce) (w 0xc01b80010062 0x2e0138007026a 0x106c1e683b1088d 0x16a015c0070002))) (q (q (w 0x2c001802b0026 0x12c459a4013804e 0x10e2015c031179e 0xdd437684c1051a) (w 0x1c7401587210a26 0x4c38f896b0e4a 0x40188121004e 0x11640038135006e)) (q (w 0x111a005c0030016 0x2426084350726 0x23dc062828119d2 0xc4216813509ea) (w 0x2182004c001000e 0x18bc09880050b42 0xc4004801501ee 0x23c01b800701c6)))) (q (q (q (w 0x189a002c0030016 0x1c21081a100ee 0x172400e80010156 0x440b380370436) (w 0xc005808f000a 0x88c02d40098062 0x59c004813d03d6 0x23c00284590022)) (q (w 0xc00080310016 0x9c15886c2800b 0x1aac68e81350c86 0xc0038031000a) (w 0xa43ee804d000b 0xf0a005c0270013 0x1924346872705d2 0x4d402d80190086))) (q (q (w 0x2c00280310312 0x2600480070002 0x39a008c135000d 0x78c03081ff003e) (w 0x2c0028011009a 0x240a004c0310012 0x1afc011881509ca 0x4d432181ff09ea)) (q (w 0x3c11a8031000e 0x2435586bd0d8a 0x1600180050016 0x32415981751af9) (w 0x207c150800d07b2 0x3d40038031085a 0x6c69940098002 0xc13782110012))))) (q (q (w 0xc0108031000a 0x3627a800b800a 0x9bc00580250935 0xc00280090062) (w 0x121c0a3400b801a 0x316c00b8a350216 0x3d4003841b019a 0xba000c0090002)) (q (w 0x13d435f8001104a 0xc002800904de 0x2400580a90016 0x6001800504de) (w 0x2034000812b000d 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h32 h80 h95 h96 h103 h109 h110 h111 h112 h123 h125 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574600 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1191 32),(R (R Z2219 u111 111) u123 123),Z3559⟩,⟨(R Z352 u103 103),Z1394,Z2630,Z3936⟩,⟨Z656,(R u63 (R u32 Z1557 32) 63),Z2859,Z4027⟩,⟨Z966,Z1852,Z3080,Z4123⟩⟩,⟨⟨(R u65 Z116 65),Z1247,Z2259,Z3771⟩,⟨(R u65 Z450 65),Z1430,Z2693,Z3959⟩,⟨(R u80 Z755 80),(R (R u32 (R Z1632 u16 16) 32) u160 160),Z2927,Z4046⟩,⟨Z1025,(R (R Z1982 u55 55) u167 167),(R u63 Z3126 63),Z4158⟩⟩,⟨⟨(R Z190 u66 66),Z1287,(R u63 Z2401 63),Z3896⟩,⟨Z542,(R Z1473 u157 157),(R u119 Z2727 119),Z3978⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),(R Z4079 u103 103)⟩,⟨Z1074,Z2067,(R u63 Z3232 63),Z1074⟩⟩,⟨⟨Z308,Z1341,(R u98 (R u82 Z2583 82) 98),Z3917⟩,⟨Z562,(R u32 Z1512 32),Z2787,Z4008⟩,⟨Z922,(R Z1795 u103 103),Z3015,(R Z4103 u103 103)⟩,⟨Z1129,(R u98 Z2151 98),(R u63 (R u32 Z3273 32) 63),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1202 32),Z2223,Z3632⟩,⟨Z402,(R u32 Z1401 32),(R Z2644 u123 123),Z3940⟩,⟨(R u109 Z660 109),(R u63 Z1568 63),(R (R Z2883 u55 55) u184 184),Z4031⟩,⟨(R u18 Z983 18),(R u109 Z1898 109),(R Z3094 u188 188),Z4145⟩⟩,⟨⟨(R u65 Z126 65),Z1262,(R u112 Z2266 112),Z3813⟩,⟨Z472,(R Z1443 u96 96),Z2697,Z3963⟩,⟨(R u80 Z808 80),(R u34 (R u1 Z1668 1) 34),(R Z2933 u185 185),Z4051⟩,⟨Z1038,Z2014,(R u63 Z3139 63),Z4162⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),Z2488,Z3901⟩,⟨Z546,Z1490,(R u119 Z2738 119),Z3982⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),Z2971,Z4090⟩,⟨(R u18 Z1094 18),(R u109 Z2096 109),(R u63 Z3237 63),(R u18 Z1094 18)⟩⟩,⟨⟨Z315,(R Z1366 u155 155),Z2602,Z3921⟩,⟨(R u80 Z598 80),(R u32 Z1516 32),Z2794,Z4012⟩,⟨Z940,(R u34 Z1803 34),(R u63 Z3023 63),(R Z4109 u103 103)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2170,Z3327,(R (R Z1155 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1215,(R u112 Z2250 112),Z3649⟩,⟨(R u1 Z426 1),(R u32 Z1411 32),Z2654,Z3947⟩,⟨Z671,(R u63 Z1573 63),(R u119 Z2891 119),Z4036⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),Z3113,Z4150⟩⟩,⟨⟨(R u65 Z130 65),Z1273,Z2273,Z3849⟩,⟨Z512,Z1452,Z2709,Z3968⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 (R u65 Z1694 65) 98),Z2946,Z4057⟩,⟨Z1057,(R u112 Z2051 112),(R Z3201 u190 190),Z4166⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),Z2525,(R Z3906 u103 103)⟩,⟨Z551,(R (R Z1497 u95 95) u125 125),Z2753,Z3986⟩,⟨(R u82 Z906 82),Z1752,Z2992,Z4094⟩,⟨(R u82 Z1109 82),Z2106,(R u63 Z3243 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z329,Z1375,(R (R Z2616 u55 55) u179 179),Z3926⟩,⟨Z615,Z1535,Z2805,Z4016⟩,⟨Z951,(R u98 Z1827 98),(R u63 Z3030 63),(R Z4113 u103 103)⟩,⟨(R u119 Z1168 119),(R Z2195 u171 171),Z3489,(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1230 u96 96),(R u112 Z2255 112),Z3703⟩,⟨(R u65 Z443 65),Z1423,Z2681,Z3955⟩,⟨(R Z722 u110 110),(R (R u32 Z1628 32) u160 160),Z2912,Z4042⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),Z4154⟩⟩,⟨⟨Z184,Z1282,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3868⟩,⟨Z524,Z1467,(R (R Z2721 u55 55) u181 181),Z3974⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),(R (R Z2959 u123 123) u125 125),Z4061⟩,⟨Z1069,(R u112 Z2055 112),(R (R (R Z3226 u110 110) u125 125) u128 128),Z1069⟩⟩,⟨⟨Z281,(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨Z557,(R u32 Z1501 32),Z2767,Z3995⟩,⟨(R u82 Z912 82),Z1781,Z2998,Z4099⟩,⟨(R u82 Z1119 82),(R u34 Z2125 34),(R u63 Z3266 63),(R u82 Z1119 82)⟩⟩,⟨⟨Z343,(R (R Z1390 u95 95) u123 123),Z2623,Z3932⟩,⟨(R u109 Z651 109),(R Z1547 u96 96),(R u127 (R u119 Z2843 119) 127),Z4021⟩,⟨Z961,(R u98 Z1837 98),(R u63 Z3037 63),Z4119⟩,⟨Z1182,Z2205,Z3496,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1192,(R Z2220 u123 123),Z3582⟩,⟨Z353,(R u32 Z1395 32),(R u119 Z2632 119),Z3937⟩,⟨(R u109 Z657 109),(R u63 (R u32 Z1560 32) 63),Z2871,Z4028⟩,⟨Z967,(R Z1877 u45 45),Z3091,Z4141⟩⟩,⟨⟨(R u65 Z117 65),Z1248,(R u112 Z2261 112),Z3773⟩,⟨(R u65 Z452 65),Z1436,Z2694,Z3960⟩,⟨(R (R Z776 u95 95) u111 111),Z1659,Z2930,Z4047⟩,⟨Z1027,(R (R Z1983 u55 55) u167 167),(R u63 Z3128 63),Z4159⟩⟩,⟨⟨(R Z191 u66 66),Z1288,(R u63 Z2402 63),Z3897⟩,⟨Z543,Z1478,(R u119 Z2729 119),Z3979⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),Z2965,(R Z4080 u103 103)⟩,⟨Z1076,(R Z2089 u45 45),(R u63 Z3233 63),Z1076⟩⟩,⟨⟨Z309,Z1350,(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨Z565,(R u32 Z1513 32),Z2788,Z4009⟩,⟨Z924,Z1799,Z3016,(R Z4106 u103 103)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u98 Z2157 98),Z3317,(R (R Z1151 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1211,Z2226,Z3633⟩,⟨Z406,Z1404,Z2647,Z3943⟩,⟨(R u109 Z663 109),(R u63 Z1569 63),(R (R Z2884 u55 55) u184 184),Z4032⟩,⟨(R u18 Z985 18),(R Z1901 u103 103),(R Z3096 u188 188),Z4146⟩⟩,⟨⟨(R u65 Z127 65),Z1264,(R u112 Z2267 112),Z3823⟩,⟨(R Z509 u66 66),(R Z1445 u96 96),Z2699,Z3964⟩,⟨(R u112 (R u80 Z810 80) 112),(R u34 (R u1 Z1669 1) 34),(R Z2934 u185 185),Z4052⟩,⟨Z1048,Z2017,(R Z3149 u45 45),Z4163⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1306 18),Z2499,Z3902⟩,⟨Z547,(R Z1494 u95 95),(R u119 Z2739 119),Z3983⟩,⟨(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),Z2972,Z4091⟩,⟨(R u82 Z1103 82),(R u109 Z2097 109),(R u63 Z3239 63),(R u82 Z1103 82)⟩⟩,⟨⟨Z317,(R Z1367 u155 155),Z2603,Z3922⟩,⟨Z600,Z1525,Z2795,Z4013⟩,⟨Z941,(R u34 Z1811 34),(R u63 Z3024 63),(R Z4110 u103 103)⟩,⟨(R u119 Z1159 119),(R Z2191 u171 171),Z3328,(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1224,Z2252,Z3661⟩,⟨(R u65 Z437 65),(R u32 Z1412 32),Z2670,(R Z3949 u103 103)⟩,⟨(R (R Z692 u16 16) u142 142),(R u32 Z1617 32),(R u119 Z2895 119),Z4037⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z3117,Z4151⟩⟩,⟨⟨Z139,Z1274,(R u109 Z2320 109),Z3854⟩,⟨Z518,Z1454,Z2710,(R Z3969 u103 103)⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 (R u65 Z1695 65) 98),Z2947,Z4058⟩,⟨Z1058,(R u112 Z2052 112),Z3221,Z4167⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2537,Z3907⟩,⟨Z554,(R Z1498 u125 125),Z2755,Z3992⟩,⟨(R u82 Z907 82),Z1763,Z2994,Z4095⟩,⟨(R u82 Z1113 82),(R u109 Z2109 109),(R u63 Z3246 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z332,Z1381,(R (R Z2619 u55 55) u179 179),Z3927⟩,⟨Z618,Z1536,(R u127 (R u119 Z2834 119) 127),Z4017⟩,⟨Z952,(R u98 Z1828 98),(R u63 Z3031 63),Z4116⟩,⟨(R u119 Z1171 119),(R Z2196 u171 171),Z3491,(R u119 Z1171 119)⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R u112 Z2256 112),Z3706⟩,⟨(R u65 Z446 65),Z1424,Z2682,Z3956⟩,⟨Z724,(R (R u32 (R Z1629 u16 16) 32) u160 160),Z2917,Z4043⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),Z4155⟩⟩,⟨⟨Z185,Z1283,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3870⟩,⟨Z529,(R Z1469 u157 157),(R (R Z2722 u55 55) u181 181),Z3975⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),(R (R Z2960 u123 123) u125 125),Z4062⟩,⟨Z1070,(R u112 Z2057 112),(R (R (R Z3227 u110 110) u125 125) u128 128),Z1070⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),Z3914⟩,⟨Z558,(R u32 Z1502 32),Z2778,Z3996⟩,⟨(R u82 Z914 82),Z1782,Z3003,Z4100⟩,⟨(R u82 Z1120 82),(R u34 Z2131 34),(R u63 (R u32 Z3268 32) 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z349 u103 103),(R Z1391 u123 123),Z2624,Z3933⟩,⟨Z652,(R Z1549 u96 96),(R u127 (R u119 Z2847 119) 127),(R Z4022 u103 103)⟩,⟨Z963,(R u98 Z1839 98),Z3042,Z4120⟩,⟨(R u32 Z1184 32),Z2211,Z3498,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1197 32),(R (R Z2221 u111 111) u123 123),Z3602⟩,⟨(R (R Z378 u16 16) u136 136),(R u32 Z1399 32),(R u119 Z2633 119),Z3938⟩,⟨Z658,(R u63 (R u32 Z1562 32) 63),(R (R Z2880 u55 55) u184 184),Z4029⟩,⟨(R u18 Z971 18),(R u109 Z1886 109),(R Z3092 u188 188),Z4142⟩⟩,⟨⟨(R u65 Z118 65),Z1251,(R u112 Z2262 112),Z3794⟩,⟨Z455,Z1440,Z2695,Z3961⟩,⟨(R u80 Z805 80),(R u34 (R u1 Z1663 1) 34),Z2931,Z4048⟩,⟨Z1032,(R (R Z1984 u55 55) u167 167),(R u63 Z3135 63),Z4160⟩⟩,⟨⟨Z194,(R u18 Z1293 18),(R u112 (R u80 Z2479 80) 112),Z3899⟩,⟨Z544,Z1479,(R u119 Z2730 119),Z3980⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),Z2966,Z4081⟩,⟨(R u18 Z1081 18),(R u109 Z2091 109),(R u63 Z3235 63),(R u18 Z1081 18)⟩⟩,⟨⟨Z310,(R Z1363 u155 155),(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨(R (R Z588 u16 16) u140 140),(R u32 Z1514 32),Z2789,Z4010⟩,⟨Z934,(R u34 Z1800 34),Z3017,(R Z4107 u103 103)⟩,⟨(R (R Z1153 u55 55) u151 151),(R u98 Z2158 98),Z3318,(R (R Z1153 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1212,Z2231,Z3639⟩,⟨(R u1 Z414 1),(R u32 Z1406 32),Z2652,Z3944⟩,⟨(R u109 Z664 109),(R u63 Z1571 63),(R u119 Z2888 119),Z4033⟩,⟨(R u82 Z997 82),Z1905,Z3111,Z4147⟩⟩,⟨⟨(R u65 Z128 65),Z1265,(R u112 Z2268 112),Z3843⟩,⟨(R Z510 u66 66),(R Z1446 u96 96),Z2700,Z3965⟩,⟨(R u112 (R u80 Z812 80) 112),(R u98 (R u65 Z1689 65) 98),(R Z2935 u185 185),(R Z4053 u103 103)⟩,⟨Z1051,Z2021,Z3177,Z4164⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),Z2512,Z3904⟩,⟨Z548,(R (R Z1495 u95 95) u125 125),(R u119 Z2742 119),Z3984⟩,⟨(R u82 Z902 82),Z1746,Z2989,Z4092⟩,⟨(R u82 Z1107 82),(R u109 Z2102 109),(R u63 Z3240 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z318,Z1369,Z2604,Z3923⟩,⟨(R u80 Z604 80),Z1533,Z2799,Z4014⟩,⟨Z948,(R u34 Z1813 34),(R u63 Z3025 63),(R Z4111 u103 103)⟩,⟨(R u119 Z1162 119),(R Z2192 u171 171),Z3378,(R u119 Z1162 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,Z2253,Z3694⟩,⟨(R u65 Z440 65),(R u32 Z1413 32),Z2671,Z3950⟩,⟨(R u80 Z700 80),(R u32 Z1624 32),Z2897,(R Z4038 u103 103)⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z4152⟩⟩,⟨⟨Z174,Z1277,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3857⟩,⟨Z519,Z1456,Z2717,Z3970⟩,⟨(R u112 (R u80 Z821 80) 112),(R u34 Z1720 34),Z2948,Z4059⟩,⟨Z1063,Z2053,(R (R (R Z3224 u110 110) u125 125) u128 128),Z1063⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),Z2538,Z3911⟩,⟨Z555,(R (R Z1499 u95 95) u125 125),Z2756,(R Z3993 u103 103)⟩,⟨(R u82 Z909 82),Z1770,Z2995,Z4096⟩,⟨(R u82 Z1114 82),Z2114,(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u82 Z1114 82)⟩⟩,⟨⟨Z334,(R Z1388 u95 95),(R (R Z2620 u55 55) u179 179),(R Z3928 u103 103)⟩,⟨Z621,Z1545,(R u127 (R u119 Z2837 119) 127),Z4018⟩,⟨Z953,(R u98 Z1829 98),(R u63 Z3035 63),Z4117⟩,⟨(R u119 Z1174 119),Z2198,Z3493,(R u119 Z1174 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1236,Z2257,Z3756⟩,⟨(R u65 Z447 65),Z1428,Z2690,Z3957⟩,⟨(R u80 Z751 80),(R (R u32 (R Z1630 u16 16) 32) u160 160),Z2918,Z4044⟩,⟨Z1021,Z1959,(R Z3123 u128 128),Z4156⟩⟩,⟨⟨Z187,Z1285,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3872⟩,⟨Z531,(R Z1470 u157 157),(R (R Z2724 u55 55) u181 181),Z3976⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1732 98),(R (R Z2961 u123 123) u125 125),Z4063⟩,⟨Z1071,(R Z2060 u103 103),(R (R Z3228 u110 110) u125 125),Z1071⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨Z559,(R u32 Z1503 32),Z2781,Z4005⟩,⟨(R u82 (R Z916 u66 66) 82),Z1792,Z3004,Z4101⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),(R u63 Z3269 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z1392 u95 95) u123 123),(R u119 Z2626 119),Z3934⟩,⟨(R u109 Z653 109),(R Z1550 u96 96),(R u127 (R u119 Z2850 119) 127),Z4023⟩,⟨Z964,(R u98 Z1840 98),Z3071,Z4121⟩,⟨(R u32 Z1187 32),(R (R Z2217 u111 111) u123 123),Z3500,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1200 32),(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨(R u80 Z388 80),(R u32 Z1400 32),Z2636,Z3939⟩,⟨(R u109 Z659 109),(R u63 (R u32 Z1563 32) 63),(R (R Z2881 u55 55) u184 184),Z4030⟩,⟨(R u18 Z972 18),(R u109 Z1887 109),(R Z3093 u188 188),Z4144⟩⟩,⟨⟨(R u65 Z125 65),Z1260,Z2265,Z3800⟩,⟨Z471,(R Z1441 u96 96),Z2696,Z3962⟩,⟨(R u112 (R u80 Z807 80) 112),(R u34 (R u1 Z1666 1) 34),Z2932,Z4049⟩,⟨Z1037,Z2011,(R u63 Z3137 63),Z4161⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z3900⟩,⟨Z545,Z1481,Z2736,Z3981⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),Z2968,Z4082⟩,⟨(R u18 Z1087 18),Z2093,(R u63 Z3236 63),(R u18 Z1087 18)⟩⟩,⟨⟨Z314,(R Z1364 u155 155),Z2594,Z3920⟩,⟨(R u80 Z597 80),(R u32 Z1515 32),Z2793,Z4011⟩,⟨Z935,(R u34 Z1802 34),(R u63 Z3019 63),(R Z4108 u103 103)⟩,⟨(R (R Z1154 u55 55) u151 151),(R u98 Z2163 98),Z3325,(R (R Z1154 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1214,Z2233,Z3641⟩,⟨(R u1 Z421 1),(R u32 Z1407 32),Z2653,Z3945⟩,⟨Z665,(R u63 Z1572 63),(R u119 Z2889 119),Z4034⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),Z3112,Z4148⟩⟩,⟨⟨(R u65 Z129 65),Z1268,Z2269,Z3847⟩,⟨(R Z511 u66 66),Z1447,Z2708,Z3967⟩,⟨(R u80 Z814 80),(R u98 (R u65 Z1692 65) 98),(R Z2938 u185 185),Z4054⟩,⟨Z1052,(R Z2033 u48 48),(R Z3199 u190 190),Z4165⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2513,Z3905⟩,⟨Z550,(R (R Z1496 u95 95) u125 125),(R Z2751 u125 125),Z3985⟩,⟨(R u82 Z903 82),Z1751,Z2990,Z4093⟩,⟨(R u82 Z1108 82),(R u109 Z2103 109),(R u63 Z3242 63),(R u82 Z1108 82)⟩⟩,⟨⟨Z320,Z1370,(R (R Z2615 u55 55) u179 179),Z3924⟩,⟨(R u80 Z610 80),Z1534,Z2802,Z4015⟩,⟨Z949,(R u98 Z1826 98),(R u63 Z3029 63),(R Z4112 u103 103)⟩,⟨Z1167,(R Z2193 u171 171),Z3488,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1229 u96 96),(R u112 Z2254 112),Z3697⟩,⟨(R u65 Z441 65),Z1418,Z2678,Z3954⟩,⟨(R u80 Z709 80),(R (R u32 (R Z1627 u16 16) 32) u160 160),(R Z2911 u128 128),Z4039⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),Z4153⟩⟩,⟨⟨Z175,Z1280,(R (R (R u109 Z2324 109) u110 110) u111 111),Z3866⟩,⟨Z522,Z1457,Z2720,Z3973⟩,⟨(R (R u80 Z824 80) u96 96),(R u34 (R Z1729 u2 2) 34),Z2958,Z4060⟩,⟨Z1064,(R u112 Z2054 112),(R (R Z3225 u125 125) u128 128),Z1064⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1328 82),Z2539,Z3912⟩,⟨Z556,Z1500,Z2757,(R Z3994 u103 103)⟩,⟨(R u82 Z910 82),Z1780,Z2997,Z4098⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),(R u63 Z3265 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z340,(R (R Z1389 u95 95) u123 123),(R u119 Z2621 119),Z3929⟩,⟨(R u109 Z648 109),Z1546,(R u127 (R u119 Z2841 119) 127),Z4020⟩,⟨Z960,(R u98 Z1836 98),(R u63 Z3036 63),Z4118⟩,⟨(R Z1176 u95 95),Z2200,Z3495,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1239,Z2258,Z3765⟩,⟨(R u65 Z449 65),Z1429,Z2691,Z3958⟩,⟨(R u80 Z752 80),(R (R u32 (R Z1631 u16 16) 32) u160 160),Z2919,Z4045⟩,⟨Z1023,(R (R Z1979 u55 55) u167 167),(R u63 Z3125 63),Z4157⟩⟩,⟨⟨(R Z189 u66 66),Z1286,(R u63 Z2399 63),Z3895⟩,⟨Z541,(R Z1471 u157 157),(R (R Z2726 u55 55) u181 181),Z3977⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R Z2963 u125 125),Z4064⟩,⟨Z1072,Z2064,(R (R Z3229 u110 110) u128 128),Z1072⟩⟩,⟨⟨Z300,(R u82 Z1334 82),(R u98 (R u82 Z2577 82) 98),Z3916⟩,⟨Z560,(R u32 Z1504 32),Z2782,Z4006⟩,⟨Z917,(R Z1794 u103 103),Z3013,Z4102⟩,⟨Z1126,(R u98 Z2145 98),(R u63 (R u32 Z3271 32) 63),Z1126⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z1393 u95 95) u123 123),(R u119 Z2627 119),Z3935⟩,⟨(R u109 Z654 109),(R Z1552 u96 96),(R u119 (R Z2855 u103 103) 119),Z4026⟩,⟨Z965,Z1850,Z3073,Z4122⟩,⟨(R u32 Z1190 32),(R Z2218 u111 111),Z3517,(R u32 Z1190 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
