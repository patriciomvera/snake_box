import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 3288719377) (lf 16309199059) (lf 7785513020)) (node (lf 14295441557) (lf 101167352037526) (lf 121510733373595) (lf 3219847)) (node (lf 8117288054694580748428) (lf 4228358201) (lf 495453140528414758) (lf 131951999451166)) (node (lf 11879653543) (lf 6241787981) (lf 7449927727) (lf 119860592590926))) (node (node (lf 95118293082253) (lf 1080961228892078224) (lf 14564368533) (lf 3211535)) (node (lf 118208171548823) (lf 101717107875993) (lf 6510321741) (lf 133050571571216)) (node (lf 2214846493) (lf 1745101) (lf 108807456308923179341512744) (lf 102266258800686)) (node (lf 90068884478223274941366282) (lf 61028331806791) (lf 16175145169) (lf 133055269191766))) (node (node (lf 96217938927759) (lf 16308986035) (lf 118761685926038) (lf 3309875)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 6376087583) (lf 133051108442136)) (node (lf 88521357631641) (lf 5436416071) (lf 495455339820105770) (lf 117659958689846)) (node (lf 3288702989) (lf 53331750412365) (lf 1099011914909499570) (lf 16643981408))) (node (node (lf 7674638256168252850316) (lf 12685058197) (lf 136903762043081) (lf 3293523)) (node (lf 120409073885339) (lf 499741) (lf 133606435250403) (lf 131951865233436)) (node (lf 1876149) (lf 8560262142083443769480) (lf 7584194605) (lf 15369453626)) (node (lf 4058562945784431853606) (lf 132505178546321) (lf 66527500640313) (lf 133056611369066)))) (node (node (node (lf 92919001391241) (lf 7583703085) (lf 16309248211) (lf 909375)) (node (lf 954862087519273109) (lf 3825655849) (lf 120960977617050) (lf 95667175669776)) (node (lf 1302559) (lf 34088887451680) (lf 128108608413863) (lf 12482723875)) (node (lf 12416589993) (lf 7315496973) (lf 62129856946257) (lf 126457662455886))) (node (node (lf 112161730035853) (lf 63225878470707) (lf 9003002018649834406036) (lf 3195173)) (node (lf 14429905047) (lf 1116994424628740264) (lf 121510733455517) (lf 95667712540696)) (node (lf 53328528793625) (lf 47834058006599) (lf 132506789404841) (lf 119858445107246)) (node (lf 129205167038635) (lf 4058707078566841499662) (lf 1990771) (lf 15369715802))) (node (node (lf 95668115996815) (lf 4094074931) (lf 53332287348821) (lf 3178821)) (node (lf 1269787) (lf 103366643761306) (lf 53332690018385) (lf 95667980976156)) (node (lf 88521290514576) (lf 7047159881) (lf 130307900334251) (lf 15369420854)) (node (lf 12684992683) (lf 62127843434513) (lf 7852679253) (lf 15705350250))) (node (node (lf 1466517) (lf 1499191) (lf 136903761928345) (lf 3342691)) (node (lf 14698373275) (lf 103916332482716) (lf 827491) (lf 95668115193886)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 130307900154029) (lf 133053390143546)) (node (lf 97318524510375) (lf 1728595) (lf 66527433523256) (lf 136355683172466)))) (node (node (node (lf 109962438312073) (lf 91882494582086001678942224) (lf 7852466261) (lf 2031856)) (node (lf 47832447000599) (lf 66524279136281) (lf 1810525) (lf 113259361976336)) (node (lf 87421577519247) (lf 614467) (lf 1044962122311188646) (lf 14630469667)) (node (lf 15637881001) (lf 14832771277) (lf 62129454063665) (lf 136353267253326))) (node (node (lf 25840603766799) (lf 12282405043) (lf 423386749323591702) (lf 3326245)) (node (lf 3246879176145877778440) (lf 1531963) (lf 121510666272924) (lf 113259898847256)) (node (lf 2214830105) (lf 127007486189767) (lf 8855486620552901755048) (lf 126455514972206)) (node (lf 128655344107691) (lf 114912858300559) (lf 63779392602162) (lf 133055537627226))) (node (node (lf 1187857) (lf 7852204085) (lf 66526426882073) (lf 3293509)) (node (lf 32437673615371) (lf 4094124077) (lf 436900847076180000) (lf 113260167282716)) (node (lf 811043) (lf 15638012103) (lf 129758144512170) (lf 133053121708086)) (node (lf 15906250925) (lf 53331750363153) (lf 136905641320661) (lf 16242221170))) (node (node (lf 1728663) (lf 279253416822489110) (lf 1117012018828214424) (lf 3244397)) (node (lf 3394471143134332141580) (lf 516143) (lf 1876195) (lf 113260301500446)) (node (lf 127005875364007) (lf 129207314800843) (lf 7584211051) (lf 14630469699)) (node (lf 792729753094504590) (lf 12470404365078758056002) (lf 136905641238713) (lf 792729753094504590)))) (node (node (node (lf 2885902347) (lf 132503030849705) (lf 14832804051) (lf 3285391)) (node (lf 10671562903) (lf 8120639513) (lf 53332555816989) (lf 15369109520)) (node (lf 87971601793166) (lf 11953940565911115726914) (lf 66528037642343) (lf 16107044899)) (node (lf 32438747504683) (lf 15906480269) (lf 508967238012370992) (lf 15369683030))) (node (node (lf 43432789794823) (lf 16308936883) (lf 119311441649815) (lf 3211569)) (node (lf 119309428007061) (lf 279255615845777434) (lf 6510338127) (lf 15369175064)) (node (lf 2214797329) (lf 126457663258823) (lf 61030211084387) (lf 136351119769646)) (node (lf 4094009387) (lf 114363102478478) (lf 133605898215603) (lf 15435874400))) (node (node (lf 114910844559497) (lf 16443154611) (lf 53332287234073) (lf 3195211)) (node (lf 102815008792731) (lf 4094124061) (lf 63229100089443) (lf 10469810204)) (node (lf 1482921) (lf 14027399305) (lf 1941613) (lf 117660227125306)) (node (lf 8707709976289488486540) (lf 132505178595529) (lf 1117027413064843444) (lf 131956831289446))) (node (node (lf 945853788618670228) (lf 828762948696850582) (lf 423388948615282714) (lf 3285391)) (node (lf 121508719763613) (lf 4228341791) (lf 1892455) (lf 10604027934)) (node (lf 3825541159) (lf 128657491869899) (lf 7449960551) (lf 16107044931)) (node (lf 96218677297294) (lf 133605092925651) (lf 1121530463204868280) (lf 96218677297294))))) (node (node (node (node (lf 2617319431) (lf 7583703087) (lf 133605361377491) (lf 7785381948)) (node (lf 12147990677) (lf 100617260679318) (lf 120410684874907) (lf 83572547584016)) (node (lf 8117414157133615939732) (lf 4094107697) (lf 495452590436827174) (lf 133051511095326)) (node (lf 12416524455) (lf 7315529805) (lf 7449731119) (lf 13825212494))) (node (node (lf 112710479126669) (lf 1466419) (lf 16443482325) (lf 3178773)) (node (lf 118209782161559) (lf 136901614297257) (lf 53332555702301) (lf 136349106503696)) (node (lf 53328528793629) (lf 1876173) (lf 108807751456828358694338600) (lf 11677491246)) (node (lf 90068884532266470469812234) (lf 61028197556295) (lf 16175145137) (lf 136353804124246))) (node (node (lf 113810124972175) (lf 1089973376620331187) (lf 118761685827734) (lf 3326259)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 6376054863) (lf 136349643374616)) (node (lf 88521357631633) (lf 5973286983) (lf 495455339819909162) (lf 119858981978166)) (node (lf 7315267629) (lf 53331750412361) (lf 133605831098546) (lf 15435874405))) (node (node (lf 7674638256168252850312) (lf 16443220149) (lf 119311441666201) (lf 3318163)) (node (lf 12550660251) (lf 103916399665309) (lf 128658297356515) (lf 133051376877596)) (node (lf 125356406571176) (lf 1663051) (lf 110016382146554406048989228) (lf 126456320278586)) (node (lf 4058562945784431853582) (lf 1080978823360118984) (lf 66528238960728) (lf 136355146301546)))) (node (node (node (lf 110511187435657) (lf 3288670225) (lf 1089990970954121427) (lf 778303)) (node (lf 1237015) (lf 3825655833) (lf 120960977551514) (lf 100065222246416)) (node (lf 88521357615255) (lf 34088887386144) (lf 127008828350631) (lf 548899)) (node (lf 11879653513) (lf 14027432139) (lf 62129856946225) (lf 128656685744206))) (node (node (lf 1171471) (lf 11289668611578937106466) (lf 1761367) (lf 3227941)) (node (lf 118209782210711) (lf 1116994424628740248) (lf 121510733389981) (lf 100065759117336)) (node (lf 2214846481) (lf 56630687948871) (lf 136904835915977) (lf 11677728814)) (node (lf 129205167055019) (lf 4058707078566841466894) (lf 64329148424243) (lf 126458467762266))) (node (node (lf 113260302041231) (lf 7852171315) (lf 53332287348809) (lf 3195205)) (node (lf 32437673631771) (lf 102816283967642) (lf 53332555800657) (lf 100066027552796)) (node (lf 88521156264080) (lf 7047028745) (lf 130307900137643) (lf 126456051843126)) (node (lf 11611234445) (lf 62128917192781) (lf 8121131093) (lf 16107044965))) (node (node (lf 1728661) (lf 279253966913945638) (lf 1117012018962530504) (lf 3211625)) (node (lf 1286173) (lf 103915929829532) (lf 860261) (lf 100066161770526)) (node (lf 100617059377319) (lf 120410416455883) (lf 132507057627309) (lf 136351925076026)) (node (lf 97318524510351) (lf 50033618231379) (lf 16712114409) (lf 97318524510351)))) (node (node (node (lf 2885787659) (lf 97318524526737) (lf 5973385237) (lf 3162371)) (node (lf 30238650327047) (lf 8120639541) (lf 53332555817045) (lf 117657408552976)) (node (lf 720663361889681550) (lf 680003) (lf 127558852591782) (lf 786467)) (node (lf 15637749897) (lf 15906513101) (lf 508967238281003088) (lf 119861129461846))) (node (node (lf 43432789811215) (lf 133602945179827) (lf 423386749323493398) (lf 3162411)) (node (lf 88520954929289) (lf 279256166205636650) (lf 121510263619740) (lf 117657945423896)) (node (lf 2214830097) (lf 127008023060679) (lf 9150634525732254580904) (lf 128654538260526)) (node (lf 128655344124075) (lf 114912858267791) (lf 63228495937586) (lf 136354072559706))) (node (node (lf 79724190736521) (lf 7852236853) (lf 66526963769429) (lf 3342661)) (node (lf 50029859659787) (lf 4094124061) (lf 436900847076114464) (lf 117658213859356)) (node (lf 434221) (lf 13490512009) (lf 1062978719843958954) (lf 136351656640566)) (node (lf 12684992653) (lf 62128917192721) (lf 136905641320629) (lf 16643981413))) (node (node (lf 1466523) (lf 101717107957927) (lf 1794139) (lf 3309933)) (node (lf 121506840682651) (lf 516127) (lf 1908965) (lf 117658348077086)) (node (lf 100067236446375) (lf 119860593524939) (lf 7584211047) (lf 786499)) (node (lf 96768768688294) (lf 12470512451469814947906) (lf 16712016089) (lf 96768768688294)))) (node (node (node (lf 5033385995) (lf 132503030849681) (lf 16443416787) (lf 3293443)) (node (lf 12282175639) (lf 94300641405253634983526424) (lf 6241869853) (lf 126453501706256)) (node (lf 87971601760398) (lf 1679561) (lf 62129454243881) (lf 16241279011)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 16175177961) (lf 126458199326806))) (node (node (lf 43433863536647) (lf 12550856883) (lf 118211661586583) (lf 3244337)) (node (lf 119309428072601) (lf 103916399648939) (lf 6510338079) (lf 126454038577176)) (node (lf 53328528744465) (lf 126458200129735) (lf 61030211084363) (lf 102266795671606)) (node (lf 3020251149) (lf 114363102445710) (lf 134156727894226) (lf 15704342624))) (node (node (lf 114910844690577) (lf 12685090997) (lf 66526963769369) (lf 3244363)) (node (lf 120407194837147) (lf 499765) (lf 106993846205060452603936802) (lf 15369207836)) (node (lf 1876137) (lf 15638143177) (lf 7584194667) (lf 119859250413626)) (node (lf 1433647) (lf 114912858284177) (lf 2039929) (lf 133056342933606))) (node (node (lf 1243039680132513813) (lf 101167352135846) (lf 423388948615217178) (lf 3309941)) (node (lf 121508719730837) (lf 4228309039) (lf 61029942616163) (lf 15369224222)) (node (lf 3825606697) (lf 1679437) (lf 7449960527) (lf 16241279043)) (node (lf 1450033) (lf 14430150867) (lf 7852630077) (lf 1450033))))) (node (node (node (node (lf 1543626759) (lf 62125695688721) (lf 14698602707) (lf 7248511036)) (node (lf 99516339658901) (lf 1515577) (lf 120960977617098) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 4094107681) (lf 128108608643271) (lf 136350046027806)) (node (lf 11342766217) (lf 5436448781) (lf 110620845065368920025317422) (lf 13825253454))) (node (node (lf 94568470151309) (lf 32439284441139) (lf 14832803989) (lf 3277077)) (node (lf 12282224791) (lf 136901614297241) (lf 6510321693) (lf 85772107743256)) (node (lf 18144022437905) (lf 125358554317000) (lf 136905372803303) (lf 113261375242286)) (node (lf 102816082665643) (lf 4058707078566841499718) (lf 16174948529) (lf 14630518874))) (node (node (lf 113811198713999) (lf 1482805) (lf 118211594469526) (lf 3211577)) (node (lf 7969822190145161576584) (lf 103366643826858) (lf 6376054815) (lf 86871887822876)) (node (lf 88521357598865) (lf 5973352521) (lf 495454789460115498) (lf 12214599734)) (node (lf 7315365933) (lf 62128917192783) (lf 2007157) (lf 15436914790))) (node (node (lf 7674638256168252833928) (lf 16443154581) (lf 136903762043033) (lf 3162467)) (node (lf 14698143899) (lf 103916399599773) (lf 133056343867619) (lf 136349911810076)) (node (lf 1368103) (lf 58829979639883) (lf 132507057873101) (lf 128655343566906)) (node (lf 4058562945784431820814) (lf 941365585509941392) (lf 66528238960696) (lf 133057014022256)))) (node (node (node (lf 109961364504713) (lf 7583703081) (lf 1744981) (lf 7382745150)) (node (lf 30238650343447) (lf 8120639543) (lf 990912328639266970) (lf 102264245534736)) (node (lf 88521357615247) (lf 34088618950688) (lf 127558852821190) (lf 13825064995)) (node (lf 15637815465) (lf 14832738507) (lf 62129856716849) (lf 131955220676686))) (node (node (lf 25839664226315) (lf 11289920815357093109794) (lf 52232641470487) (lf 3260709)) (node (lf 1253401) (lf 1116994424628641944) (lf 121510666338508) (lf 102264782405656)) (node (lf 53328528793617) (lf 98531217785703672605851654) (lf 136904835915945) (lf 11677769774)) (node (lf 102266259734699) (lf 4058707078016750108686) (lf 63779392733266) (lf 128657491050586))) (node (node (lf 113261375783055) (lf 4094107701) (lf 66526963769431) (lf 3227973)) (node (lf 50029859676187) (lf 1548349) (lf 53332555735073) (lf 102265050841116)) (node (lf 352291) (lf 14027399367) (lf 129207851638955) (lf 128655075131446)) (node (lf 15906218155) (lf 53331750395921) (lf 8121131061) (lf 16108003440))) (node (node (lf 1269911) (lf 279253966913945622) (lf 977398781112287384) (lf 3309929)) (node (lf 51131384569877) (lf 516155) (lf 893029) (lf 102265185058846)) (node (lf 127005338443943) (lf 129206509478091) (lf 1067481769849749676) (lf 13825065027)) (node (lf 97318524477583) (lf 63227757764691) (lf 16712114393) (lf 97318524477583)))) (node (node (node (lf 2885804043) (lf 132503030849709) (lf 7852433429) (lf 3187075)) (node (lf 47830836371463) (lf 3825541145) (lf 53332555817037) (lf 119856431841296)) (node (lf 720663361889681550) (lf 811075) (lf 127008761233574) (lf 15435874339)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 508967238281003056) (lf 14362083414))) (node (node (lf 43432789794827) (lf 12550840499) (lf 423386199232135190) (lf 3244331)) (node (lf 119307817394327) (lf 279256166205636634) (lf 6510338139) (lf 119856968712216)) (node (lf 53328528777233) (lf 127008023109831) (lf 9150666052578913616040) (lf 131953073193006)) (node (lf 1417261) (lf 113813078204559) (lf 134706483716307) (lf 827488))) (node (node (lf 97316511015049) (lf 12416622771) (lf 53332287332377) (lf 3162439)) (node (lf 50031738740763) (lf 499771) (lf 436900846807679008) (lf 119857237147676)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 129758144315562) (lf 12482797626)) (node (lf 15906349229) (lf 132505178595533) (lf 134706483601589) (lf 16644874360))) (node (node (lf 1728667) (lf 101717107957911) (lf 51133398278171) (lf 3211631)) (node (lf 121508719730843) (lf 4228341815) (lf 1941733) (lf 119857371365406)) (node (lf 126455515512999) (lf 128656686547147) (lf 7584211023) (lf 15435874371)) (node (lf 96768768688270) (lf 12470512453668838203458) (lf 16712016057) (lf 96768768688270)))) (node (node (node (lf 5033517067) (lf 132503030833297) (lf 14832836821) (lf 3326211)) (node (lf 14429659287) (lf 101717107974297) (lf 6510321749) (lf 128652524994576)) (node (lf 87421510402190) (lf 1745097) (lf 66527500755017) (lf 16643981347)) (node (lf 58827831894059) (lf 1695823) (lf 16175177937) (lf 128657222615126))) (node (node (lf 43433863667727) (lf 133603213631667) (lf 118761685926086) (lf 3162419)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 6376087639) (lf 128653061865496)) (node (lf 6509830169) (lf 126458200178887) (lf 61030211084331) (lf 12214362166)) (node (lf 7315234859) (lf 113813011087502) (lf 134156727894194) (lf 16107044960))) (node (node (lf 6493974569610265067656) (lf 12416622741) (lf 136903762043093) (lf 3342667)) (node (lf 12550643867) (lf 4094009373) (lf 106994141352965631956762658) (lf 126454307012636)) (node (lf 1482925) (lf 14564270217) (lf 7315742765) (lf 12483035194)) (node (lf 61026184060971) (lf 132505178595473) (lf 66528306077785) (lf 136354877866086))) (node (node (lf 10537345173) (lf 101167352135830) (lf 423388398255423514) (lf 3252619)) (node (lf 121508719730829) (lf 4228309023) (lf 61029808365639) (lf 126454441230366)) (node (lf 7046832169) (lf 5436448843) (lf 7449960495) (lf 16643981379)) (node (lf 3288719405) (lf 133605361361107) (lf 7315628093) (lf 3288719405))))) (node (node (node (node (lf 4764917767) (lf 3288702993) (lf 16309215443) (lf 909407)) (node (lf 117108525703317) (lf 3825655861) (lf 990912328639266970) (lf 86871082516496)) (node (lf 8117414157133615890572) (lf 34088887451696) (lf 128108608643239) (lf 12214255651)) (node (lf 15637749927) (lf 7315628109) (lf 1974385) (lf 15369617486))) (node (node (lf 112161729937549) (lf 63225878454323) (lf 16443416725) (lf 3178789)) (node (lf 14429708439) (lf 136901614182553) (lf 6241755165) (lf 86871619387416)) (node (lf 2214846489) (lf 1630279) (lf 132506789404873) (lf 117659421818926)) (node (lf 129204361732267) (lf 3468348217263261270030) (lf 1085497268139327664) (lf 14630559834))) (node (node (lf 113811198828687) (lf 3825639475) (lf 1777753) (lf 3350935)) (node (lf 7969822190145161560200) (lf 103366643826842) (lf 6375989279) (lf 10469269532)) (node (lf 88521223381137) (lf 7047094345) (lf 130307900334283) (lf 12214640694)) (node (lf 11879686315) (lf 53331750412305) (lf 8121131123) (lf 15704342629))) (node (node (lf 1269909) (lf 9002857885867424759956) (lf 136903762026649) (lf 3228003)) (node (lf 120409073901723) (lf 103916332548268) (lf 133056612303075) (lf 10603487262)) (node (lf 56628540153895) (lf 99740291179273090748661770) (lf 132507057873069) (lf 131953878499386)) (node (lf 4058562945234340462606) (lf 1080978823225868432) (lf 66528238829624) (lf 136355548954736)))) (node (node (node (lf 109962438246537) (lf 7583703057) (lf 5973385299) (lf 2040049)) (node (lf 47830836387863) (lf 66524279136297) (lf 120410617757850) (lf 9664225296)) (node (lf 88521357582479) (lf 581699) (lf 127558852821158) (lf 14362001443)) (node (lf 12416524425) (lf 15906480331) (lf 62129722695761) (lf 133054732320846))) (node (node (lf 25839664226311) (lf 102816619602099) (lf 423386749323591750) (lf 3309861)) (node (lf 3246879176145877778452) (lf 1116994424494424216) (lf 121510666338460) (lf 10201096216)) (node (lf 6509830175) (lf 118211393167559) (lf 132506789159081) (lf 15369355310)) (node (lf 128654538801323) (lf 114912858300615) (lf 63779392733234) (lf 131956025983066))) (node (node (lf 927837191354318991) (lf 3825639445) (lf 53332287348761) (lf 3260741)) (node (lf 50031738724379) (lf 4094124085) (lf 436900847076180048) (lf 10469531676)) (node (lf 417827) (lf 14564270279) (lf 129758144512202) (lf 131953610063926)) (node (lf 12685025453) (lf 62128917192777) (lf 112434528969722038816768052) (lf 16241279077))) (node (node (lf 1466519) (lf 279253966913847318) (lf 1117012018962432152) (lf 3342697)) (node (lf 3394471143134332141588) (lf 516151) (lf 958565) (lf 10603749406)) (node (lf 127005875314855) (lf 129207314784459) (lf 1080994217999302828) (lf 14362001475)) (node (lf 96218744414351) (lf 63228026216531) (lf 16712114361) (lf 96218744414351)))) (node (node (node (lf 5033287691) (lf 97318524493969) (lf 14564368595) (lf 3195139)) (node (lf 47832447049751) (lf 8120639529) (lf 6510321755) (lf 9664462864)) (node (lf 87971601793174) (lf 598083) (lf 1908841) (lf 15704342563)) (node (lf 1400875) (lf 15906611405) (lf 508967238280806448) (lf 14362124374))) (node (node (lf 43433863536651) (lf 133603213615283) (lf 119311441748167) (lf 3326251)) (node (lf 119307817394325) (lf 279256166205571098) (lf 6510338135) (lf 10201333784)) (node (lf 6509830173) (lf 117661570236615) (lf 1925227) (lf 133052584837166)) (node (lf 3288703019) (lf 114363102478534) (lf 134706483585203) (lf 1876064))) (node (node (lf 114909770817673) (lf 12685058227) (lf 66526963769417) (lf 3162443)) (node (lf 10671595675) (lf 4094124085) (lf 1859683) (lf 10469769244)) (node (lf 1417385) (lf 15638077641) (lf 129207784521898) (lf 113262180548666)) (node (lf 15906218125) (lf 114912858316945) (lf 1103514964915290292) (lf 128658296356966))) (node (node (lf 1728691) (lf 101717107859607) (lf 423388948615282762) (lf 3244399)) (node (lf 103914654638229) (lf 4228341807) (lf 2007269) (lf 10603986974)) (node (lf 126456052383911) (lf 128657491853515) (lf 7584210991) (lf 15704342595)) (node (lf 96768768655502) (lf 120410953392339) (lf 16711884985) (lf 96768768655502)))) (node (node (node (lf 42333143965709) (lf 132503030800529) (lf 16443449557) (lf 3350935)) (node (lf 100615985504407) (lf 136901614297269) (lf 53332555767837) (lf 131951059927056)) (node (lf 1318945) (lf 1876169) (lf 66527500754985) (lf 100067235512366)) (node (lf 90067113590792198824411146) (lf 61028331806795) (lf 16175177905) (lf 131955757547606))) (node (node (lf 81605370651179753903570950) (lf 16308953267) (lf 972895731106496662) (lf 3277107)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 6376087631) (lf 131951596797976)) (node (lf 6509830161) (lf 1646665) (lf 495455339820105802) (lf 113261912113206)) (node (lf 4094042157) (lf 1712209) (lf 134156727763122) (lf 16241279072))) (node (node (lf 7674638247921714299016) (lf 16443187381) (lf 119311441764505) (lf 3162451)) (node (lf 14698127515) (lf 499757) (lf 106994141370980030466244642) (lf 128653330300956)) (node (lf 1876141) (lf 15638012041) (lf 7584194637) (lf 12483076154)) (node (lf 61026184060967) (lf 132505178579089) (lf 66528305946681) (lf 131957099724906))) (node (node (lf 12147957909) (lf 828762948696850582) (lf 121510733439179) (lf 3187075)) (node (lf 6936696433977169445004) (lf 4228243487) (lf 495453140528414790) (lf 128653464518686)) (node (lf 7046897705) (lf 6241755211) (lf 7449927759) (lf 117661569302606)) (node (lf 3288719401) (lf 14698586323) (lf 7785513052) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a223f5c4030879 0xe923f6c20f0406 0x1fbe1e285750972 0x1fc62b985750f11) (w 0x15dc39880450d35 0xd5419247f38ae6 0xef41a683b88feb 0x1f642bb87308fef)) (q (w 0x15cc2c087348ff3 0x80418647f98ff2 0x1ff60b485028ff7 0x1ffe3dc85190f81) (w 0xc2a400c45b0d75 0x116c35f480385a6 0xb1a402c7e70f7a 0xf5c1dc480780da))) (q (q (w 0x1ee2405c0451013 0x1792400c7dd1002 0x3543ae480d851a 0x2046270850c901f) (w 0x178a409c4630649 0xbbc38f48158a32 0xa64186481785e2 0x206e14685e69033)) (q (w 0x4bc40ec4bb09a9 0x1c041e98686903f 0xbbc146826a9043 0x20960b285009047) (w 0x9f2413c3710909 0x61c29a4829850a 0x20b61c587f49057 0x4fc26a482f8776)))) (q (q (q (w 0xf5c1ed83249063 0x26c11f827c9067 0x170c2858282906b 0x1cc2e14837847e) (w 0x20ee0d581f89073 0xc3241ec23d04f9 0x1264370483f8406 0xb4c37048418f5e)) (q (w 0x46c03681189087 0x211e22685e6908b 0x212612080e3058d 0xa0a425c2850bcd) (w 0x178a426c50302ca 0xbbc39d484f8a2e 0x15e43ec485185da 0x12dc3c948538ae2))) (q (q (w 0x3942444855896a 0x1e5425e87a490af 0x11c376485590aa 0xbc417982ed0e42) (w 0x20be41783bc90b3 0x5bc289819104f5 0x12d425d86f490b7 0x1e9426086f690bb)) (q (w 0x6740f1485f90ba 0x4bc095869690c3 0xbc4176872090c7 0x219e22684d490cb) (w 0x1eaa434c5e10b31 0x18f2435c793066a 0x2ac08e463d8cfe 0xd44284853290db))))) (q (q (q (q (w 0x21c616a830690df 0x782439c25f0bb1 0xd5422148758406 0x14642f44877869a) (w 0xce41ea832490f3 0xb54184487b869a 0x1b7a43fc12f10fb 0x220636a86d106e2)) (q (w 0xc2a441c1710a1d 0x28408b488585e6 0x22263748727110f 0x1cfa445c0470231) (w 0xc2a446c71f008e 0x12ec269488f85da 0x224e25e86f49123 0x1d6a44ac2f50dd9))) (q (q (w 0x215244bc0dd01be 0x187c3294887910e 0xeda44cc6310632 0x117c409489b866a) (w 0x1ca402387809027 0x12e42618794913b 0x1e0c023872a913f 0x1dfc02387269143)) (q (w 0x1caa450c8a1096e 0x1ea2451c727096e 0xad2452c7b7096a 0x8a413848a78446) (w 0x1d0414687a29153 0x22b60b882829157 0x1d143a0844d0ea5 0x1d1414687c0915f)))) (q (q (q (w 0x22ce02381f49163 0x18b411686190c7d 0x18b63cc81628c33 0x1bc231fc6490631) (w 0x148245ac7010aea 0x18c245bc5770b02 0x194c30fc1550c3e 0xb12127c319049e)) (q (w 0x694318c2c900e6 0x22ee17786ea9173 0x38c45ec099022d 0x131425b86f6917f) (w 0x230e27b85bc9183 0x39c08e48c589e2 0x1d7425b8758918f 0x232e20284409193))) (q (q (w 0x233617882ef1119 0x1d12467c1ab0aa9 0x11c08e48d185de 0x2356053811691a7) (w 0x45a46bc4e10aa1 0x12dc26948d981ca 0x237627085c291b7 0x144a46fc3ef08f1)) (q (w 0xeea470c16d0a52 0x224c37948e38092 0x131426087929127 0x15c437f48939126) (w 0x5c40fc48e58e02 0x1bf42bf86f091cf 0x1f6c1f787aa91d3 0x1bc42bd86fe91d7)))))) (q (q (q (q (q (w 0x23be17086c891db 0x1ba2478c2e10dbd 0xc32479c2f305e2 0x15fc3cd48f585e6) (w 0x12ec37948f78efe 0x1bf2460c8c10f2a 0x1bfa47cc7b90976 0x1eea47dc70309b2)) (q (w 0x12ec3df88fd89b2 0x12ec3db48ff91f6 0x13dc2dd49018df6 0x15a42a9490389e2) (w 0x169a2a9c36d034e 0x11022b5c3d50ad6 0x241e22f890587f6 0x24262bc85730fbd))) (q (q (w 0x26c485c23b04f9 0x1f7c2be8734921b 0x15dc2b88732921f 0x113439c490f921e) (w 0x15f43dd49118e4e 0x1e9248ac72b1227 0xd8248bc6d70936 0x155248cc3d90a4e)) (q (w 0xf9a48dc1c903aa 0x179a48ec31d0642 0x244137491f8b8e 0x248e17083089243) (w 0x249616c819d056d 0xaae15681590555 0x179a156c60b0ff5 0x8a415a492788a2)))) (q (q (q (w 0x1d7406582d91253 0x24b62ad85409257 0x284497c141022d 0x10c15686949263) (w 0x12e425a8781113a 0x24ce07c82ea913b 0x129449ac2e10c05 0x24e61f485ac926f)) (q (w 0x16ba49dc45b0bcd 0x35c08b493d8452 0x25061df83ba927f 0xb1a4a1c4f50ad9) (w 0x1e924a2c25504b6 0x1a324a3c783097e 0x25263ab86ed0086 0x9b24a5c5c70e09))) (q (q (w 0x10b630585b1085a 0x1f8a4a6c35d001d 0x8040f1494f851a 0x9e24a8c60b0c0e) (w 0xb6430149538446 0x1854309800092ab 0x18561a6833a8c27 0x180a49dc2911275)) (q (w 0x156c30249578b8e 0x256e2e385b092b3 0x25763df82290565 0xee24afc28b04dd) (w 0xada30ac3bd0c2a 0x258e0fa8961832e 0x12ca4b2c1c70361 0x7ec18549678832))))) (q (q (q (q (w 0x25ae111826c92d3 0xb1c4b6c2cd0611 0x25c60b2826e92df 0x25ce145828d0d85) (w 0x1c7a4bac4d90a89 0x12e439f4977851a 0x39c24449798e8a 0x12d425c878092f7)) (q (w 0x5a41374947928e 0x25fe14885e692fb 0xc924c0c2910d4d 0x8a415c498387b2) (w 0x5a40f342b98c16 0x261e24885fe930b 0x13924c4c3710a9d 0x12942ff44e589e2))) (q (q (w 0x245c4aa86d69317 0x217c071875d01ae 0x10b62e3842c931b 0x263e3c184b70efd) (w 0x264644f885506e2 0x1bc24c9c28d0619 0x1bda4cac4b90976 0x26564ca8783098e)) (q (w 0xc224cbc85f06e2 0x6ac0fa499985a6 0x9ae114826a9337 0x267628c83d30b31) (w 0x267e35384bb0d6d 0x26863a284bb0dd5 0x16b24d1c2290b65 0x39424745dd8bba)))) (q (q (q (w 0x263e44f898e934b 0x269e0748405091d 0x26a630586071309 0x7924d5c071022d) (w 0x23413649ad82d2 0x204c04e843e935f 0x197c33f8626887f 0x12ec37449b182aa)) (q (w 0x3a424449b38e56 0x1eec25d86fe936b 0x1d740ce82b8936f 0x73c0fa49b98f7e) (w 0x6040fa49bb8392 0x26fe3038502937b 0xc2a4e0c9390911 0x12d43ae49c3859a))) (q (q (w 0x39407189c58eb6 0x1ee425a87aa938f 0x1eec25a87ac9393 0x197e33f865e9397) (w 0x17142f346498c92 0x195e33f8656939b 0x1eca4e7c09104d9 0xdc424749d181ca)) (q (w 0x275628b85e893a7 0x275e1a983510329 0x276639a82010d3d 0x27624edc1db0406) (w 0x65c2a147ed8fda 0x27762e285e493b3 0x12144efc0750915 0x974210808893c3))))))) (q (q (q (q (q (q (w 0xd3c19c49e380f2 0x11124f2c4450882 0x97c15749e780ea 0x27ae201848e93d3) (w 0x9f24f6c55b0b2d 0xef24f7c1750306 0xcbc19249f1866a 0x27d620e832493e7)) (q (w 0x21de1c888770882 0xeda4fbc0470771 0x1b422049f9865e 0x4724fec48913f7) (w 0x280605389ff81ca 0x215a501c34f0881 0x1b42444a05871a 0x28260ae8220940f))) (q (q (w 0x16b2505c0750881 0x88c1414a0d8b8e 0x28460ab82ae941f 0x17fa509c38d0911) (w 0x171c2f24a158ab2 0x286611182ca942f 0x166250dc2290b61 0x156c2c945998c0e)) (q (w 0x287e0b9850e943b 0x5d2510c0470779 0x27bc1414a238306 0x289e08b8073144b) (w 0x27342df4a29814a 0x28b613185d89457 0xb2a517c23d0505 0x22640aa4a31847a)))) (q (q (q (w 0x28ce2e286029133 0x28d639284c30e4d 0x1b4a51bca330b7d 0xc3251cc793019e) (w 0x12f43944a3b8c16 0x126c3024a3d8e4e 0x138e27884e2947f 0x290639284b90e55)) (q (w 0x12c2521c34f066d 0x1352257c4af0642 0x100c2204a4587a6 0x292621185ba948f) (w 0x223a525c3fd0912 0xdc41db4a4d85a6 0x280e5018444949f 0x176230cc61902a9))) (q (q (w 0x29462df8441083e 0x1214529c49109a1 0x284c2474a558806 0x295e11e85c29427) (w 0x9f252cc50b09c9 0xb5415a4a5b8462 0x12d430642f985f2 0xd5c1a6851294bb)) (q (w 0x29861ba848494bf 0xb1a2b6c3970ad9 0x205c3064a6381ce 0x299e2a682ca94cb) (w 0x29a62ba83c50751 0x29ae2b8855b0a7d 0x63c536c3530021 0x29c606a847a94df))))) (q (q (q (q (w 0x29ce26883050bcd 0xb1253ac3650a89 0x135253bc25904c6 0x50c4224a79878e) (w 0x29f6008806494f7 0x11ea53fc3350889 0x26f40fc4a81892e 0x15440e385a6937b)) (q (w 0x160c3064a838ace 0x2a1e3fc860c950b 0x10c544c1450235 0x8f42de4a8b8132) (w 0x2a3e06d8118951b 0x44a548c0910865 0x25ac2df4113828a 0xcc1e383a89527))) (q (q (w 0x2a5604b84328067 0x143a54bc49909a1 0x135254cc16f0a52 0x116c2684a9b8786) (w 0x2a7e24b84d0953b 0x1b22550c1290d51 0x180424d82cd020a 0xcac2194aa38bfe)) (q (w 0x2a9e24b85fe954b 0x1832554c4a509a1 0x2ab63988aab8afe 0xc62557c5c5154d) (w 0x2abc39546538ca6 0x13040948a9e9563 0x2ad605484409567 0x28c3544ab7883e)))) (q (q (q (w 0x2adc11f85be9573 0x2aee0978a9e956f 0x16fc55ec06f0881 0x2b062e8845d157f) (w 0x2b0e2e28559154d 0xbf44d74ac58e56 0xb5409e8308935f 0xa44120872105ea)) (q (w 0x16fc38f845f0d52 0xefc2694ac7958a 0x16fc5638abc9593 0x2adc5608739158a) (w 0x2a1a55bc72b0e52 0x183c1f3804311e6 0xcec1db83bd0642 0x2b1624b84ce9583))) (q (q (w 0x2b12563c12d09a1 0xcec1db8911077e 0x2adc51e872b1582 0x12fc5324a3d8e52) (w 0x47c08b4ab78afe 0x2b2e55b87309583 0x15fc566c8650c19 0x2b2c11e84bf0e62)) (q (w 0x2adc11e8acc9597 0x12fc2bf8aaf0b7e 0x28f4392872b0ab2 0x183251ec7310e52) (w 0x1cc2df4ab785fa 0x28f424784850846 0x151c56185ba947b 0x1832561c7290e56)))))) (q (q (q (q (q (w 0x8fc390871f05ea 0x1222567c2410ff2 0x108c5618ad180e6 0x28f42a385bb0b86) (w 0x45c08f84d0947b 0xb6406782b49587 0x2b5609e84d095a7 0x133a17cc0d505f1)) (q (w 0x183c4884ad7877e 0x2b6e19384fe95b3 0xc2256ec13709a1 0x11444bf4adf825e) (w 0x2ade55b86e895c3 0x5ca571c2c50e41 0x1ca2572c50f047e 0x13842dd85591562))) (q (q (w 0x1cc5254ab1947a 0x13842e18ab115cf 0xce421e4a3d947a 0x2ba62e285fe9563) (w 0x1ba2575c7f914c9 0xeda576c6890086 0x12d45674aef8676 0x2b3c57485be959f)) (q (w 0xc9424b85650ab2 0x1342567c72f147a 0x9040d64ae9888e 0x2bce0ba827a95e3) (w 0x10ca567cacf0e55 0x5640ba4af5811e 0x12143944af784f6 0xc941cb838f159e)))) (q (q (q (w 0x155a567c72f147a 0x2b3c27085c315e2 0x28f4192838f0ad2 0xb541594a3d8e5e) (w 0x1c840cb8acf85da 0x88c2dc823d0aae 0x35423c4af9947a 0xb3416a8ae295f7)) (q (w 0x2abc2de85490c0a 0x156424b8aeb15f2 0x2b5a557c72b096a 0x10ba571c497096a) (w 0x2bbc3928aeb8656 0x1c9c307891115c6 0x2abc2b2832507f2 0x1cc451e83e90e5e))) (q (q (w 0x2192557c72b096a 0x12d423b4ae3847a 0xd8c24b847695f3 0x28f41f484b5155e) (w 0x10243944aaf8e56 0x2abe51e8aaf15fb 0x1c9c3fc84b714c9 0x2bfe200832494cb)) (q (w 0x1342580c36308ed 0xf142674b039222 0x2c1e038827c960b 0x14b4584c16f0a1d) (w 0x193632683189617 0x1452586c3370a19 0x2a8a415c50d1056 0x1dc03585bd0b8a))))) (q (q (q (q (w 0xc941cb839900ea 0x138451e85590e5e 0x2bf451e8401155e 0x125c57c4a3d947a) (w 0x16fc2f684409547 0x2a1a557c23f0152 0x2abe5578817096a 0x1ba257cc49709a5)) (q (w 0x2a86053809d1542 0x1104091844714a9 0x39403686e91366 0xdbc24284ab0d92) (w 0xc9455787291426 0x133a52ac72b0e5e 0x1caa557c3c5096e 0x236a532ca5514ca))) (q (q (w 0xefc1eb8689027e 0x2bf6393836d15de 0x9f2298c1870a61 0x1aa4152809f15c6) (w 0x18344798aaf089e 0x1cd43fc8afd0e4a 0x2abe24b8727096e 0x2bf647980e710c9)) (q (w 0x183439783251426 0x1ca439384b70ff2 0x29543978325155e 0x1e252ac72b14ca) (w 0x29c2df8a5104ca 0xbd4390824101c6 0x99655b860d0e5e 0x10f422280a308e1)))) (q (q (q (w 0x12d4132871f15b6 0x135c39587390a32 0x1cbc192836d0a9e 0x5742ec4265947a) (w 0x3a403981ad0b7e 0x155413287291426 0x1cbc1928a3d06da 0x1946328831884cb)) (q (w 0x125c394836f0909 0x2ac42238b050922 0x1cac13287251482 0x1cd439783250e62) (w 0x1832132ca550ff2 0x9642ec4a658982 0x2bba557c5bb0b86 0x2c14392836d15ae))) (q (q (w 0x1c9c25e8911092e 0x295439a83250e56 0x2c1255bc2650e5e 0x1cac3928a351222) (w 0x1214248839115de 0x99455b872906de 0x295439a872f064a 0x21cc57b85d884cb)) (q (w 0x99252ac23d0b7e 0x4fc5764ab78c1e 0x2743544adb825e 0x111c22d844115db) (w 0xee456d84d115ef 0xc941b683d515de 0x2adc39c82650e5e 0x2c3e3958497096a)))))))) (q (q (q (q (q (q (q (w 0x222437480d70d91 0x10ac08f812f026e 0x2c462bf8a5c9113 0x2c4440b8a5510c9) (w 0x1cc43958b0f0e4a 0x294252ac72f156e 0x1cc03681ad02ba 0x1554509860f01d2)) (q (w 0xc941b78265147a 0x294652a87290e5e 0x2c0a324c6490631 0x4dc5288aef146a) (w 0x12ac1c886c90e56 0x183c1b784850922 0xc941328a550e52 0x117455e42658e5e))) (q (q (w 0x29465718816946b 0x12dc2e885bf0c1a 0x1cac3fc8a350e4e 0x9942e885bf0c1e) (w 0x2956067847a946b 0x45a55bc0870851 0x4bc2684ae380de 0x15540cb82b29607)) (q (w 0x26406b8ac2961f 0x1c7c4bb89cf0d52 0x88c39384b1047e 0x2a7a258ca510e56) (w 0x2b0e36489cf826e 0x2c46354813d153d 0x12c42148ac3010e 0x125c4888abb0dd2)))) (q (q (q (w 0x1ce413283210e56 0x10a62df8473146a 0x25da258c3730a9d 0x1714561c5e7047e) (w 0x27c55d86e89627 0x25dc14c827d0d52 0x244458985e7050a 0x1ce421485c50e56)) (q (w 0x4fc54f4429946a 0x2aec3748a8b0d12 0x2b2c392872b08de 0x10a420f85bf088e) (w 0x205a214ca3504ca 0x2c42237c8f30156 0x1cbc55f84471026 0x10a439582650642))) (q (q (w 0x25dc14c8ab89517 0x107c2208af70bce 0x9943958a8b0b8a 0x10a62148a350e72) (w 0x23bc1608b0f0e41 0xdc42548555091e 0x29445558725104e 0x99451e85bf0446)) (q (w 0x25de21487290e62 0x10a43948afd1559 0x108c24488270e4a 0x10a4394826512ee) (w 0x1ca41b889a484cb 0x290439589b3096a 0x15341de426584ca 0xaec0e481ac8853))))) (q (q (q (q (w 0xdcc57385c292ef 0x24445614a358642 0x1ce42dd85c50b86 0x294619a843c9483) (w 0x107c2e88a351482 0x28f4270854f0b76 0x1fba51ac72b04ca 0x1cd4397882b064e)) (q (w 0x2af45864a418e4a 0x16ec52085ed0bd6 0x183c5574a418b86 0x28d4192836d1482) (w 0x153c1b1872f0e56 0x99651e826509c2 0xeaa51ac2990611 0xa2c1864a41864e))) (q (q (w 0x2ae60c280109517 0x21ba2ebc4f70bad 0x13dc439486f89e6 0x176627b85d890e7) (w 0x14d23f9c7f30fe1 0x13d42b7453589e6 0x14ce27985328adf 0x682516c4231459)) (q (w 0x13ac29041a1829a 0xda618883688a43 0x68a1b3c31106cd 0x13ac29141a3829a) (w 0x173e27785ce8a47 0x8aa116c14f0459 0x13b42b1422b829e 0xfd618983f48ac7)))) (q (q (q (w 0xfca1f8c31307e1 0x5340cf43f38626 0xcb6187832c833f 0x136a26ec15109b9) (w 0x54426f44db82a2 0x228645088c089bf 0x241a45bc4eb116d 0xcc448c4907813a)) (q (w 0x2a0625a8a809233 0x217a438c2ed10e1 0xbcc43f4887910e 0x2aee17a827090ff) (w 0x9b242ec89d10b9 0x12dc219489d85fa 0x2b0e25c84d4957f 0x2a7a565c4c714f1))) (q (q (w 0x15cc2c94ae7896a 0x2c3e25a847895fb 0x2548c44f1521 0x1874000461b8c36) (w 0x630b80008c3b 0x55230bc62702a9 0x18ac0aa46278c52 0x55631781548c53)) (q (w 0xc62315c64b0631 0x19dc2c243198c9e 0x161633a85848c5f 0x1952325c67f0cc9) (w 0x19fc319464f8cfe 0x195634086588c67 0x189a000c6810001 0x1a0431546278d02)))))) (q (q (q (q (q (w 0x196633e86668c57 0x1932314c67d0c51 0x19e418c464d8cfa 0x198633186608633) (w 0x194230dc6630c35 0x191c31b46518cc6 0x190e32386428c6f 0x137230ec6470c39)) (q (w 0xc5426d44dd862a 0x137e18a84de89b7 0x136a26ec4e909b9 0x13a426f44db89d2) (w 0x139e27884e689bf 0x28b2323c18710dd 0x227c450466389ee 0xbde17b89248ccb))) (q (q (w 0x29c2333c4b914d1 0x4b456546758982 0x19e62628a948cef 0x99233ec327076d) (w 0x15e4306467f880e 0x21be1a288988d03 0x227e28e851f1131 0xb1c450c1c9035d)) (q (w 0x28b603a89258596 0x1902534c2d5111d 0x1dc2de461b8c36 0x2a5604884308c83) (w 0x2922565c36b15dd 0x106c2e14a498832 0x25c44e4aef8b7a 0x2c461b28a6a913b)))) (q (q (q (w 0x1832589c57b0c19 0xddc1db4b15921e 0x2c6616f861e962f 0x28fa477c8ef0615) (w 0x2c4c3994a3f85b2 0x2c7651685be9637 0x9f258fc3e90b7d 0x2c8e11f8b21814a)) (q (w 0x1112592c2231051 0xcd40538b27880e 0x2cae26b85ac9653 0x24d2596c0cf08f1) (w 0x45a597c5c70936 0x7342b74b31814a 0x153c59ac5571667 0x2ce62ba860c966f))) (q (q (w 0x19ca43cc29910f1 0x71459dc5630ca2 0x189c3358520967b 0x2bae1f78aea967f) (w 0x122a5a0c3ff0911 0x171c40a4b4386e2 0x2d1e1f4842e968b 0x30a5a4cb390e69)) (q (w 0xd941d24b4b801e 0x126c4aa4b4d8af6 0x15842af889892ab 0x158609c830c8abf) (w 0x2cda5a7c2851245 0xfa42204b3786e2 0x2d4e1148ad296a3 0x2d56066849b08f1))))) (q (q (q (q (w 0xfca5abc72f02c5 0xe7c26743f38c92 0x14825acc60d08ee 0xfbc5ac4b5b82fe) (w 0x2d7e050844096bb 0x1aa25b0c4d70b65 0x1c421e4b639112 0x7142b14b658886)) (q (w 0x158a0e2c5ff0c06 0x149c2864b678ce2 0x29cc3014b698666 0x19c40e24a738b8e) (w 0x1cb41e081c58c9a 0x171c269857b0e46 0x114c22d86a91112 0x2ce439c891108ae))) (q (q (w 0x28c0b946718c1a 0x2d8e09e8b629113 0x2d743938b6b89a2 0x139c28646718ce2) (w 0x19c624b867096bb 0x2ab45b6c4e116d1 0x2dc614e827c96df 0x2c4c399867f0e6d)) (q (w 0x1cdc589873316de 0x19fe33889111692 0x2ab45b7c4e1155d 0x1cdc3978a3d063a) (w 0x19fc5ac83e90ce2 0x13843984b739636 0x99418d84b11556 0xfa439b8473073a)))) (q (q (q (w 0x19c45b98b1b16b2 0x13842a746718cfe 0x19c624b86708cff 0xe9400b80050c39) (w 0xfd42174b598756 0x28f4293881096e7 0xc9c5a38aae96eb 0x1cbc51e8b75063a)) (q (w 0x1ccc27089110e4e 0x19245b94b758af6 0x992324c3a10786 0x2dde397832507fa) (w 0x2ddc18e8409155d 0x13845ba867f06de 0x2dd62bd87330e5e 0x19ac2f18b5b0bcd))) (q (q (w 0x37c244466b8c56 0x2dde21783e916b7 0x1cb45bb83290cd5 0x244439384910e46) (w 0x1cdc2e384a10b0e 0x2dd425286c90e72 0x2aac398860d0e52 0x2dd65a4849d0ce2)) (q (w 0x19aa1f8c3f10b59 0x2db41324b778b8e 0x204c4fd4b798806 0x1cbc242848906de) (w 0x15941b7854e96f7 0x1a241ef85a696fb 0x1ba40d68677038e 0x155424580db01c2))))))) (q (q (q (q (q (q (w 0xfdc192856506de 0xcfc2f1851716b6 0x12842e386c916ee 0x1c8c396872f094a) (w 0x1ccc5bc87370922 0x1cc42ba87350af6 0x1ce424e87290afe 0xda25bccb750ce2)) (q (w 0x2dfe1d583a5002e 0x2dea5bccb790c19 0x18342bd8733080a 0x116c35484910e52) (w 0x19c45ba873916f2 0xe1c1bf853e96eb 0x27f620189fc8a7f 0xf045bb83ed085d))) (q (q (w 0x133c2bf83a10786 0x183439c87230e5a 0xfb65ba8b390e4e 0xf041e1857f0cd5) (w 0x2de630f866e96ef 0x2ddc2068b4716dd 0x172c3244b478742 0x1cb439783c1168e)) (q (w 0x1ccc39387390e46 0xfb439b8b390af6 0x133c338857f0e62 0x180a1f6c60d16ea) (w 0x2dd45b545cb85aa 0xd6c21e43ed87da 0x192613283331022 0xdec1928b2b16d1)))) (q (q (q (w 0x2bdc1f483f7038a 0x1c8c396872f0a6e 0x161c394845308ae 0x2ab439b8b1b0b8e) (w 0x2ab42018af6955b 0x19c4394891116ea 0xfb65a4873907da 0x15ba0cac0090329)) (q (w 0x155c51e81cd0636 0x143a338c4e10cfe 0x135251ec51506a2 0xa141844aad878a) (w 0x2c6e13185d895ef 0x138433f838d0961 0x2d1e20289b49657 0x1e25b5c2410595))) (q (q (w 0x1cc13e4b7580fa 0x180a5bdc06d16ef 0xfb439545df8bbe 0x28b603b8a2c87db) (w 0x2d925c0c34d16c9 0x101c21e4b838666 0x1d41ba848a970b 0x8f413d4a6194c2)) (q (w 0x2e2625284d2970f 0xfb65a4860f07d9 0x2d2625584a90649 0x153c2ab83971665) (w 0x18a431a81a09667 0x2e2e1e284d28c6b 0x29025c6c44709a9 0x290608e84430056))))) (q (q (q (q (w 0x153a5c7c4171059 0x11741924b918aca 0x111c40f4b9388c2 0x2e5e295850c972b) (w 0x2e6623484670649 0x1fd620e83910fe9 0x16b25cdc02900bd 0x18cc0cf4b9d8b92)) (q (w 0x8ec141419f8c2e 0x2e8613185d6973f 0x170a5d1caf704f9 0x12125d2c23f0812) (w 0x29aa5d3c397071e 0xc925d4c48b06c6 0x8f41634bab8722 0x2ebe036827c975b))) (q (q (w 0x2ec62e982370b7d 0x2bca5d9c6410b75 0x47c1864af3847a 0x137c3258616976b) (w 0x10c0a18118976f 0x2eee59989e09773 0x46a5dec3350a19 0x1ba434480431542)) (q (w 0x2a8608f81290276 0x209a5dfc3ef085d 0x2a842684bc1882e 0xdac4f04aa18d52) (w 0x119c1b683249787 0x2b6c35483b908d2 0x111c39784d1027a 0x1c94306890f15ae)))) (q (q (q (w 0x1cac307844707da 0x2b5e053890488d3 0x18e25e2c1cd0359 0xd9a31cc2110c4e) (w 0x193232bc63f0cae 0x161426d83cf173a 0xd9c32d86550cb2 0x11dc23c837d0036)) (q (w 0x2a5200dc7230e5a 0xcd45b2464d889e 0xfb43928a870cab 0x1a22234c60f08d2) (w 0x4fc36486e914f6 0x196656d8137025e 0xee456d801b09a5 0x18341f783ed0e4a))) (q (q (w 0x13e41f78b010a6e 0x1ba200dc60f162a 0x47c56d812f0232 0x1c9423c84d30192) (w 0xfbc00d83bf07da 0x1ca42348727150e 0x6e39b860f0e56 0x23ba234c3711775)) (q (w 0x134c2c689e11692 0xedc32c83310c1a 0xfb4392872f06e2 0x1964564860f0e6a) (w 0x6c58a846909ca 0x1cac1f687250c1e 0x196e13182c68037 0x1cc2344cb490915)))))) (q (q (q (q (q (w 0x204c55047358d02 0x1c94397889b06da 0xcb2477c44707da 0x1e218842f000e) (w 0x2f02196c32f16c9 0x23bc32a4a95883a 0x110a477c3ed0e4a 0x133c223845b15da)) (q (w 0x1c9419a88ef077e 0x6c39c872b07da 0x2b244774aa1950e 0xdb45c848ef96c6) (w 0x2b2448383249593 0x111c22d832d0d52 0x2d8c47784e509a2 0xfb4392872f1542))) (q (q (w 0x23be00d87390e56 0x277e1b889df104d 0x23bc4888a730e6d 0x23be00d87390e56) (w 0x116c22188890d51 0x20403c4889888e 0x2a861d784848103 0x2ef40c3888914e5)) (q (w 0x1cac39c83350a2a 0x2b6c4888a7295b7 0x1ce439583ed0e4a 0x1cdc47784e70036) (w 0x6c39a87328037 0x83430f401b91de 0xd8c1dc48ef8412 0x2b6e197826494e7)))) (q (q (q (w 0xcc4132caff04c9 0x14ac1324aed8e5e 0x19c41b68aed1022 0x196426842658e5e) (w 0xfb4392872b0ce3 0x194433d85ce95db 0x2d8e1c689f49603 0x16fa324c4070c91)) (q (w 0x99458a4ad195a2 0x9961f687250e72 0x94e12984111601 0x16ea55ac4071569) (w 0x94c2ff4b918ba2 0x2b6c21e42538c0a 0x1024074848e95b7 0x6c1328a86973b))) (q (q (w 0x24443248b1484cb 0x2bb41328a870bb6 0x2022132c72b0036 0x1344395464986da) (w 0x2a1e1b683b69013 0x2b6a4c1c3d51305 0xf644fc4adb880e 0x2bb6203844093f3)) (q (w 0x996132860f0e71 0x11aa5ddc3771135 0x20225e0c31b0642 0x19643954809888e) (w 0x20261f687251012 0x1cc456d86810e65 0x2b6e1f687250caa 0x24441f686710e49))))) (q (q (q (q (w 0x27c13e46718bb6 0x2f1e2e285be9223 0x1cac4048adb0ce1 0x16ca00dc2650036) (w 0x14945de42658446 0x145429488888ce3 0x2502404c335177a 0x12444ef4889864e)) (q (w 0x6c24b872915b7 0x2f261f687250e56 0xfb439289df1629 0x6c24b87290922) (w 0x171c2f14b158e56 0x19c428b87391797 0x1c9c3998735177a 0x1ce25e6c3ed0e4a))) (q (q (w 0x2f3439a86711012 0xfb4392872b0e4e 0xd1c33548098e66 0x171c5e6c4d50bc6) (w 0x1274250858709f2 0x1cb4391872b0036 0x1cdc58a860f0e72 0x2b645e487330e6a)) (q (w 0x2f2427388090856 0x1cb639b872b162a 0x1222399c9411039 0x202606f87358812) (w 0x1ca425286c90922 0x1cb4395801b092e 0x1cb60388a508037 0x250603a806d14fd)))) (q (q (q (w 0x2b66286835b1055 0x5ca58ac331172d 0xe4c1924b978302 0x1cac32c801a9793) (w 0x10c200dc3ed0e4a 0x35c08a43ed87de 0x1c961978b848cb3 0x3745c2c241058d)) (q (w 0x2f462e3897e979f 0x190e11586430ca5 0x180a5e9c3ef08ed 0x135c2804bd5894a) (w 0x2f5e021811a8a03 0x20aa5ecc44f0e4d 0x5742b7482b89c2 0x12dc2684bdb8bb2))) (q (q (w 0x2f7e04c86aa97bb 0x2f86097813d0dd6 0x122a5f1cae70e85 0x15ec39f4be594a6) (w 0x104c1274be78e9a 0x3bc0bd81c1070a 0xc2444780ef81e2 0x1d1c383873d019e)) (q (w 0x2f8449f41c1868a 0x4dc09786cb0dd6 0x35c45e424f823e 0x78a209c141070b) (w 0x130c3064be1832e 0x4e45ef811697d3 0x4cc5344bdf823e 0x1aac20986ca97d7))))))))) (q (q (q (q (q (q (q (q (w 0x2fb6269844f094a 0x12dc5f7c2f10c19 0x2aa43654bf18e8a 0x2fca5fac14317e7) (w 0xc3414c86ab0826 0x1d4c4578201049e 0x10c307868b0e8a 0x160c2bb873f0e9e)) (q (w 0x10ac1788bf10c0e 0x2fde0d58b6a97e3 0x22bc1e3824f09a9 0x15d43a7860f0e8a) (w 0x1a2c44684c30856 0x2fe65f8871f0082 0x2fe45f88be91119 0x1d141e98bec97d3))) (q (q (w 0x2234261860f0e9e 0x2fa442880e317be 0x2fc438f80410d16 0x1d125f6c42b115e) (w 0x38c5ef84c314f2 0x29143a24bdf90a2 0x22345f68bde97f3 0x1c7c020868b17d2)) (q (w 0x15dc4464bdf97e2 0x181c26a4be98aea 0x10434583c7049e 0x2fb638f888d0e8a) (w 0xdec2e384970389 0x101419287510e86 0x110419983fb080e 0x111c22b84530886)))) (q (q (q (w 0x15fc3a580a717da 0x1cf43a4888d0af6 0x1d4c5ef87410e8e 0x2fa43a787450c1e) (w 0x101454f8742838b 0x29c32a8a7f088e 0x160c2c0873f0e96 0x181c3a2824f038a)) (q (w 0x18320e2cbdf0e82 0x1341ce81c5119a 0xdee0ed8051038b 0x4d408b80d70d95) (w 0xed42474be9823e 0x3945f6c405088a 0x1341bd84b50e86 0x1d0405381db00a2))) (q (q (w 0xa643a9437b97be 0x45c06b8bf297e3 0x10c4bc824f17ea 0x1d04053837b0d16) (w 0x76c0e2437b97be 0x11042028743096a 0x2f7c3a080a7088e 0x2e2c3a741c586f6)) (q (w 0x116c24c87530c1e 0x50c39f86ab0d96 0x12d40e28043028a 0x101408b8743023e) (w 0xdec223844100ea 0x7165ef8741014e 0x1d121bdcb2f0e85 0x126426941c5838a))))) (q (q (q (q (w 0x12e45c6844092f3 0x2fce0d582ca971b 0x2e342028af90e85 0x223425c83c717d2) (w 0x1c7c05380410d16 0x1d145ef8741038a 0x2e3622d8ae6838b 0x1d025efc4e10aad)) (q (w 0x2b74223844f0882 0x1d43a184b50936 0x514355874501ca 0x1b408d81430d96) (w 0x1d0a5f4c68b038a 0x134a5fac4b501ca 0x126c16984d10382 0x1b2c3a1873b10a2))) (q (q (w 0x2fd406b80e501c6 0x2f762278bdc8383 0x1d124f6c57113d9 0x83c18541c18382) (w 0x35c09986ca97eb 0x13520e0cbe90382 0x1d0a5f4c44f096e 0x1d14248849710ae)) (q (w 0x7140e0811d00e2 0x12dc08c811f09a2 0x1d140538741089e 0x70408e80990d56) (w 0x250c2d34bfb838a 0x2ffe4b481f497fb 0xc22600c2030615 0x180a601c29305b6)))) (q (q (q (w 0x301616d830904a2 0x301e0fe81ff0c2d 0x27448389f30885 0x111c457845b0d56) (w 0x27ce26887530e92 0x30260fe81ff02a9 0xb2a405c36d1015 0x58a605c2c904ae)) (q (w 0xf1c3454c0d8e92 0x2fec58186ea981f 0x1d1430384471607 0x15d4307874e9823) (w 0x128424e866a9827 0x1cf43a285750afe 0x304419f84470e8e 0x1d4460987530b8e))) (q (q (w 0x1d2c2bd874d1022 0xcfe1ad834f0afe 0x15e43a5880916b9 0x1b2c1db83710e9a) (w 0xd6c24b84a50e86 0xcfc39f8355069e 0xf4c267466b8922 0x15dc38f80450d16)) (q (w 0x7b45cb4b5d8c0e 0x169c2a383b6972f 0x30445ae874e9823 0x144c286873f172e) (w 0xd5422383bb0e96 0xd6c335833f0e7e 0x2b1c3454b5d869e 0x20bc44680450dd6)))))) (q (q (q (q (q (w 0x1d342be871f158f 0x181c223874916ba 0xcfc39f834f063a 0x1d245634b5d8cd6) (w 0xd3c18e8607088e 0x1c7c335833f0e7e 0xcfe3a28b5d0b02 0x107420f841715a1)) (q (w 0xe3c192866b962e 0x144c2738b970b4e 0x1d3c19f87490a1a 0xedc2bc874b0ae2) (w 0x1d342bd873f0776 0x2742038a7e958f 0x19aa568c47108d6 0x2b46568866b8642))) (q (q (w 0x111c5688bcb0ea1 0x145c2bd873f067e 0x1d3c56385250ea6 0x1d342bc874b0ae2) (w 0x2c5e2bf873e958f 0x2d7620f84170b75 0x2e5e2708b7d064a 0x2fe6303844717f1)) (q (w 0x183c3a2849713e5 0x1d0c3038bf90e9e 0x1d125fccac7149e 0x2fec3758bf9025a) (w 0x125c12789f297f3 0x15dc3a7860f0e8a 0x2fe434580450e3e 0x181c52783bb0e86)))) (q (q (q (w 0x181c54f4bf9958e 0x2f52608c745049e 0x12842684c1585aa 0x2e5c3a885c7179a) (w 0x1cf43a48c110e86 0xcfc30384470e8e 0x15fc3a5840d158e 0x1d14127860f0ea6)) (q (w 0x2fe439f85750e9e 0x30443a14b978642 0x30442028742979b 0x11ac238809d088a) (w 0x15d43a7860f088e 0x2e5c1928a870e7e 0x2b1e5638749067e 0x1baa562c6071589))) (q (q (w 0x207c3a246778cee 0xefc2238bfb0dd6 0x86c0fa4ac7958e 0x2fe60d582c8972f) (w 0x2d7260bc20114d1 0x52405e4c1989c2 0x307610a81f49837 0x307e07280990239)) (q (w 0x30864de817703f1 0x2c0a52cc5a914b1 0x181c2238c23892e 0x27842488b02984b) (w 0x1d0c1b88607088e 0x2df45994b03984a 0x2c0c3a24c25904e 0x7dc4b281f89607))))) (q (q (q (q (w 0x1b2c25289f292cb 0x183c24480df049e 0x1d241b58325082e 0x15c43a7833f0c0e) (w 0x27843a28b030e9a 0x1074307846a849f 0x15c43a7833f049e 0x1d342bc874b066a)) (q (w 0x1d12127cac71606 0x1d0c30384471846 0x304c39f424f849e 0x86c0fb49f3849e) (w 0x1a2c1e388309607 0xba413348318436 0xaac06f80e900e6 0x143c409816d181a))) (q (q (w 0x12142448547161a 0x169c2b38c110e86 0x1d3430384471062 0x1d3c2bf874b0af6) (w 0x1cfc2c1871f0aea 0x108420e89f3049e 0xcfc1928417083e 0xefc5ca42678e92)) (q (w 0x5b4287426784ce 0xcfe5fd86ea85d3 0x4a443e426784ce 0x1aac5fd86eb0532) (w 0x6ac521873b1026 0x99c418850903e6 0x181c30484470e92 0x1d2c2bd874d158e)))) (q (q (q (w 0x1c7c2ba874f0afe 0x1d4c127873f0b06 0x2df45e6426793e6 0x15fc3a585a70a0a) (w 0x1d342ba874f0aca 0x1c7c30388310af6 0x20c62ba874f0b06 0xf7c3458bfb0ced)) (q (w 0x2b1c22382671062 0x93c39f85750e9e 0x11c1dd424f8e8a 0x19de1c5837684cf) (w 0x20c62a8838f06e5 0xbcc306487d8aae 0x2b1e0c3817693e7 0x2cd633f84e11669))) (q (q (w 0x2e5611b85d30b79 0xb2a5e6c16d03e5 0x1046074be197c2 0x11ea446c71f111a) (w 0xcc41924c0f86ca 0x304e036848e9823 0x1efa611c60b0569 0xb646118229146e)) (q (w 0x3241b589e10922 0x23044ca840500e6 0x3a43ae80df0dae 0x5940fc4a3790be) (w 0x26e44df81971366 0xed43df88ff0572 0x107c4f089b70b7e 0x28dc192841d152a))))))) (q (q (q (q (q (q (w 0x3a406489010eba 0x250447c844100e6 0x1b4222832f064e 0x23044ca885f080a) (w 0x25944d949b99342 0xed44df816502d2 0x23040368445064e 0x136442f8483132a)) (q (w 0x26fe1588997136e 0x12044df89b50dd9 0x26fe25d885f0906 0x1c0c2dd85c51275) (w 0x265c27c84e3137e 0x267c5c987050906 0x217c4ca836b1026 0x120e25d89011182))) (q (q (w 0x230424189410df9 0x2302241c4bb132a 0x2a824dfc9951282 0x304c51bc44510ee) (w 0x265442f832507ee 0x281a550c9011182 0x2a841d7843d0fea 0xc941fb8995146e)) (q (w 0xf6c42f88c11202 0x121a1fbc99507ae 0x132457e4a0780da 0x1c1428c894b102a) (w 0x28de16c86c48993 0x217a550c48510bd 0x25842aa4afd891e 0xe5c17b89b712c3)))) (q (q (q (w 0xb64242841d064a 0x37c22086ed0d8a 0x2bf4064806d01d2 0xee419780451366) (w 0x24043058405076e 0x23041fb899510be 0x2bf64a5893685ef 0x1b14611cb930e06)) (q (w 0x1cc06f84410b86 0x138c20286f700da 0xdac1dd8997066a 0xbdc46083f71202) (w 0x2bf2613c99510be 0x12245a486c50c1e 0xc9452587030dee 0xcd44cb84e306d6))) (q (q (w 0x10141dd832f184e 0x23044ca82f707ee 0x122257ec90110be 0x30a61928c27883a) (w 0x5642ec4c2b86d6 0x144c27381730b7e 0x25f447c4c2d8a1a 0x30ac18e835b185a)) (q (w 0x1144d989970c16 0xa44037806d0116 0x267c21e8b930e0a 0x2684480836b087e) (w 0x2bf41da84450152 0x217c17b88c1080a 0x2a4460497d932a 0x111424189a115fb))))) (q (q (q (q (w 0x1c0a241c8c1087a 0x11042e18b930992 0x10142ad806d00e6 0x292c47f8a6a8993) (w 0x23e427183250992 0x23044808335065e 0x217c1b583630dee 0x26dc4be8701132a)) (q (w 0x1c0a264c2f7132e 0x1bc3828b450b86 0x10f422284471726 0x240427c84e3080a) (w 0x265442f836b1182 0x25f438082f7132e 0xd6c6164c2b8992 0x2b64273866b15a2))) (q (q (w 0x11145c98afd00de 0xeec02284050caa 0x217c4ca88c11202 0x19ac61588f88cd7) (w 0x265c1b5897d0992 0x217c4ca83f705ee 0xfde16386ec85ef 0x120c18482cd05aa)) (q (w 0x204c4cf813b0c16 0x1a1c48088c1087a 0x1bc1db86f705ee 0x111457e89a10522) (w 0x2e4c3828813133e 0x265448088c1087a 0x19ae503885e8993 0x1fd433584830911)))) (q (q (q (w 0x111437b885f0992 0x132648088c1087a 0xedc335c7f50cd5 0x1114264836b12fb) (w 0x26544608901087a 0x20a44d044c990be 0x183c4a5893d0612 0x1c0c47f89590e02)) (q (w 0x1cc37685c305b2 0x138c4db860b01d2 0x1b1409a849109f2 0x2654264832f1692) (w 0x1bdc480885f1182 0x2a8424782f70d0e 0x2304264885f0872 0x20a66098440826b))) (q (q (w 0x4d6460885f026a 0x181416682d907ed 0x24d21fbc7010ab6 0x1bc1fb860f1296) (w 0x292436284410e06 0x12442408b49083a 0xc9427c84e3136e 0x4d4480832f06d6)) (q (w 0x265446084c910be 0x11045778c2287ef 0x37c03680730d8a 0x138c37b83f70912) (w 0xcbc1b5832509f2 0x132442f81351202 0x16b209ac9951182 0xf641db43f79296)))))) (q (q (q (q (q (w 0xfa430783f68903 0x4d420188ff0e06 0x27b209ac8c110be 0x1a1c37b83d3041e) (w 0x4d44db870105ee 0x217c20288c0826b 0x293c3fa843c85ef 0x2e9c4b043f7904e)) (q (w 0x1bb420e82d9064a 0x1b1403680e90882 0x3241fb832f1692 0x265c17b8827091e) (w 0x2304480860b026a 0x151209ac85f132a 0x252c2f142f7832e 0x2d942238b930e0a))) (q (q (w 0x1c0c273850d0a2e 0x4d437e83351202 0x217c1b589971182 0x25c428944c9932a) (w 0x2684192829106b6 0x2bf4382899f083a 0x2e4c40984890116 0x100c3f58a7f0906)) (q (w 0x2404305836b0992 0x1bf419a86f710be 0x120e4608995026a 0x2d943fa8405090d) (w 0xcd444d885f1202 0x120c4df89951182 0x145209ac1350dfa 0x2a4c273448392e2)))) (q (q (q (w 0x267c3e082910906 0x182c22f841f08ba 0x2bf44d0808b07ee 0x4d425d833514a2) (w 0x230453f890110be 0x25fc3e04487932a 0x16fc1b585c51726 0x2bf44d0844713d6)) (q (w 0x2744cf806f1282 0x217c09a84bb14a2 0x26544608a7f1202 0xdac335889a8993) (w 0x139c286835b064a 0x29441fb84870992 0x2304480833514fe 0x1112243c85f132a))) (q (q (w 0x2654460843d12fa 0x111c4ea44c99202 0x4d425d87c10cd7 0x8a44da875c927b) (w 0xa44045860b04da 0x2bf44d08b930f82 0xdac409899f088a 0x240442f89950992)) (q (w 0x10f420e81350976 0x4d425d87bf1182 0x169c5a287bc92c3 0xb2c0e481eb1286) (w 0x8a44d9875d058e 0x1bc137826d02d2 0x2584417882d00da 0x23e430587bf127a))))) (q (q (q (q (w 0x22c22383f7090e 0x26845c987c10522 0x204c4cf844515fa 0x217c4ca84c906d6) (w 0x12ec48088c1087a 0x1bc2e144c9826a 0xfdc22284e30992 0x217c4ca88c11202)) (q (w 0xb6451943f7890e 0x3a4039875d0b7e 0x12142488b490dae 0x12ec480836b1426) (w 0x26541fb832f026a 0x27aa264c85f1182 0x217c4cb8a9513f6 0xfdc19784c9064a))) (q (q (w 0x20b648088c1132a 0x24f65ae8abd15dd 0x1324192882d09c6 0xfdc19784871202) (w 0x1102264c8c1132a 0x20b60378073184e 0x12ec3df860b1255 0xbdc16589a1026a)) (q (w 0x1b457e848f06c6 0x107425484410dae 0x26dc09a84bb0c0e 0x121c47c84c911fe) (w 0x24ae460885f105a 0x1512426c6071099 0x21344dc4961833a 0x20b4495848900da)))) (q (q (q (w 0x4d425d832710be 0x121c47c84c911fe 0x20a2416c8c107ee 0x217c4168997152a) (w 0x3092414c9951182 0xc9c426482d86d6 0x139441688ff109b 0x1cc24388f90992)) (q (w 0xdac247806d1372 0xfdc1978829064a 0x265409a84bb1202 0x217c20288c110be) (w 0x99414141359182 0x121e0ce895087ef 0x11c4a384051349 0x132609a81db0cca))) (q (q (w 0x11141a78a051851 0x101407280a70882 0x11c4a381db0cca 0x132626487b7026a) (w 0x47c0fb81fb1499 0x251c500898e9053 0xc22416c1350992 0x2306305885f8516)) (q (w 0x73c47cc25705d5 0x2406145826c91ff 0x26435b811f1181 0x13243ae80e7023a) (w 0x2945fd492b826a 0x1324073811d1256 0x1ada495c1350eba 0x2ac05087451182)))))))) (q (q (q (q (q (q (q (w 0x4724a8c11f026a 0x21544a88971938e 0x24ae09a84c91256 0x132405389710269) (w 0x1bc1634951826a 0x39c4bec11d12e3 0x24ac166895110aa 0x24ae3ae84c9026a)) (q (w 0x24ac09a89c70231 0x10645d5492b8992 0xd344a8c48f0916 0x16c2d2891c932b) (w 0x22a43df45a58776 0x16fc16c895c9153 0x12245a484230dae 0xc742d281f5032e))) (q (q (w 0x1c403787b70c16 0x2943a2806d0232 0x4d4264882d1256 0x5dc0ab81b08b4b) (w 0x181248ec9651842 0x265e2ad895d85aa 0xf643de84890922 0x1edc1dd85a5064a)) (q (w 0x1eec1b5806d00e2 0x20b449580a71322 0x22a22d2c1350992 0xcc428583251496) (w 0x25940b2891d0b4a 0x1edc305899106d6 0x2943a280a70116 0x20b449582b100da)))) (q (q (q (w 0x1c424784c9026a 0x132409a89ff00da 0x138c20388388b4b 0x169442a8135023a) (w 0x213422248398992 0x1efc26c807300ea 0x25044e4891d1072 0x4d408e892b0562)) (q (w 0x20b42d288550f76 0x19dc1dd48398992 0x140a426ca210cef 0x21e43e048a989b2) (w 0x86c40587bd1726 0x111c05d86b70296 0x2724610827d0882 0x250406b807300ea))) (q (q (w 0x169442a882d0f6e 0x7d441c811b023a 0x110a495c4c9026a 0x1ef24cfc3bb171e) (w 0x1f040a583dd10f2 0x111c483845d0d6e 0x11943ff85989343 0x202c34b814b041e)) (q (w 0x268443d83250f7a 0x35c41c811b077e 0xcbc22089411392 0x4743db8075088a) (w 0x215441684c9026a 0x171c4c645998b4a 0x2e4c2e187c10f7e 0x16641dc836d0a9a))))) (q (q (q (q (w 0x24ac03980750882 0x169442a8839023a 0x4d43db84c9105a 0x4d42d28855014e) (w 0x251c50081348993 0x169605388d88b33 0x1ffe4c78947026a 0x170a416c40513c9)) (q (w 0xd3c61448398806 0x24ae22284411426 0x4d24c6c0a7080a 0x26ce4a389a181ca) (w 0x29a24dbca131851 0x263409a49b9841e 0x12dc25c877f0f0e 0x26364d989470992))) (q (q (w 0x4724dfc1710501 0x281602389ff814a 0x1d62503c135131a 0x230416682d5058e) (w 0x281c3a08119023e 0x47404c86b300de 0x12dc09a898d008e 0x59413848c18992)) (q (w 0x11c50088c0940f 0x4d40728135131a 0x21e410d87ae9183 0x2ec4e886b50296) (w 0x30840fa827d0bee 0x111c4a089c900e6 0x35c08d80750882 0x12d446084b70f26)))) (q (q (q (w 0x2634023811d0992 0x5745cd4a4d826a 0x11c4157814b0642 0x5ac2fb80bb14de) (w 0xae43d84a9384fa 0x24742a685c30573 0x65c0f48a930e86 0x32408d8829149a)) (q (w 0x250403980e30eb6 0xcbc1d780d70daa 0x47403a8441088a 0x1e4c09a898d008e) (w 0x132425b84b51182 0x21e41ee87ae923b 0x21ac4fb811b0296 0x111c06b891d1442))) (q (q (w 0x11c08e80750882 0x12dc3c98135131a 0x230426484b50d6a 0x1d6c06482b890d7) (w 0x17b42ec42b981c6 0x56415c85bf083e 0x288419a874302ee 0x274215cc07500e6)) (q (w 0x9f42fb80bb10d6 0x20a452681970572 0x1cc03a86d50882 0x38c3ad811b01ae) (w 0x24743c98047023a 0x12d446084b7026a 0x52a15cc98d0992 0x29c15c48298176)))))) (q (q (q (q (q (w 0x12dc25a88c10f26 0x45a15cc1350992 0x251c09a80a71282 0x61c0b944c990aa) (w 0x4520b9c50d0a2a 0x10c0508b5f00ea 0x4fc09e86950d6a 0x221c2328a0a90d7)) (q (w 0xa3435a87b30142 0x221e42a81350516 0x217642e80a70235 0x21ac34a843917ad) (w 0x1ad2435c85d027e 0x28442e88c1827a 0x21744f3811690bb 0x251c09a888710d6))) (q (q (w 0x289a42ec7a510aa 0x215415c81350156 0x21743a144c98992 0x8045f544c98992) (w 0x271c06b86970dae 0x29c08d81170086 0x1cac42a8947026a 0x132615c84c9096a)) (q (w 0x28ea42ec07d0181 0x21ae14582010272 0x4d40728b310269 0xa2c2b048878992) (w 0x182c08b80990d6e 0x1a5c10088870e8a 0xae439581350086 0x13222b0c1350232)))) (q (q (q (w 0x23522b0c5611342 0x4d42b0898f1366 0x155c5e2854e8ac3 0x247605386b2910f) (w 0x44609a81111661 0x1a4a4c6c3350a29 0xa2c05386650ff6 0x158425b860b027a)) (q (w 0x1ffc0888bfb0086 0x26448e4111826a 0x4d42b084b70222 0x1586430879c8223) (w 0x44409a88d90991 0x199619385028223 0x182c07389991191 0x26541dc47ff826a))) (q (q (w 0xccc19248d9877a 0x4440728118923b 0x5ca088c4c9026a 0x80c39544c9866a) (w 0x2d4c3df49958572 0x170c26b85029343 0x181c30589a11367 0x4d40858445064e)) (q (w 0x1cac0b487a50222 0x272436b87450572 0x4d408582b9144a 0x24a43d849a18222) (w 0x181c30582d91366 0x12d439481690192 0x12d436a87430572 0x289422283271342))))) (q (q (q (q (w 0x35c03980751392 0xae40728941138e 0x42e08881350216 0x1a5a4d0c5170b29) (w 0x18cc30b486b90d6 0x271e1018a8a8c67 0x42c505c0a70239 0x12d434a410b826a)) (q (w 0x12d43944a278d2e 0x182c4e34a3b8e56 0x13cc5de87c4949b 0xae451d4a9389e2) (w 0x27c44cf8a7e9477 0x10dc417499f866a 0x12e43db49f1882e 0xd442214aa18f0e))) (q (q (w 0x7ec5344ad186b6 0x47c305880295fb 0x51435b48038222 0x2d1610082990d2e) (w 0x20b2085c10b0b31 0x42c0888135021e 0x7542b74599928e 0x110419989b696a7)) (q (w 0x111c42749b7888a 0x2e3e20289b696bb 0x16625cdc20303c5 0x4344a38aa1171e) (w 0x44409a810b021e 0x251e20384e68b33 0x444087810d17d9 0x2a8609a810b0b32)))) (q (q (q (w 0x110a5d3c2011475 0x182c4d64bab888e 0x2e9c51d802b0c0e 0x42c2cc8043144e) (w 0x221a5e2caa1026a 0x1dc2728445076a 0x714512823b047e 0x43c15c89c9178a)) (q (w 0x2a8409a85990222 0x16843084beb8216 0x2b442f98325150e 0x29fc32a8513082e) (w 0x4d40878beb066a 0x42c45285990222 0x251c28a48a59542 0x27124a3c33514fe))) (q (q (w 0x714512823b090e 0x272c4a389c9178a 0x2a8451d8a27114a 0x444087802b0572) (w 0x4d408585990086 0xfec20e8440838b 0x10c5d38a26890f 0x7942cc81350216)) (q (w 0x59401586070c16 0x2fb40858a3b038a 0x42c086810f0b32 0x228a085c111026a) (w 0x305a0e2c10b0572 0x16660e28111023e 0x228e07280710239 0x166608585991191))))))) (q (q (q (q (q (q (w 0x22961b889ed0f39 0x263c45288a3091d 0x42c42a813501ce 0x71410284b70b32) (w 0xa14156459987a6 0x47c247807704fa 0xa0c11d8758855b 0x7940f18165033a)) (q (w 0x182c15683710f3a 0x43c08682050c0e 0x22961da8514855b 0x2dac03b84e7091e) (w 0x5a40cb879b0596 0x182c0f281e302ca 0x79610284b70c0e 0x2644247807717c1))) (q (q (w 0x434303860b03ca 0x166410282ad0e82 0x4444c78855038a 0x79608584b7026a) (w 0xfa420489a30f41 0x2644443848f09ae 0x42c46488550572 0x1d040f288c90ac2)) (q (w 0x8142cc810d055a 0x44409a86070c16 0x7140858855131e 0x80c40141e5896e) (w 0x264446c4205838a 0x2943a042ad931e 0x1d64073811d149a 0x50c35986d3040a)))) (q (q (q (w 0x7943498043028a 0x263c088811f026a 0x12dc0e2810b10aa 0x182c4e1897083cb) (w 0x444073811d023e 0x215409a81e50056 0xab442a41e58216 0x47c44742058216)) (q (w 0x79446482d50222 0x7960e2810b0406 0x223a156c3630a85 0x44408f81e5132a) (w 0x1bc13d456185aa 0x247a401c2810b33 0x8140d7494788a2 0x65c0e481e30056))) (q (q (w 0x182c11d82c70596 0x1edc0e282b90c0e 0x4d407381e5132a 0x42c42a85611192) (w 0x26a40b987b89387 0x123c1b883b509ce 0xb241208077032e 0x39c0e282b9058e)) (q (w 0x1d1442a85611192 0x4d44c7802b1386 0x1eea4d4c1e50216 0x12241b8849112b2) (w 0x23240738077091e 0x4d44c788550ac2 0x26a416681e50216 0x181c305802b17c2))))) (q (q (q (q (w 0x39c0f28995038a 0x21542b088c9026a 0x228416549958216 0x81415c806f01ce) (w 0x265408e81e50f6e 0x4d42b088c901ce 0x4744b8810b10aa 0x158446480e7132a)) (q (w 0x7960858855026a 0x42c3cf84b70f79 0x5a43dc41e583ca 0x1adc43581c4840b) (w 0x50c49186d68573 0x44408f860b0572 0x12dc4588745026a 0x4d215cc1e50c1e))) (q (q (w 0x15860858855183e 0x4742b080a50571 0x206435b42b9826a 0x1f04088811f0c16) (w 0x10c34b82010c1e 0x79425b81350572 0x15860e2810b131e 0x1efc3a288b10859)) (q (w 0xb2c5b582230476 0x78c0cb860f0f82 0x1a5c100802b0c0e 0x12dc09a82b90086) (w 0x182c085898f03ca 0xe5c4b3442d838a 0x26442aa848b091e 0x10b4464819d0f76)))) (q (q (q (w 0x15840a081e3032e 0xac02186970402 0x4d4303860b0572 0x215425b81c50222) (w 0x29a20f1c10b131e 0x44408f87ff168a 0x1b5c07388c9038a 0x4d4085885501b6)) (q (w 0x183c25b87c103c6 0x1c42df41e383ca 0x51451a86b28573 0x10b630787a3023e) (w 0x50c21682e10da5 0x50440c86b2885b 0x1e8c08f82e10da6 0x10b434982010c1e))) (q (q (w 0x78c30581350222 0xc2c0e2810b03ca 0x78c21686930402 0x44408f81350c16) (w 0x42e08581e5038a 0xbd411282d70565 0x4d6036811a8223 0x283a0e2c2010615)) (q (w 0xe3c2ab41e382ca 0x2b9c3de41e58aa2 0x8143a242d78f5e 0xbd604b8430840b) (w 0x1b82216c2e10dad 0x15863b387010196 0x2972303c5670aa1 0x2d4c16447ff8aee)))))) (q (q (q (w 0xb2a40cc1e50aa2 0x2254375485581ce 0x225607288bc90d7 0x134a450c5c712a9) (w 0x22e40b148c98c16 0xbcc45d49558df6 0x263e4ab87029177 0x111c22684410de5)) (q (w 0x179c5e387029323 0x264437b4995923e 0x9cc1658075132a 0x58c0e481f304ee) (w 0xa74479828512aa 0x1c1417686ed0542 0x264637d88bb054a 0x58c4cac1cf1171))) (w 0x270e1f785b09353 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722104838),(3,807167736690852362737047683144),(13,95663820357678),(25,33249039131134402605867025),(64,7859258829188887683222),(119,9135411188751258165245873797788206449078548275226),(133,95),(136,32439284441130),(137,5866758253904959512718),(154,87971601801358),(170,14905419600110310195234),(185,1040455772025569454),(202,70124486732194071539032209),(207,2028384577127457100133599765872650),(208,10994736874783114616842),(209,10994736881380184383498),(224,100066229706806),(226,279256165400182801),(241,100615380688935),(242,129207784546474),(258,1035927976296177703),(277,1378133375436881971),(278,1378164162030895155),(295,119309226336310),(297,2434171435411844410366175868420162),(306,98414009008210),(307,936862535235526815),(309,4243030392569445408806),(341,136351858475160),(342,914291204744372266),(348,134156727500951),(363,1080983764853260320),(372,1044962122311000233),(378,3468384250458863493151),(379,770176016601333834),(380,50031738896415),(396,14794739153262386675778),(406,118761685901513),(415,12214255646),(435,12175328513094859710474),(436,12175328519691929477130),(445,8043600137797717377053),(450,87971601817753),(502,4243174525351855054870),(504,102158511920029105136517204),(505,282280555275775397087943393346),(506,1522279352254496851),(507,6752256010986929799250),(521,10671595673),(532,8670992145571644792974),(534,10469769277),(543,8412683686993852940441),(564,1080993118353580239),(567,118209178165311),(576,1085481323207401670),(577,69823804902812966394978326),(579,121510465020054),(599,14832844956),(600,8707921672962785788108),(612,8523413693780991590574),(621,194620672491619),(622,194621209362531),(623,194621209395299),(625,15705358563),(626,16242229475),(627,16242262243),(640,1022377595532795942),(656,13282160193960348811304),(657,13282196222757367775272),(664,8855486620552901755047),(665,1117020816129196200),(666,1117024664621220008),(671,495454789460271181),(681,8670987641972487217325),(687,2292182186367447838471540521107490),(688,8855274911783164182555),(689,13429734148749316948012),(693,8892375592454766067885),(694,1067481769849888940),(695,131957301805228),(706,118478862892864009660907566),(716,101167352037527),(722,120410952958111),(741,7785381947),(743,13724918087124272185396),(747,134706416484532),(748,136355885252788),(750,4464630037525796954194),(751,544986138419888185),(771,1085496717980573866),(777,1751936541212622854),(778,1035945575932575886),(779,14315123789751604543522),(780,282280554242613596177798856738),(781,1382641371768242182),(782,1842008533760032774),(783,15089887040847405711394),(787,14499591230488700059682),(788,14647165183078376472610),(789,14499591248083033849922),(790,963869287847886934),(791,119687788712478638835613742),(792,12617998506),(793,11031603344631304355874),(794,2150183021712667094620374800023562),(795,3350827),(796,2271877479334687806636249575604240),(798,3186995),(799,14315123807345938333762),(800,134156727894227),(801,2028448957264014187374941544284211),(803,136355079839911),(804,1058459725644046478),(805,3187043),(806,3579091736498885025817),(807,3187015),(808,14942313105852063088706),(809,15052993570294320398402),(810,127008090284239),(811,2150183031385254387290908018622474),(812,720663362091008142),(813,1103484725191131290),(815,3187027),(816,3318099),(817,136355885326525),(818,896276805899272230),(819,508960089509019662),(821,128107668250680),(824,9187564043226314367183),(826,414381198463688735),(827,8634058125027915120782),(828,396364600662482975),(830,114363102478407),(831,1094504467595583690),(832,58830785069118),(836,8412701696994047139994),(914,1094493471136932041),(918,1040450275608486039),(921,62569216715274728079884319),(922,133605428519066),(1013,1094495120471548102),(1014,131953073455153),(1015,508960089509019718),(1016,126457662546031),(1017,1035906536960811024),(1018,125359158403281),(1019,113813011112078),(1020,131956831797359),(1021,279253966376927249),(1022,4058747620858488348719),(1023,508960090314227759),(1024,1117019161626460249),(1025,12349530278),(1026,1117024659184681049),(1027,103366643826839),(1028,133605428519069),(1029,1058459725644292241),(1030,66528238960695),(1031,837722313356206107),(1032,1094503917638443206),(1033,1026940026482163865),(1034,544999334170386520),(1035,12215238719),(1036,8855495625550381531290),(1037,66528238829623),(1038,436897547735531551),(1039,53332220182559),(1040,8855148803293056737310),(1041,66524144877606),(1042,752161617890566242),(1043,1058466873409683663),(1044,977382834770772112),(1045,614091710584585833374241325254),(1046,1035948325248549014),(1047,8412692695292820635790),(1048,8670987648019868508330),(1049,1026937277300465809),(1050,133603012305049),(1051,8966158066798841749654),(1052,1094498968963571890),(1053,1058448728514674830),(1054,1094477526137757846),(1055,508940846511808544),(1056,8855419025868775497821),(1057,1080949679992578107),(1058,10738720910),(1059,544999333096513592),(1060,133603280773279),(1061,101712946692184),(1062,70730204160225930347012238),(1063,128101225758808),(1064,12483739711),(1065,131956831281259),(1066,986391134678106271),(1067,120960977617055),(1068,113811936895039),(1069,1040440377856114857),(1070,7969822190145430036630),(1071,279256165937053721),(1072,33249407921889691860066318),(1073,9663946783),(1074,12483674175),(1075,4464548966684452061216),(1076,36574175502948083540893744),(1077,837769596852756510),(1078,968374535870169230),(1079,16617155289764583561958767352223170594),(1080,3959881776),(1081,136355885252793),(1082,4169459590705384341542),(1083,8412710711340798976150),(1084,544997684231733273),(1085,8892366596800853450951),(1086,1058470171877425322),(1087,53330273828895),(1088,7490080713748104462364),(1089,1044962122311065775),(1090,32988570320927),(1091,1058470170803519662),(1092,113808983597127),(1093,932341340871843994),(1094,55011991501149145550733358),(1095,32989308649504),(1096,436899746758787103),(1097,119861130018911),(1098,120407261962393),(1099,86322065391674),(1100,2028448957264014187371642338213922),(1101,1040449725382910154),(1102,391843957598208031),(1103,20106703344301110340738612848971055138),(1104,544998782937817117),(1105,120410684514446),(1106,8523413689382676512911),(1107,806178422186795034),(1108,4243246591742992498726),(1109,1117010367546572857),(1110,1040432131183337622),(1111,1117010367546597430),(1112,136351656443961),(1113,932341891634380959),(1114,1080977170870689822),(1115,13282155690358707970088),(1116,103366643802285),(1117,12215107647),(1118,87971601793177),(1119,102815075917977),(1120,981868288160776225),(1121,133606032556210),(1122,16309330098),(1123,986391133402873998),(1124,436899746759041056),(1125,120411020517526),(1126,819742552953045055),(1127,1062978718233223343),(1128,12214599743),(1129,932341340804694166),(1130,118208238706842),(1131,1094504467595583658),(1132,8412701699742960402574),(1133,436899747228942368),(1134,1094503917571162290),(1135,4243174525901812195354),(1136,1085494517078286505),(1137,7674777888649368551568),(1138,1080992564033478686),(1139,1040432130981970062),(1140,1035941174596984862),(1141,8929260079443331440723),(1142,1053955573106466846),(1143,15089945614031377539106),(1144,128653330300989),(1145,11678236735),(1146,30789547065375),(1147,1035945575864721494),(1148,103915862720668),(1149,8929278060856559296542),(1150,1053905541636317280),(1151,103915862761628),(1152,279253416822382614),(1153,16309330130),(1154,118761685950614),(1155,14430150809),(1156,131957099716711),(1157,102816686727318),(1158,102816686727321),(1159,131957100232815),(1160,828762948696793241),(1161,128650310320175),(1162,128654538301536),(1163,119857237196893),(1164,8892371093803075444872),(1165,129206173802669),(1166,8523422700980582056135),(1167,66528171720760),(1168,3210012722792375828505),(1169,34088618819613),(1170,1053945129088696474),(1171,544999332425170969),(1172,4243030393119402549274),(1173,8412701704141543784598),(1174,508967238213845034),(1175,716158662750707862),(1176,968361341596418201),(1177,995399433578709153),(1178,7785381917),(1179,7785422877),(1180,116006262300770),(1181,544999333096251417),(1182,1094498968695120082),(1183,87971601817750),(1184,127008023109787),(1185,130307833036972),(1186,102816753819802),(1187,544998782669357081),(1188,6862832853051513225232),(1189,1116979576859156510),(1190,119308287082633),(1191,1117021357562339383),(1192,8412701700842472407194),(1193,828762947891413043),(1194,56826413414915290053197854),(1195,66528171753532),(1196,62129588371516),(1197,66528171671602),(1198,7248511035),(1199,279253416017076246),(1200,4058765635257266298927),(1201,53199193063014718004224026),(1202,1053944579131490446),(1203,121510196510876),(1204,97310940299296),(1205,806178421918326806),(1206,103908010033184),(1207,6899884008967600799776),(1208,103366643630231),(1209,136349642858551),(1210,4243246591742992531498),(1211,103915862737067),(1212,3579091738697773875229),(1213,990912328639144095),(1214,846779544954421390),(1215,544999332492271641),(1216,5829855740959857762334),(1217,1085492868750647503),(1218,33249260347934903093248014),(1219,14832009324),(1220,1062978719844098255),(1221,63778922962973),(1222,1040455773166624934),(1223,8928935766943175507998),(1224,6826088027678638071838),(1225,544969643463671840),(1226,102816216899757),(1227,62129588371515),(1228,279255616248348701),(1229,1058448728581857422),(1230,36574175502955781263065105),(1231,8523422700980246069390),(1232,1049400842967154736),(1233,517967838720778295),(1234,120410617757855),(1235,120410953302203),(1236,8412557569709800022184),(1237,116009215451290),(1238,33249260347934903160397838),(1239,252231819058208793),(1240,12507342870528068485154),(1241,73449991975800894099341350),(1242,120960977617083),(1243,69823878784448976383066262),(1244,62126366654481),(1245,103915594293390),(1246,96218677321870),(1247,1040432681274695830),(1248,8117553765420777758818),(1249,522480784801194034),(1251,4169243414074979778585),(1254,134698295296056),(1255,436900847009071133),(1256,1116980129165148250),(1257,1058466323049865370),(1258,128101225529400),(1259,7416487435123968778406),(1260,770176016668516426),(1261,131951059410991),(1262,134698295427128),(1263,129207382008015),(1264,14765744330),(1265,537329452481481841116341010582),(1266,1035946125889749142),(1267,118210788810902),(1268,1117027410178801816),(1269,1094495120404332698),(1270,62129588273200),(1271,8486326530506415726742),(1272,8412692696942356586638),(1273,7382745119),(1274,1026942225639637192),(1275,936862535503962271),(1276,1085485721589465289),(1277,118761685926043),(1278,1094495670428696791),(1279,100615985512590),(1280,120410952949902),(1281,118211594494102),(1282,932345739924988058),(1283,752135226322731030),(1284,1080963428250878096),(1285,118208171557006),(1286,66528171802706),(1288,1116994424494465176),(1289,120410617782426),(1290,15905751132),(1291,66528171851832),(1292,102815746965555),(1293,522480784196984887),(1294,508967238213894224),(1295,8560329705972183711912),(1296,932356186829086879),(1297,126456253759655),(1298,1035928531555958934),(1300,1035928531287408799),(1301,8966063473609245655096),(1302,128657021952174),(1303,1094477526070509718),(1304,1094477526070542490),(1305,16442425404),(1306,544969643799085081),(1307,711654507125628958),(1308,8043744272225300602907),(1310,127008761258150),(1311,59379735289885),(1312,4381532836666137127547448691654735),(1313,119311374598343),(1314,4169401061505165950993),(1315,1094495120471548054),(1316,133605831188693),(1317,1094498968963555482),(1319,1058466322915647686),(1320,1040450275608510671),(1321,995348850271780896),(1322,3468402267055859392541),(1323,1094498968359362743),(1324,124807925784691),(1325,101167352160406),(1326,60479649833022),(1327,127007620407462),(1328,1053963273782280396),(1329,986391685037965471),(1330,60479246942239),(1331,8670992143371883397274),(1332,3959816224),(1333,62129588420682),(1334,109412682498185),(1335,109413823348873),(1336,3468402267055859392543),(1337,114363101986891),(1338,4058765635258407313450),(1339,134702725243050),(1340,3579091737048439324689),(1341,87421711687822),(1342,515043509127709532471063355532),(1343,1040449725517127830),(1344,53332421459994),(1345,8892389116998953074861),(1346,51682348613679),(1347,1058460275534569670),(1348,716156463458951310),(1349,279253416688222233),(1350,1099011914909311159),(1351,986376289995956366),(1352,3579091736498079719449),(1353,125908511481958),(1354,1058466323519676623),(1355,3579091738698310746141),(1356,1085494518957400233),(1357,3579091737048439660576),(1358,4464548966684787212313),(1359,436900847009071136),(1361,53332421525578),(1362,3800452665933491200022),(1363,63778922963035),(1364,436900846807285789),(1365,56631157710910),(1366,4169401061505166336032),(1367,9150679560628882538706),(1368,8486475169637500305608),(1369,436899197539835929),(1370,133605160050871),(1371,73752592536779443454320793),(1372,109962371203209),(1373,265742617940377622),(1374,118761685926067),(1375,436897548205604886),(1376,87421510402081),(1377,436897547735916576),(1378,499952891059699792),(1379,128108541165735),(1380,1085496717980852429),(1381,69521315265630145689002184),(1382,102266259226718),(1383,3959832618),(1385,409861654911008797),(1386,436900847076179993),(1387,118761685950623),(1388,74962256293719262833090758),(1389,129207314800733),(1390,436900847076179997),(1391,436883252742389791),(1392,544999332425162777),(1393,98417029406874),(1394,73450803871294694345785512),(1395,53332421574688),(1396,977334451762331680),(1397,34760417766588171598618703),(1398,133605160050838),(1399,133605831123122),(1400,1094473127420068011),(1401,73450729886136926427529384),(1402,3468384250458057990169),(1403,101708986810400),(1404,436900847009005600),(1405,3468402267056396263455),(1406,11878752288),(1407,1094500067938238664),(1408,2434178864865468816033824912195636),(1409,1085463728604979342),(1410,4169401061505434845263),(1411,116010826260658),(1412,1044962122311065769),(1413,1121523315976364201),(1414,8560329705974331457736),(1415,436899747497394202),(1416,508965588342366287),(1417,58830180966462),(1418,1121523315976560841),(1419,927841586246377526),(1420,15089887045795744907298),(1421,136355885252797),(1422,9003105611335123484846),(1423,134156727500883),(1424,101167352135839),(1425,133603012305055),(1426,100615380738099),(1427,133605092802710),(1428,1094501717474140319),(1429,73450951463264434129682638),(1430,3468402267056396263453),(1431,66528171745309),(1432,100616052662426),(1433,1080993118353596618),(1434,8966198612941531087050),(1435,8855495625552529318092),(1436,62128715849790),(1437,2271899778577775247328590166507564),(1438,2271899778577775247328590166507581),(1439,2271889873848535090615370251567138),(1440,120960977641626),(1441,1058466873409659034),(1443,120960977658043),(1444,1026942225773822109),(1445,534850550051423518200377278608),(1446,3948026620171965292614),(1447,101708986581021),(1448,118761685434451),(1450,423388398255071261),(1451,810743601982406702),(1452,8295777903114884582873340615868439),(1453,120960977617053),(1454,128107668250740),(1455,972895731106177177),(1456,124802287943730),(1457,1026942225639629000),(1458,14497276102),(1459,14610325769466728251436),(1460,1085494518957662409),(1461,133603213525146),(1462,8966203116541158547657),(1463,74962366992199753001500882),(1464,824258249557745814),(1465,836881924411169340971496931398),(1466,7748434238013682426006),(1467,101167351947414),(1468,13318999609771288756258),(1469,12349530267),(1470,1085496717980950733),(1471,6693467548053696636604553487810630),(1472,118761685917897),(1473,127008090284233),(1474,133603280773274),(1475,1094477526137757862),(1476,436900846270414877),(1477,4169401061505434771488),(1478,544988887332945945),(1479,8523422703179806228630),(1480,1121529913046376658),(1481,1121521666105204940),(1482,1121529913046163637),(1483,1085463728873414798),(1484,1121521666105114777),(1485,4169459590705384341518),(1486,133605361270971),(1487,102816619479190),(1488,134706416484541),(1489,6752310054178901164064),(1490,133605831172279),(1492,8117553765420576366690),(1493,118210788769881),(1494,1094478076094898330),(1495,101167352135835),(1496,1121529911972421813),(1497,16376553698),(1498,88514847244336),(1499,282282369181081190045405478946),(1500,932332544577454225),(1501,70730683825120790760251596),(1502,1044962122311327951),(1503,4243174525351855054918),(1504,136354006221005),(1505,120960977592525),(1508,1067478470241165512),(1509,66528171851864),(1510,1040428282691272873),(1511,133603280773277),(1512,544998782736457753),(1513,4243174525901812195402),(1514,63778184462365),(1515,932333094467453073),(1516,7895990143215137570841),(1517,9150688574425945243852),(1518,436899747228549145),(1519,1094503917571096746),(1521,8043600124601765904416),(1522,66196141802114401211973664),(1523,1053955574717079606),(1524,436896997979717657),(1527,7382745135),(1528,1116992766971658265),(1529,1058448728716075162),(1530,508940846780121105),(1531,1094503914618085530),(1532,1058449279075868826),(1533,12215115830),(1534,72846414752957380297097388),(1535,6457126115804482863136),(1536,508940846780244000),(1537,66524614664224),(1538,50581696061472),(1539,14315123789751940145186),(1540,14905419600110645796898),(1541,102816485294234),(1542,819754099772031030),(1543,3948026620722459303962),(1544,8523422699330979070151),(1546,63778184454173),(1547,32438747398161),(1548,1094503917571219669),(1549,455609692782968003228951773320),(1550,1085463729074946190),(1551,120407194804366),(1552,1035927981598785678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7447989a91321 0xbb437688bb0542 0x1bec0b149918df6 0x271624d89589353) (w 0x17fa4e4c1a502c5 0x2bbc43949cb8936 0x126c5194a0f8b7a 0x26461798990944f)) (q (w 0x7ca51dc4a512ad 0x38c08e4a4d82ee 0x16b2568c0991543 0xf1c2694b4587de) (w 0x2d7c05d811a96a7 0x5d60238174974f 0x2f1616581c9058d 0x2cc25e3ca3d066d))) (q (q (w 0x144a5f0c28300e6 0x14525f5c35f06a6 0x13842874bed89c2 0x308e12d82c49827) (w 0x30960c4818303e5 0xeb2613c3270a29 0xcac305860906ca 0x284c02383749853)) (q (w 0x219c3ac4c2b891e 0x1d745af8757078e 0x51405d80470d1a 0x182c08b811d023e) (w 0xbb4152876b1322 0x69c4b24b5f90ca 0x1dc5af4c2d83f2 0x28b25afc2830476)))) (q (q (q (w 0x2d5a617c2cb0352 0xa741788865178a 0x2f165af82730542 0x30c616581ef15a1) (w 0x47c1e3860b1711 0x216642c811c9867 0x1d7261ac11d1321 0x45c0a086cd1866)) (q (w 0x1d5c61a80410d1a 0x9cc5e28c3110b2 0x2166176899116be 0x2d7e0d289bb0591) (w 0x25e25e2c49916a5 0xbc44c8888d0c16 0x644288497985de 0xcac2738c0d0e96))) (q (q (w 0x1d040d581a503de 0x2e7403b84050596 0xea41938363091e 0xac30586090756) (w 0x1b2c4bc8743128a 0x47c0a088cd111a 0xbc44c88117023a 0xbbc42c873b102e)) (q (w 0xbbc42c874505da 0x308a42cc9910132 0x7044c8488d84aa 0x1e320e0c2ef10b2) (w 0x1d724bcc3c707a6 0x26743464c2381c6 0x18243b587670ec6 0x5c461182c505da))))) (q (q (q (q (w 0x7ec10a821304e6 0xbb40fa81f91376 0x26440e082a510b2 0x1d6c09f8bc4933b) (w 0x39434687570d9a 0xbb430580e301ae 0x267461180470082 0x26764c882ed10b2)) (q (w 0x21644c880e310c9 0x27c5d3499d933a 0x2f163b08162974f 0xbb44ce8c3181c6) (w 0x704150829d10b2 0x11344e7499d9322 0x1d643b5860b1846 0x35c36681c1054a))) (q (q (w 0x21644c880e50eb6 0x21644c880e305da 0xa0c0f78ba69867 0x38c432807300ea) (w 0x70404f899d1866 0x221a0e0c99110b2 0x13453e84b10716 0x71c0e689410a16)) (q (w 0x6b40d98a250396 0xa0c072810d03de 0x1114220834f00e6 0x46a086c0ab00ea) (w 0x2e4a0d9c0ab0296 0x6cc02f82af07ae 0x60c0ae815f0396 0x5c419c81e914de)))) (q (q (q (w 0x6ce1a780ab0506 0x1dac48f89b30ed1 0x6cc0b18763053e 0xbb4432876102e2) (w 0x7041428609021a 0xa0c0c1816501ae 0xc9c220844700e6 0x4360558075088a)) (q (w 0x21e43b3821b1051 0x1d8c618829f0ed6 0x35c0e082ed0d5a 0x5c408d84470306) (w 0x1d422080730506 0x84c0a541b38156 0x35c0e081f50366 0x2194055811b021a))) (q (q (w 0x27940b8804c821b 0x5d653f81748367 0x5d44f2817110c9 0x1d41418183021a) (w 0x1a92086c0ab00e6 0x1ad2414c6e508b6 0x29e242cc7b308b6 0x111c52048798c16)) (q (w 0x1a343ae83c710f2 0x47c30586090eae 0x21b40238041022e 0x219417680ab021a) (w 0x11042238878821b 0x267606b88d49323 0x2352086c10d10a1 0x26ce08688d581c6)))))) (q (q (q (q (q (w 0xa0c537c1ef0595 0x278c2204a798476 0x182e3058a9693c7 0x29f62478a1306e9) (w 0x10453c82ef0d15 0x43407180a7023a 0x10146158a0094f3 0x2322500c1ab01ce)) (q (w 0x17dc15548c9878e 0x7044f1823b0882 0xb1a155c10d014e 0x1dc0d2894505d6) (w 0x434071810d0556 0x30ae1778bfa8557 0x282c08781ef173e 0x235408682ab01b2))) (q (q (w 0xbbc3a1410f821a 0x23344c888d08557 0x23340d98b9e919b 0x26cc08f8a7900a2) (w 0x434071811d008e 0x1dc16548cd814e 0x43408780e3119a 0x23361788b56821f)) (q (w 0x6ca4c8c49712ad 0x4740c181750286 0x235411d8b9f13c6 0x23320bac0ab01c6) (w 0x205c11d8c2f128a 0x2ac0718b9f0306 0x434087881702ea 0x13408e410d8382)))) (q (q (q (w 0x125c25286d4821f 0x6ce2e3878e82eb 0x179a4d9c17509a1 0x11445e849e3888e) (w 0x29e6195873e9417 0x1bc5f989590dfd 0x2fec45d4b5780da 0xb1a617c2ef17a3)) (q (w 0x7ac3184c3195c6 0x30d61e98af89867 0x21f261bc0dd058d 0xbbc606487d8356) (w 0x30ee17786ca9873 0x2c7a61ec1ab0aad 0x30940b14b1f8b8a 0x26ae4d58a7c987f))) (q (q (w 0x245a620c2ef0ea1 0x25643d7491782ea 0x123c03b82c69887 0x252c2f34c4581d2) (w 0x2e1403a85be988f 0x86410a89a89893 0x16fc51386f49897 0xb9403a86c501d2)) (q (w 0x8f416282cb059a 0x31360d38606944f 0x8fc118816309ca 0x9341c0886e989f) (w 0x17fc2c981bf02f6 0xf920dfc5950c02 0x6c4612424d8642 0x2c05f459382ae))))) (q (q (q (q (w 0x3146577832490df 0x2b52629c4bf0c19 0x315e2278c558216 0xc9262cc3ef0b65) (w 0x3842444c5b87c2 0x317e24b86f498bb 0x2042630c3d5150d 0x2aba631c35b069e)) (q (w 0x31962708c190df6 0x26a4633c16d110d 0x16ec2e185d30482 0x15dc5cd4c6989c2) (w 0x22ec0b6802b0dd2 0x19fc28783930772 0xdb42968b0b0e02 0x174c19289a91592))) (q (q (w 0x190427086fb0ba2 0x19060cb833109c2 0x73433f836d15fd 0x190619886fb0c82) (w 0x1bec32081e515fd 0x143a320c33109c2 0x31a44d486e98a5a 0xdb433f856915ff)) (q (w 0x16ec2e885d3064a 0xcc427086fb0c82 0x4144e586c48c83 0x98c20480750dea) (w 0x1ac5d985c50bb2 0x15641cb8399155e 0x1bec190836d0cfe 0x15dc306439989c2)))) (q (q (q (w 0x14a4633850e9397 0x2cd40e682411352 0x2c2e270867f0aae 0x72c0828ad30d89) (w 0x1bb411181ad12ee 0x14a42d3486b90d6 0x21ac6268c4b1352 0x28542a8486b8a96)) (q (w 0x21ae37b849710d6 0x75c0ea81050d89 0x25de2ac856f147e 0x55c0d38535143d) (w 0x143c0c681f6942b 0x28544d481ad02da 0x1bb4435897711ae 0xebc120823f00e6))) (q (q (w 0x109c37a8b0b076a 0x16ec41385c50baa 0xc945248aef0802 0x1bec19886410732) (w 0x26042f2439989c2 0x16ec2e28c650186 0x6440c9870509c2 0x6b40b6850f0a2e)) (q (w 0x2aba213c4e11352 0xcdc4db83730642 0x55c0d38a1f06a2 0x1a403786eb084e) (w 0x1dc11c823f00e6 0x109e1cc84e10df6 0x109a320c105146d 0x102425844278482))))))) (q (q (q (q (q (q (w 0x170c20383370636 0xe64270854b084e 0x21ae2048372884f 0xe6437d831d155e) (w 0x25de270842703ca 0x1cc03789b7066d 0xc94577839907fa 0x1bec21381e512ee)) (q (w 0x109c0f2837309c2 0x2c2a213c39909c2 0x2bbc1fc85bb0baa 0x9f24bbc4e10642) (w 0x25dc5574981941e 0x109c27086fb080e 0x1baa213c399066e 0x1a9c228897f04fa))) (q (q (w 0x1dc038806b0186 0x2ecc2e28aaf10e6 0xd3c19983530de6 0x1bec3828427063a) (w 0x183c59a442789c2 0x109c1cc831b10d6 0x21ae1cc8407066e 0x138433f81cd15fd)) (q (w 0x5b45784977884e 0x13844d4852d0a1e 0x1fbc37b4a15884e 0x183c38086f1064e) (w 0xc940f2897706c6 0x174c2e883990df6 0x19021ccc4e1084e 0x7542ff86010922)))) (q (q (q (w 0x69c2a8855903ae 0x75e270815715ca 0x28542a8860f0add 0x1cc03486ed03ae) (w 0xe6418d852b0482 0x17142e9886b0b86 0xdca0ebc42709c2 0x75c5d943998642)) (q (w 0x149c19241d789c2 0xc6c59a44278aca 0x2eca320c4270a6a 0x1754320486b8ba6) (w 0x152c4d4886b1766 0x14540c386fb039a 0x19060eb881109c2 0x5ca4bbc63d0c2d))) (q (q (w 0x125c37b4a1584fa 0x101c37a889308ee 0x175455783e90812 0x138437d886b1766) (w 0x1906320867f06c6 0x16dc2ec85f11429 0x19044d481a70836 0x14540388811030e)) (q (w 0x1dc2de84e103ae 0x8fc0b945b789c2 0x17c42db85c28be3 0x61c32089a9034e) (w 0x75c40884e10a2a 0x17c60ed81728b6f 0x109c4d4823915dd 0x14540c386fb0c0e))))) (q (q (q (q (w 0x16dc2a881d71022 0x1744415442789c2 0x14ac1924641863a 0x1dc2dd8641155e) (w 0x7940eb88110df6 0x190621384e10b6e 0x2bbc192852b17b5 0x79421386410b7a)) (q (w 0x75c40885b70aa2 0xee20ebc6fb09c2 0x704060442786e2 0x113422886b68a57) (w 0x1b0c22787c08b6f 0x116c35945b78b6e 0x2945f046418f2a 0x16dc32087a29057))) (q (q (w 0x190624c8b2c8b6f 0x21ae358844f0efd 0x224e4a588fb0b59 0x28563dd844f0d79) (w 0x287e360844f0f7d 0x1c0a51bc4e30b85 0x61c0fb4a3f83ae 0xddc3fb4ae5831a)) (q (w 0x29448543778636 0x138c0b6816295e3 0xbbc3a04aff89e2 0x124424489169617) (w 0x2cd631b865c965b 0x1bda5cdc353001d 0x218e4318687027e 0x2a5a5edc1ab14ed)))) (q (q (q (w 0xe4c2aa4a978246 0xb6406582b497c3 0x319601e873e9897 0x2182633c57d0c19) (w 0x4dc18548618afa 0xc842364c6985a6 0x108c5d0446d8636 0x15b627a856c98d7)) (q (w 0xbd2298c4f30a61 0x12f41f642f5898a 0x31be0d38c1c98db 0x2e02260c4c116a9) (w 0x12fc5754b5586aa 0x27ce25d89f295d7 0x2a42481c903155d 0xc4c1f94a91896e))) (q (q (w 0x2abe2778b0087e7 0x271a32bc3110cad 0x4dc55449c785de 0x26ae07289aa9603) (w 0x157a565c31b1595 0x12f423e455f89da 0x31c625a84d29703 0x1832545c2ef1515)) (q (w 0x13ac44f4c7385da 0x13162628af4913f 0x287257ac57b18a5 0x15e44544a1d8ae2) (w 0x314e261842e9153 0x20fa552c4c31549 0x12d42684c7585e2 0x193625b864c98ef)))))) (q (q (q (q (q (w 0xcb25dfc4bd177d 0x12e45c5432d88c2 0x31261208c489717 0x2ab24e7c4b5139d) (w 0x12e459c4aad8972 0x31e609e8a349673 0x2f4a426c0471099 0x17642de44bd897a)) (q (w 0x12442444bd395de 0x31f619b881098f7 0x2b1a63fc37111b1 0xf1c3684c818a12) (w 0xa7c13e4c838d0a 0x321e16c8956990b 0x1e52644c38b06e5 0x2792645c6d31712))) (q (q (w 0x3236086827d00ee 0x110a647c25704f9 0x35c5984c918672 0x325611f82829927) (w 0x2ac6464c97814a 0xdde1bb833a991b 0xd8c5c04c99909a 0x28f429a4c9b8772)) (q (w 0x21e43514c9d8a1e 0x2945bb8b30993f 0x328e02088449943 0x29408d4ca58d3e) (w 0x32a604f8116994f 0x148a655c1ad0aa1 0x12444ab452396f2 0x1a5c1e4878296f3)))) (q (q (q (w 0x2e061f78b80995b 0x7962a881e50add 0x1452657c7d502c5 0x2945bb4bc7978e) (w 0x1e82658c0a511a6 0x22c08e4cb38b8e 0x32de086827c996b 0x250a65cc1a703e5)) (q (w 0x11402f4cbb871e 0x7dc32383ba997b 0x12361ff848c997f 0x283a660c0a304f9) (w 0x5bc2714cc3847a 0x331611e8b8717a6 0x1f42663c55b0b29 0x33260b187d50b8e))) (q (q (w 0x58a665c4f102c5 0x106c2eb4ccd845e 0x333e26c85b28837 0x1f82668c5c70fc9) (w 0x126c3d94cd392b2 0x1ec266bc6e519ab 0x67a66cc6e30936 0xab20dcc01d0372)) (q (w 0x171c3a942ad832e 0x33760d5863099b7 0x122a66fc4030b75 0x8f41624ce181c2) (w 0x339606e82c299c7 0x9ea673c2cd12b1 0x1bec4d48ccd053e 0x2e7c03682c299d3))))) (q (q (q (q (w 0x6940f981cf0476 0xa8c493870499d7 0x16fc4a285c51352 0x2a4038806d0de6) (w 0x69445d823d145e 0xa1417686ed11e6 0x1222493c1c10d4e 0x1bd416382cd16f2)) (q (w 0x22c379845118da 0x2e7c054807100da 0x1c0c0e086a70476 0x249c17686ed1176) (w 0xa146234ced8e0a 0x97c2de4cef8e0a 0x5ac0b889a909c6 0x6ac45d823d124e))) (q (q (w 0xbb437688f3034a 0x26a414f8cee924f 0x1bb445d81a502d6 0x110a678c8f305da) (w 0x23ec67884470cca 0x5940b882770dfa 0xbb437681ab0c12 0x199645d85a911e6)) (q (w 0xa8c67448fb99da 0x22ec33288fb19d3 0xbb437688f3034a 0xbb467486ec8ccb) (w 0x1bb40d288bb19da 0x33ba47dc8f305da 0x26a414f870508a2 0x69445d88fb02d6)))) (q (q (q (w 0x1a9c47982ed0dda 0x199633286f30382 0x1104222834f13e9 0x271407486f491f7) (w 0xb3416582ed0dda 0xbb437682e50d8a 0xbb437688f3034a 0x154451384e4938b)) (q (w 0x73c0f9817103aa 0x289e17686ed034a 0x2714674c60f0e01 0x7cc1398a270dfe) (w 0x26a415781a5039e 0x70417686ed04b6 0x9cc67549c591e6 0xbb437681a5058a))) (q (q (w 0xa0a513c9c511e6 0x19943814ceb80da 0x6ac2718cc30ccb 0x33b647982ed0dda) (w 0x33b4675c17119d5 0xbb437682c5058e 0x11446364ced91e6 0x26a414f8cec88a3)) (q (w 0x1bec4e28a27199a 0x19924e2c2ed0dda 0x6240c181f3124e 0x199645d89c511e6) (w 0x9f4493c06d0595 0x199417686ed0476 0x7442a849c59176 0xb045d74a2783ca)))))))) (q (q (q (q (q (q (q (w 0x22ec33282ed0dda 0x8ec1634ced938a 0xbb437688bb19df 0xa644a34ced99da) (w 0x2cb45ab49478e06 0x251c382860f0e02 0x243435382bf059a 0x26a4171827d00e2)) (q (w 0x199415d827b02d6 0x271447981a51176 0x251e17686ed19da 0x9ea5abc0a904f9) (w 0x251c3794cf182e2 0x199467682bb16ae 0xbb437689c51176 0x5c40388a36928f))) (q (q (w 0x251c11e8b8704fa 0xbb437688f30356 0x19964e288bb0cca 0x33324a3c3e918f5) (w 0x271613e828102de 0x2c7e23c8b1f0c05 0x1bc263dc5730df9 0x75c37f4ced8656)) (q (w 0xa444904cf38e06 0x33d605589be9243 0x33de4468c251995 0x33e614f82a31995) (w 0x143c0c885991389 0x196c5464cfb82de 0x33f62e389348cb7 0x58a67fc047197d)))) (q (q (q (w 0x1e1c0b14d018f92 0x341617682b69a07 0x341e2c0857d0fad 0x1b52684c8650035) (w 0xbb44304d0b8196 0x3436575876290c3 0x343e3c183650f49 0x342a688caeb0f49)) (q (w 0xd9433a4d0b81aa 0x25c04686b29a27 0x345e114826c9a2b 0x42c3ae8a9d0d59) (w 0x9ae176826a953b 0x346606780d50d89 0x3454355808f0e81 0x49409486969a2b))) (q (q (w 0x346e3db8162824b 0x183268ec7c502c5 0x100c4954d1f8216 0x348603785be9257) (w 0x9ba691c4c70759 0x25c1384d25812e 0x34a617682b49a4f 0x34ae66185ef1519)) (q (w 0x16fa696c1a919c5 0x107c4394d2f8bde 0x2482699c5bf1a63 0xdbc2aa4d3582d2) (w 0x34e61ee85a69a6f 0xa2c69dc1270611 0x15442cf8a269a7b 0xad400c81a08b3f))))) (q (q (q (q (w 0x9f215ac2ed0566 0xae2513c23f0572 0x8c25642b980de 0x183269fc10301fe) (w 0xfbc50d4d418b02 0x350e17986649437 0x1e2a6a2c2ff0cc9 0x16fa6a3c5830afa)) (q (w 0x1dc55e4d49847a 0xcac2bf83aa957b 0x28460ae8a109a97 0xbc46a6c5811a3d) (w 0x32fc2a58d389a9f 0xf7402281f50772 0x32fc47b8d1e997f 0x7ec27c820b0d26))) (q (q (w 0x171c2e68bb69aa3 0xb5466e8758976f 0x2cec3004d53859a 0x81c5db86030942) (w 0x1dbc47b8cbf0d26 0x7ec6a9870f0f2e 0x1e5422b84530f3a 0x354430687a30f3e)) (q (w 0x353c393810b09f2 0x1d626a8c79f0f3a 0x350c58581c115e2 0x35462db8d5105da) (w 0x1e8c28f82970bd1 0x355624e86508a3f 0x1a4c1038bb70bc5 0x1e5c47b84fb197e)))) (q (q (q (w 0x7ec3d184f90e1e 0x1e746a787270a3e 0x30fa27dc10b0c1a 0x1d640d58af1111a) (w 0x13ec1768d431616 0x353c3938c4d1aa2 0x1e7c3ce84d70f32 0x147e1b8879289f7)) (q (w 0x32fc349813f0615 0x30fe3ce8d530f2a 0x13e461f88f70c19 0x23de3cf84fb0216) (w 0x1a4c3ac813f14d1 0x23dc2cf821b0356 0x1e7c3ca879d09ae 0xb6c58c44fb89f6))) (q (q (w 0x13ec6a0872691ef 0x70415744fb8216 0x7cc578816b111a 0x1c9c0d5859f1633) (w 0xbc46a18b0b0eb2 0x1e7426b84fb05da 0x30fe2c3861089f7 0x328c34944fb89f6)) (q (w 0x47c097813f0de6 0x354606c8c30997f 0x347a6abc90d0d65 0x7543184d598ae6) (w 0x356e0d5855103ca 0x1140fa82ad0771 0x1bcc6a886d2855b 0xb3408f812f026e)))))) (q (q (q (q (q (w 0x21c43ac8307061a 0x35762bc8d1e9aa3 0x98c5e94d5f89f6 0x2c2c546823d1092) (w 0x358617687591a86 0x295c6b1c0711079 0x1e846b08d5e9acb 0x13ee26b84fb09b2)) (q (w 0x1e7a28fca810a3d 0x357e27d860f1ab2 0x256215ac2470569 0x27b416a8a69099a) (w 0x128424e8652899b 0x1dfc1df82ac9acf 0x295c6958d62855b 0x1e846958af09ac7))) (q (q (w 0x1c9c6ad879d09b2 0x2c2c1788d430eb2 0x13ec3078d5f05da 0x16644df44fb89ae) (w 0x22ac6b4c1711abf 0x283c13d4d6b850a 0x35966618d649adb 0x355254dc4571535)) (q (w 0x22543c94d558942 0x31ca6b7c603092e 0x42c307879f0aee 0x35c464988aa9ae3) (w 0x4dc39386f30da6 0x29a408f8cbf025e 0x1d026b8c7951aa2 0x6640f04d739926)))) (q (q (q (w 0x7866b887588333 0x4bc35988bf0de5 0x1d026b8c11f027a 0x187c14482951aae) (w 0xa1418582db05be 0x35c438787971aa2 0x19a43ca81e1052b 0x1c9a6abc4fb09b6)) (q (w 0x35d63cf8d5b0406 0x1c9c65f82b50611 0x1e7c101820911de 0x1c3c3cb860f0f2a) (w 0xc2215ac2d50c6e 0x1c9c3ca8cbf1ad6 0x355c15a82d50f36 0x18de27d84db0cd2))) (q (q (w 0x4bc3598d6f0de5 0x300c08f879518f2 0x7fc0fe8c07176e 0xb5415a87a30c6e) (w 0x192c334870f0f2e 0xad66ab84fb09b6 0x7cc18481711155 0x301c39381ab1aa6)) (q (w 0x1e543d18d711806 0xad43ac8d750c1e 0x1e6c26b870f0f2e 0x13ec26d864b0f3a) (w 0x35b215acd5703f6 0x1e6c26b8171047e 0x35cc369463789f6 0x2ede09781370de6))))) (q (q (q (q (w 0xad4266c4cd0f29 0x28741a484d49aaf 0x9444778d67079e 0x32fc4ac86010612) (w 0x1e5c3b7810b0f2a 0x80c393855b0e1e 0xad43cf8d5704a3 0x2eda6abc75905aa)) (q (w 0x29a41468bb7823e 0x22ac184487190e2 0x301c3938cbf0c6e 0x171c2e684dd0c96) (w 0x13ec38787971966 0x33c445545cd8f46 0x18de65f8309050a 0xad430085390c19))) (q (q (w 0x1e8c43885cd0216 0xb546ab860f0f2a 0x94418545cd8eb2 0x183c3ca879f1ae2) (w 0x32740ab8cfa90e3 0x24344554cfb82e2 0x31e418486b3050a 0x21c43d187951ae2)) (q (w 0x148a6abc5cd056a 0x27b42ca83cf02fe 0x15c438787971aa2 0xab42694d6b8ab6) (w 0x1e4a156c5711716 0xab4248849719c2 0x18c40cb854306c6 0x80c10787270d26)))) (q (q (q (w 0x15c42ad8d6b03f6 0x42c3ca879f1ae2 0x1c9a156c5db0c1e 0xab4308454398ce) (w 0xb6c16f82e10da6 0x13ec15a85cd059a 0x14a417442ad9aae 0x37411a82c699c3)) (q (w 0x694670862d1ad7 0x13ec3cd84d70c62 0x1b4c156810b0a86 0x17346ab82cd05c2) (w 0x17d440142ad856a 0x1c9c44182b582e2 0x1e6c26b8b0b05e2 0x1c9a2a1c2ad09f6))) (q (q (w 0x1e6458582f119f6 0x1d6427d879b09ae 0x17362a182ad05da 0x173267dc1c11219) (w 0x33fc5e345cd8b0e 0x220c0b885a30b42 0x2c2c1788d430e4e 0xab42a185cd0f3e)) (q (w 0xab626b84fb0f36 0x1e5465f8d530615 0x15c44d0888289f7 0x146c00e819e8a87) (w 0x29ac2a082db05be 0x156c2b8830b0b2a 0x156c2a1879b14d2 0x1e5465f84fb0f3a))))))) (q (q (q (q (q (q (w 0x76c156870f0f2e 0x32740c88d5e833f 0x6e228dc88302e2 0x29ac2a08289050e) (w 0x1c3c3cb8d510616 0x13342ad8571055a 0x1e5465f84fb0f3a 0x67e0cf874103b6)) (q (w 0x194414d845509a1 0x189c0aa86451aaa 0xf2c0bf82db05be 0x165c6a8830b068e) (w 0x1c3c3cb876f0b2a 0x1e545db810b0bb6 0x17fc20884d082ff 0xa6e0aa8d550ca2))) (q (q (w 0x42c27dc9cb0e4d 0x17362bb8d1e8a87 0x1652313c0e11685 0x150a2cac5e50bf6) (w 0xf3c14d419f833e 0xa2414382df0796 0x35c46a8887113da 0x133408587950eb2)) (q (w 0x156c38787970ede 0x13360368bf28537 0x12943c986270da5 0x8aa2a1c491092e) (w 0xd0c5bf422b92ee 0x12842a18d670efe 0x1dbc26a84d3092e 0x17ee32e879d0f2e)))) (q (q (q (w 0x153416480c90a3d 0x201c41e451f86c6 0xc2c18682cd050a 0x10244da4627847a) (w 0x1e5465f84fa8c8b 0x18c227dca690216 0x21c61858741859a 0x15dc39381ab1ae2)) (q (w 0x25de27d87590f2a 0x1724268840f0b59 0xf2c1e786531ace 0x1e546b882950bf6) (w 0xab43cb876f0216 0x1d640cf84e10f42 0xa563ce897709f6 0x165e2cb85fd09a5))) (q (q (w 0x163c28f867d09fd 0xab43cb876f04a6 0x150c1e783cb077e 0x150c26883c50efe) (w 0xb342cb83c50efe 0x42c3ca8d710616 0x20945c3451f8bb6 0xab418382851156)) (q (w 0x16a428f87a30a32 0x150e3cd819f09ca 0x14642a183050b29 0x13942d4851f0f46) (w 0x22aa2a1c79b033e 0x150c2c7c30d0c4e 0x1e6c27285a90a3e 0x13ec3ac8977052a))))) (q (q (q (q (w 0x5fa0cfc79d033e 0x30fc2b8855b0536 0x125c538417f833e 0x2cdc2a7879306c6) (w 0x10a20cfc7950216 0x29ec379819f0a16 0x69c3ac856f1916 0x202c0fb81f50356)) (q (w 0x15d43cd877f008a 0x7ec2c385730b1a 0x32fc085820f0d26 0x5fc10187270f2a) (w 0x4620cfc79d1a3e 0x202436942958082 0x124424b84a50f26 0xb6c16a81b88537))) (q (q (w 0x156c1288a6b0a82 0x80c156870f0f2e 0x67c2b8817f041a 0x67e2ad860082ff) (w 0xa144558171170d 0xb1c06e86d28373 0x1bca128c2cd05c2 0x32451c80d51772)) (q (w 0x359a214c79308f6 0x88c12844fb8c3a 0xb7c115451f8b5e 0xc2c60185af052e) (w 0x1c3c3cb89931aa2 0x183c2c7422b855a 0x1e7c3ca81e11ae2 0xac4115454382fe)))) (q (q (q (w 0x1e843ca81e11ae2 0x183c3d185431966 0x1e520f0c17f0f3e 0x20d4455422b8536) (w 0x31e43598309050a 0x32fc16a860f0f46 0x1d640bf879f0f2a 0x9f40b58c4e8537)) (q (w 0x26c22a1c09b0502 0x18041f8817b0386 0x125c24e8c030612 0xa6c3d08cb312ae) (w 0xab43878797197e 0x78430787a30f2a 0x5fc3cf875905aa 0xd8c1b884288537))) (q (q (w 0x1dfc27088870456 0x16042c1879d0f36 0x1a4c3ac810b0afa 0x1342115c7270402) (w 0x8ac30644298bbe 0x8ae0f0829b0216 0xfc4113865f180d 0x255c24b849d0b5e)) (q (w 0x1c9c11587a11966 0x1e5c3ac82d50536 0x1e8c3ca82ad0e1e 0x7840bf879f0c1e) (w 0xa142a188aa83c3 0x31e418486370d66 0x1e8c3cc879d0482 0x1e540f08d710c1e)))))) (q (q (q (q (q (w 0xc22113c17f0f3e 0x89c2bc879b0372 0x1e540f08d710c1e 0x31420dcc17f0f3e) (w 0x2b240b982410662 0x1e6c3bf84e11aca 0x15f42c085830f3a 0x89e30787990e4e)) (q (w 0x89c0dc824104a1 0x347c0f0817f0f3e 0x1e4c62e86d28373 0x124424b84a507d2) (w 0xc2421485ad044f 0x7846b8810b055a 0x183c3d18cb30f2a 0x5fc3cf81b90f42))) (q (q (w 0x32cc156851e8457 0x6e43d0860f0f46 0x5fc3cf822b03c2 0x16b4113895682ff) (w 0x8f40718bf28373 0x2c2c6a182ed0eb2 0x7860bf82f10e4e 0x5c4113c0a5173d)) (q (w 0x1d645858d430457 0x5fc178872705da 0x309444682ae84a3 0x167c3078b188537) (w 0x78412884e51ab6 0x350c17687590356 0x5fc17887271616 0x9460528a2e83c3)))) (q (q (q (w 0x1d646b084e302e2 0x1c9c5858d4305da 0x24421f8c17f05e2 0x32cc0dc44298382) (w 0x183c3d183f10f42 0xbb43ac81e1055a 0x25643ce41b982fe 0xfc60dc879f03c2)) (q (w 0x1e4c36980e11751 0xfc42488497094a 0x1d6415681b90f3e 0x7843ce817f05da) (w 0x7bc55041b98f2a 0xab6585817e83c3 0xb8436980d919dd 0x5fc17687591a86))) (q (q (w 0x5fe15681b9059a 0x1ba2068c0d10c25 0xab627081b982da 0xb541f8c2ed0611) (w 0x150e3148b668a3f 0x15522c7c5711259 0x34da2cac56506da 0x4ac4dc45978aca)) (q (w 0x17ee00583248b93 0x258a2fec28d0a3d 0x35540aa462785da 0x19f604986128c6f) (w 0x312a349c4911465 0x12ec57c46b385da 0x1ba62bc879a8977 0x29a2387c2ed1251))))) (q (q (q (q (w 0xbb457b47998406 0x77c135482585aa 0xace17682b29157 0x244616c80cb0e1d) (w 0x319a494cd410f35 0x3454379496385da 0x125c06a8b1e92ef 0x264616a89909343)) (q (w 0x26824d8c2d512ad 0x229e17680d5114e 0x15524d0c1a70aa9 0x316a0e8c1c703a2) (w 0x8403049b987be 0x272e0c88b0880c3 0x9ea51cc2cd1109 0x1b4a13dc25704b6))) (q (q (w 0x5ac4014a71965e 0x2be61ac80be94f7 0x1f5a584c5c70dc5 0xc22585c8531212) (w 0x15ec3c74b19851a 0xa343654b438fc2 0x1e441e388da96cf 0x8b246dc4d1089a)) (q (w 0x125c3d9461b8c36 0x2ea657387b296ff 0x31b25dbc2011325 0x7241754c3f8116) (w 0x1812625c2c70596 0xa1c60486510706 0xc3c18984349813 0x53e0a7861a989f)))) (q (q (q (w 0x112c22483cd0ca5 0xa24105830c8c37 0x1c040eb8c7a98a3 0x350c3064c5b91ca) (w 0x319e24b860298bb 0x1b422b4c5690aa9 0x2e2c3ef4c7b85c2 0x1ff619587fc9917)) (q (w 0x23a265fc0090185 0x22720ebc8ed03ae 0x112c55f4cff8446 0x6a42b443298652) (w 0x354648b86029a6f 0x1a8a6a9c5710f5d 0x236e46d84d1089a 0x355e2bd85710f19))) (q (q (w 0x12943728c8310cd 0xd7c007486791b6 0x1a441e2869e91b7 0x16043c4497992f2) (w 0x1f9a6afc5831907 0x134c26883d3089a 0x359629685129ac3 0x320a6b6c57b13e5)) (q (w 0x7d2641c60d150a 0x35c60d28d6f8426 0x1aaa632cc650dd5 0x1a9a5f8c97317e2) (w 0x35ce2158d150122 0x1aa26bacae70d69 0x5ac0fb4d7785e2 0x31b26bdc2171af3))))))))) (q (q (q (q (q (q (q (q (w 0x16044d64d7d812e 0x35fe24c8c76935b 0x20fa6c0c327177d 0xac0f34d83851a) (w 0x361e3e881629b0b 0x36262c185770f19 0x362e351828d0d15 0x363618583090402)) (q (w 0x1bfa395c2f10e55 0x125c3d74d8f95ea 0x364e24b86949b23 0x1eba6cac2e10dc1) (w 0x1c126cbc6e1019a 0x223a6ccc6eb1632 0x35415bc2b703ba 0x367667986fc9b37))) (q (q (w 0x367e3c080cf0da1 0x366a6d0c16f1005 0x1d0a6cdc60d05aa 0x186a6d1c793012e) (w 0xe0c59e461b8c3e 0x1822ffc5ff0c06 0x77c1374061843a 0x36962268ae6967b)) (q (w 0x369e184883f1b29 0x58a6d4c8f71acd 0x13844874dab84b2 0xf740304dad8ff2) (w 0x36c616681d89b5f 0x33026d9c4cb04a5 0x366a6dac29d0466 0x159c0ec4d9b85e6)))) (q (q (q (w 0x1a120ecc0210352 0x17a26dbc137027e 0x36ee1468db9889a 0x36f617282e31351) (w 0x36fe3c5855b0f19 0x370636882e31a05 0x1e425b3cb670dc9 0x32ba6e1c73f051a)) (q (w 0x302606cc0d051a 0x1b426e2c467010e 0x8a462c4dc7826e 0x1c443b8889898b3) (w 0x125c3d648998f4e 0xb9c0e981009b93 0x71e0e381629b97 0x27b2235c41708d5))) (q (q (w 0x4f435f4dcd878a 0x4bc09e86a69b9f 0x374e3e681629ba3 0x3756358845b0f21) (w 0x1daa6ebc7a902c5 0x73433f4dd988b6 0x37643564ddb97be 0x377625286e49bb3)) (q (w 0x1a9a6efc4a50dc1 0x1a0a6f0c12d0276 0x37866f086870252 0x18126f1c44f0d75) (w 0xdc44434dbf9b7e 0x379e57387aa9bcb 0x27b26f4c23f16ad 0x3545874deb87a6))))) (q (q (q (q (w 0x142c2224ded892e 0x37c656c84429bdf 0x11c26f9c3910959 0xc842384df586ba) (w 0x1e3c1e386a09bef 0x1dac35986e49bf3 0xcd45498df09bf7 0x2a4c56c872c9be3)) (q (w 0x37c2396c4f9066a 0x13cc2864df189f2 0x37fe11d8a249bfb 0x2a44854e018152) (w 0x381619a84429c07 0x1104222834f08e1 0x2ebe5d782c69c0f 0x1aca704c4391485))) (q (q (w 0x1acc3704e0b8446 0x383e06f81029c1b 0x37ea52dc09b14b5 0x2ad42db4dfb8446) (w 0x37ae6f586869c23 0x58a61bc23d186d 0x113c3cf4e138db6 0xf4c3704e158d7e)) (q (w 0x28543ce4e178d0a 0x1ab42278758942b 0x1a9422786d29c33 0x2a7654e876a9c37) (w 0x32da70ec0e51661 0xb8c6b54cb78156 0x35ce1348d729c3f 0x352a569c2ed15a5)))) (q (q (q (w 0x12fc5a644c38986 0x190625a8640969b 0x196a403c06f100d 0xbbc69e465b845e) (w 0x12e625c8a9a9a7b 0x1fea54dc4b51869 0xbbc62847fb85e2 0x76610e81d8986b)) (q (w 0x323a3fec57f0ff9 0x13ac2914c5184b6 0x2cee2768b3a8a47 0x150a58ec2411639) (w 0x12d454b44ed89da 0x2a5e1788bb68a87 0x360a4d6c2fb1359 0xbc41834bb785f6))) (q (q (w 0x264e1778992860f 0x3582263c4c71509 0x12d41f64a85896e 0x323e0ac8cc487db) (w 0x25d2433c4b710cd 0x19946cc4cc58af2 0x12d625a88a69a97 0x3492453c4e10b75)) (q (w 0xbb468b4d2585fa 0x76617281d89a2f 0x31a225fc4bf181d 0xbcc56f4c0f85da) (w 0xbfe17f84c695bf 0x2ba215bc609056d 0xc7412644b7896e 0x131e0e68162849b)))))) (q (q (q (q (q (w 0x1bf2634cd110f05 0x126c3664ced99da 0x245c4ab4d118eb6 0x130a6b0c7c10f7e) (w 0x313c3b743c98792 0x1d64226875c9b07 0x228645086d68eb3 0x1fc43ec857f0f19)) (q (w 0x3666639876a8fe3 0x1f6a710c4690fe1 0x1e72711c7e10af2 0x247c71146e98dd2) (w 0x1ee42bf87829c4b 0x1d942bc87629c4f 0x1b742bc86de9c53 0x1eac2bc87ac9c57))) (q (q (w 0x38be11d8cb69c5b 0x1a32718c8290dad 0x157c0df4e339536 0x157e57387ae837f) (w 0x1212396c72d1be1 0x111c5a844858806 0x37c62bd878896a3 0x38d63b385730ec5)) (q (w 0x38de3de85730f71 0x18b4657844d1a35 0x38ee24888269c73 0x11343de4e3d87d2) (w 0x1daa71fc7e70f3e 0x78c2814e418eb2 0x110c1f483270b66 0x43465041e38882)))) (q (q (q (w 0x20f6054883c8a07 0x390e3f385730fb9 0x319a722c0a91195 0x4f43564e4785aa) (w 0x138c32d8bd29c93 0x8f44f78a2e9c97 0x39360a18b3093df 0x2e7a512c0a91449)) (q (w 0x288e04d890d1446 0x2a22727c145117d 0x1dc1414a898082 0x394e020814a9ca3) (w 0x38bc2db81c115e1 0x395e021811c9cab 0x2f265fc2a1197d 0x5fa72cc07d028e))) (q (q (w 0x396e223844d0882 0xb2a72ec2990ff5 0x39860d58e5f8476 0x183426a858d0619) (w 0x4dc09786c49cc7 0x399e09786f09ccb 0x2f2734c12f0df9 0x39924a6c0c1129a)) (q (w 0x10464f4e6b81ba 0x234c08e85b70f22 0x38bc57880a50382 0xaba64fc2f30e0a) (w 0x1e40b5825d0172 0x101c6f48ab50506 0x32a205cc0a9047e 0x245c67e4ca98282))))) (q (q (q (q (w 0x2946ff4e6d8daa 0x11343d04e6f91e6 0x39ce737860c9ce3 0x16043cd844d1bcd) (w 0x39bc00d8e011ce6 0x199472a8a9e9bcf 0x39546a14e6f85e6 0x39d67178d429ce7)) (q (w 0x2a7c22686e90c19 0x379c7308e6f1cef 0x3896712860c9cf3 0xa1418482cd19dd) (w 0x39be7378e791c06 0x8f416581ab1c95 0x10443c86949c97 0x28140528781023a))) (q (q (w 0xbc433287291caa 0x14743214e5585e6 0x300c24e85e30b5e 0x9a4268853f0b8e) (w 0x13643d387710562 0x26c0f1451d8f56 0x111c22688590f26 0x1eb471684d90a3a)) (q (w 0x39543d88de71cc2 0x2b7a0f1ce6f0f56 0x29435a86f50532 0x2e146ff8a23059a) (w 0x78e73781e31c96 0x1f6a28ec44d153d 0x2b342c087631322 0x5fa29fc1e31a12)))) (q (q (q (w 0x14fc11f8a251b4a 0xc0618085e68a7f 0xbb43b485c718ce 0x147628e817e8c87) (w 0x2f1410a85670b4d 0x21ec454829d0eca 0x1d843b187691bb2 0x5ac3238825064e)) (q (w 0x1dc7288b5702ca 0x111c72d844307f6 0x78c28e80a915ce 0x147242cc6110a7e) (w 0x2e629f88590172 0x178c30081c3113d 0x171c16a8a691806 0x13542688381093a))) (q (q (w 0x5ac0f9451d85da 0xa5c44c453f8432 0x70c22984570942 0x300c4ab83090c02) (w 0x171c16a8a690a3a 0x1eac17687110ee2 0x78c05c875b0f62 0xa1441a86b490b3)) (q (w 0xb54176830918f2 0x78c05c88590eb6 0x7040c182ae8173 0x8ec5788283128a) (w 0x78e1798665014a 0x122411d80711745 0x294c05c8cef059a 0x12444e041e383c6))))))) (q (q (q (q (q (q (w 0x1e744ab84d910b3 0x39143cd87a11966 0x111c05c8cef059a 0x24a243dc1e3089a) (w 0x39cc00d8e01089a 0x78e43d8e6103c6 0x153c2458559130d 0x1134722817e90f7)) (q (w 0xc044ab4899888e 0x136442c83018b8e 0x1d8c3b487650b8e 0x1dc583485985da) (w 0x12441428489113f 0xb5426889298612 0x216642c860d1c52 0x393456183c70d19))) (q (q (w 0x122c36683710eae 0x19941808491094a 0xbce17682f30ed2 0xc063b1857f0ead) (w 0x255a4c3c1470181 0xdc418082d51252 0x21ee2e3860d10f6 0x1c41ff85fb1cb1)) (q (w 0x1b0414283711bf2 0x31e418484890916 0x135455484910dc6 0x1da416a87d109a2) (w 0xbcc2728b7d10f6 0x184405c81e310b2 0x30a0f1c0b91132 0x78a179c34f06a6)))) (q (q (q (w 0x21ca0f1c0b90e6a 0x8fc59185bf0846 0x2e444c8a528bf7 0x1cd66f887d68173) (w 0xeda05cc0b903c5 0x3744d941e39306 0x21660718d428faf 0x39dc3d888971cd9)) (q (w 0x2e242cc2b110b2 0x27ec42c487b8fae 0x1d443d84470172 0x190c3ad48598172) (w 0x216473b864385da 0x1ec428e875a90f7 0x14763b887110f56 0x389443d828516ad))) (q (q (w 0x2e432180730a3a 0x1d472d451d90b2 0x2e428e885980da 0x21ee0728d428a3b) (w 0x38ac494c5c71829 0x37c3068e231c52 0x2e428e80e910f6 0x11141da81f48a3b)) (q (w 0x1b403a859f0aae 0x264670081ab10fa 0x1e4c06e8a710f41 0x14744c887d7089a) (w 0x2e407480b909ca 0x1d6c16a8ba28f27 0x190c039806d15ce 0x2e442c87930172))))) (q (q (q (q (w 0x1b4471d86028c87 0x1b74366857f05aa 0x2aa458447d7926e 0x1d406f860d0fae) (w 0x1e4c321889910f6 0x1e2a28ec0b90a3a 0x190e39a85790afe 0x1cd637e85790dfd)) (q (w 0x170a179c2f30675 0x169a3c9c07300ea 0x171442547d7877e 0x1d42df827d1cb6) (w 0x2e428e807300da 0x4fc09e86828173 0x216608f8b308a3b 0x1c0c376894b1c8d))) (q (q (w 0x3504734487b8dea 0x264608f8a289133 0x23cc00d88990171 0x387244cc0b91322) (w 0x29242564991823e 0x4bc44987029367 0x398411d807907d2 0x374403e809b1cd2)) (q (w 0x4bc43d48939cca 0x2e444c88591126 0xe4429985a690f7 0x75408084ad0636) (w 0xa7469f82e70042 0xa0c13e840102d6 0x21ec725823f00f2 0x399410d809b00fa)))) (q (q (q (w 0x47c42c8dd110c6 0xb9e30888990172 0x35c08d80411b6d 0xcea43dc11f00da) (w 0x1145cb48938016 0x23a40228dae9383 0xa7409789a90c1a 0x1b4141827d02d6)) (q (w 0x218c7328d4300e6 0x47c173887b1ba2 0xb9e30888990172 0x317243dc12f0df5) (w 0x27ee05c82e71322 0x23a41b8804511b1 0x21ec09789fb0e6a 0x2264173899110c6))) (q (q (w 0x264473280df0172 0x31b205cc0b905ce 0xb9e045809f0b6e 0x1f7439c858117dd) (w 0x327c30647358172 0x1f742bf8d990afe 0x1cd450287910172 0x317439ac8590172)) (q (w 0x2e43ee87390b02 0x226616a84b490b3 0x1a043f149918ed6 0x27ee55587908d03) (w 0x1a02511c0a91255 0x37b438246819cc2 0x1e8c1f786810ed6 0x216439a8d430fba)))))) (q (q (q (q (q (w 0x1a0605c87b30fd2 0x111422181ef13e1 0x22a416683270586 0x1f8c142816515be) (w 0x8ec7308e03173e 0x34a2512c0a90faa 0xb54514c309164a 0x2a4512876b01aa)) (q (w 0x4bc6a187dd0d02 0x1fa442c87350e0a 0x1f744fd80b90f66 0x1a0605c87351a86) (w 0x1ecc3408e4b1321 0x216405c87350e0a 0xdc44a88a4e8d03 0x216611e885a8e6b))) (q (q (w 0x27224a8c1270d61 0x26460fb81f90312 0x27ee11f84070b85 0x20b2512c38f13c1) (w 0x37f456c482d8152 0x29c60548b2694a7 0x256a54fc36f13c1 0x22c68b495b8452)) (q (w 0x2b360468d169557 0x170a4bbcd7312ed 0x101c4814ad9957a 0x1a0a583c4e31492) (w 0x2845444b258266 0x4c409c8684964f 0x2f165f88922972f 0x1a9260ac0a715d9)))) (q (q (q (w 0x102442b4b25964a 0x247648e87ea98bb 0x2c9264fc0911a2d 0x4c43664b25972e) (w 0x15d43ef4b978d5a 0x264c3b54cb39aae 0x310e62187ac9a7f 0x350609581210d09)) (q (w 0x35ce37a8d8f0de1 0xfa457dc10b15f5 0x36661268df29b1f 0x1eec68786750ded) (w 0x1adc09286f69a1f 0xa3443f41259bc2 0x378673387829b5f 0x36fa6f3c12f0f75))) (q (q (w 0x265c3dd4ded85aa 0x343c3d249978f7a 0x37c608584d29a1f 0x1bd2689cd130e01) (w 0x379c37f4df3825e 0xf1c09f8df09bcf 0x29560858a549bfb 0x1af2639c10b18e5)) (q (w 0x42c5744e25827a 0x38ee08584d095d3 0x24fa689cd130f5d 0x392e08f8e490142) (w 0x120a72ac12f1715 0xc7425644838522 0x42c5a94e678636 0x1adc09c869696a7))))) (q (q (q (q (w 0x15ec3c0451d8a3a 0x22643c14e6d8f5a 0x15ec44c87ba9cdf 0x2b7a737c1d71cde) (w 0x177e08584d10bbe 0x26ca739cdf30f49 0x26ce59584e1072e 0x39bc4d98d8f1561)) (q (w 0x399c2488c7303ae 0xb542ef4b2b982a 0x1e9437a8df30f66 0x3054248860f1656) (w 0x1e0c25f87ba9b1f 0x355c659878a897f 0x39de5a9869c8f17 0x39e60b084f117a5))) (q (q (w 0xa3e147816704dd 0x103c1e083c307e5 0x344e4ac8d12881f 0x344c3ef8e550dfd) (w 0xb5460a8d0f1bda 0x343e6c784911366 0x37cc46080a11921 0x399c68784911be2)) (q (w 0x1ebc3c087a5078a 0x39ba460cd8f1656 0x26cc2578c730826 0x2304733841d08e2) (w 0x1bd46f985de9657 0x1ecc3d282d50826 0x12bc24884711656 0x2cae460841d1cce)))) (q (q (q (w 0x324671d89591b9d 0x265c6488b050fbd 0x11943078ded05aa 0x111c24889b31656) (w 0x11c24cbc10b1182 0x23a2582c41d0826 0x2c146398e271132 0x104c6f984d0960b)) (q (w 0x12442388b050f4a 0x107473384af088e 0x2c1608589971182 0x42c3c18ad50d61) (w 0x2cae7138c7295ab 0x38ec3078b391b9d 0x119422382ed0922 0x111c2328ad51656))) (q (q (w 0x23044cb8b050922 0x11e608584789183 0x1bda4cbce250f75 0x2b5673286d70242) (w 0x2c163c1857b0f75 0x2cae03e809d017d 0x1c021f8c2d307e1 0x1b52648c6f1078a)) (q (w 0x2bd43e44d0f826e 0x30bc68f4d138f0e 0x30061788c009b1f 0x11c26f6cb530eb9) (w 0x3054733841d0c1e 0x2992712c4af0282 0x1d5c3b286ed0af6 0x8de11b89c89cab)))))))) (q (q (q (q (q (q (q (w 0x23045c28d431ca9 0x389425780f301f2 0x27245c2875a9393 0x12bc07980f91182) (w 0x6c6a38d1e81e7 0x1a32479c8f30216 0xca4e4cb531946 0x35b437640338216)) (q (w 0x1d943ae84911392 0x1bb4593868c9393 0x2724724812f027e 0x230407987570eba) (w 0x35b645d8d1e9393 0x8de1648237058d 0x37411b82e51b81 0x169a075c0eb0a52))) (q (q (w 0xb942b68d030432 0x3ac06e8b8505c6 0x3ae68984af1b32 0x2c14075857b1ced) (w 0x235424888bb1ada 0xa0a075c0f31392 0x8f40b8856d8152 0x16fa075c9c901d6)) (q (w 0x344e5e682bb080e 0x32bc6de85df1a35 0xb3424886631a26 0x3745c282e505c6) (w 0x2354075821b0c1e 0x3ae25780f31392 0x344c0b1887b1a35 0xb8c172860f0cc6)))) (q (q (q (w 0x218c10d80dd170a 0x3cc4e488d501d6 0x2c4c3d640eb895e 0x23546a1810b0f02) (w 0x3cc46080eb0eb6 0x1d5c57a876481d7 0x3ce46080eb10ca 0x3642efc2411249)) (q (w 0x27260fd88f490f7 0x11dc1d4840f09a1 0x21ec479440f8216 0x3ce25780eb01e6) (w 0x15ec268c10b17dd 0x3cc3c087290f5a 0x392c37640eb81d6 0x2e12079c75d025e))) (q (q (w 0x21ee06c88d501f2 0x11da075c0eb160d 0x183c07544778216 0x23ce06c893081d7) (w 0x27b2583c0eb0c21 0x29ac26e866911de 0xd944ac83c505b6 0x1d943af87670eba)) (q (w 0x137627c87090eae 0x13745e782cd1b7d 0x1ef24acc4910b52 0x103a535c7bb1622) (w 0x1a7c10b81f70056 0x2e2c3e587010066 0x322a019c5a90856 0x31a019c03306ca))))) (q (q (q (q (w 0x218c6e882a70012 0x3e46658a6b0066 0x2f3c28580fb05ca 0x135c2488bb1087a) (w 0x101c3c58959182a 0xce24885a909ba 0xcc2f682410b7d 0x12442d484dd080e)) (q (w 0x3ee0b68d648067 0x2f3c17281b902c5 0x29245ca84ad0646 0x16a424884dd0066) (w 0x12bc58380eb1182 0xd961428c748067 0x1d7468482031b99 0x42c3ab87650ece))) (q (q (w 0x177a26ecbcf081f 0xcc20784dd01ea 0xce07584af1182 0x1d6c5e782cd1885) (w 0x12bc46084910066 0x214457a403381d6 0x138c3ab876513f6 0x22ec5328d72881f)) (q (w 0x2304207878b10f6 0x103e25780eb0066 0xcc20784e313f5 0x27ec1558b38881f) (w 0x3ac3d787810f4a 0xce01984e3081e 0x26cc18088510c19 0x3ae08588c10066)))) (q (q (q (w 0x3ac05cc10b0171 0x1dac01989b30eba 0x1d04184440f9182 0x2f3c07a8b6a89bb) (w 0x3d601981ab095e 0x18361cb838d119d 0x1d0620c841d1561 0x320a07ac0f5081d)) (q (w 0x205c00d887b8216 0xcc4d980f51177 0x26cc70049598216 0x103c07a89590066) (w 0x1f640b4874e81eb 0x183408588ba881f 0x26cc3a084ad01d6 0x1d9a075ce670066))) (q (q (w 0x1d5c3ae80f31716 0x183c25788c10922 0x33e441e40f381ea 0xe342a780f31a6e) (w 0x3d43a084ad072e 0x3ac01989b31cce 0x3ae0968b528067 0x3ce36281330d0d)) (q (w 0x1ef207acdc70f05 0x1c12306c6e1026e 0x1baa3a0c7c1025e 0x47241ec745025e) (w 0x1bc245dc1171ca6 0x350407948c191ea 0x6ce0d9879081e7 0x25663c8857b0fc5)))))) (q (q (q (q (q (w 0x11ec085839f09a5 0x42c21744d38216 0x135608584d4885f 0x133a23dc10b08f5) (w 0x42c21944cf8216 0x10d608584348867 0x11f2218c10b0861 0x42c1d4447d8216)) (q (w 0xeae08583aa8753 0xe921d3c10b074d 0x42c1d643a58216 0x26ce0858a44875b) (w 0x2dca4fdc10b16b1 0x42c5204a458216 0x29960858b889483 0x1a00dc10b0035))) (q (q (w 0x42c58040078216 0x2ac60858adc94d7 0x258a56ec10b1a11 0x42c58f49638216) (w 0x2c1e0858c4e9603 0x366a588c10b1625 0x42c46f4b138216 0x2aa60858aa891bf)) (q (w 0x398a58fc10b1b05 0x42c5f24b398216 0x42e085868096b3 0x1a0668a89770dd5) (w 0x10c24bbc49b14a9 0x174c0b14b7387d2 0x2745764b899766 0x1cfc44e86f095db)))) (q (q (q (w 0xd8c1d44be58efe 0x2fbe06684788753 0x2b1c0f94c4387de 0x313e1f78434958f) (w 0xdac44d4c838656 0x33e65c986549917 0x37c2684c60f0fc9 0x11643294d138922)) (q (w 0x147c3b44d1588aa 0xa146b4801a9a6f 0x139a600cc010612 0x84c0f98bc7034e) (w 0x4e609c87fa9a83 0x24126b2c23116ad 0xd8c23b49058152 0x21760a3885c9b07))) (q (q (w 0x9f422082590835 0x106e1df8df084b3 0x33922ccc1710b31 0x4fc1864ce58476) (w 0x366e1df84d49b33 0x29fa6dfc60f0fd1 0x125c3d84dc1880a 0x14a415081949b8f)) (q (w 0xa143fd419582de 0x3640a181169b9b 0x392e70287a09c4b 0xa0212cc2590bf1) (w 0x110c12c83510a62 0x32a212cc465054a 0xefc267435181ae 0x4dc49f86e2899f))))) (q (q (q (q (w 0x26408f812f0e06 0x4bc09e87030d82 0x394e17685cc8a63 0x19272ac7f5018d) (w 0x347a731c0bf0fea 0x15d468f4e678b06 0x1efa73bc78f1cdf 0xa746c345318a62)) (q (w 0x461ae80109cf7 0x348a73ecae70f61 0x15dc2684e7f807a 0xd541a78a4e9d03) (w 0x15dc6a28d1e86ab 0x3a0e2238d9a9a8b 0xef2742c23b124d 0x1c453e46778cee))) (q (q (w 0x126c5804e8781d2 0x3a2e0d58e849d13 0x3082672c2e519c9 0xc9c21a4e8d8356) (w 0x3a460b78b9e9d1f 0x39c67781c91cbd 0x3a56151827c9d27 0x327274bc1710a29)) (q (w 0x3a662878ae50b46 0x206274dc0e31289 0x227274ec5510ace 0x126c46f4e9f8452) (w 0x31be63781629d43 0x313a751c3bf1699 0x3244694c4f812e 0x3a9e169870e9d4b)))) (q (q (q (w 0x11f2754cbf11a2d 0x8044d64eab81aa 0x1d744cc86d68403 0x1d1469e86b69d5b) (w 0x33c1b1847a9d5f 0x3ace2bc87ba9d63 0x12c240bc8170035 0x2a2a75ac54f0716)) (q (w 0x6ac26e4eb7824e 0x3aee090830c9d73 0x2752434c8690619 0x2cd40d049d58522) (w 0x13843f841a186ce 0x69c6b743678f16 0x35be6a18d1e966b 0x19275ec4911c75))) (q (q (w 0x13521efc02307be 0x16462f4830d0b22 0x2ec275fc07d0201 0xf4c6f84ec180ea) (w 0xeec1b58c109d87 0x1862608c8330772 0x15c468f42498492 0x2cfe0be8b3e8c33)) (q (w 0xeea762c57d1a3d 0x14ec23d4ec78086 0x38c0254ec98c0a 0xb8c0b14ecb83ea) (w 0x112c3294ecd85ca 0x1bc5f946538892 0x3b4616a8d049d9f 0x18fa769c57f1a3d))))))) (q (q (q (q (q (q (w 0x2d8a76ac3cd07a2 0x3b5e1dc83bb069e 0x2662430c8610fbd 0x26660848d430242) (w 0x9f276ccb0b1a3d 0x1f346668dd304b6 0x2d3c13e4edb82d6 0x38c3808d430242)) (q (w 0x3b6c17286e1057a 0x1e3461487ae857b 0x234c3cf802b1d26 0x3b646a18e2f023a) (w 0x28c427285510fbe 0x3b6c0ea81c9057a 0x33bc15ec1710fb2 0x6941628073169f))) (q (q (w 0x334449a4c29857a 0x97c14f8c490fce 0x1ebc24d890b0dc2 0x5ac6148dd301d2) (w 0x2d3c06e86e1057a 0x30940e78dd2857b 0x2e7a485c25b03e6 0xa846e942bd857a)) (q (w 0x29415e4b4f853a 0x3a4e4b688069853 0x1c040938d43050a 0x2d3c15e86bf1852) (w 0x3b6e1668d3a9853 0x30a40d2890b0589 0x9d615e827704ea 0x5c403884e314ad)))) (q (q (q (w 0x2c2a485c1ab170e 0xaf413a8d1f0b32 0x166674582bc84eb 0x2942cc8d4304e9) (w 0x15cc6394275857a 0x166624d86de857b 0x2efc2198da30de9 0x3a2e146876a9853)) (q (w 0x1d9a76ec1210dc9 0x234276fc7af01aa 0x13b2468cd43014a 0x234468f4387870e) (w 0x6c5f987ba91a3 0x255a770c5810af2 0x227437b4ee3965a 0x3b9e10c8bcc9dcb))) (q (q (w 0x10d2774c44d1c75 0x2d0c68f4eeb812e 0x3bbe17e86649ddb 0x1fda437c14710dd) (w 0x60441d4ef186e2 0x21f2779c1ab03ea 0x85c0228bcd09ca 0x18c277acef30356)) (q (w 0xa2c4d74a399472 0x3041ae89f49def 0x260c027435d817a 0x37407f404f9372) (w 0xa8414e8dd693eb 0x3bee08f811a9df3 0x3bf614e822f04f9 0x259e2458967091d))))) (q (q (q (q (w 0x7cc77fc21502c5 0x347a117c22f0a7e 0x49c37b4f018ff2 0x1ee2781cdd10d6e) (w 0x251c21848fd91fa 0x2f82782ce3b128f 0x23ac2184be18716 0xbc45ec48eb9da6)) (q (w 0x1ef25eccd770e56 0x36541854d779c2a 0x317e62f86f69e0f 0x25e64bc8cad0f79) (w 0x1342656c5770f79 0x2f6471d4f099a8e 0x3c2e0d5855097b3 0x347a786c3ed0f5d))) (q (q (w 0x38cc3ad4f0f8c86 0xb9461b4e338ece 0x3c4e30787529e23 0x227c4398e951711) (w 0x295c57784f700e2 0x58a78ac23d151a 0x1d7278bc183128a 0x386471d4f1995ce)) (q (w 0x3c7630787669e37 0x347a78fc171178d 0x222a777c1091dde 0x1c8209ac047026a) (w 0x3c8633282ed01c6 0x2e2791c0a50e3d 0x1cac74a87391d22 0x314416581c902c6)))) (q (q (q (w 0x1c847918cef0476 0x3c8438f872f05da 0x1c8617882ef0cca 0x1ce61778bfb0cc9) (w 0x1992790c0e311a5 0x234a791c739014a 0x7046584f2581ae 0x11c08d8f250296)) (q (w 0x1c8433287391e46 0x182c65b8e189e47 0x308c366875b00e6 0x47c1768aa101ca) (w 0x2a2402388d30236 0x294023811b0286 0x1ce439086651e46 0xbb407187568c17))) (q (q (w 0x199408e860b0cca 0x1d5c5378720996f 0x8ec141860b05da 0x182c3ab8cb701c6) (w 0x29439c866505da 0x350a305c6650e72 0x347c305c60b0212 0xef41c583ba8e43)) (q (w 0x1ce62b08d288717 0x34a457d85ab18cd 0xeea537c49701aa 0x3a432d4afb808a) (w 0x296a32dc23d17a6 0x32de0748bad04b6 0x32dc66582a1191d 0x13845188bad0392)))))) (q (q (q (q (q (w 0x1e443c180b901d2 0x1b4232dc60f0cb6 0xa845358ccb1e22 0x27c6f08e3a991f) (w 0x2f4c647827d196f 0x1e443bf844d047a 0x32dc77e4f118f06 0x196c3c084971e22)) (q (w 0x1e443c1877f089a 0xb3463c465b8c1e 0x32de53586d1186e 0x1dfc226865b0d62) (w 0x182c30787910f06 0x182c22d8cb68cb7 0x323c2858baa996f 0x33040518bd30506))) (q (q (w 0x2e465b86b11b6a 0x8f43c187910cb6 0x39ac184465b8c1e 0x22e473082cd01c6) (w 0xa844f784e31996 0x26c1428d2b053a 0x24d43724bab906a 0x2c7406e85c51bba)) (q (w 0x34ac45684e1124a 0x323e11e88350136 0x5fc2db844d1756 0x32de3078447156a) (w 0x97c15785e7191d 0x35240b782850b8a 0x1b403a828304fa 0x37441844c8f847a)))) (q (q (q (w 0x28145c3809b050a 0xb3411e8171115a 0x138478a4db5975a 0x8f46da89251e23) (w 0x36d65188bad0392 0x36d2538c33514e1 0x323e65b860f191e 0x323c05c8bab0d85)) (q (w 0x28cc6a44bab8c1e 0xb340748075122e 0x58c45c8bf305ca 0x27bc77e84e30306) (w 0x39e44c0828304fa 0x1adc04d860f047a 0x245c49a4cb79756 0x37407485c50dae))) (q (q (w 0x26042708925163a 0x1adc65b809b115a 0x24d6307823d1756 0x5bc508825f1a35) (w 0xa0c13e89ef1a92 0x2eae11e806d00ea 0x1ee44f7858111a1 0x2eb42ef81c91e22)) (q (w 0x27be00d8bab1462 0x2944038edb0ded 0x1f0414c823d115a 0x1b477088d09757) (w 0x138c0d5829a91a3 0x1ee4468898104fa 0x2b411e89ef1756 0xa0a14dc9350c1e))))) (q (q (q (w 0x8f415c8a271e2e 0x23465d68a310392 0x198c63386450f65 0x323c14d49818b8a) (w 0x2606166898093df 0x23466a4807511a1 0x260461b8a6b0dc9 0x26042238e109303)) (q (w 0x2e411e8e7911a2 0x24d4056829b13de 0x113426a429b8c1e 0x196a4c0c17f126b) (w 0x6a14dc60b0536 0x1404695465b98ea 0x1fc43c687910a32 0x2342280c7890536))) (q (q (w 0x5943c385010bde 0x35242708a2c8a03 0x9dc11e88ad151a 0x1b4475d86f08f13) (w 0x80c2ef80dd01c6 0x182c11e88ad0036 0x235a4f7c29b0f1a 0x27bc0d48d2d03aa)) (w 0x14043c4825f02c6 0x1e1c14282770306 0xa03 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722104838),(3,98531217830747915955060808),(8,119308287148169),(13,11677450286),(25,1094496220117393614),(39,72846193301957050977468559),(48,72845455256526777952116878),(64,7859258829188887683222),(92,1117019163706990689),(104,117570471193471488694116358),(117,436899746691670033),(119,9135411188751258165245873797788206449078548275226),(121,86871888756769),(122,113260167282721),(125,1121523314097250473),(133,9150621008333282426977),(134,118209916428351),(135,7600842272125008134288),(136,32439284441130),(137,5866758253904959512718),(146,86871620321313),(154,113811198836895),(156,30789479899153),(167,34456821090472030252384262),(170,14905419600110310195234),(185,1040455772025569454),(186,119857237205085),(191,1753174),(202,72846303851798961763590289),(204,33247747701406211737231398),(207,63779258589244),(208,262466865186225998015146319882),(209,10994736881380184383498),(217,1117025762320228430),(220,1121523315976298665),(223,10597147012494286574803678717766713693091251159074),(224,12416393279),(226,279256165400182801),(227,1026919682966642856),(232,129206173704365),(235,1094487969752801310),(236,8892389092256384262289),(240,6899870507521614798998),(241,8892357580805170086086),(242,1080993118353195178),(256,463901001343180814),(258,1035927976296177703),(275,102816619479199),(277,1040434330542137503),(278,1378164162030895155),(279,596756014607177867081553363110),(283,73450656103665879947215002),(292,282280554353321082217820389410),(294,117112015798416),(295,119309226336310),(296,1094477526070509727),(297,2434171435411844410366175868420162),(300,616567288431679163469495738518),(306,98414009008210),(307,936862535235526815),(309,517946396499173414),(314,1080966727188471920),(317,103916131229862),(327,4464575970687882436630),(330,788217906391629969),(333,1094507213153034318),(341,119858981978175),(342,9187573052624927580329),(345,32989308665898),(346,1121524415823536303),(347,4095447432779910086682),(348,16376553623),(350,7584145467),(363,1080983764853260320),(371,614082943769122485350106357847),(372,1044962122311000233),(377,69521130730622216419066004),(378,396364601467789343),(379,770176016601333834),(380,50031738896415),(383,5301985311),(384,1035941176476033082),(387,32989107322927),(396,14794739153262386675778),(404,436896997912944662),(406,136903627759817),(415,12214255646),(424,100615985537177),(426,1058466323519627465),(430,564567458592767445992035500180),(434,101712409255968),(435,1094506666081763439),(436,12175328519691929477130),(443,70730646931632093518160014),(445,8043600137797717377053),(450,87971601817753),(451,277331515939638287204440408098),(453,113813212414094),(460,119861063303371),(466,495439944778072134),(467,360331405865566222),(468,914291202865094670),(469,495439944778039310),(470,495439394686681102),(484,4169428079254035374094),(495,72845344589573134576918664),(502,4243188036150737166358),(504,32439351377949),(505,34458075595187426402336840),(506,1522279352254496851),(507,6752256010986929799250),(519,8855473083357954695207),(521,10671595673),(525,114905475416096),(531,1058466322915647630),(532,824256599015235647),(534,10469769277),(535,48384350765126),(536,48384350765078),(537,48384350666774),(538,47834259308566),(543,8412683686993852940441),(552,4464630029828476837910),(564,1080993118353580239),(565,1117012018962522312),(566,119311374590104),(567,118209178165311),(571,50583642456138),(572,50583642456090),(573,50583642390554),(574,50033282596890),(576,1085481323207401670),(577,571996609764109536384212213782),(578,1094495670428688586),(579,121510465020054),(582,990912328840593562),(599,14832844956),(600,8707921672962785788108),(602,8965554519018503102495),(603,977334451628072992),(604,544988886527975456),(605,436899197002973215),(606,517964540790104138),(607,8634004020802041372698),(608,50033282244637),(609,463918595744325646),(610,396364600662286361),(611,1067478468093370536),(612,8523413693780991590574),(614,1058448728716075159),(615,114905475416152),(616,901167),(617,33551270577037458050121754),(618,53332220182560),(621,194620672491619),(622,842266592967852064),(623,194621209395299),(625,15705358563),(626,16242229475),(627,16242262243),(630,277331515939561726010775109666),(637,247617327739620402906624245766),(640,73449844442421938124808270),(641,968374535937318975),(653,9150666051479267631279),(654,10201727009),(655,3959881760),(656,13282160193960348811304),(657,297137347494716228791800496162),(661,7969714099905612644415),(664,16241279009),(665,1117020816129196200),(666,1117024664621220008),(671,1085468127255675049),(673,436899197539835933),(681,8670987641972487217325),(687,8855419001678512980000),(688,8855274911783164182555),(689,13429734148749316948012),(692,1058458625931321514),(693,8892375592454766067885),(694,118209782366374),(695,131957301805228),(706,118478862892864009660907566),(711,62129588420650),(712,36574175444400737421295648),(713,1053944579802652841),(714,1085496716705767594),(715,1085496717511073962),(716,1053928081825964123),(719,129207784317098),(722,120410952958111),(731,136353804386393),(740,62126366646289),(741,7785381947),(742,7583809583),(743,13724918087124272185396),(747,134706416484532),(748,136355885252788),(750,4464630037525796954194),(751,1094503364862263450),(760,1040455772025569327),(765,9150679556779517862047),(766,66524413354016),(767,2353036844632617677339224235900994),(771,1085496717980573866),(773,639039),(774,131951865233441),(777,1751936541212622854),(778,1035945575932575886),(779,14315123789751604543522),(780,7584178238),(781,136129065463174158265326177157794008154129),(782,1842008533760032774),(783,15089887040847405711394),(787,6494042121949904592922),(788,14647165183078376472610),(789,14499591248083033849922),(790,963869287847886934),(791,119687788712478638835613742),(792,12617998506),(793,11031603344631304355874),(794,2150183021712667094620374800023562),(795,2028481148842970340620963707944994),(796,2271877479334687806636249575604240),(798,3186995),(799,14315123807345938333762),(800,436899197137412125),(801,128658297176175),(802,133605428519099),(803,136355079839911),(804,1058459725644046478),(805,3187043),(806,436896998114123801),(807,3187015),(808,14942313105852063088706),(809,123314123386405015691821122),(810,127008090284239),(811,262473514573395310948597170186),(812,720663362091008142),(813,783688461730644000),(815,3187027),(816,3318099),(817,136355885326525),(818,10603716638),(819,508960089509019662),(821,128107668250680),(824,9187564043226314367183),(826,414381198463688735),(827,1053962173465280654),(828,396364600662482975),(830,117570471175457090184601610),(831,1094504467595583690),(832,963870386419859479),(836,8412701696994047139994),(841,16443482172),(857,32438948716573),(884,1053968771004096598),(903,517946946456313882),(912,901198),(914,1094493471136932041),(917,11677728831),(918,9150666051479267893455),(921,62569216715274728079884319),(922,71032804604059206840533146),(924,594267439737468362618969743410),(928,136350046027809),(940,963872582959571002),(965,131957100494959),(969,16309305499),(972,62126366777376),(1003,1085497268139065425),(1013,1094495120471548102),(1014,131953073455153),(1015,508960089509019718),(1016,131956832059503),(1017,1035906536960811024),(1018,125359158403281),(1019,113813011112078),(1020,131956831797359),(1021,30789479956497),(1022,3800470679781707800623),(1023,508960090314227759),(1024,1117019161626460249),(1025,12349530278),(1026,1117024659184681049),(1027,12617998487),(1028,133605428519069),(1029,1058459725644292241),(1030,66528238960695),(1031,837722313356206107),(1032,1094503917638443206),(1033,1026940026482163865),(1034,544999334170386520),(1035,12215238702),(1036,8855495625550381531290),(1037,66528238829623),(1038,436897547735531551),(1039,53332220182559),(1040,8855148803293056737310),(1041,66524144877606),(1042,12415623200),(1043,1058466873409683663),(1044,9150287705671201398812),(1045,100616455323807),(1046,1035948325248549047),(1047,8412692695292820635790),(1048,8670987648019868508330),(1049,1026937277300465809),(1050,133603012305049),(1051,8966158066798841749654),(1052,1094498968963571890),(1053,1058448728514674830),(1054,100066161770529),(1055,508940846511808544),(1056,8855419025868775497821),(1057,1080949679992578107),(1058,10738720910),(1059,544999333096513592),(1060,133603280773279),(1061,101712946692184),(1062,8634058125027579388063),(1063,128101225758808),(1064,12483739711),(1065,131956831281259),(1066,986391134678106271),(1067,120960977617055),(1068,8966158060200966676649),(1069,1040440377856114857),(1070,7969822188495894134929),(1071,279256165937053721),(1072,72544182757539843632652302),(1073,10604380193),(1074,12483674175),(1075,74961001577306090384318496),(1076,299615645720150700367337095200),(1077,7896134288640320413774),(1078,968374535870169230),(1079,65289410557456870878118033),(1080,842266592967786528),(1081,136355885252793),(1082,4169459590705384341542),(1083,8412710711340798976150),(1084,3579064710501799034897),(1085,126457662128175),(1086,8670987648019868377263),(1087,53330273828895),(1088,7490080713748104462364),(1089,1044962122311065775),(1090,32988570320927),(1091,1058470170803519662),(1092,113808983597127),(1093,932341340871843994),(1094,102816753819818),(1095,32989308649504),(1096,436899746758787103),(1097,8486466153638326837385),(1098,120407261962393),(1099,86322065391674),(1100,1094428041872367647),(1101,1040449725382910154),(1102,391843957598208031),(1103,14161477815),(1104,5755929149780653727803),(1105,120410684514446),(1106,8523413689382676512911),(1107,1099011915513651410),(1108,517972787932479526),(1109,34760712756848120325087279),(1110,1040432131183337622),(1111,1117010367546597430),(1112,136351656443961),(1113,932341891634380959),(1114,1080977170870689822),(1115,13282155690358707970088),(1116,103366643802285),(1117,6457076583911337951382),(1118,87971601793177),(1119,102815075917977),(1120,7600770169994171777056),(1121,133606032556210),(1122,16309330098),(1123,986391133402873998),(1124,3579082724900308516881),(1125,120411020517526),(1126,810743601982406719),(1127,1062978718233223343),(1128,1099011915043528887),(1129,932341340804694166),(1130,118210050654367),(1131,1094504467595583658),(1132,8412701699742960402574),(1133,128104380104841),(1134,1094503917571162290),(1135,517964540790104090),(1136,1085494517078286505),(1137,7674777888649368551568),(1138,1080992564033478686),(1139,1040432130981970062),(1140,1035941174596984862),(1141,599232500291928674967352754198),(1142,1053955573106466846),(1143,15089945614031377539106),(1144,128653330300989),(1145,968376734893449369),(1146,30789547065375),(1147,1842027227269890082),(1148,103915862720668),(1149,8412710711340798935190),(1150,1053968764360220768),(1151,103915862761628),(1152,279253416822382614),(1153,1117026313418997970),(1154,118761685950647),(1155,14430150809),(1156,131957099716711),(1157,73449143452635238231269527),(1158,102816686727321),(1159,131957100232815),(1160,517946396431867933),(1161,128650310320175),(1162,128654538301536),(1163,14631010397),(1164,8892371093803075444872),(1165,129206173802669),(1166,601708682971479263127449272524),(1167,66528171720760),(1168,4464503913093844484121),(1169,34088618819613),(1170,1053945129088696474),(1171,102816283967639),(1172,544998783340470301),(1173,8966144560948835467414),(1174,508967238213845034),(1175,716158662750707862),(1176,968361341596418201),(1177,995399433578709153),(1178,544988887064903712),(1179,7785422877),(1180,116006262300770),(1181,544999333096251417),(1182,1094498968695120082),(1183,87971601817750),(1184,127008023109787),(1185,130307833036972),(1186,102816753819802),(1187,8080367509760595648534),(1188,6862832853051513225232),(1189,1116979576859156510),(1190,55616786528941771532173456),(1191,1117021357562339383),(1192,927825091356794911),(1193,828762947891413043),(1194,56826413414915290053197854),(1195,66528171753532),(1196,1117021364273741935),(1197,544998782333837367),(1198,7248511035),(1199,279253416017076246),(1200,4058765635257266298927),(1201,7181131823),(1202,1053944579131490446),(1203,986400482137440410),(1204,97310940299296),(1205,806178421918326806),(1206,103908010033184),(1207,6899884008967600799776),(1208,103366643630231),(1209,136349642858551),(1210,4243246591742992531498),(1211,50032745603101),(1212,131955220938833),(1213,990912328639144095),(1214,846779544954421390),(1215,544999332492271641),(1216,963836847220981792),(1217,1085492868750647503),(1218,33249260347934903093248014),(1219,65288783368158364753363089),(1220,1062978719844098255),(1221,63778922962973),(1222,1040455773166624934),(1223,8928935766943175507998),(1224,68915671633582329186009230),(1225,66524144861216),(1226,102816216899757),(1227,128653061865505),(1228,32439351369757),(1229,1058448728581857422),(1230,118208238706845),(1231,8523422700980246069390),(1232,1062978718233125037),(1233,517967838720778295),(1234,120410617757855),(1235,120410953302203),(1236,810742502202261534),(1237,1053962723153674399),(1238,463901001410535438),(1239,252231819058208793),(1240,66528171753531),(1241,508960090112655377),(1242,120960977617083),(1243,69823878784448976383066262),(1244,1085492868750647441),(1245,103915594293390),(1246,96218677321870),(1247,1040432681274695830),(1248,1085481321395208337),(1249,522480784801194034),(1250,69823878640316744065187990),(1251,508936997617008665),(1252,97310537416735),(1253,1040455771153162409),(1254,134698295296056),(1255,53332421574685),(1256,1116980129165148250),(1257,1058466323049865370),(1258,1049405239536836633),(1259,7416487435123968778406),(1260,770176016668516426),(1261,131951059410991),(1262,134698295427128),(1263,129207382008015),(1264,14765744330),(1265,119305132736568),(1266,1035946125889749142),(1267,118210788810902),(1268,1117027410178801816),(1269,1094495120404332698),(1270,62129588273200),(1272,8412692696942356586638),(1273,7382769695),(1274,6936818032816577216652),(1275,936862535503962271),(1276,1085485721589465289),(1277,1012668200547315341821214998551),(1278,1094495670428696791),(1279,100615985512590),(1280,8080642281020750913695),(1281,118211594494102),(1282,932345739924988058),(1283,752135226322731030),(1284,1080963428250878096),(1285,544998782669348889),(1286,66528171802706),(1287,1117026313418776754),(1288,136351858401432),(1289,120410617782426),(1290,1053959970750283865),(1291,66528171851832),(1292,102815746965555),(1293,4280162589091381600311),(1294,62129588469840),(1295,1089954680358510679),(1296,932356186829086879),(1297,8966144560948835704986),(1298,130306893635789),(1300,55313890549847563813781530),(1301,8966063473609245655096),(1303,1094477526070509718),(1304,1094477526070542490),(1305,16442425404),(1306,544969643799085081),(1307,1094503367748239538),(1308,842266592028131359),(1309,544998783340478493),(1310,127008761258150),(1311,1058472916629209118),(1312,534855082600846817327569305679),(1313,119311374598343),(1314,102158438020457321854566470),(1315,1094495120471548054),(1316,133605831188693),(1317,1094498968963555482),(1318,8486322025807343861928),(1319,1058466322915647686),(1320,1040450275608510671),(1321,9150666051479267909830),(1322,414381198463688733),(1323,1094498968359362743),(1324,124807925784691),(1325,101167352160409),(1326,60479649833022),(1327,127007620407462),(1328,1053963273782280396),(1329,986391685037965471),(1330,53331682918429),(1331,8670992143371883397274),(1332,3959816224),(1333,6510280733),(1334,109412682498185),(1335,4243188036148857888799),(1336,1094501717474140343),(1337,114363101986891),(1338,4058765635258407313450),(1339,134702725243050),(1340,7600878270131204579382),(1341,101167352111273),(1342,1053962723422486682),(1343,1040449725517127830),(1344,53332421459994),(1345,8892389116998953074861),(1346,74962255690162136645107729),(1347,1058460275534569670),(1348,788217356233130129),(1349,30239791251481),(1350,1099011914909311159),(1351,986376289995956366),(1352,436896997308817433),(1353,125908511481958),(1354,1058466323519676623),(1355,544965794635972625),(1356,1085494518957400233),(1357,508960090313981969),(1358,9150422813659686715424),(1359,129207382008013),(1360,102815008735374),(1361,53332421525578),(1362,463919145969901590),(1363,63778922963035),(1364,53332219789341),(1365,680106769611423799),(1366,508960090113040416),(1367,297140974714950986839901093940),(1368,53332488683549),(1369,436899197539835929),(1370,133605160050871),(1371,73752592536779443454320793),(1372,109962371203209),(1373,265742617940377622),(1374,14497276083),(1375,436897548205604886),(1376,87421510402081),(1377,436897547735916576),(1378,499952891059699792),(1379,8597218666330316988586),(1380,1085496717980852429),(1381,8486488679886492393677),(1382,4243016880121228550169),(1383,3959832618),(1384,102815008759950),(1385,50031738896413),(1386,10604478497),(1387,118761685950623),(1388,1094498968762245330),(1389,129207314800733),(1390,12483674158),(1391,53330340937759),(1392,544999332425162777),(1393,98417029406874),(1394,128104850071694),(1395,53332421574688),(1396,119303521927200),(1397,4243215057748501389391),(1398,133605160050841),(1399,133605831123122),(1400,102816686727327),(1401,73450729886136926427529384),(1402,58829979639870),(1403,101708986810400),(1404,65289705903524282327285908),(1405,936862535235526801),(1406,11878752288),(1407,8634098642579275219111),(1408,8965919311140156309530),(1409,1085463728604979342),(1410,128656685785184),(1411,5839020054),(1412,1089956879851757596),(1413,131957100691567),(1414,8560329705974331457736),(1415,436899747497394202),(1416,7181295678),(1417,409860004838113311),(1418,1121523315976560841),(1419,927841586246377526),(1420,544969643799273504),(1421,136355885252797),(1422,1099011915446182062),(1423,14361845782),(1424,101167352135839),(1425,133603012305055),(1426,85772108693537),(1427,968370137823649937),(1428,1094501717474140319),(1429,7969961801733878521992),(1430,115459191160925),(1431,66528171745309),(1432,100616052662426),(1433,1080993118353596618),(1434,1058442131310518414),(1435,8855495625552529318092),(1436,4169401058204886433824),(1437,277331515939597768003812868140),(1438,33549979142802918573727766),(1439,2271889873848535090615370587144226),(1440,120960977641626),(1441,1089999766509469807),(1442,522480785270988887),(1443,120960977658043),(1444,1026942225773822109),(1445,534850550051423518200377278608),(1446,481935193277063238),(1447,8855270421928506237040),(1448,118207567044691),(1449,436899746691678225),(1450,14430118089),(1451,118209849516210),(1452,8080583716078418067488),(1453,120960977617053),(1454,128107668250740),(1455,842269349196808334),(1456,124802287943730),(1457,1026942225639629000),(1458,14497276102),(1459,1116992773615460380),(1460,1085494518957662409),(1461,133603213525146),(1462,8966203116541158547657),(1463,74962366992199753001500882),(1464,824258249557745814),(1465,116004383023126),(1466,7748434238013682426006),(1467,101167351947414),(1468,121504155983932),(1469,12349530267),(1470,1085496717980950733),(1471,1117012562409168989),(1472,517963990765748250),(1473,127008090284233),(1474,133603280773274),(1475,1094477526137757862),(1476,9187573048776301314216),(1477,508960090381475872),(1478,544988887332945945),(1479,8523422703179806228630),(1480,1121529913046376658),(1481,1121521666105204940),(1482,1121529913046163637),(1483,837755302798901281),(1484,1121521666105114777),(1485,109412682432649),(1486,133605361270971),(1487,102816619479190),(1488,134706416484541),(1489,6752310054178901164064),(1490,133605831172279),(1491,64987511270063823201181838),(1492,9150566911255912316960),(1494,1094478076094898330),(1495,846779546632380594),(1496,1121529911972421813),(1497,16376553698),(1498,88514847244336),(1499,544997681010171936),(1500,932332544577454225),(1501,70730683825120790760251596),(1502,1044962122311327951),(1503,517963990832963654),(1504,136354006221005),(1505,120960977592525),(1506,9150404799259163754525),(1507,1040455773099507878),(1508,1067478470241165512),(1509,66528171851864),(1510,1040428282691272873),(1511,133603280773277),(1512,12214329398),(1513,1117026313418735794),(1514,63778184462365),(1515,932333094467453073),(1516,64683951500920787619536928),(1517,1103511113872875695),(1518,436899747228549145),(1519,1094503917571096746),(1520,129206643695786),(1521,8043600124601765904416),(1522,64685132227683028017020978),(1523,1053955574717079606),(1524,436896997979717657),(1525,127007083249801),(1526,1094503917571063974),(1527,414381199000330269),(1528,136351656902713),(1529,1058448728716075162),(1530,508940846780121105),(1531,1094503914618085530),(1532,1058449279075868826),(1533,12215115830),(1534,72846414752957380297097388),(1535,6457126115804482863136),(1536,8523219982912189857824),(1537,66524614664224),(1538,50581696061472),(1539,14315123789751940145186),(1540,1115162497796095071634168033266692056919957538),(1541,102816485294234),(1542,9150404814659709632569),(1543,53330273763357),(1544,69823878784447326914224270),(1545,1094503917638443174),(1546,133605160050847),(1547,32438747398161),(1548,1094503917571219669),(1549,455609692782968003228951773320),(1550,1085463729074946190),(1551,120407194804366),(1552,1035927981598785678),(1553,87421577068602),(1554,101716571013289),(1555,127008760971335),(1556,539806541375101657316091158598),(1557,12215115839),(1558,837765749569536142),(1559,1491007),(1560,846779545021571226),(1561,846779546162552975),(1562,30239321489425),(1563,1094478076094898333),(1564,819754099772031039),(1565,100066027626524),(1566,1058470170803527855),(1567,680106771759169623),(1568,133053121708095),(1569,4243165518152532746269),(1570,120410080772283),(1571,74959230532233083786559518),(1572,134156727582907),(1573,842272098311438490),(1574,1085496717980590253),(1575,4243161012352741466143),(1576,103916131229846),(1577,396364601467985990),(1578,53332488683545),(1579,53332488675353),(1580,4243192539750297198647),(1581,1094506661450473502),(1582,133605428519071),(1583,119857371389982),(1584,1085496716705767622),(1585,1094503917571219657),(1586,7600878300365559554063),(1587,63778184716348),(1588,65894057745526246796361815),(1589,134706416558269),(1590,517963990832963606),(1591,72846451628415734097707150),(1592,436899747497377824),(1593,901179),(1594,62126165450784),(1595,436899747497443360),(1596,544988885387018265),(1597,113260167282749),(1598,73450914556265487358607560),(1599,8670996655768945770638),(1600,128106460790951),(1601,4243215057748434214934),(1602,1121496924677357718),(1603,544998783004925981),(1604,119860794867915),(1605,8523382168583667310797),(1606,8486470661088258285631),(1608,8855364983771751915550),(1609,100616052662429),(1610,133602945056918),(1611,133602945056927),(1612,579425459663930110099156361358),(1613,62871780211568413543907354),(1614,9150666051479267508390),(1615,4243142982560129671193),(1616,101167351988383),(1617,96218006151313),(1618,8855225373286976061456),(1619,100616052662414),(1620,824246153520562329),(1621,8707921672960638042284),(1622,131948845203503),(1623,1116991675178483832),(1624,932346290217803935),(1625,1080992567254704207),(1626,87421510336535),(1628,1058442681200779430),(1629,130307833028780),(1630,62871780364736984255660168),(1631,65288746528713412862705809),(1632,968375087236792473),(1633,9150679559526753444023),(1634,517972787932512298),(1635,508967238213894192),(1636,9150675030637351862389),(1637,124806650757288),(1638,8412557571359201657000),(1639,517972787932577842),(1640,1090003059340124272),(1641,8929278036667974516796),(1642,1117012562409136157),(1643,1117012564825276509),(1644,1089990967061004381),(1645,1116992770998689846),(1646,129205234262191),(1647,1099011914909573335),(1648,1085494518957334697),(1649,1094478076094898346),(1650,842273747243450525),(1651,103911433003100),(1652,136899801776158),(1653,1040432131183337627),(1654,8486430102296889712670),(1655,103366643867802),(1656,1040432681274720431),(1657,1040418382992457758),(1658,8523364137141049614495),(1659,8375664084311025746090),(1660,9187519005580034957516),(1661,102816619372607),(1662,66528171753501),(1663,806192165813674015),(1664,1053941280395296874),(1665,927840490828922958),(1666,32989308600346),(1667,128658296397871),(1668,136905438937200),(1669,981870484633411611),(1670,569508637365048019613859307578),(1671,981870487184031777),(1672,981886983817895994),(1673,121502545084448),(1674,123314123386405014953541657),(1675,517946396499173398),(1676,711654509138894875),(1677,98967590600800),(1678,1035926881885814886),(1679,901182),(1680,134156727763095),(1681,4058639521273291726862),(1682,391843957598109727),(1683,3210012722242284470303),(1684,32989308665882),(1685,1094498966815842487),(1687,1121529911972405426),(1688,136355885293753),(1689,9150679554580494622898),(1690,36573806464468972835561497),(1691,1089973372055912480),(1692,8892393620597305114769),(1693,279256166004154393),(1694,32989040074777),(1695,9150422761980157100064),(1696,599232802376341099175820443793),(1697,1294399),(1698,10604126255),(1699,128656685785135),(1700,1099011913835569335),(1701,9150404802557564420126),(1702,6912720943),(1703,843823),(1704,119857237360700),(1705,1080983764786307162),(1706,14942313113000029519938),(1707,131955220668523),(1708,7584145470),(1709,1080993118353318063),(1710,7181492286),(1711,126457662529583),(1712,9150675051526998458428),(1713,133605830910135),(1714,118209849516213),(1715,15052993577442286829634),(1716,127005942538415),(1717,103366643851421),(1718,12215107694),(1719,1294446),(1720,842269349196734606),(1721,8634058124475138293790),(1722,8043465016612944609304),(1723,1080981568514555993),(1724,824255500577480846),(1725,824254950418817166),(1726,4243161012903638130719),(1727,436899197539844125),(1728,896279553872953431),(1729,111606604980306),(1730,5276264235127957438502),(1731,1089970077414260850),(1732,131955220668463),(1733,1116992772810154000),(1734,74960116079502274337300512),(1735,1491054),(1736,1080983764853334109),(1737,981863890114289680),(1738,131951865233469),(1739,8855419025868774957083),(1740,436883252473888785),(1741,114905475383328),(1742,711631420401696798),(1743,8043708243427744768027),(1744,127005942538409),(1745,8043744286519219970071),(1746,544988887333396512),(1747,8855139751011073515552),(1748,247617327739620402908436430882),(1749,1103507265045233832),(1750,1094506666081501295),(1751,544988885185650719),(1752,8707655931444491026493),(1753,19940732398893829594187156200241037378),(1755,85771571437601),(1756,544992736026746936),(1757,544992736026746935),(1758,6973711525362110013470),(1759,133057081180274),(1760,1040451924875927702),(1761,1117005969499996217),(1762,75263491412736369298186390),(1763,1089990964242292829),(1764,1053962166686457949),(1765,544750745893543643508466991252),(1766,101707979948049),(1767,1080947480969617441),(1768,86871619936289),(1769,1080962878159519856),(1770,9150512885652569923662),(1771,981883686357368922),(1772,9150422813660022513722),(1773,1094503917571096749),(1774,1116978477548707933),(1775,1080949679992873053),(1776,113260301500449),(1777,8486186877131357364311),(1778,8670987648569691291822),(1779,128653464518689),(1780,133605092688055),(1781,47757883046036669026664478),(1782,6862603170020273160209),(1783,8523418197380820164758),(1784,53332488618016),(1785,981871586695659553),(1786,1117012018827821193),(1787,1117012018358452376),(1788,8929151952371149709393),(1789,9150422828507389165599),(1790,53332488609809),(1791,1035930730914758806),(1792,1035946124346056878),(1793,118210050850999),(1794,1040450275608486038),(1795,9150553451042148909206),(1796,119310837670039),(1797,98410250362909),(1798,8855139778499065561119),(1799,8117553784115428565140),(1801,810742502202245148),(1802,8855401009271242760281),(1803,8855139796093801996316),(1804,7896044216647773003834),(1805,7895909108658951888924),(1806,120408805474463),(1807,12550840477),(1808,8855495627752022433903),(1809,1089999768120082543),(1810,842260552030011537),(1811,126457662529632),(1812,1053968769125048378),(1813,1053968767111782428),(1814,1053968771272532058),(1815,968376736504078399),(1816,1116978479696125980),(1817,72543592795042589885022240),(1818,1080990366889271354),(1819,131956831281248),(1820,9150548929847785488473),(1821,53332488683552),(1822,1058466322847604819),(1823,1117024663345430617),(1824,1117010367815032890),(1825,1117024664419237999),(1826,120411020517559),(1827,63778184716347),(1828,837753100084658209),(1829,73148535455338447915335766),(1830,824246153520562321),(1831,102815008759953),(1832,116010759012502),(1833,7583785007),(1834,564567458777234886729130999944),(1835,932332544376094865),(1836,6789108968389319205000),(1837,945838393240854617),(1838,544961395582771217),(1839,102816619511962),(1840,1058448729051619482),(1841,37887480728195765903539943364824760456),(1842,86871888371745),(1843,5302108207),(1844,1035914782559707169),(1845,842260002139545633),(1846,1053962173397459034),(1847,7583948862),(1848,8929187968523784953945),(1849,119857371365409),(1850,118210050842687),(1851,1089984367172657214),(1853,73146838206245638688153714),(1854,8929205979072862814240),(1855,4058639521273291857951),(1856,925743),(1857,119311038160928),(1858,102816619511959),(1859,1053962723153895575),(1860,8965919310588319866906),(1861,1116994966062047287),(1862,8671005645374336917646),(1863,109407246106646),(1864,1040434330542088342),(1865,842256147607388192),(1866,1121496924475957398),(1867,1040455772025577647),(1868,74961924229779896954830990),(1869,102816753819807),(1870,8670987630975223414938),(1871,4243142982560129671199),(1872,517963990765379610),(1873,941311152100073542),(1874,932341340804661275),(1875,517946396431851546),(1876,74960116115560208347357206),(1877,409872651033993247),(1878,6862891409742542340128),(1879,819738701508083743),(1880,914281307998478365),(1881,128650310377568),(1882,8707921672962785812686),(1883,30239791243289),(1884,8670811983985236181024),(1886,121502545149984),(1887,8117288054694580789388),(1888,1121529910428868763),(1889,508960090381090833),(1890,7181156399),(1891,936862535235395729),(1892,4095659120107291377690),(1893,62266579585166722964086928),(1894,1026924631440031901),(1895,1058448728514576535),(1896,3959767066),(1897,6912860222),(1898,117269494288329120636485649),(1899,8412710712440176369806),(1900,131957100691518),(1902,1116978477548183583),(1903,8855419042361449373723),(1905,7748335157170397929532),(1906,5829603520688960233522),(1907,1085494515534741673),(1908,544988887400505376),(1909,391858252256043039),(1910,1089999766509469758),(1911,7382425631),(1912,1058466322848489614),(1913,1058448728514699406),(1914,73148683038287243408384145),(1915,30239925461017),(1916,8043613682685285965914),(1917,87421241901089),(1919,8892357563210970554536),(1920,131956831797310),(1921,10604445729),(1922,66194370657973198062354454),(1923,8855139778499266871328),(1924,15705161775),(1925,1062978719843836079),(1926,594277109557407122685283721238),(1927,128658297176126),(1929,132503365943350),(1931,8412557572458243481754),(1932,837719564376031264),(1933,64684394222778556648734752),(1934,136901680824378),(1935,8523413693231168676015),(1936,932347938948243606),(1938,932341340804718742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2674281c9100d 0x29441a89510de1 0x242c00d82030616 0x1e3430582cd1d0a) (w 0xa6c11e850104fa 0x8f4280827d100e 0x29469d86f08a03 0x1ac440382cd0c16)) (q (w 0x3a140e48d030542 0x2e1c142880704b6 0x37c2280c501145e 0x332c46149519082) (w 0x28c40e48f171187 0x27be12d8183047a 0x2344513c5ef0c21 0x34ac11e827d09e2))) (q (q (w 0x295a516c23d04fa 0x361430a4a5780e2 0x6c0d78dad0a9a 0x2e1c485816502de) (w 0x332c74281970152 0x13c446882630f12 0x289c516880714ae 0x28b452b84f111a2)) (q (w 0x6be14d860b0a02 0x9f414189ef1759 0x2fd4350429b847a 0x131e27a84c68a03) (w 0x138a3c4c8c302c5 0x230e41c84031bde 0x181a468c39d1965 0xa7452d46078352)))) (q (q (q (w 0x27be06b8e4c9217 0x39fa0cac21f0329 0x21e43054a278b06 0x28961cb8a2490f3) (w 0x21d2464c8c90c15 0x16044c2487585e2 0xbf617e826e930b 0x2cfa31ac14d0c69)) (q (w 0x11c64c44eb89d6 0x295e3328d72945b 0x363252dc1091a89 0x10ac6144b3f85e2) (w 0x2fd61788da69757 0x3022514c2ed1451 0x176c05c4c098606 0x21d62bb88748173))) (q (q (w 0x9624c2c2fb1309 0x6ac74e42598146 0x250e0ea89429853 0x31a497c0db125d) (w 0xa343754c8f8292 0x32ce1f48eea9933 0x2f263fb8bc90771 0x1b5a65bc0c91a09)) (q (w 0x225c3664d2d819e 0x11cc24884a50916 0x34ee724875c912f 0x12c26a2c0cd09a5) (w 0x372c08144b18ade 0x323e0078c8e9ae7 0x3616174818d1799 0x1d5a6c6ca690dd9))))) (q (q (q (q (w 0x369e378878101aa 0x36d620382410b85 0x1c12434c20f10d1 0x3a2c39d4dcb9932) (w 0x1d3c14687e69bdf 0x392640285e69c23 0x1e922ecc41f0bb1 0x376457344bf897e)) (q (w 0x1a1a726c5db0eb6 0x363473cc701041e 0x275e4eb83389b1b 0x2caa73fc09d1cb1) (w 0x111c5734e859026 0x3a7604e80789d17 0x3aee16a82e10d99 0x1f7276dc2191dfd))) (q (q (w 0x195a770c7910afe 0xac4c24efd86fa 0x155c5e4801b032e 0xdb4190854f187a) (w 0x153c26385569dff 0x16cc11188ac898f 0x3c462d484d709ca 0x3c5646980b51115)) (q (w 0x3c8e3a580970df9 0x2a92793c4471561 0x4cc34b4aa58122 0x274a099cdb70dae) (w 0xf143b34f2981be 0xbd453c8f229e57 0x10bc6768431085e 0x33b64bc84d494f3)))) (q (q (q (w 0xacc00c81b70c69 0xa6438240199a52 0xd1407746358d4e 0x84c10b89a881df) (w 0xaec61280bc9353 0x347a791c06f00d2 0x317c4c74f2d8cca 0x2e644da8bd30e0a)) (q (w 0x7dc1ca87f515fe 0x55c37d806300ba 0x3cb202ec9a90012 0x1744c7c04511da) (w 0x2472c80c700e2 0x17606e8bf300fa 0x1740c1898f1321 0x1bec06e8f2317e6))) (q (q (w 0xb3408f8ad50012 0xdd46228a5680bb 0x39ac03e80ff0046 0x47c56a86f7008a) (w 0x3954081437599ba 0x7dc06e807d0306 0x26a400480630df6 0x47c56a805d06ea)) (q (w 0x35aa02ecf0302b2 0x255456a805d1b7a 0x17656a805d1b7a 0x2b4a1bac07d13e9) (w 0x29c451b49558452 0x1bf24c7c23f080e 0x26a633287011ab2 0x1d924fac57f0d61)))))) (q (q (q (q (q (w 0x350a51bc7670ae2 0x97405f410d821a 0x346436640c5818a 0x976685875b019a) (w 0x10d252bc2d30da1 0x1ad21d1c47d0746 0x15ec6804a718516 0x1cc034810095ff)) (q (w 0x1c0409086e09a03 0x4345918d429a17 0x74c0e58ce29a33 0x10cc1d0881e83a7) (w 0x37c40778e3a903f 0xb4c176888f0612 0x1f0409f86a281df 0x36f614c86a49ad7))) (q (q (w 0xa2460381990c2d 0x8fc6754199850e 0x3956270879299d7 0x1ada1fcc3f91279) (w 0x1b5a49ec6a5026e 0x75468d4f238262 0x3b943a24f2f84b6 0x3cc62488ec29dcb)) (q (w 0x3cce54a83550649 0x204c22f836d03c5 0x2a2279ace05066a 0x292c4814f378132) (w 0x236e0c988da9e73 0x294a79dc5c71435 0xc92529c50d0be6 0x366a60ccc1918c6)))) (q (q (q (w 0x2d245ad4f3d889a 0xfbc7554b5b87fe 0x3d061ce87209e7f 0x1e9c3e78b450f2d) (w 0x10ba274c4ef09d2 0x76c78044ef889a 0x1a7c01887008f2f 0xa0c0c88ccc8063)) (q (w 0x13425a2c4f30502 0x2fa43cf4ccd8ff2 0xdb44434f438d7e 0x3d1e4b187c89e8b) (w 0x3d263ae87990f79 0xc3418481fb1b61 0x397e0748e5e9b63 0x274a7a5ce9109c9))) (q (q (w 0x169a7a6c07100da 0x13427a7c391072e 0x160c2684f519b12 0x37a42fb8ab49ea7) (w 0x3aec45c801a9eab 0x2fd61848bf5059a 0x1b3411d80e31895 0x4f45fa82ed1a86)) (q (w 0xa7c15186a51c26 0x3d5e3078285054a 0x350c61d8af10d99 0x5c436e4f5985da) (w 0x3d6e2bb85730036 0x2d5c04d8e1b1c75 0x347a7aec6d704fa 0x3d7403782811eb6))))) (q (q (q (q (w 0x3d6e7ac860f0dc2 0x3d6c08f8b3115a9 0x2dee5bd889f165a 0x2ab401a834309f5) (w 0x220433387ef0072 0x1b6424889e106c6 0x1b8436b86cf0d8e 0x1b8a27dc4730c1e)) (q (w 0x1b5412e870f096a 0xac45bd86cb0dae 0x224212ec10905aa 0x13ea25acd1f0b1a) (w 0x1b5c25a8d1f0ae2 0x9747ac860f0dc2 0x217c352425d94d2 0x1a140208845028a))) (q (q (w 0x1b84101820f0036 0x2dec3658f590c1e 0x97612e86c505aa 0x29a225ac3271521) (w 0x39bc368425d84ba 0x2b5409988450086 0x183c370825d023e 0x22fc49e425d9eb2)) (q (w 0x30c227dc11f027a 0x1b5c27d80e312da 0x3a4c45d865a8db3 0x13ec071860f0dc2) (w 0x1b2c352828b0dae 0x1b4232dcf5916f6 0x15dc2ba801b008e 0x1b8432d8ad11a3e)))) (q (q (q (w 0x9743668f590c1e 0x1ac0608e1a8cb7 0x2cb42238b4700e2 0x37c426a849102ea) (w 0x1b5c30781491c2e 0x8242914c3195aa 0x33147828349041a 0x2fcc36f8a1d13da)) (q (w 0x9140cb8e810036 0x1b4c62582cb012e 0x2d1c03b83630dc6 0x5d459689e10c8a) (w 0x1b5c2ed86c70922 0x1b2c7ac860f0dc2 0x37c456a86c516f6 0x1b3432d8ad50dae))) (q (q (w 0x23e45fc420984ba 0x339c370420d97e6 0x276431845238c1e 0x1b7c2b8855b0a46) (w 0x2d7c1dc8363041a 0x30c430786e1008a 0x2d1c33c86d28a47 0x12440ba84cb064e)) (q (w 0x6c02285230776 0x2dec3658f591d02 0x1b441df8c310d8a 0x1b5c30786e1078a) (w 0x196c12e86cd0412 0x20ec28581e48413 0x1146108d710776 0xefc1e28e170da2))))))) (q (q (q (q (q (q (w 0x6ac30786e10dae 0x1b1e30c86de8a47 0x3a0400d88910a46 0x3d6430786e10dae) (w 0x824074891716f6 0x1b3432d86c515aa 0x3d5c61d420984ba 0x2fd212ec2090dae)) (q (w 0x97410482850c1e 0x196e36b84fb0a47 0x2644020814b0db1 0x1b6c70982a70306) (w 0x3a6c12e8209050a 0x1b1a32dc2090cb6 0x1b8444686c78356 0x1b6612e82090c1e))) (q (q (w 0x148e32d8ad50a45 0x148c17586c70c61 0x97430786e10db2 0x6c1b282088a47) (w 0x183c370825d0a46 0xd9427d8ad486cb 0x2bdc10443658dae 0x13ee1b28ebb04ba)) (q (w 0x10400d8203060d 0x47c56a8133108a 0x9741b28ebb09f6 0x824142860f0dc2) (w 0x9760ac8a088413 0x3baa183c57b0da1 0x168c2874365864e 0x1e4c2048f3889f7)))) (q (q (q (w 0xa1444f8b668a47 0x47c08b8ad48cb7 0x196e104865a8d8f 0x2c6c1638ebb0c05) (w 0x171410484010f26 0x148c48b80770b7a 0x3aec63346d98412 0x170c2e282410dae)) (q (w 0x148c36a86d90b76 0x346461d45bb8412 0x143c0c88c9c8db3 0xae420f8df49323) (w 0x101c21e8445013a 0xd7c0c9853493b3 0x2826104861093db 0x2d94222809d0021))) (q (q (w 0x61405c81768023 0x192402a85a6943b 0x241c1ee83250aca 0x29b42998339001e) (w 0x1b12008c01106a6 0x18c40218ebb15be 0x34e42a385490772 0x169a324c5bb07ba)) (q (w 0x241c4c183250aca 0xd4c4eb8649001a 0x62c0c982eb13b2 0x440ac8157031e) (w 0x1b6c05c840716ce 0x28742dd84e31412 0x347a008c2090dca 0xcd4368857b0db2))))) (q (q (q (q (w 0x27642dd84e10dbe 0x4636b82090022 0x1b7c0c9cec50d91 0x8645cd85128acb) (w 0x159458181f711b6 0x29ca324c5bb09c2 0x65c007854500b2 0x1660fb81f90316)) (q (w 0x18c42e282cd033d 0x65c0ce86cd163a 0x16449686c90dbe 0x15c42898353066e) (w 0x135c32486e113da 0x138436f82090022 0x19e436540598b76 0x144c0c78327106a))) (q (q (w 0x3c00686c5089a 0x11402386d711b6 0x15f42bd86c90da2 0x1b4c10486e51a3e) (w 0x16ec27086df0022 0x2946a1400d80b2 0x1b343658a2f00b3 0x130a0c7c2ed05de)) (q (w 0x15241e486e10fae 0x1b2402381f30da2 0x1b7400886d30402 0x16ec0c7800d09c6) (w 0x1a140158c970d96 0x676007818b11b6 0x10436887fd0d91 0x16ec26b819d0086)))) (q (q (q (w 0x3436e80110da6 0x67664b86cb031e 0x1a947188aa50da1 0x82402b81450776) (w 0x62c0fb86c880af 0x15c342800f0ff6 0x1b4c0ce8845023e 0x63c006833b0dba)) (q (w 0x3664b86cb0022 0x179c02bc44d0dad 0x62e10486d30dca 0x67600882b90b8a) (w 0x16fc1f4805705e9 0x1b4c36282090dca 0x33fc008818b0b8a 0x1b140ce8c950d96))) (q (q (w 0x3600886d3001a 0x2b9a02bc5191b71 0x151c2d380550266 0x1b4424083bb1102) (w 0x113402b86e11da6 0xd641a986e50dae 0x138c29b86dd06be 0x63c0068beb0b76)) (q (w 0x3600886d30412 0x1b2c02ac2ef1a3d 0x1b9436b8a1d02e2 0x307a02bc00d0412) (w 0x1b14352884d008e 0x1b4413780970122 0x1b2c17780570af6 0x44369816502e2)))))) (q (q (q (q (q (w 0x287427086df0a16 0x824372800d0dae 0xbc42b240118b76 0x287427080110d92) (w 0x16ec372800d0dae 0x278448b400d8412 0x20d45b340118922 0x3402bc2851b7a)) (q (w 0x1b92006c2090dca 0x5fa02bc20900ae 0x111c226882915da 0xa6a0c5c2090dca) (w 0x350c071818f814a 0x67617686cd1876 0x80620388370889 0xae436985c5108d))) (q (q (w 0x15c11f88ad0152 0x1b5c10486e50172 0x2e427086df0326 0x1b5c2dd82090dca) (w 0x34cc05f4057833a 0x1cc0338075017a 0x47c09e86c70d4a 0x3636b800d0412)) (q (w 0x1b940c580751455 0x82402b8b670dae 0x2d9c2f386e4817f 0x16fc2e2820900ae) (w 0xcee28f86cc8327 0x1b5c36a8917161d 0x1b1417a86d286a7 0x1b2c1a980e70806)))) (q (q (q (w 0xd4e1f480c900ae 0x15c5b3819d12dd 0x15c5b3833b0412 0x2fe05f800d0412) (w 0x2fc2dc80731659 0x16e472d8e3b0b76 0x16ec372800d017e 0x25aa006c2090dae)) (q (w 0x15c5b386cb033a 0x2fe006808b0412 0x3aec16383530325 0x67418480bf059a) (w 0x15e104805716ce 0x2b5409e80990d49 0x15a006c00d0dae 0x3636b800d0316))) (q (q (w 0x180c16682c71d75 0x8243728b09122e 0x2af4006840500ea 0x20a40bf809d1cb6) (w 0x111c10486e5089a 0x251406040578dae 0x2fe03a806b1896 0x312a0c5c9451895)) (q (w 0x2fe05f807900fe 0xa4c14b85e1037d 0x67658485e68327 0x8243728ebb1dc5) (w 0x9f4039800d0dc6 0x36f4142865b0136 0x24341048b670dca 0x1b941428dbd16ce))))) (q (q (q (q (w 0x1b94006819d0412 0x1812006c0570412 0x2fc428f40578b16 0x6fe021899e833b) (w 0x1a7219dc5ed114d 0xe2c1924353841e 0xd7e7a684e286b3 0x961bc80250735)) (q (w 0xd6619a8a9306b1 0x139a1bccde30f71 0xe6e6a18171192e 0x6ac0f9899519ed) (w 0xe6c27087691006 0xe6e61782ed02e2 0x1cdc27080e30bbd 0xbc46a1839b10ca))) (q (q (w 0x21946b187368737 0xe745e343c985e2 0x15960b885458c16 0x2f1c086c10d19e9) (w 0xe6c1e4858b82e2 0x182c1ce8d43185e 0x182c1ce858a8737 0x9cc071818a8793)) (q (w 0xf2443285450317 0xf244328af11a86 0xf244328e2f1a86 0x99413e45459a86) (w 0x21940c58d428b17 0xfbc26b858b07ee 0x15144328e750e4e 0x350c052839b05e2)))) (q (q (q (w 0x5fc1f78f108317 0x62c0868d43014a 0x2fec1cd8d430a8a 0xf220c5c2ef1a86) (w 0x3984128839b89ce 0xe6a128c17101b2 0x15921cdc171192e 0x29478843f789c2)) (q (w 0xfdc3b483c907de 0x434128817f0736 0x2f64395410d85da 0x3646548117023e) (w 0x219473a80a510ca 0x30bc0c58d43021a 0x1cac128875c821b 0x62c617810d092e))) (q (q (w 0x350a086cd4305da 0x27fc6a1418b81ae 0x125c6fe418b8316 0x1a343ae839b8c16) (w 0xbb46a1818b0082 0x33940b1418b90a2 0x16dc74a829f03de 0x31a411d8af1173e)) (q (w 0xf263ca87bf0f6e 0x125c1cd8bdd0d05 0x38946548e2f02fe 0x62c06c8117023e) (w 0xa6c08e83c91a86 0x11cc717860b073a 0x350c0c580d91952 0x315a1cdcd43014a)))))))) (q (q (q (q (q (q (q (w 0x78416543c9892e 0xfde11d8b9f03c3 0x4343cd83c90f71 0x38bc1cd8ca90d76) (w 0x350c0c580d9185e 0x7bc08e418b821a 0xb2c625894504f2 0x62c0718d430476)) (q (w 0x350c5fd80591a86 0x323478d405985de 0x182c1ce81450eba 0x1a321cdc11f05da) (w 0x350c305839b1bda 0x62c6888851021a 0xbb402c811f08e6 0x11cc6888f1a8737))) (q (q (w 0x21446a1839b0a06 0xbb402c818b172e 0x62e17680590eba 0xf2642881c11645) (w 0x111c29580690851 0x27c281817f177e 0xf2417687691a86 0x140c0bf832b0316)) (q (w 0x1643b188510736 0x4346a1860b05da 0xbc46ff881680b3 0x320c393418b90ca) (w 0x1cc4305808b08de 0x62c086805905e2 0x1cda086c059021a 0x21941788817031e)))) (q (q (q (w 0x38c02c8d43021a 0x16602c88651a86 0x263419a81ef0ced 0x1f8c2b88c72821b) (w 0x347a0c7c76b0317 0xf26023839b92b2 0x15e40f981710fb9 0x3b3c4698e7688df)) (q (w 0x14ae03b8a7c8a07 0x1ec453e807107ed 0x1d44305839d00b2 0x1cdc5f98d4305de) (w 0x38c176876905e2 0xfde6a182ed0ed2 0xfdc176823b0ed1 0x151668f83f79882))) (q (q (w 0xfdc68f85771a11 0x113455445658e6e 0x16e655486e28b17 0x27822ddcec50fc1) (w 0x19261b885e19d7a 0x38ec24889df0b75 0x116c09e873707ee 0x1e3c2c185448b77)) (q (w 0x16ee36087370b76 0x16ec2b2c5650fd1 0x1ec424b8c548b77 0x196c22d85648cb7) (w 0x39722b2c5bb0d82 0x15943df45bb827a 0x1cdc1fb85cc8acb 0x1a0e04e8f348cb7))))) (q (q (q (q (w 0x1244342c9df0f61 0x11342988ee915ce 0x159434187a10f7e 0x1e3c30787e90fa2) (w 0x16042c187e10fb6 0x196c3f287370afa 0x196e27585e48acb 0x15121d4c3a9091d)) (q (w 0xfdc18545658aca 0x1a960a288948d07 0x111c22686550f41 0x1b4e581814a8d93) (w 0x249a36cc3f71dd9 0x274738472780de 0x1fa463c86c114d6 0xfdc171860f0dc6))) (q (q (w 0x15940d28d87059a 0x15c43f28ce112e2 0x1c9c3f084e71c46 0xfdc68f806d0aca) (w 0x1c9c03784cc8e4f 0x147a266c7bf0aca 0x2bdc6b447278532 0x1cae2b284e507ee)) (q (w 0x361c2b88ce10fc9 0x6ac0d284e70fc2 0x8546c347318aca 0x1f842b887e519c2) (w 0x159239bc56509ce 0x1c0c06582d90c4e 0x1a0a313c7690dc6 0x47c31381fb05b2)))) (q (q (q (w 0x12a313c7690dc6 0x1e3c2ba821100a2 0x8460db856503b6 0x18ec10880450291) (w 0x6dc123817b0c52 0x347c682830b0612 0x1c0c06586270d66 0x15941fb87cf0e36)) (q (w 0x1da437182d9023e 0x34140cb8bfe8423 0x91e2b282d907ee 0x1b043df8c791b7d) (w 0x29aa313c3f7028a 0x1fa43d0863b889a 0x1efc0a5860f0142 0x91c06488d30dc6))) (q (q (w 0x1b8c16c811f0c4e 0x159410880470ed2 0x47c53442478fca 0x31fc3d8462783f6) (w 0x1a0e3e880c9019e 0x6ec009801f0341 0x4e0788d0508f6 0x1294682868319a5)) (q (w 0x189c0fa81970f7e 0xb642b28047048e 0x7e10887690dc6 0x116c59d8153155d) (w 0x18141e183c10822 0x12946f88aa90c06 0x1efc3c7811f0ef6 0x37c20d0c6c10dc6)))))) (q (q (q (q (q (w 0x39bc0d081451bf2 0x47c1fb87bf094a 0x14dc3c786e305b2 0x1da4108801f0db2) (w 0x124424b86848343 0x846152827c8377 0x1cc2123c2a11cf5 0xb241638e23046a)) (q (w 0x388a1e1c56519ba 0x10462b281ab0e62 0x1b043a88247137d 0x1594045808f012e) (w 0x189e2268dbe848f 0x3452342c2551159 0x3ae469b46d98c3a 0x1c6e298856507ee))) (q (q (w 0xa343a88d690171 0x1cc62b2871b050a 0xf4c3c78afb0d41 0x1f5e1df8565078a) (w 0xeea414c1710171 0xea241bc1f71902 0x14c4534485180ee 0x3645fc488183f6)) (q (w 0x38c106492785c6 0x86410a8d87124e 0x3c843c749278aca 0x151449387e50aea) (w 0x2d0a493c565099a 0x159426689271e42 0x22043b449278a8a 0x257c3a84881924e)))) (q (q (q (w 0x1b041fb808b014a 0x220402381f702ca 0x159406b88d30aca 0x1b8c3418ed0924f) (w 0x65c0d58769124e 0x22042b280471166 0x15942668f208d07 0x32465a895e924f)) (q (w 0x1d4449387691da2 0x5943418e2302e2 0x22cc023819703ee 0x22042a2856507ee) (w 0xa2c38d46838d82 0x15143418b430d82 0x1cac4e58d868e37 0x29445682d504aa))) (q (q (w 0x5c46b481f3034e 0x2d0c44085310aca 0x15143c7857f0fb6 0x1cac38d87508e57) (w 0x3b3445d471b8d06 0x6ac0208bcd1d96 0x1da42668cdd1336 0x2d0c2bf87db0e36)) (q (w 0x15943e886830f1e 0x29aa341c8810a8a 0x1dc30787e91cb6 0x2d0c2818bf30fca) (w 0x104c37183f711a6 0x15942a284cd0d06 0x65c768450381c6 0x11c00f811a8e37))))) (q (q (q (q (w 0x159404c85030826 0x33646f8401f8d06 0x2a2400f8df901ca 0x104c29885650132) (w 0x68408b401f8d06 0x140c34184130132 0x2cc48c401f803e 0x41407f8b49016a)) (q (w 0x6c403e81c90396 0x32c06a86e30f62 0x1f4426687691da2 0x2d0c711801f0e06) (w 0x15143f085710fca 0xf642d340b3832e 0x4143d88b490a4e 0x7240e681cb01aa))) (q (q (w 0x1f443b481b11da2 0x3b341e140b5832e 0x1c0c3e8807d016a 0x15c43f28ce1003e) (w 0x2d0c71184e70fc2 0x1ec205ac5650a8a 0x68600f870317de 0x6846e0858b0f41)) (q (w 0x183c1f484a50fd2 0x104411a807f00f2 0x1f842b887e50a62 0x15145a18e230166) (w 0x3b4203fc0b50dc6 0x1b8c03f87690196 0x65c00f8703016a 0x2ce2988d9a80ff)))) (q (q (q (w 0x5c41938a910ea1 0x2d0c2b281f70776 0x2d62a28e230d82 0x3a5c28889d50ea1) (w 0x2d40f784c5064e 0x287c059860f0fd2 0x1f94273801f0e06 0x388c36087e10ae2)) (q (w 0x120a059c5650a8a 0x1fa46e087510116 0xcd4338810d1d2e 0x1fc36080b30f42) (w 0x2d0c71184e707ee 0x1f842b887e50aca 0x2344af407f8a8a 0x2ce00f870307ee))) (q (q (w 0x2742238dc11cf9 0x14c46dd87a10caa 0x145c2b281710ea2 0x2cc360860f0fd2) (w 0x7cc0b881650ea2 0x15c43f28e230aca 0x2ce2a28b430fc2 0xc9c05ac44d0cf1)) (q (w 0x2cc5de850d0f42 0x5c43a8801f0e06 0x159430787e903e6 0x388c3f085710fca) (w 0x2ce2a284e71686 0x1c6c0fa407f80fe 0x2a6c350410d8aca 0x159406a810d008a))))))) (q (q (q (q (q (q (w 0x1f9400f87030a62 0x122c79886a0821b 0x1f4463f8371008a 0x14020d0c5310aca) (w 0x33744cd82cd008a 0x6843d8810d0ed2 0x14c42b283f70fca 0x1cc43f4410d80fe)) (q (w 0x1fc08681a18c1e 0x72e0d087e4821b 0x4340e6c78f0aea 0x72a03fc07f0a8a) (w 0x151471187db0ae6 0x12444138dc6821b 0x1da20e5c5311d86 0x7d44cd81971da2))) (q (q (w 0x1f940e586a1008a 0x3242b280750342 0x189c57341cb80fe 0x3b443b480e90f62) (w 0x25043d080b3032e 0x43403f80c90a62 0x72c3f085710fca 0x7345a1407f8a8a)) (q (w 0x135203fc54500fe 0x91c21940b38a62 0xcd435087a10426 0x2cc3eb83d3064e) (w 0x1fc00f87030aca 0x15cc3ed85750f1e 0x2ce2a281a10fca 0x16241e583cf1b65)))) (q (q (q (w 0x2cc36487cf0ef6 0x15cc3ed85750f1e 0x2ce2a281a10fca 0x1c0c29881bb1121) (w 0x1f942ba878f003e 0x2ce05985450342 0x16e2086c3310901 0x388c39b853105c6)) (q (w 0x68603f85450166 0x2d0c22386271c95 0x1f842b887e51c46 0x26320ddc5450166) (w 0x30ca0e5c99f03da 0x159426681bb0342 0x222426a41a180fe 0x91c0d081cd8866))) (q (q (w 0x13340dd81cb0f42 0x1c0c29885650fa2 0x5745a184e7003e 0x2cc03f8e230e6e) (w 0xb5444240b38a8a 0x7ec00f87030a62 0x7e059876900fe 0x1fe0c681810a25)) (q (w 0x33da00fc01f0f7d 0x7cc67882c5039e 0x26c50840b382e2 0x17bc4f441818362) (w 0x15d435f41a18b7e 0x16468f41b18d62 0x72e1118cf08377 0x7a0f6c0ab1481))))) (q (q (q (q (w 0x11d42d84247956a 0x171c11489570e1e 0x1ac406b8bb88787 0xf3e65186a90b06) (w 0x9aa1fbcbed003d 0x324c6c741998332 0x24f41e78dd1023e 0x47c28e86b71ba2)) (q (w 0x104641c801e879f 0x1aea240cc1913f9 0x26cc345448393ea 0x1a8c09687c0898b) (w 0x2a143e0412d8e0a 0xa1444e44cd8d46 0x1afc048874e8a03 0x14c663687b28a07))) (q (q (w 0x15163de85031e19 0x7a2b2c4f71b55 0x14bc2d345898b86 0x16c60b28aba8b17) (w 0x21c22dccd5d0fc5 0xe7430581f303f6 0xd8c66b847a8c4f 0x2fc2338c7b3187a)) (q (w 0x182c26e82851836 0x6bc0bb8185073a 0xe74022867109ca 0xb341ce860b17fe) (w 0x16e431384f90c62 0x1b41ce860b0192 0x38c074806701ba 0x37407187051dba)))) (q (q (q (w 0x11e424c87c08c4f 0xb346a8467187de 0x7c2df86310b8a 0x1f744a087a30ce2) (w 0x3a437287b30c4e 0x32403a807301ba 0xe743058bfe8c4f 0x28641384671859a)) (q (w 0x22140fd81f302ca 0x19c402387050c4e 0xb341ce860b0ea6 0x7ec23787e28ce3) (w 0x189c4428d1f1cc2 0xe7430580470e0a 0x182c166867117fe 0x11be31382c9073a))) (q (q (w 0x7cc09581fb1471 0x11435180470e0a 0x3bfc2dc412b937a 0x1e8c36180c31026) (w 0x182c3ea8097011a 0x1bc1388069073a 0xe7430582cb0446 0x5940238705184a)) (q (w 0x5b427287dd030a 0x1d4c4de862716d6 0x1e8a095c12b02d6 0x3b7453f846f012e) (w 0x73c1728705149a 0x1dc657875311a6 0xb2c605823b00de 0x4ae09586270c62)))))) (q (q (q (q (q (w 0x347a237c41f1635 0x1d4c177812b1dc2 0x1eca2dcc2cb0476 0x141c2d346278376) (w 0x1f9c48d8f0b1912 0x7cc313857512b2 0x1e4416481cf03aa 0x16e465786278256)) (q (w 0x3b9c73787e68ce3 0x1ecc33880590d07 0x16e4605812b0f22 0x1a0c3c846a18356) (w 0x1a0e0d585b90256 0x1844259824d0b4d 0x141c025807712f6 0x754172836f03e6))) (q (q (w 0x32bc48d81cf1376 0x302c16582c90256 0x7560d585b90d42 0x350c17782510ea5) (w 0x7540ab868311f2 0x6ac2dc82cb0592 0x1040378aa083ab 0x10408e42519a86)) (q (w 0x3bcc5af8cae8d07 0x1e8a350c1ab1816 0x1dc38289b71a4e 0x944020806f0ea6) (w 0x7cc0ea816502e2 0x32bc0e786271852 0x302c16485b90faa 0x1a840d582cb0446)))) (q (q (q (w 0x398402a875283ab 0x16e477387e70aea 0x6ac095879103aa 0x1f042698d1e83ab) (w 0x3743d98cd71dba 0x4ac3c880c901d2 0x75407187050356 0x9460ea80e31a86)) (q (w 0x22b42dc81ef173d 0xbbc3a9823b014a 0x1f722dccd4301c6 0xf22313c7e719c2) (w 0x21521e4c2510b72 0x347a350ca7d00ee 0x1aa612889590b72 0x201a360cb6b003d))) (q (q (w 0x10f422285bf08de 0x1f9a364c241080e 0x2c6c0cf832117fa 0x1f8c2e184e30a0a) (w 0x1f720cfc5c5059a 0x2c6c5c245c39aba 0x9043c985bd15de 0x67e2da819e8dc7)) (q (w 0x6940cf8cb30b7d 0x6bc3a983270256 0x262a0cfc7a3073a 0x1f9c2d387c10ab2) (w 0x1b942e28d1f0ae2 0x14140cf8bcf1892 0x1c143f186e309c6 0x138c6da419f8482))))) (q (q (q (q (w 0x9441d9819f066a 0x4ac0f583c90b72 0xf34557419f8d52 0x37c430184490896) (w 0x1b946ee8aa905c2 0x1d040b182451c3e 0x1f743f388e10f82 0x1df468f85790ae2)) (q (w 0x16a409581a50faa 0x1a8c0cf86c90f46 0x1f8c2dc83c9008a 0x58a0cfc6a904a2) (w 0x8ec13c82a1053a 0x25c04787530d86 0x170a2dac08b0faa 0x1f8c2da87a3131a))) (q (q (w 0x6941e487050b72 0x139c354812b03de 0x189a2dac251033e 0x170e68f85790ae2) (w 0x1c42238149017d 0x31142478b591d9a 0x10d205fc23501d2 0x1e8c3d983ef184e)) (q (w 0x1f0405f8435931a 0x15e43ee88a5003e 0xf2402285c302c6 0x139c3ea87e30b72) (w 0x4ac0d281ef033e 0x2fe35485b504a2 0x1c413c8bc50dc9 0x311424789451d9a)))) (q (q (q (w 0x10d411a87d501d2 0x1f74452801f017e 0x16d42e181630af2 0x139c3ea87e30b72) (w 0x4ac0d281ef033e 0x11409682510d52 0x16e468f86a90792 0x4b64728d6e817f)) (q (w 0x31a0cfc1210019 0x6464f685350322 0x1d5a128cbf30035 0x10d673387811626) (w 0x283229ac2d50e1d 0xb8c66545b587de 0x2dbc2ea88a68b73 0x6614380188b87))) (q (q (w 0x207a2eac17b0452 0x32e2047c08f089e 0xb545374627842a 0x1c0e46b801e8d93) (w 0x179a38dc2fb1a3d 0x100c00f472b8366 0x8ce119801e8807 0x7a11cc239003d)) (q (w 0x16f400f45d38ba6 0x16fe2df801e8b7b 0x7a2e0c5c1003d 0x16a42eb44e189c2) (w 0x906120801e8baf 0x7a273c5a909cd 0x100400f43fd87fa 0x102e2d4840a8803))))))))) (q (q (q (q (q (q (q (q (w 0x7a204c409003d 0x8f400f4407880e 0x90e2d48242847b 0x7a2e8c5d1003d) (w 0x212400f423f847e 0x1cde4f5801e8e63 0x7a272c5a909c9 0x240c00f47519496)) (q (w 0x1dee517801e8ed3 0x7a3c7cb6f003d 0x204400f47a196da 0x1ec6591801e8f47) (w 0x7a3dfca49003d 0x19fc00f47cf95de 0x1f463f5801e8cff 0x7a3ebcbb3003d))) (q (q (w 0x2e7400f47db95e6 0x1c96392801e8fc3 0x7a3f2c809003d 0x16a45d047e9972a) (w 0x20262d48c6a8fd7 0x7a408cb85003d 0x318c00f48399892 0x21c6507801e9093)) (q (w 0x7a440ccc3003d 0x31f400f488997a6 0x22ee66f801e914b 0x332246bc5a919a1) (w 0x2a3400f48f98b52 0x2466671801e9207 0x7a493cb87003d 0x2ec400f492d9a92)))) (q (q (q (w 0x257e523801e927b 0x7a495c92b003d 0xae400f496b9a56 0x25be580801e8573) (w 0x7a4bdcbdf003d 0x20d400f46458c8a 0xab6156801e906b 0x7a0ebc1d7003d)) (q (w 0x36b400f498b98b6 0x272e6ed801e932b 0x7a4eac5a91ac1 0x17ec00f48a7914e) (w 0x275e5d2801e8bf7 0x7a4eccde9003d 0x1e4c00f49e99446 0xce019801e8f27))) (q (q (w 0x7a4f5cbcf003d 0x121400f49ed95b2 0x27d661b801e890b 0x7a11bc237003d) (w 0x305400f491d923a 0x177e2ef801e93ff 0x7a0d9c5a90365 0x28c400f4a0998ba)) (q (w 0x9662d48258941f 0x7a50ccd2f003d 0x16a46a04a1d9712 0x288e760801e943f) (w 0x7a515c5a91de9 0x304c00f48dd91ba 0x28c65d6801e945f 0x7a475c5a911d5))))) (q (q (q (q (w 0x3a2400f41af835e 0x1e263c4801e9473 0x7a14dc29b003d 0x231400f48c39186) (w 0x29065c8801e918b 0x7a42cc859003d 0x263c00f49fd93fa 0x291e6da801e931f)) (q (w 0x7a0e9c1d3003d 0x395400f48999132 0x806100801e9493 0x7a525cc19003d) (w 0x16a42744a739652 0x2a16690801e89d3 0x7a546c5a91e95 0xfe400f4a9b97ee))) (q (q (w 0x2a96675801e87f3 0x7a55acf55003d 0x148c00f4abb9ac6 0xcee19d801e8a47) (w 0x7a56ccc97003d 0x120400f41a18342 0x1b8e371801e8903 0x7a1b3c367003d)) (q (w 0x16a4395401f8b86 0x170e42187668b53 0x1cae7a485770abd 0x45c02180d70265) (w 0x267a421c11f0236 0x1641554adf808e 0x347a576cd1f0557 0x1643a14aef8fe2)))) (q (q (q (w 0x2bce2bd81ba95e3 0x3e450984870965 0x25a40f94487968e 0x121c43e844514b2) (w 0x235408f88d305de 0xb2c03b8631059a 0x19c2243c0a701c6 0x3b343078b2d12ae)) (q (w 0x234c3c586431dce 0x18c416680e31816 0x1a8468f87c9014e 0xbbc1658077090e) (w 0x121e07180a711a6 0x1543c58ce10c85 0x29c469823502c6 0x139c3e481a501c6))) (q (q (w 0xbaa338c4870356 0x1a8603c826101ee 0x69446a8671058e 0x19c624380e3014e) (w 0x168476684af0049 0x143c67083250b36 0x1543c5864316d2 0x19c41fd8077058e)) (q (w 0x28040f787c909ce 0x234c24381a50356 0x38c053811d0082 0x101c0d286a0804b) (w 0x9436082411022 0x9607180a711aa 0x108407b82610111 0x2262208079016e)))))) (q (q (q (q (q (w 0x347c3c585250c85 0x3de22385f8816f 0xb2c0f7850f1e1d 0xbbc203807709ce) (w 0x22416344218a6e 0x13543db8ecc890f 0x183c23289790296 0xf22257c447023e)) (q (w 0x7bc31884af1046 0x139c28782e902ca 0x110424382230482 0x2354469842113ca) (w 0x47401285370082 0x2c62210c0e3014e 0x2dc354448785de 0x1dc16382cd090e))) (q (q (w 0x235408f88d305de 0x38c053811d0a6e 0xf2414685e8816f 0x47422084470be6) (w 0x108405b80e30a2e 0x22205bc0a7004a 0x23541208811080e 0x25b41614089814e)) (q (w 0x8ec5cf828503de 0x47c5fd8e031c5e 0x2dc05388d5023a 0x3945c740b781c6) (w 0x1d5c2bd87648587 0x1e9422687b28793 0x20e04181048843 0x6a082c2d50c01)))) (q (q (q (w 0x1ca2257c6090afa 0x1d6a292c01b00b2 0x1b922f9c2ed00b2 0x1eb2338c7c10c82) (w 0x15c43a746a19aa6 0x343430546a98e9a 0x4f41e7472985da 0x1d74556875692db)) (q (w 0x243c68f4a018ece 0x2c262238ebc9603 0x1d2a58ece3b0e89 0x93c68f4b2395d6) (w 0x31cc39d4b2997a2 0x2d0e18d8df69677 0x2d6630081c30c3d 0x5b410b804103ed))) (q (q (w 0x1b2c090833e96cb 0xcfe03985be8243 0x48408f83851079 0xaa612d82a88243) (w 0x1baa41ec0750b7d 0x4843558bfb024e 0x2da614288f48243 0x1d325b5c4e11ab5)) (q (w 0x32ec2d34b6d998e 0x1141ee83b9106e 0x1d746f78846906f 0x4dc3ae4b6f8ed6) (w 0x6945264b7b8d9a 0x34b43d24b8582ae 0x1b9406787b2970f 0xf3c09e8f229713))))) (q (q (q (q (w 0x2e466c48d1e971f 0x4dc36e4b958036 0x1bc4954b978f72 0x1d24208c4110f26) (w 0x31944b2871e973b 0x1cfc4618d230056 0x107c192836b06de 0x16fc193834f049e)) (q (w 0x1cc375844512be 0xd8c32280e500da 0x100c3a484850912 0x111c0908b1c869f) (w 0xd7a38fc34f0922 0x257c5ce840314a2 0x1b44af435f8e3e 0xd436c48c38e3e))) (q (q (w 0xeb471d83c10072 0x1cf43838747074a 0xc9c1a784910242 0x138439f874b0afe) (w 0x1aac1b1835f0fa2 0x2e7405386eb013a 0x1c7c4af88c30e6e 0x124430140358e8a)) (q (w 0xccc5a486cb05b2 0x1c7c3e88b9d09c6 0x2a1201cc34f0e92 0x100c39d80390b8a) (w 0x3a1c01a871f12be 0xd7c38f895f006a 0xda41bf8b8a806b 0xeac4fd80170cba)))) (q (q (q (w 0x48439e87070fde 0xf142ba853708e6 0x18fc32f8a44802f 0x12e426a8381093a) (w 0x48439e87471dd2 0x22bc01a817f08e6 0x1d3c01a860f0ea6 0x2cea00bc745002e)) (q (w 0x5ca01cc74f0aea 0x1f3c4538565189a 0x2df4293832507fa 0xfdc3d181870072) (w 0xc9c195874b09c2 0xd40bf8749002e 0xe606b8930802f 0x102a0c3cae502c5))) (q (q (w 0x95c121434f882e 0xda62ba876686bf 0xdfe18f84f31619 0x1e4217dc2fb15e1) (w 0xe063c087831b4a 0xe963ab8e6f0ecd 0x2b821d5ce670d61 0x347c2c187910366)) (q (w 0x11dc1cf8ac4875b 0x15d43a7439f87de 0x127641d84e68817 0x12e63b386410dc1) (w 0x25621bfc4f106fd 0x44a2b2cb05089a 0x21ac3c141138082 0x1ef42ba8c728c7f))))))) (q (q (q (q (q (q (w 0x2dfc3e0465d8f06 0x18c40f7897c8cbf 0x2bfc68146d981c6 0x2db238fc78b0432) (w 0x245c18684bd14e2 0x23c46ca8a630ae2 0x27dc1b1830b059a 0x182c1108bb900b6)) (q (w 0x168c08f81fb073a 0x38c5688135046a 0x145c2798187031a 0x139c02381f70a1e) (w 0x22c5f8826e8b47 0x1d4c071811d15a2 0x1f461ce860b008e 0xebc0f4805f0295))) (q (q (w 0x215453180f90052 0x4d442b8a13091e 0x1c40b68ad114da 0x17e02380e3023a) (w 0x1a842b883ed0f75 0x17e42238d1f0a8a 0x21ae625894504c6 0x3b3434c820f1ba5)) (q (w 0xc2c435814305c6 0x1af2435c11f059a 0x1b62461c6bf0ae2 0x38c0b6860f10d6) (w 0x474045806f00be 0x11c0718ad1026a 0x1f44284839d0c16 0x1ef202fc5a302ca)))) (q (q (q (w 0x1af22d1cd7714d6 0x168c02b85711516 0xb3430882091a3e 0x47c5fd85a10922) (w 0x228c4da8a6316b6 0x19dc5688135046a 0x13cc0c38357064a 0x17c28682670716)) (q (w 0xe74305804709ce 0x61e0718c0a80bf 0x266c779859f1996 0x17e023805f0356) (w 0x139c0238e9903ed 0x5941378bfa8413 0x2fc41ce860b0412 0x3b3c04585db15a2))) (q (q (w 0x17c02380e3023a 0x182a02fc22b02fe 0x139c5e34209955a 0x17e21abc1ab0457) (w 0xcdc308831d0bae 0x3b6c0c6807f1486 0x38c67b8c0b1996 0x7cc02f837f178e)) (q (w 0xc1a03fc05f06ae 0x39b44ab85990936 0x58a0c6cd1f059a 0x7bc1bf8187830e) (w 0x1fe02f807f02da 0xaac1cd82ab0319 0x2a8415f807114fa 0x25a4171899b03ea))))) (q (q (q (q (w 0x38c08c811f059a 0x1ae20c6c05f1856 0xaae6578163146a 0x5b40fb871f1a3d) (w 0xbac0a082ab1de6 0x38c08c811f031a 0x636615805f059a 0x39b2155cc2b1a3d)) (q (w 0x16b411183ef14c6 0x25642e385390b5e 0xc1e4ac85c70c02 0x25642e385650bcd) (w 0xaac183874d129e 0xd5e36c883a860f 0xd5c0bf805f060d 0x2645f84307831a))) (q (q (w 0x23c42bd8c7a8737 0x4641cd8bb48a73 0xaac29c80d9023a 0x30ac36c81f703f6) (w 0x17c0c6830706ae 0x29f4576418d80fe 0x17c55080e300e2 0x6ac77981868557)) (q (w 0xaac307878a830f 0x17c0c6837f030e 0x127478f418780fe 0x17c03f818702e2) (w 0x251474888cc830f 0x1cbc00d80a5138a 0x61c29280e7102e 0x16602c87a8830f)))) (q (q (q (w 0x33ec2488c570d71 0xc8c3db805914c2 0x38bc316860b073a 0xbb43b084f51e16) (w 0x5840ad815f09e2 0x5840ad8c39119a 0x347c02ccd4302be 0x13dc27887d6831b)) (q (w 0x1f24785801a8557 0x13d427885790b02 0x68e0de81a2860f 0x1f221abc2d51631) (w 0x15d42b88787166e 0xdfe19184f10f9a 0xe6e27a84f11311 0x24437d892f0d71))) (q (q (w 0x1b6c136889d0116 0x183c6068e3914d6 0x231411187b700b2 0x5840af88bb0c5a) (w 0x13dc481874902b6 0xe6c3c3449d89e2 0x63425785830f92 0x14e602c839b8036)) (q (w 0x220c68e83071a3d 0x13cc27885390b33 0x5840af815b00b2 0x2ef471c85e68a73) (w 0xc1c2bd87c50f0e 0x13c478587c9031a 0x1f5402c84f509e6 0x584606849d11f2)))))) (q (q (q (q (q (w 0xe6c0af853902b6 0x1a621cdc60f00b2 0x1640fd821b1b32 0x2a4c71c449d8f6e) (w 0xf9468f85e7060e 0x5840ad8323063e 0xc1e3ea805902be 0xc1c1ee8af50f0d)) (q (w 0x12742d3860f11f2 0xe6c3d4805909e6 0x1f240b0815f02b6 0xc1e27a84f11e16) (w 0x9a4183860f1819 0xc1e0af816102b6 0x13c418385990e91 0x57c0ad805909e6))) (q (q (w 0x38e45df430782c2 0x160c3c38a930c5a 0x1f142868327031a 0x57c0ad84f102c2) (w 0x353402c801b09e6 0x6c1cd87a90c1e 0x13c43eb8059060e 0x504445430789ee)) (q (w 0x35436d86b90df6 0x2a0452a8c790192 0xd8c1b887a9092e 0x15fc3e48787098e) (w 0x1edc02c84f10af2 0x31cc0b0815b05aa 0x183c3ea83070ec2 0x6c6558f46863f)))) (q (q (q (w 0x13d4278831f0647 0x57c183876100b2 0x16427a8322863f 0x13c40af83070ec2) (w 0x303413582aa8647 0x59419188830e92 0x183c18f87c50a1e 0xc1c3b084f309e2)) (q (w 0x9ae0b0815f02b6 0xc1e146844d1671 0x34742b98c730ec1 0x1f340b0815b02be) (w 0x173400d431f84d6 0xc8e13587cd00b2 0x25c36d8f250df5 0x18b41388ad30116))) (q (q (w 0x15d43d487871526 0x1d24114818d06fe 0x143c0b283231106 0x1f3402c84f309e2) (w 0x57c0ad876104d6 0x56e18f84f902c2 0xaaa0afc6190f91 0xdfc68f415b82b6)) (q (w 0x6a0b0c26b00b2 0x13d42788f0b0ffe 0x9ac3e687b700b2 0x57c0b087a902b6) (w 0x16613587cd00b2 0xc2a0adceb30f71 0x15cc3d5415f8fda 0x36943dc41618f5e))))) (q (q (q (q (w 0x155a0c6c7ab0fba 0x117c417426b9b06 0x1d12155c0590872 0xeb4090831f97c6) (w 0x31da17dc2fb0756 0xc92191c7ad1b92 0x164409432580b2 0xe6e02c887686ff)) (q (w 0x1e3a1d5c059087d 0x1640b143ad80b2 0xf9602c8b9282c7 0x2d2221cc0590fe9) (w 0x1645cc443f80b2 0x131e02c899e893b 0x26da278c05911b1 0x1644f844f380b2))) (q (q (w 0x13de02c898289eb 0x23ea29cc05916c5 0x164495459980b2 0x168602c86888b3f) (w 0x27a20f1c05903c5 0x16439a45a380b2 0x8de02c82368b9b 0x31ba316c0591239)) (q (w 0x1644dc468980b2 0x1ae602c8e628d33 0x3b3236cc0591439 0x16476b46db80b2) (w 0x71e02c81c68df7 0x20ca1aec05906b9 0x164117471f80b2 0x1cbe02c8f16845f)))) (q (q (q (w 0x2f22027c059009d 0x16476d473580b2 0x1d8602c8c108e93 0x292a3c3c05918fd) (w 0x1640df478f80b2 0x1ea602c8b5a837f 0x12023dbc0591e65 0x16400f448180b2)) (q (w 0x1f1602c8cf8803f 0xb0a3e4c05915bd 0x16474242c380b2 0x16602c84108f9b) (w 0x31ca208c25510e1 0x31cc3ae47d1922a 0x12bc2c08d9c8fab 0x218a332c6650036))) (q (q (w 0x25c58f47d780ba 0xc5450647f58ede 0x12bc4b047ff8626 0x1d5418a831115ba) (w 0x1df427787729027 0x1bbc04b8b06902f 0x1f2605387c8905f 0x152419c60f0ef9)) (q (w 0x1bba02ac76d0af6 0x21ae188830f144e 0xc4c1888aa30ee1 0x231633185be90ef) (w 0x3a432284091022 0x904307877310ee 0x183c3ff877c919b 0x1dc2466c8cd11b3)))))))) (q (q (q (q (q (q (q (w 0x39436787730c82 0x234c08d86af0282 0x1d54189808b0122 0x1544668813008e) (w 0x1dc2417c82f160e 0xdfc1ea8c8b1d56 0x23c632a83130622 0x183c27585e90ef9)) (q (w 0x3adc3478225040e 0xc5c38580451dee 0x111c40984f90b0e 0x23c4357828b0caa) (w 0x23343aa882f0ede 0xcd43b9873300aa 0x1abc0938655088e 0x1d54417876f11e2))) (q (q (w 0x1bba093c055119a 0x20bc3b781270f92 0x15602a88cd1026 0xe9a093c7f50ddd) (w 0x10fc7074317878e 0x3ae428f8754874f 0x1384564878e89d7 0x1cce54a81e28e17)) (q (w 0x204e18983151345 0x20be18983111d55 0x22ec19284230901 0x120627087a116fa) (w 0x1e86188830f144d 0xdc432a83350e65 0x1e863d0876c8e67 0xc4c187860f102d)))) (q (q (q (w 0x1dca45dc76f102f 0x233618983111546 0x138402c88f18ee2 0x236445d80550eee) (w 0x22ee22389fe80ab 0x13ae2c084eb0e45 0x29743b8809d12bd 0x22ec377812f09d6)) (q (w 0x1df4223845b0d5e 0x10fa275c7730c1e 0x100c1b8882713f2 0x1bbc593868e9177) (w 0x38ec097813f12da 0x1db445d8771092e 0x347c2c0857f0e46 0x1dcc2758a6b0d9e))) (q (q (w 0x297402c877089d7 0x13ac3bb84e30af2 0x1dba46cc7730eea 0xa343ff88d909de) (w 0x183c177877d0ee6 0x15602a8313061e 0x13be189830f09dd 0x1bba3ffc82f0ddd)) (q (w 0xc44417847d1d4a 0x145c4ee447d8626 0x1c8c2bb871a905f 0x1fba38dc0550ef2) (w 0x132246cc311061e 0x15cc7a048f989c2 0x23ee02a87790eea 0x1dca481cd590ee9))))) (q (q (q (q (w 0x1db4188830f0fde 0x1fbe02a877911f6 0x234c038806f11b9 0x1bc23e877091f7) (w 0x101c3fa447d93a6 0x1fd423e85888feb 0x138452488fb0dde 0x1fbc2ba876d0e36)) (q (w 0x1543bc85710eee 0x11f61778d1f1026 0x1db40718941024d 0x16cc1118bf30aea) (w 0xc4c18a87ef16d6 0xbbc68f85710eee 0x11f43aa80550ef2 0x138402c40558e36))) (q (q (w 0x11f627089d6824f 0x19fe33f855912b9 0x15439e88d9035d 0x11f43bb471b8ee6) (w 0x15439e8d1f0ae2 0x1c6c3aa82ed1206 0xa64275471b8ef2 0xf941bf877d0d5e)) (q (w 0x12044fe836f0eea 0x13ae242871b1a86 0x263c05482011059 0x80602a873d09d6) (w 0x37c2238ab10d9d 0x15439e82470b46 0x80610084910ee6 0x36c2238a6b0d9d)))) (q (q (q (w 0x804055859f12be 0x8063b980550e7a 0x1c6a275c4ef1065 0x806100876f102e) (w 0x332a2d1c5671341 0x1c6e2d185570a7e 0x23c23f7c21903ed 0x111c0f642018402)) (q (w 0x50c34783c71586 0x1cf40558117023e 0x7b639080d700aa 0x1ccc32a8e8b0ee1) (w 0x16043bb87790eea 0x11c39184af0aee 0x1c8418b876c8e43 0x47c0a1868f03da))) (q (q (w 0x35c43681170056 0x1cf4188830f0156 0x324c39e41ed80aa 0x113c217431180aa) (w 0xc3c18881410d5e 0x1dcc0f6876f0626 0x113c67d86ae83db 0x15439e82ed0eaa)) (q (w 0x1d54717876f18a6 0xc4c18782ed0c16 0x1dcc68f80550e7a 0x1db439084c68623) (w 0x2ac45687230b06 0x1de218bc0550e7a 0x13ae391857709d6 0x1dbc27580a51159)))))) (q (q (q (q (q (w 0x7b43678137062e 0xc443b980550e7a 0x9e414e86d2862f 0x20a4642877c84f3) (w 0x1de40f6877304f2 0x294023811b0ae6 0x15439e85810e46 0x7b6188857f0eda)) (q (w 0x7b434482191af1 0x1ddc3b68723008e 0x15e42bf85810ef2 0xc4402a873d0ae6) (w 0x7b418b877483db 0x1c8c2bb877883db 0x1abc15289bf0c1e 0x13bc045844f0efa))) (q (q (w 0xc3c3b78b1f085e 0x9e602a873d0626 0xc4c18a826503d9 0x2e43be41ed8402) (w 0x15cc3bc87730c1e 0xc3e02a873d0eea 0x347a188c1ed1add 0xc3e0f68d43061e)) (q (w 0x9e218bc1ed0ffd 0xc442bb87790e66 0xc3c3b983170ee2 0x7b437787a10eaa) (w 0x7b60f6886a862f 0x10be32a84391135 0x2e7c44f891b0e5d 0x15439e89d319de)))) (q (q (q (w 0x7b43b680e906e2 0xc5e3b98877062e 0x1db44668f4d0ee1 0xc420f6c31703da) (w 0x76c0f68777095e 0xc4c18a826483db 0x2a413c42018402 0x1cf43b98201115a)) (q (w 0xc3c0f6872300aa 0x3a473040558622 0xcc41b6832483db 0x9962b88eee8403) (w 0x8da13cc16d0fdd 0xa740b1430f8b72 0xc4e23f85988623 0x3bcc5af8c0b02c5))) (q (q (w 0x101c22043158356 0x113e1b88736862f 0x1662040c3fb0101 0x10b220cc4ad0832) (w 0x1d72216c2cd13d6 0x1bdc34b87bd0b92 0x13ae48b8b8a895b 0x1f9a277cae70e89)) (q (w 0x2ef22dcc7e30c32 0x37021adc65506b6 0x27bc08745c98152 0xfc2087c0a501ae) (w 0x20bc2de41318262 0xfe41d643f1945e 0xcea1fcc4e1080e 0xcee1fc8317080e))))) (q (q (q (q (w 0xfe63c68dc3107d 0x1ef22dec1db1999 0x111c1bf8a871b36 0x1afc0bf8e05066a) (w 0x1d3c045808d012e 0x1a3c59e88f48d1f 0x1d3c0ed84d1121e 0x1962268c7971c22)) (q (w 0x173c2ff46598286 0x37c457383450892 0x148a2e7c055092e 0x102453e468f89c2) (w 0x1cec70e8d428d5f 0x1b3e2f982ef05da 0x21946a180e50d05 0x1b4c43c868c8da7))) (q (q (w 0x47c3ae84330116 0x182c17687630656 0x1b3c39482ed0eb6 0x182c1ce8c8c8da7) (w 0xbbc176873b1a86 0xf1c42884288ddf 0x1a34015875d1c32 0x18240728683023a)) (q (w 0x5fc36988650c16 0xbbc176873b0dde 0x38643ae44299a86 0x1b4c6a18429013e) (w 0xbb439d86ef02fe 0x822214c5f305de 0xbb478e82ed1c32 0x1cec21487b08413)))) (q (q (q (w 0x10a66a182ef05da 0x1bbc21481c10411 0xbb43ae86cf023e 0x70405c876a8383) (w 0xbbc176873b0eba 0x1d7424888c88383 0x394434188570d1a 0x350c2f980a501ca)) (q (w 0x7040b886cf023e 0x219417782ed0e76 0x8261518a7a8383 0x350c590823b0381) (w 0x350c07181c085db 0x7041138d428853 0x17ce16581c0844f 0x9dc13981e11a85))) (q (q (w 0x10a40e082ed044e 0x298c0e4872e83c3 0x9cc0f085f30a4a 0x350c1768429044e) (w 0xbbc5fd81c105e2 0x78676981c19a86 0x1e6a113c1c11a3d 0x8645fe427386f2)) (q (w 0x136417b427782ae 0x9b2176c8110c62 0x210471d426d8382 0x1954232872c85df) (w 0xb940d4863085e3 0x3bcc515804a85ef 0x14961b789a68853 0xdb444d8447099d))))))) (q (q (q (w 0x1ebc3de84970caa 0x365430244cf8a4a 0x30141c484ec8a4b 0x365438c852501e2) (w 0x3c1c370892302f6 0x3c1c29281c30382 0x22b400d40f18382 0x1b8448887008713)) (q (w 0x1acc38045258ece 0x37c29245f38dc2 0x18263a780e501d2 0x1d9c06482b7044d) (w 0x39468580e90b86 0x182e0e0801b01be 0x1ef43e5871901dd 0x1fc4413849100aa))) (w 0x32456a82271616 0x3a43b380e500ea 0x341c0df0dc2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950939722104838),(3,98531217830747915955060808),(6,1277980),(8,13557268573),(9,144295011542321845755503972437659415166993),(11,581898014015761143379503005719),(12,17614299333681138956279336915538657320),(13,11677450286),(15,9150643533480057020530),(18,7932942221043364085815),(24,8855148803294063091727),(25,995415378846400626),(26,986406528108871734),(28,118208171581593),(39,8892285521559649763471),(42,67),(43,508967786962714673),(44,124259512541298),(46,6899870500373311791134),(47,571992983318989385529126281331),(48,72845455256526777952116878),(63,571992982581065577735075782771),(64,7933059316282608001174),(65,8117414168678488031372),(68,968376734893424754),(71,4095614081361433059353),(89,69823841746828046554751146),(90,4464548962835020308511),(91,118210050777247),(92,126456119107681),(95,1116995523670302840),(98,7969808679346279465096),(104,117570471193471488694116358),(117,436899746691670033),(119,2028481148540517493253328098009114),(120,72541305065490186418520090),(121,86871888756769),(122,113260167282721),(123,1121530463204606041),(125,1121523314097250473),(130,7785513019),(133,9150621008333282426977),(134,1085494517682487497),(135,927842140230508701),(136,32439284441130),(137,6457076582811759198353),(144,12214255649),(146,86871620321313),(147,1058472920723677298),(149,9150517408498885935224),(150,131957100101662),(152,32439351353369),(153,10470162465),(154,113811198836895),(156,30789479899153),(167,34456821090472030252384262),(170,14905419600110310195234),(173,128658296397920),(175,8855220860884745682976),(176,1080990369036755034),(177,12081004712),(185,1040455772025569454),(186,119857237205085),(191,1753174),(192,74962034730104752700743831),(195,69823362131476081516896302),(197,1117021358502322235),(198,9150621008327846060064),(199,1117021362931564657),(200,614090803631881119930512515220),(201,164715941687857759844141345918672297205794),(202,8892371075658583056529),(204,64469890545049873853869430322393038882),(206,1116992773347041312),(207,10469253151),(208,7748465774756885626994),(209,10994750418568285085706),(215,102816619053134),(216,1080977170468036632),(217,1117005965138223182),(220,1121523315976298665),(221,901211),(223,8523364149783822516369),(224,63),(226,279256165400182801),(227,98967926169768),(229,1040432681274695731),(230,62567150477271541508997142),(232,129206173704365),(233,842273747243212914),(234,9150643509288452178040),(235,927828392308236318),(236,8892389092256384262289),(240,843855),(241,1085484072322023622),(242,1080993118353195178),(246,1058466321506164911),(256,8671010162719537586375),(258,1035927976296177703),(260,136901480013993),(262,8670811983992618975386),(264,1121496924475826326),(275,110),(277,8634116675671562698867),(278,1378164162030895155),(279,72844680538322124993282214),(281,100617462112370),(283,6936818041063652671602),(284,12148170866),(286,102816619585650),(287,12282388594),(288,12550824050),(289,837769598330101875),(291,118761685704818),(292,282280554353321082217820389410),(294,117112015798416),(295,119309226336310),(296,8670811985640677687342),(297,2434171435411844410366175868420162),(300,75264487744112170787610739),(302,131953543487632),(306,62129588068383),(307,936862535235526815),(309,8670987621623938113618),(310,30790016974870),(313,1035945572240769113),(314,1080966727188471920),(315,72846414752957380297089193),(316,1085494515534733454),(317,103916131229862),(327,4464575970687882436630),(330,788217906391629969),(333,842273745968218226),(340,1116996623853338792),(341,8006855315719552426126),(342,9187537021625127215218),(345,32989308665898),(346,1121524415823536303),(347,4095447432779910086682),(348,16375799922),(350,7584145467),(353,1040451924875534486),(363,1080983764853260320),(371,614082943769122485350106357847),(372,1044962122311000233),(374,56826413297785961519571018),(375,72543592659917008878108704),(376,8855477611153751400601),(377,69521130730622216419066004),(378,396364601467789343),(379,129205167038621),(380,50031738896415),(381,5030577385829137700545378296455215),(382,252231818252902422),(383,5301985311),(384,1035941176476033082),(387,36574175444400187665473568),(391,562081301574764766021884788850),(392,833266547921584281),(393,8154447287109207810198),(394,1058448728514576526),(395,118761685434482),(396,14794739153262386675778),(399,981884780230918176),(401,8634058069495463477280),(402,14228750536),(404,436896997912944662),(406,136903627759817),(413,1058472920454709362),(415,134154512719986),(423,981904030141407347),(424,100615985537177),(425,1053921485226065969),(426,1058466323519627465),(427,544969643732164640),(428,69823399137573463825432678),(429,1040455773166624969),(430,66800678634040638034854036),(431,851282596369686643),(434,896264160105914399),(435,1080988718964031599),(436,1080966172600033338),(442,6936818032816577257612),(443,70730646931632093518160014),(444,1035911484024758359),(445,8043600137797717377053),(447,119311441690777),(448,9150566958534241140768),(450,87971601817753),(451,277331515939638287204440408098),(452,8523220018652223356974),(453,113813212414094),(460,119861063303371),(461,995413729243439254),(463,284759760306214500685453123663),(465,33551049193585627596275734),(466,1080977172749336634),(467,8080574727575089422484),(468,66196436950026726450782222),(469,968389382297403545),(470,9150643533480191475826),(481,4464630029826665177143),(484,1053955574985515066),(487,10200817688),(495,72845344589573134576918664),(498,136903762043084),(502,4243188036150737166358),(504,581901642268941527355403157560),(505,34458075595187426402336840),(506,1522279352254496851),(507,1058472919313989746),(508,614090802635603750486079299616),(510,120410819158130),(512,14295916658),(513,120410953375858),(515,14430134386),(516,14698569842),(517,1080963973576777782),(519,8855473083357954695207),(520,1117016964818444402),(521,10671595673),(524,995415378846384278),(525,114905475416096),(528,1117012560395837527),(531,1058466322915647630),(532,581897712522198554209873543283),(534,102811988394045),(535,1040453024387555530),(536,48384350765078),(537,48384350666774),(538,65894058065259277062504479),(540,14832836817),(543,121510733349021),(551,8670956121173276180594),(552,4464630029828476837910),(564,1080993118353580239),(565,1117012018962522312),(566,119311374590104),(567,136355885293757),(571,50583642456138),(572,50583642456090),(573,50583642390554),(574,1058472920723415154),(576,8892389116448727556210),(577,1035941174194331672),(578,990912328974811250),(579,66524480462880),(582,990912328840593562),(590,136903761952921),(598,1080966175754682464),(599,11677851755),(600,72544220164525770350887084),(602,896269657999597593),(603,977334451628072992),(604,72542412068296291466829906),(605,436899197002973215),(606,517964540790104138),(607,8634058124470977789978),(608,50033282244637),(609,463918595744325646),(610,55011437963718945912832032),(611,1040449725315334286),(612,8523413693780991590574),(614,74962255901846712630304800),(615,594282251772249041202503442544),(616,5030631855493097532008006246727711),(617,33551270577037458050121754),(618,53332220182560),(621,194620672491619),(622,842266592967852064),(623,194621209395299),(624,129208120270962),(625,15705358563),(626,15436898419),(627,15705333875),(628,119861129666661),(629,8043483039808151478304),(630,277331515939561726010775109666),(631,819705165866516512),(632,986402131404865678),(633,8523382168583801094294),(634,977399330801049742),(635,132505379938511),(637,1085494518957351078),(640,833213763510747167),(641,8855256894083166822423),(653,9150666051479267631279),(654,10201727009),(655,3959881760),(656,13282160193960348811304),(657,136354610241650),(658,72542412077327681185513527),(661,1053962723153830042),(664,74961444137018329305636886),(665,1117020816129196200),(666,63225878470682),(668,121510599155912),(671,1085468127255675049),(673,436899197539835933),(674,594277112029450982444673728599),(681,8670987641972487217325),(687,8855419001678512980000),(688,8855274911783164182555),(689,13429734148749316948012),(690,9150639016129889771607),(692,1058458625931321514),(693,8892375592454766067885),(694,118209782366374),(695,131957301805228),(706,118478862892864009660907566),(708,124258908258418),(709,8892393607402762928297),(711,62129588420650),(712,36574175444400737421295648),(713,1053944579802652841),(714,1085496716705767594),(715,1085496717511073962),(716,995413729243398294),(719,986406526230118514),(720,986399382491603098),(721,1085496716369977517),(722,120410952958111),(724,74961001419664159903694904),(728,752133577055289366),(730,544998783407841367),(731,136353804386393),(732,1117024664687673406),(733,544988884380098577),(734,16108011567),(735,134154512908402),(736,1099002567986659442),(737,1080966175620202557),(740,1040451924875927735),(741,7785381947),(742,8670956116774760267930),(743,506360102710765232796909331977551867183136),(744,136905641074802),(745,136905640812658),(746,2332739577933629964770504813715502),(747,134704402956403),(748,136355885293748),(750,4464630037525796954194),(751,1053945128820097138),(752,986399375578824736),(760,1040455772025569327),(761,8855148809891132956722),(765,9150580471538589622386),(766,66524413354016),(767,2353036844632617677339224235900994),(771,1085496717980688557),(772,8855423543764939858032),(773,1080984318770372720),(774,131951865233441),(777,1751936541212622854),(778,1035945575932575886),(779,14315123789751604543522),(780,7584178238),(781,136129065463174158265326177157794008154129),(782,1842008533760032774),(783,15089887040847405711394),(787,1085496714558021798),(788,14647165183078376472610),(789,14499591248083033849922),(790,69823546729544850863652978),(791,119687788712478638835613742),(792,12617998506),(793,11031603344631304355874),(794,1116979579207491614),(795,2028481148842970340620963707944994),(796,2271877479334687806636249575604240),(797,66526963752989),(798,3186995),(799,963883580156223566),(800,436899197137412125),(801,128658297176175),(802,120960977428594),(803,136355079839911),(804,8670956116767847153696),(805,3187043),(806,436896998114123801),(807,3187015),(808,14942313105852063088706),(809,123314123386405015691821122),(810,127008090284239),(811,262473514573395310948597170186),(812,716158662482206862),(813,20106926473090275236347991073147420706),(814,131955220545595),(815,136354072559709),(816,3318099),(817,136355885326525),(818,783713204232380446),(819,508960089509019662),(821,128107668250680),(824,9150287688078612643899),(826,414381198463688735),(827,1053962173465280654),(828,396364600662482975),(830,117570471175457090184601610),(831,8671010157215737413691),(832,963870386419859479),(833,1080990369104224368),(834,8523229028602338467990),(836,8892389088408227872910),(839,1117021915708088434),(841,16443482172),(844,132505379938449),(848,1080992568060010586),(850,120407194804369),(852,1080992565644091446),(855,1053962723153625202),(857,32438948716573),(860,4482848325663525781442146834940040),(864,102815746965618),(867,85772242960417),(868,517967289568944159),(876,1121520563573293170),(877,103916399558813),(881,136354609979506),(884,1053968771004096598),(893,995414828620832910),(897,1062978720179241074),(901,8892389116448593272946),(903,517946946456313882),(909,72846451511323793389117610),(911,116562259992721),(914,972895730905194610),(915,66524413165593),(917,72543592795024447339094048),(918,9150666051479267893455),(919,842274846687944858),(920,103366643671154),(921,8892389116448727556303),(922,1067469673812541582),(924,594267439737468362618969743410),(928,136350046027809),(932,132503232192687),(936,1017933926604423282),(940,963872582959571002),(944,8523382166934332252302),(948,1117016966630621298),(957,842273746773524594),(963,1058466322848104590),(964,810745801005662322),(965,131957100494959),(967,1058472920589369458),(969,15167873138),(972,62126366777376),(977,1058473471284658290),(980,120410819068061),(984,101167351980146),(987,1058466323519627468),(991,124259646742642),(994,1121523315238363340),(996,1040449725315539103),(998,7933018773990558343304),(999,124259109585010),(1000,128654538178619),(1002,12483149920),(1003,842269348189184030),(1005,69520134538887693346340978),(1008,120410080764018),(1010,120960977182834),(1012,1121520564580032626),(1013,134704403030131),(1014,131953073455153),(1016,131956832059503),(1017,1035906536960811024),(1019,113813011112078),(1020,131956831797359),(1021,30789479956497),(1022,3800470679781707800623),(1024,1117019161626460249),(1025,12349530278),(1026,1117024659184681049),(1027,12617998487),(1028,134705007009907),(1029,1058459725644292241),(1030,66528238960695),(1031,837722313356206107),(1032,103366643630194),(1034,544999334170386520),(1036,8855495625550381531290),(1037,66528238829623),(1038,436897547735531551),(1039,33551270559020860517376022),(1040,8855148803293056737310),(1041,66524144877606),(1042,12415623200),(1043,1058466873409683663),(1044,824254950284402785),(1045,100616455323807),(1046,1035948325248549047),(1048,8670987648019868508330),(1050,101167351930994),(1051,596757828733772546724802691217),(1052,134153036587122),(1053,1058448728514674830),(1054,134152365236338),(1056,8855419025868775497821),(1057,113810125013025),(1058,10738720910),(1059,544999333096513592),(1060,1058472920589344882),(1061,101712946692184),(1062,8634058125027579388063),(1063,128101225758808),(1065,131956831281259),(1066,986391134678106271),(1067,120960977617055),(1068,8523287577596651708530),(1069,1040440377856114857),(1070,7969822188495894134929),(1071,279256165937053721),(1072,72544182757539843632652302),(1073,10604380193),(1075,74961001577306090384318496),(1076,299615645720150700367336964113),(1078,968374535870169230),(1079,65289410557456870878118033),(1080,1117016964818419826),(1081,136355885252793),(1082,62125561430054),(1085,126457662128175),(1086,8670987648019868377263),(1087,53330273828895),(1088,9150602976892477169778),(1089,1044962122311065775),(1090,32988570320927),(1091,1058470170803519662),(1092,1117016964482875506),(1093,932341340871843994),(1094,102816753819818),(1095,32989308649504),(1096,436899746758787103),(1097,8486466153638326837385),(1098,120407261962393),(1099,8080583733670604152890),(1100,513463689941573663),(1101,1040449725382910154),(1102,391843957598208031),(1103,14161477815),(1104,5755929149780653727803),(1105,120410684514446),(1106,71032952232058840738758770),(1107,1099007517198532722),(1108,517972787932479526),(1109,34760712756848120325087279),(1110,1040432131183337622),(1111,1117010367546597430),(1112,136351656443961),(1113,932341891634380959),(1114,1080977170870689822),(1115,13282155690358707970088),(1116,103366643802285),(1117,72846451587902581052252274),(1118,87971601793177),(1119,102815075917977),(1120,7600770169994171777056),(1121,1080992563630825496),(1122,9150580471538992431218),(1123,986391133402873998),(1125,120411020517526),(1127,1062978718233223343),(1128,131957099716687),(1129,932341340804694166),(1130,118210050654367),(1131,1080930438875078768),(1133,15637545097),(1134,1058472920119394418),(1135,517964540790104090),(1136,1085494517078286505),(1137,7674777888649368551568),(1138,1080992564033478686),(1139,1040432130981970062),(1140,1035941174596984862),(1141,569518308771591425298082021398),(1142,1053955573106466846),(1143,15089945614031377539106),(1145,968376734893449369),(1146,30789547065375),(1147,1842027227269890082),(1148,71032915266509249380204658),(1149,71032915230462858631528562),(1150,1053968764360220768),(1151,103915862761628),(1152,279253416822382614),(1154,118761685950647),(1155,14430150809),(1156,131957099716711),(1157,12282405017),(1158,102816686727321),(1159,131957100232815),(1160,517946396431867933),(1161,128650310320175),(1162,128654538301536),(1163,14631010397),(1164,846779546565165170),(1165,129206173802669),(1167,66528171720760),(1168,4464503913093844484121),(1169,34088618819613),(1170,1053945129088696474),(1171,842274297670320242),(1172,544998783340470301),(1174,1098993770350174322),(1175,986375740105891990),(1176,968361341596418201),(1177,995399433578709153),(1178,544988887064903712),(1179,7785422877),(1180,116006262300770),(1181,544999333096251417),(1182,1121511768487010418),(1183,87971601817750),(1184,127008023109787),(1185,130307833036989),(1186,102816753819802),(1187,8080367509760595648534),(1188,6862832853051513225232),(1189,1116979576859156510),(1190,55616786528941771532173456),(1191,1117021357562339383),(1192,72543592659917008878043168),(1193,828762947891413043),(1194,517963988886544413),(1195,66528171753532),(1196,1117021364273741935),(1197,544998782333837367),(1198,7248511035),(1199,986407080079573106),(1201,7181131823),(1202,1053944579131490446),(1203,986400482137440410),(1205,1017916332539568242),(1207,6567554351181762887706),(1208,103366643630231),(1209,136349642858551),(1210,4243246591742992531498),(1211,50032745603101),(1212,131955220938833),(1213,1058472919582457970),(1215,544999332492271641),(1216,963836847220981792),(1218,463901001343385614),(1219,65288783368158364753363089),(1221,1080950779638833182),(1222,1040455773166624934),(1223,1053960524197716082),(1224,9150666051479267647654),(1225,66524144861216),(1226,1080988716816547951),(1227,128653061865505),(1228,32439351369757),(1229,1058448728581857422),(1230,118208238706845),(1234,120410617757855),(1235,120410953302203),(1236,131956831666206),(1237,1053962723153674399),(1238,463901001410535438),(1239,252231819058208793),(1240,66528171753531),(1241,508960090112655377),(1242,120960977617083),(1245,103915594293390),(1246,96218677321870),(1247,1040432681274695830),(1248,1085481321395208337),(1249,522480784801194034),(1251,508936997617008665),(1252,97310537416735),(1253,1058472919582482546),(1254,134698295296056),(1255,53332421574685),(1256,1116980129165148250),(1257,1058466323049865370),(1258,9150566931048329642044),(1259,124259512279154),(1260,118209849516146),(1261,131951059410991),(1263,129207382008015),(1264,14765744330),(1265,119305132736568),(1266,1035946125889749142),(1267,118210788810902),(1269,103366643654770),(1270,1017932277471658098),(1271,100615985537169),(1273,7382769695),(1274,846779546565058674),(1275,936862535503962271),(1279,118761685508210),(1280,8855364999164310536224),(1281,118211594494102),(1282,932345739924988058),(1283,752135226322731030),(1284,120960977199218),(1285,544998782669348889),(1287,842273747041992818),(1288,136351858401432),(1289,120410617782426),(1290,1053959970750283865),(1291,66528171851832),(1292,1121511768352768114),(1293,4280162589091381600311),(1295,571992983282041853086264336499),(1296,932356186829086879),(1297,1121499123700424818),(1298,15906595021),(1300,6752183903911109984282),(1302,70730646931632093517963423),(1303,1058473471284396146),(1304,846779546565034098),(1305,16442425404),(1306,544969643799085081),(1307,1080992565912526906),(1308,6567554350629926445082),(1309,544998783340478493),(1310,127008761258150),(1311,1058472916629209118),(1312,1121520566325100658),(1313,119311374598343),(1315,124259243876466),(1316,129208119681138),(1318,8486322025807343861928),(1319,1058466322915647686),(1321,1080990919330308294),(1323,927827290380279867),(1324,124807925784691),(1325,7583686687),(1326,60479649833022),(1327,127007620407462),(1329,986391685037965471),(1330,53331682918429),(1331,8670992143371883397274),(1332,3959816224),(1333,6510280733),(1335,4243188036148857888799),(1336,981868287690743863),(1337,1040449725315407986),(1338,4058765635258407313450),(1339,134702725243050),(1340,69520835506141545387188306),(1342,1053962723422486682),(1343,1040449725517127830),(1344,53332421459994),(1345,8892389116998953074861),(1346,134154512687218),(1347,1058460275534569670),(1348,788217356233130129),(1349,30239791251481),(1350,8375664083211111284851),(1351,986376289995956366),(1352,436896997308817433),(1355,544965794635972625),(1356,1085494518957400233),(1357,1058448728514576498),(1358,9150422813659686715424),(1359,129207382008013),(1362,1040432130981847154),(1363,63778922963035),(1364,53332219789341),(1365,680106769611423799),(1367,297140974714950986839901093940),(1369,436899197539835929),(1370,136903627563122),(1371,73752592536779443454320793),(1372,109962371203209),(1373,124257364795506),(1374,14497276083),(1375,436897548205604886),(1376,87421510402081),(1379,8597218666330316988586),(1380,1085496717980852429),(1381,8486488679886492393677),(1382,4243016880121228550169),(1383,3959832618),(1384,102815008759950),(1385,50031738896413),(1386,10604478497),(1387,118761685950623),(1388,100616455315570),(1389,129207314800733),(1393,98417029406874),(1395,53332421574688),(1396,119303521927200),(1397,4243215057748501389391),(1399,131956832059454),(1401,7181393999),(1403,101708986810400),(1404,65289705903524282327285908),(1405,936862535235526801),(1406,11878752288),(1408,131957100232766),(1409,1085463728604979342),(1410,128656685785184),(1412,121510598287392),(1413,131957100691567),(1415,436899747497394202),(1416,7181295678),(1417,409860004838113311),(1418,1121523315976560841),(1419,927841586246377526),(1421,136355885252797),(1425,569507428439228404984684601398),(1426,85772108693537),(1427,968370137823649937),(1428,14564114486),(1429,7969961801733878521992),(1430,115459191160925),(1431,66528171745309),(1432,100616052662426),(1433,1080993118353596618),(1434,1058442131310518414),(1435,8855495625552529318092),(1436,4169401058204886433824),(1437,102266796097590),(1439,9150404794860983148576),(1440,120960977641626),(1441,136354006147224),(1442,8597025012095827361942),(1443,120960977658043),(1445,534850550051423518200377278608),(1446,481935193277063238),(1447,8855270421928506237040),(1448,118207567044691),(1449,436899746691678225),(1450,14430118089),(1451,118209849516210),(1452,1012670014673828948423693631522),(1454,128107668250740),(1455,842269349196808334),(1456,124802287943730),(1458,1040427732532715665),(1459,1116992773615460380),(1460,101708047056927),(1461,8855495628299160641650),(1463,9150422830153971982394),(1464,824258249557745814),(1465,116004383023126),(1466,7748434238013682426006),(1467,101167351947414),(1468,121504155983932),(1469,102265050841121),(1471,1117012562409168989),(1472,517963990765748250),(1473,127008090284233),(1474,8486344547104082747565),(1475,981870487116668955),(1476,9150566931048664883227),(1478,544988887332945945),(1479,10470228001),(1480,131955220267055),(1482,131955221184574),(1483,126454307012641),(1485,109412682432649),(1487,102816619479190),(1489,6752310054178901164064),(1491,64987511270063823201181838),(1492,9150566911255912316960),(1493,65893172495472089247703110),(1495,846779546632380594),(1499,544997681010171936),(1500,932332544577454225),(1501,70730683825120790760251596),(1502,1044962122311327951),(1504,136354006221005),(1505,120960977592525),(1507,1040455773099507878),(1509,66528171851864),(1510,1040428282691272873),(1514,63778184462365),(1515,932333094467453073),(1517,1103511113872875695),(1520,129206643695786),(1522,64685132227683028017020978),(1523,1053955574717079606),(1524,436896997979717657),(1527,414381199000330269),(1528,136351656902713),(1529,1058448728716075162),(1532,1058449279075868826),(1533,12215115830),(1536,8523219982912189857824),(1537,66524614664224),(1539,14315123789751940145186),(1540,136128234594249886674092763986476698820642),(1541,102816485294234),(1543,53330273763357),(1547,32438747398161),(1550,1085463729074946190),(1551,120407194804366),(1552,1035927981598785678),(1553,87421577068602),(1554,101716571013289),(1555,127008760971335),(1556,8670987630975357657242),(1558,837765749569536142),(1562,30239321489425),(1566,1058470170803527855),(1567,680106771759169623),(1569,4243165518152532746269),(1570,120410080772283),(1571,74959230532233083786559518),(1573,842272098311438490),(1574,1085496717980590253),(1575,4243161012352741466143),(1576,103916131229846),(1580,4243192539750297198647),(1583,119857371389982),(1584,1085496716705767622),(1587,63778184716348),(1590,517963990832963606),(1592,436899747497377824),(1593,901179),(1594,62126165450784),(1595,436899747497443360),(1603,544998783004925981),(1605,8523382168583667310797),(1607,4381495706021261483618787673669776),(1608,8855364983771751915550),(1609,100616052662429),(1612,819742001720664094),(1613,62871780211568413543907354),(1615,4243142982560129671193),(1616,101167351988383),(1618,8855225373286976061456),(1619,100616052662414),(1620,824246153520562329),(1622,131948845203503),(1624,932346290217803935),(1627,85216178167850),(1630,62871780364736984255660168),(1631,65288746528713412862705809),(1632,968375087236792473),(1634,517972787932512298),(1637,124806650757288),(1639,517972787932577842),(1642,1117012562409136157),(1645,1116992770998689846),(1646,129205234262191),(1648,1085494518957334697),(1652,136899801776158),(1654,8855364976075170578464),(1655,103366643867802),(1656,1040432681274720431),(1657,1040418382992457758),(1658,8523364137141049614495),(1659,8375664084311025746090),(1662,66528171753501),(1664,990890335050899596),(1666,32989308600346),(1667,128658296397871),(1669,1080950782457413665),(1671,981870487184031777),(1673,121502545084448),(1675,517946396499173398),(1677,98967590600800),(1679,901182),(1682,391843957598109727),(1684,32989308665882),(1688,136355885293753),(1690,36573806464468972835561497),(1692,8892393620597305114769),(1693,102264782405665),(1694,32989040074777),(1695,9150422761980157100064),(1698,274852008567090856346597449757),(1699,128656685785135),(1701,9150404802557564420126),(1703,843823),(1706,14942313113000029519938),(1707,131955220668523),(1708,7584145470),(1709,1080993118353318063),(1710,7181492286),(1711,126457662529583),(1714,118209849516213),(1715,15052993577442286829634),(1716,127005942538415),(1717,136349106503713),(1718,12215107694),(1720,842269349196734606),(1721,66497783078335928956305556),(1722,8043465016612944609304),(1723,1080981568514555993),(1725,824254950418817166),(1726,4243161012903638130719),(1727,436899197539844125),(1728,896279553872953431),(1730,1040455770481967273),(1732,131955220668463),(1733,1116992772810154000),(1734,8855274911782358220830),(1736,1080983764853334109),(1737,981863890114289680),(1738,131951865233469),(1739,8855419025868774957083),(1743,8043708243427744768027),(1744,127005942538409),(1745,8043744286519219970071),(1746,544988887333396512),(1747,8043708259925788049435),(1748,247617327739620402908436430882),(1751,544988885185650719),(1752,71333006696401531440660512),(1755,85771571437601),(1760,1040451924875927702),(1761,1117005969499996217),(1762,75263491412736369298186390),(1764,1053962166686457949),(1765,1116992773749678110),(1766,101707979948049),(1767,1080947480969617441),(1768,86871619936289),(1769,1080962878159519856),(1770,9150512885652569923662),(1771,981883686357368922),(1772,9150422813660022513722),(1774,1116978477548707933),(1775,1080949679992873053),(1776,113260301500449),(1778,8670987648569691291822),(1779,128653464518689),(1781,47757883046036669026664478),(1783,1116994974383554617),(1784,53332488618016),(1785,981871586695659553),(1789,9150422828507389165599),(1792,1035946124346056878),(1793,118210050850999),(1794,1040450275608486038),(1795,9150553451042148909206),(1796,119310837670039),(1797,98410250362909),(1798,8855139778499065561119),(1800,1117024661197946937),(1802,8855401009271242760281),(1804,7896044216647773003834),(1806,120408805474463),(1807,12550840477),(1808,8855495627752022433903),(1811,126457662529632),(1812,1053968769125048378),(1813,1053968767111782428),(1814,1053968771272532058),(1817,72543592795042589885022240),(1818,1080990366889271354),(1819,131956831281248),(1821,53332488683552),(1822,1058466322847604819),(1823,1117024663345430617),(1824,1117010367815032890),(1825,1117024664419237999),(1826,120411020517559),(1827,63778184716347),(1828,74962255937876061015900216),(1830,65893320042406380298518560),(1831,102815008759953),(1832,116010759012502),(1833,7583785007),(1835,932332544376094865),(1836,6789108968389319205000),(1837,945838393240854617),(1839,120409074098346),(1840,1058448729051619482),(1842,86871888371745),(1844,1035914782559707169),(1845,842260002139545633),(1846,1053962173397459034),(1847,7583948862),(1849,119857371365409),(1852,1080950781651591198),(1855,7932928700348474990728),(1856,925743),(1857,119311038160928),(1862,8671005645374336917646),(1863,109407246106646),(1866,1121496924475957398),(1867,1040455772025577647),(1870,7933045805483725889684),(1871,4243142982560129671199),(1872,517963990765379610),(1873,941311152100073542),(1875,517946396431851546),(1876,74960116115560208347357206),(1877,409872651033993247),(1878,6862891409742542340128),(1879,819738701508083743),(1880,914281307998478365),(1882,8707921672962785812686),(1883,30239791243289),(1884,8670811983985236181024),(1885,12483526717),(1887,8117288054694580789388),(1889,508960090381090833),(1890,7181156399),(1891,936862535235395729),(1892,4095659120107291377690),(1898,117269494288329120636485649),(1900,131957100691518),(1903,8855419042361449373723),(1904,1117019165250486383),(1906,6715326464353798389810),(1907,1085494515534741673),(1908,544988887400505376),(1909,391858252256043039),(1911,7382425631),(1912,1058466322848489614),(1915,30239925461017),(1916,8043613682685285965914),(1917,87421241901089),(1918,262473514573408822846990909450),(1920,131956831797310),(1921,10604445729),(1922,66194370657973198062354454),(1923,8855139778499266871328),(1924,15705161775),(1925,1062978719843836079),(1929,132503365943350),(1930,8006819269330750095513),(1932,837719564376031264),(1935,8523413693231168676015),(1939,119303521927197),(1940,1058466323049865373),(1941,8855274878243026100282),(1942,10604101662),(1943,1067457027952148576),(1947,96217938993297),(1949,4464630029828477116471),(1950,941318849084186656),(1951,4243161012353009934367),(1952,1695854),(1953,72543445067950020692148256),(1954,8670987641972487307438),(1958,129207314800791),(1959,1085495068377850032),(1960,16107814959),(1961,647215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb64300853d1a09 0x29243ef85bf0b8a 0x1d9c03a80730192 0x1a0c06f86e101d2) (w 0x1b4456860885b3 0xb64305868300e6 0x257a16cc1c11a3e 0x9d4492460988ca)) (q (w 0x11844bf87e68c17 0x39243f34683888e 0x1c943168aee8d9f 0x171421183250d06) (w 0x27403786bf0b7e 0xb642448a130b3e 0x243a2cfc1c10812 0x1e8a316c9d311a6))) (q (q (w 0x1fc43c588a70bd6 0x385478245eb8c5a 0x167c3cf82d90a06 0x24bc25946d38e9e) (w 0x17ac3168337063a 0x26468f84891426 0x1ef4369874f0b3e 0x17ae0e0840905b2)) (q (w 0x1c64370856101dd 0x1ef43b384910f96 0x2094063462d80aa 0x10fc03e81470016) (w 0x12743b384890c5a 0x18b620482d91426 0x15740888c3502a9 0x112412986510a7a)))) (q (q (q (w 0x344c1e883cd1c76 0x2d4c3c689d30fbe 0x17ac113862d0d3e 0x1f2c38c87bd0da6) (w 0x102416c84890922 0x1d3c2cf879f0ece 0x16fa088c0550bb6 0x17142e5453d9466)) (q (w 0xb6424484910b3f 0x2b8c2df45cb8812 0x1d9c16c84090b96 0x1ef22e5c111023e) (w 0x172c2f5c701025e 0x4bc1ab41118222 0x1f9c3b387010f7a 0x3ba43f343578382))) (q (q (w 0x243c2348d888b97 0x18b60e0801b132a 0x148c1b38a8511a5 0x180c68f85c50c5a) (w 0xb64244849105aa 0x7041ab87670812 0x8fc2cf85be86af 0x4441ab459f8812)) (q (w 0x167c3b341118e9e 0x167e71f8e3a86af 0xb64244849106ad 0x1622088c4090222) (w 0x123c088824114ce 0x1e221abc2d90812 0x249436080fb034a 0x108c1928331127a))))) (q (q (q (q (w 0x29f450984890b7e 0x10242c4835709c6 0xd5e16c81110482 0x12241ab866313d5) (w 0x44412082d90b7e 0x108c50984b30812 0x122408882410b7e 0x1482088c40905b2)) (q (w 0x23c68f43578cde 0x7043de879f0d7e 0x1d9c2e18738811f 0xd7415286108c5b) (w 0x1a40a38d730956 0x198e16c823100de 0x30b2337c1c115dd 0x31ca369c66f02e2))) (q (q (w 0x374c5a78da10fe2 0x18b4331804b0da6 0x2e5411887670446 0x15340f9462d8382) (w 0x303c0b88bc703f6 0x123c53e83a90fe2 0xac3de8979009a 0x32a408e81450dc2)) (q (w 0x1bc16c862d1c3a 0xea63c6876700ee 0x1ef44bc8ddf1be1 0x82c31b462d823e) (w 0x22141948b53040e 0x1c043de809705aa 0x253408f862d0282 0x1d9c3e587190d3e)))) (q (q (q (w 0x18de02a874f0f1a 0x3832331c1471c19 0x198c05e800b074e 0x1c0403780690446) (w 0x1bc03486371512 0x9140ac835f0ece 0x2e54088824304aa 0x90e0e0879f0752)) (q (w 0x88c3a785031201 0x70412186bf0f3e 0x84c28e851e86bf 0x153461281f31ba6) (w 0x5c42478bc7050a 0x1e3446887f1137e 0x1dc03782d91a3e 0xd7c11882430ece))) (q (q (w 0x90e0e08b950382 0x1dc03784f30fe1 0x70416c82431a3e 0x284c2cc84888487) (w 0xd7e03b82d900de 0xe9e0e089d31db1 0x26421d4c2d900ee 0x26fc44181710bea)) (q (w 0x1f7c4b187668c6f 0x1ef409785ca8cc7 0x1d9c2f9843f162a 0x1e7c38084890922) (w 0xea4331801b11a6 0x274c273806f0446 0x44403b82d90486 0xbb2121c1c106be)))))) (q (q (q (q (q (w 0xd72176c7d91616 0x309477b86bf1266 0x234c380874f0c62 0xcbc1d543a99ba6) (w 0x10fc36785e71c7e 0x284c0888cfd0dc2 0x176c4da849105b2 0xeae08888d7051a)) (q (w 0xeac3f381b905d9 0x88c6e983a90576 0xd8c3a789b500d2 0x139c3ef8235091e) (w 0x444509823b13a6 0x1dc121806f05b2 0x3c2fa80c285db 0x2c5435f850d0a72))) (q (q (w 0xed452687e71dee 0x2d7c0e783ab008a 0xbb40ab88b9034a 0x1a411188d30e02) (w 0x1d3c24789b500de 0x274c27382430476 0x3e088807705b2 0xbb608f81170bd5)) (q (w 0x1dc4e9800f1601 0x17e2007c1c105b2 0x141c259841d15ee 0x23fc67e81f30fce) (w 0x139416684910dc2 0x23c38043a98382 0x3e467b807f06ba 0x356c27283a905ee)))) (q (q (q (w 0xbb4509831517f2 0x26d40348111172a 0x3c1af8a7d0f1a 0xb6403780770486) (w 0x6ac5ca407f8382 0x1dc0078a7d00fe 0x1fe0e0824305b2 0x704468858304a1)) (q (w 0x11a46ae87de84a3 0x70408887d909ca 0xc9458a8e3e85db 0x1e7c1f483ff05ea) (w 0x2d846f242f586d6 0x182a1afc3e90222 0xb641d343a98476 0x5c41da8964874f))) (q (q (w 0xe9c58083ab9d2e 0x274c273848f0752 0xe9e0e0811105b2 0x6a2e5c9630fbd) (w 0x274a2f9c1c10cc6 0x8a416c85f306be 0x1f621afc1110ece 0x135c27e81650a22)) (q (w 0x30c2d9827111b6 0x3bac2188327088e 0xfa408881c1012e 0x1c04202879f00d6) (w 0x13f603882d911a6 0x14463cf8d770861 0xfa4288850109f9 0xb644698701012e))))) (q (q (q (q (w 0x13f6202879f00e2 0x1143c387611615 0x13f616c83ff09fa 0x2592280c47f09e1) (w 0x13f468f4511940e 0x1f622d9c1c109fb 0x16cc3a78637199e 0x139c3ef807107d2)) (q (w 0x16ce08882d90f0e 0x65c66282f50fb1 0x1d9c24582cb06c6 0x1c0420280770452) (w 0x1f7c280807111a6 0x44416c878709ce 0x22b476c42f58b66 0x1dc3c382f50e9e))) (q (q (w 0xbd60e0807105b2 0x347a280c8d70fcd 0x1f7a2d9c1c110a6 0x22b427285b308d2) (w 0x16ce03880770222 0x70416c8bf31db1 0x1d9c11484fc8be7 0x7042d9874f0222)) (q (w 0x7bc6138eea89fb 0x2fcc2f982cb09ce 0xbd42d9874f09fa 0x44416c88d30e02) (w 0x1e7c03b807107d2 0x1e1c58042f5880a 0x70417a82d90092 0xb3417a815e89fb)))) (q (q (q (w 0x70403b84fd14c6 0xd961b28a4e8b67 0x17ce0e083e91602 0x2cca2fac043118d) (w 0x277c0e48dd3151a 0x33bc62883711cbe 0x1c408882d90c16 0x17cc380460b80ee)) (q (w 0xffc038871f0bea 0x1d3c17a84050f3e 0x2b042d945f38c16 0x1c416c85f309fa) (w 0x16ce16c8ac089fb 0xd7e27e82f506bd 0x6c01588a30061 0x6a018c1c105ea))) (q (q (w 0x9f22f9c1c110c2 0x1243a785b31b9a 0x276c2f9878706be 0x6c03b807105b2) (w 0x1a7c27e876705ea 0x2c02018c1c10062 0x3c2024c1c105ea 0xcc42d08d0b0ac2)) (q (w 0x293c02184e50922 0xdc43c38de513be 0xc438f80490a6e 0xb641ff82f509fa) (w 0x274c2e540318222 0x1d9c00d82d90062 0x22c28840498382 0xc44e988d3008e))))))) (q (q (q (q (q (q (w 0x1d9c114804905b2 0x1222024c1c10222 0x274c5858b15087e 0x7041348e111a3e) (w 0x1d9c4e984e71a2e 0xb6401881110116 0xbd61458acc81e3 0x3c403c807d0d7e)) (q (w 0x12438087670222 0x3c616c80310486 0x1d9a1afcb0b044d 0x1c0407886e11222) (w 0xe9a024c1110092 0x126024874f0062 0x3c608f81350bd5 0x16621d3c1c10612))) (q (q (w 0x14464744fd813a 0x3c1c30281c30c72 0x17c21f8325084a 0x13f41768b150372) (w 0xa1c14586bf093a 0xe9c1428e110512 0xb1c16582cd0392 0x44427387cb0e32)) (q (w 0x1d3c4da84911426 0xb6401889d30752 0x704078804903b6 0xc44e98b01001e) (w 0x175a007c1c105b2 0x1dc08889b50846 0xb64163823500fe 0x12640484888063)))) (q (q (q (w 0x1e3416c82511a3d 0x1fa02fc1c1001e 0xc402f80770092 0x1ea2018c11105b2) (w 0xc41214049863a 0x1fc46c4838880bf 0x1c04047878c80ff 0x29a40bc8018811f)) (q (w 0x663e5851f05aa 0x122454f83ff0649 0x4bc00c40f1887e 0xc43b382290f7a) (w 0x3c6c48d570222 0x25c13882270e02 0x1e7c38087670452 0x660e081110062))) (q (q (w 0x347c03fc1c100fd 0x23c00c874f0136 0x660e0805f001e 0x10f423085010d05) (w 0x1d3c292843f0666 0x13cc27e80a90d7e 0x89c3f884891426 0x44416c8019080a)) (q (w 0x2fa200cc031001e 0xb0c3cf405f92f2 0x1fc400c808b0a06 0xa2c68b800f044e) (w 0xc43b38111015a 0x24bc316408f8e9e 0x1afc04c88950226 0x362400d82d9011e))))) (q (q (q (q (w 0x70400c800f044e 0x294121807e811f 0x6400782270062 0x452047c08f0063) (w 0x186a056c1450086 0x38ec6f8828705ba 0x1c643fd815f186a 0x15434f801b0f96)) (q (w 0x1b843de88410382 0x2b445e811f0282 0x1e7c3a78099011e 0x44e0e0801b1722) (w 0x4563de897912a1 0x2a2408b811f0282 0x264047811311a6 0x24c408f81148227))) (q (q (w 0x23c4698a89022e 0x2e5408ac1130132 0x6643b3415f8382 0xb40178ad10c26) (w 0x1fe420789ad0056 0x1c644ff8e050fb2 0x1d3c00d80990f96 0x1fea016c0550382)) (q (w 0x11943de8e11027e 0x2b434f87ed005a 0x44c08a801b02be 0x1b82016c1c10132) (w 0xbe04788411e4e 0x91c70282590c21 0x167a017c7bd005e 0x44e04787bd1082)))) (q (q (q (w 0x8fc11d83ef0971 0xbc3cf81130422 0x2cc408f80990f5e 0x23c01687bd1952) (w 0x44e4bc8df0805f 0x5143de8841005e 0xb45988ca9023e 0x396c71d402d811e)) (q (w 0x1f9c3708841026e 0x35c03982110f7a 0x264047802d00ea 0x23c24d87ae805f) (w 0x45601680d70dc2 0x29220afcc730ecd 0x57c3fc890f12aa 0x57e3b3808f0f5e))) (q (q (w 0x37c41df8eb113ed 0x38c3b387af02be 0x18343a786e1011e 0xbc08a87bd01ae) (w 0x29243c5402f805a 0x237c0afcd1f0fe2 0x5e60e080c90f5e 0x1f9a0afc1c102bd)) (q (w 0x57c22084651252 0x1d404c81790f3e 0x1b8404780e30ece 0x1ef408a802d01ae) (w 0x5c456c402d805e 0x456053833a805f 0x1ef43cf8e15157d 0xc9c19a879f0a06)))))) (q (q (q (q (q (w 0xb4047878b109a 0x4ec652415f805e 0x4543de8f43023e 0x57e01686bf02be) (w 0x4540bcca910f3d 0x1afc3c6878b0742 0x57c017874f005a 0xc9c19a81788333)) (q (w 0xb435f819904ce 0x57c1df802f0e9e 0x170c42f415f8f7a 0x1afc3a78e8d0382) (w 0x47c58587f1008e 0x18442f7883c82f3 0x6663d8823f140a 0x29c30a854d0b11))) (q (q (w 0x35c469807100de 0x11c0cc8c2102f2 0x57c3f88b0b026a 0xa2c09c415f805a) (w 0x70400d874f02f3 0x66455d872a8333 0x265435f81430d3e 0xb408a8e150036)) (q (w 0x57c3fc890f0f7a 0xbbc0e0811f011e 0xb408a8e15023e 0x57c3fc890f0f7a) (w 0x12d40b94199811e 0x1e7c0cc8b310e9e 0x265452481150f7a 0x1afc0af87f9121e)))) (q (q (q (w 0xe7c3c6415f805a 0x4ec34f8bb9092e 0x38543cf86bf0f5e 0x6660a182948277) (w 0x1afc6c4801b00be 0x234a02fc1c10f3e 0x35c04787af187e 0x3b5432780068487)) (q (w 0x124c5f4805507a2 0x90c00d858118ee 0xfbc35f87cb0d3e 0x17c1ce879f1c2a) (w 0xb40af80d70276 0x1e0e0808f0f5e 0x1c4f7864d0e9d 0x1e7c1f7802d0d7e))) (q (q (w 0x1ef404787af02be 0x8ec72b807e800f 0x12e42a2808b01c6 0xb43de8d7707da) (w 0x1ebc0af879f07de 0x2cc202fc007011e 0x12e42a280e30296 0x1e7c1f787bd1aee)) (q (w 0x17c016808f0f5e 0x4e2003c15f000e 0x1fe453f889f050a 0x10c023869f0036) (w 0x1c053802d0d7e 0x202c1f2405f8382 0x2c2c30884410296 0x131c03a80d70ff2))))) (q (q (q (q (w 0xb402f811b023a 0x1ef202fc007014e 0x10408f844719da 0x1dc4368b310882) (w 0x362403f801b00e6 0x70400380a700be 0x1b840648ea680bf 0x29c0af899d022e)) (q (w 0x1c6ab80250ece 0x362400d805f0e9e 0xa2c28f407f8382 0x1d9c03f811f0273) (w 0x36246ab801b004a 0x1d3c003802d0d7e 0x1fb2012c1c100be 0x1b8406b814311a6))) (q (q (w 0x1c0538131061a 0x1d3c145811f004a 0x70401686bf00be 0x1fe1f48b60805b) (w 0x4c63fc8a7f0992 0x226c5aa84cf07cd 0x132403b82cb0a9a 0x1fe4487804314fe)) (q (w 0x29c07180b7023a 0x4ee012805f000e 0x8a401681350261 0x1d3c012813b0ece) (w 0x57c00380a700be 0x16fc55a8d30800f 0x101c4ff87b1047e 0xb66bb8ae6804b)))) (q (q (q (w 0x89a02fc1c11a69 0x27d43b34131800e 0x3c0209dc2cd05aa 0x3b7c29a42438382) (w 0x345c3b342518ece 0x4bc11f8ba284b3 0x26c3de81310e02 0x8fc10842d98382)) (q (w 0x4ec6ca42dd8136 0x23c2af413b85b2 0x4c4380812f05b3 0x91c22382ed8f7a) (w 0x1ebc097813b005a 0x1ef40988701011e 0x158c0a985ce8277 0x194429d86730cf6))) (q (q (w 0x2a0468f837d04a6 0x38ec448844b0892 0x1ef43d787cb1b22 0x70402a85db0f3e) (w 0x1ef4047812f02a7 0x2b9a123c1310e02 0x1ebc1238e3f025e 0x1ef40988701011e)) (q (w 0x94e16c87bc848f 0x201416cc09d0881 0x91c20382ed088e 0xfcc1be847a85db) (w 0x116424b84791122 0x27435f812908aa 0x1ebc3e584470882 0x10ac3de81310e02)))))))) (q (q (q (q (q (q (q (w 0xbbe0478247080e 0x2acc35f846505b1 0x91c20382ed05de 0x4c4380808f0f5e) (w 0x7040f342478f7a 0xb660e0830c83cf 0x9ba176c1c10615 0x704184426f8382)) (q (w 0x9c60e0827085df 0x248a184c1c114b9 0x15430e430b8382 0xc6602a8318861b) (w 0x184a199c0550c55 0x154000438980aa 0xe8602a8aae8003 0x300a00dc1c10035))) (q (q (w 0x70449043a78382 0xfce02a8d548753 0x19f2207c0551acd 0x154068442380aa) (w 0x109602a8c0881a3 0x53a215c0550bfd 0x704588414f80aa 0x11560e08b38887b)) (q (w 0xa3a22cc1c109b9 0x704600428f8382 0x11ee0e08eac88c3 0x3ae2249c0550ca5) (w 0x7042c8449b8382 0x133e0e08d58896b 0x71226ec1c111d5 0x70443441c58382)))) (q (q (q (w 0x3be02a80ee89fb 0x36c20c9c0550325 0x70451a45018382 0x14460e08e6e8a07) (w 0x3b1221ac1c10869 0x1546d445258382 0x14ee0e0887a80ab 0xe92183c1c1060d)) (q (w 0x70430c43a58382 0x157e0e085b88a8b 0x13421fcc1c107f1 0x37450741c18382) (w 0x15863c5822689a3 0x38ea2b1c1310e01 0x23469e80af01da 0x1c02076c12f0516))) (q (q (w 0x18346e7812f11e6 0xc5c22382530f7a 0x291c54d84e284a7 0x90e121825300da) (w 0x195430885ed0571 0x1e2a121c2530486 0x89c129c7f116d6 0x3d4c3c643178486)) (q (w 0x90e18b801b0486 0x39aa18bcf530035 0x48c6a2459181c6 0x167e25782268247) (w 0x15aa2d9cd07044d 0x25c35445338a66 0x15c450a456b91ca 0x170e2b886de8b73))))) (q (q (q (q (w 0x1d3c3a28ec30d15 0x173e2fe87e28b97 0xd922edc74d0eca 0x12bc63943658836) (w 0x17be740874e8837 0xc922f9c4030911 0x74429945f5920e 0x226c0d6860f02ae)) (q (w 0xdb418d83d50b2a 0x165614282ee8a67 0x9b211ec23d175d 0x17fe14685e70b56) (w 0x182e0b880451605 0x254a309c301044d 0x18661778d29050a 0x96230dc909044d))) (q (q (w 0x5fa30ec28b011a 0x96444e808b098e 0x1f6212cc7670452 0xbc42b0461b8c36) (w 0x187435f84e70c36 0x1d9c114889d02fe 0x3b7c38787668c37 0x12542d58b0e8c3b)) (q (w 0xe2418c822d01a6 0x1ec31186250c7a 0x2bc1a58003082a 0x9bc12581290162) (w 0x2344d7893b0bd2 0xa44358400388b6 0x47c1c2407b8f22 0x1382057c13310c6)))) (q (q (q (w 0xf3a058c4d718b2 0x1e2057c13d015e 0x24fc3684079869e 0x26479b801b0b06) (w 0x4f409b83cf023e 0x3cdc00d4129815e 0x92e2bb8130845b 0x4a408f81350036)) (q (w 0x3245c08a488523 0xf3c6878099015a 0xee41b18427027a 0x3b1c19a817f0086) (w 0x4a4057829107ba 0xa4604c8658815b 0x2bc0948043015a 0x1c02056c13d079e))) (q (q (w 0x4bc3764129825e 0xd2e24b839e8633 0xa9e153849d018d 0x12321a7c9071ba1) (w 0xd2c6f980df087e 0x89c13c80451bc2 0x14a40bf8a2f089a 0x1d0418e834f02da)) (q (w 0x241ef8087054e 0x374443182191cca 0x7846f042a7823e 0xa9c7348863008a) (w 0x37842bf8c72854f 0x266c031831907ba 0x47c6e888630012 0xdcc153434b8432)))))) (q (q (q (q (q (w 0x241ef80450092 0x374443182191cca 0xd2c7344049823e 0x3382024c04904f2) (w 0x31c19e8c250a92 0x86429785a706c2 0xa9e2048768818f 0x290c47081e11cd1)) (q (w 0x18c0228de1018e 0x1f43e68699064a 0x399400483df0092 0x47c10c88631ba2) (w 0x31e04b82708093 0xb0a138c1651151 0x22d411342c3814e 0xd2e0dd86f4867b))) (q (q (w 0xd3e3c085750f5d 0x1a144df4361892e 0x37644bf86ac8713 0x196c16c439f8ed6) (w 0x10566b4801a87bf 0x218a246cb05044d 0x21c192449d8426 0x16ae38781208a5f)) (q (w 0x16fa2f4c4051e51 0x199a311c2390ba6 0x3a0400d46258056 0x97c12a85be8c57) (w 0x97e321822684ab 0x18b600d80451669 0xaae26382ab0ca9 0x6a19fc407067d)))) (q (q (q (w 0x39a43dc463792ca 0xc6618c875c8c7b 0x7dc0fc8189038d 0x193600587cc8c87) (w 0x35ca255c4ab087e 0x3a74255810304ae 0x3c0c08f807d080a 0x2b5406f886315aa)) (q (w 0x3bea081c11f0b4a 0x160c63942578142 0x95c02184ab81ea 0x4cc544801b16f6) (w 0xee2050cb8f0142 0x111c32a42578e3e 0x47c4ce80a08b4b 0xe441ca8ebe8143))) (q (q (w 0x193c48283248c9f 0x1d47818ad5023e 0x10de21b80a1069a 0x39ca328cb4d1bcd) (w 0xc9c6f081031d46 0x340414146538142 0x194c6f38eb50a16 0xe6c1bf83950726)) (q (w 0x47c05184370882 0x2840818ad51e06 0xcea1cac34d0672 0x1d045a68de70786) (w 0x3c0c1df84651c12 0xd3419c83271bc2 0xcec1f4895a8737 0xc64781809d0882))))) (q (q (q (q (w 0x3c0a21bc0a10242 0x193a329c0a1013a 0x110430783e300ea 0x47c21b87410ca6) (w 0xd3419c8ad51e06 0xe5409082d50736 0x28418c81031ce6 0x40c73983bf0ca2)) (q (w 0xce619380a11bc2 0x1a6478184650c21 0x284781845f10c6 0x7c60f8801a869b) (w 0xce41a6809d0885 0x4a219cc0a11e06 0xd3632a863d099e 0x18f41a682bd0f79))) (q (q (w 0xf5c1ee837f0caa 0x28478188630632 0x270400d42bd8672 0xd3640585f48673) (w 0xe561428cc11161 0x379a1cdc0450035 0x16042bc801b069a 0x28431e8863044e)) (q (w 0xd3418d864c869b 0x284431811f15aa 0xae21a6c0a11e06 0x78431e43e39636) (w 0xd36050834d1bc2 0x72457985551bcd 0x1d407f825b02c6 0x2cac22080c10012)))) (q (q (q (w 0x39cc03e809d023e 0x10de0508de10206 0x86c223884f0b4d 0xc5c3a085c70c22) (w 0x3784019843708ca 0x8c1cb838d085e 0xaf40508103064a 0x21ba019c34d120e)) (q (w 0x10f46f3410388c6 0x16aa15ecde11492 0xaf47a9801b115a 0x250416683191bc2) (w 0x40408380c900e6 0x40c19280330046 0x241c04e80a1023e 0x284431807d069a))) (q (q (w 0x6a019c0a115aa 0xcc78141038436 0xb8c07f40338142 0xb941ba40a1810a) (w 0x3c0c019811f0042 0x1ae2083c86315aa 0x58c0048e7f0312 0x27403e80a10202)) (q (w 0x3c0c019811f01ba 0x286083886315aa 0xc940b182350101 0x27403e886f0012) (w 0x8c1bf87cd01ba 0x2b5443181070142 0x2354019811f1e06 0x2672004c11f0066))))))) (q (q (q (q (q (q (w 0x13d422240238286 0xe1436f40338886 0x47c6f38997026e 0x28609a801a8103) (w 0x1352083c09d14fd 0x103c24984330682 0x12443f241378942 0x110215ec4a50dbe)) (q (w 0xae21a0c405014e 0x5941d4434d939a 0x1b5453587a486eb 0xe5e10a801a871b) (w 0x6a0d2c1a50035 0x3ec00d440f96be 0x1cfc591874281f7 0x10de24d801a8867))) (q (q (w 0x8da18ac3150035 0x1e42187c30f05ca 0x118e3d987e315e6 0x6a24dc5ff0861) (w 0xb5423044f596d6 0xfb61f6875a88c3 0x1d7221ac4350035 0x59413743ed87da)) (q (w 0x17d678f801a8b57 0x24463684dd0f01 0x307400d44338866 0x17fe61e801a89bb) (w 0x1752326c80f0f49 0x207c3ab45d58606 0x14c2327c0971c82 0xc1c3d7449b8936)))) (q (q (q (w 0x194602b82ec8a63 0x1d2a329c49705aa 0x389c113465b962e 0x199e7208ae68cc7) (w 0x115438046738eb6 0x56c113467b9b96 0x1f742bc87e28cfb 0x1a162bc874c8d07)) (q (w 0x147a10ac2151709 0x1e6435cca690baa 0x1b4e7208a008d9f 0x1d2a377c6a1044d) (w 0x89a390c74f0ae6 0x1f4c32b4723946e 0x170e2e186e08e4b 0xfac226801d0e49))) (q (q (w 0x19d4682834506fa 0x126444884790a86 0x1ee426787bc803b 0xfae32189be86fb) (w 0x1eea33ac6730eb9 0x1ca63de87258a8a 0x2532395c57f0e95 0x8fc45647378292)) (q (w 0x17f41e441818302 0x352a39cc95917ce 0x15143a7473d85aa 0x37c5ba47558e9a) (w 0x1da6204823f0136 0x5e04b80170e7d 0xbb4177820f1b15 0x137c18686688edb))))) (q (q (q (q (w 0x7d60fa801a861b 0xfae0b8838907d5 0x1d1226fc5951ad1 0x1bc43845958bfa) (w 0x28f419b84e10676 0x13840b88d691d2e 0x137e16a84de8cd3 0x14d43a9476f8eb6)) (q (w 0x15b44f18abc8ee3 0x19cc2e38d69050a 0x19ce0b8875d0ed6 0x134a3b9ce511cb5) (w 0x1dca3bac7c10cbe 0xa140e547738146 0x19cc0e5c51f05f2 0xf7a339c5830036))) (q (q (w 0x179c16d82df08ae 0x37bc2e384970c06 0x13e43ae87090ed6 0x125c26943df8b0e) (w 0x1d123bbc0d509a7 0xf7c06a87770a6a 0xc421efc2270ce6 0x5c40ca8d69143e)) (q (w 0x48404b83a28623 0xc641f780d50622 0x240bf88631e06 0x6c1ce810907be) (w 0x1dc21d1c2270b06 0x72c1e443df81aa 0x5fa339c01b0cd2 0xcea327c75d0c9e)))) (q (q (q (w 0x1ab43278771813a 0x37bc24b81230006 0x1c243b587650e76 0x19cc2bd875d0ebe) (w 0xe7411385830746 0x134e26987448007 0x22c04b833b02fd 0x1dd42fe84d28eef)) (q (w 0xe8c339800301aa 0xe1ce82270b06 0x35a40f986690301 0x3120c0c21b02e2) (w 0xeb4174816300e2 0xc7442485270016 0x302062c4e1189a 0x104423582e980e2))) (q (q (w 0x14a40b1801f010a 0x138462680c5114a 0x2408f8f031bce 0xe8c001886315aa) (w 0x6c2bd839d0212 0x1ad2001c2270b06 0x35a2042c7b30a06 0x1c9c35a40c59df2)) (q (w 0x1d6c0b88627018a 0x17f43a140c58f66 0x1ecc3ad80c50747 0x10460848e72818b) (w 0x6c0018e6d018a 0xe1ce82270b06 0x5fa062cc730ead 0x17f439f446b8b4a)))))) (q (q (q (q (q (w 0x3752269c7570f22 0xeda2d2c7910ee6 0x13541b183bf1b02 0x3b92339c3ef1d56) (w 0x22bc2268229051a 0x35f433987448d6b 0x1cfa339c1090d6a 0x10d416a81cb0e1e)) (q (w 0x10d608487571b4e 0x19543b9c4471e31 0x199e333875c8eeb 0x1de600184350eea) (w 0x72e58981cb0035 0x14d4127477d8ef2 0x19cc0bf47898caa 0x1de406a83df0f12))) (q (q (w 0xc0dd84350efa 0x1d3405a87ba886b 0x72c26940b58fc6 0x1e8a339c0030eae) (w 0x1f3c19283310a4e 0x1de62708ac9047e 0x72c33387750ce5 0x3aac1f481068eeb)) (q (w 0x2eec44d8b4306c6 0xdfc0ce41078caa 0x1954385810707aa 0x19cc21a86550ee6) (w 0x166c38141078eea 0xfdc3d183bb03de 0x7c670816287ab 0xcc4192859b8802)))) (q (q (q (w 0x13845648c4d07aa 0xf542cd84f687ab 0x22c21eac4e1189a 0xedc1b1851f1502) (w 0x3b24639459b81aa 0x13ba385c0d50cbe 0x1c2c2fe84ef915e 0x166c19380b505aa)) (q (w 0xf54333877502fe 0x2d621a8673020e 0xefc28f84bb1161 0x1dd40838667016a) (w 0x41c5898666816b 0x2a1a05ac0b50036 0xaac1bf845f009e 0x13e32a8335010a))) (q (q (w 0x51c13e80531a01 0xeec471809b1cb2 0x41e16a82ef050a 0x191c4858a831bad) (w 0x41c6d0880314b2 0x124449486d5010a 0xbbc14287a512ae 0x3cf43ad82d50f66)) (q (w 0x13c0bf87b30f4a 0x13e084875b05aa 0x6c02789630f59 0x167a027c75b0ede) (w 0x13c3bc87ad0ede 0x13e05a80030f02 0x41e32a866b1779 0x1d0c146851f0eb5))))) (q (q (q (q (w 0x13e05a87b3009e 0x285a05ac1091bc1 0x159c10e8d390a2e 0x304142829d02c6) (w 0x40210ec09b088e 0x14c5e0835d16ee 0x1f404d80bd0182 0x1f410e8c9b1096)) (q (w 0x5fc1f783dd023e 0x171c78181950012 0x35430587d10e82 0x218c208812f0632) (w 0xc05a819f0212 0x1de43e84053809e 0x218c305812f0632 0x13c05a80530212))) (q (q (w 0x3cec3a040538006 0x240bf81090632 0x13c02981210822 0x1f3c11c8d728203) (w 0x292403e82010f7e 0x13841ea8173110e 0x86c030883682e7 0x5cc3e88061808a)) (q (w 0x2b541ee811f1e06 0x40418c8053025e 0x4244318003016a 0xf740304003809e) (w 0x14e05483ea809f 0x1cfa030c20f05b1 0xd3c11341018a6a 0x72c00183a482e7)))) (q (q (q (w 0x35429a874e843b 0x1444001821d074a 0x8741d280d50202 0x40600181730006) (w 0x87622386551c81 0x87422a82851ad1 0x1d7411385770036 0xd7608080030ece)) (q (w 0x5fa029c04500a5 0xf56223844d0caa 0x72c1ae443588aa 0x806206820086bb) (w 0x1a541078b691005 0x73222fc1710f5e 0x5fc1f584210116 0x6c22f8053008a))) (q (q (w 0x1ebc3d282270aee 0x14e080800306ba 0xb64317820b0c51 0x11429b869f18e6) (w 0x96430d82d1059e 0x704708870f0036 0x1d9c38c87cb1dbe 0xe7400184f90e9e)) (q (w 0x1d7212cc0530202 0x874167cdef08aa 0x14c12c83df06bb 0x19544c043df8202) (w 0x22c46c58b2907a6 0x11ac22a445f851a 0x1a2c34b830708d7 0x261a030c45f00c2))))))))) (q (q (q (q (q (q (q (q (w 0x22c38f86cb010e 0xfbc6368c9b0c82 0x2ca4155817f115e 0xa141468bf11162) (w 0x2aac594408781aa 0x1d12155c655098e 0x5fc35a8d7d08aa 0x18402280870556)) (q (w 0x15dc00d835d07be 0x4040848259044e 0xa34235406180a6 0x1ebc3d28743060e) (w 0x40400180610f66 0xc3de405380a6 0x1d5a030c053025e 0x6cc2d640878a22))) (q (q (w 0x15d400d851b09ae 0xc1f782270aee 0x184029800902fe 0x286a080c00302e6) (w 0x21c11385750366 0x4840b9800902fe 0x14c00180610202 0x35a414e864280c3)) (q (w 0x15dc00d8171008a 0x4244318f03044e 0x3a7a043c12f0f7a 0x21c080c1211162) (w 0x5fc00181090632 0x1840298009025e 0x18604d88ac80a7 0x6c11383670a35)))) (q (q (q (w 0x3b7c12340879ea6 0x966029800302e7 0x146a155c3eb0035 0x1e2c00d83df89c2) (w 0x21c3ab8c730aee 0xfae2888258810f 0xbf421d816507ed 0xd9c3bb833b13da)) (q (w 0x5fc22380c50f16 0x1cfc6e1830708aa 0x21c1f587910f06 0x21e001805304b2) (w 0x1c8a062c3df0c55 0xc0b980c50396 0x3143d7417380a6 0xc0b980530dde))) (q (q (w 0x5ce1ae8766818b 0x96606280870006 0x3540298003048d 0x187c249435d84b2) (w 0x12544d982d106cf 0x1f4c26686a30eda 0x1622168c7c10e3a 0x88c03e814705d2)) (q (w 0xb5400e8d2916ce 0x5fc168880b0f1e 0xa241438bf10ee2 0x14dc1ce8003050a) (w 0x15dc00d87c101aa 0x964062875318e6 0x14c270808706ba 0x1a8c4058324803b))))) (q (q (q (q (w 0x88c1078a3d0f9e 0xbf413682d902ca 0x31cc2bb801b003a 0x138404387530eee) (w 0xd7412c8053018a 0xf4c0228d8a803b 0x1b2a107c81d039a 0x22c26289cf10ba)) (q (w 0x22bc639824f041e 0x2fc4458877102fe 0x9640628285051a 0x14c043801d06ba) (w 0x1d144578454841f 0x59411183f0849f 0x93c3bb82fd113a 0x18aa127c17f09c2))) (q (q (w 0x74396824f041e 0x14c00184e106ba 0x1c8a00ec0c5010e 0x31ca107c01d0006) (w 0x62c28f828d0d52 0xc00e820f06ba 0x108425a401d818a 0x13843d2872d02fe)) (q (w 0x1bbc3d9828d0f5e 0x21c062801d0e86 0x1ef200ec0530006 0x4246f080878a22) (w 0x5c44b240c5825e 0x7400180c48317 0x28f42978190841f 0x6463c784e1145e)))) (q (q (q (w 0xc1ef862b0f79 0x93e00e812f00a6 0x106c0c5c0450315 0x96618c88631bce) (w 0x93c107801d0212 0x6440b28d24849f 0x3bbc2bb801b1016 0x3c0c43187bd1162)) (q (w 0x42456a811f0006 0x484107812f00a6 0x74004817f049e 0x1ef41328de680a7) (w 0x14c090812f0212 0xe00e8003049e 0x761e084a11be1 0x179c2238e451c81))) (q (q (w 0x6c2e38d69050a 0xc3ab876b0b06 0x305c3484053844e 0x83e26f80528323) (w 0x180430183a7070d 0x29a40ff81fd049f 0x1c343c881b305aa 0x14c107801b0b06)) (q (w 0x14e2c38537044e 0x179c22b80551be1 0x14841f9866c80ab 0x82c02a880d0c06) (w 0x171c2f3845711ea 0x1dac384875f09f2 0x1d5c1e38def0e76 0x14c2c3868d0eba)))))) (q (q (q (q (q (w 0x1d4c2ea887e8367 0x82c127420f8fa6 0x14dc383868b040e 0x6cc16a80530b0e) (w 0x29a41078daf0b8e 0x82e29b80530366 0x642107c5950f81 0x6cc107820b1ea6)) (q (w 0x5f42f241b380a6 0x1d7c02885870c72 0x160c16f82db0e12 0x171c69f822705de) (w 0x1d5c3b5873b1bde 0x1ae20bec1b300a6 0xbfc3a987d30a6e 0x70c300420b8f22))) (q (q (w 0x29a428f817b0c72 0x1c1c16a85c7074e 0x82c7a98daf0e8e 0x14c0d9805102fa) (w 0x83c02984d30b0e 0x200a029c05302fa 0x16940bf417d850a 0x18420d9c791089a)) (q (w 0x146c00d405380a6 0x82e33483168387 0x82c39d864f044d 0x82e02980030902) (w 0xf140938e4109a9 0xc3ae820b0ece 0x2dcc1d6412780a6 0x3240688751012a)))) (q (q (q (w 0x11f4001409589c2 0xe845ac40d180a6 0x740bd82870926 0x31cc40f844905de) (w 0x1c743a982d514d2 0x89a00ec3290fa6 0x5c00e844d103e 0xc240817f01a2)) (q (w 0x5e308812700a6 0xbfc00d86690b29 0x5c3e0812700a6 0x301c04a8d04802f) (w 0xb54149888503ba 0x1c343c889f3089a 0x19a400d401d8f0a 0x5fc28f8dc3003a))) (q (q (w 0x763ab80030902 0x1640bf844d0969 0x743c680d11b86 0x138400b87910f06) (w 0x9fa00bc00300a6 0x29647a6843f1bf6 0xf741db89df0662 0x766b48de506e2)) (q (w 0x7400d81c50d45 0x763b582d51ad2 0x22b4728807313a5 0x209400e405382e2) (w 0x10fc4ef401d8ed6 0x5fc22685e080b3 0x278204ac3710e66 0x2543ae82d516f2))))) (q (q (q (q (w 0x5c0018371003a 0x14e7a68052803b 0xc204ace810ecd 0x14c00d80d19d02) (w 0x760018017003a 0xd92029ce9f02fd 0x1b9406f848f07d2 0x1244217817f0d66)) (q (w 0x1d4c3e0822913c2 0x5fa093c3710ed6 0x1244217817b9dd2 0x14a0e2c9df06e2) (w 0x1d1445889e1085e 0x7409381c50eba 0x76001801706e2 0x742048a4913a5))) (q (q (w 0x232a00bc003002e 0x1134324401d813a 0x1cfa093c17f00a7 0xc4418b41c58816) (w 0x378400488631e06 0x4bc04380170212 0x40400b81091bc2 0x4bc004831902fe)) (q (w 0x162043c0170212 0xeda080c371021a 0x27820eec33107b6 0x9960ee820b887e) (w 0x2b54001808706e2 0x21e084801710c6 0x12a41d6847f0cfd 0xc3f28ad50922)))) (q (q (q (w 0x5c0848ad50632 0x10ec7284017810e 0x32c25280ee810f 0x26fc04d86bc84ff) (w 0x15ec2f282850532 0x171c27388830a2e 0xa4c0d985e28527 0x220c0b885170b8e)) (q (w 0x351c00d895909ce 0x6cc6d78be68367 0x89c4ac8b050792 0xa3408341b3802e) (w 0x2f2a083c6551652 0x87425788830a2e 0xa4e273876b0eca 0xcc413f820b0dc9))) (q (q (w 0x1f8c2578e970756 0xa4c3e9871d0f82 0x19b445b420b89ce 0x24d42f1834707e6) (w 0xb542e38957089a 0xa1414b8d690036 0xa4c28f85c902fe 0x137c257427f8416)) (q (w 0x9fe149827f0f8e 0x35a428b8285142d 0x82c13f89151106 0x274754420b89ce) (w 0x9fe3a98dc10116 0x18141c1855d06cd 0x20dc35142939be2 0xb460fd81b5040e))))))) (q (q (q (q (q (q (w 0x187c09b82931c75 0x1f8c38e87d305a2 0xa1c14482d5012e 0xb54168c2ed0ea6) (w 0x9fc0bf80971a2e 0x1f043f18753095e 0x6cc113820b0ed6 0x247a13fc003002e)) (q (w 0x82c16dc21d1bde 0xc00b81b3044e 0x3a7c3a642e984fe 0x1b2c06f894685fb) (w 0x143218bc44d1252 0x236c27382771736 0xf643d484f6868f 0x30c0608147068e))) (q (q (w 0x2ca403e83170116 0x24a436582d512ae 0xb544ab84911786 0x22c4146874d095e) (w 0x41c0bf828517e2 0xc113820b05d2 0x5c27381b304fe 0x1f9a061c2e90a3e)) (q (w 0x3a083c7e30ae2 0x41c14682fd0ae2 0x1aa43968a3702fe 0x139c113820b0186) (w 0x30e00181b3002e 0x964113804f095d 0x218c56a811f0366 0x30c00b81091bce)))) (q (q (q (w 0x6ce2a287bc820f 0x30c6f3812f020e 0x322a061c0170212 0xc92083c37f077e) (w 0x2564113420b8f52 0x68213fc01704b3 0x164c204823f00c2 0x10fc3f240619ad2)) (q (w 0xc030859e85d3 0xbf606180170fc6 0x3b440e81070d85 0x1f92076c655088e) (w 0x195407686e51612 0x10c2076c7530006 0x187c330849307ea 0x66c251849f02aa))) (q (q (w 0x341411280ef0512 0x32c16986b31332 0xb4469240cb812e 0xcc4293851302ca) (w 0x32da083c2d50ea6 0x41c174419b832e 0x32c3728227095e 0x1f4c23980ed02fe)) (q (w 0x5c3f1876b0e3a 0x9fc2af80030ea6 0x4243a087c105fa 0x89a065c0c3002e) (w 0x6a076c0170792 0x137c00d41078302 0x5c4f98d470303 0x3b600b848d01da))))) (q (q (q (q (w 0x3784097857b0fa9 0x5c08480ed1bce 0x5c39c822681db 0x31cc18c40ed81da) (w 0x10f46f042258212 0x5c08480ed1bce 0x12bc15e8ee881db 0x5fc00b8f4100c2)) (q (w 0x3b213fc0030b92 0x18448a42bd9e82 0x5c001827f057a 0x18607680cb0186) (w 0x184781876915a9 0x18600180c30212 0x124425287e50d95 0xd601a817f1dd2))) (q (q (w 0x100c223834d14fd 0x1f9475d427f8caa 0x3ba4248828d05de 0xd4146827f02fe) (w 0x30c065806101da 0x16543ae40038006 0xe06580610006 0x47c02789150449)) (q (w 0x4bc084886315aa 0xc6f3812f0366 0x42400b80ed00c2 0xd602287608007) (w 0x186708828d031d 0x30e4f280750215 0x1d2a065ce29044d 0x6ec3ad40ed8d0a)))) (q (q (q (w 0xb544ab8ee08367 0x5f417742258602 0x357c00d8e271052 0x1d2a0bec30105aa) (w 0x134c16a857f090e 0x89c1808ee102fa 0x29bc3d9417d8006 0x181213fc76b05aa)) (q (w 0xdc416a89e10922 0xaf61b8854f0ab2 0xc272876b04fe 0x161c2158df084ff) (w 0x125c2f3845708a6 0x171c3af80b91bde 0xb4e5b7817e85a3 0x17a444b8cfd0d99))) (q (q (w 0x1d6c1b880b905a6 0x14dc00185c705a2 0xe8a169c17d04fe 0x9fc00180b90d92) (w 0x41217ec2d302fa 0x156405c85fd19b6 0xb4c17e83710a9e 0x5f400184e504fe)) (q (w 0xe5411182f8820b 0x9fe3e082990d6e 0x155c1de81ef0c31 0x1f41798f3f06c6) (w 0x1adc13f817f0136 0x5f427282850532 0x1d144d8891705aa 0x1e94326801b0a6a)))))) (q (q (q (q (q (w 0x89c00187b90b02 0x147c082875d0f82 0x1d7415e81050eba 0xc272817d020a) (w 0x115c0c985e4820b 0x14642e3881508a6 0x1dac3b387631c6a 0x89a0bec75f0e12)) (q (w 0xc05c41939c86 0x1ebc367874284ff 0x9fc36482bd8f4e 0x89a0c9c0030326) (w 0x13940be81931c42 0xdf408285370006 0x89a082c003020a 0x5f600181050d06))) (q (q (w 0x89c0c9c5fd01d9 0x414065817d0172 0xc082867d0006 0x38ec1a2842a8197) (w 0x59c41141059be2 0x5f61198b7082cf 0x9fe59a8d7b02c5 0x926147824904d9)) (q (w 0x108c0a781670c2d 0x24e06982490126 0x1d720a7c693067d 0xb7c04941678172) (w 0x1d7c3ad82ef074e 0x1d8c0b3873b0e12 0x10244e940938ed6 0xc04064809304db)))) (q (q (q (w 0xb7c12440939c52 0x2d44573424985de 0x22c147c49708f2 0x1dac384875f0492) (w 0x24c39d86670eba 0x1dac3b181671bde 0x24e00180cb044e 0x225c30185c5067d)) (q (w 0xdc445d844f1d76 0x24c3ad875d024e 0x1dac71a83011c52 0x24e11380cb0006) (w 0x49e146872b1b85 0x101c2df8e5b1399 0x49e093851e82cf 0x32c3e088990f65))) (q (q (w 0x20944ec42498126 0xa3444c874285a7 0x924169820f0a3e 0x64a169c0cb0126) (w 0x1ada0c9c15b0172 0x147c1428299106a 0x2b9c1d142df8172 0x92416f820f089a)) (q (w 0x5fc00180930196 0x1b4514424985a6 0x5ac0b142d38192 0x8ce13e82810466) (w 0x3ba140c2d304d9 0x1f4c45d86e51bba 0x4da16fc0c90e3a 0x15640db86050c3e))))) (q (q (q (q (w 0xa1c0cb855514d2 0x25c1778d050512 0xa043a982df02fe 0x1f041b8826d0192) (w 0x1f4c38e86831dc2 0x2e471341b785aa 0x9240db812704db 0xc06582270126)) (q (w 0x1c416989d2824f 0xa0441282328503 0x8ce1b885a305aa 0xdc4227814f0909) (w 0x147c02988b0829f 0x49c119814f02fe 0x24c12481b705aa 0x49e00180cb044e))) (q (q (w 0x3d340bf85330b31 0x277c2488ee90812 0x6c6af85810f72 0x24c12481b7024e) (w 0x64c00180cb044e 0x24c1138003036e 0x24e30880cb0492 0x114031889315f5)) (q (w 0x389c00d821b07ba 0x218c11385811c6e 0xc084863d1e06 0x24c0978009023e) (w 0x1d5a022c60f0007 0x101c2c440639e56 0x24e270833b00de 0x6a065c29f1ac9)))) (q (q (q (w 0x132c2154109856a 0x5442c78716824f 0x2924244414d829a 0x195422e8358829f) (w 0x38f471d419389f2 0x15d43de41b78862 0xda43ab421b8f06 0x16bc2e387b28467)) (q (w 0xa062bb800e8493 0x293c092806b15f1 0xcc41aa81dd13a6 0xdc408f843f01be) (w 0x15d43c841259e9a 0x20448a42b58fce 0x2043dd42d3895e 0x5460a8830c8103))) (q (q (w 0xd920f0c1e10e7d 0x89a16fc3e90922 0x7843a542fd8e42 0xfc000862083c3) (w 0xe442424001800a 0x1c12002cc8b06d6 0x4d43fc403f80a6 0xc366ec8a00826b)) (q (w 0x922082c4530209 0x16a2124c22918b2 0x1ee3c88dd500f6 0x153c59b839313ed) (w 0x200218bc3711bca 0x64a19dc4470caa 0x27dc00d432d865a 0xcee19d85b6867f)))))))) (q (q (q (q (q (q (w 0x6a1a2c8e9044d 0x69c00d416b82d6 0x6ae0d5801a834f 0x6a026c1db0099) (w 0x7dc00d41f383e6 0x86610c801a83ef 0x6a0d6c1db0359 0x5c400d41f983f2)) (q (w 0xd1e0ed87f882e3 0x6a020c0410035 0x11c00d41ef83de 0x7ae0f5801a808f) (w 0x6a0b6c16d0035 0x84c00d4217842e 0x7a60f4801a8427 0x6a1a6c1db121d))) (q (q (w 0x288400d43558aa6 0xd764dd801a86b3 0x1f6a1b2c9bd0035 0x238400d436783b6) (w 0xe0e467801a86d3 0x6a1c3c80b0035 0x76c26443919842 0xe565e6801a8727)) (q (w 0x6a1d0c87d0035 0x20ec00d43a3989a 0xeb62c9801a8757 0x6a1dec8d30035) (w 0x99c00d43c19962 0xf1665e801a84cf 0x6a1ecc8e70035 0x33d400d43db945a)))) (q (q (q (w 0xfae45c801a87bf 0x6a1f8ccf70035 0xab400d43f599c2 0xfde6b8801a855b) (w 0x3792201c1db1c01 0x14fc00d440b83b6 0x108e730801a8837 0x6a11bc2370035)) (q (w 0x76c49241b98372 0x10f60ed85de8877 0x6a22ac6890035 0xa5400d445d958e) (w 0x117e66e801a852b 0x6a235cbf90035 0x30a400d447d97e6 0x1206459801a88ff))) (q (q (w 0x6a246ca1f0035 0x9d400d44939116 0x1256785801a84eb 0x6a24fcb270035) (w 0x266c00d44a19dce 0x12be678801a8947 0x6a117c22f0035 0x3c5400d405d80ba)) (q (w 0x12ee3a4801a896b 0x6a262cd850035 0x2c0c00d44c797b6 0x132e54d801a8993) (w 0x6a266caa50035 0x76c7a244d39ab6 0x836106801a89bf 0x6a0eac1d50035))))) (q (q (q (q (w 0x2fc00d40b38166 0x4ae095801a817f 0x6a289c6270035 0x2d9400d45179052) (w 0x85610a801a8a33 0x6a28dc8370035 0x76c33240b7816e 0x14be3eb801a8a43)) (q (w 0x23e2299c7c90035 0x23ec00d453583b6 0x154e38d801a8a7f 0x6a0f6c1ed0035) (w 0xc3c00d427984f2 0x155e746801a861f 0x6a087c1db021d 0x10a400d427784ee))) (q (q (w 0xbe017801a8853 0x6a0ccc1990035 0x190c00d425384a6 0x127624e801a8abb) (w 0x6a1c4c3890035 0x76c16940498092 0x9fe13f801a83b7 0x6a104c2090035)) (q (w 0x13c00d42d38622 0xd601a801a809f 0x5fa00dc18b0035 0x47c050418b8012) (w 0x157e74087008623 0x1fe205807f104d 0x1fc1b881dd087d 0x1f0445087a480ff)))) (q (q (q (w 0xb541e186f483bb 0xe6c0bb84c88787 0x218c11385810092 0x1bb437e86f70e7a) (w 0x133c1a280030e02 0x12600182690dfa 0x1a320bbc1410141 0xe146db4345893e)) (q (w 0x47c09e83cf045a 0x4d608f8134887f 0x163e02380db0f0d 0x1d6c2c9c0e50f0d) (w 0xb46023853705a2 0xef453580d70019 0x16564ff80a7088e 0x1b340bb858f1c99))) (q (q (w 0xb442ca875914d6 0xb462fe80490c22 0xb442fe8d4f0ec5 0xb442fe861285a3) (w 0x1e1c0cd839085a3 0xb442fe875c8337 0x2e5c021829085a3 0x89c05785811abe)) (q (w 0xb4421f813d079e 0xe1409942918092 0x163e08f822d070b 0x14745c780d70529) (w 0x353c2c7c11f0b1e 0x12416882910f72 0xdc42ce854e8523 0x4a168c047084e)))))) (q (q (q (q (q (w 0x1a8c0cd87b31712 0x1b946ee80a1028a 0x3b842bf804702ee 0x1f0429b8269044e) (w 0x147c4b982d50fba 0x1dac3e08049087e 0xa443ee8d4f0522 0x12677082268027)) (q (w 0xa463d989770dc9 0x109e37e85730e01 0x1d8a21fc28b193d 0x1942267c767099e) (w 0xb5413482bd092e 0x1fc4213846904a2 0x139429b82271c6e 0x15c5344251899e))) (q (q (w 0x5843298006857b 0x38dc3f88317000f 0x13942678251044e 0xc5e3cc870084a3) (w 0x89c71b812f084d 0x35c0cc457f84a2 0x2dec09f868d0333 0x26428e45958eba)) (q (w 0x32404cc295022e 0x15fc2ca82d50e1e 0x9462de8251023e 0x2340bf86090d75) (w 0x1b7214ac08b012e 0x32424885e901de 0x1c541b8844f090a 0xb7c24540ef8f86)))) (q (q (q (w 0x4da16fc37113a6 0x4de534805711de 0x5fc227c2ef050e 0x1c543e1829501de) (w 0x4c00c82d50ae6 0x3be128898b0fe2 0x3bc14ac89902c1 0x133c1138e371316)) (q (w 0x2c4c3d740ef84a2 0x11c0cd42518f32 0x38d43f882d5000e 0x3bc13482271c6e) (w 0x10454740078b7a 0x47c44a851d171e 0x4bc09a842681df 0x1c1138e370fe2))) (q (q (w 0x4d60698efc800f 0x1ab470c809107d9 0x1a0cdc75d02fe 0xbba003c0130c1e) (w 0x113433d40138516 0x164a1f6c7050dee 0x10bc0bf83ed008e 0x1bda242c37113c2)) (q (w 0x195422385330cf6 0x133e29887b28917 0x2fc406b8aab0779 0x1e92298c26902ee) (w 0x163417644cf899e 0x190418386e48ae7 0x5fc26783ef0972 0x1b5c5c38ea68973))))) (q (q (q (q (w 0x5fc1f685310972 0x1c00b8173090a 0x5c134848b04d2 0x13f41a24173800e) (w 0x1dac167830d0da6 0x8cc3ae80630ece 0xcf2031c0170dda 0x2012167c007002e)) (q (w 0x135410d8dd50aea 0x86c01189790072 0x8c4aa800c8047 0xb3c1618227069e) (w 0x9a4003817300c6 0xad418381308047 0x5fc1f682270436 0x9a4003801702e6))) (q (q (w 0x4944ef40238046 0x4961e1870480c7 0x2b5411388b500c6 0x1c00b86ed0046) (w 0x89c056821a82e7 0x47c0b980a1056b 0x1cf2011c0070046 0x5c376817384d2)) (q (w 0x113462342cf800e 0x326437b81730316 0x5c37682690e0a 0xe41cf4307800e) (w 0x211c0bf40398eba 0x37bc3b5875d0072 0x2f54366403984d2 0x1dac2e380391d76)))) (q (q (q (w 0xc1c2fe80398eba 0x147c2098972861b 0x1ecc5c488de868b 0x99c1008332873f) (w 0xf443c88585067e 0x37c41df83cd078e 0x147c4b9822d0d46 0x1f4c3e083451bba)) (q (w 0x14dc01c8227061a 0x8c2c3800709f2 0x8b45c74023860e 0x163c01140398266) (w 0x2edc3b34023860e 0x31ca100c0230ed6 0x8c14682d91156 0x1f9a100c201060f))) (q (q (w 0x8c100830d9d02 0xcce0568cac8403 0x102a1a2c0950045 0x16bc3d783c389ae) (w 0x15dc6c488d71386 0x8c1a28229044e 0x8c18682010316 0x1d5c10e891e8403)) (w 0x2ea2186c76b1bde 0x1e4432a8733088e 0x36c2d043458b06 0x1b7))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,23575307996202915434979338),(1,16644522015),(2,8523382168583600185458),(3,129208052826167),(4,1761313),(6,1277980),(7,131956093870192),(8,13557268573),(9,32989040082969),(11,1117021915707818015),(12,131956093468784),(13,70730683775565250262343726),(14,120411020517529),(15,9150643533480057020530),(17,9150643508734669021230),(18,118209782210674),(22,72543445067950020692238368),(23,1040432129907769390),(24,131956093673584),(25,968387732626915470),(26,8523382166934332252206),(28,87421643767841),(31,5030619479720404681437657254068254),(32,87420906364974),(34,16174759967),(35,113810124955694),(36,136354878570616),(38,113259362508847),(39,596757828733772537927501488174),(41,71032472508575398627041312),(42,20106926443378203431394771565008928800),(43,508967786962714673),(44,1058466322848481437),(46,6899793932026177134622),(47,4464575984431777832985),(48,74962256307206969016918071),(49,71032915284523646278934561),(60,539807449250148082442568892531),(61,74961001559275748956160055),(63,39050758155080653283474821960150958127),(64,15704342561),(65,8117414168678488031372),(66,9150566928847628369952),(67,968389931717550246),(68,968376734893424754),(71,16107921520),(73,129208120172658),(74,131953878057007),(76,720663361888829473),(80,113810192195630),(86,8671010133576036130849),(87,9664471073),(88,71032915320488666857955383),(89,69823841746828046554710062),(90,113254932422687),(91,118210050646062),(92,126456119107681),(95,1116995521522630702),(97,614087780763925260846740193377),(98,131955220029471),(99,391843407506751519),(101,136903627563189),(104,131956093673519),(109,986399382491619485),(117,436899746691670033),(118,1053968768856612918),(119,120407193927713),(120,1058466322378367130),(121,86871888756769),(122,113260167282721),(123,1121530463204606041),(125,1121523314097201198),(128,8892389116448727490717),(129,132503030603822),(130,2454458797984800438887932544884768),(131,5030634338627616797504768607928366),(132,1121524415823536174),(133,9150621008333282426977),(134,1085494517682487497),(135,927842139223859247),(136,131956093108336),(137,8855364976075170611232),(138,1058472920454783090),(144,12214255649),(145,33551270577037458050113565),(146,74961444308155113199296542),(147,2353036844632617699859971353223240),(148,1080950779504500769),(149,9150517408498549981230),(150,131957100101662),(152,16107430000),(153,10470162465),(154,17614299410440978063892817466552999963),(155,153826074915186848222320720698173475258390),(156,32439284269081),(157,131953677189232),(166,15704399907),(167,8671010167118389461106),(168,513468638280368134),(169,5050914268422475807027587178553370),(170,14905419600110310195234),(173,128658296397920),(175,1080951329394655343),(176,1080990369036755034),(177,12081004712),(179,64986330520783030951092280),(181,100616656707630),(182,127004935774254),(184,127005875298350),(185,9150296661740346408990),(186,119857237205085),(187,932332544577445934),(188,30239724085265),(189,963836847221080096),(190,824258247879999602),(191,1753174),(192,1040432123196325920),(195,69823362131476081516896302),(197,704545),(198,9150621008327846060064),(199,1117021362931564657),(200,7600707119599589908512),(201,9187518998432672448654),(202,8892371075658583056529),(204,87421711687726),(205,65894353213213939002196023),(206,1116992773347041312),(207,10469253151),(208,7748465774756885626994),(209,10994750418568285085706),(210,102815948431406),(211,129204227498030),(213,129205167022126),(214,102266125508655),(215,102816619053134),(216,1080977170468036632),(217,119859250577466),(219,581898014790141574213863211030),(220,1121523315976249390),(221,901211),(223,8523364149783822516369),(224,614090802672497257324189319199),(225,9150666051479267631150),(226,1080977172481302582),(227,98967926169768),(229,8523219970817360396319),(230,62567150477271541508997142),(232,129206173704365),(233,842273747243212914),(234,9150643509287042613294),(235,927828392308236318),(236,8892389092256384262289),(237,128650309918753),(238,9150566931048329642043),(240,126457663111222),(241,1085484072322023622),(242,1080993118353195178),(243,495421800352890894),(244,97318256042030),(245,97318255845422),(246,1058466321506164782),(247,94019452526638),(248,792727004046802990),(249,96768433111086),(250,96768432914478),(251,96768164479022),(252,93469629595694),(256,9150666053675605975095),(258,1035927976296177703),(260,136901479964718),(261,120410215088285),(262,8670811982342277775406),(263,1116992769588944928),(264,1121496924475826326),(265,97318390079534),(266,8892366574258851520558),(267,97318121644078),(268,132503030800430),(269,131955220668512),(270,9150625505885796638778),(274,74961887246224700763660380),(275,110),(277,8634116675671562698867),(278,87421443252270),(279,72844680538322124657705006),(281,1080977172749738042),(283,6936818037214422122542),(284,12148170866),(286,846779546632380530),(287,12282388594),(288,12550824050),(289,1080982120619196528),(291,131949046661146),(292,74961444114490985252610103),(293,131952066551855),(294,117112015798416),(295,2454458797984800258714806901817376),(296,8855418972538098941983),(297,8855364999715811614766),(298,115461137539186),(299,954876934013198478),(300,136355147006072),(302,131953543487632),(303,15705358542),(306,8523382164185217736849),(307,936862535235395630),(309,8670987621623938113618),(310,1035941176274788463),(311,30790016876566),(312,752164366870962246),(313,1035945572240769113),(314,1080966727187955758),(315,72846414752957380297039918),(316,1085494515131858990),(317,103916131229862),(319,8670793972341076508718),(320,1080984320984604719),(327,7932775544971633885210),(328,9150566931048665006139),(329,145657470359730513233985660801407340789792),(330,594280740134904260653415358495),(333,842273745968218226),(339,1117016967100399730),(340,1116996623853338792),(341,1040432129304018990),(342,9187537021624724111406),(345,32989308665898),(346,8855495628300435578913),(347,4095447432779910086682),(348,16375799922),(350,4169464110798558683168),(353,127008291610783),(359,9150643508737554702368),(360,72846451619429977467117614),(361,4888632707463334650042174317420590),(363,1080983764853260320),(364,3758489632),(365,614088082589421177294929420346),(366,136901479833714),(367,4766908537162942745316768503562271),(371,614082943769122485350106357847),(372,120409946300530),(374,4026925088),(375,4026990624),(376,8855477611153751400601),(377,69521130730622216419066004),(378,517946396431867929),(379,129205167038621),(380,50031738896415),(381,5030577385829137700545378296455215),(382,131956831862838),(383,5301985311),(384,1035941176476033082),(387,614089290740184770014723104800),(388,7382769755),(389,3758358557),(390,74961924049638656611827770),(391,68613440102104832433602606),(392,113810124161057),(393,8154447287109207810198),(394,1058448727105191982),(395,8855148756560456712222),(396,102265185058849),(399,981884780230918176),(401,8634058069495463477280),(402,14228750536),(404,436896997912944662),(406,1121523315238363278),(409,72544220187011326518091809),(412,1085481321059459118),(413,1117006517242740825),(414,131955221053470),(415,936862535503831086),(416,120411020517535),(418,41210956511948513975442108873475219488),(419,131956831281199),(421,119857371529246),(422,131957099716655),(423,1080983771161682010),(424,100615985537177),(425,1053921485226065969),(426,8670987641972487200814),(427,15053047625036465766440),(428,932356186828955694),(429,1040455773166624969),(430,103915459821614),(431,16108044518),(432,8855419053356499083357),(434,93469830922286),(435,69520134538887692943245359),(436,1085494517078237230),(442,752167664063275033),(443,70730646931632093518160014),(444,1035911484024758359),(445,8043600137797717377053),(446,16108011616),(447,119311441690777),(448,9150566958534241140768),(449,1062978718233223214),(450,720663361822523425),(451,1058459725644046382),(452,1040432131384459310),(453,113813212414094),(454,119857237147736),(456,1035927981263011886),(457,8523413693780991590447),(458,1040428282355720238),(459,132503030833198),(460,119861063303371),(461,113809185431598),(463,614084151698642259820744990779),(464,8670987648019868377134),(465,1085496717980573742),(466,131955221282874),(467,8120606752),(468,544983387358937113),(469,1058448727910498350),(470,1053944579802603566),(478,932332544376094766),(480,932346290217672750),(481,8670956116773819932719),(482,62871780364720491245666350),(484,1053955574985515066),(487,10200817688),(490,1040445321497026649),(492,1040432130646196270),(493,70730646931632093517832238),(495,8523364137141049483310),(497,1117009268505239666),(498,136903762043084),(501,103366643785774),(504,8375664084310824402990),(505,1824012831176761416),(506,1085494518957285422),(507,842268247806033966),(508,74962256181103973447884832),(510,120410819158130),(512,14295916658),(513,1035946124346056751),(515,14430134386),(516,14698569842),(517,8670987648569691291695),(519,842268248410013742),(520,119852807495711),(521,10671595673),(522,127005942538286),(524,995415378846384278),(525,1085468126920122414),(528,1117012560395837527),(529,1058448729051447342),(530,16617216136993394369355555857257324578),(531,1080990365010223134),(532,581897712522198550910600110126),(533,287235942948317587565823270984),(534,102811988394045),(535,1040453024387555530),(536,48384350765078),(537,569518312129322200471960215577),(538,69823103579789034422468640),(539,1058448720527736864),(540,14832836817),(541,1053945129088532527),(542,1053945127477592111),(543,517961789863288857),(551,153826074915186848222320720699822742700054),(552,4464630029828476837910),(554,8892389088407757897774),(556,102815746162720),(558,8597218666330316947502),(559,129205234262062),(560,1040432126820311072),(561,1117021365079752824),(564,1080993118353580239),(565,1058449279075696686),(566,119311374590104),(567,136355885293757),(571,50583642456138),(572,50583642456090),(573,837755299040788512),(574,1058448728715903022),(575,8670987630975223283758),(576,932341891298746414),(577,1035941174194331672),(579,66524480462880),(582,571992983282032842037309366318),(585,932333094467485742),(586,1062978719843835950),(589,74961444114485487694438422),(590,797232252403957793),(591,968361341327908910),(592,1085494515199189038),(593,1058448728581586990),(597,927827289105096737),(598,1080966175754682464),(599,1040432681274720302),(600,72544220164525770350887084),(602,8006819260534321520686),(603,977334451628072992),(605,132503232192558),(606,517964540790104138),(607,8634058124470977789978),(608,50033282244637),(609,463918595744325646),(610,1040455770146414638),(611,1103511113872875566),(612,1085458779393343534),(613,1058448727104962606),(614,1040432129639333934),(616,842273747042017394),(617,1080993118353317934),(621,194620672491619),(622,1085462629361762350),(623,8670987641972487307311),(624,129208120270962),(625,15705358563),(626,15436898419),(627,15705333875),(628,119861129666661),(629,8043483039808151478304),(630,277331515939561726010775109666),(631,9150548930941860364320),(632,986402131404865678),(633,8523382168583801094294),(634,8855495628299160141870),(635,132505379938511),(637,1085494518957351078),(640,8707642418994327519264),(641,66524480274457),(648,925775),(649,1085496714423746606),(651,824250549150687278),(652,1040424433326628910),(653,596757828733772546724601143342),(654,10201727009),(655,3959881760),(656,711631420736790558),(657,136354610241650),(658,876591),(661,1053962723153830042),(663,842259994824155166),(665,1040449725315407918),(666,71032915266509249379713071),(668,121510599155912),(669,15436726319),(670,945853785933840444),(671,71032915230454062202634286),(673,436899197539835933),(674,925803),(681,72846451511323793389076526),(683,8671005645374336647214),(686,833264898251276334),(687,131951998918686),(688,16108044494),(689,16107044894),(690,9150639016129889771607),(692,1058458625931321514),(693,72544183072846247602348055),(694,118209782366374),(695,131957301805228),(697,508967786224517152),(708,124258908258418),(709,8892393607402762928297),(712,102814739865633),(714,837756945758011425),(715,1085496717511073962),(725,91812979466262),(728,752133577055289366),(729,15705358383),(730,544998783407841367),(731,136353804386393),(732,8634040080386795364441),(733,544988884380098577),(734,16108011567),(735,134154512908402),(736,1099002567986659442),(737,1080992563899260956),(741,8855256889683777863712),(742,8670956116774760267930),(743,9150638961150818443296),(744,136905641074802),(745,136905640812658),(746,284758249259471809359626248238),(747,134704402956403),(748,136355885293748),(749,9150639005139538362400),(750,4464630037525796954194),(757,131951999451169),(759,131953609588783),(760,1040455772025569327),(761,990912328974418034),(762,8523413693231168675886),(765,9150580471538589622386),(766,66524413354016),(767,1058470170803527726),(771,1085496717980688557),(774,131951865233441),(778,1035945575932575886),(782,594277112176858300195380060191),(785,136903292002418),(786,644076875631157322),(790,1058459723496562734),(792,12617998506),(793,11031603344631304355874),(794,1116979579207491614),(795,1053944578527313966),(796,2271877479334687806636249575604240),(797,66526963752989),(798,126454441230369),(799,963883580156223566),(800,436899197137412125),(802,120960977428594),(805,3187043),(808,508967786962714656),(809,4169464113549418127392),(810,127008090284239),(811,262473514573395310948597170186),(812,716158662482206862),(813,1035941176207597622),(814,131955220545595),(815,136354072559709),(817,15436726368),(823,16108011726),(824,9150287688078612643899),(826,9150566962938931265568),(827,1053962173465280654),(828,396364600662482975),(830,15705358432),(832,963870386419859479),(833,1117021365884354671),(839,1117021915708088434),(844,132505379938449),(848,1080992568060010586),(850,120407194804369),(852,1080992565644091446),(855,1053962723153625202),(860,34760528474056617219178528),(864,102815746965618),(867,85772242960417),(868,517967289568944159),(871,34760786755517787174002720),(876,1121520563573293170),(877,103916399558813),(881,136354609979506),(884,1053968771004096598),(893,995414828620832910),(897,1062978720179241074),(911,116562259992721),(914,15704399968),(915,66524413165593),(916,16108044384),(919,842274846687944858),(920,103366643671154),(921,8892389116448727556303),(922,1067469673812541582),(923,455612715171317528545010548880),(928,136350046027809),(936,1017933926604423282),(938,131957100298294),(944,8523382166934332252302),(956,8892389116447921987698),(957,842273746773524594),(963,1058466322848104590),(965,131957100494959),(969,15167873138),(984,101167351980146),(987,1058466323519627468),(994,1121523315238363340),(999,124259109585010),(1008,120410080764018),(1012,1121520564580032626),(1013,134704403030131),(1016,131956832059503),(1017,1035906536960811024),(1019,113813011112078),(1021,30789479956497),(1022,3800470679781707800623),(1025,12349530278),(1027,12617998487),(1028,134705007009907),(1032,103366643630194),(1036,8855495625550381531290),(1037,66528238829623),(1040,8855148803293056737310),(1041,66524144877606),(1042,12415623200),(1045,100616455323807),(1046,1035948325248549047),(1048,8670987648019868508330),(1052,134153036587122),(1054,134152365236338),(1057,113810125013025),(1058,10738720910),(1059,544999333096513592),(1066,986391134678106271),(1067,120960977617055),(1068,8523287577596651708530),(1069,1040440377856114857),(1073,10604380193),(1075,74961001577306090384318496),(1078,968374535870169230),(1079,65289410557456870878118033),(1081,136355885252793),(1082,62125561430054),(1088,9150602976892477169778),(1090,32988570320927),(1092,1117016964482875506),(1094,102816753819818),(1095,32989308649504),(1096,436899746758787103),(1100,513463689941573663),(1101,1040449725382910154),(1103,14161477815),(1106,71032952232058840738758770),(1107,1099007517198532722),(1112,136351656443961),(1114,1080977170870689822),(1119,102815075917977),(1120,7600770169994171777056),(1121,1080992563630825496),(1122,9150580471538992431218),(1130,118210050654367),(1134,1058472920119394418),(1135,517964540790104090),(1138,1080992564033478686),(1142,1053955573106466846),(1146,30789547065375),(1147,1842027227269890082),(1150,1053968764360220768),(1151,103915862761628),(1155,14430150809),(1157,12282405017),(1158,102816686727321),(1161,128650310320175),(1163,14631010397),(1164,846779546565165170),(1165,129206173802669),(1167,66528171720760),(1171,842274297670320242),(1172,544998783340470301),(1174,1098993770350174322),(1175,986375740105891990),(1179,7785422877),(1180,116006262300770),(1184,127008023109787),(1185,130307833036989),(1186,102816753819802),(1188,6862832853051513225232),(1189,1116979576859156510),(1190,55616786528941771532173456),(1191,1117021357562339383),(1195,66528171753532),(1196,1117021364273741935),(1198,7248511035),(1203,986400482137440410),(1205,1017916332539568242),(1207,6567554351181762887706),(1208,103366643630231),(1209,136349642858551),(1210,4243246591742992531498),(1212,131955220938833),(1213,1058472919582457970),(1216,963836847220981792),(1218,463901001343385614),(1222,1040455773166624934),(1223,1053960524197716082),(1225,66524144861216),(1234,120410617757855),(1235,120410953302203),(1236,131956831666206),(1237,1053962723153674399),(1238,463901001410535438),(1242,120960977617083),(1251,508936997617008665),(1252,97310537416735),(1253,1058472919582482546),(1256,1116980129165148250),(1257,1058466323049865370),(1258,9150566931048329642044),(1259,124259512279154),(1261,131951059410991),(1263,129207382008015),(1264,14765744330),(1267,118210788810902),(1269,103366643654770),(1271,100615985537169),(1281,118211594494102),(1284,120960977199218),(1285,544998782669348889),(1287,842273747041992818),(1288,136351858401432),(1289,120410617782426),(1290,1053959970750283865),(1292,1121511768352768114),(1297,1121499123700424818),(1298,15906595021),(1304,846779546565034098),(1307,1080992565912526906),(1308,6567554350629926445082),(1309,544998783340478493),(1311,1058472916629209118),(1312,1121520566325100658),(1315,124259243876466),(1316,129208119681138),(1321,1080990919330308294),(1323,927827290380279867),(1324,124807925784691),(1325,7583686687),(1327,127007620407462),(1330,53331682918429),(1332,3959816224),(1333,6510280733),(1336,981868287690743863),(1337,1040449725315407986),(1338,4058765635258407313450),(1339,134702725243050),(1340,69520835506141545387188306),(1342,1053962723422486682),(1343,1040449725517127830),(1344,53332421459994),(1347,1058460275534569670),(1349,30239791251481),(1350,8375664083211111284851),(1355,544965794635972625),(1356,1085494518957400233),(1358,9150422813659686715424),(1363,63778922963035),(1364,53332219789341),(1370,136903627563122),(1371,73752592536779443454320793),(1372,109962371203209),(1373,124257364795506),(1374,14497276083),(1380,1085496717980852429),(1381,8486488679886492393677),(1383,3959832618),(1384,102815008759950),(1385,50031738896413),(1386,10604478497),(1387,118761685950623),(1388,100616455315570),(1389,129207314800733),(1395,53332421574688),(1396,119303521927200),(1397,4243215057748501389391),(1401,7181393999),(1406,11878752288),(1410,128656685785184),(1413,131957100691567),(1417,409860004838113311),(1418,1121523315976560841),(1421,136355885252797),(1426,85772108693537),(1428,14564114486),(1430,115459191160925),(1431,66528171745309),(1432,100616052662426),(1437,102266796097590),(1439,9150404794860983148576),(1440,120960977641626),(1442,8597025012095827361942),(1443,120960977658043),(1445,534850550051423518200377278608),(1451,118209849516210),(1454,128107668250740),(1459,1116992773615460380),(1469,102265050841121),(1471,1117012562409168989),(1472,517963990765748250),(1473,127008090284233),(1478,544988887332945945),(1479,10470228001),(1485,109412682432649),(1487,102816619479190),(1491,64987511270063823201181838),(1493,65893172495472089247703110),(1500,932332544577454225),(1502,1044962122311327951),(1504,136354006221005),(1507,1040455773099507878),(1515,932333094467453073),(1520,129206643695786),(1522,64685132227683028017020978),(1527,414381199000330269),(1528,136351656902713),(1533,12215115830),(1539,14315123789751940145186),(1541,102816485294234),(1543,53330273763357),(1551,120407194804366),(1553,87421577068602),(1569,4243165518152532746269),(1570,120410080772283),(1571,74959230532233083786559518),(1573,842272098311438490),(1575,4243161012352741466143),(1576,103916131229846),(1583,119857371389982),(1584,1085496716705767622),(1587,63778184716348),(1590,517963990832963606),(1592,436899747497377824),(1593,901179),(1594,62126165450784),(1595,436899747497443360),(1603,544998783004925981),(1608,8855364983771751915550),(1609,100616052662429),(1612,819742001720664094),(1616,101167351988383),(1619,100616052662414),(1620,824246153520562329),(1631,65288746528713412862705809),(1634,517972787932512298),(1637,124806650757288),(1642,1117012562409136157),(1652,136899801776158),(1655,103366643867802),(1657,1040418382992457758),(1662,66528171753501),(1666,32989308600346),(1667,128658296397871),(1677,98967590600800),(1682,391843957598109727),(1693,102264782405665),(1699,128656685785135),(1701,9150404802557564420126),(1703,843823),(1711,126457662529583),(1717,136349106503713),(1718,12215107694),(1722,8043465016612944609304),(1723,1080981568514555993),(1727,436899197539844125),(1732,131955220668463),(1734,8855274911782358220830),(1737,981863890114289680),(1739,8855419025868774957083),(1743,8043708243427744768027),(1744,127005942538409),(1745,8043744286519219970071),(1746,544988887333396512),(1761,1117005969499996217),(1762,75263491412736369298186390),(1764,1053962166686457949),(1765,1116992773749678110),(1767,1080947480969617441),(1774,1116978477548707933),(1775,1080949679992873053),(1776,113260301500449),(1781,47757883046036669026664478),(1784,53332488618016),(1793,118210050850999),(1795,9150553451042148909206),(1797,98410250362909),(1804,7896044216647773003834),(1806,120408805474463),(1807,12550840477),(1811,126457662529632),(1812,1053968769125048378),(1813,1053968767111782428),(1814,1053968771272532058),(1817,72543592795042589885022240),(1818,1080990366889271354),(1819,131956831281248),(1821,53332488683552),(1827,63778184716347),(1831,102815008759953),(1832,116010759012502),(1833,7583785007),(1836,6789108968389319205000),(1839,120409074098346),(1844,1035914782559707169),(1846,1053962173397459034),(1849,119857371365409),(1852,1080950781651591198),(1856,925743),(1857,119311038160928),(1863,109407246106646),(1866,1121496924475957398),(1872,517963990765379610),(1879,819738701508083743),(1883,30239791243289),(1885,12483526717),(1892,4095659120107291377690),(1903,8855419042361449373723),(1904,1117019165250486383),(1908,544988887400505376),(1909,391858252256043039),(1911,7382425631),(1912,1058466322848489614),(1915,30239925461017),(1921,10604445729),(1922,66194370657973198062354454),(1924,15705161775),(1929,132503365943350),(1942,10604101662),(1943,1067457027952148576),(1949,4464630029828477116471),(1952,1695854),(1958,129207314800791),(1959,1085495068377850032),(1960,16107814959),(1961,647215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c7a781d10359 0x27442e689670a0a 0x102c08680db13c2 0x29a206dc47306e2) (w 0x37c21e6c64b180e 0x136c12443d1884a 0x36c28f8287079a 0x1f043c8834502fe)) (q (w 0xb3c183871d0fa6 0x13e429b8269061a 0x89c2c18201000e 0x2b411340db8046) (w 0xb3e18c875d0493 0x2b5409281011bc1 0x16bc1e187a4824b 0x2b43c185c71e76))) (q (q (w 0x160c114818b024a 0x8c10082cf044e 0x8e003801701b6 0x8c38280ad0f81) (w 0x36c0038017044e 0x5c1258a3e8047 0x496418897a81b7 0x2f1c038811d03de)) (q (w 0x148c0b1853f003e 0xe8c1fa81151492 0x89a00fc61109c2 0x8c51f801f01b6) (w 0x17c206dc007002e 0x19d2100c3250662 0x1a3c00b8a3f022a 0x8065648200859f)))) (q (q (q (w 0x1c01185fd059d 0xc1e1e882ec859f 0x147c183844b15cd 0x160c3c88201081a) (w 0x1f4c3e082d50376 0x1ecc32f876b0e3a 0x138406d868f059e 0x28fc00f811502fe)) (q (w 0x9a40038023002e 0x60e0c18162859f 0x8043e7806f1085 0x92411385830f06) (w 0x5c51f801f09c2 0x1c01180db059e 0x111c5d5401784d2 0x119432a821a8047))) (q (q (w 0x1adc00b8007044e 0x36e3ae82291dee 0x6c2100c0b11ce5 0xb0c45a82f5003a) (w 0xf943e282270466 0x1552167c007002e 0x15ca0d6c371035a 0xb7c06f8df11d76)) (q (w 0x37e3ae86ed0632 0x2b3a16fc0e50779 0x18c56a430d8452 0xb7c18680de868b) (w 0x27840478f4d0922 0xe8e1b88555032e 0x7d43e586250f09 0x15540fd85d506c6))))) (q (q (q (q (w 0xbbc159819705da 0xb541148537025e 0x303c02b81308567 0x6c4209800d094a) (w 0xb5415988b5087e 0x5fc1d1821b0466 0xacc0d68d888567 0x15bc16781ad844e)) (q (w 0x6b2159c0170c1e 0xacc1b789e1085e 0x31cc1d242cf800e 0x6c4232801c86df) (w 0xb0c11988b505ea 0x1c00b801d86de 0xacc51282cf035a 0x12f20d6c0170c1e))) (q (q (w 0xace3ae875b092e 0x7940cb817f061a 0x368c22742cf835a 0x1ebc3d386f50e22) (w 0xbd616a826902fe 0x1e92058c17f0162 0x8a405886f705f2 0x16c28583ba8163)) (q (w 0x21140fc83650442 0x153405880470902 0xd8c1598007059e 0x11da167c1ad02fe) (w 0xfbc5c080d518be 0xb3c08f80a11ce6 0x5fc0d683630566 0x195c1e58df081ab)))) (q (q (q (w 0x34e1ce847901a6 0xcfc11687f707cd 0x112406986ed008e 0x14dc0cd8c770896) (w 0x1d7424b87670ebe 0x1f140bf875b07de 0xc620cdc017000e 0xacc0cd82cf8b2a)) (q (w 0x5c00387c502fe 0xf9c02d81f68337 0xcfc05087f70a16 0x2c202dc359008e) (w 0x153c0cd805b0402 0x1f140bf822701aa 0x15bc0d68007002e 0x2c611981b280b7))) (q (q (w 0xd8416a86510c39 0x2c4113821b116a 0x2e0c56b832481ab 0x104c006419b87ca) (w 0x80621f8ad30362 0xd3c114819b02fe 0x5c05880d5044e 0x66e02d81ad000e)) (q (w 0x22d2186c05b06dd 0xc3410d812f015a 0x16e003805b0336 0x36a056ce330eb9) (w 0x1c32a889b1d06 0xbe417a87a481b7 0x89c6c680db0337 0xe1c056822906da)))))) (q (q (q (q (q (w 0x341217ac1ad00b6 0x12d40bb80c91d76 0x6242eb85f908da 0x142c0fb822104ba) (w 0x2f842a781970a0a 0xcb419f8359070e 0xdb419080470e6a 0x6b400b80ad05ea)) (q (w 0x626003805b070e 0x218c28e81770265 0x16e02d83870312 0x6c20c4c7a70d71) (w 0xb54089849f0026 0x4e113821b06c2 0x5fc0c48201044d 0x2c406a82290026))) (q (q (w 0x4bc45a40138a6e 0xad4058c2270436 0x1c02d801301ab 0x2c4c380405b835a) (w 0x25411385770f5e 0x62612582268227 0x15dc2f541138226 0xccc1134201844e)) (q (w 0x44e00381130402 0x5c30781ad00b6 0x257406f822680b7 0x27840bf80190922) (w 0x7442ac87c50902 0x1c1b885550ad2 0x37e02d81a7002e 0x34a06dc0db1b19)))) (q (q (q (w 0x31dc159844b0892 0x1f14376817f07de 0x125c10983870902 0x1d9c3ae875b015a) (w 0x5c00385370ebe 0x34e06f805b034e 0x11c1cd83b101b5 0xcd419687c5150e)) (q (w 0x66a06dc017000e 0x18b46c6419b8452 0x34c113805b0336 0x120206dc0df01b6) (w 0x69c06980db15fa 0xa0411340d380b6 0x5c30780d30226 0x1c00b801d01a7))) (q (q (w 0x1ed436787bc803b 0x1e14386813681b7 0xbbc14380970aea 0xfcc07540df85aa) (w 0x29a40aa83290c72 0x37c38c87cb0f1a 0x25c17782870512 0x25e453240df85aa)) (q (w 0x22d420986a5001a 0x6d411381b101be 0x36c00e817f087e 0x16c06983a50a6e) (w 0x4a00ec0d31ea2 0x183c069801d0226 0x25247784013802e 0x2dec09f812f00b2))))) (q (q (q (q (w 0xd1200ec39d0eba 0x1fc56a40d381de 0x74114824910c6 0x76003801301a6) (w 0x7403fce810f79 0x5c003860f01a6 0x1a94346401d8026 0x1d7418c8d3b027e)) (q (w 0x3bc45a8c7281a7 0x34c32e8f51025e 0x5c307801d0026 0x12741cd81f4803b) (w 0x34e12481a710c6 0xe6c04b85b103e1 0x62c431849d0dee 0x34c05082cf034e))) (q (q (w 0x16c00382cf0452 0x44a02dc013023e 0x7400b805b0c1e 0x4c06a8006803b) (w 0x4e00b860f003a 0xc9400ec4011481 0x2c5423480ad070e 0x1c00984e1002e)) (q (w 0xc9202dc7671d02 0xab400e86d906aa 0x944056c4e1162a 0x5c270846900b6) (w 0x1c009853719e6 0x29a402b811080b7 0xb54204814f0922 0x4c02d83a5044e)))) (q (q (q (w 0x22641a740d3800e 0xe9406982270436 0x4c29b8cf300b6 0x624056405b800e) (w 0x16c0098007002e 0x38ec209863e81a7 0x282450984910966 0x86c2ba8a490812)) (q (w 0xdcc1c7870281ab 0x35436c89cb034e 0x89c08a815f003a 0x1c00b84e1055a) (w 0x3d44069805b0026 0x137c192405b81a6 0x138458a80ad003a 0x14dc0628cf2803b))) (q (q (w 0x1c00b8013003a 0x292404c40c580b6 0x47c0098007018a 0x4c00e8f5100b6) (w 0x5c3078017000e 0x4e001894a800f 0x230a00bc00706bd 0x64c02388e51dee)) (q (w 0x139c3c58b1505e2 0x28dc32085c2803b 0xe1428e405b800e 0x34e02080c5823e) (w 0x15c43e381370f75 0xb541778287029a 0x15ac17c86a1001e 0x2394001801d02fe))))))) (q (q (q (q (q (q (w 0x8a43c5801704d2 0x3560038227146e 0x170c06dc4a50579 0x15c43dd86bd02ee) (w 0x1e2c28f828b05aa 0x1a841f7805a81bf 0x1ef435f800f02ee 0x740bf828b01be)) (q (w 0x1e2c06a851f00c2 0x5c1138a370452 0x4a200ec269000e 0x1ef43068dcf02ee) (w 0x16e3c580810ae2 0x1c00e80d5844e 0x37e1a68226803b 0x1d9200ec007003a))) (q (q (w 0x3ae3b380070a8a 0x1d6a077c0470659 0x16ac31b411195ce 0xc2b141138116) (w 0x4a62328654822b 0x1c0c784350e49 0x1c1348061022a 0x1860038561002e)) (q (w 0x46a08ac00701bd 0x47c00380d30226 0x18400380d48227 0xff455b4061822a) (w 0xd42e884a908ce 0x45609c86bc806b 0xff40068e0b0b7d 0xe6c3b080350ba2)))) (q (q (q (w 0xd41a98a68806b 0x5c11385710f16 0x1c00e80eb00c2 0x1c6e482bc806b) (w 0x45209bc57105aa 0x89c2b88137006a 0x36a01ac00701d6 0xd4c54540db85aa)) (q (w 0x5dc35e80a10286 0xd467980db0b86 0x5c075801d0ae2 0x7600382270f16) (w 0x3b2201ac00f0f15 0xd43508edf092e 0x1f7c11380eb05aa 0x3b2201ac007003a))) (q (q (w 0xb543708ddf019e 0x33c0bb802c819f 0x1c04077800f0d42 0x1e2c00e87df006a) (w 0x18400380eb044e 0x37c0038729002e 0x37c06a400f800e 0xc92007c00f000e)) (q (w 0x11c60f40178662 0x1b9466a839e803b 0x1f8a00ec177003a 0x17f4341402d8a4a) (w 0x89c30780071c52 0x8b435d4035801e 0x15e409e80af1cd2 0x20411381db02b6))))) (q (q (q (q (w 0x35aa01ac007006a 0x44c1468973045a 0x2be47b835680c3 0x9a41e482db0ed5) (w 0x33e0038227006a 0x372c146853312b1 0x89c01a82690a3e 0x256206ac0070006)) (q (w 0x372c1468973003a 0x9a406a817f0a3e 0x33c0018227000e 0x742be85ce803b) (w 0x761138007019e 0x218c56a804f11d9 0x76c03081db023e 0x1c134801d00c3))) (q (q (w 0x760018227001e 0x10e406b85f30221 0xd419a865504ce 0x33e11380070792) (w 0x33c0bf83750c6d 0x29ac36681770d5a 0x1d74376821d008e 0xd400383c90ed6)) (q (w 0x7600e8003044e 0x33e00e800302e5 0x14cc06ac5fd12b1 0x29ac16a829281d7) (w 0x2d9c3e9871d1bba 0xa341438289129e 0x67413481770a3e 0x89c00e80eb02fe)))) (q (q (q (w 0x33c1348007006a 0x354134801d041e 0x761138007003a 0x9a400e857d0bb5) (w 0x9a40308227000e 0xc113800f000e 0xbf4003c00f0c1e 0x7606b83bc801f)) (q (w 0x1bac38280b90ded 0x2fea01ac003000e 0x2941554061800e 0x8c45ab8e18819f) (w 0xe6c13f890b053e 0x3563ad8e3315ce 0x89c71a86c902c1 0xdf427284691352))) (q (q (w 0xa7c13f814a81d7 0x741e082a501df 0x11c00780a50236 0x3ae1af861101d6) (w 0x1d72088c0a505bd 0x4ea06ac61101aa 0x89c71b81610ca6 0x2ad430a837101aa)) (q (w 0x44e007861101d6 0xd7a08acb0b0365 0x286413e41138226 0x46e11f8f4d0812) (w 0x46e08d84e313ad 0x354256829518e5 0x3ac007811b1b1a 0x356089839b0c22)))))) (q (q (q (q (q (w 0x3545858c730229 0x1844075800f0236 0x28400e80ee81ab 0x11c05282dd0782) (w 0x7401283da803b 0x3ac06a800f0222 0x36c365400f8c22 0x767788059044e)) (q (w 0x124400e839b0b95 0x1d143a7837113c2 0x194c113401d8eaa 0x1d3c3a2801d0e86) (w 0x105200ec0070e76 0xf640fb81c7053e 0x7ca012c1710412 0x5c40b181a71392))) (q (q (w 0x1054142829f1b1a 0x7410480250736 0x143a06ac611001e 0x5c406a84e70212) (w 0x356308800f003a 0x35402380250039 0x682012c611001e 0x102416e84af075a)) (q (w 0x28dc0d940d5847e 0x8fc41284ae81b7 0x9405680d501b6 0x3e007801d0c22) (w 0x3c0c1cd890b04fd 0x34c653401d90c6 0x48408f801d004b 0x19da00ec007001e)))) (q (q (q (w 0x2c2c7a040ad86ee 0xa7420a401d803a 0x218c781839b04fe 0x218a012c11f004a) (w 0x1c09080250036 0x6c06986368037 0x48400e8171004a 0x329a007c007001e)) (q (w 0x11c067401d808e 0x3c02286ea804b 0x1160038bfb000e 0x1bdc00187050172) (w 0x33e007860f0006 0xf12069c2d1001d 0x52c014810307ba 0x35c1418ab91422))) (q (q (w 0x741e08073120e 0xcc1978325077a 0xa4200ec047014a 0x35c1b181dd0172) (w 0x2941de80470c2a 0x139406780d30cea 0x11c42204029808a 0xcbc03a8321174e)) (q (w 0xa4019801d0782 0x2941de8047001e 0x56a00ec045019e 0x245c11384471c76) (w 0x21b403a80d70882 0x7408880ad0156 0x183c0678047008a 0x263c056401d801e))))) (q (q (q (q (w 0x9540b584548053 0xef41e0807515b2 0xa2019c047014a 0x11c00780330222) (w 0x76022801d019e 0x7400181810dd9 0x740228025008a 0x1bb200ec00f0c1e)) (q (w 0xc4401a40258a3e 0x28400d4029803a 0x183c00e811f0052 0x353c3a5400f801e) (w 0x7600780070037 0xa63ee80b90f71 0x740078f410b02 0x255c56d86f4803b))) (q (q (w 0x1bdc1ea82d515ce 0x7438286ed147e 0x15f47a040338006 0x3c01980458dfe) (w 0x3a0400740338006 0x1bd40098e468143 0x1bb456a86f70202 0x1c0400e8a3f0066)) (q (w 0x1bfa009c0030142 0x3c00980338a4a 0x1c5fd80138006 0x274c2858e508143) (w 0x29408680e50b9a 0x74007840b06e2 0x314404140cf8026 0x52c50882af004e)))) (q (q (q (w 0x45c54380bb0832 0x227c03a84f702de 0x29fc20b81bf1ca2 0x7419a86550156) (w 0x3282013c0cf0026 0x21414286d50282 0xb54494851f1b4a 0x4c013867502fe)) (q (w 0x20e30880a1019e 0xb541a885030d6d 0x9c33a808303ba 0x28430880cf0026) (w 0xcec1a886708107 0x1f045bf83ef18ee 0x5fc33a80830f66 0x4c27c80cf004e))) (q (q (w 0x9e00e80a10c22 0x28401387790039 0x24bc35e40278c22 0x147c49482990dbe) (w 0x3c2928765014a 0xb40508013004e 0x1af2041c027001e 0x27bc654869d0b76)) (q (w 0x31dc24c86df01ae 0x2841ea8013001e 0x20c01387ad003a 0x3c016800f0a4a) (w 0x244c1134083804e 0x9c0078083019f 0x10242fd8a088107 0x20e04180a10026)))))))) (q (q (q (q (q (q (q (w 0x3c29283d50645 0xb4041801d004e 0x76013800f019e 0x4cc5c7809f17ad) (w 0x48408f8c93023e 0x4e0038013003a 0x7600780070bdd 0x7600e860f0025)) (q (w 0x3a013c095001d 0x3a016c01d01a2 0xc5c013802d04a2 0xc92013c00f004e) (w 0x2c179871f150e 0x26c72c807d1b8a 0x218c56a8009023e 0x741a28f03054a))) (q (q (w 0x394c3de400b8026 0x9c18c800f025e 0x1bdc2bb8308803b 0x39cc007801d0e02) (w 0x3a005c0270016 0x4c307800b01be 0x2c0c4800e8017 0x89a005c0130c1e)) (q (w 0x3e0058007038a 0x4e3f884610465 0x72c1a7808f0016 0x89c11988b50fe2) (w 0x2fec007c00b001e 0x4c113401d800e 0x3c098801d0016 0x4e005882c801f)))) (q (q (q (w 0x760018c730dd9 0x4ca013c0d7171d 0x2c058402d9926 0xa946504083801e) (w 0x2544f78b8e812b 0x48408f802d023e 0x3c3088083000e 0x1cc03480fe801f)) (q (w 0x58c0e4856d0042 0x10540f982d3053a 0x1c1400585170206 0x1c00186eb032a) (w 0x2c3788f53001e 0x8600180350dee 0x2c00181d7044d 0x18d401240218042))) (q (q (w 0x84016c003004b 0x840a3802c8043 0x28c02582aa8043 0x260400386eb0016) (w 0x1bc438286f7078e 0xc01086870016 0x860018025006a 0x2c012cf530de1)) (q (w 0x860018021005b 0x2c00e892903ad 0x8436286ed0e0a 0x7600186f70006) (w 0x3c00582d3020d 0x1bac781803510c6 0x7400480070006 0x196a001c003005a))))) (q (q (q (q (w 0xa00ec00b000e 0x2a72001c00f0c1e 0x39448b822518e6 0x2c0528659023a) (w 0xc020822d00c2 0x1c00e8b3a8043 0x81c2768600803b 0x129c2e383a7052e)) (q (w 0x11ec34b888f190e 0x1d7438987c10dae 0x3c2c3800b10ce 0x24bc0bf802d9d76) (w 0x4e00e809f0026 0xb44ea80c302fd 0x4c1a88ebb0016 0x1ada009c01d013e))) (q (q (w 0x763ae87c10e4e 0xc0477087270905 0x14dc00982270016 0x97a009c0030042) (w 0x14ea009c0130016 0x106a009c0130016 0x17d4665848f0a9a 0xb0c07283891ca2)) (q (w 0x3c0058513014a 0xaba010c1710006 0x20ac1a0802d8176 0x17d405583df0712) (w 0x5c401084e71532 0x4c001800b00c2 0x116c6bf4021801e 0x1d4c3a186ab0d96)))) (q (q (q (w 0x66426481710e8a 0x3c0038041045a 0x381c19b40358006 0x15242d3824d14be) (w 0xda429482a11532 0x39440b184bb0836 0x144c20a80a50712 0x5c4001800f0016)) (q (w 0xe24016882a80d3 0x2ac1ef80870882 0x139c54c85150bea 0xd4030817100d2) (w 0x4c001800b0042 0x3d4c39f4021801e 0x840058007005b 0x1a60a28e1c806b))) (q (q (w 0xb0c2db8aa90039 0x4c03489ef001a 0x1d5a009c003006a 0x2c11385830322) (w 0x4e0108013003b 0x1d5c6cf8a57056d 0x8400582270b06 0xc01a89ef0026)) (q (w 0x4c00e80208027 0x1c64981208027 0xa00ec11f0006 0x4c010c01d0072) (w 0xc005810e806b 0x1c0098121006a 0xe67a980f4800f 0x1c01a80130016)))))) (q (q (q (q (q (w 0xa003c00f0c1e 0x9b4770401380c2 0xd60058013044e 0x1c01a802f0005) (w 0x1c3d840358026 0x160c3ab88250006 0x4c0058035044e 0x2dea003c01d0007)) (q (w 0x2c01080070956 0xe007860f0006 0x139426940078562 0xdc43f0400b8006) (w 0x17fc272800f8006 0xa009c00306e2 0x2c074801d8996 0x3ba43f1400b8006))) (q (q (w 0x26d41b18491198a 0x860018c4500ee 0xb2a005c00b06bd 0xa01ac0030a56) (w 0xb8c0014061846a 0x1ce0d4800280d3 0xa041c1ab0005 0x3a400140878482)) (q (w 0x2860708002812b 0xa051c0e70005 0x36400140b18582 0x30e07180028177) (w 0xa067c0dd0005 0xb2400140d1858a 0x356163800281a7 0xa06bc2cb0005)))) (q (q (q (w 0x8ec00140d9834a 0x37615d800281b7 0xa070c2e50005 0x22fc00140e3857e) (w 0x39e486800281cb 0xa074c77b0005 0xd9c00140eb94ee 0x3d61c1800281df)) (q (w 0xa07fc9b50005 0x18c400141018d82 0x42640c8002820f 0x308a089c7e90005) (w 0x2b440014115800e 0x47640880028237 0xa09bc3a10005 0xeac00141399072))) (q (q (w 0x4f620780028277 0xa09fcb9f0005 0x2514001414391aa 0x5364468002828f) (w 0xa0a7c8810005 0x2464001415592e2 0x5ae493800282bf 0xa0b9cc450005)) (q (w 0xfac0014177925a 0x63e4b580028303 0xa0c8c3f10005 0x191400141939c3e) (w 0x66e1fb80028333 0xa0cec1d90005 0x380c00141a18806 0x69e2118002834b))))) (q (q (q (q (w 0xa0d4ce4f0005 0x27ac00141ab99de 0x6c622c8002835b 0xa0d9c2370005) (w 0x10ec00141b59896 0x71621e8002837f 0xa0e3ca0f0005 0x11ac00141c988be)) (q (w 0x74623e80028397 0xa0ebc47f0005 0x1b6c00141d99446 0x7c613a800283bb) (w 0xa103c4950005 0x201c001420f9462 0x87621b80028427 0xa112cb470005))) (q (q (w 0x128c00141af835e 0x8b611780028453 0xa117c72f0005 0x181c00142318536) (w 0x17602e80028467 0xa11ac8590005 0x74c0014237948e 0x8ee263800283a7)) (q (w 0xa120cb450005 0x397c0014249951a 0x93626980028497 0xa106c20d0005) (w 0x75400142519576 0x956371800283ab 0xa059c0b30005 0x2fc001425d9816)))) (q (q (q (w 0x4ae0958002817f 0xa133c8550005 0x1c0d142698b22 0x68e10a8002800f) (w 0xa044c0890005 0x61c00140b7816e 0x8562978002830f 0xa136c4f50005)) (q (w 0xc3c00141ed83da 0x9fe268800284eb 0xa140c9a70005 0xc5400142918aae) (w 0xa5e2168002852b 0xa14cc2f70005 0x90c001429b8852 0x94e12980028487))) (q (q (w 0xa11ec23d0005 0xd940b140038e62 0x162209ec13d0557 0x25406b42ad8812) (w 0x3b424386828563 0x3541668083044e 0x38ac2e389368567 0x28433e82270d06)) (q (w 0xab41598083056b 0x1f72156c08309c6 0x124471d844d0042 0x19f40bf807701fe) (w 0x5cc07f8a130626 0x2c40cb806f00ee 0x21c04182ad01ba 0x3e40324021855a))))))) (q (q (q (q (q (q (w 0x832032c2eb01fa 0x61403286990952 0x12ec0b180ff03e6 0x72c12e804b00ee) (w 0xac404a8065852a 0x4c010800b0346 0x3f6458821c81bb 0x9da07fc0870561)) (q (w 0x123c509845d0762 0x1dc25d81630556 0x68c01a825d01ae 0x616010800b056a) (w 0x8601080ff01ba 0x2b54050806503a1 0x2c0d180830026 0x171c49c8a7c80cb))) (q (q (w 0x2843a084d9009e 0x47c31e886315aa 0x40c28d40dd8102 0x28406e86af01ff) (w 0x840328ad510c6 0x2a010c00b0346 0x56a010c0210c1e 0x19611386830172)) (q (w 0x2c01081ed0c1e 0x860f6825e8017 0x286272824d06bd 0x6ea06ec28d0439) (w 0x3520adc7a51c6e 0x1fcc1dc41ed957a 0x2a040a9836307a6 0x125c1478891077e)))) (q (q (q (w 0x35b20b0c22702c2 0x1b40648161084e 0x28400580830202 0x286337835f0c22) (w 0x56c0508215025e 0x3743a140a18016 0x56c2e38aa682b7 0x4ac27285510ab2)) (q (w 0x1b414741618106 0x5ec04181010192 0x2c0b0815b092e 0x28430780830256) (w 0x56c30780fc82b7 0xce443140fd8142 0x3f604180a101fa 0x1220adc4e5026d))) (q (q (w 0x183c07e81e101ba 0x33c00e40498142 0x3f40ad804915aa 0x64c0b140498016) (w 0x111c06781ec81bb 0x179c71586e9059a 0xa3467e88470c06 0x1a0c71685c7092e)) (q (w 0x3f60058049044e 0x3f43a180ed0375 0x1ba2076c00b0092 0x1a0c271844d046e) (w 0x3f45738e2c81fb 0x3b4024800b044e 0x12433e80a10c1e 0x2840d180ff10c6))))) (q (q (q (q (w 0x126024825f0092 0x4dc050c0b90255 0xfbc3ca40ed8106 0x3cbc48b8b5704d6) (w 0x33c068837d0836 0x20c02481a701b6 0x2c3d284e5040e 0x12400584e501da)) (q (w 0x21cc1cc855281fb 0x1d413e817704b6 0x57c1ce861100da 0x3f40d7823f038e) (w 0x3f6024800b0106 0x2b42b6832704e1 0x1f743f180b10cee 0x28405c810b017e))) (q (q (w 0x12407e80648143 0xd7c307824c80cb 0xe6c0cd40fd89ca 0x19430780fc82c3) (w 0x58c14f880281fb 0x5de10480d903de 0x6bc041827f09d5 0x9420bdc60f03e2)) (q (w 0x2c0bd81a389c6 0x5ee024806501fa 0x3406482cd1471 0x20c0e8815f04fe) (w 0x5ec3d281a3047e 0x2e02480fd0016 0x2b5412880cf04e9 0x19410480fd0016)))) (q (q (q (w 0x3e4106400b8092 0x1dc0378857022e 0x28c0eb81d10396 0x2c27281850093) (w 0x47c24989aa80cb 0x1394051804900ca 0x11c14840498016 0x2dc1ed406582b6)) (q (w 0x124032825f01fb 0x1d4415340498016 0x2c051801d09c6 0x30c00e40658092) (w 0x3f4024c0490016 0x12412f800b00ca 0x19613481148093 0x12400581110041))) (q (q (w 0x139407680a08043 0xef2050c39d035e 0x1e943ca811505ce 0x2dc1ce81af0142) (w 0x3b6061810a8143 0xfbc57585dd09fd 0x138c3dd825109b2 0x1e543dc832b0f4a)) (q (w 0x3f408a81a681fb 0x3b43e08e270f06 0x2c05b80210142 0x25d413940218092) (w 0x1260bf8f05142a 0x1624024860f1615 0xe440378197183e 0x4c2718021016e)))))) (q (q (q (q (q (w 0x11c27883630116 0x2c05183bd00e2 0x75c30781e48093 0x84041801d09ca) (w 0x12412f800b0146 0x198c009867c8043 0xa5405640138042 0x72010c0b7008e)) (q (w 0x8412f802102b6 0x2c06180130016 0x7608f80988027 0x2c061800b0026) (w 0x4c05283bc8027 0x4c0d3825f0016 0x4f2005c00b0186 0xc2c362401384ba))) (q (q (w 0x2b52010c7051932 0x2bcc39f4049819e 0x231204cc7430e9a 0x1aa2050c1990812) (w 0xe52056c6a1189e 0x121c35440ed842e 0x89207ec2cd044e 0x19541ad82810a72)) (q (w 0x7dc24380be8223 0xa2414981cc822b 0x1f8c6ee80971a4a 0x121c3e9871d0f82) (w 0x1bdc31d8704827b 0x4540b281ef027a 0x58c0c98245001a 0x36404184e707ea)))) (q (q (q (w 0x28ec3a24115859a 0x13ea09ec7530d96 0x4f20adc00b03d2 0xfd40b18193022a) (w 0xb3406c808309ce 0x4440ad811582fe 0x2c308808309ce 0x26340f786768223)) (q (w 0x1eca0adc083066a 0x19dc1938487189e 0x4f408a8d4b03d6 0x3641fa81630326) (w 0x139c0ad817f059a 0x2c06a81110106 0x142433b41118c22 0xe3208ac08303ee))) (q (q (w 0x184088415f8842 0x184400583f502c6 0x44604184e701b2 0x4f40bdc48704b1) (w 0xfd40b18069059a 0x2c06c808309ce 0x44606a81110c22 0x139c1fa806102c5)) (q (w 0x44406c800b0c22 0x2bcc20841118106 0x2b541fa80dc830b 0x20c06c84e70222) (w 0x4f206ec6110016 0xa6456a8111890e 0x72c12e82cd02c6 0x2c30884a103aa))))) (q (q (q (q (w 0x384088413d81ba 0x4c1668163017e 0x66625080d304ba 0x18420d1c4ef0e85) (w 0x66606e800b0332 0x13c05a80350309 0x20456a886300ba 0x37409e8199023e)) (q (w 0x11bc2df40358c22 0x10c206ec4070caa 0xfa44a686810676 0x9840a485bf0572) (w 0x58c154827504c6 0x4f60bf825501b2 0x3bac3a18da50e89 0xc8458d85bf07d2))) (q (q (w 0xda419383b304ee 0x13e409e82790a52 0x5fc06c808301fe 0x150a06ec0a101ba) (w 0x52415c80bd0676 0x98c1308b9b001a 0x58c33b82a904ea 0x2fc3d987c104f2)) (q (w 0x20c07f84f901ba 0x352c050825501b2 0xd408e8087059a 0x1abc050c6110016) (w 0x26205ec0350106 0x250c2d340dd82f6 0xb3405e80dc81ff 0x286050808301aa)))) (q (q (q (w 0x135c2bd8a750821 0x13c44480b50d5e 0x204431806900ba 0x354050811f15aa) (w 0xd40cb8083010e 0xd601a81010c22 0x13e1138ea10d41 0x25401a40a1801a)) (q (w 0x126c46f8420817b 0x5fc48b81a3012e 0x2c0ad80cf0042 0x20c27380350192) (w 0x2ba425f4021817a 0x33c03a89170882 0x20c01a80c900da 0x126a06ec021017a))) (q (q (w 0x26404b82270aca 0x372c42386f6827b 0x5fc23185c7027a 0x20c05e802101ba) (w 0x121a010c0350092 0x319a06ecee9052e 0x4f63a1874505c2 0x3743d982e112dd)) (q (w 0x245c0bf85c5027a 0x2544a08139001a 0x2c407180c9035a 0x3760058021006a) (w 0x3740adc253044d 0x1594535417b8042 0x6b20c2c227160a 0x666010803501c6))))))))) (q (q (q (q (q (q (q (q (w 0x132405f881b0131 0x21cc23881590e6e 0x107c22385d90a16 0x280c22084450b8a) (w 0x1e4c03a80670272 0xd4071819900da 0x840bd80dd0106 0x2b9a0bdc0bd0016)) (q (w 0x89c7368b050aca 0x5fc05e80dd0106 0x6b456a40dd82f6 0xd4071802101ba) (w 0x34243837a8043 0x25406781c9059a 0x37601080350256 0x4420bdc06d13cd))) (q (q (w 0x40c0254111859a 0x5ec52c81f903e6 0x245c46f4103826e 0x33c081817f02be) (w 0xd406e80bd0192 0x41a06ec0210c22 0x84067812b0222 0x3a843654103806a)) (q (w 0x41a088cd250e86 0x2fc04c8487059a 0x40c06e802103ea 0x264c2314137817a) (w 0x2f409b81fb0132 0x17204cc0dd0206 0xd406780f3033e 0x3f4083405d8132)))) (q (q (q (w 0x8402e826d0256 0x12402e815b0016 0x121c09e4099806a 0x3416685bf0b8a) (w 0x41c05f808700ea 0x17404a81f5019e 0x20f205ec0350042 0xe5c0b1823901d6)) (q (w 0x2c04c84a1017a 0x12401a802100ba 0x36c0594021806a 0x840e184e70106) (w 0xc741f140358016 0x51c0b18235066e 0xe740b580e9041e 0x8fc2b680d9035e))) (q (q (w 0x17605984cd02e2 0x840e18035047e 0x9ec10940358016 0x2a6428781630482) (w 0x5c404180d909ce 0x2660058021006a 0xe5c257819109f5 0x5c404c81f3045a)) (q (w 0xd60058021006a 0x8fc20a805d029d 0x860058021006a 0xd609680ad044d) (w 0x221202ec0830ac1 0x89a02bc22700ae 0xffc04ccb2d0ca2 0x4541c58019064a))))) (q (q (q (q (w 0x64c286851503de 0x58c03080d5059a 0x8458a80d90372 0x2b604184e70016) (w 0x17e419286fb1681 0x13c428483af06d6 0x15a059c00b03ee 0x2cc1da812d0022)) (q (w 0x51c0c980830032 0x18406a8263059a 0x2c5406c81b902c6 0x5fc01a800b0042) (w 0x139c0568327066a 0x20c2b0800b0106 0xd6066804e8023 0x354056c2cd05d9))) (q (q (w 0x139c0dc816300c2 0x36400580210106 0x2b52008c01103f6 0x139c0dc81630326) (w 0x8406c800b0106 0x18604a80118022 0x172027c04f02fd 0x33c006804f1282)) (q (w 0x44064808300c2 0x15c09640118016 0x1dc244849113a6 0xa142888be4809f) (w 0x12cc283841d0bf2 0x3b40b181dd091a 0x13c53e804b049a 0x122450984f31012)))) (q (q (q (w 0x641118077059a 0x35c069801300de 0x44005802104ba 0x6601a85c28027) (w 0xd60b180e101a5 0x17e2025c33501f6 0x15bc19087eb0046 0x14b419383b501ea)) (q (w 0xa640ee819101f6 0x8e12682950396 0x39e437b8deb0dfd 0x774069404f8e02) (w 0x5fc01184e7098a 0x4400580210096 0x310c3a140238026 0x39e4176404b818e))) (q (q (w 0x7cc0bf81650096 0xb3447f891714fe 0x88c03b806f0736 0x74414a81cb001a) (w 0x8c00980110016 0x195419a8a5280c3 0x1a82041c4e70016 0x5fc09682270032)) (q (w 0x4c01180610106 0x58a00cc01104ba 0xd2011c2990536 0x2c01184e7098a) (w 0x8e00c80130022 0x11140bf804b0679 0x245c0f9816514b2 0x1dc037800d11fe)))))) (q (q (q (q (q (w 0x9340e881cb0446 0x8c00c80130022 0x4412e80190ac2 0x2e0453885ca8027) (w 0x245c08882850e6e 0x1bdc4108c708033 0x7cc0b280190dea 0x5840e7817f06c6)) (q (w 0x19c4a081571236 0x254175891700da 0x4400580cf020e 0x4a00cc0130192) (w 0x2840bf4023819e 0x25401180359282 0x4c064800b0032 0x17e425b8eae8033))) (q (q (w 0x7cc1cd85070e6e 0xe32011c9170452 0x4ec46f850701ee 0x245c12682210736) (w 0x31b401186f48097 0x1cdc2fc8681088e 0x8a40f9839b0a0e 0x1b44a0817f0096)) (q (w 0x7240a682cd04c2 0x2c010824d0476 0x5740ac80c90022 0x4c00c8095019e) (w 0x2c0678095006a 0x1e3200cc0130192 0x86c09182e10ca2 0x245c19e8227069e)))) (q (q (q (w 0x6404a80cf001a 0x3b40b140138026 0x1bc36388630532 0xe6c155401983a2) (w 0x1584431802382c2 0x2c00880130032 0x6402480128033 0x4c024801104ba)) (q (w 0xe6c10b81f68023 0xfa423a853c8027 0x37244b740199dd6 0x640a985710f76) (w 0x4b411386a90d42 0xcd4174817f059a 0x8407d83270662 0x174005801104da))) (q (q (w 0x4408e808705d6 0x4408080d902c6 0x19e42dc82268033 0x13c48b80c10b96) (w 0x91c0a48a190bda 0x1d40338139012a 0x4c0d6817f00da 0x5b407180c9066a)) (q (w 0xc9c008826d0162 0x56c005802101f6 0x6406c81630022 0x34406782ea8027) (w 0x3840d64035810e 0x245c02b804e8093 0x9b41668095048e 0x2c00880490192))))) (q (q (q (q (w 0x4401180350302 0x440ad80130032 0x150426b81b88027 0x404024819702c6) (w 0x17ac2ad80cf0016 0x4c56a805b0102 0x2c008826d0042 0x111c23b838c8027)) (q (w 0x95c28283630bf2 0x9b42e9839b0cee 0x245c200814707d2 0x56413a86230812) (w 0x8400880130226 0x2fbc35040198016 0x8e48b804f044e 0x1024011801902b5))) (q (q (w 0x3431183e904da 0x4c089815904ea 0x76400580110042 0x183c00880210026) (w 0x3c0c16c40118042 0x7cc0fd82a5050a 0x200c14f855d02ee 0x2c00881710042)) (q (w 0x11c1ae80d28023 0x2fec16684868027 0x1c41de4019820e 0x8e06180108043) (w 0xb3403b80990261 0x36408381d10532 0x66a01ac0b7030e 0xd42b040418082)))) (q (q (q (w 0x61c06c80230026 0x740058011016e 0x2b2009c0110046 0xef40fb815503f6) (w 0x2c0b68011008e 0xbac209851d02b6 0x4c0b18519023a 0x7606c80110016)) (q (w 0x74311802102b5 0x40400880130c22 0x4e00880c30026 0x2dc0c380d90031) (w 0x61c06c84dd017e 0x3845924019816e 0x6408f80e501a6 0x36401180410c1e))) (q (q (w 0x4405b800b030e 0x3fc00140198026 0x11c19b831b14be 0x9e4294821906d2) (w 0x2dc06c816302da 0x2c00c860f003e 0x402001c0130022 0x6400880030186)) (q (w 0x16fc01081848007 0x1a4006823904c6 0x2dc0bf81590366 0x64307801f0006) (w 0x30c00980110016 0x11c11540038022 0x36401183d9034e 0x5c400880b7030e))))))) (q (q (q (q (q (q (w 0xc017800b0006 0x16f4001c00b0022 0x6f431980068017 0x462d98002800f) (w 0x17942f38349015d 0x1bf2009c28d090e 0x7fc00940199a9e 0x7e6a78002803b)) (q (w 0x183c00540218c7a 0x8c4c987dc8047 0x161c00185c7003a 0x1f743e187150016) (w 0x6c0018d4f0046 0x76010801b8006 0x8624b810515cd 0x4a011c1df04dd))) (q (q (w 0x14c3a940138b8e 0x8e01188f4805f 0x4a01acf510005 0x1c343c288c103fe) (w 0x89c2c18dc30f22 0x6c27c80030c1e 0x3d42009c0350b0e 0xa020c0030c1e)) (q (w 0xf5c4ed40479e12 0x1f1435f8a871d6e 0x12600183350252 0x11e423b81351be1) (w 0x1ef4025c4970892 0xfbc6368eeb0686 0x5fc04b808f0f5e 0x15dc3e581c10092)))) (q (q (q (w 0xe740018537044e 0x6c009800301be 0x23448f86c28093 0x31841bf89730046) (w 0xcd432a860f088e 0x4c02482270006 0x1124183404f8036 0x6dc6ee82e10896)) (q (w 0x22c45b3871d0fa6 0x43402c8023051a 0x183c04b800306e2 0x8a029c22702fe) (w 0x3bac1a1804b1162 0x126c274842107de 0x8a02bc17f012e 0x14c02b4059851a))) (q (q (w 0xc113804f0c1e 0x4c0248537073a 0x253c011404f8036 0x25c029c2270afa) (w 0x124307805280af 0x139c1c9817f012e 0xc00d8013009e 0x13e2af80028093)) (q (w 0xfc37b40538092 0x4c399860f0de6 0xfe02980490036 0x252c3828dcb0bcd) (w 0x6c32a860f088e 0x4e02980490026 0x1bdc6d2860f0e09 0x1bd400986f300a6))))) (q (q (q (q (w 0x1240198049007e 0xb400140138006 0x17bc001402d8026 0x183c01740338026) (w 0x1d14594865502fe 0x1d0c6d28f12805f 0x19540bf8745005e 0x14943a6402f9652)) (q (w 0xb4019802f007f 0x4e001801b0026 0x42200dc0950355 0x1104039850b00ea) (w 0x3a542fb81630886 0x2a409f81a50196 0xa8c6d0402d81b6 0x5bc0398162805f))) (q (q (w 0x9f414180d7028e 0x1267a980028067 0x15422b8453024d 0x7fc12783030bce) (w 0x6c3c0405383fa 0x1e144428021059a 0x161c00180530a6e 0x1e442e3870d0f0a)) (q (w 0xd429b80490082 0x1e0c0018f090026 0x94001401b8092 0x183c016401b8036) (w 0x3d0400d40218026 0xb60d08002804b 0x3246cb81dd0355 0x125c3cf83ef08f2)))) (q (q (q (w 0x843de80310f5e 0x940018577069a 0x863078013005e 0x94010860f068d) (w 0x36c0df40218006 0x51c157402f8006 0x36c42d81a51282 0xd601086108063)) (q (w 0x1954630837f0061 0x4c01a8021066a 0xb6009802d0036 0x2ef432a85c716b9) (w 0xb42738d070fc6 0x942be80210036 0x8bc13e402d8006 0x1cc04a8f4d027e))) (q (q (w 0x6c2018c0db0496 0xa14150816300e6 0x31dc19d80e71216 0x843e0865f0f66) (w 0x9401880030b02 0x39a01ac0130036 0x319c1778085050a 0x33c00640498b8e)) (q (w 0x12416682e10356 0x26c22886b6801b 0x58c0b7813f0116 0x33c0c981ab01c2) (w 0x1e941f784c10dae 0xc401a817f001a 0x6c009802d0042 0x942c080210052)))))) (q (q (q (q (q (w 0xba006c0130006 0x36944894029812a 0x1f8c3ce80290f5a 0x942be802d001a) (w 0x3600980030042 0x18d42f34021809e 0x1954630844706fe 0x1bd2012c705066a)) (q (w 0x943798da50062 0x183c382894b0dee 0x6c009800d0042 0x4e00680030032) (w 0x6c001800d0089 0x3d4c05a400d8026 0x2b52009c003001a 0x18c006401b8416))) (q (q (w 0x3410080028043 0x149c198850c804b 0x841b584e70036 0x94009886304ca) (w 0x169a010c00d15aa 0x151c2948029843e 0x6740c985f11a36 0x3a3c09783dd076e)) (q (w 0x48404b822703b6 0x4c4318ad50006 0x94010841107de 0x58a010c00d0316) (w 0x3c0c56a819d1216 0xc60ed8226805b 0x84016c195005a 0x3c0c01288630006)))) (q (q (q (w 0x7600e8021801a 0x1edc04d807d10dd 0x24565802f0036 0x218c78180cf07ba) (w 0x7456a8021004a 0x32fa009c00d0026 0x26c03e8d1b00f2 0x6740d580db00d2)) (q (w 0x16d200dc0b9019e 0x4c208801b11fa 0x7430787410172 0x2456a8f030042) (w 0x3401288630316 0x11346e58c468027 0x62c012860f0e0a 0xb400986f7001a))) (q (q (w 0x3478188630006 0xc0098019004a 0x4e0268118801b 0x660d4804d0235) (w 0xa00dc0db0065 0x86006801d8312 0x960bf85b705f5 0x2940878c510369)) (q (w 0x3400180db0356 0x5640a38b4a805b 0xbac18d860f1782 0x246c07c814b0966) (w 0x10141ff806b022e 0xdc44ef81730086 0xce3c389d31e9a 0x1ea01ac0a50019))))) (q (q (q (q (w 0x6a022c73f0032 0x183c00180450156 0x6e00680c3001a 0x1ac416c81df0751) (w 0x1dfc39f8dc30032 0x3430787910036 0xc2c18d5f1a8e 0x160c0108783005a)) (q (w 0x1b42016c003044e 0x28c05d87811afe 0x6c3bf844d005a 0x351c3c1860f0f22) (w 0x160c010800d1abe 0x35a00dc003044e 0xfec03b81e30a9a 0xc1c9833514fe))) (q (q (w 0x1b740a0833a805b 0xa342e38b2f0bce 0xb43d5874b0fba 0x183c01980a70286) (w 0x89c2c08021001a 0x341a016c01b0006 0xc01684e70726 0x2cfa016c01b044e)) (q (w 0x3940a286e505c2 0x38ec0bf833b089a 0x1fec6c9404582ea 0x104c2db8bf11c76) (w 0x1162c080451772 0x104c48b8cfd0dad 0x1d143e08a0b0d6e 0x84006860f008a)))) (q (q (q (w 0x5fc00d8003044e 0x6c010800d0066 0x113448f4045805a 0x1d34307894f0fc6) (w 0xb40bf80451226 0xc113857d0042 0x2a6408587b8805b 0x314403981630492)) (q (w 0x36c0d5803301ae 0x8400680350c1e 0x6c00182270b02 0x6e016802f005a) (w 0x6e00d80c30019 0xf84293802902c5 0x1cc2a580f10326 0x1c41338b8f134a))) (q (q (w 0xc009806f0032 0x6c08f81170042 0x640124029801a 0x183c00d80090006) (w 0x2cc40148021001a 0x26006801b023e 0x3c42a583e10b15 0xde2012c21f134a)) (q (w 0x58c0128433130a 0x1c45c783cf0326 0x65c05281210032 0x8cc009806f01ae) (w 0x84001800909ca 0x45c08c802b0316 0xc4006801b023e 0xe2004c01b0006)))))))) (q (q (q (q (q (q (w 0x3400180090176 0x10c06240098036 0x19400cc11f0232 0x3400d80090043) (w 0xfe417f80028013 0x360048a3f0006 0x138446e818f113d 0x9fa00dc009047e)) (q (w 0x59417581e7032e 0x5ac11e815902ae 0x240d7858301de 0x14b445240258006) (w 0x1cc25881630636 0x138409284e10226 0xae0518f048053 0xb600484e104a9))) (q (q (w 0x11c00180410a76 0x3adc6ba86b6805f 0x111c00487c5000a 0xe740d7831f0caa) (w 0x111c00487c5000a 0x271c37540058caa 0x90c10180050d4e 0xbc1ce81af0006)) (q (w 0x3a046bb40058012 0xd606f80028067 0x1d3a01cce810d7d 0xa2c011404194b6) (w 0x10411385770d7e 0x143408003147e 0x24017839d035e 0x1d32002c00301be)))) (q (q (q (w 0x12020c57d0046 0x2400740058c1e 0x2a021c02f001f 0x6ea002c60f000a) (w 0x1163a587430b02 0x21c2f887cf002d 0x241ce81af0006 0x23401140179592)) (q (w 0x14d435e874d0047 0x15f4004839d035e 0x138400b40498006 0x70402486810082) (w 0x2fc400182270aee 0xbc1ce81af000a 0x148479640418012 0x2400180410093))) (q (q (w 0x1d2c01186ba8083 0x2fc400182270b02 0xe740d780050082 0xa002c009005e) (w 0x14011c0090092 0x35dc16b40059e06 0x24463a87bd0056 0xcc01c80030516)) (q (w 0xc539817f0c1e 0xe740d7800517f6 0x1a72015c009005e 0x1b7c05d8bb902f2) (w 0x1af419d891314d6 0xac01682270afa 0x6bc00184f917f6 0x14004802f073a))))) (q (q (q (q (w 0xce307800b0057 0x2400180a30389 0x30c00480888073 0x353c3ee4041800a) (w 0x2e343d540498006 0x5fc001805f0f72 0xcc0248041001e 0x1aea019c02f0056)) (q (w 0xac00180331a9e 0xe740d7800517f6 0xac2d98009005e 0x9c00c402b8006) (w 0x1601780050056 0x24a00cc8b11a49 0x171445340278012 0x1124025842b07d2))) (q (q (w 0x14dc5738df10896 0x3a043d787cb092e 0xe740bf8a3f0006 0x1fc00480270052) (w 0xa600580430006 0x32015ce810005 0xa4001802b0382 0x2e0058009147e)) (q (w 0x8fc002809b0421 0x2e00586110012 0xbfc1c0400d8c1e 0x10c001802702fe) (w 0x242708017001a 0x1643ee40178016 0x59a013c0030b02 0xa34013808b010e)))) (q (q (q (w 0x89c2c087dd0f72 0xc02280090006 0x9e00680170086 0x9c0bf801f0319) (w 0x8c0068043002e 0x1cc2b38500801b 0xa740c78ccb03a6 0xf401282850542)) (q (w 0x6c0d780050006 0xd2c006800b0012 0x10c00681af0b06 0x3bba005c0090006) (w 0x48400185eb0aee 0xb4006c60f0016 0x8140068018802f 0x484001812f002e))) (q (q (w 0x1ff2006c00b0316 0xdc00bc03b02a2 0x62c29b8c910986 0xc0908a3f0dfa) (w 0x378430780090016 0x3437b800b001e 0x2400b80028033 0xc140038604802f)) (q (w 0x9ba003c289050e 0x5400b80070002 0x62c1018875135a 0x317c674800302d2) (w 0x218c02885370032 0x1be4373800b0242 0x240068a3f0dfa 0xfa426b85c08003)))))) (q (q (q (w 0x179c53c87fd0b8a 0x208c11180090006 0x1bf40b4800f1bc2 0xc0908009147e) (w 0x43a0844d1b96 0x3437b800b0316 0xc00685210696 0x26c00240018012)) (q (w 0x9f40be8182800f 0x9fc039800701d2 0x40028009047e 0xd2000c00b15aa) (w 0x29fa003c0010c1e 0x5fa005c09d080e 0x4784400d80ae 0x24002800b0006))) (q (w 0x40038003001a 0x1e0008003007e 0x8c00380010021 0x1c7a981ae800f) (w 0xa003c0030012 0x600380010062 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,158),(1,46),(2,152),(4,115),(9,7600779221730224898095),(14,1966239),(16,13892837409),(22,16644923623),(28,15705268383),(35,1917134),(93,10671595675),(97,1302683),(114,10738720921),(153,10470162465),(191,1753174),(212,10671562897),(275,110),(280,100615649935474),(1161,128650310320175),(1337,1040449725315407986),(1355,544965794635972625),(1764,1053962166686457949),(1908,544988887400505376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568065 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x2003c0e50009 0x29cc023400b803a 0x3724774400d8012 0x89c2be89130fc6) (w 0xb4006817f0072 0x4001800b0c1e 0x3408f8006801b 0x6a400240078002)) (q (w 0x2a5c34d400d8002 0x89c2c0874b0fba 0x2c00380030c1e 0x2ec0094007801a) (w 0x1c099811f0042 0xe0008003001a 0xc04f80c30461 0x280090002))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h59 h61 h62 h67 h69 h73 h95 h96 h112 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u32 Z1190 32),(R u73 Z2100 73),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨(R u73 Z489 73),(R (R Z1392 u95 95) u123 123),Z2311,Z3868⟩,⟨Z719,(R u32 Z1607 32),(R (R Z2616 u59 59) u179 179),Z3977⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R u63 Z2824 63),Z4104⟩⟩,⟨⟨Z287,(R Z1234 u96 96),(R u98 Z2158 98),Z3384⟩,⟨Z545,Z1428,(R u62 Z2343 62),Z3915⟩,⟨(R u32 Z780 32),(R u98 Z1739 98),Z2670,Z4018⟩,⟨Z1046,Z1964,(R u128 Z2902 128),Z4121⟩⟩,⟨⟨Z334,(R u73 Z1280 73),(R (R Z2219 u111 111) u123 123),Z3560⟩,⟨Z614,Z1490,(R u63 Z2398 63),Z3937⟩,⟨Z804,(R u34 Z1800 34),(R (R Z2722 u61 61) u181 181),Z4039⟩,⟨(R u18 Z1088 18),Z2013,(R Z2963 u125 125),(R Z4139 u112 112)⟩⟩,⟨⟨Z403,(R u82 Z1331 82),Z2257,Z3704⟩,⟨Z654,(R u62 (R u32 Z1516 32) 62),Z2525,Z3957⟩,⟨(R u82 Z914 82),Z1850,(R u62 Z2768 62),Z4058⟩,⟨(R Z1151 u151 151),Z2056,Z3091,Z4159⟩⟩⟩,⟨⟨⟨Z184,(R u32 Z1197 32),(R u73 Z2109 73),(R u63 Z3245 63)⟩,⟨(R Z511 u66 66),(R u32 Z1399 32),(R (R Z2325 u111 111) u125 125),Z3900⟩,⟨Z724,(R (R (R u32 Z1629 32) u64 64) u160 160),Z2630,Z3985⟩,⟨(R u82 Z1007 82),(R u34 Z1924 34),Z2862,Z4108⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1248,Z2166,Z3489⟩,⟨(R u73 Z554 73),(R Z1442 u96 96),Z2362,Z3922⟩,⟨Z784,Z1751,Z2680,Z4024⟩,⟨Z1058,(R Z1982 u167 167),Z2912,Z4126⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u18 Z1293 18),Z2224,Z3632⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2440,Z3943⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1813 34),Z2733,Z4043⟩,⟨(R u82 Z1107 82),Z2021,(R u62 Z2971 62),Z4144⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1341,Z2269,Z3774⟩,⟨(R u73 Z663 73),(R (R Z1550 u96 96) u126 126),(R u34 (R u18 Z2551 18) 34),Z3963⟩,⟨Z935,Z1877,Z2789,Z4062⟩,⟨Z1156,Z2064,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4165⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1205,(R u34 Z2131 34),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩,⟨Z522,Z1404,Z2329,Z3906⟩,⟨Z761,(R u34 (R u1 Z1666 1) 34),(R Z2643 u119 119),Z3997⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),Z2878,Z4112⟩⟩,⟨⟨Z308,(R u73 Z1264 73),(R (R Z2193 u59 59) u171 171),Z3496⟩,⟨(R Z590 u140 140),Z1447,(R (R Z2379 u112 112) u126 126),Z3928⟩,⟨(R u32 Z789 32),Z1778,Z2696,Z4028⟩,⟨(R (R Z1074 u69 69) u81 81),Z1988,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4130⟩⟩,⟨⟨Z353,(R u18 Z1303 18),Z2233,Z3639⟩,⟨Z632,(R u32 Z1502 32),(R (R Z2458 u64 64) u176 176),Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z4047⟩,⟨(R u82 Z1115 82),Z2029,Z2994,Z4148⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1367 u59 59) u155 155),(R Z2275 u112 112),Z3813⟩,⟨(R Z695 u142 142),(R u63 (R u32 Z1562 32) 63),(R u98 (R u82 Z2577 82) 98),Z3969⟩,⟨Z961,Z1892,(R u63 Z2808 63),Z4083⟩,⟨(R Z1176 u95 95),(R Z2086 u9 9),Z3112,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1215,(R u98 Z2148 98),Z3324⟩,⟨(R u73 Z539 73),(R u32 Z1413 32),Z2333,Z3911⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2652,Z4009⟩,⟨Z1025,(R u98 Z1950 98),(R (R Z2884 u64 64) u184 184),Z4117⟩⟩,⟨⟨Z318,(R u73 Z1271 73),Z2205,Z3546⟩,⟨Z607,(R (R Z1473 u61 61) u157 157),(R u63 Z2390 63),Z3933⟩,⟨(R u32 Z794 32),(R (R Z1795 u67 67) u97 97),Z2701,Z4032⟩,⟨(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),Z2958,(R Z4135 u112 112)⟩⟩,⟨⟨Z398,(R u82 Z1323 82),Z2241,Z3663⟩,⟨Z647,(R u62 Z1510 62),Z2499,Z3953⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2753,Z4054⟩,⟨Z1126,Z2043,(R Z3017 u126 126),Z4154⟩⟩,⟨⟨(R u73 Z455 73),(R Z1388 u95 95),(R (R Z2299 u61 61) u173 173),Z3823⟩,⟨Z713,(R u63 Z1569 63),Z2594,Z3973⟩,⟨(R u18 Z972 18),(R (R Z1904 u69 69) u97 97),(R u63 Z2817 63),Z4095⟩,⟨(R (R Z1181 u95 95) u119 119),Z2093,(R Z3121 u123 123),(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u32 Z1191 32),Z2102,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨(R u73 Z491 73),(R (R Z1393 u95 95) u123 123),Z2320,Z3895⟩,⟨Z720,(R u32 Z1617 32),(R (R Z2620 u59 59) u179 179),Z3978⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),(R u63 Z2826 63),(R Z4105 u112 112)⟩⟩,⟨⟨Z288,Z1235,(R u98 Z2160 98),Z3412⟩,⟨Z548,Z1429,Z2344,Z3916⟩,⟨Z781,(R u98 Z1740 98),Z2671,Z4020⟩,⟨Z1048,Z1970,(R u128 Z2903 128),Z4122⟩⟩,⟨⟨Z335,(R Z1283 u81 81),(R (R Z2221 u111 111) u123 123),Z3561⟩,⟨Z615,(R Z1494 u95 95),(R u63 Z2399 63),Z3938⟩,⟨Z805,(R u34 Z1801 34),(R (R Z2724 u61 61) u181 181),Z4040⟩,⟨(R u18 Z1089 18),Z2016,(R (R Z2964 u123 123) u125 125),Z4141⟩⟩,⟨⟨Z404,(R u82 Z1332 82),Z2258,Z3756⟩,⟨(R u73 Z656 73),Z1532,(R (R Z2537 u81 81) u97 97),Z3958⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1852,Z2776,Z4059⟩,⟨(R Z1153 u151 151),(R Z2058 u112 112),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4160⟩⟩⟩,⟨⟨⟨Z185,(R u32 Z1199 32),(R Z2111 u97 97),(R u63 Z3246 63)⟩,⟨Z512,(R u32 Z1400 32),(R (R Z2326 u111 111) u125 125),Z3901⟩,⟨Z751,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2636,Z3989⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),Z2863,Z4109⟩⟩,⟨⟨Z300,(R Z1256 u9 9),Z2170,Z3491⟩,⟨Z557,(R Z1443 u96 96),Z2364,Z3923⟩,⟨(R u32 Z785 32),Z1763,Z2681,(R Z4025 u112 112)⟩,⟨Z1064,(R Z1983 u167 167),Z2922,Z4127⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u18 Z1297 18),Z2228,Z3633⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2446,Z3944⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1815 34),Z2736,Z4044⟩,⟨(R u82 Z1108 82),Z2025,(R u62 Z2977 62),Z4145⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1363 u59 59) u155 155),(R Z2270 u112 112),Z3794⟩,⟨Z671,(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),Z3964⟩,⟨Z948,Z1880,Z2795,Z4063⟩,⟨Z1158,Z2065,(R u128 Z3108 128),Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1211,(R u34 Z2132 34),Z3317⟩,⟨Z529,(R u32 Z1407 32),Z2330,Z3907⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),(R Z3999 u112 112)⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R (R Z2880 u64 64) u184 184),Z4114⟩⟩,⟨⟨Z309,Z1265,(R (R Z2195 u59 59) u171 171),Z3517⟩,⟨Z596,(R (R Z1469 u61 61) u157 157),(R (R Z2381 u112 112) u126 126),Z3929⟩,⟨(R u32 Z791 32),Z1780,Z2697,Z4029⟩,⟨(R (R Z1075 u69 69) u81 81),Z1991,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4131⟩⟩,⟨⟨Z380,(R u18 Z1306 18),Z2235,Z3641⟩,⟨Z633,(R u32 Z1503 32),(R (R Z2459 u64 64) u176 176),Z3950⟩,⟨(R u18 Z894 18),(R u98 Z1829 98),(R Z2749 u119 119),Z4048⟩,⟨(R u82 Z1119 82),Z2031,Z2995,Z4149⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1369,Z2276,Z3816⟩,⟨Z701,(R u63 (R u32 Z1563 32) 63),(R u98 (R u82 Z2583 82) 98),Z3970⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1900 u69 69) u97 97),(R u63 Z2811 63),(R Z4085 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2088 u9 9),(R u128 Z3114 128),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1218,(R u98 Z2151 98),Z3325⟩,⟨(R u73 Z541 73),Z1418,(R u62 Z2339 62),Z3912⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1735 98),Z2654,Z4011⟩,⟨Z1032,Z1955,(R u128 Z2896 128),Z4118⟩⟩,⟨⟨Z319,(R u73 Z1273 73),Z2211,Z3547⟩,⟨Z610,Z1478,(R u63 Z2392 63),Z3934⟩,⟨Z795,(R (R Z1796 u67 67) u97 97),Z2703,Z4034⟩,⟨(R u18 Z1082 18),(R (R Z2009 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),(R Z4136 u112 112)⟩⟩,⟨⟨Z399,(R u82 Z1325 82),Z2242,Z3665⟩,⟨Z648,(R u62 (R u32 Z1513 32) 62),Z2511,Z3954⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R u62 Z2755 62),Z4055⟩,⟨Z1129,Z2044,Z3071,Z4155⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z1389 u95 95) u123 123),(R (R Z2300 u61 61) u173 173),Z3848⟩,⟨Z716,(R u63 Z1571 63),Z2595,Z3974⟩,⟨(R u18 Z981 18),Z1905,(R u63 Z2820 63),Z4097⟩,⟨Z1182,(R u73 Z2094 73),(R u62 Z3195 62),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1192,(R u73 Z2103 73),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z497,Z1394,(R (R Z2323 u111 111) u125 125),Z3896⟩,⟨Z722,(R u32 Z1618 32),Z2623,Z3979⟩,⟨(R u82 Z999 82),(R u34 Z1918 34),Z2829,Z4106⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1236,(R u98 Z2161 98),Z3417⟩,⟨(R u73 Z550 73),Z1430,(R u62 Z2345 62),Z3918⟩,⟨Z782,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2678,Z4022⟩,⟨Z1051,(R Z1979 u167 167),(R u128 Z2905 128),(R Z4124 u112 112)⟩⟩,⟨⟨Z336,Z1288,(R (R Z2222 u111 111) u123 123),Z3582⟩,⟨Z616,(R (R Z1495 u95 95) u125 125),(R u63 Z2401 63),Z3940⟩,⟨Z808,(R u34 Z1810 34),(R (R Z2726 u61 61) u181 181),(R Z4041 u112 112)⟩,⟨(R u18 Z1094 18),Z2019,Z2965,Z4142⟩⟩,⟨⟨Z405,(R u82 Z1334 82),Z2259,Z3765⟩,⟨(R u73 Z657 73),Z1534,(R (R Z2538 u81 81) u97 97),Z3959⟩,⟨Z917,Z1866,Z2782,Z4060⟩,⟨(R Z1154 u151 151),(R Z2059 u112 112),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4162⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u32 Z1200 32),Z2117,(R (R (R u63 (R (R Z3247 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z518,(R u32 Z1401 32),(R Z2327 u125 125),Z3902⟩,⟨Z752,(R (R (R u32 Z1631 32) u64 64) u160 160),(R (R Z2641 u119 119) u123 123),Z3993⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2869,Z4110⟩⟩,⟨⟨Z303,(R Z1260 u9 9),Z2183,Z3493⟩,⟨Z565,(R Z1445 u96 96),(R (R Z2376 u112 112) u126 126),Z3924⟩,⟨Z786,Z1769,Z2682,Z4026⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z1984 u167 167),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4128⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u18 Z1299 18),Z2229,Z3635⟩,⟨Z622,Z1500,Z2450,Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z2745,Z4045⟩,⟨(R u82 Z1109 82),Z2026,(R u62 Z2978 62),Z4146⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1364 u59 59) u155 155),(R Z2271 u112 112),Z3799⟩,⟨Z690,(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2560 18) 34),Z3965⟩,⟨Z950,Z1881,(R Z2804 u126 126),Z4079⟩,⟨Z1161,Z2067,(R u128 Z3109 128),Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1212,(R u34 Z2137 34),Z3318⟩,⟨Z530,(R u32 Z1411 32),Z2331,Z3908⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z4005⟩,⟨Z1021,(R u98 Z1944 98),(R (R Z2881 u64 64) u184 184),(R Z4115 u112 112)⟩⟩,⟨⟨Z315,(R u73 Z1267 73),(R (R Z2196 u59 59) u171 171),Z3521⟩,⟨Z598,(R (R Z1470 u61 61) u157 157),(R u63 Z2385 63),Z3930⟩,⟨Z792,Z1789,Z2699,Z4030⟩,⟨Z1076,Z1997,Z2946,(R Z4133 u112 112)⟩⟩,⟨⟨Z385,(R u82 Z1316 82),Z2236,Z3642⟩,⟨Z634,(R u62 (R u32 Z1504 32) 62),(R (R Z2460 u64 64) u176 176),Z3951⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125),Z4051⟩,⟨(R u82 Z1120 82),Z2040,Z3001,Z4150⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1370,Z2283,Z3820⟩,⟨Z707,(R u63 Z1566 63),(R u98 (R u82 Z2586 82) 98),Z3971⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z1901 u69 69) u97 97),(R u63 Z2814 63),Z4091⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2089 u9 9),(R u128 Z3115 128),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1224,(R u98 Z2154 98),Z3327⟩,⟨(R u73 Z542 73),Z1423,(R u62 Z2341 62),Z3913⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1736 98),Z2655,Z4013⟩,⟨Z1038,Z1958,(R u128 Z2899 128),Z4119⟩⟩,⟨⟨Z320,Z1274,(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨Z612,Z1479,(R u63 Z2394 63),Z3935⟩,⟨(R u32 Z796 32),(R (R Z1798 u67 67) u97 97),Z2704,Z4036⟩,⟨(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),(R Z4137 u112 112)⟩⟩,⟨⟨Z400,(R u82 Z1328 82),Z2252,Z3670⟩,⟨(R u73 Z650 73),(R u32 Z1514 32),Z2512,Z3955⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R u62 Z2762 62),(R Z4056 u112 112)⟩,⟨Z1133,Z2047,Z3085,Z4156⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z1390 u95 95) u123 123),(R (R Z2302 u61 61) u173 173),Z3854⟩,⟨Z717,(R u63 Z1572 63),Z2606,Z3975⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),(R u63 Z2821 63),Z4099⟩,⟨(R u32 Z1184 32),Z2096,(R u62 Z3197 62),(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u32 Z1196 32),(R u73 Z2106 73),(R u63 Z3244 63)⟩,⟨Z498,(R u32 Z1395 32),(R Z2324 u111 111),Z3897⟩,⟨Z723,(R (R (R u32 Z1628 32) u64 64) u160 160),Z2624,Z3983⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z2859,Z4107⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1242,(R u98 Z2163 98),Z3488⟩,⟨(R u73 Z551 73),Z1440,(R u62 Z2349 62),Z3919⟩,⟨(R u32 Z783 32),Z1746,Z2679,Z4023⟩,⟨Z1053,(R Z1980 u167 167),(R Z2908 u119 119),Z4125⟩⟩,⟨⟨Z346,(R u18 Z1290 18),Z2223,Z3613⟩,⟨Z617,(R (R Z1496 u95 95) u125 125),(R u63 Z2402 63),Z3941⟩,⟨Z814,(R u34 Z1811 34),Z2732,Z4042⟩,⟨(R u82 Z1103 82),Z2020,(R u62 Z2966 62),Z4143⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1337,Z2265,Z3769⟩,⟨Z660,(R (R Z1548 u96 96) u126 126),(R (R Z2539 u81 81) u97 97),Z3961⟩,⟨Z926,Z1875,Z2783,Z4061⟩,⟨(R Z1155 u151 151),(R Z2063 u112 112),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4163⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u32 Z1202 32),(R u34 Z2119 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z519,Z1403,(R (R Z2328 u111 111) u125 125),Z3904⟩,⟨Z755,(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),Z3995⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z2871,Z4111⟩⟩,⟨⟨Z306,Z1262,(R (R Z2191 u59 59) u171 171),Z3495⟩,⟨(R Z588 u140 140),(R Z1446 u96 96),(R (R Z2378 u112 112) u126 126),Z3926⟩,⟨(R u32 Z787 32),Z1777,Z2692,Z4027⟩,⟨(R (R Z1072 u69 69) u81 81),Z1985,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4129⟩⟩,⟨⟨(R Z351 u67 67),(R u18 Z1302 18),Z2230,Z3637⟩,⟨Z628,(R u32 Z1501 32),(R (R Z2456 u64 64) u176 176),Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),Z4046⟩,⟨(R u82 Z1113 82),Z2028,Z2989,Z4147⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1366 u59 59) u155 155),(R Z2274 u112 112),Z3800⟩,⟨(R Z694 u142 142),(R u63 (R u32 Z1560 32) 63),(R u34 (R u18 Z2561 18) 34),Z3967⟩,⟨Z952,Z1886,(R Z2805 u126 126),Z4081⟩,⟨Z1167,Z2076,(R u128 Z3110 128),Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1214,(R u98 Z2145 98),Z3319⟩,⟨Z531,(R u32 Z1412 32),(R u62 Z2332 62),(R Z3909 u112 112)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1714 34),Z2647,Z4007⟩,⟨Z1023,(R u98 Z1948 98),(R (R Z2883 u64 64) u184 184),Z4116⟩⟩,⟨⟨Z316,Z1268,Z2198,Z3525⟩,⟨Z604,(R (R Z1471 u61 61) u157 157),(R u63 Z2388 63),(R Z3931 u112 112)⟩,⟨(R u32 Z793 32),(R (R Z1794 u67 67) u97 97),Z2700,Z4031⟩,⟨(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),Z2948,(R Z4134 u112 112)⟩⟩,⟨⟨Z397,(R u82 Z1319 82),Z2240,Z3661⟩,⟨(R u73 Z645 73),(R u62 Z1507 62),Z2488,(R Z3952 u112 112)⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),Z4053⟩,⟨(R u82 Z1121 82),Z2041,(R Z3016 u126 126),Z4153⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1375,(R (R Z2297 u61 61) u173 173),Z3821⟩,⟨Z709,(R u63 Z1568 63),(R u98 (R u82 Z2587 82) 98),(R Z3972 u112 112)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z1903 u69 69) u97 97),(R u63 Z2815 63),Z4093⟩,⟨(R (R Z1180 u95 95) u119 119),Z2091,(R u128 Z3116 128),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z262,Z1227,(R u98 Z2157 98),Z3328⟩,⟨Z544,Z1424,Z2342,Z3914⟩,⟨Z777,(R u98 Z1737 98),Z2656,Z4017⟩,⟨Z1044,Z1961,(R u128 Z2900 128),Z4120⟩⟩,⟨⟨Z322,(R u73 Z1277 73),(R Z2218 u111 111),Z3559⟩,⟨Z613,Z1481,(R u63 Z2396 63),Z3936⟩,⟨(R u32 Z797 32),Z1799,(R (R Z2721 u61 61) u181 181),Z4038⟩,⟨(R u18 Z1087 18),Z2011,(R (R Z2961 u123 123) u125 125),(R Z4138 u112 112)⟩⟩,⟨⟨Z402,(R u82 Z1329 82),Z2253,Z3697⟩,⟨(R u73 Z651 73),(R u62 (R u32 Z1515 32) 62),Z2513,Z3956⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R u62 Z2767 62),Z4057⟩,⟨Z1136,Z2053,Z3087,Z4158⟩⟩,⟨⟨(R u73 Z488 73),(R Z1391 u123 123),Z2307,Z3866⟩,⟨Z718,(R u63 Z1573 63),(R (R Z2615 u59 59) u179 179),Z3976⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),(R u63 Z2823 63),Z4103⟩,⟨(R u32 Z1187 32),(R u73 Z2097 73),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
