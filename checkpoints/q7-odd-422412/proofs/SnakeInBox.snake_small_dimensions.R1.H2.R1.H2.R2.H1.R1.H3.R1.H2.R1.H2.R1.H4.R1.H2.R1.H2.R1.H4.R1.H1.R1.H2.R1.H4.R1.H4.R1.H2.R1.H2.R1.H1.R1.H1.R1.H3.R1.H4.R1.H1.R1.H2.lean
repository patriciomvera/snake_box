import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879702699) (lf 1810525) (lf 3244397)) (node (lf 96767761850504) (lf 136901614297269) (lf 1117020816129196200) (lf 10469269532)) (node (lf 120407060603027) (lf 113812943986823) (lf 16443662549) (lf 113261912113206)) (node (lf 56628003282983) (lf 120410953392339) (lf 3326251) (lf 56628003282983))) (node (node (lf 4765048839) (lf 132503030849709) (lf 14832738461) (lf 3375481)) (node (lf 46731190542357) (lf 12685107355) (lf 1941613) (lf 95668115193886)) (node (lf 1302559) (lf 13490512009) (lf 16443613373) (lf 131953878499386)) (node (lf 7046832169) (lf 16443416787) (lf 3391803) (lf 7046832169))) (node (node (lf 11476770955) (lf 92487031301390908245950482) (lf 133056343859362) (lf 85771570872336)) (node (lf 47832447049751) (lf 12685058205) (lf 13577380161132188991536) (lf 12482723875)) (node (lf 18143888220177) (lf 981897982156300426) (lf 3260675) (lf 128656685744206)) (node (lf 90067113590792198824411146) (lf 16711868629) (lf 3211591) (lf 90067113590792198824411146))) (node (node (lf 5301985297) (lf 7852171285) (lf 127008761233574) (lf 85772107743256)) (node (lf 32437673631771) (lf 581699) (lf 1666395090623021106) (lf 16643981347)) (node (lf 811043) (lf 52232104534087) (lf 3359007) (lf 136354072559706)) (node (lf 11879686315) (lf 52232909905947) (lf 3490139) (lf 11879686315)))) (node (node (node (lf 1204359) (lf 1450033) (lf 14832853149) (lf 3441009)) (node (lf 3422773267) (lf 1116994424494424216) (lf 58830516477995) (lf 10469531676)) (node (lf 120409073901723) (lf 118211393151111) (lf 16443416757) (lf 126456051843126)) (node (lf 56628003266567) (lf 120410819158163) (lf 3522863) (lf 56628003266567))) (node (node (lf 13745036271623) (lf 132503030833297) (lf 6376054863) (lf 3539321)) (node (lf 17044108140563) (lf 12550824091) (lf 13429734148748914294828) (lf 113260301500446)) (node (lf 2080595991) (lf 1663051) (lf 15839494332) (lf 14362001475)) (node (lf 12416589993) (lf 1761367) (lf 3277117) (lf 12416589993))) (node (node (lf 13624500363) (lf 133602810945683) (lf 893029) (lf 100065222246416)) (node (lf 118209782161559) (lf 1532079) (lf 16175169768) (lf 13825761358)) (node (lf 88521357631633) (lf 6241755211) (lf 3350935) (lf 119861129461846)) (node (lf 129205167038635) (lf 1761433) (lf 3490127) (lf 129205167038635))) (node (node (lf 3154370567) (lf 12685090997) (lf 66527500754985) (lf 100065759117336)) (node (lf 32437539397643) (lf 11953940565911115726914) (lf 134156727894226) (lf 11677491246)) (node (lf 1859747) (lf 13893189830) (lf 3522847) (lf 16241279077)) (node (lf 12685025453) (lf 12765570287955625000986) (lf 3309923) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 121510733389981) (lf 3359091)) (node (lf 12013723795) (lf 32439015923739) (lf 1630361895557480490) (lf 10469810204)) (node (lf 8043618172539944263818) (lf 1035941177416278150) (lf 1693423836756607080) (lf 136351656640566)) (node (lf 127004935774343) (lf 133605361344659) (lf 3309875) (lf 127004935774343))) (node (node (lf 1138699) (lf 32439284441139) (lf 1802400) (lf 3359103)) (node (lf 30238650343447) (lf 4094124085) (lf 15906726061) (lf 126454441230366)) (node (lf 87971601793174) (lf 120410416455883) (lf 25636634718) (lf 15704342595)) (node (lf 15637749897) (lf 1540282755446358038) (lf 3440961) (lf 15637749897))) (node (node (lf 774704907479523466) (lf 6863008549520194945170) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 118209782145159) (lf 1433759) (lf 132506990739632) (lf 14631067738)) (node (lf 88521223381137) (lf 14832738507) (lf 3547567) (lf 131955757547606)) (node (lf 6862972516324592599178) (lf 2040021) (lf 3359063) (lf 6862972516324592599178))) (node (node (lf 9961593105863934033926) (lf 1396146124410372118) (lf 136905372803303) (lf 117657945423896)) (node (lf 50029859659795) (lf 14228750536) (lf 2007157) (lf 11677769774)) (node (lf 1417379) (lf 13893189830) (lf 3309861) (lf 133056342933606)) (node (lf 15906349229) (lf 121510733439131) (lf 3457383) (lf 15906349229)))) (node (node (node (lf 319495) (lf 3288670225) (lf 1810637) (lf 3506547)) (node (lf 14161436819) (lf 1414163272302936090) (lf 129758144512170) (lf 133051376877596)) (node (lf 103914654638235) (lf 7047028807) (lf 16712114409) (lf 119859250413626)) (node (lf 6715398561535624495238) (lf 7852433491) (lf 3473719) (lf 6715398561535624495238))) (node (node (lf 2885902347) (lf 32439284424723) (lf 106994141352965631956762658) (lf 3473791)) (node (lf 30238650327059) (lf 11658617006051033448476) (lf 1080994218401956012) (lf 136350046027806)) (node (lf 2214846493) (lf 129207314800843) (lf 3162371) (lf 117661569302606)) (node (lf 32438747488267) (lf 14430134471) (lf 3178821) (lf 32438747488267))) (node (node (lf 3154255883) (lf 1482805) (lf 128108608413863) (lf 128652524994576)) (node (lf 10330320810210796666888) (lf 175930450870320) (lf 64329148424243) (lf 16107044899)) (node (lf 725166411895472272) (lf 14832738445) (lf 3424537) (lf 126458467762266)) (node (lf 4094009387) (lf 2039961) (lf 3490135) (lf 4094009387))) (node (node (lf 5436219409) (lf 1396146124410372118) (lf 136904835915945) (lf 131951596797976)) (node (lf 50031738707979) (lf 56630687883271) (lf 13724918087123332661300) (lf 133052584837166)) (node (lf 1482925) (lf 63228026216531) (lf 3309863) (lf 136355146301546)) (node (lf 3288719403) (lf 990912328639266970) (lf 3441003) (lf 3288719403))))) (node (node (node (node (lf 548875) (lf 11879702695) (lf 14832853205) (lf 3342701)) (node (lf 1812127763) (lf 136901614297257) (lf 1117024664621220008) (lf 95667980976156)) (node (lf 120407060603019) (lf 127008023060679) (lf 16443662517) (lf 117659958689846)) (node (lf 56628540153895) (lf 133605092925651) (lf 3359023) (lf 56628540153895))) (node (node (lf 13355786375) (lf 97318524493969) (lf 6376087639) (lf 3424633)) (node (lf 86321931657363) (lf 103916399648939) (lf 62129722712141) (lf 100066161770526)) (node (lf 18144022454295) (lf 1908937) (lf 16376496348) (lf 133053390143546)) (node (lf 11879653543) (lf 1810645) (lf 3440955) (lf 11879653543))) (node (node (lf 13624254603) (lf 92487031319405306755432466) (lf 133056612294818) (lf 86871082516496)) (node (lf 47832446984199) (lf 12684992669) (lf 13577380161132188794928) (lf 12483584058)) (node (lf 2214830105) (lf 1053955576194228362) (lf 3285391) (lf 131955220676686)) (node (lf 90068884478223274941366282) (lf 14430150809) (lf 3342663) (lf 90068884478223274941366282))) (node (node (lf 3154370571) (lf 12416622771) (lf 1908841) (lf 86871619387416)) (node (lf 50029859676187) (lf 614467) (lf 134706483716307) (lf 16644333688)) (node (lf 1368227) (lf 6375989323) (lf 3408159) (lf 15435874405)) (node (lf 12684992683) (lf 52232909840411) (lf 3318163) (lf 12684992683)))) (node (node (node (lf 1335431) (lf 3288719405) (lf 14832853205) (lf 3457393)) (node (lf 5570256915) (lf 1531963) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 120409073868947) (lf 127007486173319) (lf 1117027414004367540) (lf 128655075131446)) (node (lf 88859811084653856798556166) (lf 133605361377491) (lf 3211569) (lf 88859811084653856798556166))) (node (node (lf 40133852274697) (lf 132503030800529) (lf 6376054815) (lf 3187075)) (node (lf 30238247673875) (lf 12550758555) (lf 16175177963) (lf 117658348077086)) (node (lf 6375596059) (lf 58829979639883) (lf 134156258083004) (lf 14630469699)) (node (lf 11879653513) (lf 52232641470487) (lf 3350935) (lf 11879653513))) (node (node (lf 15944059559947) (lf 133603213631667) (lf 958565) (lf 102264245534736)) (node (lf 118208171532435) (lf 1532063) (lf 132506990739632) (lf 14362001443)) (node (lf 10805829789) (lf 7315497035) (lf 3449251) (lf 14362124374)) (node (lf 129204227498123) (lf 16711868617) (lf 3162451) (lf 129204227498123))) (node (node (lf 5301854215) (lf 16443220149) (lf 57731273269289) (lf 102264782405656)) (node (lf 50029725442059) (lf 1679561) (lf 134156727894194) (lf 113261375242286)) (node (lf 368681) (lf 13893189830) (lf 3178789) (lf 16643981413)) (node (lf 11879686285) (lf 12765570287955624935450) (lf 3342691) (lf 11879686285)))) (node (node (node (lf 89070240874630) (lf 62125695688721) (lf 14832853149) (lf 3391859)) (node (lf 14161207443) (lf 11584825526706189451290) (lf 130307900334283) (lf 126454307012636)) (node (lf 1286173) (lf 1035945575462789254) (lf 206716776947828) (lf 12482797626)) (node (lf 127005875364007) (lf 981902380739747986) (lf 3359031) (lf 127005875364007))) (node (node (lf 221195) (lf 63225610018867) (lf 1859683) (lf 3383707)) (node (lf 47830836387863) (lf 4094124077) (lf 130307900154029) (lf 128653464518686)) (node (lf 1318945) (lf 129206509478091) (lf 8658034801) (lf 16107044931)) (node (lf 1400875) (lf 1540278906820018198) (lf 3473729) (lf 1400875))) (node (node (lf 918828891648401546) (lf 8929061901273753084066) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 7896026205551489900690) (lf 102266796621982) (lf 1990771) (lf 15435874339)) (node (lf 10805813401) (lf 15906480331) (lf 3383707) (lf 133055269191766)) (node (lf 8633859947400709554314) (lf 1745049) (lf 3408215) (lf 8633859947400709554314))) (node (node (lf 1187857) (lf 170427993702438) (lf 132506789404873) (lf 119856968712216)) (node (lf 32437673615371) (lf 1630279) (lf 66528306159701) (lf 126455514972206)) (node (lf 1482915) (lf 62127843434513) (lf 3326245) (lf 136354877866086)) (node (lf 15906218125) (lf 121510733373595) (lf 3539303) (lf 15906218125)))) (node (node (node (lf 581639) (lf 7583703081) (lf 14832738461) (lf 3539315)) (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 129758144315562) (lf 136349911810076)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 16712016057) (lf 12483076154)) (node (lf 8486322021408760414342) (lf 7852499029) (lf 3506487) (lf 8486322021408760414342))) (node (node (lf 5033385995) (lf 63225878470707) (lf 106994141370980030466244642) (lf 3506559)) (node (lf 47830836371475) (lf 12685107381) (lf 1974385) (lf 11677319203)) (node (lf 18144022437905) (lf 120410416439435) (lf 3187075) (lf 119860592590926)) (node (lf 58827831894059) (lf 14430134423) (lf 3195205) (lf 58827831894059))) (node (node (lf 2080514055) (lf 4094074931) (lf 127558852821190) (lf 131951059927056)) (node (lf 1261025489527685140) (lf 175930450870304) (lf 1666395641519816786) (lf 16107462768)) (node (lf 319523) (lf 15906480269) (lf 3490073) (lf 128657491050586)) (node (lf 7315234859) (lf 1117010369560772760) (lf 3539287) (lf 7315234859))) (node (node (lf 87970662154376) (lf 12282388647) (lf 136905372803273) (lf 133051108442136)) (node (lf 85232590957988797898440714) (lf 98530627489893313900199942) (lf 16712114419) (lf 136351119769646)) (node (lf 98967590600866) (lf 63228026183699) (lf 3162411) (lf 133057014022256)) (node (lf 3288719399) (lf 120960977617050) (lf 3457387) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440800262) (lf 11745452199) (lf 14832853197) (lf 3285391)) (node (lf 3422740499) (lf 1116994424628740248) (lf 1925227) (lf 100066027552796)) (node (lf 120407194820755) (lf 127007083520135) (lf 16712114389) (lf 119858981978166)) (node (lf 30239724199943) (lf 118211795902611) (lf 3440943) (lf 30239724199943))) (node (node (lf 13356032135) (lf 132503030849705) (lf 6376087631) (lf 3449251)) (node (lf 954862087519273109) (lf 103916399583387) (lf 62129722712109) (lf 102265185058846)) (node (lf 2214846491) (lf 1646729) (lf 16376496316) (lf 136351925076026)) (node (lf 11342766217) (lf 2007253) (lf 3473723) (lf 11342766217))) (node (node (lf 11476885643) (lf 133602945179827) (lf 827491) (lf 9663963152)) (node (lf 87421443301523) (lf 851282596235411612) (lf 13577380161131920359472) (lf 548899)) (node (lf 2214830097) (lf 1053962173263995018) (lf 3293443) (lf 133054732320846)) (node (lf 90068884532266470469812234) (lf 1761481) (lf 3244363) (lf 90068884532266470469812234))) (node (node (lf 5301854219) (lf 12685058227) (lf 66528037642343) (lf 10939990040)) (node (lf 32437539397651) (lf 680003) (lf 134706483716275) (lf 100067235512366)) (node (lf 1400995) (lf 6375989319) (lf 3440927) (lf 15704342629)) (node (lf 11611234445) (lf 50033349713947) (lf 3514795) (lf 11611234445)))) (node (node (node (lf 1204363) (lf 3288719401) (lf 121510733455517) (lf 3482023)) (node (lf 12013707411) (lf 33539064487979) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 6862900449933387776138) (lf 127008023044231) (lf 2039929) (lf 131953610063926)) (node (lf 127005338443943) (lf 120410953375891) (lf 3162419) (lf 127005338443943))) (node (node (lf 92918464454791) (lf 797232803100295312) (lf 6375989279) (lf 3219847)) (node (lf 47830433718291) (lf 846779546229620890) (lf 132507057873101) (lf 119857371365406)) (node (lf 10551960966121102983190) (lf 99739700883462732043010058) (lf 134156258083004) (lf 827459)) (node (lf 15637815465) (lf 47834326425623) (lf 3375425) (lf 15637815465))) (node (node (lf 24740957921293) (lf 133602945163411) (lf 1892455) (lf 9664225296)) (node (lf 118209782145171) (lf 1499311) (lf 16175169712) (lf 14362632278)) (node (lf 10805829785) (lf 5167996941) (lf 3482023) (lf 126458199326806)) (node (lf 129204361715851) (lf 14430052505) (lf 3277139) (lf 129204361715851))) (node (node (lf 5301985287) (lf 1499191) (lf 66528037642313) (lf 10201096216)) (node (lf 50031738724379) (lf 1745097) (lf 134156727763122) (lf 117659421818926)) (node (lf 10773348927599370633250) (lf 1695946) (lf 3195173) (lf 128658296356966)) (node (lf 15906250925) (lf 12765570287405265141786) (lf 3359079) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 3288702993) (lf 1810645) (lf 3424627)) (node (lf 12013756563) (lf 1414163272303001642) (lf 130307900137643) (lf 128653330300956)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 206716776947816) (lf 113262180548666)) (node (lf 127005338427527) (lf 1089988771796639890) (lf 3408183) (lf 127005338427527))) (node (node (lf 352267) (lf 63225878454323) (lf 63229100089443) (lf 3408255)) (node (lf 30238247673863) (lf 4094124061) (lf 16175177933) (lf 131951999451166)) (node (lf 18144022470681) (lf 129207314784459) (lf 1056889) (lf 16241279043)) (node (lf 32438747504683) (lf 1540282755446259734) (lf 3522881) (lf 32438747504683))) (node (node (lf 918828892453707914) (lf 8929061900174174208146) (lf 1612345848116068390) (lf 9664503824)) (node (lf 7896026202252887867526) (lf 4094042145) (lf 64329148555347) (lf 15436374118)) (node (lf 10805813393) (lf 13758980237) (lf 3211535) (lf 136353804124246)) (node (lf 8633913990596238000266) (lf 2040009) (lf 3424599) (lf 8633913990596238000266))) (node (node (lf 3288473609) (lf 170427993702422) (lf 132506789404841) (lf 126454038577176)) (node (lf 50031738740763) (lf 56630687948871) (lf 66528306159669) (lf 128654538260526)) (node (lf 1417385) (lf 1728595) (lf 3162407) (lf 131957099724906)) (node (lf 1433647) (lf 120410684874907) (lf 3359083) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 7583703057) (lf 1810589) (lf 3342709)) (node (lf 15944596496403) (lf 12685107379) (lf 1062978719843958954) (lf 10603487262)) (node (lf 8117414157133615939732) (lf 1646791) (lf 136905574121656) (lf 126456320278586)) (node (lf 1384489) (lf 1745107) (lf 3522871) (lf 1384489))) (node (node (lf 5033517067) (lf 63225610002451) (lf 133606435250403) (lf 3539327)) (node (lf 47832446984211) (lf 12685107373) (lf 62129722695729) (lf 11678277678)) (node (lf 2214846489) (lf 129206509461643) (lf 3195139) (lf 13825253454)) (node (lf 58827026554891) (lf 118211594469526) (lf 3227973) (lf 58827026554891))) (node (node (lf 3154370577) (lf 7852171315) (lf 127558852821158) (lf 133050571571216)) (node (lf 1261025489527685128) (lf 1441222253529661472) (lf 1666395641519816754) (lf 16241279011)) (node (lf 352291) (lf 1062970472097464460) (lf 3244315) (lf 131956025983066)) (node (lf 4094042157) (lf 1794139) (lf 3359067) (lf 4094042157))) (node (node (lf 96766755176584) (lf 12282388631) (lf 136905372803241) (lf 136349643374616)) (node (lf 87421711769747) (lf 118211393167559) (lf 136905641320661) (lf 102266795671606)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 3244331) (lf 136355548954736)) (node (lf 3154468903) (lf 120960977551514) (lf 3539307) (lf 3154468903))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 1810651) (lf 3375473)) (node (lf 5570224147) (lf 1116994424628641944) (lf 59930565173291) (lf 102265050841116)) (node (lf 120407194820747) (lf 127008023109831) (lf 16712114357) (lf 12214640694)) (node (lf 56628540203047) (lf 133605361361107) (lf 3457327) (lf 56628540203047))) (node (node (lf 891803995751907463) (lf 132503030849681) (lf 6376087583) (lf 3473785)) (node (lf 1237015) (lf 12550824107) (lf 59930564993069) (lf 10603749406)) (node (lf 2214846487) (lf 15638012041) (lf 16376365244) (lf 13825065027)) (node (lf 15637749927) (lf 16443482325) (lf 3522875) (lf 15637749927))) (node (node (lf 13624369291) (lf 133603213615283) (lf 860261) (lf 95667175669776)) (node (lf 118207768879251) (lf 1532087) (lf 132507057856689) (lf 13825064995)) (node (lf 2214797329) (lf 1679437) (lf 3326211) (lf 136353267253326)) (node (lf 129204361732267) (lf 2040023) (lf 3342667) (lf 129204361732267))) (node (node (lf 5301985291) (lf 16443154611) (lf 62129454243881) (lf 95667712540696)) (node (lf 50029725442067) (lf 811075) (lf 134706483585203) (lf 102266258800686)) (node (lf 1466531) (lf 12322848423588720623686) (lf 3490079) (lf 16107044965)) (node (lf 15906218155) (lf 12765570287955625001034) (lf 3162467) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 3288719377) (lf 14832853197) (lf 3539313)) (node (lf 10403111059) (lf 33539064487963) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 8043618172539944263826) (lf 963883583378350214) (lf 1693423836756607080) (lf 133053121708086)) (node (lf 127005875314855) (lf 133605092909203) (lf 3277107) (lf 127005875314855))) (node (node (lf 900812294652502150) (lf 1466419) (lf 1810593) (lf 3416479)) (node (lf 17044108140551) (lf 1548349) (lf 15906726093) (lf 10604027934)) (node (lf 10805829787) (lf 99740291179273090748661770) (lf 1056863) (lf 15435874371)) (node (lf 15637881001) (lf 1540282755446358086) (lf 3408193) (lf 15637881001))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 57731273252903) (lf 113259361976336)) (node (lf 118208171532423) (lf 1499295) (lf 16175136944) (lf 14630469667)) (node (lf 10805829777) (lf 7315628109) (lf 3514795) (lf 128657222615126)) (node (lf 129205167022219) (lf 16711868569) (lf 3342675) (lf 129205167022219))) (node (node (lf 5301985311) (lf 30239992635415) (lf 66528037642281) (lf 113259898847256)) (node (lf 32437673615379) (lf 1745101) (lf 133605831098546) (lf 119858445107246)) (node (lf 1384611) (lf 1695942) (lf 3260709) (lf 131956831289446)) (node (lf 12684992653) (lf 121510733439179) (lf 3424615) (lf 12684992653)))) (node (node (node (lf 188423) (lf 7583703085) (lf 14832803997) (lf 3473779)) (node (lf 14161240211) (lf 1414163272303001626) (lf 129758144512202) (lf 131951865233436)) (node (lf 85837127663781805736280076) (lf 5436416071) (lf 1693423836756607080) (lf 117660227125306)) (node (lf 127005875298439) (lf 6241820755) (lf 3424567) (lf 127005875298439))) (node (node (lf 614411) (lf 63225475784723) (lf 106993846205060452603936802) (lf 3441023)) (node (lf 47832447000599) (lf 4094074909) (lf 16175177901) (lf 133051511095326)) (node (lf 18144022470673) (lf 120410282221707) (lf 1056881) (lf 16643981379)) (node (lf 58827026571307) (lf 12617996332616565440534) (lf 3547567) (lf 58827026571307))) (node (node (lf 2080514059) (lf 8929061901273685835922) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 7896026205551489900678) (lf 175925887369248) (lf 64329148555315) (lf 15704342563)) (node (lf 10805780625) (lf 15906611405) (lf 3244303) (lf 14630559834)) (node (lf 3288703019) (lf 1646745) (lf 3473751) (lf 3288703019))) (node (node (lf 5436088337) (lf 170427993604118) (lf 136904835915977) (lf 128653061865496)) (node (lf 50031738707987) (lf 56630151012359) (lf 64329148440629) (lf 131953073193006)) (node (lf 1482921) (lf 63227623530515) (lf 3211559) (lf 133056611369066)) (node (lf 26941189349415) (lf 120960977617098) (lf 3391851) (lf 26941189349415)))) (node (node (node (lf 4764917767) (lf 91882494582086001678942224) (lf 14832803997) (lf 3252619)) (node (lf 29139004497941) (lf 12685107371) (lf 129207784521898) (lf 10940039198)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 16443613405) (lf 128655343566906)) (node (lf 3288670247) (lf 14832804051) (lf 3359035) (lf 3288670247))) (node (node (lf 10403029131) (lf 63225878437907) (lf 128658297348258) (lf 83572547584016)) (node (lf 30238650327047) (lf 12685107357) (lf 13577380161132188991568) (lf 12214255651)) (node (lf 2214846481) (lf 129207314768011) (lf 3227907) (lf 126457662455886)) (node (lf 58827831861259) (lf 1761493) (lf 3293509) (lf 58827831861259))) (node (node (lf 5301854225) (lf 7852236853) (lf 127558852591782) (lf 136349106503696)) (node (lf 1269787) (lf 175930450772000) (lf 1666395641519685682) (lf 16241680498)) (node (lf 417827) (lf 1695823) (lf 3391773) (lf 133055537627226)) (node (lf 7315267629) (lf 52233044189259) (lf 3391835) (lf 7315267629))) (node (node (lf 96767761850508) (lf 828762948696850582) (lf 132506789159081) (lf 86871887822876)) (node (lf 120407194837147) (lf 127007486189767) (lf 136905641320629) (lf 12214362166)) (node (lf 30239724216359) (lf 102158438002440724053245970) (lf 3309867) (lf 136355683172466)) (node (lf 1360113478899417126) (lf 120410617757850) (lf 3178861) (lf 1360113478899417126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0610e82110c8d 0x1e0e0ad816108a5 0x15822f6c6330bd9 0x1e162d685618c66) (w 0x18942c24787825a 0x1e2e31985ac8f13 0x16d23c6c0f50259 0x189431145b58aa2)) (q (w 0x14443c8c5b10f1f 0x18223cac2df0f27 0xb7a311c6230c4a 0x10f422d4797843a) (w 0xf361e682f08f33 0x143a3cdc6330b05 0x18c4298479d88ca 0x18cc310479f8aa6))) (q (q (w 0x1e8e31986308f43 0x167a3d2c5ed0c41 0x15342f8459f8c66 0x18823d3c4570be3) (w 0x1e7429887a38f46 0x1eae31085108f53 0x164a2c1c78b0b05 0xce41fb47a18f42)) (q (w 0x1ebe0d384828f5b 0x7fa3d8c5510ad1 0x84416f47b3830e 0x1ede31d85308f6b) (w 0x15a429885510c79 0x1ee615a86968ad3 0x1a3a3ddc2f306dd 0x4a3dec2db056a)))) (q (q (q (w 0x1632127c167049e 0x5b4120856b0c56 0x145431184c08b1b 0x98e13182508f7f) (w 0x1f060f181e70a49 0x13223e1c59f0b59 0x13ec27647c58956 0x1f2625584968f8f)) (q (w 0x17223e5c6cd0025 0x152c2cb45c98bca 0x1f3621186ac8a97 0x16822eec6330bb9) (w 0x1b4400945a18c5e 0x1b0e36180128da3 0x14c23e7c30706d1 0x106421846378c6e))) (q (q (w 0xf5c1e982f10fa3 0x1f5620a82f08fa7 0xcc41fe47d78832 0xf0c1e647d9881e) (w 0x10942148748879b 0x161e2a685868fb7 0x43e088800d021d 0x446354842b0e71)) (q (w 0x44421684290d55 0x164e31985928223 0x16b23eec7910a25 0x1f8613b87df8b26) (w 0x10c23f1c54f0b35 0x18942ea47e5880e 0xed43f3c5650bab 0x174631985d08fd3))))) (q (q (q (q (w 0x16223f5c54b0ac9 0x103c17845898aa2 0x153e2a785668fdb 0x15bc12185430b1d) (w 0x150e366817a8487 0x15ca2b3c5b905d1 0xff22a4c16d0a92 0x16842ca45738676)) (q (w 0x1b3627d84ea8b1f 0x177a3f7c43d0931 0x1fce2e987f18c5e 0xdba3fac5350d71) (w 0xbf41b747f7860e 0x1fee29a87548ff3 0x1ff63a884710e99 0x117a3ffc4b50999))) (q (q (w 0x165a400c18d08ea 0x11cc3eb45978f12 0x1a8421586ec8f13 0x1bac21686a09007) (w 0x1f363e686aa900b 0x1f3421584270e91 0x201e19d83f68f9b 0x14c416e878b0c61)) (q (w 0x1c7415a86928f17 0x1a6415a87229013 0x1ae421387609017 0x203e2328454901b) (w 0x204635c842d0e8d 0x204e35c842b0ea9 0x4a40ac6bd0025 0x10d435946c98d92)))) (q (q (q (w 0x133a40cc6b7102f 0x18ea40dc1a3034e 0xc8c267463b8bca 0x207e2a6860a903b) (w 0x20860f181f10935 0xdba2fac6330be9 0x5dc14248238616 0x83c16f4285850e)) (q (w 0x18563128614850f 0x18cc30845a38b46 0x2096184836e8c67 0x209e309862f0b29) (w 0x154c414c6210a29 0x20b63e182969057 0x18ac29c482f85b6 0x5b4002856b1063))) (q (q (w 0x20d60db81bd1067 0x144a41bc4630a21 0x18bc309483989e6 0x137441382748c27) (w 0x154c3108512904f 0x184629785538c22 0xeac13a87a10a25 0xeae297861109be)) (q (w 0x14e629d85390009 0xa6229dc33b06d9 0x6ec37d46118f86 0x15442d347a18e4a) (w 0x169e0c384568aa3 0x1452220c1690881 0x12ac24c483b88ca 0x15362a685b2907b)))))) (q (q (q (q (q (w 0x20ba41fc4f10a45 0x182a420c52f056a 0x130c2a6c2df0a9a 0x210e15785268c17) (w 0x12ac291484589e2 0x212611d8840908f 0x1fb2425c23b09c1 0x1fb61fb840b8816)) (q (w 0x9d2426c3a50a15 0x214616d884f8fbe 0xfea429c4f10a4d 0x163c14a48558216) (w 0x17ee30685fa8b1f 0x9ac291460d8b4a 0x8ec14b48578a52 0x1836306829890b3))) (q (q (w 0x1284291485b891e 0x17de31785f690bb 0xa5242fc4a10a51 0x11cc26448618aa2) (w 0x219625084c890c7 0x172a433c3a70a51 0xffa2e5c5b90c56 0x14bc3cb48698672)) (q (w 0x21ae28285268f2f 0x21b637b820f0cb5 0x21b2437c1f50422 0x14bc41d486d8f02) (w 0x21ce17f836e90e3 0xef417e83bf05e1 0x21de1ce82f090eb 0xff22f7c6250bdd)))) (q (q (q (w 0x100c1fb4879880a 0x21f620283f690f7 0xbc243fc2fd06d1 0x6b42404881878a) (w 0x2202240c4c9099a 0x7a41624881877e 0x221618483bc9107 0x7fa443c14b0861)) (q (w 0xf5417845978b2e 0x222e18e82f09113 0x2202446c39f05e1 0xe741fb488f880a) (w 0xdae198836a9123 0x123a449c04706d9 0xc741b748958bf6 0x19963328012912f))) (q (q (w 0xba400288310b71 0x27401580290b73 0x50406d80dd0142 0x8c411c88328053) (w 0x1d1c21287608057 0x3760b7801281b7 0x5be38284250e01 0x20c633784250ce5)) (q (w 0x1f6c39d84230e71 0x134610484d08fb7 0x148a44cc2af0a51 0x10a4327489b874a) (w 0x10a4376489d8ca2 0x10a43a1489f8dd6 0x154414b48a18ea2 0x1d3421187589147))))) (q (q (q (q (w 0x1bb421186ee914b 0x19c42118672914f 0x1d44211875c9153 0x22b618e830e9157) (w 0xfea457c33906d1 0x101c29348b18812 0x22d618e83bc9167 0x1f7e13a87df05bd)) (q (w 0x5b245bc05d0c91 0xd441fd42438486 0x2cc09648b987fe 0x92c27748bb8856) (w 0x22fe3178562917b 0x1e8e29887a30a25 0xf9c460c7f10c69 0x11c1a148c38a62))) (q (q (w 0xb6a462c3fb07ee 0x13823eec5350fba 0xba148c4910522 0x177a463c0230642) (w 0x3d41f5878d117e 0x18e631c85308bbf 0x22fe1eb83d305e1 0x14541048463099d)) (q (w 0xf4444448c985be 0x232e070812c9113 0xdb2466c3070779 0x12bc24b48cf8652) (w 0x13b2469c33311a3 0x1f8c2ec48d5845e 0x1fac13a47e384ea 0x1bda46cc12d11af)))) (q (q (q (w 0x4b246dc5330956 0x237606087e98fd2 0x237e0c7847508b9 0x18ee298863b0bb1) (w 0x15a43c648e1876a 0x18d631a853091c7 0x4b2472c2bf0d05 0x1e9428a48e78ad2)) (q (w 0x1bcc37b846508a2 0x23a617788808f4b 0x23ae474831306e1 0x23822ecc5e50bb1) (w 0x73c12748e18182 0x10cc25587a491db 0x1bac17a83a509d2 0x1bb41e886fb0de6))) (q (q (w 0x1a823d2c8eb077e 0x55c0a6864700be 0x23be2a8863c91d7 0x1bda478c5310536) (w 0xb2c35047a98f52 0x23d61d284e891e7 0x1e963d288f78926 0x18f42cec5b70b39)) (q (w 0x2dc2dbc53104ea 0x23ee1e886fa91f3 0x1a8431e80f51145 0x1b9c12882cf0a62) (w 0x149c157829d04ca 0x2411786bd0fae 0x229c3d2850109da 0x23dc43d86ef11d2))))))) (q (q (q (q (q (q (w 0x21ee09984308f4b 0x1e963d2843d11e9 0x1e963d288db11f5 0x18c6298882b0c61) (w 0xbc2415c5ef08a1 0x1e963d288a3895e 0x4b246dc36f0dd5 0x18ec1d748e98182)) (q (w 0x23ee257888891ef 0x21da47ec4250c61 0x11423d2c7a5095e 0x63c22e48ff88ca) (w 0xe741c9490188f2 0x16f62de82e89207 0x116c22e8025061d 0x241e1858460920b))) (q (q (w 0x1ebe22d87af08c1 0x148a484c33d06d9 0xccc1b6490b89f6 0x243e07a829a921b) (w 0xbc2488c7d71215 0xcd443e4913921a 0x242a48ac6ef10fb 0x245e3d282f10832)) (q (w 0x13a22dfc5bf05d1 0x14cc47e49198866 0x1bcc37b86fb08ca 0xbc448686eb122a) (w 0x11f40bd48fd922e 0xd4413288210992 0x13ec48584ed0a4a 0xbc43d286bd0902)))) (q (q (q (w 0x239437348fd91fa 0xba2472c0f501c6 0x17942f045cb8b96 0x23ce47986e68bc3) (w 0x9d2477c8ef0a61 0x1ea437949158182 0x245e1d288fc8f53 0x1e9448dc3a30a45)) (q (w 0x23ca47ec8fd122e 0xa5a479c0e301da 0x50c42048ef91de 0x125c0248340922f) (w 0x1e4416d491d8932 0x229c20187ac923f 0x248e280891a9243 0x230629888c107d1))) (q (q (w 0x148a492c3a30861 0xbd41b349278fae 0x23ae47583da9253 0x24ae15181e303a1) (w 0x24b61e385191209 0x23d417883510a51 0x13bc24b80491256 0x1e9447e87ef087a)) (q (w 0x11c426446bd8d7a 0x244429986fa91fb 0x10fe0b4843e9223 0x66212ac16704a9) (w 0x5a4221419982c6 0x7460b281d08887 0x74a0eac16503a9 0x58c0cd41d382ca))))) (q (q (q (q (w 0x95e0b382568337 0x942129c16704a5 0x59c131425182ce 0x24ae0b3892a84c7) (w 0x1e720e1c15d0385 0xb8c197479d8a66 0xcb6171832c865f 0x13e20e2c15d0389)) (q (w 0x57c12044f98896 0x12a622484a88483 0xdfa1bec2e506f9 0x5740e0437f85ca) (w 0x62e0ad818a8383 0x10e217dc2e105f5 0x58421b443982c2 0x10ee0b0843a886f))) (q (q (w 0x16323c6c4270f19 0x57441a458d82be 0x15162a28004906b 0x122a3c5470009) (w 0x14fc002453d8a7a 0x162a080048a7f 0x5b22a0c56b02d9 0x15bc0b6456b8ada)) (q (w 0x5b62b8816c8adb 0x14c2174c5bb05d1 0x18bc2af45318c7a 0x156631285588abf) (w 0x179a2adc5e50ab5 0x18ac2ba456f8c56 0x15d6315857a8ae3 0x15aa29ec62d0a79)))) (q (q (q (w 0x18b4174456b8c5a 0x14fe30f853e85d3 0x122bdc61f0b79 0x18142b640058c0a) (w 0x15162f185448adb 0x16022ddc5e30b7d 0x16ac2a345818b56 0x58e0b180128a8f)) (q (w 0x4a0b9c1730025 0x594009416982d2 0x59e0b3801282cb 0x4a0b8c1710025) (w 0x1b5400945ab8d3e 0x16fe36f80128b7b 0x4a2f1c6db0025 0x2c0bd40138dc6))) (q (q (w 0x3e007817a8017 0x10e2008c01102f5 0xb9c21b417b85ce 0x10e6173843a886f) (w 0x10da0bdc44502f5 0x111421c4437888a 0x10ee21588e88873 0x23822efc4270bbd)) (q (w 0x21dc35e45e58856 0x1af41ba88f68bcf 0x187e28c89268c0b 0x244437b84810992) (w 0x244c37582f50c0a 0x1bcc3d288a70dda 0x2302302c5e705de 0x120437b462591e6)))))) (q (q (q (q (q (w 0x18dc3c7851508ca 0x1e9437983c70df6 0x109448686ea8c57 0x1202315c5e70c56) (w 0x18ac48886f7078e 0x181637787a50c0a 0xaac0e881e506b9 0x126c20283fd008a)) (q (w 0x179c3d28605066a 0x179e0cb82508557 0xc340e8846102f2 0x2640b382a70726) (w 0x18ae47586ea8c0b 0x118c26682090f29 0x18ac1dc845b0f5e 0x13ac278892d0df6))) (q (q (w 0x12421881330c0a 0xcd41a8833305de 0x125c35e87ef10ee 0x18ae15587a5087a) (w 0x24b4316c5350df5 0xccc315860509d6 0x1af443b82ef066a 0x10f424b87ef0092)) (q (w 0x24a2155c2ab0f4a 0x168414b46058656 0xaac21f84e88c57 0xe7417883a50c5f) (w 0x2c0b3463d85e2 0x3d445d469f801e 0x54c0a586670d42 0xd441b646bd8266)))) (q (q (q (w 0x4cc42182da8dab 0xb6a36dc5310b6a 0x109446d46df856a 0x1f441dc842f0db6) (w 0x10fc27580990726 0x1bbc31e82ef0556 0x264275462f8c5e 0x1b8e1e386db8726)) (q (w 0x1bdc3d2c4b5124d 0x1bea421c5330fa3 0x18bc27488430dc6 0xaac31e82ef087e) (w 0x1b8e3c7850e8c5f 0x16d40a7878105bd 0x1e7421386290d42 0x1bbc37986f70f52))) (q (q (w 0x12d424046298266 0x106421886290f53 0x18bc37d84f10c7a 0x16b2314c62f09f6) (w 0xee41b748438f3e 0x1a8416786e490ef 0x1b961d880b3016e 0x230633387b70bb2)) (q (w 0x1bec29987a90ded 0x18a427d88db8c7a 0xabc3ee46298c5e 0x13c437d85290c5f) (w 0x10c427d813309d2 0x10fc27483f706a6 0x38414b48e1880a 0xdb2475c2b511d3))))) (q (q (q (q (w 0x5341ed48f78662 0xdac37549118862 0x18ec1d782f305ea 0x24a647b889e8c77) (w 0xdd41c586ed0c76 0x18a415586f311c2 0x18ee46d86298c7a 0x18ec27d85370fa1)) (q (w 0x158a314c63d0c52 0xe84277462b8c56 0x23cc1f5463b89d6 0x18f619587b70bc2) (w 0x17ec24584a11235 0xe9419584330c72 0x1bd41af88c50dde 0x1f4615582f10746))) (q (q (w 0xb1416d87850d79 0x99437384310266 0x149c157829d03e2 0xe8c1df86ed1236) (w 0x59a35ec4ed05e2 0xfec40380951046 0xe8c27686bd0dde 0x18a43e886eb05e2)) (q (w 0xbc447a82f1074a 0x149c0f884b88d7b 0x1af246dc91b0fa3 0xfea35ec2f1073a) (w 0xe0c45348e1825e 0x245c37348f3870e 0xb2c11780df0d06 0x199c27683fb01fe)))) (q (q (q (w 0xf4c1d288a71006 0xe8c35e88f3077e 0xdd448c46bd85e2 0x182a479c3ed0916) (w 0x554323878106e6 0x210c16f49178266 0x17aa496c7811233 0x24c60bd892f8a8e)) (q (w 0x106c499c1550861 0xcac3e786ea926b 0x1fdc37549378652 0xb7c3c885149273) (w 0x132410484631277 0x5f422f493d899a 0xb7a49fc2f308c6 0x21b448c49418b5a))) (q (q (w 0x250c25a893c9287 0xf6c218813302ae 0x1af420c82ef0df6 0x2cc47288e69287) (w 0x53c49649458266 0x199c4a2892d8d42 0x1bdc21883d90266 0x13ec4858527096a)) (q (w 0x1af420c86ed1286 0x251e27887a2928b 0x2a41cb846d0b71 0xfb428b8065002e) (w 0x17743c7812d07d6 0xb6c2d685b10ac2 0x14a427882af11ca 0x1aec37486f1124e)))))))) (q (q (q (q (q (q (q (w 0x145e35e8419068e 0x16b42ee85f511e5 0x1284157852105b6 0x24dc28b89388a43) (w 0x1bd431484310266 0xf2433386fb0556 0x145e4a286bd0832 0x38c29089470a4d)) (q (w 0x1f3c37589170d06 0x24dc28b84a106a6 0x1bd431484310266 0x251435e84190df6) (w 0x1bdc49682ab0dee 0x1af420c84310266 0x118c3c982da8557 0x14a426484f1055e))) (q (q (w 0x4cc15584b5124e 0x1af420c86fb0862 0x22ea155c945078e 0x21b43c5451781c6) (w 0x16e61a985288a43 0x14a423a81e90459 0x177625a84c9099a 0x1e4e06680d11029)) (q (w 0x18be29484f10c5d 0xe2c1fb8353124e 0x101421881331286 0x1bec35e82ab0dde) (w 0x37c1ba83fa91cb 0x15a445d48f38762 0x1a840a785208ad3 0x199c09980df0ad2)))) (q (q (q (w 0xff421882af07b2 0x13ec25a83530a4e 0x23941e386ed1216 0x1af415586ef080a) (w 0x229c21289388557 0xc341de48e58dde 0x41440a80cf122f 0xfdc19b8331100a)) (q (w 0x1014494838b1172 0x18a435e82ab11ca 0xbc41e8862c819f 0x14dc06742ab819e) (w 0x11c425a84c88d7b 0x1bec35e86f7102b 0x33c15586290a6a 0xaae1bc8624819f))) (q (q (w 0xdba312c84305b5 0xd14314c0070626 0x236611d88d88d7b 0x1f8a472c2bf0a4d) (w 0x1f5421847e38476 0x149c15786249253 0x24de255891c925b 0x188416d88450a25)) (q (w 0x24e62ed85d10b6a 0x10da372c6670dca 0x17ec2eb492f925e 0xbd421a83af0916) (w 0x24b24a1c3790656 0xbc44948133074a 0xfd41b649298faa 0x17d442e848a87eb))))) (q (q (q (q (w 0xb6c3ee84d70b5a 0x10c409982b51082 0xca406786f90df6 0x3fc37a86e70d06) (w 0xfec49080df0212 0x229c401889f07ee 0x24a41df839d074a 0x148a26bc7d505e2)) (q (w 0x1f4628286e78fa2 0xff242ec0df07f5 0x148a490c32901be 0xf4417849298a0a) (w 0x9ac29444d789ae 0x2516135850a925b 0x14a24a3c4630991 0x125a4a2c523128a))) (q (q (w 0x172c1bf494986a2 0x230e19588c28b97 0x108620f842105e1 0x180a4a5c0df0261) (w 0xe8c44d494d8a92 0x116a4a7c9451137 0x21924a8c30308e6 0xc7c264486588c6)) (q (w 0x255621e849692a7 0x255e280838309d1 0x9144acc50309d5 0x12ac25a88c492b7) (w 0x257e179845a92bb 0x125a4b0c5e9086d 0x245a4b1c4ad066a 0x147c264491781a2)))) (q (q (q (w 0x118418f845c92cb 0x25541a8891c92cf 0xc8c3e24969887a 0x140c12384ea92d7) (w 0xff404b839492db 0x101419a887d12df 0xc743cc497185de 0xd04006839292e7)) (q (w 0x25de17a83ae92eb 0x5b24bcc56f02f5 0xdd426f497b842e 0x25fe19483fc92fb) (w 0x1bbc15583c50dd9 0x1f5c20e84070d06 0xaae37c84310802 0xb7c2dd84f512f5))) (q (q (w 0x11bc23688390f46 0x1aec37486f11052 0x18dc3c7879f0266 0x251235dc5310b6a) (w 0x1bda378c2ef096a 0x135c1a386f10d76 0x20a615586fb0df2 0x182e09987810c15)) (q (w 0x3404b834307f9 0x15a23c0c8c5072a 0x182a2b4c0b311e6 0x1a840a7864706e6) (w 0x128409989390ad2 0xf5c33382ed128a 0x1bdc37d82ab1052 0xd7c4a287810956)))))) (q (q (q (q (q (w 0x1bb441482ed05d6 0x4cc1eb86e48ad3 0x15a437786fb06f2 0x20a415586f90dda) (w 0xaac2178829078a 0x15a631e86f48557 0x1074341840112d6 0x33c21884070dde)) (q (w 0x20ec379460b8556 0x1e3c15586fb0f32 0xc8c2b486f70c6e 0x10743418401063a) (w 0x33c21884070dde 0xb6a155c60b0556 0x14c42da87a3108a 0xaac09986fb0ad3))) (q (q (w 0xbc2155c2ab085e 0x662206c411081a 0x12d42914411804a 0x1174208845a8c17) (w 0x18f625684968823 0xf061e583c105e1 0x127c259804503a1 0x11dc22d4045892e)) (q (w 0x116c18e89048797 0x191e25684c88967 0x14a2341c96f07ed 0xfea372c4b11042) (w 0xa0428e46f38202 0xcd446846f58a0e 0x15042ba81c09043 0x18dc30a84da9053)))) (q (q (q (w 0x37c1ba88b89077 0x1a84059812d0762 0x148426882dc908b 0xabc4228133029e) (w 0x148c29481330a32 0x176434183530862 0x1e7c3db85ad0a9e 0xf6420286ed0cce)) (q (w 0x1bbc44483d1078e 0xb0c29444d18556 0xbb417784d68a43 0x21161bc89768ccf) (w 0x1bb41bc83d91181 0x1be415588c1878e 0xe4427744d189a2 0x23ce0f8852691a3))) (q (q (w 0xfda4b7c0b10259 0x14924bbc35706a6 0x12d4485497b896e 0xe1c205898185e2) (w 0x1b6e36d84e89307 0xaac26883d5019d 0x134619c836c8557 0x26163d6839d0d05)) (q (w 0xda24c3c39d0f59 0xcc434149898652 0x263619982f09317 0x11424c7c1e703a1) (w 0x162a4c8c2f3086a 0x1eb210fc21f0ad6 0xbc22c5c3a70742 0x24a417847d18fa2))))) (q (q (q (q (w 0x12bc4a249298816 0xe8c4c3499385e2 0x265617f8368930f 0x170231ec3330c79) (w 0x60c22942e985d2 0x136413a45c188d2 0x266618f836e932f 0x117a3eac3510fa9)) (q (w 0x2541fd499b88c6 0x267e1dc8368933b 0xbc24d0c35306d9 0x12ac4b589a39136) (w 0x269e060878c934b 0xdc218dc31b08a1 0x65c48349a98616 0x1bce1c886f29357))) (q (q (w 0x26b622d83230f5d 0xf2a4d7c5d90c31 0xfd41fb43cb85fe 0xbc21fac3310fb2) (w 0xc041b749b190e6 0x26ce1bc83b08603 0xeba4dac0fd0261 0x225c26b49b786f2)) (q (w 0xaac44b86ea9373 0xf9c3f983b69377 0x26ee4dd80ce937b 0x264a4dfc8f71111) (w 0x1aec37d49938fae 0x1f5c21884d7068e 0x1bac44b88c10dee 0x1aee37c86ef0556)))) (q (q (q (w 0x146429682af0f15 0x133426481330412 0x22243eb84b50862 0x142c29648c187aa) (w 0x55c116817903d2 0x12040d687f707b6 0x12d421884cd0992 0x1bac33384d70fae)) (q (w 0x1aec44b88c10556 0x8b64dd82ab0dd6 0x26e226bc99f07ed 0x1bac116840707ea) (w 0xf543eb422d8556 0x1421fac4310557 0xd74372849b0082 0x146444842f095e))) (q (q (w 0x149a1aec5190a45 0x154414c46678a06 0x12d41ae84c88d77 0x1f5c29b86f71183) (w 0x18b411683d51112 0xe74462422d845a 0x1bde0f685248c5b 0xfa21aac35500a5)) (q (w 0x10f43d749b981da 0x270610e870c9377 0x15024e1c06f0e01 0xb6a4e2c20b041a) (w 0x107c43549c78562 0x82c106816c90d7 0x272e101845e9393 0x13a24e6c36f0e01))))))) (q (q (q (q (q (q (w 0x1c024e7c3a5073a 0x10f44e749d180be 0x275619c898493a7 0x275e1fe809707ed) (w 0x22224ecc2c10a4d 0x1fcc1d746478c8e 0x24d445f47f387da 0x844232893a93b7)) (q (w 0x7a40f685289277 0x66e0d3819a93bb 0x13324efc32305e1 0xbfc17849e183d2) (w 0x5f4104820693c7 0x279e20583fa93cb 0x1332413c23b104d 0x184416e49e98442))) (q (q (w 0x214629788508c23 0x1f8416f49eb856a 0x27be048816693db 0x13bc274826704a1) (w 0xad43f082da93e3 0xc7418847e18a5e 0xe2c2774311877a 0x13a413384ee93e7)) (q (w 0x76441949f58716 0x27d412884ee93ef 0x14bc3ef49f58716 0x11840d381988fbf) (w 0x50c3f0419988b6 0x27e61ce88848fc3 0x125a4fdc1470f2d 0x117a4c7c49f131e)))) (q (q (q (w 0x22d44f349fd8646 0x2806183846093ff 0x20ca501c3070331 0x136a0c4c1890302) (w 0x168c26f4a05886a 0xb8417482fa8b47 0x281e30984de85d3 0x9ca504c58903fd)) (q (w 0x160c0ff4a0b8476 0xb9c22288328b07 0x16b42c98272941b 0xef418189e6941f) (w 0x1c00680d49423 0x8243d987fc81ab 0x27b2509c4cd0992 0x83c50ac52f016e))) (q (q (w 0x53c0a686531152 0x285e21187cd0266 0x19ca50cc1471429 0x108c50c8a1b8fa6) (w 0x1b5445f4a1d942e 0x105c4454a1f8862 0x1a3c218893506de 0x287c4548a150286)) (q (w 0x108c3ed8a1d0ca6 0x6c44634417942e 0x287c267808106de 0x83c10886531156) (w 0x108c3ed84170412 0x1f542184417942e 0x1f6c1b6836f05fe 0x231e20b8187114a))))) (q (q (q (q (w 0x118c23884c11155 0xccc02848ab8a5e 0x147427d88890886 0x1f6c455805188ba) (w 0x22ae3e6814f0296 0xdd426c84ed0ebd 0x118c22f82f30766 0x14bc289851509e2)) (q (w 0x187a1d9c22f0846 0x22ac250805108ee 0x1f6c21183b30ec2 0x2dc3ef814f0296) (w 0x16c43c785ad0ba2 0x22a416f85b3103e 0x4cc3e6852f029a 0x231c0a78653041e))) (q (q (w 0x105c0be8187114a 0x1c12028c4230f9a 0x1f3402883b3859e 0x287c14240518846) (w 0x1f3416780510fb6 0x1f6c36a8888882f 0x27aa20bc4170862 0x2dc1d945d18476)) (q (w 0x1b3c3ab80590052 0x22a40a5868f0e56 0xb7c2d88559029a 0x14bc0a78653041e) (w 0xd1c20b87cd0266 0xa1202cc4231112 0x105c0a68059059e 0x1b6a028c7cd00a2)))) (q (q (q (w 0xc4a02cc4fb1236 0xc741894285863e 0xb7c3c888708627 0xb4445343b38a5e) (w 0x20ca028c7cd00a2 0x452025c04b009a 0x1322026c0e7013a 0xf0436d40e788f6)) (q (w 0xa7424f852707de 0x13ec27484eb054e 0x98c4ef851c882f 0x13ac2748099082e) (w 0xa8c128426389f6 0x14941a88265093a 0x98a151c4af0a46 0x13a404c82a3139e))) (q (q (w 0x127a131c4fb09d6 0x196a151c49906a6 0x1bc321441780c2 0x174327449d80c2) (w 0x44230fc49d0d52 0x3041d846d5878e 0x21e619a88789067 0x1c5435480e10d15)) (q (w 0x1ad40708696914b 0x218429848a78e42 0x7042a2857e90c3 0x3c00585be9153) (w 0x3c00586c28b7f 0x3c2d546c38022 0x1182455c0110016 0x10f422e48c7887a)))))) (q (q (q (q (q (w 0x142e433850a9237 0x27a2433c8f30a45 0x12c424c48f3896e 0x132a4f4c1c713bf) (w 0x2d40144a158956 0x285e19583668053 0xd0a50ec38f0621 0xbc21a1c3ff1172)) (q (w 0x18439d4385870a 0x13ec2924a218ca6 0x289621a87089447 0x149429383570971) (w 0x283e50782d8944f 0x1302514c1e71155 0x442515c21108ca 0x24b44234a2d877a))) (q (q (w 0x1f5c294492d8956 0x28c623884ca945f 0x4324f0c4b713c1 0xaec2924a33808e) (w 0x1e944444a358a0e 0x22223d2c47b0a32 0x1e942648a37896a 0x28e646088888f4b)) (q (w 0x240a51dc32b07d5 0xd4c27580990782 0xc8c24149038926 0xa620d7c51b035e) (w 0x146e0dd859f0066 0x25ca51ec1bb0919 0x10943d149738646 0x1ae429988210d5a)))) (q (q (q (w 0x28fe21e84e909e2 0xbc419984af12a9 0x1172520c2ff13a6 0x28fc1a04a4388f2) (w 0x28fe52086a907ba 0x1ad451f8a110d59 0x11744b38475061e 0x10f445581d1031a)) (q (w 0x14a251fc0491482 0xc7c1878a1112d2 0x5d40f181c70822 0x93404a8091147e) (w 0x10f400480990492 0x22aa124c4951482 0x11d429484cd03d2 0x5d416681d083d3))) (q (q (w 0x140c12881e90906 0x25a41a082ef0db6 0xc141868905092a 0x290402482490b56) (w 0xe1c47a41e9887a 0x7a419a831f85e2 0x10f412485ab060a 0xe4a0f4c2a70092)) (q (w 0x16aa124c30f0012 0x922153c30d071e 0x16aa47ac2f1066a 0xbac182891d0722) (w 0x13bc31d82a711ea 0x10f424a804903d2 0xcfc2d541e99482 0x12724bac9750722))))) (q (q (q (q (w 0x2846021849d80fa 0x28441a0899d0b55 0x22ac0d1818d0d42 0x13bc13384b10a3e) (w 0xc844b3897509d2 0x1aa41768303060a 0x7a415184991482 0xa8c18f8321887a)) (q (w 0xc3a18fc43d03d2 0xc7c1a0800712ae 0x7a4151832105e2 0x228a0f4ca41087a) (w 0xc740f4895513a6 0x255423c8a2883d3 0xbc447a89050546 0x290421e82a7063a))) (q (q (w 0xc3e0f484ff09fa 0x940c688ed03a1 0x10f4455847908ba 0x9342d5431f83d2) (w 0x146422e8411004a 0xa8c18f8175038e 0x7a427f84fd05e2 0xc3c18e843d09de)) (q (w 0x13ac1228262861f 0x274c47a431f887a 0x26412882cd131e 0xc8621e84e909d6) (w 0xc7c190824b04c5 0xa9c04c85ab060a 0x10f418784e909d6 0x1fba125c1e91482)))) (q (q (q (w 0x240445584b10f82 0x13ec13184eb048a 0x240c27442a7887a 0x72c24c849f067e) (w 0xc1621e81e90496 0xa8c18284fd1115 0x91448088ab0396 0x98c21e81e90496)) (q (w 0x1272182c1e9087a 0x22ac35081a3034a 0x1aa40f381cd0082 0xbc418189748083) (w 0x1c520849f0546 0xc1431d84ef0496 0x2904020430f887a 0x11e422e804912aa))) (q (q (w 0x92c18781cb1156 0x7a418284eb09fe 0x20741784041887a 0x12b423982f083d3) (w 0x6644ad88aa8497 0x69c00381cd0396 0x1043cc843d08c2 0x16ac0ca81d08397)) (q (w 0x13a42758099048e 0x79c45583058a06 0x1e6421e8461034e 0xc12187c1cb0082) (w 0x10421e846102f2 0x179c2d543058396 0x241268198863f 0x161218fc461063e))))))))) (q (q (q (q (q (q (q (q (w 0x190c10981ff0dc6 0x120c299832700fa 0x13ec35c84cd0d6a 0x1a8418f84eb09e2) (w 0x7840f281c70392 0x72c18783051156 0x69c0be84630366 0x1043cc843d08c2)) (q (w 0xa9c25589ac838f 0x10f40e384990082 0x183c2ce82728083 0x10d43d38638838f) (w 0x139c04c82548397 0xd6c02941e584ce 0x84e02086b680a7 0xde44d989af09c1))) (q (q (w 0xc1623e84ce854f 0x171a187c13512dd 0xb3c352431f8b02 0x12bc2944321858e) (w 0x1276204843088fb 0xbc2273c9d10c91 0x53c21844fd8a12 0x1461d4805089ff)) (q (w 0x1a7a1aac04306a9 0x10ac419451f8022 0x179e21189b28b03 0x2112302c4250c09) (w 0x4d428b460f884a 0x1a7e0b08a0c8a2f 0x172a299c5331455 0x57445445cb85ca)))) (q (q (q (w 0x17460a185d08dc7 0x1fca3d3c14313d5 0x108c4de47c18846 0x6260ad81888fe7) (w 0x24e2419c5351279 0x14d446448458a6a 0x34c00480d69117 0x35e21189b681a7)) (q (w 0x230a3dac5370f69 0x10a44a148a3884a 0x230e29b893a9153 0x1c2464c2b50f15) (w 0x4322abc53f0aae 0x133a476c0070012 0x10d422948f5844e 0x9422c819a9207))) (q (q (w 0x11662f58438804b 0x17ae22e89670905 0x126424b804903a1 0x24e61628526920b) (w 0x2c00780110025 0x24f619584909277 0x5a21adc35b00a9 0x250e005800f0022)) (q (w 0x16a24b7c01102c5 0xcc4444456d8ada 0x27404f804a8b53 0x1492025c117022a) (w 0x184c26e409d8a16 0x142e11d8274813f 0x25d620184051361 0xa6a4cec52f13d9))))) (q (q (q (q (w 0xfdc06f83750b46 0x2c0b245a387fa 0x2c36449af8022 0x1c02364c011001e) (w 0x28ba4d8c73f030e 0x38434749b3896a 0x26f62388410936f 0x216a28ec4fb0a39)) (q (w 0x3d44db485b8376 0x19740308744936f 0x304058867093a3 0x3b407a867e93d7) (w 0x109421386a893db 0x28460718686941b 0x19ac35280b30e2d 0x19a405987029453))) (q (q (w 0x442df4a2b93d6 0x28fe02e86b28b7f 0x1962520c329091d 0x14c251fc1bb147e) (w 0x61c3b94a099412 0xe2c4ff4a458e22 0x29260608276948f 0x27de0ff803513ed)) (q (w 0x14ca525c0e1061d 0xb622a6c2110a9a 0x7244ef45838b06 0x293610882dc93bf) (w 0x70a527c13d05b5 0x294614a82970072 0x294e29b85350ef9 0x295633a813d0d61)))) (q (q (q (w 0x295e40e83a507b5 0x23663818a2b11b1 0x11523c8c79105b1 0x65448344558f76) (w 0x296600e818a920f 0xbc252dc06f0d55 0x6940404a5d92ce 0x150a0d2c4110346)) (q (w 0x123252fc2bd0576 0xce44eb4a618bf6 0xa64490849094c7 0x14e2490c59f0bea) (w 0xdb40884a6581e6 0x290e0c68a4294cf 0x29a608884d10f99 0x14c2535c843149d))) (q (q (w 0x254c1b746bb8d76 0x12b4199849a94db 0x44419c87cc94df 0x29ce44b82f094e3) (w 0x276c3464a7591ee 0x19c409f81390ca2 0x29e63c7851294ef 0xe4a53bc13d14ed)) (q (w 0x262a53dc4ef0c76 0x14e24c5c2ef080a 0x6cc1034a7d817e 0x9c414a8a7f82fa) (w 0x293c2d685930b3e 0x9c638186711456 0x150a417c0e1105d 0x2852540c2c10586)))))) (q (q (q (q (q (w 0x13c441b4a1588ea 0x239c14785b6906f 0x44453a87cc9507 0x124c245874e94eb) (w 0x2a1625084330652 0x1074543c1530861 0x2a0433385429513 0xbc418087ca8ccf)) (q (w 0xfec3ec833b070e 0x121c21c4a8b87fa 0x119447f82990982 0x15042f4874d0566) (w 0x14e42a282f30616 0x1f2c02b805b004e 0x44454580df0206 0x8c411c879f0de6))) (q (q (w 0x207c3c682750e92 0x15842c9859f0bda 0x1d5416f85ad0b66 0x1d4428e86510a6e) (w 0x6b40d482230356 0x2774333819d044a 0x1ca41048203083a 0x134c35586cb0e96)) (q (w 0x2a1429140278e06 0x4643f2410389d6 0x1aac3c6874907fa 0x13ec2898754833b) (w 0x1e3c0ce810309e2 0x16b42d885610bea 0x1aac3388a2b149e 0x28dc485419d855e)))) (q (q (q (w 0x14dc3aa87510353 0x6760ce81ab8a6a 0x19c45158a8314d5 0x225c1ed42238e06) (w 0x14d453a82228873 0x149c27d85010eaa 0x107438b86ab033a 0x224c086419d9512)) (q (w 0x4443e6839107fa 0x16b42fa81030f3e 0x1c5c34682b505b6 0x1d5429a819d09da) (w 0x1f743aa410387b2 0xad408184f109f6 0x40e38b819d0d1a 0x40c111c3d70fad))) (q (q (w 0x1cc0ac84308207 0xd429e855500e2 0x267400c82990472 0x167c187842d0f4e) (w 0x1ca416b85ad0ac2 0x19c407082b50d96 0xa62038c6ab0d1a 0x167c18787e114fe)) (q (w 0x121e07082b50ac2 0x121c2d681ab149d 0xad40fa80710412 0x1c6355868d0ce2) (w 0x26e41a680a10b95 0x1fc408b8115009a 0x1e342ef85630abe 0x101c18a87490f9a))))) (q (q (q (q (w 0x28ac03884010fae 0xad407081030ce2 0x1d2c269819d0d1a 0x1c635587030e2e) (w 0x1502050c39909f1 0xf643aa41038ae2 0x20bc35541158a6a 0xad438187530476)) (q (w 0x1c4544868d022a 0x23a434641178e2e 0xb742d6859f1512 0x149a0d5c2090d56) (w 0x150c18ac26504ce 0x14dc3a88221044a 0xa4a0d5c22f0356 0x164c2cf827314fe))) (q (q (w 0x38438182db0b5a 0x8bc3558a890d1a 0x45438b81170356 0x14b40a88052822b) (w 0x5e4133811d023e 0x94c0068095011a 0x7cc02941ab84ae 0x47408f815100a7)) (q (w 0x27c40068095011a 0x149c29484e503ca 0xabc15a868d0356 0x45638b8117022a) (w 0x8bc11d80710ea5 0xb5a038c7030e2e 0x1aac5158209109e 0x6a43aa41178e06)))) (q (q (q (w 0x1a7c13080d882a3 0x194410c807500b6 0xdd40aa84df09c2 0x75c1fd87530862) (w 0x37c07780f30e92 0x1e3414a82d702a2 0x168430985ad025a 0x16542c9855b0a9e)) (q (w 0x14dc13a87510b36 0x214408b82710a6a 0x19c438186ab1456 0x3843158a4a80eb) (w 0x28ac42880750d1a 0x1d638186710d56 0x22cc1fd84f112f9 0x37c07a86130e92))) (q (q (w 0x1d4c28588d90b2a 0x34c10480270fbe 0xabc38186ab1456 0x9e03a82b50d1a) (w 0x47408f815500a5 0x27c40068095011a 0x149c29484e503ca 0xad434682af033a)) (q (w 0x1c5c038811500ea 0x23642e88d880a7 0x6cc3a68195040d 0x1d3c14d87cb086a) (w 0xcec19c80df0202 0x1d2408883fb07ee 0xdd404686ab0f1a 0x149c27884dd09be))))))) (q (q (q (q (q (q (w 0x1684309878d0e92 0x142c2cd85950a9e 0x1a3401380530ea6 0x28ac03a82af056a) (w 0x1aac3818717022a 0x384416402780e2 0x1d610482d680a7 0x1d443eb847b099d)) (q (w 0xb6c29a85370eaa 0x1074346805300ea 0x107434640538d56 0x9c02982b500eb) (w 0x1aac53b871700e2 0x14e27d8526804f 0x1ce2013c2d1004d 0x9c169407180de))) (q (q (w 0x20741ab82f0811b 0x34e4928431099a 0x191a06cc36505f5 0xd6403f411588e2) (w 0x19440a784311112 0x194203fc209041e 0x163c139411780ba 0x5460bf8272823f)) (q (w 0x29920cec1bb0e9d 0x6a62a080ef81de 0x22220d5c0b914f9 0xaa0f2c431080a) (w 0x6d40dc818502fe 0x95e486888884a7 0x2182130c405117d 0x11642e042678376)))) (q (q (q (w 0x9c611c802b0a8e 0x10c4149c41b1111 0x844518875085f7 0x12340ff84a10412) (w 0x10cc21e874f0376 0x137405084e0869b 0x15bc30e84370143 0x98a1acc5410a92)) (q (w 0x20dc22e4365887a 0x14ca20dc43d09d6 0x9ca0e3c187038e 0x104c42f44598b2e) (w 0x3e401d8749091e 0x118c26087508077 0x1fbc22e883d0942 0x13d426e447b887a))) (q (q (w 0x121e2f4816d086e 0x151226fc0170055 0x942272c06900c6 0x140429344f98132) (w 0x155625584cc8a67 0x156e10482110ea2 0x17b4138801704ed 0x16b40dc81b50b26)) (q (w 0x1d3c2ad82d90b06 0x14d4365874b0e52 0xc943eb4271830e 0x1aac0a784310102) (w 0x1944365872909ca 0x160c104820f1392 0x8c411c82710376 0x61c29a86cb0e96))))) (q (q (q (q (w 0x47c2ad819c84e3 0x8ec138411f941e 0x6760c38535023e 0x9c610789330ca1) (w 0x15862d6887b05bd 0xa3413881ff0f36 0x1a3420e81870a6a 0x1d422b8c19d056a)) (q (w 0x14a425084ab038e 0x1aac27f8650838f 0xa6c0ff812b041e 0x14c40e3874f0376) (w 0x16542ce85870b42 0x10742b882730b32 0x67415782b50d1a 0x137a0cec535030e))) (q (q (w 0x144413b875108de 0x13c42c9878f107a 0x16c40d981b9036a 0xb642c184eb0b5a) (w 0x1d2c394855b087a 0x1d4c11785350d96 0x13fc16941c78476 0x194426784730fae)) (q (w 0x824108820f0ea2 0x71c3a781bb0b06 0x1d540ce874d0a6a 0x1c5c38180270dda) (w 0x156c3c8841a838f 0xd8c196441b8a6a 0x28f424884a707c6 0x151c2f485c702f6)))) (q (q (q (w 0x1e7c14c802b0a8a 0x16b42cf85f50a36 0xd8e11c823b05b2 0x1a342a880e90531) (w 0x28f43eb86670bfa 0x128425b847308ea 0x15bc0bd84cd099e 0x82c4e287510056)) (q (w 0x1d3c1b182090422 0x6140bf82530836 0x8c43a981c702fa 0x1d2c394822f0476) (w 0x6743a685350d96 0x1c0c01386ed0eaa 0x11ec3a941c78e2e 0x6e40da8545090e))) (q (q (w 0xa5c14a80830366 0x167c319881f04ea 0xb642d685b30b26 0x1d2c394874f0ab6) (w 0x5f40ce874d0d96 0x14d408f817f030a 0x133c3c48430823f 0x82410881330ea2)) (q (w 0x167c2d682d905b6 0x71c08f81bb052a 0x1d540ce874d0a6a 0x1c5c38180270dda) (w 0x71e4b982f0823f 0x1d540ce874d095e 0x140429480270dda 0xad4346841d0a4e)))))) (q (q (q (q (q (w 0x8ec3a9811f055e 0x1612118c7170e06 0x14d413881ff14f2 0x11ee53c85f88837) (w 0x15bc0bd8487947a 0x1d3c20d817f0a82 0x149c25084f10462 0x1d2c11d828d0a52)) (q (w 0x1d540ce85350d96 0xabc38180270dda 0x1a3420e82b10566 0x8c638b811f056a) (w 0x106e21e850114b9 0x106c3a9855309b9 0x5fc2a0856f086e 0x1b2c3a5845902fa))) (q (q (w 0x13c43a7874d0a6a 0x129e2c985608837 0x151405588bf0ce1 0x54413a818502da) (w 0x106c0dc84a704e6 0x156c2948527095e 0x1b2c3a587290e9e 0x2ae20e819d0a6a)) (q (w 0x1512138c27108b1 0x23c42fb80830076 0x1b2c39486350b6e 0x128427884868077) (w 0x134c0bd85290a4e 0x221c3e6417b8a6a 0xca423d848e8837 0x14a427884a10b46)))) (q (q (q (w 0x106e20e841b1166 0x1d4a22cca2b0d55 0x67429a817b0836 0x1c0c3aa841d0376) (w 0x5b42a0856f0076 0x6ec138818502fe 0x1a3420e82310156 0xabc15982b50562)) (q (w 0x1b2c3a58535023e 0x9c37687030e2e 0x1d4029403b8eaa 0x1d3a03ac2af056a) (w 0x1d341b180ab86ca 0x160c0c3818502fe 0x1c0c365874b0e52 0x11ac2e180d8823f))) (q (q (w 0xac2a3845308ae 0x9dc1a680b50e9a 0x47c0dc81b504a6 0x8bc11c86cd0866) (w 0x1c0c365874b0e52 0x17d42f685930f36 0x2d616c85ad0f3e 0x61c0dd80ab0e99)) (q (w 0x2d450782950157 0xb642d6859f0e06 0x36609983f4816b 0x47e22984ab128d) (w 0x10cc1a6874d087e 0x222425a8a1282f7 0x8bc366817b04a6 0x1d44365874b0e52))))) (q (q (q (q (w 0xa54055827282f7 0x167c2f685f502f6 0xb5c2d6879b0b26 0x19c405a853701b2) (w 0x1c0c38b807507b2 0x1bb401d808d00fe 0xf841be40ab804e 0x10dc26e84e109ee)) (q (w 0x151c1ac85e90b9e 0x6ec0dc81b50a8a 0x142c42c82950106 0x164c2cf86330f3e) (w 0x16b40c3818502fe 0x20e11d82d9141e 0x1a3405ac14b05f5 0x4543a7417b856a))) (q (q (w 0xa540c381bb0e9a 0x16b42c9859f1416 0x14dc3a880d905ae 0x1b2c3a587290106) (w 0x8ec376807f0a1a 0x2ac3a9817b0e06 0xec0138717011a 0x9a01dc2cd004f)) (q (w 0xb3c355407f859e 0x1fe03f86aa8107 0x23614082830a85 0x2ae0f081ed0935) (w 0xe4a08ac43509c1 0x273c126881d1306 0x67627d84eb09d2 0x147402983230841)))) (q (q (q (w 0x6e621e895a836b 0x12a20f6c94d0951 0x28f424882318696 0xa64072858c8473) (w 0x17ec11c4253852a 0x1a3430182530b4a 0x256c16085490866 0x9b4365874b04b2)) (q (w 0x134c38b81bb004e 0x17f42da82da8473 0x11742508433147a 0x63e23a818f0996) (w 0x2232129c473099d 0x13b42928527096a 0x150c12285030472 0x12ec0138717031e))) (q (q (w 0x1404178423984a6 0x10842948527096a 0x91615782b50d1a 0x91411c84b70999) (w 0x1e2a11cc2530e2e 0x25ec04642458422 0x7b2046c4fb036a 0x12440ff834b0302)) (q (w 0x18e42fb8587147a 0x2343a984350c6a 0xacc15a82b10d1a 0x1b2c3a5878b055e) (w 0x1c5c0dd84bb004e 0x6060ce8026811b 0x15241a586030951 0x8d40ceca3d0922)))))))) (q (q (q (q (q (q (q (w 0x10d431a82670bee 0x1b2c3a581810ea6 0x82438b81bb0976 0x236046820b041a) (w 0x28c425b818f0a85 0x1bd438b878b0412 0x6063a7802708e2 0x24ca0c7c507144d)) (q (w 0xb3c3e641b58812 0xa060aa82fa84e3 0x296a141c05d0ca2 0xec3768027059e) (w 0x1c216bc2570e72 0x26fc3e6434d89a2 0xdf616783638222 0x10242188155022d))) (q (q (w 0x167c14c80e10d1a 0x14d416f41178376 0x14d42ad884307c3 0x106e01d86ed0eaa) (w 0x272221bc5350f3d 0x8fc1f0846b89ca 0x1d2c39488f1046a 0x3d40dd85350d96)) (q (w 0x150c23f82f088f7 0x12dc21f895b139e 0x133426787ff0472 0x844106820b0ea2) (w 0x11ec3a983e10412 0x16b438b8535004e 0x1bb420d874f086e 0x8e603f87550076)))) (q (q (q (w 0x210a20dc24d11a1 0x1a3221bc7550a6a 0x194421881550dbe 0x101c21b83e1041e) (w 0xec37682390e92 0x8e638b87550a6a 0xa0c14c82b50d19 0x6ec16786ab01ea)) (q (w 0x167c013803b0dda 0x1d2416b874f0e2e 0xd3435542d78472 0x9c16686ed059e) (w 0x45e03a8116869b 0x14142508a410d05 0x10de20388b30a52 0x1a343a689011501))) (q (q (w 0xa6449080e1086a 0x1d4c2218437055e 0xd343a781bb022e 0xb3c35582cd0dda) (w 0x167c2fa82d7080e 0x45e01382390e2e 0x1a3420e847d1111 0xb5e16e82af056a)) (q (w 0x2224323841906b9 0xb5c29b87510956 0x1c5c16686ed0ab6 0x6043a642d7804e) (w 0xb741088751011a 0xa0c355408d8e9e 0x5ee15a817b0d1a 0xec3768443011a))))) (q (q (q (q (w 0x45c2d682d70e2e 0x1d416d408d8472 0x45c2d68717011a 0x118c4c840758472) (w 0x23f4264836f0e9a 0x16942f8806f0e72 0x2360dd80f50532 0x1644938863087d)) (q (w 0x234041405989f6 0x1bb43a4874f0e2e 0x9c51b80590ea6 0x5ec16b85370ea2) (w 0x1c5c01d86ed00ea 0x16611c81170b5a 0x1d429b8a390ea1 0x16611c8059080e))) (q (q (w 0x1d602c8271004d 0x13244ee81ad0a85 0x14a4291826b099a 0x138c4a24083880e) (w 0x29c42c587ad092e 0xa62046c1110a46 0x2343a781bb0256 0xb3c29482af0d56)) (q (w 0x84416e85ad0b3e 0x14a415780830ea2 0xec3768075080e 0x16429780270e2e) (w 0x16d43c7888a8107 0x45e2fe85f9011b 0x17d4095c8cf091d 0x5ee0dd83e10b5a)))) (q (q (q (w 0x22cc28a82af123d 0x8242678a5708c6 0xb3c08888bf02f6 0x16429780270e2e) (w 0x1bb403a84a10eaa 0x12ac3a784b50076 0x261c4f141818106 0x5ec3a784af115e)) (q (w 0x14bc38b854d0e9a 0x20c250875500b2 0x6043a8821100ea 0x44201dc03b0dda) (w 0x9c01d8083859e 0x26fc088403b80b2 0xec03a82cf02f7 0x214a01dc02700b2))) (q (q (w 0x55c2184059883a 0xec53b807e80eb 0x1fe23a84ce8077 0x3ee29f855d01f5) (w 0x60617082e5076d 0x10ea10cc21905bd 0xae211cc0c111ae 0x1ac07d426b8ada)) (q (w 0x17432d40fb80ca 0xae602e86408507 0x1d1a16bc47908bd 0x270c351434d80de) (w 0x28ac05b866286bb 0x1bc35b43e18752 0x11e600789ae886f 0x125a23dc4fb0db5)))))) (q (q (q (q (q (w 0x8ac28f4487931a 0xbd40e544a78452 0x1bc35a44cb830e 0xcfe19f849a89bf) (w 0x1d72271c22b1429 0x17fa27bc69701c6 0x17432945058a72 0x1c5403786a48a23)) (q (w 0x112c223850e8a37 0x1d2406087048aa7 0x157607a86fc8ab7 0x24622b0c7a10ef1) (w 0x1fa2b6c5350422 0x14dc122456f8456 0xb0c16086c2848b 0x15c620985288587))) (q (q (w 0x160e11d837909c1 0x3de07b80f90a89 0x3e617884af090d 0xfa2243c1bb121d) (w 0x48e1bc85e70246 0x6b42c5c1e108f1 0x163e0c389028b1b 0x29ea26fc4df0e85)) (q (w 0x6ec3ba45978a3e 0xa0c35a459b8e42 0x444a185968507 0x165e19c898e8023) (w 0x192a2d1c4ab1209 0x4b402e865301ea 0x170e18389ac8b4b 0x127a2e3c35307f9)))) (q (q (q (w 0x2c4b745cb839e 0x1bdc513400b801e 0x9042728590801f 0x1d1c02f865e8bbf) (w 0x5960b2849e8bd3 0x18ae32f80610e8d 0xf820f9c1f306b5 0xafc161435b84da)) (q (w 0xf862128a168587 0x20a2323c41511b5 0x10ac46e465182ba 0x7b622481ec8ccf) (w 0xaa224c5370a99 0x10a4265402b82be 0x48e21181228997 0x28ea025c1410095))) (q (q (w 0x14043234141884a 0x191e29a82868a9b 0x2462153c423054d 0x79c23c44238a6a) (w 0x149c37884fc8d87 0x2cc46546cb8816 0x1bde49283da8deb 0x4d635a81350d2d)) (q (w 0x253a3a5c8970ded 0x6043944789880e 0x1a4c07687588f23 0x1ad437a86968f43) (w 0x1bd63a887210cf2 0x19e23d3c2cd0459 0x13cc1744135826a 0x13ce02f865a85d3))))) (q (q (q (q (w 0xe2c3efc87d1101 0x20a61c583f68fc3 0x20b63a3806f0df5 0x20be06f89e7136d) (w 0x16f62de88c30bc5 0xdb241bc21103fd 0xe0c276484f8092 0x1bee16686fa8707)) (q (w 0x1bea428c2b10481 0xa1a37dc74700de 0x58427042879086 0xde408a415f82be) (w 0x210e3d482f0822b 0x214e04a809709dd 0x101c42ec8671271 0xb3c476485f89f6))) (q (q (w 0x1acc215874e90c3 0x22362d483fc90cf 0x2834356842d0e75 0xdf246bc2cf11a3) (w 0x514420437d878e 0xec214868b0e2a 0xece09983b29083 0x1e263c484a10f7d)) (q (w 0x17f42fc81330119 0x17e618082f0811b 0x17e420183b30861 0x204c08888f70d62) (w 0x208c21586b50422 0xb34401811106fa 0x123a1d9c2cf0076 0xbc42508925011a)))) (q (q (q (w 0xca419888230902 0x4441d9836d0602 0x219c0dd837d1026 0xc8416782cd1006) (w 0x444268803b0856 0x2182046c2c7059e 0x25dc29487e50232 0xf14440840b0686)) (q (w 0x1c1c58885117a 0xbc21a1c08d01a2 0xf1418489f906d6 0x2012184c08d01a2) (w 0x23b40aa82cd0c3e 0x25141a9843107fa 0x101c184888105de 0x10fc1a1808d06fa))) (q (q (w 0x1ac4216873e8613 0xdae09e866e8687 0xece35a842d0e85 0xc2616782c70611) (w 0xc341c5844308c1 0x2341848197122e 0x21e419a80448613 0xc243f084411102)) (q (w 0x11616682c7011a 0x5dc13f82c704a9 0x7420d7c483035e 0xb34266849b0156) (w 0x6bc12582c70157 0xe041e28881066a 0x65c48b830d08be 0x34418487e1008a))))))) (q (q (q (q (q (q (w 0xdf40048007011a 0x1ac2046c271008b 0x1cfa0d7c759084e 0x249a0e8c759084a) (w 0x1d0a12ac2eb095e 0x194a184c75d084a 0x2094468437d884a 0x1160468045059e)) (q (w 0xec215853b0b55 0x10fc20d8045058e 0x20c2688083059e 0xe2c13e84ee811b) (w 0x59c20288068807 0x106c022840310ea 0xc42201c38b09de 0x114277840304fa))) (q (q (w 0x1f7c21f427d8716 0x236046838b04fa 0x9f62d584270da1 0x100e3ae84270d69) (w 0x1a82202c5110ddd 0xe0a288c6ef084e 0x230c28843838a02 0x1f5c2188133059a)) (q (w 0x100c1e283c7101a 0xb3c0468271035e 0x1f2c21585aa811b 0x1d3421586b084e3) (w 0x1d4421586b48d43 0x204c23287888da3 0x200c10887cd0a5e 0x4444c582cd1112)))) (q (q (q (w 0x1b4435087cd011a 0xb342de87928da3 0x4c0648665027a 0x54c16240c9808a) (w 0xb1c14485270fa6 0x234064827f109a 0x5cc0b185ab0da2 0x101c06e817102ce)) (q (w 0x32636883c7008a 0x275c188833110e9 0x101c06480cd071a 0x21d2064c6d1008a) (w 0x112206ec3c5070a 0xb3428889450942 0x100c0d7808d101a 0x374218813305de))) (q (q (w 0x234406683c50fae 0x32413e83c70da2 0x1aca046c6d1008a 0x253a064c75b084e) (w 0x101c1dd888112ee 0xb34461880481bb 0x101c40884310266 0x23429d83b30686)) (q (w 0x236046853b0daa 0x1d120b1c33707ed 0x10b43a04171885a 0x5c435b41738d66) (w 0x10c409988c282e3 0xb342888403035e 0xf143eb808d101a 0x109c35b408d8da2))))) (q (q (q (q (w 0xf1c046427d8ebe 0x2134459408d8da2 0x101c4a7817903e2 0x9fc4ea84b884ff) (w 0x9fe4c58407129e 0x1a0a083c1070ae5 0x232144c2ef06a6 0xc4c1b7408d859e)) (q (w 0x210a189c0450623 0xcde1e383bf078a 0x20c189808d811a 0x224c1fe4083811a) (w 0xad4306408d8676 0xfec33f849101be 0x106c1c886f30866 0x20c02088670376))) (q (q (w 0x1063e689d70652 0xc84046827104fe 0xb3401d88030856 0x1f3408882c7008a) (w 0x4443e6897506c6 0x45c247427f8106 0x219c0dd894f0942 0xc841948a710082)) (q (w 0x200c138842b13ae 0x204c166808d0076 0x4443e682c7008a 0x10613f84310266) (w 0x11647e89a11111 0x9fc04181110082 0x10616787cd080e 0x45e02087f70105)))) (q (q (q (w 0xe2c1dc84430f5d 0xc4e317852284ff 0x10c4099832192ee 0x10440888810677) (w 0xf14041827f022e 0xe2c4c940838082 0xf14440808310fa 0x2312041c041077e)) (q (w 0x223c041416382c6 0x1041e382cf0082 0x16ec0db816c8107 0x194a1b1c7270e82) (w 0xd8a1c2c42506e6 0x574212883909ea 0x144c0ff8a2113a2 0x1454236846f0aa6))) (q (q (w 0x1bba1b1c3090a5e 0x193a1ddc6eb084a 0x20c46b437d86fa 0x10943474083822e) (w 0xf1c37844258d16 0x10404184279102 0x20c1c583208107 0x10c440881331102)) (q (w 0xb3c4688041078e 0xb3c468888f022e 0x1a92020c041022e 0x442041c7170856) (w 0x9fc4bb4117884e 0xf141df8117128a 0x264c08883c71102 0x4441e383c5077e)))))) (q (q (q (q (q (w 0xc5c22582e884ff 0x122c25f8a0506c2 0x251451684a106ea 0x114c179802101ba) (w 0x17d4319881f11fe 0x21c431086270bda 0x10d408b83b308ca 0xea40b8852f02e6)) (q (w 0x20444408347077e 0x9fc1a18111078e 0xf1c1df83c51326 0xcc444040218222) (w 0x45e01084d701bb 0x104351842b0e05 0x5ce1ce843882e3 0x9fe0108a711309))) (q (q (w 0x1adc40c84f1104d 0x464215835b1166 0x10447680270106 0xe942fc42e982e2) (w 0x1a8417482a11166 0x9fc21888bf1046 0xfec01081171316 0x1684157885884ff)) (q (w 0x9d427885950a4e 0xd6c35b823b0756 0x215401380830856 0xfec06f827f04e2) (w 0x204c45f81710082 0x45c4c58889011a 0x22fc44481730042 0x8601081171316)))) (q (q (q (w 0x2202041c3331101 0x20c3e7408d895a 0x20e041836c822f 0x18842f687bb11fd) (w 0x10d419b840310e2 0x9f43e687f7035e 0x8440680c911a2 0x32601087cd078e)) (q (w 0xf1c1df83c51325 0x8601087cd0192 0x442064c1331065 0xd6c13a41738872) (w 0xaa42fe80270b3a 0x10cc276848b045e 0x22fc0b989cf074a 0xfec1fb83290662))) (q (q (w 0x5c408880210082 0x204419d88c482e3 0xfdc06e80210716 0x5c206ec0210716) (w 0x5cc06483870942 0x22fc40984310042 0x219c0888a670662 0x153453940c981ba)) (q (w 0x3740888a670662 0x1162064c0210192 0xf1c0bd40dd86b6 0x1f8401040c98192) (w 0x860648a690192 0x326010836d11a1 0x220406483530625 0xf1c40684310266))))) (q (q (q (w 0x101c010c0210f9a 0x4461e287d68193 0x8606480210f9a 0x4bc2e340c9825e) (w 0x10c44408021129e 0xe2c06489e682e3 0x20ca064c43102e2 0x10c40998171896a)) (q (w 0x5ee424871482e7 0x5f41b182d10775 0x874221834708ba 0x21c40e885ad0f36) (w 0x16c43c7851508c6 0x22040b983090f2e 0x14bc0a7837d0266 0x8421880c901b6))) (w 0x35f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600871),(7,1099010266178748593),(8,8966099522201434030248),(9,1116972981198831736),(16,1294431),(18,128106460790951),(19,117660227911766),(20,381132867843024945114088009244409315016711),(21,2028404386284037923462673126735878),(29,14362820694),(32,1499231),(34,136905372786895),(37,3166841946425577600608726120151796729356886022),(38,703177750965524787600633831443),(40,14630510679),(41,136905506914492),(44,12617752693),(56,963883575726694431),(58,14765203601),(63,132506654736553),(65,15772344527),(70,132507057873111),(78,1117025764334076084),(79,1878064824006230066),(80,112443752355270242096021554),(85,72846488553441174274629770),(90,16711409821),(100,9150575972888912396383),(103,133604085973038),(105,16174678176),(106,963870386017198219),(107,1540294300586926150),(108,2039841),(109,1117012568180719711),(110,7896026205551489114135),(115,136905372827849),(119,117570471193471488694116358),(123,122407096840672632358789126),(124,1058470171474780360),(125,1825612478804273427332050008104978),(129,10884029392041627942946),(131,990912328437588107),(135,981886983952629915),(136,1810647),(138,111829881547431942942285874),(139,129208120172751),(143,13208954253485764526118),(145,856757874586225719177164103711),(149,1630416871810228266),(154,8855148809893817745441),(160,12765628834750780792858),(168,1396146124410445865),(175,203417369329699),(177,8634067138824709456011),(178,8670987639219748421766),(179,98416089710726),(180,124804368777350),(182,14905419600110310195234),(183,981897980679020598),(184,132504909455392),(185,132505916776569),(189,4178636926806980815400999479123994),(192,1540282755446235158),(196,2089335797133173826439968242941962),(197,10847144907794660253702),(199,9187559541273404022956),(204,8523413684433464967302),(205,1049465169229701254),(206,4036587345214876296287292840751223722029154338),(210,574474002033247264505651789969),(212,16616688732437931716369072554770653190),(213,117570471175457090184601610),(215,614091408131702438040453054559),(218,14698127505),(220,1094503917570941109),(224,10994520702001000833034),(225,10994736874783114616842),(226,10994736881380184383498),(227,1094503917571178700),(229,38689869460746878073749542),(233,1053937981860438154),(234,1053944578930204810),(242,16711901344),(244,132505379897520),(246,33853944681719847509622818),(249,130302598029450),(265,1058472916629209118),(268,1441222252254461969),(271,2271877479334687806636249575604240),(273,1810585),(278,11677712430),(280,1639371844329496620),(284,3209981194294905790490),(288,11289920813158069854226),(289,2312442300355490579888528234397714),(290,508958438966288416),(292,65894353330339971014918343),(293,8892398125847945208020),(295,1094477525801844870),(296,837769598330101906),(297,132506654941360),(298,16376488141),(299,16712032463),(304,14832853145),(305,1121529913650462902),(307,38689574254271261716135983),(309,247606446115881701997610811420),(320,16711393425),(321,1080950781652107311),(322,1049465171377447046),(323,576512432504307729),(324,8929291605748087439565),(328,7505387856700126030729720984199195),(329,16711917725),(337,129207784546474),(339,4243192539750297124886),(341,2040029),(348,702640709861367836),(353,103915124400186),(363,1121523314097201318),(381,16711418013),(384,13893181575),(386,136905372336297),(388,1080983771161690207),(391,86441664338046867269173273),(392,126458200187014),(394,14765433011),(397,13208332681419164295238),(399,2711851),(406,12175256455500821782538),(407,12175328513094859710474),(411,16175120599),(415,1062978719373934731),(422,1117005965338992671),(426,111611974123661),(428,503637843795665278203456558679590902759458),(429,711652309847171095),(430,927841589400092719),(434,1121529913650503862),(437,927825091356794911),(446,981897978128883728),(447,12470512451469814947858),(449,133605092925618),(450,8043428996612488831055),(480,16711868620),(485,1121523315976560841),(486,14430077081),(496,12322906976431257542726),(506,2039968),(514,981880385942798367),(517,14832853192),(518,121510733349021),(520,8560329705972183711912),(523,1080943082922958895),(525,1094498968963309715),(528,14832697501),(529,66526762106912),(530,981897978934190108),(539,1089957978893312047),(540,1117010369560830104),(541,10551929453568162258970),(543,15705358563),(544,16242229475),(545,16242262243),(554,1612402473032278054),(565,247607957051781782249547227154),(572,98967590625448),(573,9187573047676253159636),(574,129207381893308),(576,1117025214578606280),(579,94904624852840169098043423),(590,14698152093),(595,1085466478256726161),(596,1639371844329504812),(601,1044962122311319758),(613,316947410622438421332469669935),(616,15772377295),(623,1080977170870698031),(625,1085496718316085393),(626,14942159963120948469778),(627,927841588460568607),(633,1080943082922958879),(635,8855419025868774957083),(636,950361788171845811),(638,134703866249397),(639,14765252753),(642,13466420430076284846086),(645,1396179110363324438),(651,10551947485558790660121),(653,927843788423381039),(654,136905507012792),(655,98968060395688),(656,129757137445021),(664,28992077918),(665,133605428469948),(668,14351864145614343323654),(669,14698537099),(670,14499438098204019736582),(671,14647012050793696149510),(672,14315123789751604543522),(673,963869287847886934),(674,14942159955973048975366),(675,15089733908562725388294),(676,15089887040847405711394),(677,3449143),(678,1094506666551582924),(679,3514655),(680,3547451),(681,206716776947813),(682,16175161520),(683,193138595101796551330933850118),(684,3449113),(685,8043744286519219970071),(686,6863008500583537827867),(687,3416349),(688,9150639005139001606187),(691,14315123807345938333762),(692,990862294886629408),(693,14499591230488700059682),(694,544997683627417632),(695,132506654679185),(696,129757070459037),(698,3186987),(701,14647165200672710262850),(704,1540278906819895327),(705,111829881506892948957519927),(707,3481903),(708,3547439),(709,98967926169768),(710,128105185681579),(711,108203104088588605979025455),(713,3383607),(715,71032730817082911062605962),(717,8855491099955487432747),(718,3547447),(719,3383611),(720,3416379),(721,8892389113697733558444),(722,5801308944721869864786460504481814),(723,13208332681418425950255),(724,136903896195275),(730,3547457),(731,576512433041326102),(732,120960038035644),(735,1089970077414260850),(736,13208413748962376736809),(737,9150666051479267893455),(740,3514703),(741,1058470170803527819),(744,34760122461037210118594582),(746,3449175),(748,3514711),(750,8892371096001964261520),(751,2312358119223893354416854784008210),(752,3514715),(753,1080944184179867760),(754,576508585757302815),(755,1540294300586926102),(756,1117005966950203423),(757,9150666051479267508390),(759,3449191),(760,3481959),(762,3383659),(763,3416427),(765,3481963),(770,100949254004974105169363023),(773,134156593627341),(775,12618090917005437362255),(776,38687840102695747849551898),(777,3416435),(778,3449203),(783,113260302041135),(785,3088753),(786,70375052902432),(788,1035945575932559499),(789,1117005966950203439),(790,8634067138824910782668),(792,70376865202270),(794,27918336094),(795,28186771550),(796,28455207006),(797,133605831123122),(798,1085496717980852429),(803,1441218404366417937),(808,247605539200129040543652315146),(819,3210048751038095417370),(833,8929215044004330766538),(847,29922832695026112912244742),(861,4722789854223926640666),(862,579425459663930110101102878920),(865,130304208887976),(868,927840490828922958),(869,74962330125726604397609141),(870,136905506963634),(877,9003105606939157643476),(879,1441222253462421533),(881,163425616307353245215308726278),(882,129207381868717),(883,1099010266179010764),(888,1117025764669882573),(889,1094495670428213395),(890,47524769157510176551841460063268749344),(891,1117010368755138712),(893,1117005969567449119),(933,1117010369224900760),(960,599233709292125307270466224332),(961,196819561537571),(962,2629919),(963,11843233051280771596310),(965,576512433376854048),(966,10551947470165694996502),(967,3449209),(968,1540348726613663766),(970,4722911482203211169824),(971,1441214009541132305),(972,1094503917638443206),(973,3383599),(974,1693419988130340967),(975,27717009502),(976,8486484144393913065499),(977,70376865300574),(978,2040049),(979,12281692206),(980,1117025214175748296),(981,1855553423341944936),(982,1058466873409683663),(984,3547423),(985,11142297321521979711530),(986,175929444130848),(987,28723642462),(988,1080949679992578107),(989,1695815),(990,96722109052218387995254816),(992,3357699279667662995482),(993,2629947),(994,16175161576),(995,136905506832562),(996,132506923581642),(1000,9187559541275551695048),(1001,1310873),(1002,14832722120),(1003,1810632),(1004,120410416455834),(1005,119861130412127),(1006,66528238600224),(1009,1544797898066550806),(1010,1794208),(1011,2810143),(1012,28412966809682179250143254),(1013,2547999),(1014,120410617757896),(1015,1094504467595583658),(1016,3416411),(1017,27808651550416138681237526),(1018,136350046101534),(1019,15503909071),(1020,14430101705),(1021,136353804197974),(1022,9187528005075795230806),(1023,16174915760),(1024,1085494517078286505),(1027,990912328639307915),(1028,1035930179346415677),(1029,1089973374874959933),(1031,13208413754460270542886),(1034,136905372786893),(1035,8633787858466026315806),(1036,8929278060856559296542),(1037,16174620839),(1038,16174882992),(1039,3481969),(1040,129207784661197),(1041,15503843463),(1042,14430101639),(1044,1094495670428688586),(1045,1896072624640639046),(1046,1117005968963469343),(1047,7748533316649352421403),(1048,981897978665754648),(1049,132506989830176),(1050,2170465435547780508135207559380998),(1051,1360149213027319846),(1053,4722888963654916227154),(1054,132506923581610),(1055,15839494261),(1056,529900603356744320251303510033),(1057,1117025214175805640),(1058,188581009104928),(1059,134156593750236),(1061,13651108582383788974135),(1063,13892935819),(1064,92487031332919954129707026),(1065,133605830647955),(1066,990912328639144083),(1067,15839494325),(1068,11585073225236054728730),(1069,32644945066126123295170586),(1070,1098999267841179804),(1071,9187573043825814700188),(1073,132506990731465),(1074,16174129257),(1076,1058466323049865370),(1077,136903493386397),(1078,131953073455153),(1079,131951059410991),(1080,1693419987928932447),(1081,15503843529),(1083,14430134479),(1084,129207314784410),(1085,1802273),(1087,118211393175753),(1088,1761484),(1089,851282596235452572),(1090,968389382498336903),(1091,14765252765),(1092,2040012),(1093,1693529397925978144),(1094,1121517268192845978),(1096,120960977641674),(1098,1914089222441615402),(1099,1695945),(1100,15839494205),(1101,1933525),(1102,963883579619401744),(1103,963883581632667694),(1104,1080981572138434655),(1105,4722848418613416312911),(1106,7600896314770914394139),(1107,8855274911783164182555),(1108,34760602292582301121044559),(1109,810742502202261534),(1110,117661570228358),(1111,129207314800838),(1112,120410617389210),(1114,118211594494102),(1115,819734300642893855),(1116,120410617782426),(1117,10551929440923711389721),(1119,1671321),(1120,136905372696781),(1122,8634067138824709456076),(1123,1094503917571063974),(1124,4722789853673432547357),(1125,86441664356061815668711446),(1126,1040449725517127830),(1127,1695819),(1129,129207784562893),(1130,134156727762995),(1135,1085494518957400233),(1136,990912328638931103),(1137,38689094625413994817773590),(1138,134155184070813),(1139,4722789838828884672534),(1141,1414162721943052317),(1142,837756402579759239),(1143,4722789854223926706202),(1144,4722789853673566847002),(1145,16174669997),(1146,132506721837201),(1147,14698537165),(1148,4722789869067065245721),(1149,16712048875),(1150,136905372827879),(1151,13208413754460270772294),(1153,13208386729564038815782),(1154,8707921672960638042284),(1155,1040455772629491847),(1156,15772278923),(1157,136905507045596),(1158,15772278989),(1160,9150575970139932000415),(1161,129206845038792),(1162,1396163716932059167),(1165,1094503917638443174),(1166,8707921672962785788108),(1169,16309387477),(1170,1745056),(1171,16376496328),(1172,1121526064285843656),(1173,851278747542053002),(1174,132506923532469),(1175,262474119589653374185372729350),(1176,282281160218219458583758716934),(1177,14765236369),(1178,13758603409),(1179,8892389113699881304268),(1181,1116991675178483832),(1182,13355924648408021327914),(1183,127000640020519),(1184,226507985649696),(1185,124806650757288),(1186,1117025764334338260),(1188,1062978719844114637),(1189,87971601760283),(1191,136355684122844),(1192,1085494518957662409),(1193,132506990485703),(1194,1094504467595583690),(1195,133605831139541),(1196,133605830860978),(1197,133605830877365),(1198,8892398117600668303566),(1199,127558852821063),(1200,222108463186019),(1201,1085496717980950733),(1202,134706349539549),(1203,127008761258150),(1204,73450951463264434129682638),(1205,16175161545),(1206,133605830910133),(1208,1090000317138518221),(1209,133606435250377),(1210,127008425861327),(1211,130306826453197),(1212,213862662848611),(1213,134156593365165),(1215,120960977158219),(1216,9187573055922724569288),(1220,13893156939),(1221,1089991520709894349),(1222,1058462474557808840),(1223,8670987639222433071242),(1225,1117025764267163848),(1226,127007486197961),(1227,11437508310083813433366),(1228,15638061257),(1229,127006881923177),(1231,118211661652170),(1233,15839363272),(1234,16175161548),(1235,86441553801713007995387935),(1236,127007486197895),(1237,1040455772629557383),(1240,8486430115490425069607),(1241,132504910102716),(1242,720663362091008147),(1243,981870484633411611),(1245,74962367014719950362837190),(1246,75264524642109965081100456),(1247,16711901391),(1248,1080963969751326737),(1250,14315123789751940145186),(1251,1441222253462593568),(1252,14905419600110645796898),(1253,1044962120431968431),(1254,108863865602102),(1255,16309305557),(1257,133606435250389),(1259,120960977551507),(1260,134155184021661),(1261,10537345169),(1263,129207784399021),(1264,16174784685),(1265,1040448076048335047),(1266,96218676338727),(1267,120410617741466),(1268,129207784300717),(1269,963853886832238615),(1270,711654509138894875),(1271,98416425255046),(1272,8966135548799832473746),(1273,1094498968963571890),(1274,73450582456316567458594962),(1275,3367548648892260790728930442054176270729756678),(1277,1441214009541074961),(1278,127007083511974),(1279,986406529988247702),(1280,1040455773166624934),(1281,69823804979453883109982342),(1283,1878064824006098994),(1284,4722789847626051567654),(1285,1396179110363324454),(1288,6862891406993494630427),(1290,1085496718316142761),(1292,28715198197040638696038417),(1293,119857505583128),(1294,73450730012249808406995078),(1295,13892845721),(1297,136905507045564),(1298,8486321992267675230262),(1300,7896044219949998620695),(1301,963870386016215063),(1303,15839330492),(1305,7490215850328657715346),(1306,136905036882101),(1308,16712081628),(1310,13355929156955920621615),(1311,8633787874405991702571),(1313,1121523315976298665),(1314,9150620988537844391975),(1315,1094495120403939478),(1316,1396163716931960863),(1318,11806492730052850343968),(1319,1441222253529522201),(1320,777516413555760094553181634604),(1321,16644964481),(1322,1035914785915191329),(1324,10847144907794660253719),(1327,963874236656844886),(1328,1914089222441812010),(1329,1058466873409659027),(1334,132506990534857),(1335,1085496716705767594),(1337,14228775116),(1339,117653515804703),(1341,8966135553199758000274),(1347,14765236377),(1348,1286297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c2b389790915 0x401441d18736 0x3ac498848a8003 0x134000804b07c6) (w 0x1b1c39d874103a2 0xabc26183850e4e 0x13c449385270942 0x144c2a9846f08da)) (q (w 0x156440f88710a2a 0x16cc2fa855f0f1e 0x1e5c2d685af0b62 0x134c0b98309043a) (w 0xdf44408347035e 0x5bc06d84251062 0x4cc0a5814f0192 0x84020852f0862))) (q (q (w 0x51431f40018792 0x12e04688328053 0x8409788791101 0x952026c0010862) (w 0x16c43c7851309e2 0xdf4025830913f6 0x14bc2188133029e 0x20c444080010042)) (q (w 0x1f5c02680db0792 0xbbc1c388c48003 0x102c48880208097 0x2102026c0010fb6) (w 0xfec06f810911aa 0x53c1c383a5113a 0x84218804d0296 0x23600087db0816)))) (q (q (q (w 0x102c02682ef0c59 0x1a2a026c0010fb6 0x10a43a2870102f6 0xfec06f8109004e) (w 0x10c41ce81330296 0xbc43ed80210082 0x102c046804d12e2 0x1902000c0010fb6)) (q (w 0x82026c143028e 0xd4c4cf408d85a2 0x10fc440892709d2 0xb2c2b040c98fee) (w 0x13c42898a4503fe 0x16c43cd878f0192 0x33c43682df0b5a 0x53c3fb8337011a))) (q (q (w 0x14bc3eb84310266 0x23600080210082 0x22041b68353129d 0x23604680010fae) (w 0x19e2014c0290cc1 0x2064c65b028e 0x9a000c08d0106 0x4028808d8596)) (q (w 0x232067c0210082 0x14401080db8082 0xe7447080ce81d7 0x84218814d07b6) (w 0x6067840b0002 0x33e21f882302d1 0x1fe400083c50fb5 0x8402880db0002))))) (q (q (q (q (w 0x5be1e2800081b7 0x5ce34684290d15 0x28640be845f1361 0x10a410787010cde) (w 0xb2c1688027113e 0x53c44e8323063a 0x40108041029a 0x7ac02a416f82de)) (q (w 0x1d1202ac07b0102 0x1f920bdc7530852 0x206dc0db02de 0x1c02000c0db112e) (w 0x36e02087030852 0x5be33784290ce1 0x10402883c70119 0x1472028c0010042))) (q (q (w 0x207c13484c108c6 0x87408485b310be 0xabc45083fd05b6 0x222425084b506a6) (w 0x242c02987db113a 0x4cc297842f078e 0x4010814f0296 0x217c13286cc811b)) (q (w 0x22344eb8109019e 0x3ac26881070b52 0x23421783c700a6 0x236010814b0002) (w 0x10a405b85d10e29 0xb2c06d8041004e 0xf1c0b9816f02f6 0x840a6814b0002)))) (q (q (q (w 0x68c1824021811a 0x1064de847108ba 0xf1c01085a90d05 0x234000842f07a2) (w 0x14400081e500a2 0x8616587208003 0xa2028c2e7125d 0x50c3434029809a)) (q (w 0x4312404d8cd6 0x4fc09c8640811b 0x407a83e8819f 0x1ab409c868e81b7) (w 0x41e09e866081d7 0x452780b10f0d 0x403787a68213 0x5ce037822c82df))) (q (q (w 0x1d1a083c139020d 0x14d43b0417b8a6a 0x5ce00081728347 0x94a0d7c0010f3d) (w 0x84416c41d1844e 0x7ae4f6829683cb 0x19fa134c0010f15 0x41e08386630286)) (q (w 0x1c320c6c18d05ad 0x1fd2138c76f030e 0x4211427d80de 0x19fc0a2864284ff) (w 0xaa62558a2e8543 0x9da067c0cf0541 0x16d42ce82df13ca 0x4b6000812c8543)))))) (q (q (q (q (q (w 0xfaa16bc001075d 0x41f342e98002 0xc2600083b4860b 0xec2189c001076d) (w 0x41f643178002 0xcee00083668643 0x16da1a1c0011195 0x447c43478002)) (q (w 0xd8e00087a286c3 0x18da1b3c0010a61 0x431a437d8002 0xe6e00087b6870b) (w 0x23c21d5c0010c71 0x447343af8002 0x8b6000822c8763 0x20ea0e5c0010395))) (q (q (w 0x446443b38002 0xc3e000830e876b 0x99a1dbc00111dd 0x450442678002) (w 0xf7e00086ba8777 0x15b20c0c0010301 0x412243e38002 0xf9e00086f4848b)) (q (w 0x18c21f4c0010b49 0x43c843eb8002 0xa1e000828687db 0x238a201c0010fd1) (w 0x42b444238002 0x1096166822c8003 0xc22201c0b30805 0x37435144278bb2)))) (q (q (q (w 0xb2c0ac40dd9456 0x10ae168822c8853 0x2842216c7e70625 0x8b2224c12d0f1a) (w 0xb24116445380ba 0x1176526842488b3 0x1dea236c05d0849 0x12e61048211099e)) (q (w 0x10c225fc38d1199 0x4cc3e944d7883a 0x1a6409984d68a23 0x1446288867b0286) (w 0xeba017c325005d 0x14d4000451d8376 0xf443bf85110003 0x21cc3eb452f8746))) (q (q (w 0x154e1bc83208a63 0x12a22acc2d102b1 0xd441a045058a0a 0x1f402181f28abf) (w 0x89c03e404386da 0xf143fb884280fb 0x159e1e38a53077e 0x1dfa2b4c5350e49)) (q (w 0xb24229456d8a6a 0x165629b877a8ae7 0x294a2d2c0e71225 0x14d43bc45ab87aa) (w 0x16ce29a893a8b5f 0x22fc08c812f02b1 0x279c1d285270862 0x225c20582f1073a))))) (q (q (q (q (w 0x4a08cc36d0662 0x14d433e412f8a6a 0x16ee41f84da8b6f 0x6f4056801f0a09) (w 0x35c182834f036e 0x178424584910bce 0x185c30c85fb0bb2 0xf4452940ad86f2)) (q (w 0x225c19989a505e2 0x1ea435e41b786da 0x225c2b38a53036e 0x23020dec36d0232) (w 0x222444b83338faa 0x16ea1a7c36d037a 0x1ccc36c822d015a 0x1492056c3790eea))) (q (q (w 0x136c39084f1057e 0x174c3d886130f1a 0x56405985e70bb6 0x10d405682d10d6a) (w 0x19e43ba859506f2 0xd3c3a8875d0ede 0xfd41a981331216 0x159c3ea81b71112)) (q (w 0xdb41948119112e 0x2b60de83d90a6e 0x1fd40a585350d35 0x10a20dec0ed01ea) (w 0x10a6293834f857e 0x15a41bc81bd0f81 0x8b2282c4290076 0x6f412882cd10b6)))) (q (q (q (w 0x248c25085af0ad2 0xabc1ce84ed062a 0xbcc282856d0a4e 0xd14006892506de) (w 0x6dc08c81a305de 0x159c1b6832907a6 0xa741d283a307a2 0x14142b684ed0a4e)) (q (w 0x68c1b7892505e6 0xe8c1ce83d107a6 0xca408c8567074a 0x1774529425186da) (w 0x88442b85b28a0b 0x133426484750a0a 0xf6c45f87d506a6 0xdb444b856714a6))) (q (q (w 0x1c82110c251015a 0x14dc34b42518a6e 0xde407687c08a0b 0x16f629b875c8b77) (w 0x221c2e3c5370d69 0x16ec3e0850501ea 0xd3c01d825106f2 0x165428c845b05e6)) (q (w 0x242c29185290886 0x222440a83530b7a 0xf643ea8431036e 0xdb419480ad0442) (w 0x2b62b388970232 0x16f208cc5370cf1 0x6de06f80e30fb2 0x100a110c5370ea1))))))) (q (q (q (q (q (q (w 0x4640db82210f76 0x222440a85050b8e 0x5540a78133078e 0xd3e056843102ae) (w 0xbac17787f707b5 0x16ee43189a28acf 0xca442d807d0459 0x128429d83f703e6)) (q (w 0xbcc20185b680fb 0xec2b4882f06de 0xe941ce85270576 0x12dc2d98a7305da) (w 0x15bc2b388810b76 0x4cc1a78a530fea 0x10c40ab8155029e 0x5dc01741f3815a))) (q (q (w 0x15a416288ed00fa 0x2b40ab8155029e 0xabc2d7889b096e 0x279c06f83a50a4e) (w 0xcdc1b68629068a 0xbbc4d281f30862 0xbe529839d05da 0x16cc016822b0085)) (q (w 0xbc42a82bb025e 0x269429384b7068a 0xe941ce889b0c52 0x2b40aa82ed05de) (w 0x10c4529833706da 0x294c19b843903e6 0x7cc056843102ae 0x242c1bc8594805b)))) (q (q (q (w 0xdb447b83530b7a 0x22ec2b285d5062e 0x55428281b70266 0x2cc1ea83d105e2) (w 0x53c2e381570232 0x28e41e38221015a 0x1f5a016c431005a 0xb6016802f912e)) (q (w 0x5ea021c8890b5d 0x15b203ec02d1112 0x22243b940ad8f4a 0x6f414b412f8a6a) (w 0x17f414e85510ad2 0x24944e784330916 0xb446281a30656 0x248c250804300fa))) (q (q (w 0x8bc1d18527055e 0xbbc4d283a509da 0x1c420bbc39d07a2 0x6de29a867d016e) (w 0x11d4267822b0851 0xaec45485b3025e 0x253c29384a1096e 0x1fc419081bd0ad2)) (q (w 0x24941e983a50ba6 0xde4021807d0656 0xefc3fd8177015a 0xe744d288c50346) (w 0xf4401683a305de 0x15a40de885a83e7 0x149c25082af058e 0xcac49283a5129e))))) (q (q (q (q (w 0x11840c9822d0086 0x6dc22180d705e6 0x183c09783d30bce 0xefc3fd807d03e6) (w 0x23140d18177015a 0xb41d1839d134a 0x9f203ec2ef07a2 0xc8c259417789fe)) (q (w 0x1e020dbc2f11102 0x100418241bd880e 0x174c25087f1129e 0xcac30788a906f2) (w 0x4bc3fd81bd0346 0x16bc016817b1102 0x6f620c86f0825f 0x26940978443036d))) (q (q (w 0x2b403e802d037a 0x2302097c889015b 0x2b6056812f0832 0x1e9403e844d1085) (w 0x14d43b9412f8646 0x11d44f085b283e7 0x215c3d2812f03e6 0x18aa097c4c90a52)) (q (w 0x1e94016817b02ee 0x15620bbc535045a 0x16cc28185270582 0x5dc47a881d044a) (w 0x12d445f82f10646 0x1e9403e812f096e 0x15a2097c431015a 0x1bc0dd87f50596)))) (q (q (q (w 0x8b42fe858903fe 0x8240be82030916 0x207422f84a10866 0xc8c03e85bb036e) (w 0x101c0d1832b063a 0x1f5c4b584190086 0xb43d2817b025e 0x10fc4b286da8087)) (q (w 0x4444b583230086 0x2b409787d7080e 0x1e34128404380fa 0x171c3d880dd0592) (w 0xb4409985fd059a 0x128421983f50916 0xf641e3890b08f6 0x294c1e882f10832))) (q (q (w 0x1f61ee80430b56 0x1e3428282c30a4d 0x4641e382210a2e 0xf44178841907b2) (w 0x2b602185ab14a6 0x2b4097c2d10b8d 0x146421880430266 0xf1c0168a430966)) (q (w 0x294c1e882f10832 0x1dba056c0430b56 0x22437141778a6e 0x124414881db0032) (w 0x22a422b8033054e 0x1ccc3b7843505ea 0x184c2eb85fb0be2 0xc5c2e987f10642)))))) (q (q (q (q (q (w 0x2b429b832b06f2 0x7d418b85db0f62 0x16541bc84850886 0xf1c110832b00fa) (w 0x4ba03ec04314a6 0xf1c110807d0166 0x10c52983d90232 0x22627f841680fb)) (q (w 0x106429b806f0b8e 0x16ac52983d105e2 0x1f603e822d0086 0x16ac17884190111) (w 0x10ac0218a5307a2 0x1f9c09640898a6e 0xff41ba80df062e 0x5da056c35312ee))) (q (q (w 0x136c21a812f88b6 0x242e988ad0c26 0xb41ba8395062e 0x121448584430b2a) (w 0x2b4291851909e2 0xf6408c80b3027a 0xf1c11080890b8e 0xbc420c807d0b7a)) (q (w 0x10c52985ab07a2 0xbcc17a812e82ef 0x5dc45c80df0806 0x242c29184430a32) (w 0x171c059813d015a 0x4641e382210112 0xf44178841907b2 0x16f424285ab14a6)))) (q (q (q (w 0x1d0a03ec04300fa 0xf9a016c02d0a6e 0x196c3d882c9126a 0x1bc02f85db045a) (w 0x484059813d0bce 0x13fc20b822c8113 0x16f404485c705a2 0x12bc485859512e2)) (q (w 0xf1c11085370eea 0xbc420c83d90232 0x1f42d58a5307a2 0x1482016c043005a) (w 0x6bc4a04043896e 0x2261bc831280fb 0xa1a056c1af0b59 0x4f40844119828e))) (q (q (w 0x4be05983168213 0x70a0bbc21d0985 0xf41a4832f063e 0xa5c06d832103b2) (w 0x18642a885e10536 0x36e07a84e10c36 0xc4a0bdc13d1175 0x4e434541a38bb2)) (q (w 0x70e5038384836f 0x29dc01d82cb0d55 0x7ce44a83aa83b7 0x1162110c02d0735) (w 0xb24013425180de 0xa462fd83aa84fb 0x1f4a14dc1fb04ed 0x76c03e429d829a))))) (q (q (q (q (w 0x844161c02d054f 0x84403e42ed8dda 0xdbc19889e2860b 0x88c03a431f86da) (w 0xc8e29b83048447 0xbb2121c25b0485 0x63a176c0270592 0x13c43ce417982f2)) (q (w 0x94e12987d6831f 0xe6a197c1af0f55 0x11d43e243378b92 0x149415d82bd0a86) (w 0x118c3ca43498956 0x13243aa834f8412 0x13c447e8395899a 0x11040ed802d0692))) (q (q (w 0x1d4422184ab004e 0xd3c264434985da 0x141c1ca434f899a 0x13c401681db0a86) (w 0xbb43a884ab0a4a 0xe5601385430576 0x133c153c209054d 0xb0c10484ce87cf)) (q (w 0x7240d683948587 0x9c41e85550f8a 0x7261a482ed0ea2 0x122a1a4c20900f9) (w 0x100419588a309aa 0x142436585270e92 0x150c178832f0576 0x1ff403f84730eaa)))) (q (q (q (w 0x12d425b858f0e9a 0x133c26684630942 0x1d443818027054e 0x17c43a7875305da) (w 0x1ce40e483ab0bf6 0x1d420e4c27d0dda 0x1492153c2ed07ce 0x76c1a784f114be)) (q (w 0x14241298526865f 0xe5625b85430576 0xe52201c2cb01b9 0x11d4013832f098e) (w 0x1d4415384710eaa 0x12d4197439585da 0x11c43aa839505e2 0x1d44013847508e6))) (q (q (w 0x1152197c2a705da 0x118c0e483ab0be2 0x1d343818187054e 0xb413e86ed065e) (w 0x7ce19581f28393 0x1d5413ec1db069d 0x12dc4bd8a2309e2 0x7241768751057a)) (q (w 0xf9a153c027005a 0x9f425a82f108fe 0x13ec28085430eaa 0xbb43a884f10a06) (w 0x9f6153802d0392 0xe7c1f880970725 0x1241b68070812f 0x13b404b82ad03a6)))))))) (q (q (q (q (q (q (q (w 0xb2437682cb0d56 0x12ac0e48527054e 0x1d44013827d0a4a 0xb0c3a8407185da) (w 0x149c3eb847f05da 0x150c176875104fa 0x7240138071048e 0xb40464027854e)) (q (w 0x76c01382af00e3 0x25e1178272804f 0x1ef20e4c32b0641 0xcdc30241d3805a) (w 0x16b4310888a848f 0xa9e016826884fb 0xe6a15ec145056a 0x1dba161c2f5084e))) (q (q (w 0x28cc1fd42ed886a 0x4e436f432f87ee 0xe4e0168384869f 0x10c2148c2910921) (w 0xb403e402f805e 0x1c6407581d2872b 0x1d7407a872083a7 0xf9e11d83ae873f)) (q (w 0x2dc1f8c7e30611 0xb9c245873087ef 0xb41f5441785c6 0x1dfc21cc4650853) (w 0x11543fb877088ab 0x2c4211875e88ab 0xf3c1e0867b0662 0xb4288845506da)))) (q (q (q (w 0xb2439182cd0e1e 0x75222ac2d10d6e 0x81c42781e7092a 0x1334183819b03cf) (w 0x20941b6836f099e 0xb2422a877b044e 0xb41dd419b859a 0x115629782f0840f)) (q (w 0x123c25083490999 0x18f422a445b8376 0xe4c2fb845b0eee 0xdb41948511005a) (w 0x8b4391844105fa 0x11560cd836f060e 0x1e74178886b0efd 0x149c29484f106a6))) (q (q (w 0x1e3c157880b0842 0x1dec016837d048a 0x14441b682fd08aa 0xc1c3b8819b045a) (w 0xdd4458445586de 0x3843af83130d32 0x10ec4d380c101be 0xb34168870f0d6e)) (q (w 0xc4e1b782f30a22 0x1b7a22dc4ad0b49 0x118c25c40ad815a 0x8b4288827f07d6) (w 0x1a621f5c02d05a2 0x14441fa814b015a 0x1dfc01682cb0e46 0x144403e40ad87d6))))) (q (q (q (q (w 0x78c24c414b805a 0xc4c3a941e38a52 0xac48a419b8336 0x1da439a806500d6) (w 0xc4e38780ad0d6e 0xa3c2a081ab068d 0x1cd407982db0562 0x1adc28886dd0ed2)) (q (w 0xb40d785ad015a 0xfae158816c81e7 0x1940158545052e 0x15441d880b9017e) (w 0x3cc230c02d06ce 0x1ec42ec819b0e8a 0x1da439a83670736 0x2b435b85110dba))) (q (q (w 0x1974166870f005a 0x84410e82170df2 0x3ce391814b0436 0xdb41b7802503cd) (w 0xb3411384cf099a 0x2ec15885de804b 0x6ec21183df075e 0x26920cdc0f5005a)) (q (w 0x66c3bb81e7921a 0x1b7439a84550ea6 0x9411682d304da 0x1adc39180f30ef6) (w 0x215a0cdc511015a 0xed42df8699081a 0x254c104822b0452 0xca424784a1099a)))) (q (q (q (w 0xe142fb836d06de 0x1d7c26887770376 0x1444012822d0336 0x3cc3bd802d0e46) (w 0xa5c15885408337 0xac1a381290356 0x8a601683670aa2 0x8a410a82b304d1)) (q (w 0xb40d785ad0432 0x1da439a805700b6 0x2b435b85110dba 0x1adc22982cd0e1e) (w 0x66c32e8723015a 0x856255889a8337 0xbc41a888fd1289 0x1104255849b042a))) (q (q (w 0x11cc4e54215907a 0x85425589530aaa 0x155210ac83d0882 0x5cc3bd82150402) (w 0x8063a280ad0d6e 0x3d43af83811189 0x1cd418984610ea6 0x1adc28886dd0ed2)) (q (w 0xd9c2ce8745015a 0x856177870f005a 0x123c06f897f0ebd 0x75c0ef829903e6) (w 0x17dc1b3855103ba 0x8243ff41d7870a 0x19ea0f9c511072a 0x2c43a9877f079e)))))) (q (q (q (q (q (w 0x6843c689a70a2a 0x75c46282150ebe 0x18843bb83a3073a 0xb41b387b1035e) (w 0x1adc3a2870f072a 0xb6a0ebc511015a 0xb40cf8273051a 0x7cc0eb81e8842b)) (q (w 0x1be416683950412 0x66c3a2820100de 0x1adc28880f30ef6 0x10da079c723015a) (w 0x108a056c22d015a 0xf5c4c9419b8162 0xbd404441d787a6 0x7ce21382208113))) (q (q (w 0x1ac440c809f0725 0xbcc184409f8d6e 0x8ae05b83088403 0x1aa2184c4530cbd) (w 0xe1c276431386d6 0x1ed4116436b8a02 0x13ec2744381859a 0xe76177854c870f)) (q (w 0x29321d1c40f0de1 0x107444343b58a6e 0xa261ab8288879f 0x287a0b1c80702c5) (w 0x14d410c43d382ae 0x75e1ec81d68433 0xb72213c53708b9 0xd5c51142dd805a)))) (q (q (q (w 0x163426443578a4e 0x10de15184ad099a 0x115633980b10e09 0x1aa439d80f50e29) (w 0x72607a81c888bb 0x242a21bc437126d 0x19ba0f8c05303e2 0x1cec38087150336)) (q (w 0x874321419b8d52 0x31c04d44618d6a 0x11c628189d8818f 0x127a23dc2f505ad) (w 0x1ac223fc4970d86 0x19d224ac7090182 0x11ec18b8709016e 0x125e1ba831688f7))) (q (q (w 0x7ae33f82b503d5 0xb0a24cc2bf020d 0x220224dc6ab01ba 0x1184134449f926a) (w 0x131e1e380268973 0x120226ac2cd0e19 0x27b434344db9332 0x38e4db871901c6)) (q (w 0x1f5a282c4b710c5 0xad4345447788ee 0xec406084e68a0f 0x145e0dd83de8a13) (w 0x1c12290c13f0ca5 0x89450a452f8aba 0x12e601684b88a6b 0x14de35a81390d2d))))) (q (q (q (q (w 0x197a0bbc37302ed 0x5141b9c67d0446 0xad41ef45438286 0x2450e40ed81da) (w 0x78e25881e28a9b 0x14ca177c2ef08b5 0x444294445b883e 0x44429344b1896a)) (q (w 0x117c40d89430a06 0xc0c23989510a0a 0x1c72181c4b105e2 0x1c2a239c71f086a) (w 0x6ec3d944b1944a 0x14ce1d189a48a0b 0x15662558949126d 0x157632d813f0d69))) (q (q (w 0x4f409f8a890c7d 0x71e4e981c68acb 0x1ab22b3c0f50641 0x45435945698a42) (w 0x1ae22b6c6b10d5a 0xeea2c6c67d027a 0xd5a2cac1b30412 0x5ec33c435789f6)) (q (w 0x22ea2d2c6b5073e 0x83410589c70352 0x1ccc3b386d90d6a 0x16d412282690cf2) (w 0x176418b41a986ce 0x38c14083e88b57 0xb411083b10a9e 0xf54199888887d3)))) (q (q (q (w 0x1f542dc433386da 0xabc1b683d51112 0x8842a783330352 0xf6401d802d002a) (w 0x1a9200ac2cd045a 0xf6400a8a2907d2 0x41a00ac2cd045a 0x540d4c13305f6)) (q (w 0x26fc1e382cf07b2 0x3444424015858e 0x41c1e980ce81a3 0xc9c0d884828667) (w 0xc9e4128a028363 0x5740b0893d0dad 0x4b402d80ee82c3 0x3ce16480f280b7))) (q (q (w 0x4ae1d585fb0255 0x16b40d7c02d035d 0x16be104855487d3 0xc143bd414b8296) (w 0x144401686f90296 0x12840fc812a8297 0x1f43bd8209099a 0x1ddc0568745060a)) (q (w 0xb437c85110296 0xec4043832080fb 0x2b61cd85e101e2 0x2c41d8828f04e9) (w 0x1f2078c3670b3a 0xa3c1a3407d81e6 0x23601683b1011a 0x1382079c2eb0f51))))))) (q (q (q (q (q (q (w 0x14e42bd823706ee 0x12a40f685ff0c02 0x6c0ef81a1097a 0x240c1dd8319006e) (w 0xe1430983ab0be2 0x52e21a82910696 0x427884990a4d 0x433e41df86c6)) (q (w 0xf143eb83c710f6 0x8de21c867883db 0x18fa182c33707c1 0x226c1ed431988da) (w 0x1f219bc4ab12d6 0xd5c03e4377918e 0xe164f9807c86af 0xe6e33c80b70e19))) (q (q (w 0x7b21ddc1110861 0xbac4d943e18162 0x12a620383fa8933 0x1f225ec4ef00f9) (w 0x1f1c03e44ef92d2 0xf861f089ea8a23 0x16ce1e385e7004d 0xbdc2bd831b0609)) (q (w 0xa440e086e30afa 0xb41be85ef0656 0xbde54483e08383 0xe52182c54d00f9) (w 0x14dc134431b88c2 0x9a601687210f72 0xf5c06787d700e9 0xb622a6c10708c3)))) (q (q (q (w 0x4fc32b42d9805a 0x79601681e48af7 0x15f6321813d0c7d 0x15f40a3813f0cc5) (w 0x16de3f7807c8afb 0x1f21c5c38b00f9 0x13ac03e45038a06 0x13a6274807c89d7)) (q (w 0x1f2276c4ed00f9 0x93c03e443d887a 0x110e2698442849f 0x1f216fc02d05bd) (w 0x140403e44fb89f6 0x144e01685128a03 0x143a28ac02d0a29 0xe4403e450f805a))) (q (q (w 0xe3e1c7807c8723 0x1302261c02d0985 0x93403e44c1805a 0xb6e01682da849b) (w 0x1102262c02d0989 0xb41a3444189a6 0x16e6485807c868f 0x1f21b0c02d06c1)) (q (w 0xb42f245bb9246 0xe761ce807c8b7b 0x1f22dfc95700f9 0xb41b145c78f32) (w 0xd9e016836686c7 0xeaa1bec02d06f9 0xb41d743ab805a 0x174631d807c875f))))) (q (q (q (q (w 0x1f21d8c02d0761 0x134c34145db92aa 0x179626989708bbf 0x1f22f6c4d3129d) (w 0x274c03e45f59376 0x17f6379807c8bf3 0x1f22ffc9f500f9 0xb40e5426384c6)) (q (w 0xece01683b28397 0x1f2300c6cd00f9 0x256403e46059446 0x276269809c8c1b) (w 0xeda307c9f100f9 0xb452743b7805a 0x186e523807c8c2f 0x99a312c96d00f9))) (q (q (w 0x14c03e4267805a 0x6e60dc807c80a7 0x1f2313c95b00f9 0xd9403e462994f6) (w 0xf7e01683de86cb 0xa1a265c02d0995 0x106c03e4287805a 0xe0e1c1807c8837)) (q (w 0xa22211c02d0845 0x134c1d1428989a6 0x18ae429807c8747 0x1f2084c02d0211) (w 0x20a403e404b8096 0xa8601682a08c5b 0x1f20dec4d30379 0xe1c03e40118022)))) (q (q (q (w 0x18be4c0807c870f 0xd3a08cc02d0231 0xb41f3434f805a 0x18c601686de87cf) (w 0xb0a319c91b00f9 0xb414842c3805a 0x91e01682468523 0x75a31ac4d31315)) (q (w 0x134c04f41d789a6 0x70e01681c2813f 0x1f21b5c36b00f9 0xb428441f183e2) (w 0x11c6238807c8a13 0x126a076c02d01d9 0xb40bb449b805a 0x1476016851c82ef))) (q (q (w 0x1f20cdc02d0335 0xb41a443038606 0x116e22d807c8693 0x145a31bc97300f9) (w 0x71c03e4517805a 0x71e016859480fb 0x4aa269c4d30a65 0xb4078412b805a)) (q (w 0x2b601680ac81e3 0x52a299c02d0c21 0xb40ef414b805a 0x77e1308074805b) (w 0x24f2130c7b90e41 0x164c2854595886a 0x12d427e46118b5a 0x298227ec5290a4e)))))) (q (q (q (q (q (w 0x1c7231cc3ab086a 0x240a31dc71f0396 0x163c37e465d88ca 0xd1a332c71f0e3a) (w 0x19ee38686718476 0xd8a341c23b0a39 0x1a66276868d89e2 0xf240f681430001)) (q (w 0xf1c38881110d0a 0x177e44885de83db 0x1922350c2af054d 0x51433486b78446) (w 0xda438046bb8286 0x1c34250835302ee 0x1f5c32481bd0bda 0xf641eb88bf0446))) (q (q (w 0x35c17981af0c0e 0x1c1401382210bb2 0x17642f3840303da 0x7b401387050442) (w 0x35c31886fc81af 0x1a1435d81af0b5a 0x101c000871081af 0x270416e417781ae)) (q (w 0x11ec157864911fa 0x3743808529029e 0x22241ec85a90512 0x177c218813302ee) (w 0x6bc2d680d7080e 0x7b401382210bb2 0xd4e0f68027075a 0x19a4342814302ed)))) (q (q (q (w 0x101c2f68289117e 0xb720bbc0d703da 0xcec157864900f2 0x1c042948133029e) (w 0x16a414487e501ba 0xd4c0bb888907b2 0x6bc11085ad0b92 0x35c20385df0652)) (q (w 0x257c384407983da 0x110c161851903e6 0xa242f287010a46 0x1e40bb88890b52) (w 0x9c06b84070bbe 0xdbc273407983da 0xa0435181f305e6 0x28ac1e3802700f2))) (q (q (w 0x5ea06bc6a3078e 0xdd438283fb01be 0x153c2ec812f0bce 0x1a8c0138a2b0442) (w 0x5de03c8669083a 0x1c440f6c41d0001 0x127c324813b01ae 0x19a4351807902ee)) (q (w 0x35e03c841d150e 0x179c09dc5d506f9 0x35c443807882ef 0x1a1203cc079083a) (w 0x35e334841d0286 0x35e06b81450d6d 0x13fc06b841d0d09 0x35c09e86a281af))))) (q (q (q (q (w 0x19a206bc2230cd2 0x192409981470fa6 0xfa416c40d781ae 0x13e02788be8513) (w 0x216ec15509ad 0xcee388841d01ae 0x14a1a9c21d0729 0x35c10e841d0d42)) (q (w 0x1c3416e864900f2 0xf44217862e80a7 0x1e402982fb07aa 0x278429440538676) (w 0x1f921b4c4b7080e 0x150c34d43d18266 0x10be20c82f08807 0x13c420e83630805))) (q (q (w 0x278425b85290a4a 0x17c41d5447b81b2 0x292450586a48a87 0x172615a80708b53) (w 0x13322efc68b0e2a 0xd2623d84b70692 0x11ee13a8a5904e5 0x27f21f8c7bb07e1)) (q (w 0x16741b3431d863a 0x17b616780d6896f 0x1ec06a803f0261 0x4cc192826d00aa) (w 0x41c2f68029020e 0x107420c87d71102 0xfc1eb842e807f 0x61413c403f882a)))) (q (q (q (w 0x18ac048861a80ab 0xdf203dc5ff070a 0x1fc41c940918c2a 0x6160d1822081ab) (w 0xa220d1c1bb0849 0x175418b43d7855e 0xc8c212441586fa 0x17fe1918720885f)) (q (w 0x1ad2315c2c90e25 0xbcc0c2462f8646 0x20ac1be466986de 0x12de25b82768d43) (w 0xd0a35bc0b704ed 0x4e4060834f0f0a 0xc5c1ba85108d77 0x8841a385d9045e))) (q (q (w 0x117c35846bd816e 0x5f4179844f08c6 0x198c35b822b0852 0x8842ec83670b3a) (w 0x3041f6445f8d56 0x6ec14846ab8e52 0x1b0e17382e3045a 0xb2c35346cb8e26)) (q (w 0x105c25088fc8d9b 0x1b4624283930bee 0x1cdc26484630851 0x17dc20b84a10da2) (w 0x1a9a264c4850726 0x60406086d185a2 0x8ec27086190bb2 0x15520c0c2e505ce))))))))) (q (q (q (q (q (q (q (q (w 0x1cc402f864d044e 0x16bc16f42278992 0xb94173884a8b5f 0x10f431e807c8c33) (w 0x1cac18388ae8c7b 0x8ec0c080db0e52 0x1cc417282e70c7a 0x89c39381f50992)) (q (w 0x1bc39340db8c56 0xb9417185668303 0x2460488618844f 0xb9417080c10309) (w 0x159c08b87288acf 0x1ba40c084c90e62 0x45e36680db81b6 0x45c21e83491209))) (q (q (w 0x1a9c264873105a2 0x12b403e411781b6 0x2442648731022e 0x45c1658712822f) (w 0x103206dc0db0d4e 0xe2c19c87ad10fe 0x89c268872a822f 0x1fc435382c90e26)) (q (w 0x1a9c06083ed0ba6 0x1932206c72905a2 0x17c23184ad91ea 0xfb42eb85f108a2) (w 0x1ca417382e10182 0x1c9c36880db0e5e 0x17c25643ed881a 0x1cac34481170e4e)))) (q (q (q (w 0x17842da8227069e 0xb44353822106ce 0x118c1f682c90e26 0x1cbc17382e10d42) (w 0x89c368411781b6 0x18ac048811687db 0x2460488712822f 0x10360c3854308ad)) (q (w 0xb9c17081170dd2 0x103208bc0db0e5e 0x122a206c2e105ce 0x17bc2fd845110ca) (w 0xb8c170837d0756 0x1cc406d872f05ce 0xb2c2a640db822e 0x181415782bf048a))) (q (q (w 0x49c36641178e66 0x88c33642bf84ee 0x114609f813d0c9a 0x1cdc1f181fd057d) (w 0x17ec24584a1022e 0xdf41d582910a96 0x36c39982e705c6 0x12841eb8524822f)) (q (w 0xeac27885fb0916 0xb9c17181170766 0x36c399821105ca 0x13c401f8526822f) (w 0xb9417383b307c6 0xf5c39b80db0e66 0xb8e06d87330422 0xdf42ea83c70d55))))) (q (q (q (q (w 0x1ba417182cb0d4e 0x167415f87b485c7 0x61c47f85f30b6a 0x36c39982e705c2) (w 0x1304311850e87af 0x18cc2a0846304be 0x1b14396817d02fe 0x18ca12fc0db0e66)) (q (w 0x1dc231864d034a 0x166440f84c30982 0x1ccc108826d057e 0x1284099843d01b6) (w 0x1ba41eb872f0b6e 0x714250857504be 0xc0d981d90b6e 0x36c39982110516))) (q (q (w 0x1ba439883d70e5e 0x13ac27885128007 0x1e3c21e8273045e 0x13c449341a58a96) (w 0x118c260850f0942 0x6940be863312ce 0x16143cd878f0c0e 0x97e21e80db0e66)) (q (w 0x193215fc78f0a29 0x182426280770102 0x118c0d881ad057e 0x7fc0be86330bd6) (w 0x1ccc108800304be 0xf5c397843d01b6 0x4cc39886e90e6e 0x18cc23182be8007)))) (q (q (q (w 0xb642d881a502fa 0x36c39982110006 0x1ba439b83d70e5e 0x1ccc28683e30e62) (w 0x1cda001c6e901b6 0x1cc4136800306ca 0x6960c883768007 0xc0d6c40d0e5d)) (q (w 0xe374811705c6 0x1a9c03084ff0c99 0x45e374811100de 0xb5a0d8c0030121) (w 0xb94170837d0baa 0xc9a08bc1170e52 0x1ba413681ad087a 0x1cc40d881170e4e))) (q (q (w 0x1ca2001c0030d96 0xb8409d800305ae 0x354113400385ca 0x45e164800281ab) (w 0x2420d6c5e1044d 0x1aac3684091822e 0x1cdc1e380030363 0xdf42ea85ef11fe)) (q (w 0x1ccc39782e705c2 0xabc2b840db81b6 0x11441a782db0d12 0x128400182d10d4e) (w 0xeac2da85fb082e 0x45e08b871306ce 0x88438981ad0d4d 0x6c20d6c2c905a2)))))) (q (q (q (q (q (w 0x17641f6872b00f6 0x1c4c21e82210bc2 0xc06d80910592 0x6b4395409184da) (w 0xe0018091022e 0x24600182cd0dfd 0x1bfc36182c70e25 0xb1c37f40db8006)) (q (w 0x13440c041178006 0xb3c35380910dd2 0x36a0c0c0030dfe 0x2460c087310122) (w 0x6e441e858b0aa9 0xf0206dc43d11be 0x1a9a0c0c4fb0c16 0xc37f82cf01aa))) (q (q (w 0x24439581170e26 0x92c0e384cc8007 0x18dc17885f50546 0x10f42e3817d0bf2) (w 0x98c1bb8195045a 0x2461bb8197087a 0x81406ac2a300f9 0x24421e819906ee)) (q (w 0x45e1b783408123 0x11fa06ac43d01a9 0x10f406a80490c4e 0x2441bb85c7034e) (w 0xb1c08b898e832b 0x69c21e848305d6 0xddc04881930b8e 0x14642754117832a)))) (q (q (q (w 0x45a0c9c43d04f6 0x171c1bb819301b6 0x12bc03e40918122 0xbac1dc8248822f) (w 0x24408b85bb123a 0xbfc4c64193887a 0x84c3ee85e8832b 0x4cc16282d102aa)) (q (w 0x13c4157829f1256 0x78c42b8431097a 0x64c12a85290b72 0x1240ca891d09de) (w 0x10f408b85bb0bb6 0x602024c0d50122 0x107c29540918222 0x5ec39c40d5874a))) (q (q (w 0x4fc1ca41178cde 0xe344ff417b843a 0xff44eb810c8303 0x64e2ce8a48821b) (w 0xbcc18385bd004d 0x65e06684be832b 0x15020d3c1430c61 0x9dc13981ab04b6)) (q (w 0x82c10681fb00c6 0xdf4038827f0a96 0x1df438686d90ece 0x1fdc01341ad8006) (w 0x5260a489b48363 0xd9c1ca81fb0325 0x6e62ac892c8327 0x10da0e3c1cf1079))))) (q (q (q (q (w 0x1fac09641b98372 0xb2c26f412d84ea 0x266c21441cf845a 0x816111865a83ff) (w 0x422109c26100e1 0xf7a10ec6b504c2 0x1c84134822783f2 0x14dc109424984c2)) (q (w 0xc14268843e8497 0x23e04a808f070a 0x4d409b81df0cb5 0x84a04ac6970d6a) (w 0x41408080950216 0xe44085c4a9020b 0x98e4f789fe84bf 0x215204cc0990215))) (q (q (w 0x1602085c8730816 0x1ad42ec810b06ea 0x42e16587510e1a 0xfea134c3ef06d9) (w 0x109213ac10512ea 0x1dbc21a82910b36 0x97c08288690eea 0xffc19482c704ea)) (q (w 0x1284296427b820a 0xff42788329091e 0x9d41ba82690386 0x99c1d582af0bf6) (w 0x8ec08287750b36 0x70e116825f0e42 0x70c531826910d1 0x30433441c3820a)))) (q (q (q (w 0xe343a8826986ea 0x9d626a82d10d6a 0x1d4416582690d69 0x9a6163870d071a) (w 0x9c42cb859b040d 0x1c3443781c30882 0x9d4116800d059e 0x8b4141825f04d2)) (q (w 0x11ac10342bf84ea 0x6d412542d98006 0x6d613482bf059e 0x8ec0e182ed09c1) (w 0xe4c30981b50e1a 0x1c8413a83750eea 0x6d6268825f04d2 0x6d445841c384f6))) (q (q (w 0x99c1308269820a 0x8b40e1870d0476 0x6d4434877504be 0x70e1688721020a) (w 0x70e0e182690495 0x1eec0e542698592 0x1dd4085876f04e2 0x88411681c3058e)) (q (w 0x4140da886904d2 0x185c35a410b84be 0x6bc2d682af0596 0x70c45c83cd0cf2) (w 0x9d608581b5020a 0x6cc13a82630559 0x280c3b784350522 0xffc19482690216))))))) (q (q (q (q (q (q (w 0x1dd422181c3058e 0x3400481b510d2 0x73c004c25f020a 0x5bc3a1410b8592) (w 0xff20dac6b50012 0x46c0f7804f06aa 0x28c0a98409023a 0x158c2d088ea809f)) (q (w 0x1ad434b80950686 0x42c3908105009e 0x12740aa84f2809f 0x229c10e40958e86) (w 0x3040278679012a 0x240da870d0476 0x1ad412f810b0e42 0x2c41a340098ea2))) (q (q (w 0x1c3411d86b50cf2 0x31c051824a809f 0x1c8408281b5009e 0xe3404c825f0216) (w 0x4cc09840098012 0x3140a68130809f 0x2204ac1050012 0x21bc1ca4009859e)) (q (w 0xe6c0c087508133 0x254004867b014e 0x97c0858721020a 0x25630886308013) (w 0xa7433c81a70d2d 0x1df2051c1af0b5a 0x52414080930d32 0xd1c08c822f0cb6)))) (q (q (q (w 0x8b43a8839b0cf6 0x19e4167870d05a2 0x4cc04c4093853a 0x24c06581310292) (w 0x28c168822d01fa 0x61c35b40218042 0x2661e487508127 0x196c010846d0d69)) (q (w 0x196a051c4d702aa 0x1ad426b81550ae6 0x3c408440c58042 0x1c340628721073e) (w 0x4cc0a986790146 0x8435a800909ae 0x19e44ed855c8147 0x8ec09640c5827a))) (q (q (w 0xec2063c721073e 0x8435a80a309ee 0x4dc10240cb8012 0x28c34b80cb026a) (w 0xf82065c0210d6a 0x1ad406580c10132 0x11b438640998042 0x19e4111865b0132)) (q (w 0xec401086b50166 0x14dc00486b509ee 0x92a004c0210146 0xf1c088877d005a) (w 0x243a880210146 0x2600487510792 0x20d2010c1f9054d 0xc29f40998006))))) (q (q (q (q (w 0x1600180048147 0x151a065c0030a89 0xc29c40f18006 0x416001853c81fb) (w 0x27da084c0030311 0xc272410b8006 0x46e00181aa8233 0x3ba015c0030055)) (q (w 0xc07d40ef8006 0x3de00180f681f7 0x155a08ec0030451 0xc02d41318006) (w 0x4d6001814a80b7 0x12da001c0030381 0x4de386822d04e2 0xf1c3be82cb0059))) (q (q (w 0xb644084190792 0x38a012c2c90049 0x48419940e38242 0x52e2b280ce8293) (w 0x10ea0a6c0e107bd 0x9e20c0c0c1085a 0x298c0b24189847a 0x275c29d81690a76)) (q (w 0x6ae2a1890282cb 0xd1c11084d90b55 0x144a0dac0b706c6 0x1bc18941c1932e) (w 0x73e45382488387 0xe614a8039052d 0x31635a80c50a6d 0xea0f7c0b1018d)))) (q (q (q (w 0x8ec11c821d8fee 0x472114c39f0e42 0x16b42ce81bf042a 0xe540d7836707ce) (w 0x8563ba86d90ece 0x2fc10a82b300e1 0x31e390839f018e 0x18e207ec0fd0a81)) (q (w 0xf940c24135826a 0x7360e6833e842b 0x4b611d80b10259 0x92642c87c305b5) (w 0x92e160842109f9 0xac4159819f043d 0x97e16d827f04e6 0xf32131c0a704ed))) (q (q (w 0xeea134c38b12ee 0x4041fc42758266 0x77c0674101871a 0x22d417840cf820e) (w 0x51e0a3864a83bf 0x9ee34381390d49 0xa5611682cd01ad 0xdba14bc8770779)) (q (w 0x6c0e54195832a 0x63411640198032 0x6362f387608037 0xc5a15fc43d0371) (w 0x1e3c2a585d50382 0xb0606585788383 0xb2611d83790e31 0x6362ea81c10319)))))) (q (q (q (q (q (w 0xeca0e0c92d1155 0x1aec34742d189e2 0x40c23d42e18e0a 0xb8e24f803a8207) (w 0xf8402f85e70c96 0x1d432542e59512 0xb94224805f07c2 0x1bf413f820904a6)) (q (w 0x8842ec854f059a 0xf8203ac1730e4a 0x1c442f481738446 0x97c544869085cb) (w 0x1e411d83e111d6 0x17c25d85af02c2 0xb34172822d059a 0x16842fb859d045a))) (q (q (w 0xe4c1b3806f0b5a 0x1d41af81af0846 0x1764200812280eb 0xe4c11084310fe2) (w 0x48e099827503b6 0x215c441407580ea 0x177425a849f0ffe 0xb341df83031102)) (q (w 0x149c28081e884bf 0x82415782530932 0xd9c2da827f05b6 0x1a1203ac0750e4a) (w 0xf2401d42e7869e 0x269c176c3e105d7 0xc1e02982e6860b 0x1bc11682cd060a)))) (q (q (q (w 0x153c2da80750846 0x153203ac22106ce 0x1d4182c13309ae 0x2a2422a40758242) (w 0x2a24339433f83a6 0xd0609080eb027a 0xb34382833f0119 0xd9c2da806f045a)) (q (w 0x48403a87190682 0x6f60de89a480eb 0x8d408c89c90729 0x8b42a88487047e) (w 0x1c543a082cd06ce 0x8d603a873d0d8e 0x1c9419fc1af04f9 0x1fc446785528687))) (q (q (w 0x3d43fb803b0726 0x8d60de82350686 0xacc0cf81bf0239 0x9fc1f38a0b017e) (w 0x1d0438084230492 0x1b1c38a845d0e8e 0xd9c2ce81210e7a 0x6fc0ca8078837f)) (q (w 0x65603a8235037a 0xb6c10c82b307d5 0x11c44a141bf8196 0x44412f42198086) (w 0x4642c84235832a 0x145c05d825b0482 0x8d401d84230a3a 0x1b1c13682cd045a))))) (q (q (q (q (w 0x1d04090845d0e2a 0x8d603a8195057e 0x30422d83030075 0x177c038808d055e) (w 0x1c540ca82350e02 0x5c4440423580ea 0x11d411284ce82e3 0x906000869a844b)) (q (w 0x90415a802101d9 0xd0c1668531045a 0x28fc2994021846a 0x824178845b055e) (w 0x442b7807f0bba 0xbfc010824b0086 0x8b407a853106de 0x4841a187f7059a))) (q (q (w 0x860ca823501b6 0xaf203fc5310469 0x192434284cd0412 0x56445f8667096a) (w 0x941a180f5005e 0xdbc17987f70076 0x8d4090802105a6 0x92c021801081b7)) (q (w 0xdbc17f822501b6 0x48416987f700fe 0x460ca82350042 0x46008833f0ec1) (w 0x6da010c1191391 0x10e09083131512 0x52c02183d30e95 0x1d4008813304ea)))) (q (q (q (w 0x46c2a040118242 0xacc15880350436 0xedc1d783950846 0x1b84388877d0476) (w 0x47203ac0f50ed6 0x5bc38a407f8436 0x88c24f811681b7 0x141c166822d0c3e)) (q (w 0xd9c2a785b5084e 0x1d0c07a81210442 0x47600880db02de 0xf842f382e30891) (w 0x153c2ec864b0446 0x1bf4390822102f6 0x31c0eb8678832b 0x4408e870d03de))) (q (q (w 0x9fc159807e818f 0x139c03886450caa 0x88c1f0807880ff 0x108c032806b00fe) (w 0x65403a80c700be 0x19ba03ac011023a 0x8ec096823905d6 0x65407a80750e02)) (q (w 0x194a03ac011023a 0x142c0bd84550446 0xd9c2ce816f0e0a 0x1d439d87190eba) (w 0xc8c11640758022 0x73c16e8282818f 0x47609082cd045a 0x4b632f82dd0d35)))))))) (q (q (q (q (q (q (q (w 0x476008842f0239 0x1d400882290e19 0x10044994195823a 0x3040c087f301c6) (w 0xca4179803b06f2 0x192c1b6836f0fee 0x4740ca86fd02f6 0x269c03c418180ea)) (q (w 0xd9c3d887f70076 0x60608e80750302 0x286a0cac17b0eb9 0xb841fb81b782aa) (w 0x1fdc1b7803b05e6 0x1c6438281950ca6 0x4403a811d0302 0x15a2091c12300eb))) (q (q (w 0x48409180eb036e 0x15f203ac075027a 0x30410e41239512 0x304176413d8846) (w 0x1d740b784230e1a 0x60600887430e42 0xb7416684530c9d 0x68c14c41958a0e)) (q (w 0x65421385ad0b3e 0x5bc38a845d0e82 0x1d402481810242 0x68e16e8652832b) (w 0xd1c23d80bf0581 0x85c10d80ad0486 0x9fc16d83e30656 0x1c6c39286fd0e3e)))) (q (q (q (w 0xd9c032859d0b6a 0x6de1c985f702c2 0xc1a0f7c1730e15 0x3c42e7837f0182) (w 0x7240a080ad072e 0xb9403f81ef0656 0x3d4211805f00d6 0x16d40328161036e)) (q (w 0x17dc11085e106ce 0x68c0e940658726 0xd9c2da812102f6 0x88c327407f8302) (w 0x1fc032819b02f6 0x4840c08049032a 0xc22032c075089a 0x90c48a407f859a))) (q (q (w 0xca43fb80ad0076 0x167410b821b06da 0x1c841b3827f00e2 0x1c6c36087250dfa) (w 0x47403280750022 0x14c2e486848023 0x194008813d00eb 0x1fdc2ad4011823a)) (q (w 0x4438c8705011a 0xc12008c065023a 0x1532008c0110242 0x37c11340658246) (w 0xe8415783fb054e 0x102c17888470a52 0x8b41d184ab10c6 0x3c600880db059a))))) (q (q (q (q (w 0x1c208ec0cb0afd 0x86c30983590562 0x8ec1ca8393042e 0x1dac37087110efa) (w 0xce425580aa8247 0x26a40b240ab8a76 0x193c16e8506827b 0xb34116805d048a)) (q (w 0x3c406d816f0e86 0x3c6269801081b7 0x1902091c1230e49 0x8f407d41418446) (w 0x586203800081f7 0x1e40b2c0c10119 0x11340b0812282df 0x4424280db01e2))) (q (q (w 0x10f4410807c81b7 0x36e06d801100fb 0xce409e89950815 0x21ea06dc01101b6) (w 0x36c078c0cf0812 0x23aa06dc0110242 0x1c94388869b0476 0x128444c85168247)) (q (w 0xca44f3848f01be 0x102c17889d70712 0x8b42b0836f05fe 0x1de439282cd0c6a) (w 0x110c4d58013032e 0x441c985f70a76 0x12fc009413d81b6 0xc9c13c8907014e)))) (q (q (q (w 0x1c4429d8a0102fa 0x60448a803a8303 0x1c441be823b0a96 0x110c0088725027a) (w 0x26ac009413d81b6 0xd3a0c0c53b0836 0x8620cac1af0b5a 0x65e20982d31002)) (q (w 0x24ec009830b1001 0x104c23882d30bfa 0xe120cdc53b06d2 0x17f40b1816702d2) (w 0x65a0b1c38b0826 0x58e03d8163061a 0x1b620cbc43309d5 0xd320d1c15b106e))) (q (q (w 0x44166822d02c2 0x3c6090801101e2 0x101c07880010279 0x12740a4413d8022) (w 0x4409e81498266 0xdac18f413d81e2 0x14ec4118169049a 0x584000818082c3)) (q (w 0x44078813d080e 0x3c600880f10292 0xec436080fb0e29 0xf840898671068e) (w 0x1544000812281f7 0x4420380f106ce 0x4f60b986408247 0x48c03c815301f5)))))) (q (q (q (q (q (w 0x3c400883dd0fca 0xbc4101831c81f7 0x278449d412383d2 0x12d442b85291066) (w 0x101c02582250246 0x3ec06d80f105a6 0x1c92025c1210022 0x52620381238002)) (q (w 0x4f404641618022 0xb9c0ca869702f6 0xea09ec1af0b5a 0x3041f0852904d2) (w 0x14c038808d055e 0x3c42038161027a 0x12e025801101f6 0xec1f083f10245))) (q (q (w 0xe8c4408079117e 0x3c400884070096 0xec0b7816081f7 0x12c22180fb0b86) (w 0x22fa07dc0db01e2 0x14ec08681590662 0x183c4228496827b 0x8640cd803b07c2)) (q (w 0xcec0b18a890bfa 0x1f940128225027a 0xb4c06d8011080e 0x3c4090804b01f6) (w 0x941ce831e804b 0x4402580db01f6 0x48424e854c804b 0x44012804b8266)))) (q (q (q (w 0x9615a814c8023 0x1502078c3e90b5d 0x3be07a80ef0eae 0xa4207dc10905b1) (w 0x284146848d0462 0xacc2a486030c3a 0x4261be86150562 0x68409ec19f0355)) (q (w 0x10d403883950212 0x1de41c985f70213 0x1b843b584bb037a 0x53639280110ee6) (w 0x1c940bd86310259 0x32a096c1af0b5a 0xa4400b8037806e 0x8fc147828d0762))) (q (q (w 0x15240b6861d0142 0xdf430a82b10566 0x534096877c8143 0x2a402b80ca825b) (w 0x150410f805b015e 0xf84285405b82da 0x2be07988be8153 0xa84452884f03a9)) (q (w 0xf84187821f00be 0xadc16686fd0b82 0xd9c25d81210d0e 0xdf42f782210a9e) (w 0x77433586c10e36 0xd1a0a6c1f5072a 0x17041f0826b04b6 0x53408982cd0dfa))))) (q (q (q (q (w 0x1c6c1be85ef11e6 0x774239871d0d82 0x18e2089c0af072a 0x118c25081ab03ee) (w 0x8b410484cf099a 0x1c7438f83950226 0x44078812d00e2 0x16c234813c8227)) (q (w 0x1a4c34086910cc2 0xb34029405b8d2a 0x153c25d80a900b6 0xe541be854b0442) (w 0x67202dc0af03ea 0x1a44057c4350376 0x4f634a86930d02 0x195c3228655015d))) (q (q (w 0x4f420e89330cb2 0x16c116820f041a 0xad415882b3072a 0x17dc07884bb025a) (w 0x1c408980110726 0x2be1ba84a880b7 0x16c089c4390e41 0x4f6008871d025a)) (q (w 0x7b413083810d09 0x152c0d785ad0152 0x502054c2b506fa 0x2a40f6826102f6) (w 0x16c0968071056a 0x1074091405b827a 0xabc0c785268153 0x2a605480e28247)))) (q (q (q (w 0x2fc077818304e5 0x2340ee82b1051e 0x3d4367827f05b6 0xdf42a581af0b5a) (w 0xb344998404811b 0x1d64046852f083a 0x38c05480f50ec2 0x16bc21f408d8022)) (q (w 0x88c15c40a980f6 0x59434240ef8cc2 0x384077842481eb 0xb740a9831881df) (w 0xec09780ef093a 0x12a41ba805b0716 0x3be11085d901be 0x3bc07a816500a5))) (q (q (w 0x384254838b0076 0x16c04680df0292 0xea41e98a28811b 0x141cb85cd06fe) (w 0xca405682e90642 0x146c031864b06da 0x1784360812100ba 0x161d88221002e)) (q (w 0xabc33584990799 0x10ec16d80b10076 0x1411682cd0dfa 0x8842a781af0b5a) (w 0x23402d81130762 0x1c64008871d0e4a 0xdbc17e8842800b 0x79c056c43f0b7e))))))) (q (q (q (q (w 0x3be166882d01c3 0xec402e80b306e5 0xb3411680ef0076 0x13b428180a481df) (w 0xe3c06683830136 0x24240878013049a 0x197c111849f104a 0x1bec166812108a6)) (q (w 0xad40aa869a8027 0x17429983bb0cbe 0x8b410880130ac2 0x4e077877d059a) (w 0x2cc33e822300fd 0x4e009803b0762 0x1c440ca82f70d35 0x16c00880130762))) (q (q (w 0x1202009c005011a 0x3ea03fc4ab12d6 0x18c15882b3010a 0x1b1c0dd85170a3a) (w 0x1bc39f87410e7a 0x88c08b409b8762 0x8b403f809a814b 0x88c32b409b859a)) (q (w 0x136c3e240cd8cea 0x9415c40ef8956 0x196431f8a890376 0x18a425384ce804b) (w 0xd14003800d050a 0x941b780f306da 0x174077843f0c4e 0x38401d83b10166)))) (w 0x1e166822d0136 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14764941344),(1,9774940824157369249809953751065154881345405730826),(2,9150566947537178329119),(3,337600155644437983265154094921758405812250),(4,16107331696),(5,98967590600871),(7,1099010266178748593),(8,136354945515551),(9,9150566947541339078687),(10,136903090692231),(12,63229100089351),(13,1121523314097201198),(16,30225064172451617707384850),(19,14362787926),(20,85772108693537),(21,247605841542286926641138581510),(22,131955825270896),(23,1695904),(27,1823999083052941318),(28,1414163272303001611),(29,14362820694),(31,1810465),(32,9187564043226314096814),(33,113254932422687),(34,136905372786895),(36,129208120197234),(37,14697111583),(38,837755302798901281),(39,87421510402081),(40,32040297801453765893636102),(41,12215099446),(42,11437229051170372370439),(44,12617752693),(45,1116994969887047711),(50,10604380193),(56,491552),(58,100059517992992),(60,12214755382),(61,8338914727845095194738),(62,129208120205426),(63,136355617005798),(65,15772344527),(68,103367400792108542871592982),(70,1116994964317003803),(71,8486488680432690946162),(72,136905372655730),(73,11437445244293988343833),(74,4243016879569929216022),(75,170436315242534),(76,264949393471234821048244518918),(78,1117022462577901683),(79,70730646661362233630933022),(80,163354645944955315847611964280853858877471),(81,1787947744971800582),(82,86446092236730776745664538),(84,6490967829788785359077270799400992),(85,8892389109850852245687),(86,74962293200719307907653746),(87,14698102867),(90,16711409821),(98,131951999451169),(99,11677868064),(100,1080947483117223969),(101,1823976541990764550),(102,126450682494992),(103,120407127719969),(104,968389382498607239),(105,16174678176),(106,129756667805853),(107,12214255649),(108,2039841),(109,1117021915707818015),(110,963870386419859479),(112,9150670554528401186930),(113,981886983817388059),(115,136905372827849),(117,981871590655082529),(118,50031738830877),(120,16175161376),(123,14942272559708702466054),(124,1058470171474780360),(126,247603725516224686323537100806),(128,8117553798961654112403),(129,51509653890049695051188111275354030114),(130,1769933346462318598),(131,86871888822305),(132,60150000983179944356001973506534555680),(133,411077715827796721407849408258558233034758),(134,66499000662538279307149450),(136,1810647),(137,1080966173271318586),(138,111829881547431942942285874),(140,1823983689890258962),(141,14351814606019314769930),(142,1346594981489491974),(143,13208954253485764526118),(145,13872942401875641950269),(149,113806702108714),(152,23575750736072334194589702),(154,2332742054721878693805620354924578),(155,8855473083362115977238),(157,343),(163,837748699420696601),(164,1117013116593848352),(165,86871082541087),(168,1396146124410445865),(175,203417369329699),(178,391845606865502239),(179,98416089710726),(180,124804368777350),(182,14905419600110310195234),(184,132505580544032),(185,79718284255255),(187,63228026216470),(188,1121528264315601077),(189,7583555601),(194,47834259308566),(196,11437499269896189689875),(197,10847144907794660253702),(198,127248593081348227099713558),(201,391843407305375775),(202,3959676957),(203,134152364900451),(204,8523413684433464967302),(209,1360219032015683619),(210,8671010155020405497970),(211,175925820104729),(212,136899802103841),(213,517972787999858726),(214,74962256072979097403523103),(215,413),(216,127007486034006),(218,544998782669348889),(220,1085496717980942542),(222,136355617005683),(223,53171574250564517535711672885842100230),(224,72846451592382538562387998),(225,7600770210675497902111),(226,10994736881380184383498),(227,1085496717980688523),(229,517972787932479526),(230,1062978719373975691),(231,8855274911783164182575),(232,1085494517279613073),(235,15771836531),(237,14362001441),(239,968390482211733654),(241,129207784669357),(242,175929444237359),(244,132505379897520),(245,94906506713487256041439262),(246,10537082912),(248,136903963025522),(249,5839044630),(255,127006881923193),(256,188029843726358),(258,131951663906832),(259,26391433527334),(265,1080966175620202528),(266,3357699275819103510550),(272,428),(273,1253521),(277,1540278906014588953),(278,1425454),(283,1080947481573646360),(290,62126433886240),(291,3948067152569081397327),(292,4243021385370123370522),(295,842271545871089778),(296,12550004767),(297,132506655105200),(298,16376488141),(299,16712032463),(305,170434436194342),(307,481918149437308975),(309,247606446115881701997610811420),(312,8855473083357954695207),(314,1761313),(317,837756402578964513),(318,226515569549344),(319,8120565792),(320,16711393425),(321,1080950781652107311),(322,1049465171377447046),(323,3154378769),(324,491568),(328,58830449360938),(329,16711917725),(330,3624255521),(331,118211393142934),(333,1396146124343336982),(334,1302681),(337,129207784546474),(339,4026925088),(340,132506923368636),(341,2040029),(353,56630687948822),(356,65893319875754501448589363),(360,134697892724818),(363,188022327492678),(365,21475328032),(366,1286289),(367,21475229728),(372,1558296054712582170),(375,1121528814138679501),(381,16711418013),(384,13893181575),(386,1294369),(387,1441251940276551711),(392,126458200187014),(394,14765433011),(395,188022327492630),(397,1080950781651451934),(401,7583686688),(406,12175256455500821782538),(407,66499000698567076326113426),(409,113810057953313),(411,1117025214511366296),(416,119852807495711),(419,3691397142),(420,1974445),(425,7583563793),(427,136902956515442),(429,711652309847171095),(430,927841589400092719),(432,47832447205401),(433,991348),(435,432),(446,420),(450,1017933926738837618),(451,136904365981810),(453,120410953375858),(457,416),(458,393248),(461,8855256894083166822423),(462,131957100552306),(469,424),(471,32438948806682),(472,17594266632214),(473,63779392733266),(474,1441214007192444960),(477,1761440),(480,16711868620),(485,1121523315976560841),(487,1302685),(488,1794081),(489,13892788369),(497,66528037167136),(499,517946396431958042),(506,2039968),(513,136349911810081),(517,14832853192),(520,8560329705972183711912),(522,5839142934),(525,1017933924591100018),(530,1499182),(532,991336),(533,1302574),(535,12281847840),(540,8121098343),(541,10551929453568162258970),(542,129208120270962),(543,15705358563),(544,15436898419),(545,15705333875),(556,1531950),(557,117110606110834),(559,7895918115859816964126),(560,86871888830497),(568,120958427046002),(569,8634112156672665083962),(571,136904835915997),(572,98967590625448),(573,93702598165046504173453352),(574,129207381893308),(576,1117025214578606280),(586,8486322015906839584791),(587,188030649032726),(588,16174915772),(589,64684246675877802044678174),(596,14698561690),(600,8634112154473641828406),(601,1044962122311319758),(603,3691298838),(604,8855148803290573307934),(606,124258908258418),(611,16711598166),(613,34760565381070958293868591),(616,15772377295),(619,1310877),(623,1080977170870698031),(625,1085496718316085393),(628,134155586912370),(630,134154512908402),(635,8855419025868774957083),(636,950361788171845811),(637,16712114290),(639,14765252753),(640,16443416690),(642,91277847448039477437923375),(644,62266394973562410019053594),(645,1396179110363324438),(648,136903291977842),(649,25233924212),(650,25233924200),(651,481918149437284378),(654,481917599077490714),(655,98968060395688),(656,981863889644036127),(666,1085496718316134569),(669,14698537099),(677,3449143),(678,10604478497),(679,3514655),(680,3547451),(681,12765664862997775466522),(682,16175161520),(687,995415378242396298),(693,14499591230488700059682),(694,7505070978810781734718419558088734),(701,1035907085977788447),(702,86871620321313),(705,111829881506892948957519927),(707,3481903),(708,3547439),(710,1116979579208007713),(711,108203104088588605979025455),(713,3383607),(714,109412029908202684592807978),(718,3547447),(719,3383611),(720,3416379),(721,8892389113697733558444),(722,708174246064032567532456902743),(723,13208332681418425950255),(724,93698613920561149874987046),(727,175938035605536),(729,12618694442787824951318),(732,136905037152370),(735,124259244089458),(737,9150666051479267893455),(740,3959685149),(741,1058470170803527819),(744,124259109585010),(748,3514711),(752,3514715),(753,1080944184179867760),(754,1058466323318284403),(758,10670751777),(759,3449191),(760,3481959),(763,3416427),(765,3481963),(767,1080966169043001376),(768,136904365719666),(770,136905036890226),(774,124256962101362),(777,3416435),(778,3449203),(781,986406526230118514),(783,113260302041135),(786,124257364779122),(790,990912328974811250),(791,1080950775141892126),(792,175925820129309),(794,986405980031524979),(796,517973337956999210),(797,70730646787462470421659686),(803,1441218404366417937),(808,247605539200129040543652315146),(814,108203325485551235583762470),(818,7261682063565781206096727329161263),(824,63225878470678),(833,4243233054552609906714),(838,2007161),(844,115460667285618),(847,29922832695026112912244742),(859,1396163716931960857),(862,1121458985216958489),(868,927840490828922958),(882,129207381868717),(883,1099010266179010764),(891,1117010368755138712),(961,196819561537571),(976,8486484144393913065499),(978,2040049),(984,3547423),(985,11142297321521979711530),(986,175929444130848),(996,132506923581642),(1000,9187559541275551695048),(1001,1310873),(1003,1810632),(1004,120410416455834),(1010,1794208),(1014,120410617757896),(1019,15503909071),(1028,1035930179346415677),(1031,13208413754460270542886),(1035,8633787858466026315806),(1042,14430101639),(1051,1360149213027319846),(1054,132506923581610),(1057,1117025214175805640),(1064,92487031332919954129707026),(1067,15839494325),(1070,1098999267841179804),(1073,132506990731465),(1079,131951059410991),(1083,14430134479),(1084,129207314784410),(1085,1802273),(1092,2040012),(1114,118211594494102),(1115,819734300642893855),(1129,129207784562893),(1138,134155184070813),(1149,16712048875),(1151,13208413754460270772294),(1154,8707921672960638042284),(1162,1396163716932059167),(1172,1121526064285843656),(1177,14765236369),(1178,13758603409),(1183,127000640020519),(1185,124806650757288),(1189,87971601760283),(1198,8892398117600668303566),(1200,222108463186019),(1201,1085496717980950733),(1203,127008761258150),(1205,16175161545),(1211,130306826453197),(1220,13893156939),(1234,16175161548),(1240,8486430115490425069607),(1250,14315123789751940145186),(1252,14905419600110645796898),(1254,108863865602102),(1261,10537345169),(1263,129207784399021),(1268,129207784300717),(1285,1396179110363324454),(1306,136905036882101),(1310,13355929156955920621615),(1313,1121523315976298665),(1314,9150620988537844391975),(1316,1396163716931960863),(1320,777516413555760094553181634604),(1322,1035914785915191329),(1334,132506990534857),(1335,1085496716705767594),(1348,1286297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1422000c1110001 0x401d80dd0446 0x16c00383b10242 0x15c0df40018022) (w 0x341e98648801b 0x10ec05d87070d7e 0x4070803b01ba 0xec42d6854f002e)) (q (w 0x48400381af0442 0x137a000c05b0022 0x6bc2d681210f6a 0x4012c425000f) (w 0x15e04680050026 0x26e38681730cb5 0x17c04d81230199 0xb6c1d880b10c42))) (q (q (w 0x1cfa02fc1af0b5a 0xb6c02f87430246 0x18842d68111060e 0x10ec183405f835e) (w 0x6bc2d6805f0076 0x4402b82210a9e 0x23400280130002 0x73c49a828280af)) (q (w 0xb341e2822d05e2 0x20c21f85bf085e 0x1694006820480bf 0x10bc09086d90ece) (w 0x2ec00b81af0b5a 0x8842a7805f0076 0x16c00883b10242 0x23400280130002)))) (q (q (q (w 0x34098405f80ae 0x6b42f180b90062 0x1b643b3870d0012 0x26412801706be) (w 0x1c24058817b0199 0xd41d740318762 0x2e40bd826f0262 0xa5c179880f00ea)) (q (w 0x5c053835f03ea 0x16b400484650f06 0xdf42f783b1035e 0x16b40048031018e) (w 0x1922004c3b1035e 0x1c1c35f800d02ae 0x37421d80bb0fa6 0x5c004800d8076))) (q (q (w 0x8841d885ad0a9e 0x402b805f035e 0x1404680110242 0xc0442140018026) (w 0x52400040058a02 0x102c4ae84808013 0x187c052838b116a 0xec4037854f014e)) (q (w 0xb3411681210442 0x3440b383848027 0xc620d853b0716 0x147428b859110a1) (w 0x140b340578232 0xb5a002c4bd09d2 0xdbc179800506ea 0xc401d82210bb2))))) (q (q (q (q (w 0x14ec055843f0836 0x5a401840058026 0x1fb4023802501a2 0xe2c30d88b5011e) (w 0x92009c3b1014e 0x15c3ba4025800a 0xb3411683230db2 0xec05d802509a2)) (q (w 0x9b400283b10026 0x23402d80110012 0x2a408940058002 0x1c7437e80c10076) (w 0x2602d80110e4a 0x18b40ef8335087d 0x104c1e1838b00f6 0x2c434d803b0cfa))) (q (q (w 0x29c38881950182 0x124c06a81de8027 0x1fb4157832f066a 0x23c16d843f0816) (w 0xe2c03d861b116a 0x4840048013001a 0x6bc2d6805b0002 0x8842a78017014e)) (q (w 0x23400880050762 0x1a4c4ed8a548003 0x1609081390af6 0x2004c0110002) (w 0x49c161400d824a 0x10a009c27503b6 0xba4194801306da 0x15340a589330802)))) (q (q (q (w 0x4e11085e10242 0x9632582230cd5 0x4004800d0025 0x2004c0010682) (w 0xb7a000c0090096 0x12ac2dc40098436 0x168c0f08554801b 0x25dc2914013907a)) (q (w 0x138427883750dce 0x6d4335403189ba 0x2e0c8800a8087 0x802023c17d03fd) (w 0x12e11085d90182 0x15e31d82f3052d 0x8cc09a82f90131 0x9e431d8467047a))) (q (q (w 0x1b0438d81870cca 0x152c38f86fd0e3a 0x1c9202dc37d0bde 0x22438a405f8872) (w 0x1d609d871d0e32 0x1ee0c386b70cd5 0x17e38e805f0e41 0x14606180510b05)) (q (w 0x2262c180f712c1 0x23630084f9070d 0x10a2047c5150e49 0x26e11586b7089e) (w 0xec021c0430e49 0x2960fa82d28077 0x662054c1f50821 0x7d448240ab83ea)))))) (q (q (q (q (q (w 0x4e0fa80128167 0x8b2020c1f50081 0x74411640bb9486 0x3464f4822c818f) (w 0x8b206ac1f5026d 0x14d411640e1839a 0x3ce13a81da81df 0x8e04080230509)) (q (w 0x23c115893f0d6d 0xbcc023408f8cd6 0xc5c1ba84ec808f 0x144c05b822f09e2) (w 0x6bc310802706c2 0x2de33b82210bb2 0x1ac421c807f0d69 0xa2410480d281eb))) (q (q (w 0x3d600080f481ef 0xf8c10940fb8856 0x6bc2d685af03da 0x50c066410f81f6) (w 0xa7411b4111828a 0x3cc1b3859d0126 0x3d607a80fb021e 0xabc20e868d0a4d)) (q (w 0x1dbc08881e50d26 0x43c0d785ad01ea 0x1f5c21840f581f6 0x43c09980f512d6) (w 0x167404d866e81eb 0x26e11085d906ce 0x3d4000842b0d71 0x43e1e7840281f7)))) (q (q (q (w 0x1ae407d821105be 0x6bc2d6877d0002 0x10cc08f411181ea 0xdf42f787730026) (w 0x3d413680fb148a 0x234c1e040138222 0x111426e40f58882 0x21408e40fb8896)) (q (w 0x5c0ae81d9038a 0x282c1398277006a 0x8440f281870f66 0x44e1388a0a8223) (w 0x110400988d31111 0x4761e38012822f 0x1d40c280df015d 0xd9c3d880c10876))) (q (q (w 0x1d638e871505ea 0x1d4057c42b0d49 0x9b408e8027022e 0xc6c111835a822f) (w 0xd9c2ce81650a16 0x9c08b842b023f 0x6a208bc26d023a 0x45c215811d87b2)) (q (w 0x95444441178026 0x4c08b812189f6 0x17fc1918112822f 0x44e1b3859d04da) (w 0x3640094117822e 0x3660098121022e 0x192a08bc0a7009d 0x192a090c28102f6))))) (q (q (q (q (w 0x1a9413d813f0502 0xccc149887a8247 0x1361ec804c824f 0x4a096c1871415) (w 0x39c494412f84ae 0x3640dc89630956 0x39e0098441025e 0x4c07382ab0019)) (q (w 0xb7433f400d81b2 0x1c418d82b50027 0x36c073c6a501b3 0x40a097c42b001a) (w 0xacc158819f02b6 0x167403883951416 0xdf430a80fb06ce 0xacc01c41038476))) (q (q (w 0x62c2bb81050ad6 0x2f423784f50b52 0xd8c2d0859d0186 0xe4c1b383470852) (w 0x1abc34e80f30476 0x1ae435a80398d4a 0x4bc00680db089a 0x3bc0e041058856)) (q (w 0x2942077c349083a 0x15e42bf847b02d6 0x167c139801d0196 0x16b407480e50b26) (w 0xad431880950492 0x113424280ef0cfe 0x1bda00ec23b0d3a 0x9d4099857d018e)))) (q (q (q (w 0x31e5448460812b 0x36c352801d012a 0x762158105001a 0x7f4065803307cd) (w 0xac4505815102da 0x167406180bd0566 0xd9c1a380f30512 0x1abc19182110476)) (q (w 0x25635a86a50d3a 0x84a065c3230ef9 0x7404a83e3079e 0x74065800d01b6) (w 0x37c0fe83e68197 0x16740538a0b009e 0x13e11d8367068e 0x32c13a81d70075))) (q (q (w 0x36c00e8095009e 0x760de80cb001a 0x12201dc0c300a9 0x74024c00d00fa) (w 0x6a02ac3c1003b 0x1b940b48943061a 0x38442b810d0202 0x154257840f066a)) (q (w 0x9b400e800d014a 0x137416483b280ab 0x11e203ec37d0c2a 0xa8c05988570176) (w 0x25644484af0832 0x3440f184770151 0x215a04ac09502ea 0x3fc16240a991f6))))))) (q (q (q (q (q (q (w 0x179443c847d00aa 0x2a413680951112 0x15600e800d080e 0x15437283351111) (w 0x7202ac01d080e 0xf1c00e40a99112 0x10cc03e80268167 0x12bc29184f100aa)) (q (w 0x7404a80a90832 0x36059826d001a 0x7609180b50099 0x122026c44d0205) (w 0x284038400d801a 0x8ec07d850d086a 0x16b4004837d0c2a 0x4243b74049835e))) (q (q (w 0x3ec1c985f70db2 0x1561be86150476 0x1f641ba82d10dcd 0x15a03ec4070952) (w 0xec401380a704de 0xd9c3d8826d0876 0x37c0578057801a 0x1854239803100fa)) (q (w 0x1f6203800d06fa 0x1a940008075098d 0xd4c325407584da 0x1f9403e8075029e) (w 0x47c26340758e42 0x3413686b30002 0x10d4081407d8856 0x69c34a409580fa)))) (q (q (q (w 0x25401840a18cee 0x341be8615080e 0x131a018c0750476 0x4840714075822a) (w 0x9b4000807500ae 0x1c7c38e837d0c2a 0x2bc38c8721001a 0xd400140578062)) (q (w 0x138426e839906f6 0x12942ca837d0c2a 0x17dc195848b0946 0xd432840038726) (w 0x122c25280030466 0x15c38a85950656 0x1c7438d83930bee 0xc438c871f08e6))) (q (q (w 0x6bc2d687210012 0xd603e8003801a 0xc6c35682dd03d5 0x12402a40578002) (w 0x143403a86cf0d5a 0x10ac081803500ae 0x18541b3855104da 0xc11d803106fa)) (q (w 0xc60a783ba8007 0x4cc00e87d30085 0x474000403581e6 0xd411d842b0ada) (w 0x185409987e501e6 0xe001800d06fa 0xa021c3230ee9 0x9741d940498226))))) (q (q (q (q (w 0x20dc1d6809909c2 0x169c23380c3017a 0x1c7c390805b030e 0x1c6c38e84730cca) (w 0x17bc1b3858904da 0xc006837d0c2a 0x1dd4088876c80ab 0x16742c481af0b5a)) (q (w 0x15e001800d06ce 0x19c406f81170929 0x15402b8683025a 0x1674136804901e6) (w 0x2ba001c00306ce 0x1f42024c0030022 0x12202ac6350816 0x18d43e84057878e))) (q (q (w 0xf2c3eb81770e32 0x85c07e405b8886 0x24541ca823d0466 0xcc02d871500d6) (w 0x1ec400180c10876 0x1c6c36083670b3a 0x6bc2d687210012 0x2bc1368027001a)) (q (w 0x1134081804900ae 0xe435c40498006 0x113408e80c50022 0x142008c0490006) (w 0x154c01e80bd0912 0x8842f083e70ce2 0x3cc1bc815f0b06 0x4201cc37d0c2a)))) (q (q (q (w 0x48c00040118856 0x294008403d8d4a 0x5740d1404984da 0x15e2ff801080a3) (w 0x9fa02dc7b50ee9 0x1a5c3be82dd10de 0x1ae03882b50646 0xc8c15a80b50d2d)) (q (w 0x44035804304ce 0x15c11d8049001a 0x3f201ac0350087 0xac415980bd02fe) (w 0x99c0198671106e 0xe2019c1bb0d06 0xdf430a875b0112 0x16243f2803301e6))) (q (q (w 0xdf430a80fb0266 0xd9c2ce823b0076 0x1ad2019c0f3001a 0x19c406f8125022e) (w 0xd401987750d06 0x1624001844d00a2 0x10c006801106ce 0x4600080ae8007)) (q (w 0x1804046826502f1 0xce001800d04da 0xf6401386bd0cd5 0xc1368011078e) (w 0x17a01ac7210646 0xe6006843f0066 0xe401e829d011d 0xd9c2ce81af0c42)))))) (q (q (q (q (q (w 0xd407982210bb2 0x8aa00ec035003a 0x10ac06c4035808e 0x6a01cc01d0002) (w 0x11c425c89430096 0x7c421f842b02aa 0xdd420a401b855e 0x6c42e83150a22)) (q (w 0x3743eb835707ea 0xf541ec8889004e 0xcc27d842b078e 0xc006826d0072) (w 0x21bc16e86968037 0x1c415a82df0646 0x6c00e81af0b5a 0x1a5200ec3050037))) (q (q (w 0x193a019c659028a 0x1a4a01cc657048e 0xe40a2868b048e 0x10ac00e403981e6) (w 0x13c40078080803b 0x7941928363055e 0x88c16e83db0806 0x6bc2d682750266)) (q (w 0xf3c014400f873a 0xc0078065053a 0xfd400e800d0036 0x1a5a001c01b0266) (w 0x88c16e86790286 0x31414e80c8801f 0xe00d8003001e 0x3e267802306dd)))) (q (q (q (w 0xad404f80590cfd 0x34038804d055e 0x6e008823b0002 0x117c2a88a8903d5) (w 0x9d43f286ad06ce 0x435c801b0266 0x4621580110476 0x126433f845b03d1)) (q (w 0xe5415782b50412 0x4400086a500e2 0x117a008c42b0006 0x9d435c854d1512) (w 0x4600880010856 0x18c4009c0130c85 0x184009401b8c8e 0xbc35686a901da))) (q (q (w 0x16b400d81330fca 0x1ae435981bb035e 0x44000800d0d4a 0xb5428288088027) (w 0x28f411781968037 0x148c15784a104ce 0xc4013401d8a4e 0x1c74012864b0126)) (q (w 0x8e009801104da 0x26c03680670055 0x88c0078273004e 0x19040c38031029e) (w 0x18c40f688090d22 0x1c414380130046 0xd9c2ce81af0b5a 0x9fc106820b0412))))) (q (q (q (q (w 0x3e008800304da 0x192c014c25309fd 0x7b401486408057 0x824007802b0c62) (w 0x6bc13f82870b5a 0x3e00180130022 0x1c415a83cf0d35 0x3e00787250026)) (q (w 0x1cc54480770071 0x8c03d8719005e 0x3cc008871f0e3a 0x167400781330fca) (w 0x3da011c00d06ce 0xd8c2788527055e 0x88c0504029883a 0x98c4a5402b8066))) (q (q (w 0x6c28b87a1030e 0x4401180290056 0x3c09987e50026 0x16742c481af0b5a) (w 0x6e001800d06ce 0x2a2427f81470cd5 0x5140124023883a 0x8e01186870286)) (q (w 0x1074544801d016d 0x961c985f704da 0x28f43eb84a110c5 0x10cc012802b003a) (w 0xd8c23184f10966 0x6c027802f0852 0x6bc1c985ad0bee 0x9d4099800d0022)))) (q (q (q (w 0xc009800f0046 0x36009800f021e 0x774106823304d5 0x1674038839504e6) (w 0x1e94001400f86ce 0xd435b4003801a 0x8842ec83670b3a 0x460018294801b)) (q (w 0x14c34285c90df9 0x6e21280138006 0x1ae200ec003052a 0x8e0d7800104fa) (w 0x18ba009c2cf0025 0x6000801d0046 0x8e2be82dd020d 0xb3c000c3050001))) (q (q (w 0xa60098000804b 0xc014802501ad 0xa6052801c804b 0x912015c3230039) (w 0xa040e74031856a 0x74012805d0cb6 0x49c015c0e70056 0xbbc4d24033804a)) (q (w 0x541e38310806b 0x9402280250052 0xc434240158066 0xa637e870d00a6) (w 0x5400e8003059e 0x34c0a786488063 0xad41538209041e 0x7400186fd0d0a)))))))) (q (q (q (q (q (q (w 0xc400a8025016a 0x542f68015059e 0xc01440158006 0xb3c015401b8036) (w 0x46008801b8036 0x4cc11184d7020d 0x187c008401d8036 0x35c1678015003a)) (q (w 0x43d280030036 0xc2f680130003 0xe14580018002 0x2008c2bb0001) (w 0xab40004013849e 0x6e00181c4802b 0x200ec2c70001 0xb2c000402588b2))) (q (q (w 0xae14f80008053 0x2018c2a50001 0x18940004033946a 0xee2e580008073) (w 0x201ec9df0001 0x71c000404391ca 0xb60168000808b 0x3a000c2510001)) (q (w 0x12c427040038006 0x3e05c8085010e 0xec2023c27f0d71 0xc8c0124049802e) (w 0x18bc026c1ad0097 0xfc218404f804a 0x13e02780538266 0x9a02bc22f0029)))) (q (q (q (w 0x234c02cc3c11492 0x11041be854b09be 0x9c438686b5009e 0x26202fc04b004a) (w 0x83400780bf056e 0xc1ca80d500e2 0xe4c0e58613026a 0x1dbc138805f0eea)) (q (w 0x1b643b386b50e1a 0x9ca001c0250096 0x474001400f8466 0xac04e4003809e) (w 0x13e220883d0956 0x7ec13f405f8006 0x1960128a4500c3 0x2724139823d0231))) (q (q (w 0x1b1a033c6d70eca 0x111c194813506e2 0x72c0d5829105e6 0x1ecc0378067086a) (w 0x152c00783ab0b0e 0x7e41ca406786fa 0x82033c06700d7 0x1dcc139827f047a)) (q (w 0x3c03386d30ec6 0x941be854b00ca 0x27415782da8043 0x6bc2d686390942) (w 0xbcc03789cc80cb 0x1c2c03281fd08ae 0x17c401087090962 0x15a010c0250756))))) (q (q (q (q (w 0x19413982af0366 0x1a8c3598071030e 0xdf42a580210d62 0xc3d2802500be) (w 0x271408d82768043 0x1cf4363800f04fe 0x18c037837d0a96 0xdf42a5805880af)) (q (w 0x12da02cc025030e 0x940c380f30182 0x84002802101ae 0x13e3d2804e800b) (w 0x1acc265802f0d51 0x35c00286b1009e 0x94010813301e6 0x13401240038006))) (q (q (w 0x1443b5810a800b 0xbe3da876e8043 0x1401984af00b2 0x940d785ad0006) (w 0xcc3da86b48067 0x1e401281af0b5a 0x5e43da81ac8067 0x1360d785ad0022)) (q (w 0x8f413c808709c1 0x119c41b80190132 0x1acc40b81870b1e 0x13435786b10d6a) (w 0xeac2f8858704b2 0x661be86150a96 0x7f417989890521 0xeac2f8865d11fe)))) (q (q (q (w 0x1340bc8710809b 0x1c2c12282af06ba 0x64384870d0962 0x6600180250066) (w 0x622019c187040d 0x7ec03181190236 0x27244e2837d0a96 0xc12c8025072a)) (q (w 0x13635887630da6 0x15540d982090065 0x1104012804d107a 0x29b41ae404f8032) (w 0x13c00884ab0552 0x6600c8003004a 0xcc0d980970029 0x440c3837d0a96))) (q (q (w 0x8f400f8098802b 0x72c1398277026a 0x19c34e86af0d66 0x1340c38015041a) (w 0xdf42a5800304b2 0x72a001c0250032 0xca4179849103fa 0x17ec1ae836d06de)) (q (w 0x1c2c25887090756 0x14c01280190006 0xe9c53682f08007 0x14941f983510abe) (w 0x1143e480310a52 0x56220883d0956 0xf8c10880090041 0x3d40d68071001e)))))) (q (q (q (q (q (w 0x16b4024802f030e 0x152c1d58587035e 0x30401380b906fa 0x37c01280150762) (w 0x76400d40098006 0x4642bf8837076a 0x244d884df0d8e 0x16b42c380b900c6)) (q (w 0x540d783ab0762 0xc06f802500de 0x16bc35a4009890a 0x240d785ad0f6a) (w 0x72a004c079004a 0x61c0334015826a 0xec402e80b1019a 0x5200cc02501be))) (q (q (w 0x1abc359818700d6 0xc00c86b10d3a 0xe03c8009004a 0x9c3fb87b50e85) (w 0x6bc2d6806f0876 0x170a004c3670f62 0xbcc10a4015878e 0xca41a58371065a)) (q (w 0xe4c2fb8291091a 0x1a7c11983468033 0x18c05185c50032 0x7f4094806f00d2) (w 0xc5a00cc02502fe 0x4ac25280190116 0x8842ec84b703fa 0x941b3858900a2)))) (q (q (q (w 0xb7427b40198252 0x6b41e580550037 0x5401380190506 0x9400180090886) (w 0x16b4012800700b6 0x10ec0d84007835e 0x15a004c3670f62 0x56037874700c2)) (q (w 0x24094829b05bd 0x16740038041002a 0x940d783670b5a 0x123a003c4430006) (w 0x5c4e4823d006e 0x9dc00782730942 0x8240fd81f9099a 0x110c0018041008e))) (q (q (w 0xd9c2ce86af0d3a 0x1c35983930bee 0x18bc012400f804a 0x1e4003800f002b) (w 0x3e00a80f1000f 0xaa400884e30d91 0x94037861f10c6 0x12ac1a4800f0006)) (q (w 0x12c26f4011800e 0x22008c0250022 0x134419182830036 0xc0038025006a) (w 0x3a001c011001e 0x1c0788003000a 0xea001c01d00f2 0xbec0674005867a))))) (q (q (q (q (w 0x1482003c0030266 0x17642d980eb0502 0x35c06080070442 0xa003c00301e6) (w 0x6341be400987a2 0x35c06080070012 0x1e00e800301e6 0x144c278803f0085)) (q (w 0xbec35c81af0c42 0x1c00181330a9a 0x64c38040038052 0x1d1a003c0250002) (w 0xc8c016809102e2 0x601280030002 0x70c0008007004d 0x5c435c4001804a))) (q (q (w 0x9419186b50f4a 0x1e9400686b8800f 0x2424d86b08013 0x1c01383230d6a) (w 0x1a8c33186a9004a 0x176424b8698800f 0x16341b08221045e 0x15342be80dd0502)) (q (w 0x1a8c003827501e6 0x7400180010cc6 0xe6c06a40018052 0x20c00040078646) (w 0x259c00580aa8013 0x174401e80f905fe 0x74012843d0c1a 0xc2c0d2400b8006)))) (q (q (q (w 0x1401e80130a3e 0xc21e800b0072 0x240038026800b 0x4002801d004a) (w 0x18140158a6e800f 0x1fc00184ab0782 0xd419b4005800a 0x160008007000a)) (q (w 0x1e01283230059 0xe1a004c7f70001 0x10fc056800310ee 0x400180070012) (w 0xbcc0f94003800a 0xc01380dd06de 0xa40118001003a 0x2001c3d90003))) (q (w 0xc02340058792 0x9a001c643041e 0x22dc01280050326 0xc0008223004a) (w 0x31c00080250446 0x14801d0002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h7 h28 h32 h55 h59 h61 h95 h97 h104 h108 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u95 Z1157 95),Z2329,Z3813⟩,⟨(R (R Z404 u71 71) u104 104),Z1424,(R Z2697 u114 114),Z3941⟩,⟨Z651,Z1779,(R u126 Z2997 126),Z4038⟩,⟨Z924,Z2091,Z3525,Z924⟩⟩,⟨⟨(R u1 Z104 1),Z1212,(R u126 Z2375 126),Z3858⟩,⟨Z472,(R u95 Z1476 95),Z2753,Z3963⟩,⟨Z724,(R u98 Z1829 98),(R u126 Z3221 126),Z4061⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),Z3591,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1259,(R (R Z2538 u97 97) u114 114),Z3896⟩,⟨Z531,(R u126 Z1545 126),(R Z2881 u55 55),Z3985⟩,⟨Z788,(R Z1900 u97 97),Z3323,Z4109⟩,⟨Z1044,(R u108 Z2252 108),Z3644,Z1044⟩⟩,⟨⟨(R u7 Z310 7),(R u18 Z1308 18),(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R (R Z2938 u59 59) u61 61),Z4013⟩,⟨(R u18 (R u1 Z840 1) 18),Z1969,Z3460,Z4131⟩,⟨(R u82 Z1103 82),Z2289,Z3739,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,(R u112 Z2359 112),Z3828⟩,⟨(R u1 Z423 1),(R Z1446 u96 96),Z2719,Z3947⟩,⟨Z660,Z1790,(R u126 Z3010 126),Z4044⟩,⟨Z936,Z2097,Z3543,Z936⟩⟩,⟨⟨Z146,Z1224,(R u63 Z2399 63),Z3864⟩,⟨Z513,(R u95 Z1485 95),(R Z2779 u62 62),Z3969⟩,⟨(R u7 Z735 7),Z1852,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4081⟩,⟨(R u82 Z1007 82),Z2170,Z3602,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1271,(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨Z548,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3994⟩,⟨Z805,(R u34 Z1910 34),Z3328,Z4114⟩,⟨Z1058,(R u112 (R u108 Z2256 108) 112),Z3686,Z1058⟩⟩,⟨⟨(R u7 Z317 7),(R u82 Z1325 82),Z2656,Z3923⟩,⟨Z626,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),Z4020⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3467,Z4147⟩,⟨(R u82 Z1113 82),(R Z2299 u61 61),Z3773,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),Z2364,Z3833⟩,⟨(R u65 Z446 65),Z1464,(R (R Z2726 u55 55) u61 61),Z3953⟩,⟨Z668,(R Z1795 u97 97),(R (R Z3093 u28 28) u59 59),Z4048⟩,⟨Z953,Z2109,Z3560,Z953⟩⟩,⟨⟨Z194,Z1236,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3880⟩,⟨Z518,(R u32 Z1501 32),(R u126 Z2788 126),Z3975⟩,⟨(R (R Z772 u71 71) u111 111),Z1880,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4093⟩,⟨(R u82 Z1012 82),(R (R Z2193 u44 44) u59 59),Z3616,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1282,(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨Z558,(R u127 (R u95 Z1599 95) 127),(R (R Z2911 u104 104) u128 128),Z3998⟩,⟨Z814,(R u98 Z1936 98),Z3339,Z4120⟩,⟨Z1070,(R u112 (R u108 Z2261 108) 112),Z3716,Z1070⟩⟩,⟨⟨(R u7 Z323 7),(R (R Z1362 u28 28) u31 31),Z2678,Z3929⟩,⟨Z631,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2965,Z4026⟩,⟨(R u82 Z902 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3495,Z4155⟩,⟨(R u82 Z1120 82),Z2309,Z3789,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1199 32),(R u126 (R u112 Z2369 112) 126),Z3840⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨Z700,(R u34 Z1802 34),(R u108 Z3111 108),Z4055⟩,⟨Z964,(R u34 Z2125 34),Z3577,Z964⟩⟩,⟨⟨(R u1 Z211 1),Z1247,Z2512,Z3884⟩,⟨Z524,(R Z1525 u62 62),(R Z2802 u114 114),Z3979⟩,⟨(R u32 Z780 32),Z1892,Z3317,Z4103⟩,⟨Z1037,(R u108 Z2198 108),Z3632,Z1037⟩⟩,⟨⟨(R u7 Z303 7),Z1288,Z2630,Z3913⟩,⟨(R Z586 u28 28),(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2922,Z4009⟩,⟨(R Z824 u96 96),(R u98 Z1949 98),Z3434,Z4127⟩,⟨(R u18 Z1081 18),(R u112 (R u108 Z2268 108) 112),Z3722,(R u18 Z1081 18)⟩⟩,⟨⟨(R u7 Z363 7),(R (R Z1367 u31 31) u59 59),Z2682,Z3936⟩,⟨Z638,Z1766,(R Z2991 u62 62),Z4031⟩,⟨(R u82 Z910 82),Z2076,Z3505,Z4160⟩,⟨(R u7 Z1132 7),(R Z2324 u111 111),Z3805,(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u95 Z1160 95),(R u112 Z2356 112),Z3817⟩,⟨(R u1 Z417 1),Z1429,(R Z2699 u114 114),Z3943⟩,⟨Z653,Z1780,(R u126 Z2998 126),Z4039⟩,⟨Z926,Z2093,Z3536,Z926⟩⟩,⟨⟨(R u65 Z118 65),Z1214,(R u63 Z2394 63),Z3860⟩,⟨Z486,Z1478,Z2756,Z3964⟩,⟨Z725,(R u108 (R u98 Z1839 98) 108),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4062⟩,⟨(R u82 Z997 82),(R u108 (R u98 Z2154 98) 108),Z3593,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1260,(R (R Z2539 u97 97) u114 114),Z3897⟩,⟨Z532,(R u126 Z1546 126),(R Z2883 u55 55),Z3986⟩,⟨(R u32 Z789 32),(R Z1901 u97 97),Z3324,Z4110⟩,⟨Z1046,(R u108 Z2253 108),Z3651,Z1046⟩⟩,⟨⟨(R u7 Z314 7),(R u82 Z1316 82),Z2647,Z3919⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z2946,Z4014⟩,⟨(R u82 (R u65 Z859 65) 82),(R u7 Z1973 7),Z3462,Z4141⟩,⟨(R u82 Z1107 82),Z2291,Z3756,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1184 32),(R u126 Z2361 126),Z3829⟩,⟨(R u1 Z424 1),Z1447,(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨Z663,Z1791,(R Z3015 u114 114),Z4045⟩,⟨Z940,Z2102,Z3546,Z940⟩⟩,⟨⟨Z159,Z1227,(R u63 Z2401 63),Z3866⟩,⟨Z515,(R u95 Z1487 95),(R u126 Z2781 126),Z3970⟩,⟨(R u7 Z739 7),Z1866,(R u126 (R Z3228 u125 125) 126),Z4083⟩,⟨(R u82 Z1008 82),Z2183,Z3613,(R u82 Z1008 82)⟩⟩,⟨⟨Z249,Z1274,(R u34 (R u18 Z2561 18) 34),Z3902⟩,⟨Z551,(R u127 (R u95 Z1595 95) 127),(R (R Z2907 u119 119) u128 128),Z3995⟩,⟨(R u112 Z807 112),(R u34 Z1911 34),Z3333,Z4116⟩,⟨Z1059,(R u108 Z2257 108),Z3697,Z1059⟩⟩,⟨⟨(R u7 Z318 7),(R u82 Z1332 82),Z2657,Z3924⟩,⟨Z627,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨(R u18 Z890 18),(R (R (R Z2006 u71 71) u104 104) u111 111),Z3488,Z4149⟩,⟨(R u82 Z1114 82),(R Z2300 u61 61),Z3774,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1192,(R u126 Z2365 126),Z3835⟩,⟨(R u65 Z447 65),(R Z1468 u31 31),Z2732,Z3955⟩,⟨Z671,(R Z1796 u97 97),(R (R (R Z3094 u28 28) u44 44) u59 59),Z4051⟩,⟨Z961,(R Z2112 u97 97),Z3572,Z961⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1239,Z2488,Z3881⟩,⟨Z519,(R u32 Z1502 32),Z2789,Z3976⟩,⟨Z777,Z1881,(R u63 Z3269 63),Z4095⟩,⟨Z1023,(R (R Z2194 u44 44) u59 59),Z3617,Z1023⟩⟩,⟨⟨(R Z296 u66 66),Z1283,(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨Z561,(R (R u95 Z1600 95) u96 96),Z2912,Z4005⟩,⟨(R u112 Z816 112),(R u98 Z1937 98),Z3341,Z4121⟩,⟨Z1072,(R u112 (R u108 Z2262 108) 112),Z3718,Z1072⟩⟩,⟨⟨Z353,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2679,Z3930⟩,⟨Z632,Z1746,Z2968,Z4028⟩,⟨(R u82 Z903 82),Z2021,Z3496,Z4156⟩,⟨(R u82 Z1121 82),Z2311,Z3792,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1200 32),(R u112 Z2370 112),Z3841⟩,⟨Z455,(R (R Z1473 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨Z719,(R u34 Z1811 34),(R u108 Z3117 108),Z4057⟩,⟨Z967,(R u34 Z2134 34),Z3578,Z967⟩⟩,⟨⟨(R u1 Z212 1),Z1248,Z2513,Z3885⟩,⟨Z525,(R u126 Z1533 126),Z2859,Z3981⟩,⟨Z782,Z1893,Z3318,Z4104⟩,⟨Z1038,(R u108 Z2200 108),Z3633,Z1038⟩⟩,⟨⟨(R u7 Z305 7),(R u18 Z1293 18),(R (R Z2641 u119 119) u123 123),Z3914⟩,⟨(R (R Z588 u28 28) u44 44),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R Z2933 u59 59) u61 61),Z4010⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),Z3437,Z4128⟩,⟨(R u18 Z1083 18),(R u108 Z2273 108),Z3724,(R u18 Z1083 18)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R u95 Z1378 95),Z2690,Z3937⟩,⟨Z643,Z1768,(R u126 Z2992 126),Z4032⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2083,Z3517,Z4162⟩,⟨(R u7 Z1135 7),(R (R Z2325 u111 111) u125 125),Z3806,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1166 95),(R u112 Z2357 112),Z3823⟩,⟨(R u1 Z420 1),(R Z1443 u96 96),Z2700,Z3944⟩,⟨Z657,Z1782,(R u126 Z3003 126),Z4040⟩,⟨Z934,Z2094,Z3539,Z934⟩⟩,⟨⟨(R u65 Z130 65),Z1215,(R u63 Z2396 63),Z3861⟩,⟨(R Z511 u66 66),Z1481,Z2757,Z3965⟩,⟨(R u7 Z726 7),(R u108 (R u98 Z1840 98) 108),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4063⟩,⟨(R u82 Z999 82),(R u108 (R u98 Z2157 98) 108),Z3594,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1265,(R u34 (R u18 Z2551 18) 34),Z3898⟩,⟨Z539,(R Z1547 u96 96),(R Z2884 u55 55),Z3989⟩,⟨(R u32 Z791 32),(R Z1903 u97 97),Z3325,Z4111⟩,⟨Z1048,(R u112 (R u108 Z2254 108) 112),Z3665,Z1048⟩⟩,⟨⟨(R u7 Z315 7),(R u82 Z1319 82),Z2652,Z3921⟩,⟨Z624,(R u34 (R u1 Z1668 1) 34),Z2947,Z4017⟩,⟨(R u82 (R u65 Z862 65) 82),(R u7 Z1976 7),Z3463,Z4143⟩,⟨(R u82 Z1108 82),Z2294,Z3763,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1187 32),Z2362,Z3830⟩,⟨(R u65 Z440 65),Z1452,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨Z665,Z1792,Z3071,Z4046⟩,⟨Z950,Z2103,Z3553,Z950⟩⟩,⟨⟨Z173,(R Z1229 u96 96),(R u63 Z2402 63),Z3868⟩,⟨Z516,(R Z1498 u125 125),Z2782,Z3971⟩,⟨(R Z747 u31 31),Z1874,(R (R u126 Z3229 126) u128 128),Z4087⟩,⟨(R u82 Z1009 82),Z2185,Z3614,(R u82 Z1009 82)⟩⟩,⟨⟨Z261,Z1277,Z2594,Z3904⟩,⟨Z554,(R u127 (R u95 Z1597 95) 127),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3996⟩,⟨(R u112 Z810 112),(R u34 Z1912 34),Z3335,Z4118⟩,⟨Z1065,(R u108 Z2258 108),Z3703,Z1065⟩⟩,⟨⟨(R u7 Z319 7),Z1341,Z2664,Z3926⟩,⟨Z628,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R (R Z2008 u71 71) u104 104) u111 111) u119 119),Z3489,Z4153⟩,⟨(R u82 Z1115 82),(R Z2302 u61 61),Z3784,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1196 32),(R u126 (R u112 Z2367 112) 126),Z3837⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),Z2736,Z3956⟩,⟨Z694,Z1799,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4053⟩,⟨Z962,(R Z2114 u97 97),Z3574,Z962⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1242,Z2499,Z3882⟩,⟨Z520,(R u32 Z1503 32),(R u126 Z2793 126),Z3977⟩,⟨Z778,Z1886,(R u63 (R u32 Z3271 32) 63),Z4097⟩,⟨Z1025,(R (R Z2195 u44 44) u59 59),Z3619,Z1025⟩⟩,⟨⟨(R Z298 u66 66),Z1286,(R (R Z2619 u55 55) u59 59),Z3910⟩,⟨Z562,(R u32 Z1620 32),Z2920,Z4006⟩,⟨(R u112 Z818 112),(R u98 Z1938 98),Z3384,Z4122⟩,⟨Z1074,(R u112 (R u108 Z2266 108) 112),Z3719,Z1074⟩⟩,⟨⟨(R u7 Z359 7),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2680,Z3934⟩,⟨Z634,Z1763,Z2969,Z4029⟩,⟨(R u82 Z906 82),Z2064,Z3498,Z4158⟩,⟨Z1129,Z2320,Z3801,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1202 32),(R u126 (R u112 Z2371 112) 126),Z3849⟩,⟨Z460,(R u95 Z1474 95),(R Z2751 u125 125),Z3961⟩,⟨Z720,(R u108 (R u98 Z1827 98) 108),(R (R Z3119 u123 123) u128 128),Z4059⟩,⟨Z970,(R u108 (R u98 Z2145 98) 108),Z3579,Z970⟩⟩,⟨⟨(R u1 Z213 1),Z1251,Z2525,Z3886⟩,⟨Z528,(R u126 Z1535 126),Z2872,Z3982⟩,⟨(R u32 Z783 32),Z1894,Z3319,Z4106⟩,⟨Z1039,(R (R Z2222 u111 111) u123 123),Z3635,Z1039⟩⟩,⟨⟨(R u7 Z308 7),(R u18 Z1297 18),(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 (R Z1630 u31 31) 32),(R (R Z2934 u59 59) u61 61),Z4011⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1955 u104 104),Z3445,Z4129⟩,⟨(R u18 Z1087 18),Z2276,Z3733,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R u95 Z1379 95),Z2691,Z3938⟩,⟨Z645,Z1777,Z2994,Z4034⟩,⟨Z917,Z2086,Z3521,Z4163⟩,⟨(R u7 Z1141 7),(R (R Z2326 u111 111) u125 125),Z3809,(R u7 Z1141 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1178 u71 71) u119 119),(R u126 (R u112 Z2358 112) 126),Z3826⟩,⟨(R u1 Z421 1),(R Z1445 u96 96),Z2707,Z3945⟩,⟨Z659,Z1789,(R u126 Z3004 126),Z4042⟩,⟨Z935,Z2096,Z3540,Z935⟩⟩,⟨⟨(R Z139 u71 71),Z1218,(R u63 Z2398 63),Z3862⟩,⟨Z512,(R u95 Z1484 95),Z2763,Z3967⟩,⟨(R u7 Z729 7),(R u98 Z1841 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4079⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3596,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1268,(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨Z542,(R u127 (R u95 Z1592 95) 127),Z2898,Z3993⟩,⟨(R u32 Z794 32),Z1905,Z3327,Z4112⟩,⟨Z1053,(R u112 (R u108 Z2255 108) 112),Z3670,Z1053⟩⟩,⟨⟨(R u7 Z316 7),(R u82 Z1323 82),Z2654,Z3922⟩,⟨Z625,(R u34 (R u1 Z1669 1) 34),Z2948,Z4018⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1979 u55 55),Z3465,Z4145⟩,⟨(R u82 Z1109 82),(R Z2297 u61 61),Z3765,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1190 32),(R u126 Z2363 126),Z3832⟩,⟨(R u65 Z443 65),Z1453,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨Z667,(R Z1794 u97 97),(R (R Z3092 u44 44) u59 59),Z4047⟩,⟨Z952,Z2106,Z3559,Z952⟩⟩,⟨⟨(R Z191 u66 66),Z1235,(R u112 (R u108 Z2474 108) 112),Z3875⟩,⟨Z517,Z1500,(R u126 Z2787 126),Z3973⟩,⟨(R u95 Z753 95),Z1875,(R u63 Z3235 63),Z4091⟩,⟨(R u82 Z1011 82),(R (R Z2191 u44 44) u59 59),Z3615,(R u82 Z1011 82)⟩⟩,⟨⟨Z288,Z1280,Z2604,Z3906⟩,⟨Z556,(R u127 (R u95 Z1598 95) 127),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3997⟩,⟨(R u112 Z812 112),(R u34 Z1922 34),Z3337,Z4119⟩,⟨Z1069,(R u108 Z2259 108),Z3706,Z1069⟩⟩,⟨⟨(R u7 Z320 7),Z1355,Z2665,Z3928⟩,⟨Z630,(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z4024⟩,⟨(R u82 Z901 82),(R (R (R (R Z2009 u71 71) u104 104) u111 111) u119 119),Z3493,Z4154⟩,⟨(R u82 Z1119 82),Z2307,Z3787,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1197 32),(R u112 Z2368 112),Z3839⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3957⟩,⟨Z695,(R u34 Z1800 34),(R (R Z3097 u28 28) u44 44),Z4054⟩,⟨Z963,(R u34 Z2122 34),Z3575,Z963⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1245,Z2511,Z3883⟩,⟨Z522,(R u32 Z1512 32),(R u126 Z2794 126),Z3978⟩,⟨Z779,Z1887,(R u63 (R u32 Z3273 32) 63),Z4099⟩,⟨Z1027,(R Z2196 u59 59),Z3620,Z1027⟩⟩,⟨⟨(R u7 Z302 7),Z1287,(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨Z563,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2921,Z4007⟩,⟨(R u112 Z821 112),(R u98 Z1948 98),Z3385,Z4125⟩,⟨(R u18 Z1077 18),(R u112 (R u108 Z2267 108) 112),Z3721,(R u18 Z1077 18)⟩⟩,⟨⟨(R u7 Z362 7),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2681,Z3935⟩,⟨Z637,Z1765,Z2975,Z4030⟩,⟨(R u82 Z907 82),Z2074,Z3500,Z4159⟩,⟨Z1130,(R (R Z2323 u111 111) u125 125),Z3803,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1205,(R u126 Z2374 126),Z3854⟩,⟨Z471,(R u95 Z1475 95),(R (R Z2752 u119 119) u125 125),Z3962⟩,⟨Z722,(R u98 Z1828 98),(R u126 Z3220 126),Z4060⟩,⟨(R u18 Z971 18),(R u98 Z2148 98),Z3589,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1254,(R (R Z2537 u97 97) u114 114),Z3895⟩,⟨Z529,(R u126 Z1536 126),(R Z2880 u55 55),Z3983⟩,⟨(R u32 Z785 32),Z1898,Z3321,Z4108⟩,⟨Z1043,(R u112 (R u108 Z2250 108) 112),Z3639,Z1043⟩⟩,⟨⟨(R u7 Z309 7),(R u18 Z1306 18),(R (R Z2645 u119 119) u123 123),Z3916⟩,⟨Z618,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R Z2935 u59 59) u61 61),Z4012⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,Z3452,Z4130⟩,⟨(R u18 Z1089 18),Z2278,Z3735,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z1391 u123 123),Z2692,Z3940⟩,⟨Z648,Z1778,Z2995,Z4036⟩,⟨Z922,Z2088,Z3524,Z4165⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3810,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
