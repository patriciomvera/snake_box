import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2394490 : Store4 := (node (node (node (node (node (lf 90119) (lf 93091568025198314593337364) (lf 1612345298024710182) (lf 933904)) (node (lf 10035389090457605750796) (lf 811075) (lf 64329148555315) (lf 11677810734)) (node (lf 319523) (lf 15906611405) (lf 3178789) (lf 16107044965)) (node (lf 7181000715) (lf 52232641372183) (lf 3514795) (lf 7181000715))) (node (node (lf 11208302727) (lf 828762948696850582) (lf 108807456308923179341512744) (lf 16107044888)) (node (lf 14161240211) (lf 56630687883271) (lf 66527500640313) (lf 548928)) (node (lf 1876141) (lf 1712209) (lf 3391797) (lf 1876141)) (node (lf 15906349229) (lf 66526426882073) (lf 3506539) (lf 15906349229))) (node (node (lf 2885902347) (lf 66524279021593) (lf 1630362445917470794) (lf 11677319203)) (node (lf 14429642899) (lf 5973286983) (lf 2007229) (lf 868419)) (node (lf 127005875314855) (lf 63228026200147) (lf 3473729) (lf 127005875314855)) (node (lf 1450033) (lf 51133398294557) (lf 3277173) (lf 1450033))) (node (node (lf 25839664226315) (lf 4362575917) (lf 62129722695761) (lf 868387)) (node (lf 1946378251) (lf 58829979607051) (lf 3350935) (lf 126458199326806)) (node (lf 7046766601) (lf 14832804051) (lf 3539279) (lf 7046766601)) (node (lf 1466419) (lf 15302680738) (lf 3506559) (lf 1466419)))) (node (node (node (lf 1204359) (lf 12685090997) (lf 127558852821158) (lf 1335320)) (node (lf 1812127763) (lf 1745097) (lf 1666395641519685682) (lf 12214337590)) (node (lf 1368227) (lf 12322848423588720623630) (lf 3309861) (lf 16643981413)) (node (lf 3288703019) (lf 12617996332616565440534) (lf 3424615) (lf 3288703019))) (node (node (lf 11208417415) (lf 100617260679318) (lf 132506789404873) (lf 12214255644)) (node (lf 46732801122323) (lf 113812943986823) (lf 13872496542763149099064) (lf 827456)) (node (lf 30239724216359) (lf 62127843385361) (lf 3473719) (lf 30239724216359)) (node (lf 26941189316623) (lf 14564384969) (lf 3342701) (lf 26941189316623))) (node (node (lf 11476787339) (lf 136351858475188) (lf 1941613) (lf 524323)) (node (lf 14429905047) (lf 14027399367) (lf 16443482301) (lf 117661569302606)) (node (lf 127005875298439) (lf 63227757748243) (lf 3195205) (lf 127005875298439)) (node (lf 62126769446959) (lf 6376087639) (lf 3375481) (lf 62126769446959))) (node (node (lf 43433863553039) (lf 35738221977629) (lf 13577312604388730732592) (lf 1335410)) (node (lf 6107127819) (lf 13826089098) (lf 3514795) (lf 136353804124246)) (node (lf 12416589993) (lf 14564368533) (lf 3408215) (lf 12416589993)) (node (lf 63225475784723) (lf 893029) (lf 1335312) (lf 63225475784723)))) (node (node (node (lf 1335443) (lf 1499191) (lf 1908841) (lf 548888)) (node (lf 5570256915) (lf 1876181) (lf 66528306159669) (lf 12214550582)) (node (lf 10773348927599370633250) (lf 114912858300559) (lf 3391789) (lf 15435972710)) (node (lf 7315365933) (lf 118761685926086) (lf 3211625) (lf 7315365933))) (node (node (lf 22541666230281) (lf 35737953558553) (lf 136905372803273) (lf 737308)) (node (lf 14228553877) (lf 127008023044231) (lf 136904835801273) (lf 16107044928)) (node (lf 56628540203047) (lf 132505178595529) (lf 3391803) (lf 56628540203047)) (node (lf 1360112928808026126) (lf 16711885001) (lf 3457393) (lf 1360112928808026126))) (node (node (lf 13624500363) (lf 4093992987) (lf 13429720636300764741676) (lf 13825761358)) (node (lf 48929945329673) (lf 15638077641) (lf 8658034801) (lf 126457662455886)) (node (lf 8486322024707295297670) (lf 14363033811) (lf 3342661) (lf 8486322024707295297670)) (node (lf 62126769446953) (lf 1810649) (lf 3187075) (lf 62126769446953))) (node (node (lf 11745222791) (lf 1441187618913452080) (lf 132507057856689) (lf 11677466670)) (node (lf 10478020865789331144716) (lf 7315529805) (lf 3457297) (lf 868442)) (node (lf 8560118009301034123400) (lf 52232775721043) (lf 3539287) (lf 8560118009301034123400)) (node (lf 100617462112403) (lf 1941733) (lf 548880) (lf 100617462112403)))) (node (node (node (lf 4764852231) (lf 1396146674501828630) (lf 66527500754985) (lf 827416)) (node (lf 12013707411) (lf 56630151028807) (lf 16712114357) (lf 12214681654)) (node (lf 1417385) (lf 936862535504150670) (lf 3457327) (lf 16643981418)) (node (lf 15906218155) (lf 118211594469526) (lf 3359083) (lf 15906218155))) (node (node (lf 1138699) (lf 66524816023605) (lf 9150634525732254580904) (lf 868380)) (node (lf 30238247673863) (lf 1035945575462789254) (lf 136904768684216) (lf 14362001475)) (node (lf 88859811084653856798556166) (lf 1080978823360118984) (lf 3350935) (lf 88859811084653856798556166)) (node (lf 96768768688294) (lf 12765570287955625000986) (lf 3424627) (lf 96768768688294))) (node (node (lf 42333143965709) (lf 172627352436762) (lf 132507057627309) (lf 1335386)) (node (lf 10330573028832560971784) (lf 50033081294923) (lf 3187075) (lf 136353267253326)) (node (lf 7046766631) (lf 7852433491) (lf 3408207) (lf 7046766631)) (node (lf 97318457409704) (lf 1859683) (lf 3383707) (lf 97318457409704))) (node (node (lf 927837190347636870) (lf 1441222253865271344) (lf 132506990543024) (lf 11677679662)) (node (lf 1269911) (lf 15906480331) (lf 3522841) (lf 15435874405)) (node (lf 7181017131) (lf 52232775720983) (lf 3473755) (lf 7181017131)) (node (lf 7852171315) (lf 56631493189671) (lf 1875984) (lf 7852171315))))) (node (node (node (node (lf 548871) (lf 12416622771) (lf 128108608413863) (lf 16643981328)) (node (lf 10035389090457605734408) (lf 630857) (lf 63228563054643) (lf 131953073193006)) (node (lf 352291) (lf 8707854109071898132620) (lf 3195173) (lf 16108003440)) (node (lf 96218878664843) (lf 12617996333166656897094) (lf 3162467) (lf 96218878664843))) (node (node (lf 10134610055) (lf 101167352135846) (lf 108807751456828358694338600) (lf 933912)) (node (lf 14161436819) (lf 98530627489893313900199942) (lf 13872528070710125199448) (lf 13825065024)) (node (lf 1876149) (lf 44535523123217) (lf 3359031) (lf 1876149)) (node (lf 8707709976289488486540) (lf 66526426865689) (lf 3539307) (lf 8707709976289488486540))) (node (node (lf 10403029131) (lf 136901614297269) (lf 1630362445917470762) (lf 11678277678)) (node (lf 118209782145171) (lf 7047028807) (lf 1941725) (lf 16107044931)) (node (lf 100617059360903) (lf 63227623530515) (lf 3522881) (lf 100617059360903)) (node (lf 35737416622125) (lf 51133398229021) (lf 3309941) (lf 35737416622125))) (node (node (lf 43431850270731) (lf 4362575901) (lf 62129722695729) (lf 1335402)) (node (lf 50029725442059) (lf 113813212455051) (lf 3416479) (lf 14362165334)) (node (lf 11879653543) (lf 16443416787) (lf 3277139) (lf 11879653543)) (node (lf 63225610018867) (lf 1876069) (lf 3539327) (lf 63225610018867)))) (node (node (node (lf 1335431) (lf 12416622741) (lf 1044962122311188646) (lf 11677319192)) (node (lf 3422740499) (lf 1876169) (lf 1666395090623021106) (lf 12214362166)) (node (lf 1400995) (lf 12322848423588720590862) (lf 3326245) (lf 16644874360)) (node (lf 3020251149) (lf 119311441748167) (lf 3457383) (lf 3020251149))) (node (node (lf 13355901063) (lf 1515577) (lf 132506789404841) (lf 524316)) (node (lf 29139004497941) (lf 127008023060679) (lf 13872528070709319761976) (lf 1876032)) (node (lf 56628003282983) (lf 14027448525) (lf 3506487) (lf 56628003282983)) (node (lf 1360113478899417126) (lf 16711885015) (lf 3285391) (lf 1360113478899417126))) (node (node (lf 13624270987) (lf 136351858475176) (lf 62129722712141) (lf 1335360)) (node (lf 118209782145159) (lf 14564270279) (lf 134156258083004) (lf 13825163342)) (node (lf 6715398561535624495238) (lf 63228026183699) (lf 3227973) (lf 6715398561535624495238)) (node (lf 62125695688721) (lf 6376087631) (lf 3424633) (lf 62125695688721))) (node (node (lf 11745222795) (lf 35738221912093) (lf 13577380161132188794928) (lf 16643981347)) (node (lf 10403070090) (lf 1679437) (lf 3547567) (lf 827482)) (node (lf 15637815465) (lf 16443482325) (lf 3424599) (lf 15637815465)) (node (lf 7717969971) (lf 958565) (lf 11677319184) (lf 7717969971)))) (node (node (node (lf 89070240874630) (lf 31339772796967) (lf 66528037642343) (lf 13825064984)) (node (lf 82814444134824463330082835) (lf 125358554317000) (lf 66528305913909) (lf 12214640694)) (node (lf 1384611) (lf 114912858267791) (lf 3359023) (lf 136354877866086)) (node (lf 90673421238059478307651596) (lf 972895731106496662) (lf 3228009) (lf 90673421238059478307651596))) (node (node (lf 40133852274697) (lf 66524816023607) (lf 136905372803241) (lf 827420)) (node (lf 1237015) (lf 1035945575865450695) (lf 136905574121688) (lf 933952)) (node (lf 56628003266567) (lf 16174948559) (lf 3473723) (lf 56628003266567)) (node (lf 97318524510351) (lf 1117012018962530504) (lf 3482023) (lf 97318524510351))) (node (node (lf 7453250302387237781643) (lf 3422904347) (lf 13429734148748914294828) (lf 14362001443)) (node (lf 10330428896601853558792) (lf 15638143177) (lf 8658034753) (lf 13825294414)) (node (lf 1384489) (lf 14228807826) (lf 3162439) (lf 1384489)) (node (lf 62126769446929) (lf 1810641) (lf 3219847) (lf 62126769446929))) (node (node (lf 13892706439) (lf 11806492703664571351088) (lf 132506789224625) (lf 11677491246)) (node (lf 10478164998020038606868) (lf 7315628109) (lf 3522833) (lf 16107044954)) (node (lf 1400875) (lf 48934106587207) (lf 3359067) (lf 1400875)) (node (lf 98968060313746) (lf 2007269) (lf 13825064976) (lf 98968060313746)))) (node (node (node (lf 2617434119) (lf 1396146674501730326) (lf 66528037642313) (lf 1875992)) (node (lf 12013723795) (lf 56630687948871) (lf 1117027413064843444) (lf 131953610063926)) (node (lf 1482921) (lf 114363102478478) (lf 3506479) (lf 16107061360)) (node (lf 12685025453) (lf 1777753) (lf 3391851) (lf 12685025453))) (node (node (lf 1812062219) (lf 35737953443865) (lf 9150666052578913616040) (lf 16107044892)) (node (lf 47830433718279) (lf 1035945575865442438) (lf 1121530463204868280) (lf 737347)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3375425) (lf 88859811120682653817520134)) (node (lf 96768768688270) (lf 12765570287955624935450) (lf 3473779) (lf 96768768688270))) (node (node (lf 11543879818) (lf 172626681348122) (lf 1080994217999302828) (lf 1876131)) (node (lf 1269787) (lf 58829979639883) (lf 3195139) (lf 14362034262)) (node (lf 3825606697) (lf 7852499029) (lf 3440975) (lf 3825606697)) (node (lf 131953275027628) (lf 63229100089443) (lf 3408255) (lf 131953275027628))) (node (node (lf 44531361898509) (lf 581699) (lf 132506722107568) (lf 11677769774)) (node (lf 1269903) (lf 14832771277) (lf 3375389) (lf 15436914790)) (node (lf 3154468875) (lf 48934106488855) (lf 3490139) (lf 3154468875)) (node (lf 4094107701) (lf 1612345848116297798) (lf 15435874320) (lf 4094107701))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685058227) (lf 127008828350631) (lf 229400)) (node (lf 1204243) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 11677876270)) (node (lf 417827) (lf 1695823) (lf 3227941) (lf 933989)) (node (lf 94569476931722) (lf 12617996333166656897046) (lf 3359079) (lf 94569476931722))) (node (node (lf 11208351879) (lf 101167352135830) (lf 108807751488355205353373736) (lf 16643981336)) (node (lf 7748434236364146507923) (lf 118211393167559) (lf 13872528070710125199416) (lf 14362001472)) (node (lf 1026919682631073954) (lf 62127843434513) (lf 3408183) (lf 1026919682631073954)) (node (lf 1433647) (lf 14564384981) (lf 3178861) (lf 1433647))) (node (node (lf 13624254603) (lf 136901614297257) (lf 1630362445917274154) (lf 12214255651)) (node (lf 12282159239) (lf 7047094345) (lf 1941693) (lf 933955)) (node (lf 127005875364007) (lf 63228026216531) (lf 3547567) (lf 127005875364007)) (node (lf 35737416622121) (lf 1810645) (lf 3342709) (lf 35737416622121))) (node (node (lf 25839664226311) (lf 4094074909) (lf 13577380161132188991568) (lf 16107044899)) (node (lf 6107144219) (lf 13826097355) (lf 3449251) (lf 131955757547606)) (node (lf 12416524455) (lf 14832836821) (lf 3342675) (lf 12416524455)) (node (lf 3557187603) (lf 827491) (lf 196624) (lf 3557187603)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 127558852591782) (lf 12214255640)) (node (lf 5570224147) (lf 1745101) (lf 2007157) (lf 113261912113206)) (node (lf 1466531) (lf 12322848423038629232654) (lf 3162407) (lf 15435907174)) (node (lf 7315234859) (lf 119311441649815) (lf 3506535) (lf 7315234859))) (node (node (lf 13356032135) (lf 35737953558581) (lf 136904835915977) (lf 13825064988)) (node (lf 46731190542357) (lf 127008023109831) (lf 136905641238745) (lf 15435874368)) (node (lf 56628540153895) (lf 132505178595533) (lf 3522871) (lf 56628540153895)) (node (lf 1360113478899417102) (lf 136903762043081) (lf 3375473) (lf 1360113478899417102))) (node (node (lf 11476885643) (lf 136351858458792) (lf 62129722712109) (lf 548899)) (node (lf 963870385950048390) (lf 15638012103) (lf 1056863) (lf 13825253454)) (node (lf 8486285992611741450374) (lf 102157552558725185994768402) (lf 3260741) (lf 8486285992611741450374)) (node (lf 62126769446957) (lf 6376054863) (lf 3449251) (lf 62126769446957))) (node (node (lf 13892706443) (lf 12685050028) (lf 13577380161131920359472) (lf 16644333688)) (node (lf 51131384569877) (lf 5436448843) (lf 3383707) (lf 1876058)) (node (lf 12416524425) (lf 9003002018649834406036) (lf 3473751) (lf 12416524425)) (node (lf 7717937171) (lf 1876195) (lf 12214255632) (lf 7717937171)))) (node (node (node (lf 1543626759) (lf 31339772698647) (lf 62129454243913) (lf 14362001432)) (node (lf 10134659219) (lf 1630279) (lf 13724918087123332661300) (lf 15369420854)) (node (lf 1417379) (lf 113813078204559) (lf 3408175) (lf 16107044970)) (node (lf 11879686315) (lf 118761685926038) (lf 3309929) (lf 11879686315))) (node (node (lf 11275411590) (lf 66524279136281) (lf 136904835670185) (lf 1875996)) (node (lf 30238247673875) (lf 963883583378350214) (lf 136905574121656) (lf 16643981376)) (node (lf 56628540137479) (lf 16174948557) (lf 3506491) (lf 56628540137479)) (node (lf 97318524477583) (lf 50033349713947) (lf 3359091) (lf 97318524477583))) (node (node (lf 15944059559947) (lf 172627352502314) (lf 16175177933) (lf 14362632278)) (node (lf 10330573028832560988180) (lf 8560262142083443769480) (lf 8657969217) (lf 131955220676686)) (node (lf 3288670247) (lf 14363025554) (lf 3211591) (lf 3288670247)) (node (lf 132503030849709) (lf 1777873) (lf 3416479) (lf 132503030849709))) (node (node (lf 113811198697607) (lf 1441222253865304120) (lf 132506990739664) (lf 113261375242286)) (node (lf 10478164998020038606860) (lf 14027432139) (lf 3522835) (lf 933978)) (node (lf 3154485291) (lf 48934106587159) (lf 3391835) (lf 3154485291)) (node (lf 1482805) (lf 1892455) (lf 14362001424) (lf 1482805)))) (node (node (node (lf 4764917767) (lf 1396146124410372118) (lf 66528037642281) (lf 15435874328)) (node (lf 14161207443) (lf 47834057990151) (lf 2039929) (lf 12214747190)) (node (lf 1876137) (lf 114363102445710) (lf 3522863) (lf 136355548954736)) (node (lf 11879686285) (lf 48934106603545) (lf 3441003) (lf 11879686285))) (node (node (lf 2885804043) (lf 66524816023593) (lf 59930565173291) (lf 933916)) (node (lf 47832447000599) (lf 1646665) (lf 2007277) (lf 827459)) (node (lf 100617059377319) (lf 50033618231379) (lf 3408193) (lf 100617059377319)) (node (lf 96768768655502) (lf 12765570287405265141786) (lf 3506547) (lf 96768768655502))) (node (node (lf 13691363466) (lf 1548349) (lf 1974385) (lf 15435874339)) (node (lf 1946378259) (lf 50033081278475) (lf 3293443) (lf 14362124374)) (node (lf 7046832169) (lf 102762974726248130400632852) (lf 3457359) (lf 7046832169)) (node (lf 131953275027624) (lf 106993846205060452603936802) (lf 3441023) (lf 131953275027624))) (node (node (lf 44531361882121) (lf 614467) (lf 1085497268139327664) (lf 15369355310)) (node (lf 1237135) (lf 15906513101) (lf 3391773) (lf 868453)) (node (lf 7181033515) (lf 52232641470487) (lf 3539291) (lf 7181033515)) (node (lf 7852204085) (lf 1612345848116297766) (lf 868368) (lf 7852204085))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 127558852821190) (lf 286744)) (node (lf 3422724115) (lf 1679561) (lf 1666395641519816754) (lf 136351119769646)) (node (lf 811043) (lf 12322848423588720623686) (lf 3260709) (lf 1876082)) (node (lf 1417261) (lf 12617996333166656798742) (lf 3408231) (lf 1417261))) (node (node (lf 13355835527) (lf 101167352037526) (lf 136905372803303) (lf 11677319196)) (node (lf 15944596496403) (lf 127007486189767) (lf 13872528070710125068344) (lf 737344)) (node (lf 1368103) (lf 62127843418129) (lf 3424567) (lf 1368103)) (node (lf 26941189349415) (lf 136903762043093) (lf 3244397) (lf 26941189349415))) (node (node (lf 10403045515) (lf 101717040857256) (lf 1630361895557480490) (lf 12215148598)) (node (lf 14429642887) (lf 7047028745) (lf 16443613405) (lf 16643981379)) (node (lf 127005338427527) (lf 50033618214931) (lf 3178821) (lf 127005338427527)) (node (lf 35737416622097) (lf 1810637) (lf 3252619) (lf 35737416622097))) (node (node (lf 43431850270727) (lf 4094009373) (lf 13577380161132188991536) (lf 16107462768)) (node (lf 6107127827) (lf 13691871370) (lf 3482023) (lf 14362230870)) (node (lf 15637749927) (lf 16443449557) (lf 3391829) (lf 15637749927)) (node (lf 7717953587) (lf 860261) (lf 229392) (lf 7717953587)))) (node (node (node (lf 1335435) (lf 12685058197) (lf 127008761233574) (lf 524312)) (node (lf 3422773267) (lf 1876173) (lf 66528306159701) (lf 117659958689846)) (node (lf 1859747) (lf 114912858300615) (lf 3211559) (lf 131956831289446)) (node (lf 7315267629) (lf 118211661586583) (lf 3539303) (lf 7315267629))) (node (node (lf 13745036271623) (lf 35737953558569) (lf 136904835915945) (lf 14362001436)) (node (lf 12080816274) (lf 118211393151111) (lf 136905641238713) (lf 868416)) (node (lf 30239724199943) (lf 14027448521) (lf 3359035) (lf 30239724199943)) (node (lf 1360113478899384334) (lf 16711885013) (lf 3441009) (lf 1360113478899384334))) (node (node (lf 13624369291) (lf 4094058539) (lf 62129722466349) (lf 13825064995)) (node (lf 31337759301653) (lf 14564335817) (lf 25636634718) (lf 15369617486)) (node (lf 8486322021408760414342) (lf 118211795902611) (lf 3293509) (lf 8486322021408760414342)) (node (lf 35737416572945) (lf 14832836817) (lf 3539321) (lf 35737416572945))) (node (node (lf 113811198697611) (lf 35738222010417) (lf 132507057856721) (lf 100067235512366)) (node (lf 51131384569869) (lf 7315497035) (lf 3375377) (lf 15435874394)) (node (lf 15637881001) (lf 1761367) (lf 3490135) (lf 15637881001)) (node (lf 92487031301390908245950482) (lf 1908965) (lf 524304) (lf 92487031301390908245950482)))) (node (node (node (lf 2617368583) (lf 1396146674501828646) (lf 62129454243881) (lf 737304)) (node (lf 10403094675) (lf 47834058006599) (lf 16712114389) (lf 126456051843126)) (node (lf 1482915) (lf 114363102478534) (lf 3440943) (lf 933994)) (node (lf 12684992683) (lf 118761685827734) (lf 3342697) (lf 12684992683))) (node (node (lf 13422895238) (lf 35737953542169) (lf 8855486620552901755048) (lf 15435874332)) (node (lf 47830433718291) (lf 1035941177416278150) (lf 136905573990584) (lf 13825065027)) (node (lf 88858040197222780681601030) (lf 16174948553) (lf 3522875) (lf 88858040197222780681601030)) (node (lf 96218744414351) (lf 12765570287955625001034) (lf 3391859) (lf 96218744414351))) (node (node (lf 24740957921293) (lf 172627352502298) (lf 16175177901) (lf 737315)) (node (lf 10330573028832560988168) (lf 1663051) (lf 3162371) (lf 13825359950)) (node (lf 3825541159) (lf 1744981) (lf 3359055) (lf 3825541159)) (node (lf 132503030849705) (lf 14765719760) (lf 3359103) (lf 132503030849705))) (node (node (lf 13892968591) (lf 1441222253865304112) (lf 132506990739632) (lf 117659421818926)) (node (lf 10478164998020038557708) (lf 14832738507) (lf 3424537) (lf 16643981402)) (node (lf 58827026571307) (lf 52232775721031) (lf 3440987) (lf 58827026571307)) (node (lf 3557187605) (lf 57731273252903) (lf 737296) (lf 3557187605)))) (node (node (node (lf 4765048839) (lf 101717107859607) (lf 62129453998121) (lf 868376)) (node (lf 12013756563) (lf 56630151012359) (lf 66528306077753) (lf 136351656640566)) (node (lf 1482925) (lf 113813011087502) (lf 3162419) (lf 16643981426)) (node (lf 15906250925) (lf 48934106505241) (lf 3457387) (lf 15906250925))) (node (node (lf 5033287691) (lf 66524816023577) (lf 58830516477995) (lf 16643981340)) (node (lf 12282159251) (lf 5436416071) (lf 2007261) (lf 15435874371)) (node (lf 127005338443943) (lf 63227757764691) (lf 3440961) (lf 127005338443943)) (node (lf 96218677297294) (lf 1810525) (lf 3178869) (lf 96218677297294))) (node (node (lf 1171471) (lf 4362575925) (lf 70926084186217) (lf 15436374118)) (node (lf 50029725442067) (lf 58829174300683) (lf 3326211) (lf 15369683030)) (node (lf 7046897705) (lf 14564368595) (lf 3490127) (lf 7046897705)) (node (lf 131953275011240) (lf 126459139874978) (lf 3473791) (lf 131953275011240))) (node (node (lf 10035244958226898321416) (lf 680003) (lf 64329148555347) (lf 126455514972206)) (node (lf 10335993998) (lf 14027432077) (lf 3522845) (lf 1876074)) (node (lf 58827026554891) (lf 47834326425623) (lf 3318163) (lf 58827026554891)) (node (lf 7852236853) (lf 1612345848116068390) (lf 16107044880) (lf 7852236853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c860e581d30ce1 0x1c842f581c90bdd 0x9ec14083fa8bd7 0x1c8e11f86208e43) (w 0x1c96080810707f9 0xc6a393c2cf0525 0x180a394c31f0592 0x17ac236472b83a6)) (q (w 0x1cbe2ec85848e5b 0x14ea398c5cd0a2d 0x13ac2a147338bb2 0x1cd62e685ca8a87) (w 0x74c13c47378a7e 0x1cee2ec85128e73 0x133a39ec4130945 0x172239fc4ed0bae))) (q (q (w 0x17642eb47418bb2 0x1d1639785c88e87 0x162a3a3c5d90a5d 0x1d2e200874989ce) (w 0x1d0e26787430b91 0x1ccc289473d8e7a 0x1d063a085228a27 0x10ea3a6c22b0449)) (q (w 0x8c18e474f82ce 0x1d4e17a87268ea3 0xb8c0094755863a 0x1d5e15282af0526) (w 0x175c3acc5d90b59 0x1d76267846d0eb7 0x114428285c70b4d 0x4c40d544518222)))) (q (q (q (w 0x1d7e11f861c8a0b 0x9e23b0c73b0b59 0x178426747638392 0x1d9e131863a8ecb) (w 0x6f23b4c0b30449 0x1d5418f476b80ee 0x1db6209872c8eab 0x11b23b7c17d0359)) (q (w 0x174428f44a18942 0x7be08881ef0a02 0x85a28fc0c901fd 0xbf423b47718466) (w 0xb3c1cb477388f6 0x1d642c247758592 0xadc19682928eef 0x1d1c29d47798592))) (q (q (w 0x1df621384768ef7 0x10223bfc35f0ea5 0x19540094781828a 0x19bc03b868c8f07) (w 0x1e162d9855c8cdf 0x146c2afc5810abd 0x1e1e27285268a37 0x14d22b9c5d90ae5)) (q (w 0x1754298453589d2 0x14d629a857a8f13 0x4a32cc6590025 0x13842a8478b8c96) (w 0xc5a3c6c50b050a 0x1774267478f855a 0x1e461e282928bbb 0x1dc3654793878e))))) (q (q (q (q (w 0xf3436d47958cf2 0x139c28c47978796 0x1e662a081af0a33 0x1a8c3cdc32b0525) (w 0xf24348479d8d56 0xf24376479f8d1e 0x196c00947a18dbe 0x1764291465b8526)) (q (w 0x1d063a0821a8f47 0x14ea3d2c737094d 0x1ea610d87a78f46 0x15aa274c4e90a55) (w 0x191c009456b8b9a 0x1476275851c8c8f 0x8a23d5c56b0ab5 0x1dc0dd47ad828a))) (q (q (w 0x1b7c32a81248f5f 0x444270850a8cab 0x142e036878a89c3 0x1ec6084810d0451) (w 0x1a8a3d9c06b01fd 0x1dc07f450b8a16 0x1ede3c485248f6b 0x15d23dcc79904ed)) (q (w 0x1eee2b485758baa 0x1e4c149833507ad 0x12dc25c84970862 0x1efe26986e88f7b) (w 0x1f0626884d50d69 0x15b23e1c45508f1 0x1f1e1ff87c58e92 0x156a398c7310a4d)))) (q (q (q (w 0xcac18d47c98b9a 0x4c149806f05c6 0x1f360a281be8f97 0xc7418d82b900a2) (w 0xd1437747cf80de 0x175a3e9c7110fa3 0x175e26782770e66 0x18f2399c2630c6d)) (q (w 0xd1435947d584c6 0x104c1ff47d78d4e 0x190e32180128fb3 0x4a3d8c7b10025) (w 0x1de423d46518ca2 0x1f6e1a783948ef3 0x10e23eec1090299 0x1f7e23c847705a2))) (q (q (w 0x12d22f0c5810bc1 0x16c23f0c3ef07e6 0x17642cc47e389ce 0x13b429782588b33) (w 0x92c08d82488fcb 0x92e0e382788493 0x13340e3879904f1 0x1f9e3b084668f33)) (q (w 0xb9a2dcc5cd0b71 0xc7418f87e985ea 0x16d62ec85b48fd7 0x1bba2ecc16903b1) (w 0x12aa3f6c6910262 0x30400947ef8b92 0xc8418e47f1818e 0x1fd629d82748fe7)))))) (q (q (q (q (q (w 0x1fde13a877b04ad 0x5f40d88731042d 0x174426b473183d6 0x44400285010ff3) (w 0x1ff60bb817f0ff7 0x16da3ffc48f094d 0x70423c48018baa 0x20160be81b09007)) (q (w 0x16de2db85d50b0d 0x201e38c82330d5d 0x9da404c2310c29 0x12405c1ad0a26) (w 0xae226bc4d909ae 0xac18e44d98592 0xc7c26c831a901b 0x203e0ca818489b3))) (q (q (w 0x204629885d50a29 0x1892409c23f0c29 0x1a1a40ac2310466 0x4c410d481782fa) (w 0x206e19882929033 0x14da40ec1eb04b5 0x8d430b44eb89d6 0x207e05980fe8a6f)) (q (w 0xf7a410c1310801 0x14a21efc10f07da 0x5cc12c482389ce 0x209627681bf0a5e) (w 0x9e23b0c761035d 0x104c3f748278466 0x20a620984aa8fdf 0x15022abc7590aad)))) (q (q (q (w 0x5cc0df475989ce 0x98c3fb482b824e 0x1d642d847f7899a 0x85a3acc2790b63) (w 0x7ac3fb47b78f6e 0x20be0f5848a905b 0x862418c3670935 0x1cc2419c2750f4e)) (q (w 0x16cc2cf47318262 0x111c41bc533106b 0x66c0dd481d903a 0x58c0dd4839832e) (w 0x162a41ec14f1077 0x7ac12b48239046 0x21060be8444907f 0x1494421c5d50b35))) (q (q (w 0x96441b8442908b 0x211e198831c906f 0x11d2424c4eb04a9 0x112423a484b8852) (w 0x213e19983d6909b 0x17fa39cc4cd0e71 0x12aa428c683038e 0x72442848538742)) (q (w 0x17ac4284855834a 0x20a6266882890a3 0x11b435a84110965 0x8d435a48578eda) (w 0x1cc01480fe90b3 0x1a941e486a690b7 0xa941d2829290bb 0xada42fc399072a))))) (q (q (q (q (w 0xe641ca88618596 0x21961e586a690c7 0xc541cc48678d46 0x21a604f80a301fe) (w 0x21ae1d482a5072d 0xd841eb830f072d 0x21ac42f829306be 0x82410684ca90db)) (q (w 0x21a41128165049a 0xb8c1eb80130756 0x21b419582f705f2 0x219c064864b0d56) (w 0x9418e486f90ba 0xe5c1cc835f0ea6 0x21bc014885d005a 0x1d4e43286a30d56))) (q (q (w 0x219c0168025063e 0x21c62e6858890df 0x104c22487e7035d 0x16c35883030bd6) (w 0x4640b181670ee6 0x1dc1e886710fba 0x133407f805f00da 0xcac4378753024e)) (q (w 0xab435686ab10be 0x1ad443286a30732 0x217406483950756 0x1f740b282248fcf) (w 0x142c03b809f10e7 0x1f9c18d80c90d46 0xe6442f82ad0656 0x1a8c43787530d56)))) (q (q (q (w 0x1f9e42e80c910ca 0x59443ac1f30449 0x28432587dd0236 0x2174064886f0fce) (w 0x47c126887490ef 0xccc21b81df0966 0x6ec18d83a506c6 0x1aac43b813d0f96)) (q (w 0x192c351886b0ea6 0x284285878b009a 0x324432886f0fce 0xab418f47cb90ba) (w 0x28428587cb10eb 0x1a8c437875310ba 0x5323e5c7e710ca 0x1e7411281650f1e))) (q (q (w 0x142c03b834f0146 0x21ac3f387cb01fe 0x1d4c42e864b0192 0x53643286a310de) (w 0x1d4e351832f0f39 0x8d420987410949 0x12e41b686b5091a 0x46c0b28167015e)) (q (w 0xab430786ad029e 0x217c1c880b30182 0x49c32586ab099a 0x21741d2814d0d12) (w 0x1e76026883a8e83 0xccc35883d30e81 0x1d0619583050ea6 0x1d04014802d0725))))))) (q (q (q (q (q (q (w 0xc1442e8753074a 0xa401683988e83 0x1f9e1b282928f97 0xc5c03b82ad02a1) (w 0x217432587cb0636 0xc6a3a0c741029a 0x1d04433486f80ee 0x21bc03981508e83)) (q (w 0x1a8c3a9831b0f1e 0x217432586a70796 0x1cc2854877829a 0x1e7407f450b8d46) (w 0xe3c3c58151029e 0x142c18f802d055a 0xd3c35383cb0d46 0x53442e864b10ee))) (q (q (w 0x1440c247418e82 0x58c3a0864b0376 0xab40a8814f0232 0xb40a6885d0c96) (w 0x20f641e81508f3b 0x219a3cec79d10cd 0x1e763a0879d062a 0x52c0b383e1080d)) (q (w 0x1a9c1e586a300ee 0x192c3ce814d0d56 0x54403b886690ef 0x5460a6864b10ee) (w 0x1d4c1a783a50725 0x1a9c1e586a3063a 0x5443ce885d0fe2 0xc721c9c64b0026)))) (q (q (q (w 0x21943518877865e 0x77a43cc1510f3a 0x6ec123887b823e 0x59c21d814b096e) (w 0xe441b183e1080e 0x1d4c19983a5107a 0x192c3558305063a 0x5443ce814d10ba)) (q (w 0x1d041c9887900a2 0xe5a0a6c8650d46 0x1aac3e581518efe 0xa43ce874110ba) (w 0x10f42334393829a 0xc723a0c1ab07fa 0x534012879d0726 0x6fc338414d90ce))) (q (q (w 0x11e40b584388727 0xe64352477f88ea 0x1a9c07583c90142 0xf6c40e479d809e) (w 0x1ab411486890d66 0xf2404f86a5055a 0xb5c0a686a701d6 0x1e74174804f01b6)) (q (w 0xa4a3cec04f0d5e 0xe4a3e5c3a50752 0x5343ce817302fa 0x89c34443938d5e) (w 0x3fa3cec22b046a 0xccc23c43938726 0x11240e081cb0d62 0x166c28b84450356))))) (q (q (q (q (w 0x149429384e309ca 0x166e1d8829289c7 0x1a2420787310d59 0x1e7411486b307c2) (w 0xeac30786b510d2 0x1aac17b83d70d5e 0xc5402f814d0c96 0x142c1e486a50622)) (q (w 0xe4c03b8671060a 0x1a9c1e486a510da 0x112440143118d56 0x200e0f082288727) (w 0x219a40ec1190499 0x1f2c1cb43118622 0xd3c3a98316907b 0xf24352831f0a16))) (q (q (w 0x1a9c1e586a30622 0x1a9c1e486a50732 0x1ac42e4882890cf 0x5bc297847b09da) (w 0x784126825b02d2 0x1a24114822703e2 0x1abc072817d0e62 0x19c402f850b0d66)) (q (w 0x1a8c3c786ad10de 0xc441e486a50796 0x183c35a879d0c56 0xe6c1d5831b029a) (w 0x1a941e586a307ae 0xc4618886a70792 0xc4443586ab0f25 0xf2c35183c90d4a)))) (q (q (q (w 0x4640ed43118d4e 0x133442b41db83ba 0x10440b841dd8bd6 0x4c410b83ff0456) (w 0x7cc114868903d6 0xa540a6864b0236 0x1aba0b8c6b310ce 0x104c1fd852f87b6)) (q (w 0x5c421b84b30d6a 0x16b427685230b0a 0xa54355803703ba 0x1ab435882c90642) (w 0x6fc0ed86710d66 0xc4c3258013009a 0xc44199814d10ce 0x217c1a7836301fe))) (q (q (w 0x1aac15682af074a 0xcac43383130ea6 0x219442e83110d46 0x5c629786ac806f) (w 0x138a0eec169048d 0x2cc11a821b02fa 0x86a188c131006e 0x104411583ff1046)) (q (w 0xc4435a84b3096e 0x1abc1b586710262 0xb5c0288757037e 0x1a24059814d0636) (w 0x142c2f7860f0192 0xdc32587f10182 0x1a8c15686ad052a 0x1a9c1eb86ab0796)))))) (q (q (q (q (q (w 0x145c2c587408623 0x13b427284e70b5a 0x86c29185270a52 0x4c426682350826) (w 0x1a8c188831c8627 0x1a9c06083cb0a16 0xb8c18c4311806e 0x1aac188838d0f96)) (q (w 0x142c32587f10d46 0xdc35380c10796 0x12dc0b784368623 0xc4c35a84e38966) (w 0x19c42f5840f0d5a 0x1440df86af07c2 0x2cc0a6864b0d56 0xccc358832f006e))) (q (q (w 0x1fc41c88363063e 0x1a24060850b0c96 0xe9401b860f0192 0xf2c35183110ea6) (w 0x1ddc1ff44e78d4e 0x12ca276c4cd08da 0x148e2088517892e 0x5ac25c44ed89da)) (q (w 0x6fc0c181df02d2 0x4c42764527837a 0x53429386710bd6 0x72c18944ed8d62) (w 0x172c24684a48627 0xf4c05784e506da 0x77c236811b0b5e 0x6f40df81830382)))) (q (q (q (w 0x8d420983130ce2 0x53426684ed0d6a 0x183c28580370166 0x1ac42f787530642) (w 0x1abc1e586a30666 0xa541c782ad0d5a 0xc443a983a509ce 0x3243f880c10d12)) (q (w 0x192c35383cb0d46 0x1e6a01bc85d006e 0x1dc18f414d865e 0xc4e19983168623) (w 0x139632c83c90f05 0x4a273c8730451 0xf2c37644ed8c12 0x1fe42a3450b8d9e))) (q (q (w 0xbc297c285000a 0x35c05680a70066 0xf2c37b403381aa 0x44c00945478db2) (w 0x19641e586508227 0x162e19b82928b0b 0x16be34883cb0d19 0x172e30983cb0c2d)) (q (w 0x1e5c36583c90d91 0x192e15c83188c13 0x18ba398c78d0221 0x1bba3a0c6db01ca) (w 0x19e23abc6e10792 0x185a3bbc6770792 0x1bca3c6c6150792 0x3323cdc6e50792))))) (q (q (q (q (w 0x5bc25b479d813a 0x1e9c13c47f18966 0x10141ef47a78432 0x10160f8822487bf) (w 0xedc3fcc5750bb5 0x90406b4823899e 0xb7429742418062 0xeac1ca42d985b2)) (q (w 0x134c3d2827485bb 0x111c129848a8f4b 0x2176213847a90af 0xcf61a3833d0a5d) (w 0x12ac0e0841108f5 0x166a432c23f04f2 0xcd42c5459b875e 0x167c2d985788b17))) (q (q (w 0xe622cfc447076e 0x20ec0df4867855a 0x13c023831a9077 0x13a6274856e90d3) (w 0x10ac204486d8432 0x58c3ee48738282 0x133c2f0856e90f3 0x176e2ed84ce8bc3)) (q (w 0xf5a2a8c5510509 0x1b407f487d8642 0x220623784b290ff 0xc1a2b7c5810add) (w 0x13ac2f148838642 0x14b2442c4cf04b6 0x8642f1852d8a8a 0x2f411a8887899e)))) (q (q (q (w 0xe4401583949113 0xc6c01383169117 0x177e2ef84ce911b 0xccc446488f8b66) (w 0x222c15b83909123 0xc5c44682b89127 0x225e12284b8912b 0x1f7244cc3ab07ad)) (q (w 0x226e11182250052 0xc0618082fd07ad 0x133a44ec88107ad 0x104c1fd475b8eb6) (w 0x228604e8224913f 0x10bc20481650971 0x22960a084089147 0x152c14248a7885e))) (q (q (w 0x102401682b48a97 0x1d3c20748a9880e 0x17542ed474f880e 0x22ae12c85318a62) (w 0x10da456c4270965 0x153c14248af82ce 0x10040ac84248a9f 0xeac44948b187f6)) (q (w 0x15ee2c0857a9167 0x1622298c53104ad 0x223c2ae45818f92 0x1626190846c8abb) (w 0x1f2626787f90771 0xa6c18347f981ca 0x22d61568390911f 0x8a245bc42708e9)))))))) (q (q (q (q (q (q (q (w 0x8c413c48b9805a 0x22f6190876c9177 0x52a0f9c10d03e5 0xfcc24d414b8212) (w 0xf8608783e08937 0x53a0c2c10b0309 0xfc422d414f8212 0x10de1f7843688b7)) (q (w 0x10e221dc3ef0875 0xfcc418443987de 0x203e085880e9063 0x108a210c3e70841) (w 0xf9c212442387ce 0x12561f58494884b 0x114a09bc101026d 0x9fc1a6445387d2))) (q (q (w 0x4ee080813a869b 0xa8a09cc1010271 0x41c1ee42a384f6 0x7be08281ee87bb) (w 0xb623fec1030ff9 0x9fc19e42d984fa 0x1ef63f087bc867b 0x12293c06b0a4d)) (q (w 0x137c00244dd89ba 0x1626d800489bf 0x442049c4f50125 0x140c08844db8a02) (w 0x1406283811089eb 0x64a088c5090221 0x148410041938a22 0x140e2a482848403)))) (q (q (q (w 0xd72142c54d0509 0x178c267435d8ace 0x13f62ea84fc899f 0x8020c9c5d50325) (w 0x17541ae42018baa 0x13de2e684f686bb 0x13ca278c5b309e1 0x151427c44f38a8a)) (q (w 0x13fe2a284fe89f3 0x160a049c5450125 0x17442a945078ba2 0x14362e8850c8a13) (w 0x13d2002c5d30009 0x174c28144f58ba6 0x14462e385928a07 0x1402290c5c70a95))) (q (q (w 0x16ac14245018b56 0x13762bf84dc850b 0x137a2a2c57f0a9d 0x42400944df8a72) (w 0x45e08b80128213 0x4a087c10f0025 0x434009410b8216 0x45608a8012821b)) (q (w 0x4a29cc65f0025 0x199c00945498cd2 0x153633680128a97 0x4a2a7c6630025) (w 0x2c09240138bd2 0x3e00781248017 0xf72008c0110249 0xf82092c3e50502))))) (q (q (q (q (w 0x13443b643dd87da 0x154e00387ce87c3 0xc5a2b3c7c507f5 0xb6c447457f852a) (w 0x164e2ba85588b07 0x16ae11f80e50fed 0x176a2d9c26304e9 0xb6c41145c78aea)) (q (w 0x2404e84e68b9b 0x174e39f853a8ba3 0xc322eac2510889 0x11543bf45e38f56) (w 0x197e3dd83bc8bd3 0xc5c331c04b05cd 0x17ac2354667863a 0x174c13c46698642))) (q (q (w 0x17660cf85d88cdb 0xef22aec55d0611 0x56c0f7476d8b26 0x9e439b84aa8f9f) (w 0x11d40e084111047 0x5e40f7488f88f2 0x44005864283df 0x49c2064643801e)) (q (w 0xe5a45fc2950822 0x7843a648c18192 0x231642885d69187 0xfec1db857b0b19) (w 0x9d2463c2db0536 0xae418e48c98ba6 0x233602580071197 0x234644a88cf85ce)))) (q (q (q (w 0x4223c8c67d0f21 0x15142ca48d3804a 0x235626f85968b2b 0x20d42b644218842) (w 0xa6c1ed83830882 0x232246bc34505b6 0x8fc3ac48c984c6 0x182c33888bd0bd6)) (q (w 0x19d4427868307ae 0x232431348bd8796 0x2326338860b047e 0x189c33882631189) (w 0x23264648686918b 0x19fc15683dd0e9d 0xe9433a88bd109e 0xa4c33c87770796))) (q (q (w 0x232434387910cfa 0x17662ec8474917b 0x1e4446cc33907ad 0x22f433e8293075e) (w 0x1cfc3fa867091b7 0x236c44084cb04ba 0xf5c24b84b70456 0x1e4433e8293075e)) (q (w 0x16c423648db917a 0x19c42f585b184f2 0x12dc259822b0822 0x213c34188dd892e) (w 0x1e441eb832111b6 0x22f433e8293075e 0x19d41e5867891b7 0xf5c19088dc91bf)))))) (q (q (q (q (q (w 0x237c1d7884f0d06 0xa4c3c888bd11b6 0x28c2e847918cfa 0x22f62dc85768ba3) (w 0x11d246dc0270731 0x19f432148dd8822 0x238627085a88c87 0xe5c1c8809d06a5)) (q (w 0x23961ee840691c7 0x11d2473c2ab080d 0xc32474c2cd0592 0x5614e8387002a) (w 0xe5a475c295080d 0x14442d348ed852a 0x23be27085968a23 0x23c620782cd0811))) (q (q (w 0x9e246ec8dd07f5 0x27c11248f38a76 0x23de14d838291eb 0x23e614482c911c5) (w 0x23ee14482ab11c5 0x171247ec33b0911 0x31c1cb48ff89c2 0x101c016814a9203)) (q (w 0x80c0f949038812 0x524482c229044e 0xe6c25b4907818a 0x8ac13c49098456) (w 0x243621882929217 0x243e1d683a70525 0x239a488c42d080d 0xb2c45448e7885a)))) (q (q (q (w 0xbec3934913880e 0x87c0a542fb86ca 0xe5c205802902ca 0x126412184b486cb) (w 0x17742dc84848817 0xa2414687908e4f 0xbd417b8898922b 0xa6c4718676922f)) (q (w 0x21f43964919852a 0x1cfc2d6867d0f26 0x1044213842d0d06 0x23ac183472d9192) (w 0xd142e683bf10fa 0x1cb434287650abe 0xf74340867905b6 0xa54441889891d7))) (q (q (w 0x19dc47d83650f26 0x19f43b2855f11d6 0x19e434082db07ba 0xd96464872d0972) (w 0x634458851108a5 0x111c16282f108c2 0x210c18383fb0882 0x17742ed855f10e2)) (q (w 0x19fc1ed89190eca 0x1a0416d891506ca 0x19e4464849d0cf6 0xd1447b42c58d0a) (w 0x14ba230c5e106cb 0x189c288c0e30782 0xe0c1de80b7052e 0x15bc2bd8015070a))))) (q (q (q (q (w 0xb6c2e687650abe 0x19dc30583450d02 0xe6c2cd83ab05d6 0x19f43428679058a) (w 0x232432086730cf6 0xb1616b857e802b 0x22522f0c2ad080d 0xfea320c3170596)) (q (w 0x1d441cb467387b6 0x125c271467b855e 0x7e424a472d8512 0xa4a3a8c4850916) (w 0xec3fd4883892e 0xa2415288e29193 0x1556281855491d7 0x23de0e681d109c1))) (q (q (w 0x4b620c812d07f9 0xe523f3c2f70fcd 0xcb440d49198186 0x1e3c331831c9037) (w 0x1d0c2554663855a 0x246e21684b28e87 0xd4a48ec181088d 0x27445a491f86be)) (q (w 0x1d3a490c2ad072e 0x2442491c40705a6 0x58c0a54911854e 0x249e1a28384924b) (w 0x11b2494c3450705 0x1cfc3f7492b8826 0xedc3dd83888fdf 0x14d629a8258925b)))) (q (q (q (w 0x19c2497c1e10445 0x12b4265825d0bae 0x115423c84750382 0x5341d8859b0f26) (w 0x5433a867d122a 0x19c411f888e9263 0x24540a6839b0c16 0x19d43c884550cfa)) (q (w 0x1e464988687002a 0x24c614382cb0ccd 0x24540a688c50f22 0x1e4633e80150cea) (w 0x23ac33b83450ff1 0x1a143c983bf0cf2 0x5343c883d70c4e 0x5433a867d122a))) (q (q (w 0x1e4626384b2802b 0x1e4c3fcc43108ea 0x126425b48c587ae 0x24d626a86709267) (w 0x159a49bc683002a 0x1a0414d836507b6 0x11d420884270cfe 0xeac22a86770d0a)) (q (w 0x231433e839b0b36 0x159e33a86790cfa 0x231634384d30ce1 0x159e49b80150ace) (w 0xe5c0f988b9056d 0x22e644980c9069e 0x19dc1a2876d0b05 0xb6c07282471172))))))) (q (q (q (q (q (q (w 0x189c3de86810412 0x19d423784330996 0xf1419b86850642 0x162c24b88ad0cfe) (w 0x162c24b84b30cfa 0x159c1ea88c50cfa 0x159e00a8679126e 0x12b4265819b03b1)) (q (w 0x11e433cc47502d6 0x19c426a868308aa 0xec42cd87930656 0x23142b380150cfa) (w 0x1fe4341476d802a 0x19f43c9867109aa 0x231400a876d07ae 0x24d43414671802a))) (q (q (w 0x159c00a86710666 0x159e195859a802b 0x110a338c4dd0b85 0x5ac21d467d82f2) (w 0x274084476d85a6 0x8fc34f47f98052 0x97c11b82749173 0x70c0e28110918b)) (q (w 0x440078646926b 0x6d449246478d2a 0x2c3234925804a 0x24de0ea81ba8c8f) (w 0x6fa49cc06f063d 0x6fa49dc83b029e 0x6e249ec1bd101e 0x4fc204493f830a)))) (q (q (q (w 0x250e03b831c9283 0x178e14d85e306c9 0x197e1a2865f06c9 0x1eee1de87bb0705) (w 0x208a323c6950c8d 0xffa411c1c90826 0x8fc20984ab0e8a 0x25160b3814e8e8b)) (q (w 0x11e24a3c13f0371 0x3406649498336 0x23763a488dc9297 0xe5a2dbc5b70909) (w 0x8623fcc3910ff2 0x7543ef494d83d6 0x11cc0dd494f8232 0x1334118883292a3))) (q (q (w 0x8c43d3483384c6 0x254e3d482788f4f 0x4324aac91f072d 0x4640c2410d8136) (w 0x13449e893b029e 0x1fa418e49579276 0x13449e47e98622 0x54418e4959837e)) (q (w 0x8c43d4827482a3 0x1e9a3d4c4cd04c6 0x51411347a7899a 0x42c08481be92b7) (w 0x53c156831092bb 0x6f40dd816500a2 0x14449d495f80ee 0x258618e831b055a))))) (q (q (q (q (w 0x254a4b1c1eb0de9 0x59c0a549538462 0x9620a5c407081e 0xf6422348119022) (w 0x1ea605e87a887b3 0x103a3dbc7b704ad 0xab40a54965855a 0x5940f9822492cf)) (q (w 0x25a648287dd0236 0x25ae099812b0ff5 0x12224b6c3db0909 0x1554151496f83d6) (w 0x2004244455584f6 0x25ce28e81aa92e3 0x1bea4bac1eb042d 0x25de1f683ef0bc2))) (q (q (w 0x219a45dc1c91175 0x546156887502a2 0x219e1af838b0ea9 0xc6a289c5130355) (w 0xf943fd497985c6 0x11d4381497b8502 0xe5a4bec3ef07e2 0x25fe23a88e905a6)) (q (w 0x260616982cd072d 0x12dc3f88209048d 0xe5401388609307 0xe6c47648618732) (w 0x94013840e91db 0x261e1ee840e930b 0x1e0e06280bf0f05 0x3fa4a5c0071295)))) (q (q (q (w 0x49c49749898f06 0x147427581ab04aa 0x88c062810c925f 0x2ac06c498b844e) (w 0xaa61548846931b 0x1022423c2cd0639 0x49c0d5498f884e 0x133405e89529323)) (q (w 0x26560be86f09327 0x258a4cbc0bd0c2d 0x1e3405e87a70792 0xdc2fb81c7006e) (w 0x71c3dc47a78792 0x17dc318803704c6 0x89404f80ff00be 0x216a3dcc4cd017e))) (q (q (w 0x49c3dc865901d6 0x18243d386911316 0x2fc27247a78792 0xa9c3c947b9818a) (w 0x20ce0f5883290b7 0x148c23649638dea 0x15043f183330f36 0xc843d3822b04f2)) (q (w 0x133401b85f7038e 0x1e8430483c9029a 0x266617b82e68a47 0x5f40d6805f0636) (w 0x148c1eb873b0de2 0x71c13c853b0c12 0x1e9c11584cd0bee 0x6aa291c3c9006e)))))) (q (q (q (q (q (w 0x10224cdc127132a 0x26540d6499d87ba 0x71c13c853b0e76 0x1e9c11584cd0bee) (w 0x8a24cfc3c9006e 0x1a4407f809f1336 0x18401980b3017a 0x195c375899f00be)) (q (w 0x1cec3c686310d76 0x9e429f84f70a76 0x8ac26685f7038e 0xbac1cd80370f4e) (w 0xf243d085230b36 0x2cc07580fe9337 0x1aec32b86eb0066 0x6b24cfc3c90c62))) (q (q (w 0x1bc44cf806102fe 0xbac4cd865900e6 0x1e84291839b0b36 0x14ec39d878d0c12) (w 0x71c13c853f09ee 0x8ac26683c90bee 0x11ea291c0370f4e 0x136a2ecc3330bb2)) (q (w 0x1940fa84d702ea 0x6ac126808500c2 0x49c0b284e5035e 0x1d5c4ce841d0292) (w 0x10442ec879b1046 0x1bdc12483a10956 0x14fc39d87350a46 0x1e340e382790a76)))) (q (q (q (w 0x1e9c11580370bee 0x195c3758609099a 0x9260d283c90d76 0x139606d899504b1) (w 0x11ac26b844f09b5 0xc9c01780ab014e 0x133401980d701aa 0x3fc13184e48a47)) (q (w 0xe8420e85230166 0x1aec32b86eb0dee 0x18c4124806d0072 0x13dc29d87470f1a) (w 0x9e42a087e30a7e 0x17dc0e384cd0456 0x139630480370792 0x61c163898d0221))) (q (q (w 0x9142cb800f0846 0x1a4426f84dd0486 0x148c05e80b70176 0xf2435d86570dd6) (w 0xb1e24e822b0072 0x154402c83270105 0x29c05d87a789be 0x107c06c80d7015a)) (q (w 0x195c37582c702c2 0x8ac01c83c90d76 0x29c03287a6858f 0x5840ac80d3035e) (w 0x13d413480f682c3 0x20c179844f01a2 0x140c02c832708d6 0xde40b084230b22))))) (q (q (q (q (w 0x1274163839d073e 0x1bac3d083f509ca 0x92401c86bb0cae 0x14ec39d878d0c62) (w 0x14fc27b853d09fa 0x9e42a084f10fc6 0x17dc0e384cd0456 0x64a041c0370792)) (q (w 0x9ac0bb8057089a 0x192a0b0c1c701a3 0x1e842cd83b105c6 0x64e304806d000e) (w 0x137c0d7801b01a5 0x3cc047807b00fa 0x2ac134820101ee 0x13f429d873b09c2))) (q (q (w 0x9e429f84f70a7a 0x148a03dc1c7099a 0x2b41ce835d06fa 0x12341df807b0aa2) (w 0xc9c0c984b307ae 0x195c375846b0cd2 0x1e3401c81a50d76 0x15043f1853f09ee)) (q (w 0x14f412486f102c2 0x17dc0e384cd04f2 0x1ee1e48631006e 0x1f61be83710065) (w 0x123425983d50325 0x112c03e86f512da 0x105437b86f100f6 0x20c3ab8413082e)))) (q (q (q (w 0xe435d86570dd6 0x16d43c686310492 0x9e429f84f70a76 0x17dc0e384cd0456) (w 0x17643cd80370792 0xca03dc609034a 0x1bc203ec38106ee 0x1bda041c3fb07b6)) (q (w 0xf5c1cd859b0956 0xc6c15382e30f26 0x1b43d084cd063a 0x20c37a408f8c12) (w 0x1f404787570107 0x1ec2368321064e 0x195c37585d90f36 0x92401c81a50d76))) (q (q (w 0x1cbc3c686310c12 0x14fc27b87350a76 0x8ac13c85410fc6 0xf242fb81c7099a) (w 0x1f4041407b806e 0x1bac03ec4670896 0x18c401c86bb0cae 0x13dc29d872f0f1a)) (q (w 0x9e42a087e30a7e 0x17dc0e384cd0456 0x1bc403d8411006e 0x2332041c2490792) (w 0xccc26c831d059a 0x1c1fa80830f36 0x1ec304824900da 0x2b626688528107))))))))) (q (q (q (q (q (q (q (q (w 0x109c3cd8589011d 0x1d5c05686f7011f 0x1f8c03d84110106 0x9e429f85410e6a) (w 0x1e3412484cd0456 0xdc1e485f7038e 0x1044266808e80f7 0x1bac266807c8107)) (q (w 0xe41e486bb0cae 0xccc21888ca80fb 0x1bc403e879b011f 0x2b437b80830eae) (w 0x1cbc39a84f70fc6 0x9e429d853f0a82 0x9240368007099a 0x71c3c686310c12))) (q (q (w 0x104401b83c90bee 0x20e16682b880fb 0x132424c81a3001d 0x1141498435098e) (w 0xdac18c82e300a2 0x1e840c983d7096e 0x1c041860900da 0x5341ea872c808b)) (q (w 0x23c0ed804501a7 0x182403680070f42 0x23e24b84b6808b 0xf5a07bc14d07aa) (w 0xa4c2cd84b706d6 0x10b407b831b05c6 0x1f411f86f7008a 0x92403681a50f42)))) (q (q (q (w 0xdc1e4878d0c12 0x25e42cd404580f6 0x1b43d084b907aa 0x11403d86090492) (w 0x29c017842080fb 0x35406b85230506 0x21a440f82410066 0x1aec32b86eb07ea)) (q (w 0xe8403680390792 0x11040bb897a81ef 0x29c017884d088a 0x207c06a80d70156) (w 0x1e6c26c886905ae 0x1d5c20984190de2 0xe4003865701ee 0x18c4304824900da))) (q (q (w 0x14ec2cc83a1008a 0x2b42a087e309ee 0x133413c853f0e6a 0x1bdc11f85f7038e) (w 0x1e3401b83c900fa 0x89410281f2805f 0x2cc05e86910996 0x107433485230892)) (q (w 0xbc19983d30f36 0x1f8c05684a7091a 0x14fc2a0873509ee 0x1bdc1d0823f04f2) (w 0x1e340e3807b00fa 0x133431880370bee 0xf2435d86570dd6 0x92401c800d034a))))) (q (q (q (q (w 0xb2c15c402f8c12 0xf244b186308073 0x1ee43cf878d006e 0x209429d40458166) (w 0x98c3d48275024e 0xdc3188231099a 0x11407f80db0f1a 0x1ddc3cb83c90f2a)) (q (w 0x1d3413a407b805e 0x18c401b8263099a 0x1ec34880eb013e 0xf243ca804501fe) (w 0xb9a03ec02f0f2e 0x6fc0a282b9050e 0x14ec3a3825902e6 0x3ac131800900fa))) (q (q (w 0x3fc06d807b0d22 0xc6c01b8631008a 0x1e543048777063a 0x1163cb83c9005e) (w 0x23a41d087450f35 0xf5c25c84c30dee 0x154c3ab80830596 0x252c093821f028a)) (q (w 0x13c02880ff037e 0xc7414a8045000e 0x1e5c3ca84cd0636 0xf24304802f0eee) (w 0x20a2022c78d006e 0x8fc1d082790e6e 0x1cb437b407b899a 0x1a440a2875700f6)))) (q (q (q (w 0xbc3bb81271326 0x1e840a683d50f1a 0x114199879b03a6 0xdc1e485f70c12) (w 0x5a41ea84b880f7 0x6fc0ca81df02d6 0x1ec0de80450666 0xbc3ca86090eee)) (q (w 0x132a03ec7970792 0x11ac246844904da 0x150439a87e3094e 0x8fc1d082790a7e) (w 0x77c08d807d0dee 0x1ec0df81bd032a 0xccc1e9879b03a6 0x17dc3c680450642))) (q (q (w 0xbc3bb8795006e 0x18243cb84cd0792 0x15402b87fa805f 0x15e1ed8486808b) (w 0xc2a03dc43108e9 0xc94236407d8536 0x2b642484ce8157 0x1c1c007800b0a91)) (q (w 0x35e2c9830881ab 0x2c08581090371 0x11c46940f7801e 0x3da0b0c1bb0372) (w 0xd841a940f78022 0x3c008878a8327 0xad2120c6ab0016 0xa6c352424991e2)))))) (q (q (q (q (q (w 0x5940dc42698d5a 0x115c4a7426b82d2 0xb1e0a280788507 0x260421c42cb90c2) (w 0xdae2c5847a86bb 0x6e40388165029d 0x2e401943718376 0xdde16d83068067)) (q (w 0x4e038806b0025 0xa4a1bcc7f1048d 0x9c07f437d869e 0x106603c80fe8703) (w 0x1a5a1c0c0c70701 0x51c0de441f87b6 0xa40de4147930a 0xb4c45740298046))) (q (q (w 0x612210c4b5096e 0x46413581bd0092 0x119a135c16902ca 0x11160e484358826) (w 0x113e1c187ab060d 0x13961e582db0ab9 0x12d2278c58b07ad 0x13f624c84cb0412)) (q (w 0xeea291c51d0ae1 0x16dc1fd455d85b6 0x238c00482b68b13 0xb4c21d459186a6) (w 0x1766258816f0b6f 0x1022325c17d0885 0x146c0d74669885e 0x1d1621682928e6f)))) (q (q (q (w 0x225415c82f70ccd 0x1d5e3c9884e8e9b 0x1d2e1ed874b0bbd 0x10ea3bbc3451259) (w 0x4244c5478d85a2 0x1e6e05181f28f2f 0x1e7e1688951086d 0x1e86144828d0671)) (q (w 0x224a3d3c2070445 0x6e23d4c391059a 0x26c0f947b98092 0x132a04dc2270446) (w 0x1fee14683c508b6 0x6f2412c06f12c1 0x59c0de47b98f72 0x1e7c18e484982d6))) (q (q (w 0xb9c394479f8106 0xdbc0174729850e 0x64e0508192805f 0x1ea3c1c0c90f05) (w 0xf24493484d8662 0xa0e090828290a7 0x23e22c1c3cb0b05 0xf2c1b24861859e)) (q (w 0xb3e167893086cb 0x25ea457c51f1311 0x134422248cb820e 0x1cb6148872c888b) (w 0x1182469c009120d 0x1c4af44618796 0x2096003882491f3 0x1cf2210c7e10841))))) (q (q (q (q (w 0xf2c32f473d89a2 0x1eee1e487ba8cbf 0x113a483c10112d5 0x94165444f879a) (w 0x231e1e688c68597 0x2192447c4d3111d 0xf24494486589a6 0xeb61d688ea924f)) (q (w 0x173245dc4d51175 0xf342f145cd8796 0x1fa603b87e88bc7 0x235a3bbc3c90eed) (w 0x135441148d7879a 0x1e7e41d879e9047 0x236a22dc19908b5 0x50c48248db8046))) (q (q (w 0x24b61ed83fc9253 0x2512498c44b0e61 0x612201c02d0806 0x6660dc87b90332) (w 0x10124a5c29b07fd 0x49c0de4405817e 0x27c0f9494f80be 0x257e19d886292a3)) (q (w 0x26c0f980090fb9 0xfbc1f8847683e7 0x258614d844e8fbb 0x1f7a4b1c2b7072d) (w 0x25424b5c145027a 0x254607f8225040e 0x1fa4394c7290571 0x1024478843a92f3)))) (q (q (q (w 0xa341b088d892f7 0x143c09b48d98512 0x108e47784229313 0xaa2477c4270969) (w 0x50c08442a980e6 0x3144ae498d9316 0x4341114993817e 0x1c44209871e932b)) (q (w 0x2676008895c9337 0x2c00780110a99 0x924207499f8e16 0x23d605f88f48493) (w 0x1dc4c689930f6a 0x268616d83bc9327 0x1024124847310dd 0x269616d84469347))) (q (q (w 0x12124d3c3630729 0xe8c2aa49a9868a 0x3c008810e8747 0x25ea4d5c3ed0016) (w 0x4408449ad828a 0x180419286d6935f 0x26ce1ed889e9363 0x11e24dac4130949)) (q (w 0x166c1d7858b08b2 0x262627a8988936f 0x8924dcc16b12f5 0x51411149bb8186) (w 0x124028831a937b 0x26fe064895a8093 0x6f449e80511345 0x51412480770f9a))))))) (q (q (q (q (q (q (w 0x12da4d1c3dd11a6 0x3f41cb49c1848e 0x270e15283a9063a 0x2c2a749c58f26) (w 0x271e37f8011001e 0x2726008800b0215 0x44007800b0ca1 0x109c48146518d9e)) (q (w 0x273624b858a9397 0x4c43258845042d 0x1652422c1eb07b6 0x57421282ef06b2) (w 0x111c24584870586 0x21140d583fd0802 0x1d2428c83db02fa 0x14944008529106a))) (q (q (w 0x149609881eb042e 0x1a622cac0690dad 0x6140dd484582fa 0x440058538939f) (w 0x35229cc6fb001e 0x146c18440d58022 0x25cc26749d1835a 0x1a7c098871292e7)) (q (w 0x246048848a93a7 0x11160e487590889 0x25ba3acc1c904ed 0xfbc259496f868a) (w 0xb6c38649d587e6 0x275e18583090536 0x215642a85eb0d61 0x1dbc34c81310e19)))) (q (q (q (w 0x134c38e49d9835e 0x8cc33649db89aa 0x262e3dc898a8cdb 0xeea40ec11f1039) (w 0x106c2a845358a6a 0x1e040a289b893bb 0x204e40982789373 0x6ac0d680170275)) (q (w 0x4ee00d8138802f 0x5e26d850d002d 0x110a4efc05f0639 0x6124f0c24f08c6) (w 0x20d422149e3903a 0x1be03781ba93cb 0x11e24f3c9850491 0xec421b89e9866a))) (q (q (w 0x27ae25a84b70b36 0x195209fc13f0cd1 0xc72334c1d703aa 0x122a4f6c77f11d2) (w 0x36c3da49ef869a 0x27ce06d80fe93e3 0x25124fac1d30155 0xd6424a4945804a)) (q (w 0x143628684da93ef 0x23f24fcc4570ca9 0x1d0441f48fd891a 0x27ee29d87470dce) (w 0x1854347823104e2 0x1a940e0862f04c6 0x8c44fd827493fb 0x18bc131868f0c2a))))) (q (q (q (q (w 0x65c13649fb8d4a 0x10cc4f5820906e2 0x131426084770efa 0x132c4e684788983) (w 0x11542cd889c898b 0x1b9426084c5097a 0x1b7c26984d50dd2 0x13064fd89fd0d4a)) (q (w 0x20fa44ec1eb0a61 0x11d24e6c53b0e8e 0x162c21889eb8986 0x1b944fec793078a) (w 0x27ec26984d50dd2 0x130626086a50dbe 0x27e24fdc26709b5 0x13ac41f49f984d6))) (q (q (w 0x280626889b493ff 0xff420082c30849 0x280e0e385f4884b 0x2b2502c17d0dc5) (w 0x27dc24540ad82fa 0x171409289f7890e 0x49626d84e10a0e 0x141e02f80db103d)) (q (w 0x95240fc2630c5d 0x9c429d8747140a 0x1a3c0f586771406 0x1a943738809103e) (w 0x1952260c4c10d1e 0x2432404c243048a 0x116623c847b08b2 0x432486c17d04a9)))) (q (q (q (w 0x256c11187b90052 0xf6c245410d828a 0x24fe3dc893e940b 0x12da503c25d0995) (w 0x102c24c843705a6 0x22960b788a49413 0x114a470c8e108a5 0x280c2eb4a0b85de)) (q (w 0x283e2e289f6941b 0x111a3aec4130eb9 0x28461ed85db1086 0x284e10282090445) (w 0x204a4f6c33313d9 0xa7c3a5481389a6 0x135c03b81270d92 0x7b426d81bb0372))) (q (q (w 0x8e40b9818102f2 0x9d412c8257047a 0x1e2440981c1103e 0x194c36e86b90bb6) (w 0x26e40de4a1589a6 0x234c12489a300ee 0x14ec50a86e1028a 0x1a9426987410e7e)) (q (w 0xf7437186e70dd2 0x134c39f49b98982 0x280c40986a4942b 0x1a943748a150a76) (w 0x1f32409c9b90cee 0x1d0412c49b980ee 0x115c23b4a15903e 0x104420586690caa)))))) (q (q (q (q (q (w 0x4f437083db07fa 0x1e0a32ac127028a 0x7840df822900d6 0x1d0412c825702e6) (w 0x1a943738655103e 0x1b8c39787470982 0x19dc0be8a148f07 0x1cfc26a86e50f06)) (q (w 0x1d1c40986a50dc6 0x6ec0e980128f07 0x8940b986e5017e 0x21c40f082590caa) (w 0x133c2ee853109d6 0x9d40e0822b1316 0x1a9440f874104ee 0x1e0c29d86e30dce))) (q (q (w 0x2382009c4c11026 0x210c223844102f2 0x1954364858705b6 0x132c4c68a130aa6) (w 0x11d433484ad080a 0xbac22a833508f2 0x8ec3de859b0762 0x194c36e822b046e)) (q (w 0x130430a86e70d4a 0xc2211bc6df0dca 0x6e416d86550b02 0x20e40cb86c900be) (w 0x11e4262884f0642 0x90c40489f9136e 0x27a2262c4c10dbe 0x13143de859b08aa)))) (q (q (q (w 0x1b7c11b82710382 0x1b841ed86a5103e 0x14ec37186e51346 0x130437388130f06) (w 0x4c26a86e513fa 0x1b6c40986a50dbe 0x1a9440f8a0c8027 0x26a11bc0130cee)) (q (w 0x49c21981d9023e 0xcd40d5847908ea 0x1ef4299859b0a32 0x9c43a0822b04b2) (w 0x19dc0be86df1406 0x1a9426a86e50dc6 0x20243de44c58982 0x1b7c22a84570b36))) (q (q (w 0x135437284c50ca7 0x8dc40f84c10d4a 0x1e0c29d86a50026 0xb6c42040139026) (w 0x131609e809a846f 0x18244d1807713d9 0xff232ac4c10dbe 0x1d1c39782591056)) (q (w 0x104c1ed82750a76 0x9640b987cd0dc2 0x207c13a853b0e8e 0x1d0403b8615047e) (w 0x133435286e30c12 0x1b9426086e70dd2 0x1f9232ac0130caa 0x133413b853b0e82))))) (q (q (q (q (w 0x1e0e371866982fa 0x19dc19984790382 0x4c40f86090caa 0x7243c147e58d4a) (w 0x1a9440f87e50dca 0x195632a86770026 0x213c43782cf119d 0x130c4d184550666)) (q (w 0x70421a86e08f07 0x9640b981bb0f9a 0x14ec2a087470fc6 0x1b9440f84c104ea) (w 0x195422484cd0f06 0x1a9430a823f0982 0x182403b87410dd2 0x120441b47838026))) (q (q (w 0xe6c13187f70f4a 0x1824427862f0e82 0x1de40e086688903 0xaa415382cd04c6) (w 0x12043c983c50c5e 0xccc371866702fa 0x182422486df08aa 0x1022240c615047e)) (q (w 0x10443bcc17d1322 0x1f8c23386e307ba 0x1b8429d85410e76 0x1b940e484450ec6) (w 0x8fc3c186770902 0x133435286150dce 0x195422486e90026 0x19a44c98676888b)))) (q (q (q (w 0x12c432081c105c6 0x22dc23c84750b36 0x194c42683330eae 0x1b8c352881f0dbe) (w 0x4c30484c1088a 0x166c396814c8903 0x136414a82e31286 0x50c1ed840112f2)) (q (w 0x1f340df86e1024e 0x1d1c397825902e6 0x9dc33b853b00ee 0x120437281d30cd2) (w 0x1d0437386e30bea 0x1a9436f8609103e 0x13042228013099a 0x5f4408876e8027))) (q (q (w 0x120603481ac888b 0x1a6a2fac1c7104d 0xe22323c6470866 0x52329c27b04fe) (w 0x17c09381a9037a 0x73c13c41a98382 0x6840cd877c8cab 0x205445c860c8343)) (q (w 0x205442c860e8cd3 0x1b7e0e485d68cef 0x240a370c00f1391 0xa54493416382c6) (w 0x35638380d48e83 0x1d5e0e380691015 0x1e0e35180690bdd 0x160c35647a5835e)))))))) (q (q (q (q (q (q (q (w 0x1f3635186a70d5e 0x252a3f2c4d70b49 0x39431647f7824e 0x50404d48098d96) (w 0xfac1f384a28283 0x49c11582269017 0x12e2408c1af04f2 0x71c2f64813884e)) (q (w 0x205e40b8718903f 0x179a415c007056d 0x724336483784c6 0x135436f484189a6) (w 0x216614d84008dbf 0x3c00580110a95 0x7ac1a2848a9173 0x195c35d87309297))) (q (q (w 0x3a426e47318dd6 0xcfc29740e781ce 0x1d061cd874081d3 0x1b824c6c455116d) (w 0x4c44964991832a 0x27260be8718936f 0x19624f4c17d0e29 0x1966008800f0016)) (q (w 0x1c3a45cc7031171 0x1bb432c49ed8536 0x24ce12189328cb3 0x27e636580690bed) (w 0x17dc4fc81cb035d 0xb443149f98de6 0x103a501c2270732 0x11e2506c21f071e)))) (q (q (q (w 0x2856331878f05f2 0x1d3a50bc17d088d 0xab44bb892311f6 0x5243d84a1987ea) (w 0x46c0a04149920a 0x286e1f784068283 0xab445a836311c5 0x287e1568396943b)) (q (w 0x26be007800b135d 0x126a510c2ad0ea9 0x132a4d3c831134e 0x1d6c0554a23891a) (w 0x7cc44d41cb8396 0x546036815083e7 0x52449080a10831 0x526064839511a6))) (q (q (w 0x106630180690db1 0x21522cac5950c01 0xf3403e475b834a 0xdde1e5837680fb) (w 0x1d8a42ac4d513e9 0x134421a476389aa 0x1f7e3ee87de886b 0x2362211c3e70845)) (q (w 0xfa447048d986be 0xf261e489d691c3 0x157222cc12108b1 0x134c2fa455d8796) (w 0x19b6269866c8beb 0x9ec36289270d71 0x236c01389548d8b 0x255621a86f291b7))))) (q (q (q (q (w 0x1e6e112879b1405 0x21f24ebc0e50c71 0xa6c37749f5877e 0x1f2501c38710a6) (w 0x194c35c4a25864a 0x1b8c1d0861e8ca7 0x18dc07286ee8d73 0x289e1d086208dc7)) (q (w 0x15520b3c167127d 0x8922aac3fd003e 0x46c2624a298192 0x1bbc4aa86f6898b) (w 0x28ae02881ba92ab 0x208a516c13d0f71 0x28c4824823847e 0x144c13b4a2f8452))) (q (q (w 0x28c611f86228a27 0x1abc35389a10d45 0x28ce05f87b49343 0x92a51ac29b0dad) (w 0xd7c4b145d38ba6 0x122a4b1c3530512 0x2812082c105020e 0x1d2c3574a05868a)) (q (w 0x1c4251bc6ad0d66 0x28d64298387146a 0x19524b1c96310c5 0x71c3b74655847a) (w 0x17a62f482929473 0x1792516c1d71459 0x1dfa51cc61f1472 0xc5c143828f05f2)))) (q (q (q (w 0xcb42f44a3b8cce 0x28c4504a3d851a 0x9a613486a29143 0x28fe09081d90fb9) (w 0x11e027804709b1 0x1a8c520c3db1349 0x71c40b81ac9487 0xd240744a458d0e)) (q (w 0xd26017801281d3 0x291e004800701d5 0x8a43a381e11219 0x144c13b81270a76) (w 0x98c289c17d099a 0x24a600489289493 0x1cd41fd83a30955 0xca429d853f0e5e))) (q (q (w 0x74c2d88739064e 0xc9e11f84cd0826 0xe8e1a48a470a3d 0x291e37783cb0da1) (w 0xe8c46dc00911b5 0x1bcc1e586d48747 0x29361e585f69497 0xe8e1a480cb0745)) (q (w 0x16c2527c07712b9 0x29462668413047e 0x18fa529c79307ad 0x20da52ac7191492) (w 0x217a41bc2750e72 0xb521bec86b06fa 0xcec4b6485f806a 0x295e1d488ea92db)))))) (q (q (q (q (q (w 0x2966396814d14a5 0x296e4118a490c3d 0x296c3ca85ab0c15 0x181441186268b57) (w 0x295434345ab8b56 0x1ccc289867e8c17 0x292434145138e1a 0x144c2d587150c76)) (q (w 0x78442883050c16 0xd2406483a309ce 0x28cc2e883950736 0xd2406480370a3e) (w 0x20740ef89ce8a27 0x139c1148077027a 0x1ec4289809f11ea 0x144e1a480c90746))) (q (q (w 0x144c1d589d514b1 0x132a289c34914ae 0x66c1a9819f06c6 0xf4c0b0839503be) (w 0x25a4437883b07aa 0x1b428f804f009a 0xd240648513001a 0x133441b41618746)) (q (w 0xffc47688288a27 0x1cd429d872f0826 0x12fc25945ab8a7e 0xb2416683d70c17) (w 0x151c1d58397056e 0x291c30485130b56 0x8a41158127006e 0x218c4b180a31142)))) (q (q (q (w 0x5843048a4b0192 0xea42f441618746 0xccc1d58513874a 0xfbc1f884748b57) (w 0x189c2d58a528c4f 0x32443585ab8666 0x1824341c1610692 0x142c1d285e8906f)) (q (w 0x5841eb83a91132 0x25fa435c683106e 0x21ac47ac7930986 0x1a0c0b080c90a16) (w 0xf541cb486b906e 0x21ac19b82b70192 0xe8c0b08683106e 0x1a0e50d892282c3))) (q (q (w 0x24843fc810f12c9 0x2074450410f855a 0x42405f839903b2 0x25944398145142a) (w 0xeac1d483dd0e9e 0xab418e804b021e 0xfd41d189770f1e 0x4423fcc34902c2)) (q (w 0x1adc369854502ee 0x40c1e587ff0922 0x6bc0d589f90b2a 0x106c20e880b094e) (w 0x165652584cd0956 0x1024428812711be 0x1cd425584110f02 0x133429d853f0e76))))) (q (q (q (q (w 0x17ca41bc3dd02c2 0x20dc39c486b949a 0xbac01b823f10d6 0xf5c1cd87cb0b96) (w 0x22642a3850b1496 0x8a241bc7f90692 0x21ce28f82c7858e 0x147c00680a3058d)) (q (w 0xe540c9836106a6 0x3240b083a307a2 0x64e41b83490ff2 0xb1e31683cb0c61) (w 0x8fc1b0c455111d 0x22643fc85470b96 0xdc1eb87cb0736 0x23d40c986270692))) (q (q (w 0x64c31383490192 0xe8e2ec895a8327 0x22d450c8a0d096d 0x20de1ea81928ff3) (w 0x1e640348a490da5 0x22b40e38a55047e 0xd4c46c8363122a 0x49c0a28149001a)) (q (w 0x172c16384cd145e 0x20dc1ca803710d6 0x20f20a4c0c902c2 0x5241958977055a) (w 0x64c0b083f50192 0x50645281408293 0x11e20a4c1490691 0x288433182f9124a)))) (q (q (q (w 0xf7450c878f12ca 0x64e152879282c3 0x18ea152c2630889 0x1e6601b871b105a) (w 0xdc388882d0c6d 0xd861b08036906f 0x5242d7882d1361 0x10e021805a907b)) (q (w 0x10c181804f05d1 0x11ac22484cb1072 0x133406d80fb107a 0x15043f181d3058e) (w 0x10e01b886b0e72 0x112423589751361 0x294058820f0996 0x237c02187b30b0a))) (q (q (w 0x49c10b859503c2 0x10241c6838b0562 0x74c1ee82eb0e9e 0x1f8c29d87a30e76) (w 0x10444148a470a82 0x1cd4253848d0956 0xd8452587390a7e 0x21ac1d2850b0f96)) (q (w 0x151c266839b006e 0x10e0a485af0cee 0x1bc2000c0010065 0xf4402140338796) (w 0xce01986d28087 0x13e01b81490cd1 0x1824021850b14a5 0x1bcc07287988087))))))) (q (q (q (q (q (q (w 0x16e0a4869b0c76 0x12442a280d10221 0x19fc20d841d0ffe 0x1afc32e85fb0e22) (w 0x20a440584ab0c6e 0x14f429f8735094e 0x346266885104f2 0xabc1c689570f69)) (q (w 0x83e0a480771286 0x187c38688230d01 0x105c3fe40d181a2 0x85c1fe80b503c6) (w 0x41ed89530356 0x18fc301871313a6 0x1c2438c871f0c4a 0x13dc34f866b0d8e))) (q (q (w 0x1a1c39d87a30e5e 0x9e429d853f01a2 0x19a402d820f10a2 0x58417580370b56) (w 0x294c1cd83a50f96 0x16e0218149099a 0xc9c09a80b912a5 0x186c2fc803703a6)) (q (w 0x52434a83e3099a 0x16ac37d870307b6 0x1c2c37f87070cc6 0xdbc182805b051e) (w 0x3041be40438086 0x10e021834880b7 0x20ca068c00705cd 0x19cc4d84161817a)))) (q (q (q (w 0x104c29d8a510e5e 0x23a4525873903a6 0x238c0198a47052a 0xea414484c311f6) (w 0x1bd20f1c86b0c12 0x172a107c6d70796 0x151c02783d703c6 0x10c30483a9006e)) (q (w 0x1d5c4048258809f 0x13a0f1c26302fa 0x52426080431386 0x20cc38d4043805e) (w 0xa3e0e98a50809f 0xac631783cd0c59 0xba637383cd0dad 0x52434783cd0d19))) (q (q (w 0x184c1e68614864f 0xabe157890086c3 0x48c08e82470fc1 0x238c166860a86fb) (w 0xf2e1e287930717 0xf361e8850b0c12 0x10a1f1c8550bf9 0x109c48943cd879a)) (q (w 0x5240b084c08837 0xac41b082e9064e 0xdc02183cd1132 0x5841d68a5282c3) (w 0x524021837d07a2 0x5860a4802f0982 0x10c0b088990691 0xa3a0b0c3d30087))))) (q (q (q (q (w 0x1612147c0430642 0xe5c3d98381069e 0x20b405980db072a 0x162c0a485af1066) (w 0x142c02183350f96 0x1d1c0f142b18c12 0xac446f85f50a76 0x172c01b8677041e)) (q (w 0x16bc266886b058e 0x25d20f1c5470292 0x1e8c20482b1824e 0x16c429d8a470822) (w 0xdc0e98739051e 0x10c19084cd10d6 0x5242d782351496 0x78c1ee820f0a8e))) (q (q (w 0x27ba0f1c5cb0066 0x137c29d85650b6a 0x38413a86bb0cae 0x98c05a80b901ca) (w 0x13340f58833105a 0x220426540b9805e 0x162c24b8983046b 0x228a163c0430292)) (q (w 0x13f412382e987ba 0x104425c833905fa 0xc8443581d30b62 0x172c01b82310086) (w 0x142c1638a4b0b5e 0x78c30483ab099a 0x22ca17ec14902c2 0x123417e8a4712da)))) (q (q (q (w 0x14ec20885b50966 0x292c0e987390b62 0xdc118820f058e 0x78c1d585cb10d6) (w 0x18240218321099a 0x5242d7850b0066 0x2184304403382c2 0x2e2019c0430066)) (q (w 0x1c3c31d80b987b6 0x52438d869b0e2a 0x58602180330666 0x1bbc31b80e5106d) (w 0x1c6405c863e83c7 0x78c0b0899b0826 0x180405c85e6841f 0x83c2d881d30bfa))) (q (q (w 0x10c19084cd03c6 0xa3c2f640b982c2 0x58405c869f0d2e 0x39441640b98292) (w 0x185c30686230c0a 0xf7450c83570172 0x52433480330666 0xa3c30d40b98086)) (q (w 0x1c2c4bb87030bf2 0x10c19980b9029a 0x52426080370066 0x2cc02740b9805e) (w 0x188431d8a5902a2 0xabc0a4869b0a96 0x275401b832b00b6 0xcc0218333065e)))))) (q (q (q (q (w 0x16c2027c0b90756 0x23e4208822b0382 0x28744b38407096e 0x1334156810f07ba) (w 0xdc15783210292 0x2e41d580330086 0x27540a6872d009e 0x10c01983330756)) (q (w 0x52401784c10172 0xce3818292805f 0x1cfa01bc07301fd 0x19dc3444043805e) (w 0x16e17b82e4809f 0xadc0138023072d 0x9e064851f072e 0x171a039c02f0ec9))) (q (q (w 0x1a44e840b9805e 0xb6c2ea855c8293 0x184a0b0c5990ae6 0x10cc44b41e3847e) (w 0xa3e4ea84e2841f 0xabe35184d30db1 0xb1e37b84d30d4d 0xbf63e089db0d61)) (q (w 0xbc02788870d11 0x3ac4158396864f 0x1fd2013c0270192 0x724139434984c6) (w 0xdf63b386b086c3 0x5221c0c66904f1 0x1ac42f782db064a 0x526017875b0d5e)))) (q (q (w 0x19b21e6c02f0bb9 0xbc3e4441d805e 0xb6c06b83b6894f 0xbc1c140d7805e) (w 0xeee01783ba8707 0xeda1dcc02f0771 0xbc1c343b7805e 0xe260178388870f)) (q (w 0xef21c2c02f0709 0xbc18443bd805e 0xc2e017830a8613 0xc32183c02f060d) (w 0xbc443430d805e 0x99b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(2,14499438098204019736582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1753174),(10,11677712430),(11,411078048925814595148352666896638757109794),(19,69521204589668203077492882),(20,96768768532615),(23,95),(25,1080980472493310064),(27,113809789468807),(28,1035947225669755014),(33,3383424),(34,16616688715103144019930474951534026758),(35,8486466158036507517062),(36,114363102224523),(39,136351656181817),(43,13651113095330943262770),(45,14832746699),(55,932341891634380939),(57,3506304),(61,1121528814205796553),(62,12322888959833724805134),(65,1049465171377447046),(71,136903694917816),(72,13651108582381641228307),(73,130869245464505973024653331),(77,101167352152230),(85,111225898279992691517685777),(86,4722848419710847303727),(92,2842752),(104,13691871367),(105,9187559539077065351375),(106,98967590600818),(107,32342160285473544417697806),(115,14942272563556993163270),(116,19109680895795185690677187267669344262),(123,8412526042313250930856),(130,203417369329699),(132,91819019944070),(133,94018043199622),(134,1040432681274704047),(135,8523368657784717525126),(136,14905419600110310195234),(137,92918531571846),(138,95117554827398),(139,99515601338502),(146,503637843795665278203456558679590902759458),(150,13208413748962376736809),(155,10846928735012546469894),(156,10847144907794660253702),(157,10847144907794660253719),(159,1121523315976298665),(160,127008761110697),(163,1040455770549117063),(164,8854847026381680140330),(165,8523413684433464967302),(166,125358554357967),(167,1035927981128999046),(168,8523422700980246069387),(176,124825575853866127322636349),(177,70126220951324129169359015),(179,1049435481946030249),(184,126451555524672),(194,11544125578),(201,1026942225505444039),(204,130303940485286),(208,1121528813870096557),(212,51680335159311),(229,38689795660254835544285201),(237,16107577518),(238,101717040857265),(241,927808048926826553),(247,2312459644209835472649726114201618),(249,8486331036855224877224),(256,126034796609696959604080660),(263,1121528812863414441),(282,75264635367607107359219900),(283,13355929156955451023407),(288,98967590600768),(292,8523413693231168536710),(293,11806492703664302841873),(308,1035945575864393792),(309,12416573609),(321,1117025214175502509),(322,14794739153262386675778),(327,9187577558973267247304),(337,12027664488512367419398),(338,32341163967619535248506894),(340,132505044328583),(343,136353267327054),(344,1396207701423751223),(354,114363101438023),(355,16644055130),(357,532377693099126095157727977610),(359,14564319433),(364,2028466290842674116885172300431366),(366,136903627784342),(372,136904701575337),(381,125359158403281),(382,16644964481),(384,15906570445),(387,1504246261309063238),(388,1504246261309063182),(389,1504246261309030414),(390,1504245711217672206),(392,113813011087535),(393,132505044336838),(403,9150404786065158586390),(414,2028466291749516060052333485178886),(420,1855553419583356957),(422,12470404365078758055954),(430,9150634525731381903510),(432,96718788444595699669467183),(434,103367400792108542938767439),(437,1085495068847669424),(440,8486335539904828006570),(443,12322906976431257542726),(444,9187577545776107536564),(446,16107044925),(448,11807033199945849511984),(449,1540279456911474758),(450,1540279456911474710),(451,1540279456911376406),(452,1540278906820018198),(453,9187473962986691526857),(457,132505110683697),(465,72544146400066922349977750),(470,136903627759817),(475,1558296054712647754),(476,1558296054712647706),(477,1558296054712582170),(478,1558295504352788506),(484,100953791849970842697588750),(485,1121521666373648599),(486,3440768),(492,1630427866859126826),(494,227),(495,15235342503),(496,13577587331113430081616),(497,13577312603289219096641),(513,128106460790951),(514,101167352160403),(517,136904768413877),(524,1117005965338992655),(525,75264524642109967430238414),(526,66524816007216),(527,8486321992267675230262),(528,9187577558973266985127),(529,297137347494716228791800496162),(530,891425031574052344718489354278),(538,13577348635934797389872),(539,1080992019110232232),(540,1117020816129196200),(541,1117024664621220008),(546,3947873474142919671822),(551,26599578134329822517215302),(552,269902968788123804504984715298),(553,1639371844329504812),(556,9187564032779745624237),(557,131957301805227),(560,38689869442725882091987023),(576,11142189231282564972561),(586,1675405039931916340),(589,136355885252788),(592,911162559004888571988586995760),(595,576511335945879578),(608,14362787926),(610,101167352111273),(614,576491542320398358),(615,28992077918),(619,14351864145614343323654),(620,8486466158039661658246),(621,14315123789751604543522),(622,14942159955973048975366),(624,15089887040847405711394),(626,4722848418062922276878),(627,8486326530506415587462),(628,2810167),(629,3547451),(630,80273610948632),(632,1085492869287575764),(633,3547409),(634,14499591230488700059682),(636,3547417),(638,1121526065158389941),(639,3547421),(640,14794739135668052885538),(641,14499591248083033849922),(642,11142297321521979711530),(643,1812127759),(644,3187015),(646,10884029392041627942946),(648,136128400889713847613745612530154444308486),(649,74962293182703810020827344),(651,136904768684245),(652,3481903),(653,2744623),(654,3547439),(655,118209782169742),(656,14647165200672710262850),(657,2810159),(658,19940752691209069401735408180477222959),(659,9187559531376926834827),(662,3547447),(663,2028448957264014187361744988487686),(664,576512433376870426),(666,28413151371721600210911258),(667,66526493745207),(668,1035926881885814886),(673,3547457),(674,14942313105852063088706),(676,80273610948722),(677,1080944184179867760),(678,1116972981198831736),(679,80273610948714),(680,15052993570294320398402),(681,64685206127272410331078795),(682,487301631484064890391735115939970007236679),(683,3023183),(686,12765628834750780792858),(687,3514703),(691,1121521666105155791),(693,3449175),(695,3514711),(697,3383643),(698,3416411),(701,3514715),(703,114363102478407),(704,2941263),(705,100949254004974105169363023),(708,35063091988392191936053318),(709,132506453704913),(712,69521204589671502350762184),(713,2842959),(716,3383659),(717,136904500256972),(719,264948790558054204299589271594),(728,38689795660247138023440432),(729,1441222253865271325),(731,1117024664621359272),(732,3449203),(742,4722848418613416312911),(744,1035943925054292115),(745,4722789856972504424465),(747,576512433712496688),(748,131957033476281),(749,27918336094),(751,28455207006),(752,1044962122311327951),(753,284757342233196325944452268046),(756,74962293182703809685225672),(757,11677868081),(773,136904768725208),(787,16175112400),(800,8486479672687237652682),(801,810743601982406702),(803,75264229273503114548084790),(805,1630362445917470767),(808,927840490828922958),(809,1540348726613663766),(810,11806492734451232350225),(812,98967590600794),(813,7822338331537795268742),(815,284757342233196325944452268058),(819,114363102494918),(820,136351656190009),(823,819733752497750062),(824,13761568335255637671942),(828,616566986052605272327441490094),(829,972895730972352647),(830,1630362445917470765),(833,9150666051479267909830),(860,117655865213017),(866,1540348726412509251),(879,508958439301939247),(880,1026919682631098536),(881,15435874331),(912,196819561537603),(913,1080930438539124793),(914,196819561537571),(915,4722888963654916227154),(916,69521130766659259036942470),(917,1116958685869383729),(918,1121528264047395029),(920,27203930336646697224339496),(921,126450682830909),(922,3449209),(923,1508732266602610702),(925,3383599),(926,4464634545523806421080),(928,12618550336945597931607),(929,4722911475605470642232),(930,9187528014429429596364),(931,3383611),(932,3481959),(933,38689869460746878073749542),(934,69521389052606440527167622),(935,74962256293719262832951494),(936,112443752355270242096283730),(937,116562258935872),(938,8412692695292820635790),(940,11806492730053185994799),(941,16106528815),(942,38690090848697360352673840),(943,1035894441594331193),(944,1661854653933207566),(945,1441214007528063023),(948,101167352135703),(949,113811266068646),(950,1117024664621359281),(951,1360145914559586318),(952,11437526296992653131814),(953,132506722082992),(954,118211527385238),(955,34760011924705551143452694),(956,91282459710610469839831087),(957,2629947),(958,1121528814205984944),(959,74962293209726508034818248),(960,1044962122311065775),(961,113253993013263),(962,3481935),(963,3449143),(964,3416379),(965,80273610948672),(966,1117024664621293736),(967,1040449725382910154),(968,1121526614914212056),(969,15302631624),(970,78621121822766),(971,828762946549137542),(973,69521167655635563243274390),(974,963886330949066886),(975,576949579437753854169768378502),(976,131955691233486),(978,11142761197231401197606),(979,1103483076057931942),(980,8597218685024632193230),(981,2810191),(982,1040432131183337622),(983,113811266068650),(984,824241204979908742),(985,96217603424395),(986,113811198787734),(987,2213861520664204460058),(988,96768768655499),(989,27506309415048039130251290),(990,136905372663992),(991,1117010363989803073),(993,132505111470256),(994,2941271),(995,1544791853705510950),(997,125358889951436),(998,12323460982407812481088),(999,2312442300053332916468614301057042),(1000,1035891143059628115),(1001,126450683011155),(1002,7650943037),(1003,5839151168),(1004,13208413754460270542886),(1005,972895731307430035),(1006,16175112368),(1007,9150670557827942449320),(1009,3481969),(1010,13466420430076284846086),(1011,1026942225639629000),(1012,113812742463626),(1013,113812742193290),(1014,1035927975893524519),(1015,38690090848697360352739384),(1016,136905573990569),(1017,113812742193233),(1019,13208620915095327400015),(1020,4949502224333669549936963355074711),(1021,1099010264769462444),(1024,3416435),(1025,100616455241779),(1026,1360145914492403726),(1027,136346555850807),(1028,13825064987),(1030,936862532081139847),(1031,11879669898),(1032,6491118844266153752437046743785486),(1033,1121528813870317752),(1034,136343804387383),(1035,136351119769643),(1036,11437445227251558113302),(1037,1085492868750647503),(1038,16644513965),(1039,819690869933613103),(1040,13208332681418425950255),(1042,7933036814229268979851),(1043,11806492734451232464944),(1047,1666395090623021111),(1048,136355885293748),(1050,3481963),(1053,96218677321870),(1055,1414193508939915290),(1056,4464621024277013389359),(1057,3416427),(1058,100059182391339),(1059,1049453076279795854),(1060,128104850071694),(1061,1085497268072218825),(1062,1121528814205788361),(1063,132505916866767),(1064,131953072807985),(1065,12618090910408166268950),(1066,13577312602188029632529),(1067,916185041101089603360561643547),(1068,13208332681419566997542),(1069,1040456873080905927),(1070,1121528813870252208),(1071,70125667467947571359842438),(1072,14430118089),(1073,8486470663288824971398),(1074,931027632500442595834974445593),(1075,8412692696942356586638),(1076,114363102093451),(1078,1544765462205054998),(1079,114363102478511),(1080,3449191),(1081,4685768994926860601659807998492806),(1082,1040449725315760270),(1083,113812943978638),(1084,1035925232752582790),(1085,131953543487656),(1086,14765719633),(1087,113809789468811),(1088,9187577559523492823249),(1089,1121531012692148424),(1090,576512432705716250),(1092,38690090763120168722120729),(1093,118761685926023),(1094,114363102478471),(1095,72846488431799447537066040),(1096,132505044336775),(1097,8486475169637500305608),(1098,8486466158589753508040),(1100,136903963369680),(1101,8486331036855090659496),(1102,4722884448507866308634),(1103,13208413754460270772294),(1104,116010826260627),(1107,1121523315976364201),(1108,8560329705974331457736),(1109,576512433376804890),(1110,1121530463808970968),(1111,824243403734728790),(1112,7302553858654636807934968194465862),(1113,9187514494833246453960),(1114,1040450275608510671),(1115,1121528814205984976),(1116,1080962878159519856),(1117,11806425149669825175577),(1118,3039579),(1119,127000640020519),(1120,118761685827767),(1121,100615380738099),(1122,1441222253865246745),(1123,2170475350252355925755882562535503),(1124,16616688715104353167133541411229655046),(1125,29922832695026112912244742),(1126,69521130771167260804972683),(1127,69521130771167260872106184),(1128,8486466158589753524424),(1129,15503646855),(1130,13318846477486608433158),(1131,284758853980834210783664201807),(1132,131955691249870),(1133,118207567487111),(1134,128457260727661745998151750),(1136,33853944681719847509622818),(1137,118761685942470),(1138,15571148998),(1139,1121523315976626377),(1140,132506990485703),(1141,118761685901513),(1142,118207567044679),(1143,1121530463808970936),(1144,127008761258150),(1145,1855553419583356976),(1147,123616834470152191827386402),(1149,127008090284233),(1150,1666466566462398514),(1151,13761721467540317995042),(1153,8560329705972183711912),(1154,100616455241874),(1155,2089335797133173826439968242941962),(1156,136905572950073),(1157,1441253594174595120),(1158,1414189110893363247),(1159,1121521666105204940),(1160,1121523315976560841),(1161,8560329705974532849870),(1163,136903627743435),(1164,972895731106373779),(1165,1121530463137759433),(1166,1630361895557480459),(1167,14564352146),(1170,100067437764751),(1171,12618090910408166268998),(1172,100617059221639),(1173,111225898316026437949849648),(1174,13208386729564038815782),(1175,130873009199294453656182826),(1176,153825742750172195952898288667683769876514),(1177,136903694672053),(1178,122105197422654854925770786),(1179,1085463729074946190),(1180,932356186829086859),(1181,8486322025257252274310),(1182,96218408665226),(1183,96768768704678),(1184,1044962122311000233),(1185,114363102445743),(1186,1049465169229701263),(1187,1040428282691272873),(1188,1085497266528559277),(1189,13651108582384393183287),(1190,1396179110161997846),(1191,96768767614991),(1192,1103483076057677966),(1194,111230326070596805665177648),(1196,96218408771726),(1197,1040432681274695830),(1198,788210208669253766),(1199,8486470661086043488339),(1200,31133086873891927057096778),(1201,8486470661086043586694),(1202,1040455773166624934),(1203,69823804979453883109982342),(1204,8486326528305781686406),(1205,614091105974070521880817033383),(1207,13651113095329869389879),(1208,1878064824006098994),(1209,4722789847626051567654),(1210,1396179110161997862),(1211,125908511481958),(1212,69521130766646064897409158),(1213,9150666051479267508390),(1214,15369633904),(1216,128107534688406),(1217,1121530462130905270),(1218,127008760782983),(1219,15503769766),(1220,2028374673607142817089751238328326),(1221,828762948562706598),(1222,1121528813870252237),(1223,1121528813870399654),(1224,1026919682966642856),(1225,932346290217803914),(1226,6789226069126523469958),(1227,49483862171671),(1228,14832722058),(1229,1117019159076413545),(1230,564555066033151200969620537478),(1231,1116991675178483832),(1232,12766074692212797997082),(1233,1085494518152093871),(1234,13355924648408021327914),(1235,1117027412192166038),(1236,13651113095330339184727),(1237,124806650757288),(1238,74962256293718160435437736),(1239,1026919682631073959),(1240,113257348997201),(1241,108203325485551235583762502),(1242,113643749955257346237980728),(1243,108203104088588605979025455),(1244,1040445325658415274),(1245,968375087236792467),(1246,1040432681274720431),(1247,1040449723772100783),(1248,9187577545775906193576),(1250,1026942225505452239),(1251,98967590600810),(1252,136347495292971),(1253,75264524642109965081100456),(1254,1445718706331508762),(1256,232756908816962640674497576974),(1258,16711983320),(1259,7114285083),(1260,11142869348493644128270),(1262,1010195646232350740450671951938),(1263,114363102445583),(1264,896302744545095595916033155121),(1265,136351858385034),(1266,1914089222441812010),(1267,8523413693231168536719),(1268,131948911910955),(1269,132506722214096),(1270,8855473044873370263623),(1272,113811198754843),(1273,10067492891),(1274,14496276561),(1275,112443752355270242096021554),(1277,117269494126181939113377821),(1278,136905372762333),(1279,1950121864597004314),(1280,13872496542763753201720),(1281,846820504349002472911067013142),(1282,111829881547431942942285874),(1283,134156258082877),(1284,75264487744095128357609640),(1285,1639371844329496620),(1287,123324084731801904668377138),(1288,38689869460746878073782314),(1289,103916131229862),(1290,8892371093253386789040),(1291,1630361895557480495),(1292,9150666051479267893455),(1295,1040450275608486038),(1296,69823878775441777262977166),(1297,129757137567861),(1298,100949475365900790123339790),(1299,1080930438539321431),(1300,118209849516210),(1301,914327493124669579),(1302,1085468127255666827),(1303,116010759012502),(1304,66528104423481),(1305,932345739924947091),(1306,846820507706309895975540023318),(1307,8486078786340441817126),(1308,1360122824748105742),(1309,9150670554527931424966),(1310,74962293182703809349656776),(1311,132506520502440),(1312,109412029908202684592807978),(1313,896330852365558551173745082410),(1314,91283049749657372850266126),(1319,932341339932147846),(1321,125358822785224),(1323,14430101705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133a26fc02f1111 0xbc2ed44cf805e 0x13de01785de89c7 0x52285c02f1109) (w 0xbc2cf4015805e 0x14fe017874a8a7b 0x1cf22a0c02f0e4d 0xbc4e84547805e)) (q (w 0x14c601785308acb 0x2b229ac02f0a69 0xbc2eb40ad805e 0x16560178a108b0b) (w 0x6a22cfc02f12e5 0xbc45541a9805e 0x16be01788408b57 0x22722dac02f0dbd))) (q (q (w 0xbc3f745c7805e 0x72e01781ca8b97 0x1d0a2eac02f1405 0xbc32945d7805e) (w 0x174e01785d28bb7 0x26822eec02f146d 0xbc51a45df805e 0xbe017875c8beb)) (q (w 0x6fa304c7070f25 0x1dc30ac9930806 0x66c40781d90fd2 0x12c432088cd0996) (w 0x11e445b8433095a 0x22642cd845508ea 0xccc3838609109e 0x10c43c8884e8c13)))) (q (q (q (w 0xccc30483b100f6 0x10c41d887908c13 0x1ee1d8807b07ae 0x7ba317c70714a5) (w 0x9641ff823102ae 0x13ac3a4827104ae 0x7be2b8856d0a86 0x2cc05e82250d39)) (q (w 0x1eec1a381ef0bea 0x7d4102863d01ca 0xa6c12e819b01aa 0x70438882db0996) (w 0x104421984ad0962 0x11e445b86f50e2e 0x166c22a862308ea 0x2264373862f0736))) (q (q (w 0x1c1c359807b0f26 0x1ee30486d70e0a 0x17c03481bb0029 0x6e43fb86e683df) (w 0x71c19d80150f52 0x15d44388271077a 0x15842ac855b0a86 0x3940cb81ef0612)) (q (w 0x97410482db01aa 0x11cc11584cb0dea 0x1fc425b88810822 0x22b438887170966) (w 0x1b5c3c984970d66 0x180419b83210c12 0x18f4383858b075e 0x15bc1c3407b80f6))))) (q (q (q (q (w 0x18264368384868f 0x162a317c7c70705 0x5f428243ed87da 0x190603b80148a0b) (w 0x11f2329c1bd0029 0x1c4cc41dd83ba 0x217a23ec74d112a 0xaee06480c50576)) (q (w 0x53a331c0bd0c11 0x25140dd4025804a 0x644211466d8372 0x236a211c46d08d6) (w 0x83412346738046 0x19fe19a898c8cef 0x8ac0e0810d0029 0x90c3d384b68d03))) (q (q (w 0x7c60f889ba8d0f 0x10da347c0c30fb5 0x5a426246959302 0x1bee0ab81aa8dbf) (w 0x22b237fc4571291 0x67c42e4727892e 0x1744431472f916e 0x1bec00b47398012)) (q (w 0x150c28e88108df7 0x8b412f82728e7b 0x5d40bd84dd0222 0x6bc0d68129025e) (w 0xeea0bdc5430a3a 0x150c267427381ca 0x1cfe0be850a89bb 0x1d0e2ac85750779)))) (q (q (q (w 0xd923a5c8bd0779 0x103a3a6c07d0f56 0x1d5e14a8269028a 0x129a3aec3330e5d) (w 0xd141de44a7868a 0x1d9e1ed88c68ecb 0x114a3ccc3dd1225 0x6bc00a47a38fca)) (q (w 0x3c005899c8f57 0x200442b83bc8f83 0xf6c2ac85751086 0x189c4e247c785b6) (w 0x1e4a3e4c333109e 0x1f6e4ea884f14ae 0x12c2a584d50f15 0x27433d831d062e))) (q (q (w 0x27540a68391072e 0x5341eb819305fa 0x64e3e482fd13aa 0x91c4c1811f0ff5) (w 0x1fc41ee87f90fc3 0x1cb450f8497096e 0x64e0c987c905fa 0x6d44c347c98756)) (q (w 0x1bfc41884ca8fcb 0x1f943f4c1d9023e 0x115423c84750856 0x1e4c14982ad1442) (w 0xe941d486270bd2 0x64c3e482fd0666 0x23a44258a3a8327 0x213c19986270f26)))))) (q (q (q (q (q (w 0x134c38f47c985fa 0x130c3e447e58d66 0xca3e4c2fd109e 0x6123a9c75309aa) (w 0x1d4a3f7c1950092 0x21240b484bb092e 0x77c197832b0366 0x6543f7833303b6)) (q (w 0x1b820d9c7c9060a 0x12dc10487f1032e 0x125c1e2845b0996 0xcbc19587530522) (w 0x116e3e48333060a 0x12ee22b81970995 0x115421882e71129 0x217423c847b0092))) (q (q (w 0x1c6c26a86b28dc3 0x1fd625987c88fdf 0x1fde35283450d4d 0x135437283450de5) (w 0x6c46a47f78fee 0x15bc20088b10712 0x16ec2de82e10e92 0x1c3c1ed84850a7a)) (q (w 0x1b0c38086f30e2a 0x27923fcc6e50cca 0x12142c485bb08be 0x135435786ad07b6) (w 0x1fd424687f70ff2 0x42c15e80850fde 0xa5444688950106 0x1274024866705ce)))) (q (q (q (w 0xf5c1e383bf02e6 0x1f240d9845b0dc2 0x216c33340498326 0xf1c02489d50217) (w 0x1263e4845b07ae 0x1bcc31d82630a69 0x39431d41b389aa 0x6ce26a81b30de6)) (q (w 0x5222dc3330c4d 0x10c4468445f8372 0x11e442e847b08aa 0x12bc23e84ca8a6b) (w 0x14d4218842708e2 0x213421887908b13 0x1f2422d884f0f26 0xf5c25f84b68dc3))) (q (q (w 0x135412047f58f92 0x277c0d747f99172 0x4c410d85290a32 0x1c3c4a1801510a2) (w 0x2f4259842d059a 0x126412186210d36 0x1b943fa822b0f92 0xf141e380330326)) (q (w 0x1fee37083d709aa 0x15c400a852d1031 0x1fdc16b838910de 0x1fbc3bb870f0ffb) (w 0xb5405e8295054e 0x5b40b7869b0c42 0xcc3fd88b9048a 0x64c26a86e50de6))))) (q (q (q (q (w 0xf1c1e283bf0f92 0x1fd411586e107ae 0x1ddc3fe86ac8ff7 0x2f414a82a70fde) (w 0x5b40b7860f05aa 0x1a943fa822b077e 0x1aac3c986a70326 0x211a153c6e107ae)) (q (w 0x14640d784b300be 0x17ac098821b0a52 0x1f243568371002a 0x1ac43fa822b0092) (w 0x1b841eb86ab0f26 0x183c05e891b0d12 0xa9c3fc81df0932 0x64c35287c90d12))) (q (q (w 0xf5c3fd86ab0f26 0x91412042a78dc2 0x1f243fd82a70486 0xb3433342a78fea) (w 0x12fc1eb83c70966 0xf5c15381210f26 0x1ebc42842a78f92 0x26e400a43718382)) (q (w 0x14ec3a3825913d2 0x394131837104e2 0x12439684b70456 0xcac3a987c9092e) (w 0x1bcc18282a7065e 0xdc637084d50c76 0x125c3f887e1096d 0xcac3a987c90e8f)))) (q (q (q (w 0x1b8418282a7065e 0xd143f7437186e2 0x3fc02f84448fc3 0x25c222c0150bd6) (w 0x260c05787af017e 0x97435786b10092 0xdc4104826d0336 0x1d4c3e48497096e)) (q (w 0xa9c19783050656 0x51422240498dc2 0x16b42344445945e 0x6bc265873b0892) (w 0x542f5825d024e 0x28cc2228a2f00be 0xd54050809d01fe 0x1d8423444458326))) (q (q (w 0x49c00a85eb00be 0x112411487b501fe 0x132c04a8099012e 0x11141b68049015e) (w 0xc8435787470486 0x104425b86b1078a 0x125c1b8872d0966 0xc1419787530f92)) (q (w 0x39437082a70656 0x1261b886a70c56 0x1aba04ac3b105f9 0x90204bc71909a6) (w 0x12204cc99f09a6 0x45c04c42a7859e 0x96a089c1150226 0x294072817d03c2))))))) (q (q (q (q (q (q (w 0x3f4275862b002a 0x249c2b880fb00ee 0x147452241178d66 0x1c7c493857100ee) (w 0xda408b84d30c06 0x1241cd83b306be 0x17c1898295058e 0x4c19982a70636)) (q (w 0x44a08bc0970326 0x224418d811700da 0x19fc14941138666 0x116c19983af112a) (w 0x44c0c98049054e 0x45e19587528227 0x1aac1494369860a 0x249a019c03309aa))) (q (q (w 0x1abc3f7876f0a46 0x17c43780150bd6 0x1a9c18b831b052a 0xe6c0c984d50d4a) (w 0xbf402483af06d2 0xa921b8c113054e 0x54428871501ca 0xc6c02f886f0c76)) (q (w 0xda41b886b10de6 0x12408982fd075e 0x20d450b4113854e 0x962152c3db0b76) (w 0x168c275862b01ca 0x132c12e817d088e 0xf6c1528485091a 0x166c17c87ef068a)))) (q (q (q (w 0x1a9c0c986a505ae 0x12408986ab0fce 0x2dc26b4259854e 0x214c2df806100ca) (w 0x14742b58751035a 0x14f42d1859d06b6 0x1961a28485088e 0x5fc05b801d0f45)) (q (w 0x249c1db82f302ee 0x15ec220844710a6 0x16ec2de88350ade 0x19e429a4177868a) (w 0x1240c9832d08aa 0x1ab412c859b02ff 0x12408986ab0fce 0x233a12cc1a5054e))) (q (q (w 0xbf4152ca3d0666 0xa9c0c9825905e7 0x27c212cc6ab0226 0xa5401c87bb0056) (w 0xd141adc39b1286 0xb5c2b387ef06d3 0x44c35381930d4a 0x1abc12c80150092)) (q (w 0xda403d43718d56 0x64c35282d70666 0x5402481130d4e 0xbcc1b886af04b2) (w 0x44c15381930d56 0xbf438582a484b3 0x134c08982a70326 0xb5c1b442a584b2))))) (q (q (q (q (w 0x64c02481130026 0x1e5430a894285e7 0x694258880f05e6 0x1ec29a817f08ea) (w 0x1f9c0c988cd060a 0x1242cd82f9054e 0x1920bfc113054a 0x54428817713d2)) (q (w 0x1c542ff86c30cca 0x1fbc1a283db06b6 0x1bcc38786210e2a 0xe6c0c9817f0dca) (w 0x1354269811305ae 0x13544be804904b2 0xccc08b406584b2 0xc141d78065022f))) (q (q (w 0x19615282a70092 0x39431f84d30c55 0x4c1a287bb02ef 0xccc18e82950fca) (w 0xb9c17e82c70096 0xe6c0c9828d075e 0x5fe08982d70092 0x11d421587e908f1)) (q (w 0x64c1d9425985fa 0xa960bf82a70092 0x77c3d784050295 0x52e1ee811f030a) (w 0x95c378890d13ad 0x6bc28a8789121a 0x54052875b03c2 0x2c43d780fb01fa)))) (q (q (q (w 0x52c00881970336 0x49c08484cb04ba 0x103c25685d9085e 0x17c18a8985080e) (w 0x64c0bf835107ba 0x166c33f82e305f2 0xa9403281130092 0x18ec26a862a814b)) (q (w 0xd1407287ba8163 0x1a9c26a86f281f7 0x42407d80b08213 0x1fbc0528755052a) (w 0x1241cd859b0cfe 0x5fc032811305ae 0x1960c98013054a 0x47409086270ff1))) (q (q (w 0x45a032c0650246 0x2960bf82a7060a 0x1f9c1e386270065 0x44c0bf80a500ca) (w 0x183a024c049054e 0x1b92032c62109aa 0x1a92052c6a509aa 0x23742b640fb8f7e)) (q (w 0xa6c46b83650892 0x16041fe411387b6 0x6e402f81270612 0x253c18441178376) (w 0x1684438855f07fa 0x52e1ed89a50b3a 0x52a0bfc59b012d 0x166c157414b85b6)))))) (q (q (q (q (q (w 0x5cc08b41938092 0x45e16d83db0296 0x1c4a0a5c07b0fc9 0xa9635684d30b36) (w 0x52c08b859b058d 0x1f740c9832102fe 0x7ac3314117866a 0x19a434f8625054f)) (q (w 0x13c15342f389a6 0x25ac17986890c1e 0xd142278295081e 0xb1c16d87cb0026) (w 0x5fc0a582a5084e 0x10440c9811707ba 0xc841cd87dd08ee 0xa6c1524117866a))) (q (q (w 0xd1416d8913089e 0x4c163814b07ba 0x26409187cb02fe 0xc841cd8049055e) (w 0xd144b042a7866a 0x271c32c853905b6 0x4c1f686510836 0x1ec1d583af09fa)) (q (w 0x11cc0ea81d7054e 0xc841cd8049022e 0xfc42cd4117879e 0x1e62153c335022e) (w 0xfc43e5846f0092 0x3ea179c335022e 0xbcc152814b11ae 0x5fc15387cb058e)))) (q (q (q (w 0x45c1f884490326 0xc2208bc3350736 0x180c20c81c70e6e 0x146c0d842a789a6) (w 0x5f415387830612 0xa6c152840f024e 0x3ec1a2844f052a 0x5fc1ee82c705b6)) (q (w 0xa441d283af0326 0xcd4190839b0092 0xbce0a58117002a 0x162a1adc11d147d) (w 0x45e08b835b05e6 0xbce30780bd0d11 0x134c31280bd0d3d 0x5dc1de435b85e6))) (q (q (w 0x64c16d85690aea 0x3ec0a5834502fe 0xa3414882c7074a 0xe4c11b4369875e) (w 0x15e428e88350356 0x5dc0be83bd0afa 0x103c0938145002a 0x249c152835b052a)) (q (w 0xd141b4836510a6 0xb1c16d814b07ba 0xebc0c980fb02fe 0xe6c148828d074a) (w 0x69412c417f822e 0x8343d34193822e 0x8360a28a130996 0x17b42f7841d0c05))))) (q (q (q (q (w 0x13e334804e846f 0x98c41f877b04e1 0x966269863f0d3e 0x1e1420782950619) (w 0x20fc3db8533024e 0x3bc2ae429183d6 0x1724279857300fe 0x123401884a90b9e)) (q (w 0x9740c884cb11c2 0x24a1b4c2db0522 0x173c05a834b014e 0x12342d284a909ae) (w 0x9740c884cb08a6 0xe3402687b28127 0x136207893d037e 0x18c04987b7024e))) (q (q (w 0x7ac1b4805f00ce 0x1ad4307862b0d12 0x13c12c86490d42 0xabc22e839b0766) (w 0xbac20880970092 0x189c0bf884b0526 0x5ac0ea809903ea 0x11e40e0823708ea)) (q (w 0x17c0264063822e 0x7ac3db8291024e 0x232c01880d8809b 0x110407680b50302) (w 0x584000894d04b6 0x13e429684eb0b32 0x123425485cf0b92 0x13412e82670996)))) (q (q (q (w 0x183c34481eb0c56 0x1aa432486a10d6a 0x12415782db0736 0x13c12c804f012e) (w 0xa4c17584110766 0x7d4313817f1096 0x11d40b581d50132 0x45c23c81c1046e)) (q (w 0x75404c820d00c6 0x11d40b58193002a 0x608b82c708f2 0xa4c3e582d31225) (w 0x11540bb8000809b 0x5fc024804d078e 0x616381170c4e 0xea4152811301f5))) (q (q (w 0xb1c00085e9050e 0xe6c313809707ba 0xabc0a5817f022e 0x48404c40018092) (w 0x1a22026c123023a 0x2031c69f09a6 0x8c413840678b36 0x24e356861d0d2e)) (q (w 0x15ac04987690be9 0xef42be85770a86 0x1f4c16d82050dc6 0x1b4429c86ef0e1a) (w 0x1a62049c25d0092 0x49c2758a13107e 0x18e4317857101ca 0x974089834506ca)))))))) (q (q (q (q (q (q (q (w 0x89434840998536 0x9c41c382310166 0x163c2c685430ade 0x1a9c30b83db07f6) (w 0x97414d80990de2 0x1f142fa4099840a 0x89409380b307fa 0x1822053c2051426)) (q (w 0x1a3405e823103d6 0x184c1a283db014e 0x26435186cb0da6 0x44c32c40998092) (w 0x24c04c8651138e 0x12b425884cb0dfe 0x11d40e0841102d6 0x106c1e3845508f2))) (q (q (w 0x189c00983dd00ce 0x1240a580010756 0x1ab2000c1170736 0x522033c71309a6) (w 0x416d817d0366 0x256c25887808127 0x1a2204cc70f0d36 0x2f404c84d50eae)) (q (w 0x249c42983650166 0xd141db85770ad6 0xe6c02487ef07ba 0xbf403283ab014a) (w 0xb6c04980150002 0x407280b08127 0x36626a870e814f 0x15a42ba80a70779)))) (q (q (q (w 0x1fbc1a2839b070a 0xbf41d580a505b6 0x36435640a78002 0x197c02f89f281b3) (w 0xe8c48940ed8bc6 0x26406c84d505e6 0x29c05980bd01da 0xe6c02487ef07ba)) (q (w 0xbf403283ab014a 0x52204cc2db0002 0x404c801502fa 0x2c428883bc814f) (w 0x6b419185150aea 0xcc3ad82eb0aca 0x417e83af012a 0x1c042ff89e900d2))) (q (q (w 0x29c26a86650d86 0xb6c03280b70176 0xd1404c80150126 0x417e83ab014a) (w 0x2640be80148127 0x426a8148812b 0x1d6c24085fe814f 0x15c428e8095014e)) (q (w 0xe6c1a28093070a 0x417e83ab014a 0x43f78099002a 0x1b52049c0010212) (w 0x25602486a309aa 0x25404984d50e29 0x25404986af0002 0x1aac1e580018002))))) (q (q (q (q (w 0x26602487a48127 0x3f407c80530f15 0xcec1ca888b0182 0x15d412d83bd02e6) (w 0xddc2b0855909d6 0x3940f586af05b6 0x1fbc05883210d4e 0xcc17f88e3052a)) (q (w 0xf5c02487a110c2 0xbf2029c6890002 0x21cc15b40938126 0x2400680a30142) (w 0xe5c3ba839506a6 0xf5c02980c90f42 0x14e00080490126 0xb2415a88d30565))) (q (q (w 0x26428d83088127 0x51400a85eb0f06 0x1abc16d8987024e 0x2662f783250092) (w 0x36435787c70b05 0xd1435885ef064a 0x1a9c02980a50fde 0xf5c0498098814f)) (q (w 0x1a9c35880010092 0x2663c080148127 0x1e4c06b842d0f06 0x1abc1ee8093077e) (w 0xc9435582fd0092 0x1fbc1a286b10bde 0x182a049c6a7014a 0xbf40008793085a)))) (q (q (q (w 0x1d2c4b740d78d56 0x2c41a2848d01ca 0x1fbc34486af05b6 0x260c26540ed8d4e) (w 0x29c04980d701da 0x14c05282fd0002 0x24e25e84b280a7 0x1241eb8339085a)) (q (w 0x29e000830105fa 0x29c3c984c71235 0x29e35582fd0002 0x12cc16884c307ad) (w 0x29c3968033097a 0xbf400080530602 0xc1c2c983b68067 0x16a029c29b068a))) (q (q (w 0xb9202dc0330092 0xf5c024803305ea 0x1c52019c00100b6 0xcc26a805b85b6) (w 0x27fc34d40a78212 0x103c1de81450afa 0x1fbc1ee8263068a 0x15419e40d789aa)) (q (w 0x15d404083bd00b2 0xc242b0855909e6 0x35c00a885100d2 0xc843808665014e) (w 0xa7414a810907ae 0x17fc14d80d9052e 0x4058803309aa 0x15608480b101ca)))))) (q (q (q (q (q (w 0x42202cc3770e29 0xf0c29740818fc2 0xb641de83b701c6 0x2dc05d839f073a) (w 0x15ac04083890706 0x1642ac855b0aea 0x1b0c33280550162 0xc8401984d50e02)) (q (w 0x194084800107ae 0x39402d83bc80ab 0x16405885590aea 0x42400083d70642) (w 0xe5419d803309aa 0xcc26a80550dca 0x25343f7405b8002 0x158434d852d0462))) (q (q (w 0x16c05980590192 0x42400083d70642 0x135402a86e500ca 0xa54471405b8066) (w 0x15437287a100b6 0xf5c01984d50092 0x10b447240558002 0xbf414a829b01b2)) (q (w 0xcc26a87030f26 0xb6202dc0a500aa 0xe7404580818176 0x19424483b70712) (w 0x1fbc24687f7124e 0x1c0433280010966 0x1c0c3c982bd077e 0x154084803309aa)))) (q (q (q (w 0x202045c2fd014a 0xee41c4839d01be 0x19943fb892700a6 0x1e4c15e83bf0e02) (w 0x42401984d50e06 0x1fbc05280550162 0x22c21680d900ca 0x156c2ba88010ad6)) (q (w 0xbf402d80590ab2 0x1c0c02a81090f26 0x1c52029c03309aa 0xcc26a84110ece) (w 0x1fbc02a8109077e 0x1fbc3fb860b01b2 0x15400082fd014a 0xc34034801480b3))) (q (q (w 0x15e434d87850f02 0xb6c3bb83b7017a 0x164216871507ba 0xefc17e87ef0fee) (w 0x1942ff80a50212 0x135438180550f26 0x8401a40598066 0x12e416a840d02da)) (q (w 0xa5414d80d9085a 0x4029832100b2 0x1c0c02a879305fa 0xe2c052803309aa) (w 0x1c0c02a8793078a 0x417e803309aa 0xce26381dc8043 0x22b401ac7a90965))))) (q (q (q (q (w 0x125c25f84f080a7 0x402489d500a6 0xddc4fa855c80ab 0x14a429587850af6) (w 0x18c04b804f129a 0xa5405980c900aa 0x40098391072a 0x1661a2833b0042)) (q (w 0x162c27884af0065 0x126400089d50f7a 0x43de8379092e 0x5dc02a80128067) (w 0xcec010834500b2 0x1f202ac0210296 0xf6c0f783fb0b02 0x1bc414d8659032e))) (q (q (w 0x132c20884730db6 0x1fc402986ef0416 0xdb419088810966 0x13c41eb84970e4e) (w 0x182a02cc7bd13aa 0x17dc02c87930862 0x1ec000804913aa 0x8419d8055058e)) (q (w 0x1662c8835080ab 0xfc4218846f14a5 0x16c3c884f080b7 0x145c000802107e2) (w 0x16e000802100b6 0x145c25983f309e1 0x12cc0008021097e 0xfcc2c540658002)))) (q (q (q (w 0x12bc3de408b916e 0x2bc1aa836c814b 0x7bc2fb4027804e 0x16342af858300fa) (w 0x29e1ed829b07f6 0x7bc16d87430791 0x18dc2fd86ef01ca 0x2041c440a7814e)) (q (w 0xe7c2ba856b077a 0x1f43a685590ab6 0x187c072829b03de 0x18e4378870d0bfa) (w 0x4c05386fd0cc2 0x12ec01380850d1e 0xd5c104803304da 0x13c4265832108e6))) (q (q (w 0x12425b879307ae 0x109c21883ef0822 0x1ec02d8065014a 0xce000802100aa) (w 0x238c208876701f5 0x212c474847500ce 0xf14261879307a6 0x40268055077e)) (q (w 0x52c01982c7012e 0xd6c10d404d8042 0x1e0a02dc063009e 0x16c4d18015054e) (w 0xa6c033840f024e 0x14b41ee804901f6 0xddc14a83090afa 0x1e1402683d70642))))))) (q (q (q (q (q (q (w 0x5dc16d83bd0af2 0x1540008021058e 0x253202dc033012e 0x2cc0648063009e) (w 0xddc14a805b072e 0x1e1402683d70642 0xef42be85790a5a 0xb1c0a5817705b6)) (q (w 0x402a8033012e 0x8243de40218042 0x22b4393808a8067 0xf5c0198234809b) (w 0x149400a40338932 0x1adc366868d0cda 0x27c07f40558da2 0x34004807909ce))) (q (q (w 0x79c47f405b817e 0x9c412b8751039e 0x161c2a184eb1002 0x6e409383fd0b1e) (w 0x1a3c009834500b6 0x8ac4048055004e 0x19443de81870976 0x104421984730d96)) (q (w 0x134c32786cd0a2e 0xcdc01986a309aa 0x8d412e85f306ae 0x125c36983db07ae) (w 0x1b3c27887270da2 0x124157807b0002 0x52000c021012a 0x27f4000402784d6)))) (q (q (q (w 0x25402482af0d9e 0x1de436940018042 0x92c29d873b07ba 0x17cc0e081d50cea) (w 0x1a8c32884570efa 0x126417484270002 0x86409822b115a 0x2c22a89110cb5)) (q (w 0x22dc4d58011001e 0x1264010881b0e5e 0x22b439382e907e6 0xce02188f28043) (w 0x1102024c09308e9 0x21c442183fb058a 0x3541ed83cd09c6 0x112422b89c70a72))) (q (q (w 0x12421984110002 0x191c485879680ab 0x14ec43883fd0262 0x43218043079a) (w 0x2c00780110822 0x16e06a83db0482 0x21c41fd82951285 0xf6c2088001079a)) (q (w 0x2c2a7805b01aa 0x189c219800f0022 0x124219853908ba 0x2e02a84790382) (w 0x147c14984971381 0x21a418d88cd05c6 0x10c4313811500da 0x3e00580490866))))) (q (q (q (q (w 0x26c2e889190b11 0x91a02dc47910f2 0x28407f40638866 0x3044718395062a) (w 0xa4c181831d0106 0x18c25b8497097e 0x17c218819d0c4e 0x5427b851913b2)) (q (w 0x1240ea800f00b6 0x11e40e0800b0dfe 0x213a005c00100aa 0x19ec024843108fa) (w 0x21a443f400b8016 0x8243ed8588801f 0x1240058499096e 0x1261a283888017))) (q (q (w 0x9d2005c0210015 0xccc005405589ba 0x16e06483948017 0x18e19d83450d92) (w 0x8ac31680430691 0x16e41e64065896e 0x18c2a04067890e 0x1b5c36986cb07b6)) (q (w 0x1a8c0008065091a 0x18e010800b0da2 0x123419d80530d91 0x16e4243848b1296) (w 0x1b5c0f583db079a 0x1a3436886d30d96 0x4010800b00c6 0x11b402185ac8043)))) (q (q (q (w 0xcc3f184a080a7 0x15bc1c4406389ee 0x1b60e4803280cb 0x161203cc97109c5) (w 0x1e1427b407b8002 0x12cc33b84b880fb 0x21641a84f68103 0x960dd80250371)) (q (w 0x4c410b852d099d 0xf14214836a8117 0x84c21240938f26 0x25e3eb85de812b) (w 0xc5a052c2db0779 0x227c35640a785ee 0x2c603e8582815f 0x2ee29d85c910c9))) (q (q (w 0x30607282630b55 0x1ea06bc1d30b09 0xd1c03940d984c6 0x216042844681bf) (w 0x178443a84731455 0x38e03580c9104a 0x3b608c84570fbd 0x6aa07cc1eb0a15)) (q (w 0x8c431140fb8392 0x44e05e86228213 0x1b22033c3db00cd 0x1b5c36986d1140a) (w 0xa6c02441158d96 0x15e02b86f08093 0x403941178dea 0x12241a281168293)))))) (q (q (q (q (q (w 0x52e2ea86ca822f 0xc2a047c3af011d 0x261449e4161864a 0x5b60a28249000e) (w 0x204c42e83670b15 0x12e20bbc7dd11de 0x1c023417f8b36 0x64e1c68038808f)) (q (w 0x3de07b813d127d 0x4f618f82f50639 0x1a9a0cec0e50ded 0x1ab435286b3140a) (w 0x19c35941ab8d5e 0x19e00086af0d5a 0x2e182890f0015 0x27a20d9c2310c3d))) (q (q (w 0x13543ac41cf8392 0x8161d7851683bb 0x1dfa104c4d30ca9 0x1dc4bc420b8c4e) (w 0x84e26a85b0841b 0x3a2017c4d1005d 0x419340e984fe 0x64e0158192846b)) (q (w 0x177211bc4d10b95 0x90c504424b8002 0x9b6061873884b3 0x2692138c7af0029) (w 0x1512148c3bd0906 0x5214ec3c30782 0x1a42ff42a5926e 0xabe03e8a24854f)))) (q (q (q (w 0x1e440081170fa5 0x25040b58946822f 0x1ac4119871c8567 0x22c30642b58d36) (w 0xa6c1c1408b8c3a 0x8742748388856f 0x1784352834505e6 0xb420183df029e)) (q (w 0x6fc41d8295024e 0x7ac3538077063e 0x1872162c6b30d12 0x27b436a42c7817a) (w 0xe14163869685ab 0x21442c242c7856e 0xb961158a2885b3 0x70c0ba8261125d))) (q (q (w 0xb44239843682eb 0x109c0b581de85eb 0x18ec06c86b085ef 0x427b87e308da) (w 0x5b217ec0810822 0x46417a84af137e 0xcc3c287cc85ff 0x22cc180c01309ee)) (q (w 0x12e43c0822b00b2 0x40ed82fd05fe 0xc841ee81190382 0x132c146849b050e) (w 0x67c1eb832b023e 0x220c3c642fd8336 0xb46090811905a2 0xb1600083810589))))) (q (q (q (q (w 0xc3c00084cf0a86 0x4640e0874f1206 0xa241ee81950242 0x132c17e82d1040a) (w 0x66c0cf83d70f42 0xc0e00387ea85ff 0x1dc16280d11275 0x70400084cf0a86)) (q (w 0xbf41688205032a 0x67c1eb87a10996 0x3460ed82ff0336 0x1abc34c88270e31) (w 0x126c123817e832b 0x48408c811f01a2 0x132c1eb82fd05a2 0xc02068c19b033e))) (q (q (w 0x5340bf88610456 0x48408f849b0526 0x1ad2123c0010642 0xcc35886ad136a) (w 0xb1600080430b92 0x1ac4356892b0d69 0x24c438c42ff8002 0x105c20a866b0d8e)) (q (w 0x11b423583e70826 0xc3e391871c8603 0x1c4c270844b13b9 0x57c35f865d0e1a) (w 0x11b4235830107ce 0xbfc2c281fb061e 0x81427b87e3058a 0x76c3c0824706ae)))) (q (q (q (w 0xbf416880d10002 0x132c24681870382 0x67c1eb832107ba 0xe043c140d18336) (w 0x147412681f313b2 0x46408f84cf0a86 0x269a0fdc0150002 0x7ec45489030192)) (q (w 0x75419b8333040a 0x70406884f108e6 0x132c0908119023e 0x66c0cf83d707ba) (w 0xf14090874481a3 0x20220cdc0d1078e 0xefc00084a70cce 0x138a0cfc0d1078e))) (q (q (w 0xedc2ba81fb8002 0xb3417a819f05b6 0x4641df819b0f26 0x67e1a2812101a2) (w 0x18e40728001094d 0x67e06883bf033e 0x250c2d680ab0d95 0x17dc00081db0086)) (q (w 0xb3417a84110382 0x4643c984310de6 0x3440cf819b0242 0x76e2bc8272833f) (w 0x76c3c289b10b05 0x1c6c1df830505b6 0x76e068863d0dea 0xf1c0ed86670dad))))))))) (q (q (q (q (q (q (q (q (w 0x67c388871701a2 0x1e4c166843105ea 0x48406881190336 0x66c47180128337) (w 0xf140908793059a 0xcc353419b81a2 0x66c305419f8002 0x76e40e819b81a2)) (q (w 0x17bc351832505fd 0xaec3cd42058d62 0x150c3f182050702 0xb344f584cf09ee) (w 0x238c43088fb11d6 0x1e4c0ed81190382 0xf140cd80010242 0xc22068c11f01a2))) (q (q (w 0xa6c4d9411f85b6 0x81631a879283b7 0x91e31682630d45 0x25a139c17d0da5) (w 0x36204bc0010172 0xe8405d40b9838e 0xa1617582848577 0xb1630b82310d4d)) (q (w 0x413a81dd0569 0x13dc41a844083bb 0x435386af05b6 0x1c54502870e856b) (w 0xb46372871b0de6 0x1bc436d81db0ddd 0x12c08742f58dee 0x12e33d878f063a)))) (q (q (q (w 0x18aa17ec55507f5 0x7dc3e74309847e 0x9d413b818b010e 0x13fc2a180f501e6) (w 0x1c7c14d853e810f 0xb9411086e9024e 0x3ce05f80010456 0x110207ac3090c09)) (q (w 0xff20c5c2ed05e2 0x1a620abc15f02ae 0xb418141f7883e 0x88603b81bf1276) (w 0x86a172c001099d 0xa7c29742ed809e 0xd2c1a089a50082 0x1574186818b057e))) (q (q (w 0xb6c08f85cd07b6 0x15ec27b88350f0a 0xccc3ad404180e6 0xde0628036823f) (w 0x1b72062c23f046d 0xf9437587051352 0x45c271430387d6 0xc264288032822f)) (q (w 0x1d40a180071279 0xc26000830880eb 0x2400380eb006d 0xde0e980d88013) (w 0x21ea011c0231019 0x5bc4bd40eb8236 0x1cf4267416f8812 0xb6c0728764861b))))) (q (q (q (q (w 0x263a187c6170c46 0x2aa18ac9af1356 0x68433643178aae 0xa6c0094197832e) (w 0x28c38f82cb0a7e 0x153405f805501e6 0x5140a1806b0e26 0x1ad40dc81bb024e)) (q (w 0x1b6412887190002 0x205c0b981c10f5e 0x85c33486b48147 0x1a7c0e081b9024e) (w 0x18fa079c4cf0a5a 0x28c079419d833a 0x5cc00086b50b0a 0x28e1288253102e))) (q (q (w 0x1ae038806b0a91 0x71c079c7d50b09 0x1a1400086b30c02 0x94617884508343) (w 0x94e0e082770d65 0xb2e35987d50b55 0xb2a0b3c11902cd 0x266c23642cb8002)) (q (w 0xc84069860103a6 0x80e10187ac85e3 0xc7e18f80510fd5 0x28c438f83ab1025) (w 0x435980330456 0xbda193c1c10dce 0x178450c83ab0336 0xbdc21d432b87ba)))) (q (q (q (w 0x1db217bc0d111f6 0x1aca17bc2f70756 0xcde1d5871f083a 0xcdc06880eb01a9) (w 0xacc17b87810d3a 0x18f407282cb02e6 0x70419383dd0dea 0x13da06ac6e70342)) (q (w 0xddc3c280eb8002 0xdda17bc87d0567 0x134427b87851362 0x1e4c17b83ab0e3e) (w 0x101c36b82950556 0x1bd41ee87070bc2 0xaae38b871b0dce 0x238a193c3ab0b6d))) (q (q (w 0xbdc14a839111b2 0x1e4c37a87170dae 0x59c193870711f6 0x1b9c15581a101aa) (w 0x1bc028893885ef 0xc9c17b82ad021e 0x51c37382ab02ce 0x43e06a81a107ba)) (q (w 0x5cc16580e50c79 0x51c03581ba828f 0x1bd41cb8391013a 0x1ae06a81a10dce) (w 0x1ac0a3c2950565 0x213c1eb86d70642 0x35404986f50e2e 0x1f0a035c10f0e0e)))))) (q (q (q (q (q (w 0x43c03587cb07aa 0x1ae06a86e70e0e 0x133c29681130435 0x424000806b024e) (w 0x1c403b82488127 0xdbc0d08093037a 0x5b2049c3dd00d6 0x24c34e81450ed6)) (q (w 0xf74035836f0342 0x704079406b8d66 0x1ae359800100d6 0x188c11887d500a9) (w 0x94a049c0010d66 0x14ec35984790faa 0x35600083330086 0x1d442787cb0071))) (q (q (w 0x115419984c30cce 0xe6c05d86228213 0x42406a40bb8d66 0x1a740d0806b0e0e) (w 0x31431140d58126 0x1c1c2cd80c58e3e 0xe6c359806b0e22 0x1c4406286b28213)) (q (w 0x1c6c1eb839b00d6 0x154c10640c581aa 0xa1c06288990012 0x1a740d083d70212) (w 0x1ac06a871b0126 0x199c041860a818b 0xeea041c009075a 0x227c07280c1087e)))) (q (q (q (w 0x1acc38b8667052a 0xf3443880730af6 0x18f41df80010e22 0x424041871f0dea) (w 0x1e4c1e380d50e36 0x24c34e80c50e0e 0x21c12b408380d6 0x1c143ea80e50182)) (q (w 0x426784eb0d66 0x20a043c63d0126 0x1c6c02185ad05e2 0x4035870701aa) (w 0x3cc35940838d66 0x74c30040c58002 0x2302062c6b3018a 0xddc37382950f96))) (q (q (w 0x1c6c19a86f50b06 0x1c5c039855f018a 0x24c34e80010e0e 0x1ac38880830dae) (w 0xefc043406b8642 0x82a039c3d70dea 0x1ca041c28708aa 0x12b4503407380d6)) (q (w 0x115423c847504a6 0x14ec03587070b36 0x1c6c03980010086 0x2ec38f4087818a) (w 0x1cc000804300d6 0x21a035c0c50e36 0x1ae039806b07a2 0x18aa039c31702c1))))) (q (q (q (q (w 0x1d6c3b7408781ca 0x7a41a1848a8127 0x16942d384d70a42 0x118c05dc45311c2) (w 0xfc00c818f02ba 0x24b40d8859f0586 0x13dc3a484cf0a3a 0x21417784e31002)) (q (w 0x15fc44f401987b6 0x53426884f70e92 0x18941d2861b0c26 0x186c51e403f8756) (w 0x7040d3845e818b 0x63409382bf0602 0xff444f844102e6 0x1d2441a82fd010a))) (q (q (w 0x124424782d70b5a 0x151c01f804309ee 0x31431084d10826 0x186430e806b07b6) (w 0x18941d4839b06de 0x184c3e582eb0756 0x183a01fc61f0c36 0x70400a8001061a)) (q (w 0x285449281b50186 0x19cc50c896509da 0x17c17183ab07ba 0x53401f878f1442) (w 0x186c3e58613074a 0xa543c28376807f 0x1344192874f09ee 0x97451140c388ba)))) (q (q (q (w 0x70420882770946 0x162c22a847908ea 0x188406185e4818b 0x10c2a185c9018a) (w 0x1f2c1cd83dd099e 0x185c1d58625074a 0x186c3c9861f007e 0x30e30780010752)) (q (w 0x1544270844d0cf9 0x123c41a889f0532 0x13dc43881fd02ae 0xf6c1e685d70a8e) (w 0x1884268841300d6 0xe6c30c86110c0e 0x187c30d87cb05d6 0x1894061861d007e))) (q (q (w 0x30c289403f8756 0xe9401f858b0756 0xab4025403f8c36 0x1f41bb404b8666) (w 0x238c16689ea80fb 0xfc278858b0f26 0xa2444940c58c36 0xfc06283c5109e)) (q (w 0x11040c680ba81ab 0xa7c1e1803d0412 0x150c2dc88350532 0x13dc03e85cd09ca) (w 0xf6c04284cf079a 0x170c3a8403d85b6 0xf42dc8299053a 0xcec1e6807d0b9a))))))) (q (q (q (q (q (q (w 0x185c30f83db01aa 0x179430280010c1e 0x213c1eb86130642 0x18740628357078a) (w 0x117430c86110c0e 0x183201ec06b007e 0x2cc064812705da 0xa542968397081e)) (q (w 0x403e83dd099e 0x1e4c27887270c3e 0x12c309861b11f6 0xc8430b803f007a) (w 0x186c47d879307ae 0x181201ec03d007e 0xf431085e5006e 0x13c02a403d8c1e))) (q (q (w 0xe8437b403f8002 0xe1c1c483450c2e 0x1f6199831a8097 0x10e416683311475) (w 0x3160b184088177 0x35613281e704ad 0x438c84e50ded 0x426395871c81e7)) (q (w 0xd82085c3c70215 0x4029410f8002 0x2be05786b080a7 0x9e2089c2a70da9) (w 0x425541638002 0x63600084a482db 0x119a0d0c00108c9 0x413a41bb8002)))) (q (q (q (w 0x86e000846c83d3 0x137a124c0010999 0x402142538002 0x95e00083cc8087) (w 0x231213ac00108c1 0x429f42778002 0xa26000854084f3 0x14c2055c0010155)) (q (w 0x4056429f8002 0xa9e0008594815b 0x16aa155c0010b3d 0x42e342c38002) (w 0x72e00081ca8597 0x108a166c0010ba5 0x401942ed8002 0xbc6000873c8067))) (q (q (w 0x3e20bdc00102f5 0x42d940f98002 0x18e000806285ef 0x2c2042c0010109) (w 0x406f40b18002 0x1e6000807881bf 0xb62157c001055d 0x406042d98002)) (q (w 0x35e00080d68183 0x22a02ac00100a9 0x439f408b8002 0x656000819485fb) (w 0x102036c00100d9 0x408b40418002 0x1ce0008072822f 0x1eaa000c0010031))))) (q (q (q (q (w 0x5f407d40198bd6 0x152180c6f30de2 0x290c353430d84c6 0xb6c14843178d5a) (w 0x293c02887ae8523 0xcaa193c07710ea 0x25dc0a8832701c6 0x38e006800707ea)) (q (w 0x27920a8c6690065 0xb92193c0eb07b6 0x11c4204432b8a3a 0xe5c00941998332) (w 0x18e413c86368663 0x24340ff8078866b 0xcde17284eb03ce 0x1a440f585370491))) (q (q (w 0x4a19cc06b0dee 0x5b41cd83730722 0x123c19d8731047a 0x7d40f080570916) (w 0xf6c353809b0446 0x5b614a86f100d6 0x49c0b6822b033d 0x227c496821b057e)) (q (w 0xf6c209844d0896 0x1b7c4d686ef12aa 0x1bcc37883dd0382 0x200407587490fc6) (w 0x1bdc12b873503f6 0x278c0dc416d80d6 0x26520cfc21f0f72 0x104c49681270f72)))) (q (q (q (w 0xa40cf810d0dde 0x1d2437986f102da 0xce403586f701d6 0x24448340298166) (w 0xbf4377803b07b6 0x97c08d81e112f6 0x5d4497809b0446 0x200437586bb07ba)) (q (w 0x6b4180812703f6 0x2cc19c86a70392 0xa400a817d0de6 0x1ac172851d0de2) (w 0xafc24787308077 0x4ac500844b113e 0x98412f83db005e 0x5bc08786ef12aa))) (q (q (w 0x724093803b0456 0x1a9c01480150602 0x150c37986f107ba 0x1d243f182e50a3a) (w 0x1bdc12b873501d6 0x200c19c402980d6 0x4c1b9837b0916 0x227c1cd8295072e)) (q (w 0x5bc37783db046e 0x1d2437986f107ba 0x1bdc0fd880101d6 0xbe115802900d6) (w 0x1bbc01dc4131259 0x1a9c1808015135a 0x49c0b289750d22 0x1bc41ee822b005e)))))) (q (q (q (q (q (w 0xb94296851d0de6 0x1ac37b80eb0e92 0x1a9c1808014805f 0x25d2048c127028a) (w 0x244348810d8a6e 0x1bc4093803b0dde 0xb94296851d0de6 0x1ac37b80eb0e92)) (q (w 0xb94296810c821f 0x43c11386910dee 0x436035802f0052 0xe6c1ba82950661) (w 0xf6c11b889f0916 0x23240bd416d80d6 0x1a9c04482610392 0x5424882fd121a))) (q (q (w 0x10440b58167031a 0x1bbc4bd840902a6 0x43400d821502da 0x89c348833903d6) (w 0x1cd4014802f021e 0x95c27587491002 0x1bdc17280eb03f6 0x195c35d806b07ba)) (q (w 0xa637986f10dd6 0xb9435385430ec5 0x13d412f86a6805f 0x61c0b9850f04aa) (w 0x55449f81b90272 0x7ac37586570382 0xfd403582e509d6 0x17da044c015024e)))) (q (q (q (w 0x141c07f879500e6 0x1bcc14a80b301b6 0x234338849480e7 0x121c245835903fe) (w 0x3e4165843d0302 0xbc04481bb00e6 0x6c204840f0822 0xf744ba8219024e)) (q (w 0x1bcc37886570d76 0x14b40f58029093a 0x200407587e305ca 0xbe162806b03f6) (w 0x54039c16b02cd 0x104416989b7086e 0xa437884b5096e 0x15c24680eb0e92))) (q (q (w 0x20040f5802f0dde 0x4a044c06b03f6 0x104434a83fb06fe 0xe64009410d8166) (w 0x2cc19d829506fe 0x243c1428562821f 0x10544cb8013069a 0x434259810f07f6)) (q (w 0x1fb4046801504d6 0x22411589750432 0x15c245848d06b2 0x200401786ef07b6) (w 0x3ac0fd852d0e92 0x1ac10881eb05ca 0x1bc437586bb0dda 0x283a017c0290de6))))) (q (q (q (q (w 0x185c0b1827711ee 0x15c24684b50456 0x1a9c24e86eb0cae 0x15e378806b07b6) (w 0x20d40b189e100a9 0xcfc2a2408981d6 0x5fc1d582eb0026 0x131432c81870222)) (q (w 0x49c1448301002a 0x12e425a809b091a 0x15c0f380890456 0x104420b84150816) (w 0x1bac32b86bb0dda 0x1a4435380290de6 0x14ec37883db005e 0x2004172851d0086))) (q (q (w 0x96202bc06b03f6 0x5544c440898236 0x61c13b816300da 0x8ac12286590c2e) (w 0x49c00f80890136 0x1d2402b892d07f6 0x10c1ed80eb0a76 0x1bac32b806b07ea)) (q (w 0x1a9c01486f30de2 0x18c200fc02f0d22 0x8ac353805504c6 0x1a44195809080af) (w 0x43600f86ef005e 0xe6c1c680df0025 0x26c14a80b30d0e 0x15c086840f044e)))) (q (q (q (w 0xbc348801f0dde 0x132a00fc3dd0052 0x15bc0a4402f85f6 0x103c14a892700af) (w 0x4c035839b07ba 0x1cc21b410d803e 0x7ac0fb407385a6 0x126404d8289022e)) (q (w 0x43e0358345091a 0x5242b78345058d 0x17c3f941398736 0x6aa0a9c9d900a6) (w 0x4e408a81530392 0x16e40fb81eb05a2 0xa54172851d04ae 0x7c0a4856f124e))) (q (q (w 0x4e6009839b00d6 0x11340a9c2e1120d 0x79c496864b054e 0x1a6c34b884503da) (w 0x4e44a5848b0d32 0x3ac41a8871068a 0x7c0a4856f0d8a 0x95c2dc83030736)) (q (w 0x46c04d806b0026 0xb4c0398437002a 0x43408784b50822 0x22a039c013003e) (w 0xe1411581eb017a 0xe6c03581490ade 0x7b40a9408b802a 0x192c50282a7089a)))))))) (q (q (q (q (q (w 0x7dc4228337125a 0x22c34c869b0d2e 0x3ac41a8871068a 0x7c0a4856f0d8a) (w 0x95c2dc83030736 0x43600a806b0026 0x211432583f70001 0x1a64322869703ee)) (q (w 0x1ac07588350116 0xc0c362810d002a 0x15bc49382570b72 0x1ac00f83450292) (w 0x1872045c0130736 0x252c05e897507f2 0x95c2dc87870456 0x5242b78385124e))) (q (q (w 0x4c1cd806b068a 0x19bc18f8220821b 0x1a5c13a868d034a 0x5242b78927052a) (w 0x7c045810d00d6 0x58a045c0130736 0x1b4a086c5fb03a6 0x4341ed82750f6a)) (q (w 0x7842458905013e 0xd141c280b30452 0x1b400a410d80d6 0x78416881ab021a) (w 0xe14059808b0452 0xb942b785b90a86 0xd141cd814904ae 0x1024115801f0026)))) (q (q (q (w 0x1ac1ee80730bb2 0x1a240f5806680e7 0x1abc4db86888117 0xeac039410d8d5a) (w 0x43e0f582fc80e7 0x18a413183ab007d 0x114078411b8d12 0xbdc13b823b019e)) (q (w 0x1914349826301ca 0x10c27d853b0d16 0x2dc3148927003a 0x5242b788530c1a) (w 0x46c260839b0d22 0x5200ec6890bda 0x15c429404580e2 0x1c6051825480af))) (q (q (w 0x272a051c2050995 0x2de08c877d03aa 0x18b2067c74901d5 0x43a078c6a3061a) (w 0x54353862b01ca 0x8440e081d502a2 0x6a40a886a68237 0x103c14a830b0566)) (q (w 0x25d40758785024e 0x14b4108804f07ba 0x3c209cc32105ca 0x3b423c81390666) (w 0x13c03584570236 0x98c4e640ed8422 0x18e435780e505ee 0x13c076811b8de2))))) (q (q (q (q (w 0x1ba076c06b0422 0x6cc08d406f8306 0x18c209cc06b0d5e 0xc5c1ed8263134a) (w 0x13ac41a86e304aa 0xc1417280eb01f2 0x12b4017415383d6 0x65c0b981530042)) (q (w 0x2dc0908119004a 0x84403583dd01da 0x115c23b84790272 0x1b8c43889b6804b) (w 0x9400a810f04ae 0x3b405b84770822 0x84422b806b07ba 0x4c415540258272))) (q (q (w 0x54087817d0dc6 0x2dc01281c103aa 0x115c03583dd01da 0x27da012c1390422) (w 0x13842e08597012a 0xbe116822f0a02 0x1a9a04ac2310c39 0x4ec10b4087810e)) (q (w 0x16e412b40b78432 0x496130812481db 0x7a2040c2e90101 0x1940a441398466) (w 0x97413180a280cb 0x28e1f883f30516 0x90405180d70bf1 0x4ee0908123023a)))) (q (q (w 0x1c0c3ee81c100f5 0x47412080a30276 0x24a2051c1210246 0x38c49d40cb8196) (w 0x2574188805107ba 0x1dc04e80c7071e 0xbfa03bc09d06aa 0xa3c0a880430b5a)) (q (w 0xf7404e80cd12ce 0x31c04e8354819b 0xccc1978321019a 0x5341af811f06c6) (w 0x1de0518077002a 0x1e741c780fd0639 0x77a011c0770046 0x778dbe)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,156548001685547136136507382776407676731426),(2,14499438098204019736582),(4,13893034119),(5,9187564041576308662476),(7,114363102052491),(8,1026919682631073939),(9,1753174),(10,1425454),(11,411078048925814595148352666896638757109794),(12,1360182752561119246),(14,119309226369078),(15,1966170),(16,136905372663886),(17,116012369756311),(18,16174653495),(19,12416524334),(20,16644964442),(23,33801217360022313011377338762068873468206637219874),(25,4362534960),(26,75264635318065312367788238),(27,62126769283089),(28,1035947225669755014),(29,108203325485551235583762470),(30,1761304),(31,136351656190012),(32,19109822912281631034617071769791774734),(33,413),(34,9597673518),(35,1035945575932190859),(36,103367400792108542871592982),(37,12618689902352678830102),(38,1121528814205984984),(39,16644489273),(41,62129386946608),(42,4362567736),(43,517963990832963606),(44,8486475167988299972808),(45,118761685926071),(49,4464621021529241034800),(50,47834259308566),(51,126451622346802),(53,114),(54,62126769504303),(55,932341891634405515),(56,11585672236971910905883),(57,136905305563302),(58,113811735830663),(59,1080964527762563244),(60,63779392602162),(61,4362567728),(62,132505044336782),(64,1121523866067992758),(65,1117025214175772877),(66,58830449360938),(67,524315),(68,1121528264047124661),(69,1035927977638912064),(71,16711852216),(72,11142914411437013393498),(73,1360219036042256398),(74,1035883993750773815),(75,113255536656410),(76,1044962122311065646),(77,101167352152230),(81,229),(82,12765628834200420999194),(83,995409880751382726),(85,13577312602188029493265),(86,58827899027503),(87,108207716328559133046915136),(88,3948067152569081397327),(91,767611684168065468537604784168),(92,35737282256913),(93,9150670556178675261608),(96,50032141484061),(97,127008157392920),(98,8560329705972183736494),(101,118209782341767),(103,359),(104,118761685655725),(105,9187559539077065351375),(106,1414193508469940250),(107,62126769537041),(108,4362469405),(111,48384350666774),(115,14942272563556993163270),(116,2332724718724998253256490438705158),(117,424),(118,371),(120,13825065016),(121,1116958683654905870),(122,8120639516),(123,8412539555311223431340),(124,63225609928730),(125,11142342363015744405542),(130,203417369329699),(132,1117024657036812337),(133,1040456873080914127),(134,108207347177501578609819695),(135,517972784711065626),(136,14905419600110310195234),(137,1080977167783157775),(138,13651626560120932646962),(139,1035891693687857202),(141,63229032595511),(146,4125801216374089959042716608368098586472546338),(150,13208413748962376736809),(155,10846928735012546469894),(156,1441218405574606903),(158,113813212414094),(159,1121523315976298665),(160,127008761110697),(163,896275155826376783),(164,428),(165,846820507706404471017958989846),(166,125358554357967),(167,1035927981128999046),(171,1612345298024603689),(176,12322933991431280402446),(177,175926222979120),(184,126451555524672),(187,1121528813870055600),(191,1121523865866567864),(194,11544125578),(197,1630361895557537869),(201,126458401448087),(202,1441288232415084592),(204,8892398123648451731622),(205,136903694622893),(206,16643981339),(208,1657386792527921232),(212,3288653839),(213,1666458320326098994),(217,58278478815287),(221,1657386792527921200),(229,508963937799495697),(231,1080899647985541163),(237,886401642377635721902182555727),(238,96723216235194864403709999),(241,927808048926826553),(247,792726998207307791),(248,968375087236817043),(249,8486331036855224877224),(251,1035927977571672118),(253,416),(256,126034796609696959604080660),(257,8523229028602338467990),(260,1441218405574451217),(261,9150670557827942711496),(262,8486466158037849686150),(263,1121528812863414441),(265,4169432579004432842800),(269,1657386792259289136),(272,1035941725963935914),(282,1116992767441387542),(283,544997684231733304),(288,98967590600768),(291,13825065021),(292,30790016974870),(293,126448535339046),(296,269902968788146322503121567778),(297,544983387359035417),(299,420),(308,1035945575864393792),(310,8486470661088258408595),(312,113811266027566),(313,113254932537387),(314,4243215057748501389391),(316,517972787932479526),(321,1117025214175502509),(324,63779392733266),(328,7343088965789655503642497999257626),(334,122407429003680743806222365),(335,4026941466),(337,12027664488512367419398),(338,1085462629361762350),(339,517972787932512298),(340,132505044328583),(341,26391433527334),(343,4169428079254035374094),(344,1396207701423751223),(345,481935193277063238),(346,59380205215808),(347,12618036865563303231567),(349,124528251687765581784162329),(353,4026875930),(354,6040264759),(357,63225945579546),(358,35737886384145),(359,14564319433),(362,8855473096552094556231),(364,131953072807996),(366,136903627784342),(370,432),(374,500915584819723041118006952914951292125218),(376,130872972157190267312922638),(377,100061397123095),(378,886440030015614491292758392911),(379,175926222979101),(382,58827227914266),(385,24832032869),(387,1504246261309063238),(388,131953072807992),(391,12765628832001196007448),(393,132505044336838),(394,75264524642111064458494120),(399,113812742430862),(403,517973337956999210),(405,303),(410,1035891140911743004),(411,517972786523054127),(430,9150634525731381903510),(446,16107044925),(470,136903627759817),(492,1630427866859126826),(494,227),(496,13577587331113430081616),(497,13577312603289219096641),(517,136904768413877),(526,66524816007216),(528,9187577558973266985127),(538,13577348635934797389872),(556,9187564032779745624237),(576,11142189231282564972561),(608,14362787926),(610,101167352111273),(619,14351864145614343323654),(620,8486466158039661658246),(621,14315123789751604543522),(624,15089887040847405711394),(627,8486326530506415587462),(629,3547451),(634,14499591230488700059682),(640,14794739135668052885538),(641,14499591248083033849922),(642,11142315362309238030383),(644,3187015),(646,10884029392041627942946),(652,3481903),(654,3547439),(655,118209782169742),(659,9187559531376926834827),(662,3547447),(666,9187564033879257505968),(673,3547457),(677,1080944184179867760),(680,15052993570294320398402),(681,64685206127272410331078795),(686,12765628834750780792858),(687,3514703),(695,3514711),(701,3514715),(709,132506453704913),(717,136904500256972),(727,544997681681326127),(730,62126769537071),(732,3449203),(746,103371643597287042329468950),(749,188030850195478),(751,1558358726271303706),(800,13892706350),(805,1630362445917470767),(809,96768164479022),(819,114363102494918),(822,8597218666330316988586),(831,136905372786893),(832,1040432123062132782),(833,9150666051479267909830),(835,1121515066753458342),(839,972895731307700371),(842,8855486620552029077654),(860,117655865213017),(881,15435874331),(893,411078048925822023393198867443441444667426),(912,196819561537603),(914,196819561537571),(916,69521130766659259036942470),(921,126450682830909),(928,12618550336945597931607),(932,3481959),(935,74962256293719262832951494),(938,8412692695292820635790),(941,16106528815),(942,1121528813870244013),(943,1035894441594331193),(946,12765664862997775466522),(951,1360145914559586318),(952,11437526296992653131814),(953,132506722082992),(960,1044962122311065775),(961,113253993013263),(962,3481935),(963,3449143),(967,1040449725382910154),(969,15302631624),(975,576949579437753854169768378502),(976,131955691233486),(980,8597218685024632193230),(984,824241204979908742),(986,113811198787734),(988,96768768655499),(990,136905372663992),(992,8412526041763293757582),(1000,1035891143059628115),(1004,13208413754460270542886),(1009,3481969),(1013,113812742193290),(1026,1360145914492403726),(1027,136346555850807),(1028,13825064987),(1034,136343804387383),(1039,819690869933613103),(1040,13208332681418425950255),(1047,1666395090623021111),(1050,3481963),(1057,3416427),(1058,100059182391339),(1062,1121528814205788361),(1063,132505916866767),(1066,13577312602188029632529),(1067,916185041101089603360561643547),(1068,13208332681419566997542),(1070,1121528813870252208),(1073,8486470663288824971398),(1075,8412692696942356586638),(1080,3449191),(1083,113812943978638),(1094,114363102478471),(1095,72846488431799447537066040),(1098,8486466158589753508040),(1100,136903963369680),(1101,8486331036855090659496),(1103,13208413754460270772294),(1104,116010826260627),(1107,1121523315976364201),(1111,824243403734728790),(1114,1040450275608510671),(1117,11806425149669825175577),(1119,127000640020519),(1121,100615380738099),(1137,118761685942470),(1139,1121523315976626377),(1140,132506990485703),(1142,118207567044679),(1143,1121530463808970936),(1144,127008761258150),(1150,1666466566462398514),(1154,100616455241874),(1155,2089335797133173826439968242941962),(1156,136905572950073),(1160,1121523315976560841),(1163,136903627743435),(1166,1630361895557480459),(1167,14564352146),(1171,12618090910408166268998),(1174,13208386729564038815782),(1177,136903694672053),(1178,122105197422654854925770786),(1182,96218408665226),(1183,96768768704678),(1185,114363102445743),(1190,1396179110161997846),(1192,1103483076057677966),(1196,96218408771726),(1197,1040432681274695830),(1199,8486470661086043488339),(1201,8486470661086043586694),(1202,1040455773166624934),(1204,8486326528305781686406),(1207,13651113095329869389879),(1210,1396179110161997862),(1213,9150666051479267508390),(1221,828762948562706598),(1223,1121528813870399654),(1224,1026919682966642856),(1228,14832722058),(1233,1085494518152093871),(1238,74962256293718160435437736),(1239,1026919682631073959),(1246,1040432681274720431),(1247,1040449723772100783),(1252,136347495292971),(1253,75264524642109965081100456),(1267,8523413693231168536719),(1268,131948911910955),(1275,112443752355270242096021554),(1277,117269494126181939113377821),(1282,111829881547431942942285874),(1285,1639371844329496620),(1289,103916131229862),(1292,9150666051479267893455),(1295,1040450275608486038),(1299,1080930438539321431),(1302,1085468127255666827),(1303,116010759012502),(1308,1360122824748105742),(1310,74962293182703809349656776),(1312,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x27401180c906a9 0x27605182928047 0x532063c0a30f25 0x28c3a740cd8146) (w 0x476051858a81c7 0x166a08fc0a30ea9 0x28c00841218146 0x48e05188668023)) (q (w 0x1f0209dc0a31479 0x28c4c8414d8146 0x3de05180f682a3 0x34a0a9c0a3135d) (w 0x28c00540d38146 0x59e051817e8017 0x42a0b5c0a30629 0x9944fd40a38146))) (q (q (w 0x38406e80ad09ae 0x4a4097810f03d6 0x540be808481bb 0x287a070c28104fa) (w 0x20ba011c8b50046 0x42e076827f0502 0x8a094c8e90415 0x3b424540238756)) (q (w 0x42e085806a82db 0x1b02051c0a307ad 0xa040b640e181c2 0x1520b6c06b04fe) (w 0x127c28784f504c2 0x10043908159026e 0xa2412b81f910e2 0x1af4140827b02da)))) (q (q (q (w 0x1a8413f80030c9a 0x1ac07081a50216 0x932001c6c70d7e 0x78426589bd1426) (w 0x3b4242848b091a 0x50406389ad0332 0xc0a283dd11e2 0x384035827f0502)) (q (w 0x17c2001c10b0d16 0x26c115821303a6 0x1cc1eb86870642 0x263c20880c70d86) (w 0x1a841ee878111e2 0x384085868b028a 0xeac2ed40e18006 0x104411484b30166))) (q (q (w 0x21c42008721024e 0x95c2b781e1091a 0x1afc0a4816d0512 0x9fc140827b01c2) (w 0x42c345800300d6 0x38626383d68007 0x92402b848d1211 0x5c4042407980f2)) (q (w 0x25e04b86a481db 0x42e021853b03b9 0x40408388590cb9 0x1ac41be8054820f) (w 0x5be0d284e682db 0x5d638a832b0edd 0x5b20bdc3db0e29 0x230c14f416d8456))))) (q (q (q (q (w 0xdf40bfc0e505ee 0x1ac4021853b0c76 0x18ec11882f6830f 0x10c29d86b10c42) (w 0x2fc0c3418d8d36 0x154205fc18d0de6 0xc28141878006 0x65e00184d6831b)) (q (w 0x241a002c0030009 0xc07341998006 0x67e001829c81cf 0x2020c0030081) (w 0xc06e40018006 0x34e19980d28007 0x53a06ec1ed05f9 0x23b43ec41198232))) (q (q (w 0x24f400a414f846e 0x7760e384808373 0xbb2067c0cf1259 0x1ec2d6815f04be) (w 0x14e02180530066 0x8020afc2df1239 0x8e424980a903ca 0x140c684f504be)) (q (w 0x1882002c1370a1e 0x97c26d8197016a 0xba054c6650e02 0xf6c13087490b72) (w 0x1ec07582570066 0x19943808715083a 0x6360be86ae826f 0x24f20efc19709b5)))) (q (q (q (w 0xc9a08cc1850232 0x8ac01941e58892 0x7b6101895a83d3 0xe620fcc29104b5) (w 0x5420ffc397123e 0x5460de81bf02d2 0x5a60e084790eb5 0xe620c3c4e1030d)) (q (w 0x52091c3970246 0x98437d41bd83aa 0x52e02b814a83ab 0x2da100c1411359) (w 0x73c0d740b78a1a 0x8fc17b41b18362 0x29e0538666839f 0x213c17c839b111d))) (q (q (w 0xccc05383130cce 0x49c02f8804814f 0x6ea101c40f063a 0x520ddc3e707d2) (w 0x74405b42018402 0xfa102c26104be 0x28ba01fc62904c6 0x81409c420b871e)) (q (w 0x84e0bc8254840b 0x85608080fb0cc9 0x2284093822b029d 0x32c4318963145e) (w 0x7a60f48226829f 0x85e00a831f037d 0x107411985af0409 0x1be432e869703d6)))))) (q (q (q (q (q (w 0x1e1c021853b0e1e 0x282c042420584ae 0x17144fb824f0886 0x97c13084e10b52) (w 0x110a042c2570b72 0x33a0c7c179031e 0xcc042815d02aa 0x942067c3db00aa)) (q (w 0x9bc21a821b0322 0x5762098239047a 0x62e0c5844b0341 0x1b20d0c1bf0029) (w 0x520aec5b502ba 0xf743c0407580ea 0x279c0a8809a837f 0x866499814507ba))) (q (q (w 0x58e11781d102c5 0x103a0e8c24303e1 0x91426241f18416 0x20600e80808417) (w 0x63c0174223884e 0x8a609b83db019e 0x58211cc17d0c71 0x2ae0d780ab117e)) (q (w 0x96a000c0011041 0x13ac0f38337076a 0x39c06e41e785ca 0xb840f381110332) (w 0x7dc1938447089a 0x7ec42186450d26 0x37634b81330256 0xe42000c0010c95)))) (q (q (q (w 0x50c00a412b8d06 0x6660eb80148287 0x520ebc1a503b1 0x6dc00a4145828a) (w 0x6d60da8014836f 0x520ecc1a507c1 0x154c00a41838306 0x7de293801483cf)) (q (w 0x5211dc1a512d1 0x1ee400a423d8506 0x9163da80148487 0x52124c9430029) (w 0x1e7c00a420d841a 0x9664d1801484a3 0x5212dc9bf0029 0x69444d425d9316))) (q (q (w 0x9ae0d289ca84cb 0x520f9c1a503e5 0x4fc00a4277945a 0x9ee3368014827f) (w 0x52136c1a504d9 0x3dc00a414d829a 0x9f60d282d881ef 0x5213fc1a50611)) (q (w 0x69406242218442 0x660d28018818b 0x52037c06f0029 0x24fc00a41a592b2) (w 0x1de03b80148503 0x520a8c1510029 0x7b400a41198232 0x6fe0df801483db))))) (q (q (q (q (w 0x52105c20b0029 0x53c00a42198432 0x560658014829f 0x1ea203cc34500f1) (w 0x32e25c84b711fa 0xa0e1f583e5090d 0x94e26082530c1d 0x97c0aa8101016d)) (q (w 0x154019897504c2 0x16e414182e50a5a 0xf5a05bc1eb04ae 0x8b40924155818e) (w 0x49603685b502c6 0x46409381f7009d 0x64c015894d043a 0x3e406d82450166))) (q (q (w 0x19041108173063e 0x7ac172852d0422 0x46610287128057 0x77a04ac095016d) (w 0x4d404681cd04be 0x253401980550202 0xa0c172852d12ea 0x58c12b85b903d6)) (q (w 0x1c3a0e6c0430a76 0x210c43886650452 0x16e40f5828303f6 0x5ec38741df84ae) (w 0xd61d5803482f7 0x4b42488299030d 0xd6401a86b5113e 0x1234226844b0676)))) (q (q (q (w 0x22c15a81ab0916 0x1ac435186af02e2 0x21c410886490d5a 0x95c2dc81eb0506) (w 0x61e403811a8117 0xeac065822b0235 0x12405e861e8197 0x1bc40c380cb0982)) (q (w 0x15bc10886d30e1a 0x95c2dc81eb0292 0xb040af82a2817b 0x227c11b81cd026a) (w 0x17044fb82330076 0x21c426d85010a12 0x58c14181fb1086 0xf6c24580430a76))) (q (q (w 0x97c0f582570b72 0x290432740cb84c2 0xb2a08dc1030cae 0x10c29d813900e2) (w 0x1c60f582e509d6 0xdbc50282f50229 0x46408d80710196 0x95c2dc88710422)) (q (w 0x32e0f581fb1086 0x28140af82c50399 0x123401a84c1022a 0xf6c24584870676) (w 0x210c12b85b90422 0x32c04a81eb03f6 0xd6015808b017a 0x57c4a681350151))))))) (q (q (q (q (q (q (w 0x4b411981390ee2 0x1b540ef817b031e 0xd43878715026e 0x14b4021853b0116) (w 0x210c12b887105ca 0xae01581eb03f6 0x43428284630c95 0x1ab435886af02e2)) (q (w 0x22ec30f40358422 0xd4021853b0e2a 0x21c40fd88430056 0x22e172851d04ae) (w 0x4c4282826f12e9 0x7a04ac1eb015a 0x3ec088812f01ce 0x25438780a982c6))) (q (q (w 0x2b410a825f04c2 0xd4045817d021e 0x10c29d81eb0506 0x21c4172852d0a3a) (w 0x7ec42182570b72 0xbcc11a402b8056 0x4aa01aca190982 0xc1c2ef82950676)) (q (w 0x17bc16d80e5064a 0x1ac4357862b0052 0x21c04b40298d46 0xd401482528117) (w 0xac1ee82110d6a 0x5242bd855f03d6 0xd617980788053 0x84401184c10d4e)))) (q (q (q (w 0x51c471407983d6 0xf5c19087a1003e 0x1a8c47383ab018e 0xd400f407980f2) (w 0x84401480790982 0x1abc0f5802b07ba 0xfd440a80b68053 0x4f43a080a2806b)) (q (w 0x1904066809d0982 0x1e61ee89110046 0x188430988550bc9 0x25bc24684b50822) (w 0x7c03c803d0982 0x8ac1188035011e 0x16b42b785b9016e 0x844021814904ae))) (q (q (w 0x1e6014802b07ea 0x652047c1030429 0x1c5204ec7150392 0xa0c021853b024a) (w 0x23c12b85b903d6 0x2a205bc2e50a3a 0x16e414180430a76 0xb9428e808f04ae)) (q (w 0x98412f810f02fa 0x98c31d81eb015a 0x844085809d0153 0x2b204ec0430a76) (w 0x27424e80b70152 0x1e401583f50052 0xac2014c06b03d6 0x952015c281009e))))) (q (q (q (q (w 0xaa03cc17904ce 0xae29682110382 0x27632081a50489 0x17c26d803100fd) (w 0x5cc0c081a1032e 0x3e42ae826701de 0x7d435380870596 0x2740cc86a30482)) (q (w 0x2d4093862b0502 0x8d44ba80b30036 0x14b4015857b0bde 0x10c172814909de) (w 0x1abc3548649004a 0x183c108804f03d6 0x18aa00dc06b0052 0x1aa432489750006))) (q (q (w 0x13c03582e50a5a 0xe10886af0036 0x6e09381c10501 0x33a015c771083a) (w 0x19ac38983db005e 0x1c4130802b0e32 0x14b4001802508ba 0x7ec421887105ca)) (q (w 0x7ac12b85b90506 0x1ac00180350052 0x3e407386308057 0x40409781a70222) (w 0x14b40f589750506 0x1ac12b85b905ca 0x70c0e282f704be 0x10c20e80550a76)))) (q (q (q (w 0xae00182330056 0xc03882630c7d 0x5da001c06b0056 0x102413580c502ca) (w 0x16fc4fb402b884e 0x9040af81f5032e 0xa0404e81990d46 0x49c09a80b3011a)) (q (w 0x12740128975129a 0x7ec42182e50a5a 0x7ac24586af0c92 0xc01482570b72) (w 0x170403c85008063 0xc40fe815713ee 0x19c35681710c56 0x13ac24e86490d5e))) (q (q (w 0x7ac141887105ca 0xc600182570b72 0xca017c213005d 0x14b401289750036) (w 0xba00dc02905ca 0xb9427583db010a 0xa0c0fd884310e2 0x8bc12b85b903d6)) (q (w 0xc24e845d0c3a 0x181c00d82310052 0xc400d82310366 0x8ac477401b80d6) (w 0x5ac093849912ea 0x941ee813f0812 0x14b400d806b084e 0x6e001802905ca)))))) (q (q (q (q (q (w 0x5c40be81310001 0x21c432486af0d5a 0x7ac14181fb1086 0x1bba000c2570b72) (w 0x69c49a80f901ce 0x404098812f04be 0x14b44ba80550066 0x16e40f5828305ca)) (q (w 0x9600d800104ae 0x14b428e80950c3d 0x8c430e823105ca 0x1ac00d8001004a) (w 0x41ee802a8003 0xc01482110036 0xe0de84588003 0x5242bd88570ec9))) (q (q (w 0x7ec42182570b72 0xa54125401b868a 0x32404e8123024e 0xb5c00d40258c82) (w 0x5c4012801309b2 0x3da014c6410d5e 0x74c2f6402b80de 0x1a6c017c62901b2)) (q (w 0xaa018c0010d12 0xae09082e70336 0xac14389170571 0x34c0a6831d0636) (w 0xae10580750112 0xeac1d680d302a9 0x73c084807a806b 0x49c14a833504c6)))) (q (q (q (w 0x9401e809d0246 0xac17285430192 0xdf2012c0310c82 0xc8403d819d00c6) (w 0x924014876500ae 0x7040258295003e 0x14412282710166 0x136410682d7008e)) (q (w 0x15bc03a80250026 0x190401581490af6 0x1ca43f540258062 0x96012806a8053) (w 0xae000803f0d11 0x1da01ec3dd0401 0x6840dc86530306 0x9401881450c82))) (q (q (w 0x74010802a804b 0x1ac0008025060a 0x11e00e8020807f 0xb5c22084490251) (w 0x13e199807d063a 0xa94128840b02a5 0xa401c8051042e 0xa6012807509b2)) (q (w 0x53417181d10f61 0x4f4001831b0326 0xa400583a7065a 0x213a005c075004a) (w 0x2ec0c984750986 0x20c1738277001e 0x94199807d0492 0x82014c641007e))))) (q (q (q (q (w 0x1904014820b0016 0x2e01f8025060a 0xa6121847303cd 0x23c401486410371) (w 0x941ee809912ca 0x2e01f800b028a 0x147c0b7809f0475 0xc840ec40258192)) (q (w 0x2bc16b82950632 0x1ad40b8817d054e 0x16b435886af0d5a 0x2c12b88710086) (w 0x1c540ae870c8053 0x23c02185ad0dfa 0x3d201fc2e50a3a 0xa43ad827f01b2))) (q (q (w 0x36431f40518016 0x14438e81c900af 0xfa014c00b0052 0x6b44e4818d0ede) (w 0x1474014805f0eb6 0xbf2014c00b05ca 0x3fc0b780db03c2 0x14602f8092807f)) (q (w 0x1aa014c02900d5 0x7ec421804f02e2 0x794035404f8d5e 0x13c02f876f02d2) (w 0xccc28e86af031a 0xa400586ad05ca 0x12c059800e809f 0x4c01c884f1332)))) (q (q (q (w 0xc740358295004a 0x15bc014833300fa 0x3e005802b0292 0x8fc0e782cd0bcd) (w 0x6b2025c0430a76 0x18e4e48603038e 0x17c031804b1471 0x13c172851d001e)) (q (w 0xccc014400f8016 0x12c173888c8097 0x1c01482a90276 0x97c0ea400f801e) (w 0xb942da806d0a3a 0xb5c1ec40298392 0x5f4156878f0406 0x249c14a82028097))) (q (q (w 0x1d6c155404f87ba 0x25ec093800b031a 0x18e00783dd0282 0xe840be80290c41) (w 0x21dc07140678d72 0xa54033892680df 0x18c0d8805f00de 0x2441818345020a)) (q (w 0x49c2b7851d0b72 0x52417282570026 0x2c0008a1912f6 0x3c1ee814107ea) (w 0xe6c02740638056 0x12c00986a70146 0x7ec2b7851d1086 0x2c357814905ca)))))))) (q (q (q (q (q (q (w 0x29a025c00f0666 0x13e15680c3047e 0x15bc15d89270c2d 0x199c14a81490086) (w 0x13c00983b3051a 0x12c051839b059e 0x1ac00780630666 0x18fc06086f6801f)) (q (w 0x2c00786b51392 0xb5c4268894801f 0x12e19382a70892 0x72415580dd0d21) (w 0x1a2434d88450d32 0x4a027c00b0002 0x93c02f8117004a 0x108407d81b1091a))) (q (q (w 0x16d4115809b024e 0x13c044800900da 0x3c00582e50a3a 0x19415e80e8809f) (w 0x4c059813300c2 0xaac3b782950572 0x17bc18c8025007e 0x147406980510eb6)) (q (w 0xc9c17282d705de 0x634356800901da 0x192435486890d5e 0x96005800f0002) (w 0x1bcc4f480c10c75 0x1ac012800b009e 0x98c40f807a804b 0xfe00086890c52)))) (q (q (q (w 0xd4025404f8016 0x2c35686af031a 0xbc2025c333001e 0x14d402f80fd0382) (w 0xd41d78039023e 0xccc00582e50042 0x13c182804b0012 0x260358025001e)) (q (w 0x5c19081590435 0xb5c3ad831b0556 0xb0c3b280d504ce 0xfd40008087003e) (w 0x6342d686a90c92 0x15ec27586af00a2 0x147431580430292 0x8c00986b105ca))) (q (q (w 0x5e005800f0012 0x7e13182390051 0xfd4000827d06fa 0x5c172851d011e) (w 0x2c12b85b90606 0x1ac00780090046 0x11c45381d6802f 0x1d74005800107ba)) (q (w 0x24199885d060a 0x260358017001e 0x2e0a281f100b5 0x324482814512c5) (w 0x9ca007c009002a 0x6a41ff40178012 0xabc2d687490436 0x10c0758413064a))))) (q (q (q (q (w 0x1ab435a85ef04d2 0x8600980090d46 0x24356814f0d69 0xbdc0e985e68047) (w 0x228411580230066 0x54064886312c6 0x150c07587490056 0x1200ac00905ca)) (q (w 0x64419482e10542 0x86c00d889f0316 0xf6c01d843500f6 0x1b4c36581d30412) (w 0x7ec00480010be6 0xb942a188350fc6 0x3ac3a484130e4a 0x140ed83e2800b))) (q (q (w 0x3ac3a487e30826 0x180c0e98056800b 0x1d7c0194005800a 0x1438985fb03a6) (w 0x5400983030042 0x152a002c2570b72 0x2fc1218653008a 0x540e081e8802b)) (q (w 0x289c13a40158d62 0x1c74379800f0026 0x1405f86d50e1e 0x1ea002c0090056) (w 0x1a2200dc1d30e66 0x68a010c001005e 0x3840db805d0992 0x34428f82871132)))) (q (q (q (w 0x28402c84b30592 0xb7434a8397145e 0x340e880110d1e 0x241d5800f0192) (w 0x2c435740238416 0x1a8c35385ef064a 0x91c06b40258012 0x5fa014c0090be6)) (q (w 0xbe2fb85e704c6 0x104411589510969 0xabc42a803300be 0x16b429d802f03a6) (w 0x17da019c0290086 0x2cc0248631006e 0x4c01280290066 0x5242b780210046))) (q (q (w 0x6c0174021800a 0x1ab400086970192 0xaca00dc2e50a86 0xc94029870d052e) (w 0x6c00985fb03a6 0x1b4432e86ad093a 0x1401086ef0012 0xe6c0b684b88037)) (q (w 0x104400a80b301be 0x5ec13c83fb024e 0x4c3a482d50e2a 0x2fc387800f01d6) (w 0x4002801b0d36 0x582002c06b0012 0x1e0c0e5801907ee 0xb448240158bde)))))) (q (q (q (q (q (w 0x32413681ff12c6 0xfdc0e540198012 0x1a8c00a86ac8037 0x1cca00ac0090d62) (w 0x1a40b081af0036 0x1d6c13185e70052 0x14643c2801504fa 0x5d200ac00501d6)) (q (w 0x1d6c00a801b8226 0xf4002c0050012 0x2c10c40158056 0x514004807307ba) (w 0x2e0188015000a 0x1d6c2f787830155 0x5242af86a3000a 0x2c07585190fc6))) (q (q (w 0x1d6c00d40158012 0x7c2da401b8012 0x3ac3f181c90376 0xfd40008015011e) (w 0x2c0758519000a 0x1ea002c00b0036 0x59a005c0550d02 0x6fc11140158ee6)) (q (w 0x6e00284270002 0x83c026845702d5 0x109c205867f0242 0x1140c281a0803f) (w 0x187a003c0070286 0x18e2010c639039e 0x18b2011c5fd0172 0x952012c5f30172)))) (q (q (q (w 0x179c13182f71186 0x8c0be802503ba 0x13ac28e80430a76 0x932014c00905ca) (w 0xb6064825b03da 0x5c40482470585 0x3244af40178012 0x8f400380970bbe)) (q (w 0xbe0028009010e 0x4740da835d08f5 0x28bc05088af004e 0x218c00688a1069e) (w 0x241b780c9001e 0x78c078400d800a 0xe8413a40278012 0xbdc39986050c62))) (q (q (w 0x9c021853b00aa 0x8fc18780f48063 0x1c00680130062 0x9c29d8021047a) (w 0x10c0a4857b005e 0xb2003c02b000a 0x1c0df82590856 0x67a003c02b000a)) (q (w 0x1c6407980410646 0x7040ad81ef0222 0x36417b81730312 0x14ec27580d50182) (w 0x10c172819d0c7e 0x19ac35a87090e26 0x180c37b80090db2 0x98c005400d800e))))) (q (q (q (q (w 0x1c35a800d0c7e 0x7e435740078056 0x1a8c3538087031a 0x3042f3400b8012) (w 0xb9428e81dd0bee 0x340be8022801b 0x20d42bd800b004a 0xb94075814909d6)) (q (w 0x52a003c0070012 0x1a42005c1490ade 0x12e413d81730182 0x1ec02a81c10456) (w 0x74314801b04c6 0xa006c0010d12 0x7443478011023a 0x82c002800f0756))) (q (q (w 0x1b4a001c007001a 0x540938411125a 0x1ec11581c104ba 0x1a8c368824701e2) (w 0x1d24002800d0012 0x22a007c00701d6 0x33c31c40118012 0x10c29d82f7002b)) (q (w 0xada00ec0eb106a 0xe6c200811708fe 0x8943de812703c2 0xa6c00e822b044e) (w 0x5242b7849d08ba 0x760758749020e 0x1b8c3e880a50e19 0x14008801d0dde)))) (q (q (q (w 0x5242bd8013001a 0x95c2dc8303001e 0x54200ec003000e 0x24cc3de821f01fa) (w 0x7405985d50736 0x340a4856f001e 0xc0098007000a 0xfc001c0070036)) (q (w 0x99410381f2801b 0x3e002820f096e 0xbdc31980150c6d 0x3ac41a80430a76) (w 0x2cc01440158456 0x44009839b0016 0xc004800d0032 0x2400a800e8013))) (q (w 0x1422e8017020e 0x4c0758749093a 0xc00680190022 0x40404003800e) (w 0x12000c005084e 0x1c0018001003e 0xd6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h29 h31 h55 h59 h61 h76 h79 h80 h95 h97 h112 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1311,(R (R Z2620 u55 55) u59 59),(R (R Z3915 u72 72) u121 121)⟩,⟨(R Z377 u16 16),(R u34 (R u1 Z1669 1) 34),Z2921,(R Z4029 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z3488,Z4145⟩,⟨(R u29 Z1043 29),Z2188,Z3763,(R u29 Z1043 29)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1388 u95 95),Z2670,(R Z3936 u76 76)⟩,⟨(R u65 Z450 65),Z1766,Z3091,(R Z4065 u96 96)⟩,⟨(R u82 Z912 82),Z2011,Z3564,(R u82 Z912 82)⟩,⟨(R u82 Z1120 82),Z2233,Z3808,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1414,(R (R Z2721 u55 55) u61 61),Z3981⟩,⟨(R u79 Z551 79),(R u34 Z1801 34),(R u126 (R u125 Z3210 125) 126),(R Z4093 u117 117)⟩,⟨Z952,Z2070,Z3617,Z952⟩,⟨Z1182,Z2336,Z3847,Z1182⟩⟩,⟨⟨Z303,(R u29 Z1502 29),Z2871,(R Z4007 u117 117)⟩,⟨(R u29 Z626 29),Z1872,Z3328,Z4118⟩,⟨(R u18 Z986 18),(R u98 Z2148 98),Z3688,(R u18 Z986 18)⟩,⟨Z1235,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3885,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),(R (R Z2642 u119 119) u123 123),(R Z3921 u76 76)⟩,⟨(R u1 Z417 1),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),(R Z4035 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u55 55),Z3495,Z4149⟩,⟨(R u18 Z1077 18),(R Z2196 u59 59),Z3787,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),Z2679,(R Z3944 u78 78)⟩,⟨Z469,Z1779,(R Z3095 u59 59),(R Z4071 u96 96)⟩,⟨Z922,Z2030,Z3577,Z922⟩,⟨Z1135,(R u112 Z2254 112),Z3817,Z1135⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1443 u76 76) u96 96),Z2753,(R Z3987 u96 96)⟩,⟨(R u79 Z557 79),(R u98 Z1826 98),(R u126 Z3222 126),Z4103⟩,⟨Z963,Z2080,Z3633,Z963⟩,⟨Z1191,(R u63 Z2394 63),Z3858,Z1191⟩⟩,⟨⟨Z310,Z1512,(R Z2882 u55 55),(R Z4012 u121 121)⟩,⟨(R u29 Z638 29),(R (R (R Z1904 u97 97) u109 109) u117 117),Z3337,Z4122⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3718,(R u82 Z1007 82)⟩,⟨Z1245,(R u34 (R u18 Z2560 18) 34),(R Z3899 u72 72),Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2647,(R Z3926 u76 76)⟩,⟨(R u1 Z424 1),(R u98 Z1742 98),Z2969,(R Z4040 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1988,Z3528,(R Z4155 u121 121)⟩,⟨(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3794,(R u18 Z1094 18)⟩⟩,⟨⟨Z158,Z1400,Z2690,(R (R Z3951 u78 78) u109 109)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1792,Z3117,(R Z4075 u96 96)⟩,⟨Z935,Z2043,Z3591,Z935⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2266 112),Z3829,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R u29 Z1455 29),(R Z2778 u62 62),Z3994⟩,⟨Z580,(R u98 Z1837 98),(R u63 Z3269 63),Z4108⟩,⟨Z969,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3641,Z969⟩,⟨Z1200,(R u112 (R u80 Z2474 80) 112),Z3866,Z1200⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1627 u16 16) u31 31),Z2898,(R Z4019 u96 96)⟩,⟨(R Z692 u16 16),(R u34 Z1917 34),Z3395,(R (R Z4128 u109 109) u117 117)⟩,⟨Z1021,Z2171,Z3724,Z1021⟩,⟨Z1264,(R u98 (R u82 Z2586 82) 98),(R Z3904 u72 72),Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1364 u31 31) u59 59),Z2656,(R Z3932 u76 76)⟩,⟨(R u65 Z440 65),Z1752,(R u126 Z3004 126),(R Z4045 u117 117)⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),Z3540,(R Z4160 u117 117)⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3801,(R u82 Z1109 82)⟩⟩,⟨⟨Z194,Z1407,Z2697,(R (R Z3956 u78 78) u117 117)⟩,⟨Z520,(R Z1796 u97 97),(R (R Z3122 u123 123) u128 128),Z4081⟩,⟨Z940,(R Z2060 u72 72),Z3613,Z940⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2299 u61 61),Z3837,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z262,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2795,(R Z3998 u109 109)⟩,⟨(R Z591 u16 16),Z1854,Z3318,Z4112⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),Z3682,(R u18 Z974 18)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2488,Z3881,(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1631 u16 16) u31 31),(R (R Z2909 u119 119) u128 128),(R Z4024 u109 109)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1937 98),Z3439,Z4141⟩,⟨(R u29 Z1032 29),Z2177,Z3738,(R u29 Z1032 29)⟩,⟨(R u18 Z1297 18),Z2610,(R Z3911 u72 72),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1316 82),Z2630,(R Z3916 u72 72)⟩,⟨(R Z379 u16 16),(R u34 Z1719 34),Z2932,Z4030⟩,⟨(R u18 (R u1 Z836 1) 18),Z1955,Z3489,Z4146⟩,⟨Z1052,(R Z2191 u59 59),Z3765,Z1052⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),Z2671,(R (R Z3937 u76 76) u121 121)⟩,⟨(R u65 Z452 65),Z1768,(R Z3092 u59 59),(R Z4067 u96 96)⟩,⟨(R u82 Z914 82),Z2018,Z3572,(R u82 Z914 82)⟩,⟨Z1126,Z2239,Z3809,Z1126⟩⟩,⟨⟨(R u65 Z225 65),Z1424,(R (R Z2722 u55 55) u61 61),Z3982⟩,⟨Z554,(R u34 Z1802 34),(R u126 (R u125 Z3211 125) 126),Z4095⟩,⟨Z960,Z2074,Z3619,Z960⟩,⟨Z1184,Z2338,Z3848,Z1184⟩⟩,⟨⟨Z304,(R u29 Z1503 29),Z2872,(R Z4008 u117 117)⟩,⟨Z627,Z1882,Z3331,(R Z4119 u117 117)⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3703,(R u82 Z997 82)⟩,⟨Z1239,Z2541,Z3886,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1328 82),(R Z2644 u123 123),(R Z3922 u76 76)⟩,⟨(R u1 Z420 1),(R u98 Z1737 98),(R (R Z2938 u59 59) u61 61),Z4036⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1983 u55 55),Z3496,Z4150⟩,⟨(R u18 Z1082 18),Z2198,Z3789,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1394,Z2680,(R (R Z3946 u78 78) u96 96)⟩,⟨Z471,Z1780,(R Z3096 u59 59),(R Z4072 u96 96)⟩,⟨Z924,(R u112 Z2039 112),Z3578,Z924⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 Z2255 112),Z3823,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1445 u76 76) u96 96),Z2756,(R Z3988 u96 96)⟩,⟨Z558,(R u98 Z1827 98),(R (R u126 Z3229 126) u128 128),(R Z4104 u109 109)⟩,⟨Z964,Z2083,Z3635,Z964⟩,⟨Z1192,(R u63 Z2396 63),Z3860,Z1192⟩⟩,⟨⟨(R u79 Z340 79),Z1514,(R Z2883 u55 55),Z4013⟩,⟨(R (R (R Z669 u78 78) u93 93) u109 109),Z1905,Z3339,(R Z4125 u109 109)⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3719,(R u82 Z1009 82)⟩,⟨(R u29 Z1248 29),(R u34 (R u18 Z2561 18) 34),(R Z3900 u72 72),(R u29 Z1248 29)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1343,Z2652,(R Z3928 u76 76)⟩,⟨Z429,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2981,Z4042⟩,⟨(R u82 Z901 82),Z1991,Z3536,Z4156⟩,⟨Z1100,(R Z2218 u111 111),Z3795,Z1100⟩⟩,⟨⟨Z159,Z1401,Z2691,(R Z3953 u78 78)⟩,⟨Z512,(R Z1793 u97 97),(R (R Z3118 u123 123) u128 128),(R (R Z4076 u96 96) u121 121)⟩,⟨Z936,(R u112 Z2045 112),Z3594,Z936⟩,⟨Z1158,(R Z2273 u76 76),Z3830,Z1158⟩⟩,⟨⟨Z244,(R u29 Z1464 29),(R Z2779 u62 62),Z3995⟩,⟨(R Z586 u16 16),(R u98 Z1839 98),(R u63 Z3271 63),(R Z4109 u117 117)⟩,⟨Z970,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3642,Z970⟩,⟨Z1202,(R u112 (R u80 Z2476 80) 112),Z3868,Z1202⟩⟩,⟨⟨(R u79 Z344 79),(R Z1628 u31 31),Z2904,Z4020⟩,⟨(R Z694 u16 16),(R u34 Z1922 34),Z3399,(R Z4129 u109 109)⟩,⟨Z1023,Z2172,Z3733,Z1023⟩,⟨(R (R Z1286 u93 93) u121 121),(R u98 (R u82 Z2587 82) 98),(R Z3906 u72 72),(R (R Z1286 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1366 u31 31) u59 59),Z2664,(R Z3933 u76 76)⟩,⟨(R u65 Z446 65),Z1763,(R Z3015 u121 121),Z4046⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),Z3542,(R Z4162 u121 121)⟩,⟨(R u82 Z1113 82),Z2223,Z3803,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1411,Z2699,(R Z3957 u78 78)⟩,⟨Z521,(R Z1798 u97 97),(R Z3123 u128 128),(R Z4083 u109 109)⟩,⟨Z941,Z2064,Z3614,Z941⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2300 u61 61),Z3839,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2802 u117 117),Z4004⟩,⟨Z618,Z1866,Z3319,(R Z4114 u109 109)⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3683,(R u18 Z981 18)⟩,⟨(R (R Z1232 u72 72) u96 96),Z2499,Z3882,(R (R Z1232 u72 72) u96 96)⟩⟩,⟨⟨Z357,(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),Z4026⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1942 98),Z3451,Z4142⟩,⟨(R u29 Z1037 29),Z2179,Z3739,(R u29 Z1037 29)⟩,⟨(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),(R Z3912 u72 72),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1319 82),Z2636,(R (R Z3918 u76 76) u78 78)⟩,⟨Z406,(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),(R Z4031 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,Z3491,(R Z4147 u121 121)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z2193 u59 59),Z3784,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),Z2673,(R Z3938 u76 76)⟩,⟨Z455,Z1777,(R Z3093 u59 59),(R Z4068 u96 96)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2021,Z3574,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1129,(R u112 Z2250 112),Z3810,Z1129⟩⟩,⟨⟨(R u65 Z227 65),Z1429,(R (R Z2724 u55 55) u61 61),Z3983⟩,⟨(R u79 Z555 79),(R u34 Z1811 34),(R u126 (R u125 Z3212 125) 126),(R Z4097 u121 121)⟩,⟨Z961,Z2076,Z3620,Z961⟩,⟨Z1187,(R u126 (R u112 Z2367 112) 126),Z3849,Z1187⟩⟩,⟨⟨Z306,(R u29 Z1506 29),(R Z2880 u55 55),Z4009⟩,⟨(R u29 Z628 29),(R (R (R Z1899 u97 97) u109 109) u117 117),Z3333,Z4120⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3706,(R u82 Z998 82)⟩,⟨(R u29 Z1241 29),(R u34 (R u18 Z2551 18) 34),(R (R Z3895 u72 72) u76 76),(R u29 Z1241 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R (R Z2645 u119 119) u123 123),(R Z3923 u76 76)⟩,⟨(R u1 Z421 1),(R u98 Z1739 98),Z2965,Z4038⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u55 55),Z3498,(R Z4153 u117 117)⟩,⟨(R u18 Z1083 18),Z2205,Z3791,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1395,Z2681,(R Z3949 u78 78)⟩,⟨Z472,Z1789,Z3111,(R Z4073 u96 96)⟩,⟨Z926,Z2040,Z3579,Z926⟩,⟨(R (R Z1153 u31 31) u55 55),Z2257,Z3826,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1446 u76 76) u96 96),Z2757,Z3989⟩,⟨(R Z562 u76 76),(R u98 Z1828 98),(R u63 Z3235 63),Z4106⟩,⟨Z966,Z2086,Z3637,Z966⟩,⟨Z1197,(R u63 Z2399 63),Z3861,Z1197⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z1547 u78 78) u93 93) u96 96),(R Z2884 u55 55),Z4014⟩,⟨Z690,(R u34 Z1906 34),Z3341,(R Z4126 u109 109)⟩,⟨(R u82 Z1010 82),Z2166,Z3721,(R u82 Z1010 82)⟩,⟨(R u29 Z1254 29),(R u98 (R u82 Z2577 82) 98),(R Z3901 u72 72),(R u29 Z1254 29)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1349,Z2653,(R Z3929 u76 76)⟩,⟨(R u65 Z434 65),Z1746,(R Z2991 u62 62),Z4043⟩,⟨(R u82 Z902 82),Z1997,Z3538,(R Z4158 u117 117)⟩,⟨(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3799,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1404,Z2693,(R Z3954 u78 78)⟩,⟨Z515,(R Z1794 u97 97),(R (R Z3119 u123 123) u128 128),(R Z4077 u96 96)⟩,⟨Z937,(R u112 Z2051 112),Z3595,Z937⟩,⟨Z1161,Z2294,Z3833,Z1161⟩⟩,⟨⟨Z249,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u126 Z2793 126),Z3996⟩,⟨(R Z588 u16 16),Z1850,(R u63 Z3273 63),Z4110⟩,⟨(R u18 Z971 18),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3644,(R u18 Z971 18)⟩,⟨Z1212,(R u112 (R u80 Z2479 80) 112),Z3875,Z1212⟩⟩,⟨⟨Z345,(R (R Z1629 u16 16) u31 31),(R (R Z2906 u119 119) u128 128),Z4022⟩,⟨(R Z695 u16 16),(R u98 Z1932 98),Z3410,(R (R Z4130 u109 109) u121 121)⟩,⟨(R u29 Z1025 29),Z2174,Z3735,(R u29 Z1025 29)⟩,⟨Z1288,Z2594,(R Z3907 u72 72),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1367 u31 31) u59 59),Z2665,(R Z3934 u76 76)⟩,⟨(R u65 Z447 65),Z1764,Z3071,(R Z4047 u121 121)⟩,⟨(R u82 Z909 82),(R (R Z2009 u111 111) u119 119),Z3543,Z4163⟩,⟨(R u82 Z1114 82),Z2227,Z3805,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1412,Z2707,(R (R Z3958 u78 78) u121 121)⟩,⟨Z522,Z1799,(R u126 (R u125 Z3208 125) 126),Z4087⟩,⟨Z948,Z2065,Z3615,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2302 u61 61),Z3840,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1500,Z2859,Z4005⟩,⟨(R u29 Z624 29),Z1867,Z3325,Z4116⟩,⟨(R u18 Z983 18),Z2140,Z3684,(R u18 Z983 18)⟩,⟨(R (R Z1233 u72 72) u96 96),Z2511,Z3883,(R (R Z1233 u72 72) u96 96)⟩⟩,⟨⟨Z366,(R u34 (R u1 Z1666 1) 34),(R Z2911 u128 128),Z4027⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1943 98),Z3452,(R Z4143 u117 117)⟩,⟨(R u29 Z1038 29),Z2183,Z3741,(R u29 Z1038 29)⟩,⟨(R u18 Z1303 18),(R (R Z2616 u55 55) u59 59),(R (R Z3913 u72 72) u117 117),(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),(R (R Z2641 u119 119) u123 123),(R Z3920 u76 76)⟩,⟨(R u1 Z414 1),(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z4032⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),Z3493,(R Z4148 u121 121)⟩,⟨Z1076,(R Z2195 u59 59),Z3786,Z1076⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1392 u95 95) u123 123),Z2678,(R Z3943 u78 78)⟩,⟨Z460,Z1778,(R Z3094 u59 59),(R (R Z4069 u96 96) u109 109)⟩,⟨Z917,Z2027,Z3575,Z917⟩,⟨Z1130,Z2252,Z3813,Z1130⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1441 u76 76) u96 96),(R (R Z2726 u55 55) u61 61),Z3984⟩,⟨(R u79 Z556 79),(R u34 Z1815 34),(R u126 Z3220 126),Z4099⟩,⟨Z962,Z2077,Z3632,Z962⟩,⟨Z1190,(R u126 (R u112 Z2369 112) 126),Z3854,Z1190⟩⟩,⟨⟨Z307,(R u29 Z1508 29),(R Z2881 u55 55),Z4010⟩,⟨(R u29 Z637 29),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3335,(R Z4121 u121 121)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3708,(R u82 Z1000 82)⟩,⟨(R u29 Z1242 29),(R u34 (R u18 Z2557 18) 34),(R (R Z3896 u72 72) u78 78),(R u29 Z1242 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1331 82),(R (R Z2646 u119 119) u123 123),(R (R Z3925 u76 76) u96 96)⟩,⟨(R u1 Z423 1),(R u98 Z1740 98),Z2968,Z4039⟩,⟨(R u82 (R u65 Z866 65) 82),Z1985,Z3500,Z4154⟩,⟨(R u18 Z1089 18),Z2211,Z3792,(R u18 Z1089 18)⟩⟩,⟨⟨Z146,Z1399,Z2682,(R Z3950 u78 78)⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z1790,Z3112,(R (R Z4074 u96 96) u117 117)⟩,⟨Z934,(R u112 Z2042 112),Z3589,Z934⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2261 112),Z3828,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u29 Z1452 29),Z2769,Z3993⟩,⟨Z568,(R u98 Z1836 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4107⟩,⟨Z967,Z2094,Z3639,Z967⟩,⟨Z1199,(R u112 Z2472 112),Z3864,Z1199⟩⟩,⟨⟨Z342,Z1617,Z2897,Z4017⟩,⟨Z691,(R u34 Z1911 34),Z3392,(R Z4127 u109 109)⟩,⟨(R u82 Z1011 82),Z2170,Z3722,(R u82 Z1011 82)⟩,⟨Z1259,(R u98 (R u82 Z2583 82) 98),(R (R Z3903 u72 72) u96 96),Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1363 u31 31) u59 59),Z2654,(R (R Z3930 u76 76) u109 109)⟩,⟨(R u65 Z437 65),Z1751,(R u126 Z3003 126),Z4044⟩,⟨(R u82 Z903 82),(R (R Z2005 u111 111) u119 119),Z3539,(R (R Z4159 u117 117) u121 121)⟩,⟨(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3800,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z1406,Z2696,(R Z3955 u78 78)⟩,⟨Z516,(R Z1795 u97 97),(R (R Z3120 u123 123) u128 128),Z4079⟩,⟨Z938,(R u112 Z2054 112),Z3596,Z938⟩,⟨Z1167,(R Z2297 u61 61),Z3835,Z1167⟩⟩,⟨⟨Z261,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u126 Z2794 126),(R Z3997 u109 109)⟩,⟨(R Z590 u16 16),Z1852,Z3317,(R Z4111 u121 121)⟩,⟨(R u18 Z972 18),Z2117,Z3680,(R u18 Z972 18)⟩,⟨Z1215,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3880,Z1215⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1630 u16 16) u31 31),(R (R Z2907 u119 119) u128 128),Z4023⟩,⟨(R Z697 u16 16),(R u98 Z1936 98),Z3434,(R Z4131 u109 109)⟩,⟨Z1027,Z2175,Z3737,Z1027⟩,⟨(R u18 Z1296 18),Z2604,(R (R Z3908 u72 72) u109 109),(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1375,Z2666,(R (R Z3935 u76 76) u117 117)⟩,⟨(R u65 Z449 65),Z1765,Z3086,Z4048⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),Z3553,(R Z4165 u121 121)⟩,⟨(R u82 Z1115 82),Z2232,Z3806,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1413,Z2719,(R Z3959 u78 78)⟩,⟨(R u79 Z550 79),(R u34 Z1800 34),(R u126 (R u125 Z3209 125) 126),Z4091⟩,⟨Z950,Z2067,Z3616,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),Z2329,Z3842,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u29 Z1501 29),Z2870,Z4006⟩,⟨Z625,Z1868,Z3327,Z4117⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3686,(R u18 Z985 18)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2538 u97 97) u121 121),Z3884,(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R Z374 u16 16),(R u34 (R u1 Z1668 1) 34),Z2920,Z4028⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1944 98),Z3458,(R Z4144 u117 117)⟩,⟨Z1039,Z2185,Z3756,Z1039⟩,⟨(R u18 Z1306 18),(R (R Z2619 u55 55) u59 59),(R Z3914 u72 72),(R u18 Z1306 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
