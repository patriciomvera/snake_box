import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s1965736 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1646787) (lf 3187075) (lf 138554169589866)) (node (lf 119309428072601) (lf 12470512450370236071954) (lf 3342675) (lf 119309428072601)) (node (lf 15771984011) (lf 1859683) (lf 105563317338136) (lf 15771984011)) (node (lf 35737953542169) (lf 132506990739664) (lf 12482797626) (lf 35737953542169))) (node (node (lf 13624369291) (lf 7047028807) (lf 3490077) (lf 13624369291)) (node (lf 85772310036618) (lf 1777875) (lf 3309923) (lf 85772310036618)) (node (lf 96768768688294) (lf 128108608413863) (lf 13087506460) (lf 96768768688294)) (node (lf 1414162721943142426) (lf 134156727894226) (lf 131954281152576) (lf 1414162721943142426))) (node (node (lf 5570453523) (lf 129206375243915) (lf 3326259) (lf 5570453523)) (node (lf 88521223381137) (lf 16711885001) (lf 3539313) (lf 88521223381137)) (node (lf 1466419) (lf 136355549880520) (lf 16107044899) (lf 1466419)) (node (lf 106115557187741) (lf 991287) (lf 16643981379) (lf 106115557187741))) (node (node (lf 100615582834823) (lf 8707854109071898132620) (lf 3178821) (lf 100615582834823)) (node (lf 127005338427527) (lf 68725718605853) (lf 1179683) (lf 127005338427527)) (node (lf 3825655859) (lf 13429788193594314358860) (lf 16644423800) (lf 3825655859)) (node (lf 106115490054304) (lf 136905574121656) (lf 16643981408) (lf 106115490054304)))) (node (node (node (lf 1204363) (lf 1745097) (lf 3293443) (lf 136355683172466)) (node (lf 7969822190145161576584) (lf 1744981) (lf 3490139) (lf 7969822190145161576584)) (node (lf 129205167022219) (lf 133056343859394) (lf 126454038577176) (lf 129205167022219)) (node (lf 136902151184567) (lf 1085497268139327664) (lf 126456320278586) (lf 136902151184567))) (node (node (lf 13758505101) (lf 14027399367) (lf 3440927) (lf 13758505101)) (node (lf 10478164998020038606860) (lf 1728711) (lf 3391851) (lf 10478164998020038606860)) (node (lf 1450033) (lf 127558852591782) (lf 128653330300956) (lf 1450033)) (node (lf 102816283967642) (lf 2007157) (lf 737347) (lf 102816283967642))) (node (node (lf 12013723795) (lf 6241755211) (lf 3473723) (lf 12013723795)) (node (lf 105563922071704) (lf 50033349713947) (lf 3449251) (lf 105563922071704)) (node (lf 102816619585683) (lf 1630362445917274154) (lf 12215238710) (lf 102816619585683)) (node (lf 139100906021021) (lf 2039929) (lf 827482) (lf 139100906021021))) (node (node (lf 12282159239) (lf 6510223433) (lf 3293509) (lf 12282159239)) (node (lf 126455515504774) (lf 105181121517887267174711324) (lf 12886081600) (lf 126455515504774)) (node (lf 101717107957927) (lf 16980484331) (lf 12214362166) (lf 101717107957927)) (node (lf 614467) (lf 1711436585663037532) (lf 16107044965) (lf 614467)))) (node (node (node (lf 11208302727) (lf 6912811079) (lf 3514795) (lf 11208302727)) (node (lf 3959660571) (lf 7852433429) (lf 3375457) (lf 3959660571)) (node (lf 1941675) (lf 893029) (lf 136349643374616) (lf 1941675)) (node (lf 136352328261814) (lf 64329148424243) (lf 136351925076026) (lf 136352328261814))) (node (node (lf 936845489248239752) (lf 15638077641) (lf 3178789) (lf 936845489248239752)) (node (lf 6936696433977169445004) (lf 1777753) (lf 3244397) (lf 6936696433977169445004)) (node (lf 16174686383) (lf 108807751456828358694338600) (lf 138548935098396) (lf 16174686383)) (node (lf 68723839311931) (lf 139104664576213) (lf 1597541) (lf 68723839311931))) (node (node (lf 29138736029715) (lf 7315628109) (lf 3350935) (lf 29138736029715)) (node (lf 417827) (lf 1558296054712582170) (lf 3391869) (lf 417827)) (node (lf 102266796662930) (lf 129758144315562) (lf 1597614) (lf 102266796662930)) (node (lf 16980091037) (lf 8121032793) (lf 16241279066) (lf 16980091037))) (node (node (lf 48929945346069) (lf 132505178546321) (lf 3342663) (lf 48929945346069)) (node (lf 1400875) (lf 121510263619740) (lf 15704653930) (lf 1400875)) (node (lf 101167352135830) (lf 16175177933) (lf 12214640694) (lf 101167352135830)) (node (lf 1663171) (lf 139104664527069) (lf 128658296356966) (lf 1663171)))) (node (node (node (lf 110511187370119) (lf 1035937878814244998) (lf 3424531) (lf 110511187370119)) (node (lf 6107389979) (lf 14832836821) (lf 3514795) (lf 6107389979)) (node (lf 1548429) (lf 7047274567) (lf 100066027552796) (lf 1548429)) (node (lf 33539064422427) (lf 134706483716307) (lf 12885688384) (lf 33539064422427))) (node (node (lf 3422740499) (lf 8560262142083443769480) (lf 3244331) (lf 3422740499)) (node (lf 8117414155484147122316) (lf 53332287234073) (lf 3408241) (lf 8117414155484147122316)) (node (lf 12953460881) (lf 136905372803273) (lf 12885426211) (lf 12953460881)) (node (lf 68723839311925) (lf 138554908754132) (lf 16107044931) (lf 68723839311925))) (node (node (lf 1677910035) (lf 14832771277) (lf 3473729) (lf 1677910035)) (node (lf 1315106070263562274) (lf 53332555817037) (lf 3539325) (lf 1315106070263562274)) (node (lf 7852204085) (lf 68726792478797) (lf 15436464230) (lf 7852204085)) (node (lf 175926223011888) (lf 136905641238713) (lf 15435874400) (lf 175926223011888))) (node (node (lf 10330573028832560988180) (lf 131955422724240) (lf 3539279) (lf 10330573028832560988180)) (node (lf 11745452171) (lf 1585320401323098192) (lf 16912613500) (lf 11745452171)) (node (lf 35737953558581) (lf 1657386792527921232) (lf 133053121708086) (lf 35737953558581)) (node (lf 827465) (lf 139104597278908) (lf 138553901154406) (lf 827465))))) (node (node (node (node (lf 1138823) (lf 1679555) (lf 3195139) (lf 133057014022256)) (node (lf 7969714099905612644488) (lf 16309199059) (lf 3359067) (lf 7969714099905612644488)) (node (lf 102816082649227) (lf 106994141352965631956762658) (lf 13087473688) (lf 102816082649227)) (node (lf 35737953443865) (lf 132506990739632) (lf 13087752250) (lf 35737953443865))) (node (node (lf 13624500363) (lf 4899528713) (lf 3522845) (lf 13624500363)) (node (lf 102264984453258) (lf 14564352151) (lf 3342691) (lf 102264984453258)) (node (lf 11812593834) (lf 127008828350631) (lf 10469720092) (lf 11812593834)) (node (lf 103366643826858) (lf 134156727894194) (lf 133053792796736) (lf 103366643826858))) (node (node (lf 82814444134824463330082835) (lf 112163810721930) (lf 3522871) (lf 82814444134824463330082835)) (node (lf 106113677893785) (lf 14564270233) (lf 3309941) (lf 106113677893785)) (node (lf 63225475784723) (lf 59930564976683) (lf 16241279011) (lf 63225475784723)) (node (lf 139101174472891) (lf 942183) (lf 16644595832) (lf 139101174472891))) (node (node (lf 10268893319) (lf 183623811153990) (lf 3195205) (lf 10268893319)) (node (lf 127005875298439) (lf 68725987057749) (lf 1425552) (lf 127005875298439)) (node (lf 3825655831) (lf 139104396091627) (lf 16912859260) (lf 3825655831)) (node (lf 106115489988768) (lf 136905573990584) (lf 16912449632) (lf 106115489988768)))) (node (node (node (lf 1597579) (lf 1745101) (lf 3326211) (lf 138554706460786)) (node (lf 7969822190145161560200) (lf 5973385299) (lf 3539291) (lf 7969822190145161560200)) (node (lf 1450155) (lf 133056612294850) (lf 128653061865496) (lf 1450155)) (node (lf 136901614297241) (lf 1990771) (lf 128655343566906) (lf 136901614297241))) (node (node (lf 13758603405) (lf 14564270279) (lf 3473695) (lf 13758603405)) (node (lf 121506840682651) (lf 1728663) (lf 3457387) (lf 121506840682651)) (node (lf 62126769446953) (lf 127008761233574) (lf 131951865233436) (lf 62126769446953)) (node (lf 1548349) (lf 112434528969722038816768052) (lf 1597530) (lf 1548349))) (node (node (lf 14161207443) (lf 7315497035) (lf 3506491) (lf 14161207443)) (node (lf 105563922071696) (lf 1558296054712647754) (lf 3187075) (lf 105563922071696)) (node (lf 133603213631667) (lf 1630361895557480490) (lf 12483674170) (lf 133603213631667)) (node (lf 12953559197) (lf 8121131113) (lf 15435874394) (lf 12953559197))) (node (node (lf 819738705199775878) (lf 7583965257) (lf 3342661) (lf 819738705199775878)) (node (lf 126456052375686) (lf 139103053717661) (lf 1179738) (lf 126456052375686)) (node (lf 101717107957911) (lf 15906726093) (lf 13087719478) (lf 101717107957911)) (node (lf 680003) (lf 1711436585662906428) (lf 16241279077) (lf 680003)))) (node (node (node (lf 11208417415) (lf 1468229558448218178) (lf 3547567) (lf 11208417415)) (node (lf 6107144219) (lf 14564368595) (lf 3408225) (lf 6107144219)) (node (lf 1548465) (lf 958565) (lf 138548666662936) (lf 1548465)) (node (lf 136351858475160) (lf 7718330451) (lf 138550948364346) (lf 136351858475160))) (node (node (lf 936845490254913676) (lf 14027399305) (lf 3260709) (lf 936845490254913676)) (node (lf 8117288054694580748428) (lf 66526963769429) (lf 3309933) (lf 8117288054694580748428)) (node (lf 106114751783057) (lf 136905372803303) (lf 1425443) (lf 106114751783057)) (node (lf 68723570860085) (lf 139104933028053) (lf 15435874371) (lf 68723570860085))) (node (node (lf 116558434312338) (lf 14027432139) (lf 3375425) (lf 116558434312338)) (node (lf 811043) (lf 1558295504352788506) (lf 3416479) (lf 811043)) (node (lf 133053122240658) (lf 129207784521898) (lf 1425498) (lf 133053122240658)) (node (lf 1581121) (lf 8121032761) (lf 16643981402) (lf 1581121))) (node (node (lf 48932092846103) (lf 131955422757064) (lf 3359055) (lf 48932092846103)) (node (lf 163831125205026) (lf 138553297895580) (lf 16107307120) (lf 163831125205026)) (node (lf 101167352037526) (lf 16980484301) (lf 126456051843126) (lf 101167352037526)) (node (lf 1728707) (lf 139104664395965) (lf 131956831289446) (lf 1728707)))) (node (node (node (lf 109960827576454) (lf 1646665) (lf 3277079) (lf 109960827576454)) (node (lf 50031738707987) (lf 16443449557) (lf 3539297) (lf 50031738707987)) (node (lf 1941693) (lf 6913024071) (lf 102265050841116) (lf 1941693)) (node (lf 1414163272303001642) (lf 134706483716275) (lf 12885729344) (lf 1414163272303001642))) (node (node (lf 5570224147) (lf 1663051) (lf 3309867) (lf 5570224147)) (node (lf 8117414157133615890572) (lf 66526963769369) (lf 3457393) (lf 8117414157133615890572)) (node (lf 16174817457) (lf 136355549880550) (lf 1597475) (lf 16174817457)) (node (lf 68723839311901) (lf 138555110105300) (lf 16107724912) (lf 68723839311901))) (node (node (lf 3691192343) (lf 15906513101) (lf 3506497) (lf 3691192343)) (node (lf 1368103) (lf 68725987057755) (lf 3383707) (lf 1368103)) (node (lf 4094074901) (lf 68727060930637) (lf 15704899690) (lf 4094074901)) (node (lf 175926222979120) (lf 136905641107641) (lf 15704342624) (lf 175926222979120))) (node (node (lf 10330573028832560988168) (lf 1728595) (lf 3162451) (lf 10330573028832560988168)) (node (lf 15772016811) (lf 193520556802136) (lf 11678187544) (lf 15772016811)) (node (lf 35737953558553) (lf 1657386792527724592) (lf 136351656640566) (lf 35737953558553)) (node (lf 827469) (lf 139104060407996) (lf 131957099724906) (lf 827469))))) (node (node (node (node (lf 1204359) (lf 1745091) (lf 3227907) (lf 136355548954736)) (node (lf 7969822190145161576596) (lf 16309182611) (lf 3391835) (lf 7969822190145161576596)) (node (lf 129205167055019) (lf 133606435250403) (lf 10201284632) (lf 129205167055019)) (node (lf 66524816023577) (lf 132506990543024) (lf 12482986042) (lf 66524816023577))) (node (node (lf 10537246859) (lf 5973352521) (lf 3359007) (lf 10537246859)) (node (lf 51131384569883) (lf 1777863) (lf 3342697) (lf 51131384569883)) (node (lf 11812593830) (lf 127558852821190) (lf 10469769244) (lf 11812593830)) (node (lf 103366643826842) (lf 134156727763122) (lf 136352327729216) (lf 103366643826842))) (node (node (lf 10403094675) (lf 128656485138570) (lf 3359035) (lf 10403094675)) (node (lf 106113677893777) (lf 16711884953) (lf 3342709) (lf 106113677893777)) (node (lf 92487031301390908245950482) (lf 1630362445917470794) (lf 16643981347) (lf 92487031301390908245950482)) (node (lf 12685107357) (lf 942135) (lf 16913031292) (lf 12685107357))) (node (node (lf 12282175639) (lf 1712209) (lf 3227973) (lf 12282175639)) (node (lf 100067236438150) (lf 68725987057741) (lf 12214992950) (lf 100067236438150)) (node (lf 3691405335) (lf 16175177963) (lf 102266795671606) (lf 3691405335)) (node (lf 106115221553312) (lf 136904768684216) (lf 15435874405) (lf 106115221553312)))) (node (node (node (lf 1597587) (lf 116561924391106) (lf 3350935) (lf 138555109113976)) (node (lf 1269787) (lf 7852433491) (lf 3244381) (lf 1269787)) (node (lf 1548459) (lf 827491) (lf 131951596797976) (lf 1548459)) (node (lf 136902151184537) (lf 7852679267) (lf 131953878499386) (lf 136902151184537))) (node (node (lf 97317584773257) (lf 15638012103) (lf 3490079) (lf 97317584773257)) (node (lf 121508719730843) (lf 1630359) (lf 3506539) (lf 121508719730843)) (node (lf 12953460911) (lf 1908841) (lf 133051376877596) (lf 12953460911)) (node (lf 35738222026805) (lf 139104933028083) (lf 786499) (lf 35738222026805))) (node (node (lf 12013756563) (lf 7315529805) (lf 3522875) (lf 12013756563)) (node (lf 105563922038928) (lf 12765561280206010400794) (lf 3219847) (lf 105563922038928)) (node (lf 133602945163411) (lf 129758144512202) (lf 12886327360) (lf 133602945163411)) (node (lf 16980123837) (lf 8121131097) (lf 15704342618) (lf 16980123837))) (node (node (lf 1253401) (lf 7584096337) (lf 3162439) (lf 1253401)) (node (lf 3825606697) (lf 139103053652125) (lf 1179744) (lf 3825606697)) (node (lf 100617327796375) (lf 139104396091597) (lf 12214550582) (lf 100617327796375)) (node (lf 811075) (lf 1711436585126035516) (lf 16643981413) (lf 811075)))) (node (node (node (lf 13356032135) (lf 15503794375) (lf 3383707) (lf 13356032135)) (node (lf 50031738724379) (lf 14832804051) (lf 3473761) (lf 50031738724379)) (node (lf 1450125) (lf 1892455) (lf 10469269532) (lf 1450125)) (node (lf 136352328261784) (lf 7718199347) (lf 12885450816) (lf 136352328261784))) (node (node (lf 1543675923) (lf 15638143177) (lf 3309861) (lf 1543675923)) (node (lf 8117414157133615939732) (lf 53332287332377) (lf 3285391) (lf 8117414157133615939732)) (node (lf 132504104607919) (lf 132506789404873) (lf 12214255651) (lf 132504104607919)) (node (lf 68723570860061) (lf 138555110105330) (lf 15436636262) (lf 68723570860061))) (node (node (lf 116558702747794) (lf 14832738507) (lf 3408193) (lf 116558702747794)) (node (lf 827433) (lf 1810525) (lf 3473789) (lf 827433)) (node (lf 133053390676114) (lf 1941613) (lf 1425504) (lf 133053390676114)) (node (lf 35738222010417) (lf 8120901689) (lf 16912449626) (lf 35738222010417))) (node (node (lf 48932092846101) (lf 114912656949392) (lf 3408207) (lf 48932092846101)) (node (lf 163834346430498) (lf 138553297830044) (lf 16241524850) (lf 163834346430498)) (node (lf 100617260679318) (lf 1135039063399416012) (lf 128655075131446) (lf 100617260679318)) (node (lf 1859779) (lf 139104597410012) (lf 133056342933606) (lf 1859779)))) (node (node (node (lf 109961364447366) (lf 5436416071) (lf 3424537) (lf 109961364447366)) (node (lf 102814874558611) (lf 16443482325) (lf 3162467) (lf 102814874558611)) (node (lf 1941645) (lf 128108608643271) (lf 105563585773596) (lf 1941645)) (node (lf 1414163272303001626) (lf 134706483585203) (lf 126456722931776) (lf 1414163272303001626))) (node (node (lf 3422773267) (lf 6107537483) (lf 3326251) (lf 3422773267)) (node (lf 221207) (lf 16711885013) (lf 3482023) (lf 221207)) (node (lf 16174686353) (lf 131957033582792) (lf 15435874339) (lf 16174686353)) (node (lf 11658900734477227950108) (lf 991347) (lf 16241279043) (lf 11658900734477227950108))) (node (node (lf 1252030384833749010) (lf 15906611405) (lf 3522881) (lf 1252030384833749010)) (node (lf 100617059360903) (lf 53332555816989) (lf 10201727000) (lf 100617059360903)) (node (lf 7852236853) (lf 13429734148749317144652) (lf 16107552880) (lf 7852236853)) (node (lf 106115288670369) (lf 136904835801273) (lf 16107044960) (lf 106115288670369))) (node (node (lf 101715094462613) (lf 63228026200147) (lf 3277139) (lf 101715094462613)) (node (lf 12550758539) (lf 193520556802128) (lf 100065759117336) (lf 12550758539)) (node (lf 66524816023607) (lf 1657386792259289136) (lf 138550679928886) (lf 66524816023607)) (node (lf 827477) (lf 1139544861982818492) (lf 133056611369066) (lf 827477))))) (node (node (node (node (lf 1597575) (lf 1679561) (lf 3260675) (lf 138554572243056)) (node (lf 7969822186296669536392) (lf 1089987672217763986) (lf 3473755) (lf 7969822186296669536392)) (node (lf 129204361715851) (lf 128658297348290) (lf 10201333784) (lf 129204361715851)) (node (lf 106115288719513) (lf 132506722107568) (lf 12483035194) (lf 106115288719513))) (node (node (lf 10537279629) (lf 7047159881) (lf 3408159) (lf 10537279629)) (node (lf 10478164998020038606868) (lf 1777815) (lf 3359083) (lf 10478164998020038606868)) (node (lf 11745444006) (lf 127558852821158) (lf 126454307012636) (lf 11745444006)) (node (lf 103366643761306) (lf 133605831098546) (lf 138551351017536) (lf 103366643761306))) (node (node (lf 12013707411) (lf 1679437) (lf 3391803) (lf 12013707411)) (node (lf 106113677861009) (lf 1117012018828214424) (lf 3252619) (lf 106113677861009)) (node (lf 92487031319405306755432466) (lf 1630362445917470762) (lf 16912449571) (lf 92487031319405306755432466)) (node (lf 16980091067) (lf 843831) (lf 786522) (lf 16980091067))) (node (node (lf 12282159251) (lf 6510223437) (lf 3260741) (lf 12282159251)) (node (lf 126456052433063) (lf 68725987057693) (lf 12483428410) (lf 126456052433063)) (node (lf 11437233557518980268054) (lf 139104127639757) (lf 105565330604086) (lf 11437233557518980268054)) (node (lf 581699) (lf 2072701) (lf 15704342629) (lf 581699)))) (node (node (node (lf 106662426919046) (lf 1630279) (lf 3482023) (lf 106662426919046)) (node (lf 1946378259) (lf 7852466261) (lf 3318163) (lf 1946378259)) (node (lf 1400973) (lf 860261) (lf 133051108442136) (lf 1400973)) (node (lf 105565532897432) (lf 7852679251) (lf 133053390143546) (lf 105565532897432))) (node (node (lf 792721505079361672) (lf 14564335817) (lf 3522847) (lf 792721505079361672)) (node (lf 121508719763613) (lf 118761350283414) (lf 3539307) (lf 121508719763613)) (node (lf 11879702673) (lf 66528037642313) (lf 136349911810076) (lf 11879702673)) (node (lf 35738222026781) (lf 136905641320661) (lf 1597536) (lf 35738222026781))) (node (node (lf 14161436819) (lf 5436448781) (lf 3326269) (lf 14161436819)) (node (lf 352291) (lf 1558296054712647706) (lf 3375485) (lf 352291)) (node (lf 133603213598867) (lf 129758144512170) (lf 1425475) (lf 133603213598867)) (node (lf 139101174472861) (lf 8121131065) (lf 16107044954) (lf 139101174472861))) (node (node (lf 31337759301653) (lf 132505178579089) (lf 3211591) (lf 31337759301653)) (node (lf 7046832169) (lf 138553297895628) (lf 15436218470) (lf 7046832169)) (node (lf 101167352135846) (lf 16980517101) (lf 12214599734) (lf 101167352135846)) (node (lf 1630403) (lf 14020088509751603462204) (lf 16912449637) (lf 1630403)))) (node (node (node (lf 145140367032329) (lf 15503777927) (lf 3326217) (lf 145140367032329)) (node (lf 6107127827) (lf 16443416787) (lf 3490145) (lf 6107127827)) (node (lf 1941681) (lf 7047274595) (lf 11678220316) (lf 1941681)) (node (lf 1531963) (lf 63228563054643) (lf 12885639232) (lf 1531963))) (node (node (lf 1812111379) (lf 15638012041) (lf 3326245) (lf 1812111379)) (node (lf 8117414157133615939724) (lf 66526963769417) (lf 3375473) (lf 8117414157133615939724)) (node (lf 132503030849681) (lf 136904835915977) (lf 12482723875) (lf 132503030849681)) (node (lf 35738221977629) (lf 136355885498580) (lf 15705071722) (lf 35738221977629))) (node (node (lf 1237015) (lf 15906480331) (lf 3440961) (lf 1237015)) (node (lf 827445) (lf 53332555817045) (lf 3506557) (lf 827445)) (node (lf 7852171315) (lf 68727060930667) (lf 1425509) (lf 7852171315)) (node (lf 175926223011896) (lf 136905641238745) (lf 827488) (lf 175926223011896))) (node (node (lf 10330428896601853558792) (lf 131955422757008) (lf 3457359) (lf 10330428896601853558792)) (node (lf 12550791339) (lf 53332555800657) (lf 16644178040) (lf 12550791339)) (node (lf 1515577) (lf 1974385) (lf 131953610063926) (lf 1515577)) (node (lf 696393) (lf 139104597409980) (lf 136354877866086) (lf 696393)))) (node (node (node (lf 11476885643) (lf 5973286983) (lf 3522841) (lf 11476885643)) (node (lf 102814874558603) (lf 16443416725) (lf 3195235) (lf 102814874558603)) (node (lf 1062952877965000844) (lf 128108608643239) (lf 10469531676) (lf 1062952877965000844)) (node (lf 1414163272302936090) (lf 133605898215603) (lf 128655746220096) (lf 1414163272302936090))) (node (node (lf 5570256915) (lf 7181393995) (lf 3309875) (lf 5570256915)) (node (lf 19193348118) (lf 14564368537) (lf 3506545) (lf 19193348118)) (node (lf 132504104607889) (lf 136355080093896) (lf 15704342563) (lf 132504104607889)) (node (lf 12953559227) (lf 991335) (lf 16241942642) (lf 12953559227))) (node (node (lf 10268893331) (lf 14832738445) (lf 3547567) (lf 10268893331)) (node (lf 127005875364007) (lf 68725718605909) (lf 10470162460) (lf 127005875364007)) (node (lf 1499191) (lf 13429788191944845590604) (lf 16241770610) (lf 1499191)) (node (lf 106115490054320) (lf 136905574121688) (lf 16241279072) (lf 106115490054320))) (node (node (lf 101715631349911) (lf 63228026183699) (lf 3293523) (lf 101715631349911)) (node (lf 15772115115) (lf 193520556769360) (lf 102264782405656) (lf 15772115115)) (node (lf 66524279136281) (lf 132507057856721) (lf 105565599039546) (lf 66524279136281)) (node (lf 11953940565911115726914) (lf 3162371) (lf 136355146301546) (lf 11953940565911115726914))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98a307c31106bd 0x8bc106461184da 0x109626d84248c27 0x142230ac0bf08a6) (w 0x136c22946178576 0x177415d850c8c33 0x26405f461b8c0a 0x1176209845c8c3b)) (q (w 0x185e2fb86170bb1 0x83230fc3050649 0x109424842c38586 0x188e26d84448c43) (w 0x123c21a46258922 0x189e0ff80d908d2 0x12da314c17702e1 0x984106462b89b6))) (q (q (w 0x18be02683a68c5b 0x12c2217c413085d 0x7fc1af8465098e 0x18c6082812686bf) (w 0x18603080dd02e5 0x18ce2e782dd0a55 0x18d61df83c10ae5 0x18d42bd83c70bed)) (q (w 0x18de0a7800e8c6b 0xefc2e883050b95 0x4400e4639877a 0x18f609883828c77) (w 0x18fe1aa83570b9e 0x3ec320c1310245 0x43408883f68c87 0x191e31184528c8b)))) (q (q (q (w 0xc9a324c3630701 0xb141f2464b81be 0x193e1d683a48c9b 0x124a328c3630699) (w 0xbf4329c4d109a6 0x195e24c84968cab 0x196e17e865988b6 0xbf223bc4bd08ed)) (q (w 0x134c22a465d8c42 0x136c241465f89a2 0x112a331c4910cc3 0x134c22346658822) (w 0x19963328488888f 0x133a333c5ab001d 0x171400746698cc2 0x19ae2c1800e8b8b))) (q (q (w 0x7341fd811703c5 0xb0e15f82c28cdb 0x762337c0df0241 0x5040ce46718cb2) (w 0x19d62b5800e8ce7 0x78a33bc0f90245 0x19ee0e68679825a 0x134233ec0df02e9)) (q (w 0x1044216467f89a6 0x1a0616283e2885b 0x15bc2cc817d0bc1 0x104424b82fc8d07) (w 0x1a1e23081fe8d0b 0x103606c840d086d 0x68a21bc3ad07c5 0x1a260df81df0216))))) (q (q (q (q (w 0x1a2e0d2801f0345 0xd42346c1050241 0xf042d2468f820a 0xf042f046918ace) (w 0x125c17e86938ade 0xeb41d144118822 0x1a5e182834e8d2b 0x11ca34cc0df0249)) (q (w 0x1a76248869b89b6 0x181a34fc4d30909 0x78a350c5f90666 0x37c19446a38276) (w 0x1a9e06f81268d4b 0x1aa60d881af0a61 0x1aae2c481af0a4d 0x1ab629681af0b1d))) (q (q (w 0x1abe28b81bb0ac5 0x1ac60f781f50655 0x3a359c103024d 0x40c09146b58aa2) (w 0xe0c118833e8d6f 0x8d41c346b9870a 0x103c25d46bb845e 0x178c17085c68d7b)) (q (w 0x46c1a846bf8a4a 0x136c25346c1821a 0x1b161aa83828d87 0x75a363c1490349) (w 0x672364c3eb0cbe 0x1b360eb86cb8c8e 0x10c4367c4cb07fd 0x2368c0d90002)))) (q (q (q (w 0xd1a1ffc40107fe 0xd221a3c415094e 0x19fc25c4401894e 0x100620a8400894f) (w 0x10560bd817d0a21 0x153225cc647033d 0x11320bec54902fa 0x188c26744138826)) (q (w 0x7c0108352889b 0x11ce31584728c8f 0x103e25d840f08b1 0x1124315c4bd0955) (w 0x43408981228893 0x1126224819e8da7 0xfea254c4d30951 0xe0236ac1ab06aa))) (q (q (w 0xa741fd46d7866a 0x1184265847a8db3 0x1b6e0e183f888f7 0x169236ec35707d9) (w 0xd5c1bd417f82fe 0x1b8614c820c8dbf 0x832371c33f0701 0xee41ef46e5852a)) (q (w 0xcb41d483de8dcf 0x1bae19e83de8dd3 0x7fc00086cf08c1 0xfce1f983ba8d9f) (w 0x1bb61f5844d0335 0x6a2377c14b02e9 0xa6c1fa46f18296 0x19c633882fa8de7)))))) (q (q (q (q (q (w 0xbce179820b05e9 0x6a217ac499097d 0xe8237ac14b01fe 0x1b2c0ec46f7853a) (w 0x1be609981228d97 0x1bee0338069001d 0x1bf605f862105f5 0x109a37fc14b074d)) (q (w 0x8f4367470189a6 0x1c0e18283a0847b 0x75a382c11b07e9 0xd5c1a247078376) (w 0x1c2e19983868e13 0x12120f0c0c303c1 0xb4430e87018e02 0x24c168470d8132))) (q (q (w 0x45c1c0470f847e 0x121a389c3870e23 0xb2c25584bd897a 0x3a255c23f0696) (w 0x83238ac0e101f2 0x1c5e35d838306e2 0x2fa310c62105fd 0x7c412147198122)) (q (w 0x1c7616d82d08e37 0xb3c38fc66305f5 0xbd617a84968e43 0xeea24bc14b0745) (w 0xd941a0472386d2 0x1c92393c3af0e4b 0xe8c149816907c6 0x1c9610687270742)))) (q (q (q (w 0x26425d84bd05a5 0x1bd4136854b06f2 0x12ee2a9827b0aaa 0x157425d87230741) (w 0x1c941048335066e 0xc94195832d01ca 0x12ee1aa83050aa2 0x6ac2a6817d03ad)) (q (w 0x145c37a81a70382 0x1c7404c80930a96 0x134c26d84550906 0xb6c1f484d1099e) (w 0xebc1d885610ac6 0xe842aa820d0752 0x154c25d82a9042a 0x8ec120802106aa))) (q (q (w 0xc142a88353069e 0xbfc34e826282fb 0x12f615e82ae8977 0xebc15e83650dd5) (w 0x188631080be8d3b 0x1a7237ac26d06f1 0x1bc234ec3af0e06 0xefc2ac47238212)) (q (w 0x1ca634e87258ac2 0x5f6394810102f9 0x1582395c26d0ab9 0x124c17d472d877e) (w 0x1a741e085608e5f 0x1cc608883528d3b 0x1cce37d8219055d 0x15240a683a50536))))) (q (q (q (q (w 0x3c39883050d3a 0x5f4121855102fa 0x145a0bec20b0aa2 0x11ac0ff469d8392) (w 0xc9400a832688d7 0x1ca418283a10e4e 0x197c1f6417d82fa 0x1c9e13282fc8cbf)) (q (w 0x98a394c1090c6d 0x1174383473584ca 0x117c22147378936 0x1ce60da819c8887) (w 0xde439dc2f505f1 0x134c26883ec8e7b 0x1cfe0d1854a89a3 0x18443a0c47306f1))) (q (q (w 0x4c074474384da 0x8323a2c16f02e2 0x15440be874786d6 0x1d2633182fc82fb) (w 0x1cfe0d581b10e7d 0x7fc24e84cb08c1 0x1544141874688c3 0x12c0b8417d82fa)) (q (w 0x127638283f88097 0xfa2232c46503fd 0xf34253c379094e 0xd04192470587a2) (w 0x1d2e19683788e8f 0x152a3a6c33307bd 0xeb41fa474f8132 0x1d4e24882fc8ea3)))) (q (q (q (w 0x1d56078823b06a1 0x1d5e1d283db02e1 0x1ca42a580990341 0x86415787570282) (w 0xf1c2a485530aa2 0xaba3acc0f10ab2 0x52c3778757002a 0x5c40c4854c8eb7)) (q (w 0x6840cf81410362 0x1d643ad854b0132 0x15641e385490aa6 0x136c3a9475981e2) (w 0xb6c3ac8445888a 0x1bea3acc5530aaa 0x15441a887590202 0x15742aa826d02fa))) (q (q (w 0x1d762ac83c70a92 0x1ccc007814d0ead 0x83c15747338df6 0x11d417c86110562) (w 0x121426d84d30922 0x152c04c82d10906 0x90437d87330eb6 0x154416d875d0476)) (q (w 0x15742aa826d0aa6 0x12162ac83c70a92 0xbe407886250335 0x52c15883510a96) (w 0xb5412a81ab0282 0x1d441fb83a50dd6 0x15242428563075a 0x9b42ac817d078e))))))) (q (q (q (q (q (q (w 0x1544106855d0aaa 0x134e04c82d0890b 0x1c92234c46903fd 0xeec1d04485890a) (w 0x1940c3817089b7 0x1c9612a86c08c4b 0x1cce1c2813d09c5 0x1214399826f09c5)) (q (w 0x12160be8551041a 0x264049869d0a95 0x11ee23d81fe8d3b 0x90a244c4990911) (w 0x1d6410c83510006 0xf1c2a4816b097a 0x5f42a8873304ca 0xaf41f186eb0416))) (q (q (w 0x156424283af074a 0x15c10c84bc8eaf 0x8ec121870d0006 0xb540e386c10a96) (w 0x5f42a8875107ee 0x121624283af0416 0x121624287570ac5 0x120e0eb86190905)) (q (w 0xbea242c4850aa5 0x8c12146198e6e 0x158a39bc34f069a 0x1d5e16a82db07ea) (w 0x12162ac84850e59 0x82c01185510485 0x5f4182834d0d2e 0x11341f54243890a)))) (q (q (q (w 0x15340d886ec889b 0x42c07f81df0a96 0x5041d480f107b2 0x3c0a680e48ddb) (w 0x1bb41928327002a 0xfec2b184db05b6 0xe9c011810d0742 0x154c12a85550d2e)) (q (w 0xd342a88243041a 0x90e242817d060a 0xc22242c18907c5 0x11c02a430983ea) (w 0xa1e0f982868ddb 0x91210cc1ef0431 0xa741f9424583e2 0x3d606780f487e7))) (q (q (w 0xcc2109c1e70425 0xc4c1d54331861e 0x51e06881468757 0xd820a2c0d10289) (w 0xc441ae43618622 0xa060f5828086bb 0xc0a079c0cf01e5 0x7a411e430381a6)) (q (w 0x8f6204800083d3 0x2204c40b0001 0x101400044038806 0x62038000880b) (w 0x362021c4190085 0x10cc06c44078862 0x36621a80d88817 0x7fa20cc46303fd))))) (q (q (q (q (w 0x132420e41ff88ce 0x10e2648042883b 0x107a210c4990841 0x117c211441f88be) (w 0x10c6265846c8847 0x100a219c4cd093d 0x133420c4403899a 0x101626384048833)) (q (w 0x221ac4c708c9 0x12d42054001896a 0x7fe25a81fe8817 0x8f222fc48f08fd) (w 0x123c234423d891e 0x105e228841688c7 0x110221ec4510879 0x1144227444188a2))) (q (q (w 0x10262288408889f 0x7b618681ed0605 0x3a181c1f5060d 0x16d4007430d83ea) (w 0x11962df800e88a3 0x3a233c5bb001d 0x16dc00744698a42 0x11fe34f847488db)) (q (w 0x1b8c08b833f070d 0x123e04a8738867f 0x75a0b5c16b02a1 0x25428b4499835e) (w 0x12d612e8384893f 0x131e0d2801f0141 0x13260d4810d0349 0xfba0ccc1990691)))) (q (q (q (w 0x19fc0cf82d10686 0x10fa1a1c4470d3e 0xa5437b43ef847a 0xe8c14b83a6887f) (w 0x133608d83f88997 0x2541f6866905a1 0x1d32290c1b505c2 0x72c0f146f7875e)) (q (w 0x1ce6170870e8e5b 0x7623acc3010689 0xeec1d2465f8cbe 0x7b420484a28eb7) (w 0x1d7e0d583ec8ebb 0x5043b0c27b0749 0x1d960ca81708ec7 0x18a23b3c3330e25))) (q (q (w 0x4a432f46298282 0xccc1c0838706aa 0x14861ab85208cbf 0x1ad23b4c4a90689) (w 0x7a23b5c06700d2 0x83c131476d84fe 0x1dc622e81d68edf 0x15823b4c76908e9)) (q (w 0xe441674773877a 0x98a3bac3eb091e 0xe12239c37908e6 0xf0c2ac477786ca) (w 0x1dee1aa83788ef3 0x118c259477d87ea 0x4a41be435d86ba 0x1dfe1ab83788967)))))) (q (q (q (q (q (w 0xe541c7844d091d 0x23405f444d85c2 0x1e061d9849c891f 0xf8a3c1c3650705) (w 0xfac3c2c1770752 0xb8404a87748f0f 0x76c207837c8eeb 0x24c17082ce881f)) (q (w 0x7860c381e08f13 0x133616a84cd0ead 0x120410981f70501 0xb4401f840908e2) (w 0x145a240c6110596 0xb5416e83fb03a2 0xd861b083448f17 0xfea3acc3550eb1))) (q (q (w 0xb541b6878d83a2 0xe123c7c2dd0a2e 0x11ec14047918226 0x1e4e109861088f7) (w 0x11c23cac65705f1 0xb2c3c9827f0812 0xbac176820c8f2f 0x1cca3cdc3fb0f33)) (q (w 0x1e6c28b473384ca 0x1e6e2a880930d3a 0x8ec165479d85a2 0x90c182827b069a) (w 0x156c11f879c8f3f 0x1e8e3a487a18f3e 0xefc1e887410f25 0xd540be855b047e)))) (q (q (q (w 0x157c2ae878b056e 0xb6420c846f05ee 0xadc159854f0aae 0x11c401f84088f17) (w 0x1e4c16582d10f4b 0x1cf42ad832f047e 0x14cc2a7835502fa 0x7b43b447a784da)) (q (w 0x118c23784a10f26 0x8fc25d47698832 0x1bce14c86f28f27 0xbe424886610f39) (w 0x98c23782128f53 0x1eae15b82f70832 0x156418282a90e8d 0xef42af8243077e))) (q (q (w 0xc923d6c5610ab6 0x78a3d7c215066a 0x85419247b1827e 0xde434284be8f67) (w 0x1ed6136835507a2 0x1dcc2af87a30ac5 0x156c18287368f47 0x124433082cb047e)) (q (w 0x854157827b05fa 0x152403287a3040e 0x1ed41df83c10ab2 0x1dcc2af82b10aa2) (w 0x9b42b082bb09f6 0x81c39b47b58aba 0x156c18287ad0f6f 0x1c142ac835506ae))))) (q (q (q (q (w 0x15842a887b5077e 0x157413687730abe 0x1ed618287ae8f5b 0xe023dcc03f0501) (w 0xe0a114c22d0452 0x5f23ddc3850462 0x117c25047bd8f6a 0xd1401f81ed0502)) (q (w 0x1984361871d0596 0x158a22fc3e9099e 0x8fc22f87bf86de 0x157c1aa87bd0ab6) (w 0x38c19547c18ab2 0x90414286b5042e 0x1ed41a687370486 0x1532120c551060a))) (q (q (w 0x1f0e094813f03b6 0x122c1c284e308ba 0x158c3d187a104ca 0x1f042ac83d50abe) (w 0xacc3d683bf079a 0xb2a3d0c7730ac2 0x98a3d1c71d0f72 0x1f0c27147b98426)) (q (w 0x1ee413283850f87 0x122c243845d08ee 0x7fc237847d0f46 0x155c22f83590832) (w 0xbc20ffc23f0a9e 0xe641fa83f703a2 0x82411487af055e 0x7fc2b187a1040e)))) (q (q (q (w 0x1943e082410ab6 0xf541e685590a92 0xadc15883bf0782 0x13ec3b9855f0566) (w 0xace3d685610576 0x1ee23d0c12903b5 0x8fc16582d10f4a 0x854196861f0ab6)) (q (w 0xd543d3873d0436 0x156413685330a9e 0xc143db879e8f47 0x8fc24047a78aa2) (w 0x19843d187a70ab6 0xefc24885590d36 0x14cc2a7826d05f2 0xacc3b9855f0ac2))) (q (q (w 0xfa41b685628903 0x1544144828d041a 0x1ef412047a386aa 0xd1401f875c8483) (w 0x198436182d10596 0x1d7611f82f90922 0x1b0c1a2830109b5 0x1e8c10684cf06da)) (q (w 0xfc13d847b0512 0x155c2a882d10596 0x1c7c1aa855f0a9e 0x157c2ac82410ab6) (w 0xa2419a87128513 0x1d74132826904ce 0xacc299854f06aa 0x1524120855b047e)))))))) (q (q (q (q (q (q (q (w 0x15841df85590782 0x1dcc2af84810aba 0xa040fb87b88513 0x4201847d08de) (w 0x198416882cb007e 0xfe17c84910d36 0xfa0fbc13d0709 0x156c11f82890e66)) (q (w 0xf042ac85490482 0xacc240855d077e 0x157c2b085330a9e 0xc141a642898ee6) (w 0x8ec11f855b0567 0x153c2ab85590f56 0x156a240c2d705b2 0x1eac3aec23f06d2))) (q (q (w 0xd541bc84b70d36 0x155c17b82db0ac6 0x1e8e16b82d90a9e 0x1e2e16d878b0ac5) (w 0x9ec169869d07f5 0x8fc3c58215055e 0x1a7c25b83790c1e 0x1e8c24084750d36)) (q (w 0xb6c2b182d50aba 0x12c42af82f70562 0x153c2ab82b7086a 0x12062ac82d705b2) (w 0x1eac23a84a906c1 0xddc120855b047e 0x7b42a480650902 0xefc1e083d10ab2)))) (q (q (q (w 0x118c27d84b10942 0x155c15b82bb086a 0x1dcc2af85610a9e 0xa2416b82db05b2) (w 0xade14183a08483 0xec415b43618536 0xa2416d87be856f 0xb7428b82d50f1a)) (q (w 0x120614482db0ac6 0x1a6c30f84b70e95 0x157c3b487b90ab6 0x1064237826d0ab2) (w 0x8543ae854f0aae 0x10661aa85590436 0xde425f865705fd 0x8fc3b4832f0943))) (q (q (w 0xd5420c817d0ab6 0x1dcc2af854f0aae 0xb6c2b182d705b2 0x15841df82410512) (w 0x1e34240855d04da 0xb6c16e85630a2e 0xba2120c28905aa 0x1292144c435091a)) (q (w 0x194c17d42e9881a 0xbea20cc3eb065f 0x154a21ac1d70cb2 0x1bb404342418482) (w 0xcac11683268903 0xacc12a8736891b 0x54c0d442b3860a 0x12fe32e80be8963))))) (q (q (q (q (w 0x183e11782350c91 0x69a324c39907ed 0x426084865d813e 0x192439b469d8d6a) (w 0x1d2e07f81a68c93 0x5ba120c2410aa9 0x1034262475d8296 0x4ac02c86d08ed3)) (q (w 0x75c0ed80bf036e 0x1b123b9c45d085e 0x1cc41a646c58252 0x5dc1d483e08e63) (w 0x117433f81d707d6 0x99417e849b0926 0x77a32fc3330cbe 0x54072478b8312))) (q (q (w 0xfd61b683f48f47 0x1e8e19387a30649 0x9d23d3c15502e9 0x1eae1c18381027a) (w 0x8323d6c3390419 0x1eca3dbc2c1057a 0x6340f247b3866e 0x1efe14e86e68f7b)) (q (w 0x184a3e0c3330e9a 0x1b9a309c29904b2 0x1b9a3e2c2090672 0x44c1c147c7866e) (w 0x1f261b1833307f6 0x1f2e1b486c107f5 0x1eea3e6c18d07c9 0x75a3e1c1770f86)))) (q (q (q (w 0x6c40ec47cf8362 0xcb41eb877c8fa3 0x69c02681528efb 0xcb419241538346) (w 0x1ad636386b48fa7 0x1eaa363c14902e9 0x1f14373820b06ca 0xde23e2c2410666)) (q (w 0x125435e83e90dd2 0x12f2374c4930cfe 0x2fc167805704f6 0x19c0d5869c897b) (w 0xe3c15783eb00d2 0x1a761e2854904f6 0x2642a581c50e95 0x12f404680930a2e))) (q (q (w 0x3fc08f44bd863a 0x138c2a58129004e 0x6ac0d886af03b6 0x5dc0c483eb0a9a) (w 0x12f41ef83e50752 0x1f1c10644bd8ac6 0x9042a88737097a 0x1a742a544bd8aa6)) (q (w 0x24c04c820f0a2e 0xb6c16582d10c22 0x19fc24886610d36 0x9ec157469d8926) (w 0x1abe05f82cf00ae 0x1cde04c80ff0a95 0xd441a6831d0d5e 0x82c373869d0476)))))) (q (q (q (q (q (w 0x19fc3748355097a 0x124c22e842f0cc2 0xb6c17e849b0922 0x157413683c50a92) (w 0x157c2b185530482 0x157c3bc85550f8a 0x1a761b4878c897b 0x1eac17e86590f85)) (q (w 0xb541f2826504b2 0xd8c3e483330702 0x145a3a5c2410aaa 0x1f0e16a82dd0d3a) (w 0x1e6c17687730a2d 0x153c2ab8551041a 0x75c0d583fb0a66 0xb24357455788ba))) (q (q (w 0xc5410d82150f2e 0x6242ab854c8ee7 0xf7c1f283b302ee 0xd3420d831d00ba) (w 0x1abc168823b0002 0x9fc3b9879b017e 0x126c21785330a9e 0xda424886610d36)) (q (w 0x15242a987c305fa 0x1554136855f078a 0x90425e874b0aba 0x17607f83508003) (w 0xb2c04c823b0a96 0x19841b48001059e 0x9b43e182fd0922 0x15542a9874b0aba)))) (q (q (q (w 0x62af8779097a 0xe3420dc6c30e11 0xd5c1bc84a7096e 0x1564199855d04da) (w 0x157c120832d0786 0x154c16d855b047e 0x135c1328684871b 0xdd408b83e9070e)) (q (w 0x1ba417e437586aa 0x155e1368357097b 0xea41ba87ab0aba 0x1b9c1ef82090416) (w 0x154c16d855b0482 0x42aa8563071a 0x2340d3874e86eb 0xd241c980f105a6))) (q (q (w 0x12dc33086c3068a 0x156c11f835506f2 0xfec2ae826d0abe 0xb5416e851703a2) (w 0xf0c2ac8333065a 0x19843cb46858abe 0x1cf425b821f0d36 0x9b411f874306f2)) (q (w 0x11d434f879c843f 0x1abe3a4879c88eb 0x9b4342821f06aa 0x156419983370aba) (w 0x14cc2a7832d0786 0x42ad823f0abe 0x9041ba85550aa6 0xc94132876e843f))))) (q (q (q (q (w 0xdcc1fd46858702 0x7443d9820d0e87 0xf0c1ef85590766 0x157c16a82dd0a2e) (w 0x1544000830b0aa6 0x87c12083750aaa 0xdcc23a86848e97 0x15441ef83b3041a)) (q (w 0x157413686ae88eb 0x1ecc106837308ea 0x154418583df0766 0x154c000855b047e) (w 0x87c12083750aaa 0x62af87790e96 0x1ea10fc27d0ed9 0x77c2a680bd03aa))) (q (q (w 0xe3c11183eb0356 0x1c7416582630f2e 0x126c20f85330a9e 0x19fc24886610d36) (w 0xb6c13682f90926 0xc7c0b9407b8252 0x8ec153834d017b 0xd5435e837d00f6)) (q (w 0x9b417c873d092a 0xf741c683330aba 0xb6c18a82b1065a 0x13ec1e285490aa6) (w 0x4120855f058a 0x138c09e838680f7 0x88e132826d0aba 0xfac0d581090d69)))) (q (q (q (w 0x2341c785170a96 0xc2c07180930132 0xc94194871d0596 0xf142a48551054a) (w 0x19fc24886610abe 0xac416d82f90926 0x9f620284388213 0xe5416481a101ea)) (q (w 0x8fc299854f04fe 0xdd60d886708593 0xd440d383550ebd 0x152c1aa805c871b) (w 0x8ec1c782c907d2 0xe3202ec23f0ab6 0x23404c854b01fe 0xb2402e82ce8593))) (q (q (w 0x42411d823f0ab6 0x124c20986610cfe 0x88c17c849b0922 0x157c2a982db00f6) (w 0x1ea202ec0010562 0x1af43be82d504ba 0x157413682ff092a 0x15443db82b10666)) (q (w 0x198c168407b8582 0x1e6c3e182fb0213 0x1ec192830b06ce 0x158c1588553054a) (w 0x15443db855500ba 0x1ee00082410582 0xc205ec3dd0179 0x1f2c085810f0c26))))))) (q (q (q (q (q (q (w 0x138c05e83290c76 0xd341a882a5054e 0x8ec11f855b06ce 0x1edc16082c500f6) (w 0x157c2a883c50a92 0x1742b180010aa6 0x157c3bc82410aaa 0xb0415082428003)) (q (w 0x1d2202ec0010482 0x5f43cf807b84da 0xb6c19983370aba 0x4043b540bd8ac6) (w 0x90c11682ae8203 0x9ec39b82ce8593 0x1daa080c1010592 0x264164854b0e46))) (q (q (w 0xb2c168827b011a 0x402164c26d0e92 0x40611d83510e92 0xb2a164c26d0592) (w 0x1ccc080838d8e92 0x157419c824304f6 0x9b425e41018592 0xd540be83390aba)) (q (w 0x15242b182db0202 0x17405e8559078e 0x68a05ec2410002 0x152c164c14b01fe) (w 0x153436481ab0362 0x1e8a1eec1770312 0x15241e38559060a 0xf7c1f283a907ba)))) (q (q (q (w 0x412082db017a 0x15542a9856300ba 0x152c24f872080bb 0x1d5c13d81c705da) (w 0xd9c121875107ee 0x154415887b70582 0x1f0c08040bd875a 0x155405e83df06d2)) (q (w 0xacc3a84101875a 0x5f62a8833702fa 0x15641e381010a91 0x155405e83df02fa) (w 0x402e8553075a 0xccc395405d8482 0x14cc2a78559007e 0x9b41ab873c817b))) (q (q (w 0xc1c15083a08203 0x154405e817d862a 0xf5c11f80010716 0x9042ad82b105b6) (w 0x153c111803e8487 0x88e000838b0a66 0xbe418b841b0921 0x153218bc26d0202)) (q (w 0x1c5c09d812906ea 0x1bfc2a582b10aa2 0x152415e80010542 0x88c18b855d078e) (w 0x8fc15882db0482 0x152c0d88482862f 0xe221eec54d0596 0xc1c18b4405827a))))) (q (q (q (q (w 0x8fc2a88223062a 0x90c16d82b10ab6 0xc5e0d8865e8487 0x1742aa82430ac5) (w 0x2f626680bc8487 0xbfa0bec55102f9 0x9b42a681d70cb2 0x145c2ae81ab039e)) (q (w 0xb5416e878f07f2 0x2f41f0822302ee 0xe2c2a887b702fa 0xeb4158855b047e) (w 0x155412180010482 0x52c1ee40bd80ba 0xe8c0bb818904f6 0x90400083e30742))) (q (q (w 0xb6c2ab417d85b6 0x2643a4871c8447 0x90e16d86ff0a96 0x1ccc121827b0719) (w 0x15641e3854905b6 0x5f41d7820d06e2 0x156418383c70a92 0x88c2ae83330672)) (q (w 0x8fc12080010aa2 0x994389417d8ab6 0x14cc2a7803f0487 0x156c11f80010716) (w 0x7fa01fc56305b6 0xae415a845f06aa 0xb6c11f80010716 0x76c362834483ff)))) (q (q (q (w 0x126c248845d0d86 0xe3412182fc871b 0x6343d1854d0602 0xfc0ff84fb0316) (w 0x5dc16d823f0ab2 0xea4111855d07ca 0x156c2b1817d07be 0xc6c39a403f8482)) (q (w 0x121c255838908ee 0xb2c07881110216 0x1bfc0a5827b0e7e 0x153436481b10a96) (w 0xf1c18385490312 0x88c2ae803f062a 0xf7c1f283a902ee 0x8fc12080010aa2))) (q (q (w 0x158c0be82db0ab6 0x6ac1aa83f6807f 0x117435e81d706f2 0x153417e849b092a) (w 0x1e720bec1770312 0x125433086bd0ef6 0xcdc17e826d0922 0x5f42a483c70ab2)) (q (w 0xcb41f1823f04da 0x90400083ad07be 0x122c0d5877082fb 0xdb4165854d07ee) (w 0x1524106827b0312 0xc1c1e382b70742 0x157419983390ab2 0x156c11f855102fa)))))) (q (q (q (q (q (w 0xeb41f1817707be 0x13341208001007e 0x405e803f075a 0x602e85550482) (w 0x69201fc46103d9 0x42a9405d8296 0x2f6136877e8003 0x1dd20bec1bf03bd)) (q (w 0xda41fb41ff836a 0x9061b281f68447 0xbc2121c7810419 0x4ac20643078412) (w 0x118c26183aa8713 0xf7612a86e0871b 0xeaa20dc42f0c39 0xa3c1c644398ed2))) (q (q (w 0xebc1d0415d82ba 0x5741f443af8506 0x1bcc106415d87da 0x1b9222fc3630c1e) (w 0x3c41a5446184aa 0x11d619b83de88c7 0x1d1a149c293050d 0xdf2241c325046a)) (q (w 0x18dc0d2449f85ea 0x130e332819e8957 0xfda266c05b0e19 0x25416744e3822e) (w 0xdd616d837489f7 0x15ea28bc2e70c31 0x196c3e84533830a 0x4cc092454b85b6)))) (q (q (q (w 0xaec0c284348aa3 0x75c0ac83ea830b 0x198c16641598372 0x6040eb42cd85fa) (w 0xb743904555835a 0x156e18087d28ab3 0x69a2aec1370245 0x42c0934563820a)) (q (w 0x198c165460f824a 0x95c38d461985f6 0x1cb231dc353069e 0x11405d41398272) (w 0x9743714045816e 0x2cc08c80b48ccb 0x1a0c16285068167 0x6ac0cf411982f6))) (q (q (w 0x1a163df83de8d07 0x1ae2224c4490695 0x94c13a46af8262 0x1ad60a883a684a7) (w 0x12c2317c2850c5d 0x37c0b944b18206 0x1b1608883828d73 0x15ba370c0e50655)) (q (w 0x1cec36f41198232 0xfdc12e82f08dcb 0xeb424b46f387f2 0xda40e383f68e27) (w 0xe8c1d0804f02a2 0x95c1a94717875a 0xf1c2b34257869e 0xf1c2ec47238b3a))))) (q (q (q (q (w 0xf1c2f9472b8ade 0x9b4250472d8aee 0x1cce17382fa8943 0x1cd62fc83c70af9) (w 0x168a13ec27d01e5 0x48239bc4f50266 0x8fc290473b821a 0x1cf607b81228a43)) (q (w 0x1cfe1d184cb0775 0x54a0c8c1690321 0x1b641db474b838e 0x1abe1b786ae876f) (w 0xed236cc369069d 0xb7429843b5876e 0x8fc13143b785b6 0x1d5e09784f08e9f))) (q (q (w 0x17523afc0dd02e9 0xede1db852305ce 0x18ea3b4c3ad07ed 0x4141a9476b820a) (w 0x1d861d4876086a7 0x4921dbc3b70d7d 0xdfc13946bf81c2 0xbc2139c25b0462)) (q (w 0xdfe14e879904b2 0x43408883fb0c8a 0xf8c11a833c8edb 0xcf41f2476f87c2) (w 0x1dbc1dc829b0412 0x9dc10382788537 0x9d6105827484ef 0x9e608881170241)))) (q (q (q (w 0xfea3b9c26d05f9 0xe0a1bfc3f706fe 0xdbc3c847758666 0x1dee11f82d08ef3) (w 0xfea3bec2710419 0xa141d3477f85aa 0x195632a83ea8f03 0x1e3e1ce804f02a9)) (q (w 0x1e4609681cd03bd 0x5cc0b7804902a9 0x1e6e08381228f2f 0xc2a3cec26d05fd) (w 0x7c41ee430b83ea 0x11860f9846087bb 0x4623afc0690ebd 0x7ac23d411983a6))) (q (q (w 0xe36189838c83d7 0x1c6a13ec0cf04f9 0x8e1a6834f0046 0x113223dc0090961) (w 0x7cc324444d836a 0x19260dd86c88963 0x4823cfc65705f5 0x37c3b747a98222)) (q (w 0xa8e15183a08edf 0x1e4a3b7c76f02e5 0x7c091479384da 0xc9c24683408f57) (w 0xba617483308683 0xd2a3dfc23f05a5 0x3ec09047c3847e 0x1f1e03281708f8b))))))))) (q (q (q (q (q (q (q (q (w 0xfea3e4c14b0e7d 0x4440d147cb86de 0x5f6096817c8fa7 0x15d23eac2970771) (w 0x1a3e1aa83570d1e 0x69a3ebc08f0811 0x52c0d147d9838a 0x1f7603381708fb7)) (q (w 0x8be118822f07c9 0x1f723efc6d30345 0x45c1a747e18292 0x1f9606f816e8fc7) (w 0x1d86167876107d5 0x1f9e2bc83c30ae5 0x1e8a3f4c0910a45 0x4ec0ef47eb8666))) (q (q (w 0xf823f7c1cd0fdb 0x8fc2e343e1875a 0x1fa604c87e88fe3 0x68a3f9c23f0e19) (w 0xf1c2fa47f58386 0xe0a3f3c7e7078a 0x1fbc1fb83d90276 0x15ca3f7c36f039a)) (q (w 0x15ea3fbc3c3078a 0x15e23fcc609078a 0x1fe63fc83bd0782 0x1b623fdc0930a35) (w 0x44c09046d981fe 0x1ffe0bd81d68ffb 0x5141d584410989 0x4cc0f1414582ae)))) (q (q (q (w 0x68c0b4812082af 0x7cc10284da8757 0x52c1d2444183ea 0x130e26182d0898b) (w 0x1032400c0df04f1 0x3c41a448038372 0xb94171846a900b 0xb961c5879685c7)) (q (w 0xd7a3cbc1030fbd 0x11c4109435f84a2 0xf543cf48078812 0xf561f586c909ae) (w 0xf541e783cd0869 0xf560888774879f 0x3c421ac1290245 0x1be607886f88f3f))) (q (q (w 0x1d8633f869f0ec1 0xa4401a82250d9d 0xbec17e83eb049e 0x133c05480a7017e) (w 0x188c210842d0cae 0x244173819d0896 0xb6c25f4035836a 0x1eec3cc40a98132)) (q (w 0x1dfa112c36f07f6 0x195c1bd82fd06aa 0x93e22c845b0d7a 0xfe2148c2dd09f5) (w 0x5840ce4421875a 0x974106416183ae 0xfaa216c3850d76 0xc1438b445985b6))))) (q (q (q (q (w 0x1c5e02781508d9f 0x10b23bfc3630709 0x2643b0442d8532 0x202604c867305b6) (w 0xd42405c23f09a5 0x45c1a8480d81f6 0xdc43d6480f8216 0x1df23d6c385070e)) (q (w 0x1df63d6826f84de 0xe1a3d6c0570c39 0x51a408c33504e2 0x40c32e414787de) (w 0x36c092800087df 0xf40a340db8252 0xc1412b403d81a2 0x51e1b5835081a3))) (q (q (w 0xdae08d81130ee9 0x51a32ec13d0ef9 0xccc2bb414781fe 0x9b427945738ae6) (w 0x1bf604986fc8efb 0x69605780ab0349 0x3dc409c12f0245 0x105429984fc902b)) (q (w 0x10540bf85008a67 0x10560bb87a082ff 0x1f4a3d0c1c70d15 0xb7437e47d3838e) (w 0x1f2e0e387ca8dfb 0xbd63b982f50de9 0x127e136849f0ee5 0x13aa38ec23f0e39)))) (q (q (q (w 0x1bb240bc4f905b6 0x6ec3034819853e 0xf1c277481b8a56 0x864157481d89ca) (w 0x20861e084f6903f 0x208e2e983c10ad9 0xf042be482585b6 0x209641288278c1a)) (q (w 0x3a414c3c10a5d 0x20b604f882b813a 0x2022410c82109c9 0x1622404c4470362) (w 0x20a428c482f878e 0x20c619983e49053 0x9361f4824d06b9 0xd760fa81ef0649))) (q (q (w 0x2da419c13d0efd 0x140504835804e 0x42c01748378006 0x3f607e87d89073) (w 0x20ee00180050145 0x1d0a09ec13d0f05 0x3f23a1c1d105da 0xc10c40fd813e)) (q (w 0x17da3c1c71b055e 0x71c16445f78786 0x111c2298160907b 0x1da20b0c427084a) (w 0x89241fc36903a2 0xda4159422583a2 0xda438d83509083 0x1762421c74301fe)))))) (q (q (q (q (q (w 0x211e2f08845877e 0xb3a424c7f10bb5 0x17e210fc2d1043e 0x34228484b85b6) (w 0x19643b944518016 0x21363b986048cb3 0x15042f485b90c4d 0x180416d85cc8c4f)) (q (w 0x2146086834e909f 0x1c5e1d087170745 0x1eec14e879905e1 0xe82429c3f707f6) (w 0xe6c1fb48558606 0x1ca412b48578346 0x16941df859c84af 0x216616e870e8e53))) (q (q (w 0xaba42dc66907d1 0x964429485d850a 0x214e1b783fb070a 0x217e15582a10109) (w 0x1f1a430c4c10dbd 0x1a0a240c0650902 0xf042c8468381e2 0xf0430248638aca)) (q (w 0xaec2c848658aee 0x13dc15d84dc90cf 0xaec306486985f6 0x219c27f486b8a26) (w 0x21b6136861a90cf 0x1ec2437c2fb05fa 0x6fc16447b1818a 0x77c08a80b88593)))) (q (q (q (w 0x2642ea48718396 0x96417748738b26 0x4e6062813890eb 0x21de2c483bf0b21) (w 0xb1a43cc09909cd 0x1a4186487b8416 0xefc2fa487d80ce 0x9b430145f5877a)) (q (w 0x22061de84f690ff 0x14ba441c3bf09ed 0x15142f6860d006a 0x18222e0c5910b82) (w 0x17ca2fbc5f50bee 0xa8c21b48858786 0x73411142a3875a 0x221e04c819c8447))) (q (q (w 0x222638c861d0a45 0x173a445c3c30a11 0xefc2f8488d8dba 0x172c1df85d2911f) (w 0xcc119801c9123 0x72c351401d805e 0x8ce07e8842805f 0xd7a174c30f05d1)) (q (w 0x82413a435f8622 0x13ac16e84de84eb 0x156604a85588d47 0x176a421c4130339) (w 0x7cc1d0489386ae 0x1f6c08581e2912b 0x37c1a048978386 0x226e08281229133))))) (q (q (q (q (w 0x78a33cc1cb0cf1 0x1cee09680df0e76 0x17ca44ec3030e7d 0x17042f0489f877e) (w 0x228607d81228b83 0x19840ce876309f5 0x4b40ef44fb8c46 0x672452c1cb1147)) (q (w 0x10bc3d648a78122 0x227e44f86048f5b 0xb743b986630ef5 0x2543bd48a9812a) (w 0x22b609686989157 0x76091810f0039 0xcbe16d832f08b1 0xdf2457c26d0e9d))) (q (q (w 0xe921e9c1db07a6 0x1efc2cb48b18506 0x6bc0c248b38b3e 0x13ee27d8452916b) (w 0x20a23fc47f0e9d 0xefc2e548b78196 0x22ee0d883ce9173 0x17e2025c04f0095)) (q (w 0x21dc1df859d1176 0x13c42585ca809f 0x10fc177484b877e 0x75c314819c9177) (w 0x49a314c45b0896 0x6ec28d48bd81ee 0x22c61d888b0917f 0x1e02460c12d0ced)))) (q (q (q (w 0x62c240414d829a 0x8b611682188903 0x230e10081ef0e8d 0x1002462c05b0a15) (w 0x1184398440181e2 0xf92463c43f09b6 0x232e19988c9831e 0x7d40f9800d0d69)) (q (w 0x11fe23f877a919b 0x17520bfc17f0acd 0x1592467c6010ef6 0x22342e648d1905e) (w 0x1a7c46782cf111b 0x1ea41c248d38cfe 0x11f4076840a91ab 0xa043e881590626))) (q (q (w 0xa060eb83eb051a 0x165c2cf85210b4d 0xa02205c5a10a3a 0x234c22a447d8082) (w 0x11b43f986668a43 0x246bc05700d2 0xf042ff45518aa2 0x236e04c82ce91b3)) (q (w 0x172a380c61d0e02 0x21d246ec56d078e 0x23642ba48df84ea 0x238613a82ee91b3) (w 0x176c28387f10999 0x202c27844cd8ade 0x1fca283c4910cc2 0xf1c2f848e380b6))))))) (q (q (q (q (q (q (w 0x26423f48e58aea 0x134c33486dc88ff 0x171c2ed87f10362 0x18a2334c5990bba) (w 0x23a602b88e78912 0x13b41a486f90001 0xd5c26984870c56 0x17742e385db0fe2)) (q (w 0x23ae330877a8df3 0x198426786dd10c9 0x8fc04c84c291db 0x2540da84c291df) (w 0x9b437244c3847e 0x10e21bac3750b42 0x3b42a085e9051a 0x5643e786dd08b2))) (q (q (w 0xd5c0cc48f18362 0xdd447885a10dba 0x11743bd823f0596 0x124436186610936) (w 0xdd617d84930cfe 0x23c62cb81b11119 0x23c4136879509ad 0x198440547958b9e)) (q (w 0x23d617d88f38922 0x236c0d8803b0501 0x23d429f859f0c3a 0x117421786610cfe) (w 0xbec24d84910926 0x202c2e742818f2a 0x8fc0cc877a91ef 0x13aa0ccc6c30cc2)))) (q (q (q (w 0xf0433a48f9818a 0x223e44785fe8ceb 0x18563ff805b0c29 0xbba339c6730ec1) (w 0x13da47dc2070412 0x1a440d88693079e 0x202442484d291fb 0x1f4422984550cc2)) (q (w 0x4a446e87231093 0x10fc177825d070a 0xb5447e87670606 0x4c446a472391be) (w 0x4c41c248dd81be 0xc0c21f82ef04ba 0x1c8c00088df11ba 0x133c47585fe8e47))) (q (q (w 0xd541f68693079e 0x212409483850132 0x23760d882d50ece 0x2640ce84110895) (w 0xa7437b83a50282 0x99412c82ef052a 0x10460d882d511ba 0x9741c281291091)) (q (w 0xc0c21f82ef04b2 0x1a62208c2d50822 0x2126000844b826e 0xbbc12c825d03ed) (w 0x21240fbc303087e 0x7da208c7230822 0x171c1e785d3062e 0x1c8c16a81b10822))))) (q (q (q (q (w 0xfa41e6815c83ef 0x9a409b838506aa 0xbec000826504ce 0x198424884cf05fa) (w 0x16642cf80990ef6 0x7dc2cd85970b2a 0x576391838b05aa 0xacc182825d1175)) (q (w 0x1154311867283ef 0x190c000441188a6 0x12d20aec15d08ab 0x23a43bd44b584b2) (w 0x2642ed86930fe6 0x235406288e08b37 0x72c06f81e3096a 0x1d9c37b88748ce7))) (q (q (w 0x1c8e09d84b48def 0x1bdc181843f05de 0x409a867290eb 0x72c3d884e48ce7) (w 0x237609c84f68f63 0x23741e086730f61 0x96433247b185e6 0xc0c21f82ef0ccb)) (q (w 0x57443a88fb0f62 0x1ddc09c82748f63 0xbcc09d84b505de 0x12d20aec7b102ba) (w 0x1fb213ac255101e 0x13bc1e384e50312 0xbe01780af018a 0x1dde0028049103d)))) (q (q (q (w 0x22423d8c3c70ad9 0x1a6442547ed83ee 0x22ea43ac60d104e 0x21d437b84b50606) (w 0x13e40cb8001026e 0x11560ae84550bc6 0xefc41386730bf1 0x542339c60d05e6)) (q (w 0x57433948758eee 0x1bdc017415d88aa 0xbe0ae845505e6 0xa741d2848510e9) (w 0x23b4405415d852a 0x124c426445591b2 0x6c43348809079e 0x1c14140467385aa))) (q (q (w 0x16942cf826d06ae 0xb5433985990b42 0xf4405e46738716 0x17343ca84d50d7a) (w 0x171c2e788f10ba6 0xf4601782d50ce6 0x9b41ab81990ea5 0x1a4c43288d908aa)) (q (w 0x1cec061886e88ab 0x17cc33080010922 0x134a339c5dd11ee 0x402382c4cf0cc2) (w 0x1c141f483cb079a 0xefc33983570df2 0xba2080c23f08aa 0x1b7c18c80ef0442)))))) (q (q (q (q (q (w 0x1b7435e81b3017a 0x134c23f8705090e 0x17842a2860504da 0x13c2080c23f0202) (w 0x42f8873b018a 0x115408085ff077e 0xf4401782d505e6 0x447c873a8203)) (q (w 0xbcc41183bf0b96 0x4061e881010ba6 0x65c1df884b0bb1 0x202424987728633) (w 0xc642f086050b4a 0x40401782d503ee 0xf2e06284ee8633 0x13da1e6c0010cf2))) (q (q (w 0x23721e8c679018a 0xbcc0fb83cd077e 0x218cc1010632 0x231c246845581be) (w 0x18e441183bf0b96 0xc643f646398ba6 0x89c17441018202 0x234c23e819c844f)) (q (w 0x1dcc24d84930826 0x7aa18cc7730ca6 0xb2c17e847d84d2 0x114c22d86610cae) (w 0x56407684388ca7 0xa3c32987cf0fa2 0xfac1ac823f06ea 0x99c23e40ed87da)))) (q (q (q (w 0x195c16582fd0516 0x3b426784d70cc2 0x89a076c23f06ea 0x1b7c17c80bd01de) (w 0x6641368491096e 0x16842cf859906ae 0x3be0d881b30a72 0x3b420980390339)) (q (w 0x202424584270c3a 0x15042f488f70132 0x3b62d080398716 0x167c04c84110631) (w 0x5661c5853f0bf6 0xd1405e820f0ab5 0x1a6c36186bd0e9e 0xd5c13684cf09aa))) (q (q (w 0x3b4113c23f0dba 0x7dc077866902b2 0xf2401782d5062a 0x1240b540ed8202) (w 0xd5c42d877a81df 0x5642ab803882d7 0x1f1a01cc3c90cd2 0x2640cf41598316)) (q (w 0x954209835101e2 0xfac17784d904ba 0x40401c83a9053a 0x40437582d5005e) (w 0xe601788fb01da 0x135c18cc6570ee5 0xb541d483eb06b3 0xe42d085990dd6))))) (q (q (q (q (w 0xbc47d80ed0202 0x844123838c8073 0x11fc0b5828f05de 0xc0c2cf8281087e) (w 0x16742ca838b05aa 0x2642cc85a104da 0x9ec03d88da8423 0x21f4157428f85aa)) (q (w 0xe6c3af81070432 0xa3c1a8834d0002 0xa74177825d04aa 0x166401785a111f6) (w 0xf1c2b382110dd6 0xe40d881b30b3a 0xf2401780ed11f6 0x97c01940398202))) (q (q (w 0xc741d040ed84b2 0x4b409241b387be 0x1df428382fc8423 0x212fc0c50df2) (w 0xdd612f828f8cf2 0xbc16a82f303ee 0x121438b438d8072 0x72c40781e28793)) (q (w 0x62445287448823 0xf2c1e384e48873 0xe6c2088439018a 0x97412a8375069a) (w 0x23ec375815d041a 0x65c16a838d05e6 0xe60808039005e 0x171c0fb835911e1)))) (q (q (q (w 0xe401785cf05aa 0x1bac1d4865482bb 0x57447d85c704da 0x40416a85970362) (w 0x40601780390b9e 0x40417988f9051d 0x1d2426940398072 0x18040aec23f0203)) (q (w 0xb542f181f704da 0xbc01c86070baa 0x9ec3af881e851f 0x236c375839b0002) (w 0x1984306857d0e62 0xefc1e380570c02 0x12fc11d823f0922 0x9b404c810105fa))) (q (q (w 0xa3c2fc88fb0bc6 0xbc30385d505aa 0xa04334402f8072 0x1784404872e8073) (w 0x224c2ee42818b4a 0x21140cb804e851f 0x664268404f8502 0xd5c17c84910926)) (q (w 0x666472872d04da 0x10b2140c26d0b9d 0xe2c16a80390262 0xbc00086130562) (w 0xdd6061867886b3 0xd640fb804f0c71 0xb54163800106ea 0xa6447d82f30562)))))))) (q (q (q (q (q (q (q (w 0xf5c1d0404f805e 0xd663b383810606 0x17ea01cc38b0071 0x8fc384438191ee) (w 0x17ec4718576871b 0x4e427843cb8a1a 0x124433080990ef6 0x1be41e5826d05f2)) (q (w 0x62435c80008797 0x6ac44643cb8796 0x23e4094867f03c6 0x9b417d86e50926) (w 0xb542e385cd0b9e 0x97c09681e48823 0xf2c0cc81890002 0xbcc15384110df2))) (q (q (w 0xbbc12e83590072 0xac415086130532 0xbc02782c505aa 0x13e07d80008073) (w 0xf7401c819986a2 0xa64177825d11f6 0x4d40004039805e 0x97e38f84d283cb)) (q (w 0xac42ea88f50c01 0xf742f1819905aa 0xbbc12e803911f6 0x14ba017c02f0532) (w 0xe635581af077e 0xa9e31a81970c52 0x1fcc244835980ae 0x22ac46c43cb8ef6)))) (q (q (q (w 0x104633088231052 0x20a446c88a90d25 0x22a42d0443990ca 0x166a23ec59f0a3a) (w 0x11fe2cc8525035e 0x14a42ff88b50a15 0x21bc24886610ef6 0x23bc3cf81d8890b)) (q (w 0x10440d784530002 0x1046414869111b2 0x235409088110ed9 0x4244c0df026e) (w 0x105446a44d189e2 0x99435c845d01be 0x40402b848b0002 0x134411f87f30ef6))) (q (q (w 0x212427444158132 0xb5423f8411082a 0x13ec0eb4411805e 0x19143fe83f6882b) (w 0x5d41cd84d19002 0x403280df1132 0x1354242847c89ab 0xb54208847f0872)) (q (w 0x223a208c099005e 0x26420887290796 0x1eb415743cb85aa 0x1c8417d827b0936) (w 0xe7c19544118132 0x85415780df02ea 0x1fcc2ec80570002 0x1a4c2ed8799077e))))) (q (q (q (q (w 0x1b5a23ec2d50bc2 0x18ac3cc87af0eb2 0x1dec080848704ca 0x26416a88d9047e) (w 0x1216352800088ff 0x11f423f8215066a 0x2364136815c88ff 0x179c0f444d990ca)) (q (w 0x134c145803b0a7e 0x198425f88db0ef6 0x21bc30d849104da 0x26420884d909aa) (w 0x1e6410d821508fe 0x227a01dc47d05aa 0x40413680010d5e 0x11f401d888f047e))) (q (q (w 0xee01782d50796 0x22e4000848909a9 0x61427585051046 0x171c2e98523035e) (w 0x4a434c800083d3 0xcb419a85cf093e 0xefc2e58215090a 0x171c0f487991046)) (q (w 0xb5401d85d30b2e 0x65c01c403b805e 0xcd61b187ba8073 0xc1412e82b705e1) (w 0x2104017447f8566 0x122601d85e1108a 0x126a183c207060d 0x6ac0a084d99086)))) (q (q (q (w 0x9941bf88b105fa 0xd8c33286e305e2 0xa9a27dc30705aa 0x14243b980650cae) (w 0x18d41df81850be6 0x195c1ac40398072 0x18141368773097e 0x1ca43f484fb0072)) (q (w 0xe601782d508fe 0xea0c2c6f50b9d 0x2153c02f1082 0x1c3411d8351020e) (w 0xd6631a805710fa 0x12c446d81ab11cd 0x8c1ac82af04f6 0x26431a83630452))) (q (q (w 0x12fc43684108453 0x26402b82ad00ca 0x41b4880c86b3 0x9b408084118476) (w 0xb543948229113e 0xe417682eb041a 0xa9c017803b0912 0x1c5a01dc2a71122)) (q (w 0x6bc20a422987e2 0x171c2cc85250132 0xaac077864e854f 0xbae090800081df) (w 0xa5437981130c8a 0x1c5c18f831d055e 0x6ce0d982ae882b 0x19840eb88db0b2d)))))) (q (q (q (q (q (w 0xbf424d849108ba 0x6ac08980ed0efa 0x9ec14a82f10de6 0x10540c580c90366) (w 0xf7c16a8333054e 0x10dc0778177075a 0x44c25a40ed832e 0x1bac15b82f10de6)) (q (w 0xeb418380ed0606 0x191427182ea81db 0xe8c38b816903a2 0x3b43cc83370606) (w 0xeb41ef8437032e 0x1e0a076c02f0076 0x1da4360825508c2 0xc1c23f86eb06c6))) (q (q (w 0x3b441f81b3875a 0x65c01d843701de 0x10e4411403b805e 0xa9e23f863481db) (w 0xc7419187a90705 0x22c40a88049055e 0x4d425a82f1087e 0xe9a230c1970002)) (q (w 0x118418186b50eee 0xbc2230c307032e 0x118414a84898e46 0x22c2230c02f0076) (w 0x1994178829510ea 0xbc0cb846108fe 0xa9c0764461860e 0x118623082a7805e)))) (q (q (q (w 0x1184112c1350449 0x12c6000802f0076 0x124443780c30cf5 0x236411f84d30cc2) (w 0x12c441180010d26 0xbc01d846105aa 0xcd609d83348187 0x18d415983050451)) (q (w 0x30c114c02f032e 0x9e41bf88d48187 0x10fc18180df039a 0xc1c09a84b505e2) (w 0xdfa230c02f0002 0x11fc1b186e3039a 0xd8e183802f08c2 0x13b4230c0df0aa1))) (q (q (w 0x12c62f083bf0bb2 0x49400a80df0431 0x222402b82af025a 0x10bc33082cf04f6) (w 0x12c4437849b0922 0x138e16a83070132 0x13aa27dc1870f21 0x174c1df85cb08c2)) (q (w 0xd8c00084fb09c6 0xd8e017803b0186 0x219ac3350f31 0xd8c01d802f044a) (w 0xabc10a888e844b 0x1e6404c83590ef6 0x124433088db04f6 0x78416a847d10de))))) (q (q (q (q (w 0xec1b181cf0186 0x55a0f0c02f044a 0xc1444c4157818a 0xd6444183cc86b3) (w 0x401781cf02ae 0x30c1b181e1079b 0x13aa061c2250076 0x73c061800102ae)) (q (w 0x30e017803b06c6 0x83414a80ef055d 0xc0c12e8337063a 0xf240e682230ed2) (w 0x30c1d6843707be 0xee01781970076 0x30e183847f0cc9 0x100c0f680cf0695))) (q (q (w 0x79c237809b0866 0x1b0c30887b90ef6 0xbe4248869b0cc2 0x219418a823f04da) (w 0x208a04dc63511b2 0xefc2e580010d4a 0x11fc01c884683c3 0x165a01cc02f0796)) (q (w 0xbc16a803903d2 0xefc24285d88073 0x8d40f4c5e10d26 0x184c388842c8447) (w 0x4352888e844b 0x89404d80990ef6 0x198411a821b0716 0x88c15882fb0922)))) (q (q (q (w 0xec15280390f32 0x97a112c2d5005e 0xb5411182250822 0xe43cc82a50562) (w 0x174a111c03b005e 0x1e6411a822303c2 0xec01782a50072 0xec14c84888073)) (q (w 0x13ec00042238072 0xa6418382c70d26 0x896017803b0072 0x1e6411a822b03d1) (w 0x7a6017803b044a 0x88c00084fb01d9 0xa640178307058e 0x1aea076c0390076))) (q (q (w 0xbc01c879903ca 0x26a0f2c03b01da 0x23cc447409b8716 0x26c000886f0d4a) (w 0x86c11a822b03ca 0x3b417687990586 0xbc01d82b105aa 0x13ec153409b83d2)) (q (w 0xbc416380c30002 0xec14c802f060e 0x8a2061c09b0072 0x30c176845f079a) (w 0xe401d802f0136 0x427d88228137 0xe414c8307058e 0xe604d802f0076))))))) (q (q (q (q (q (q (w 0x1e6411a822b03c1 0x174c017803b0072 0xa841d240398136 0x104c0ce81410137) (w 0x149404a877b0916 0xb3a061c3ad0bb6 0x104c04c88870ec6 0xbec24886610936)) (q (w 0x1bcc0d580c30562 0xec01c83ad0532 0x1dba061c2d5005e 0x10b2076c3030546) (w 0x19c409482f104b2 0x6ac2e382d50562 0xbc1d682990de6 0x7862cb803b0072))) (q (q (w 0x784000869901d9 0x75c0bb817b0ada 0xbec094849b08ba 0xac416a85970ce2) (w 0xeb414c86f30356 0x171c1628505005e 0x73401d80390186 0xeb401d82990de6)) (q (w 0xbc3cc802f0072 0x30e01d80390582 0xa64379872505e1 0xe401780c3075a) (w 0xe416087990076 0xbba017c02f0076 0x97a01cc203040a 0x7cc46b82af0562)))) (q (q (q (w 0x16bc006800b03de 0xd342d585b7047e 0x23341d0803907e2 0xbc0fa81f303e2) (w 0x1802017c2d5032e 0x14a201dc5310e1e 0x30e165823f0f12 0x2bc076c0f7034d)) (q (w 0x12aa057c4e70156 0x12d43db41e187de 0x15941e085910dee 0xbc27381370896) (w 0x1d74032819483cb 0x20840a580df02ea 0x7a646f876703ca 0x7c641681c503c1))) (q (q (w 0x7940f481370d7e 0x13220f2c00105e6 0x1a437741e98c6e 0x7c41540e381c6) (w 0x12d2101c7db00ba 0xc0c21f82ef0262 0x19e20f2c00103ca 0x40178139015e)) (q (w 0xc32057c2f303ca 0xfbc0f0809d813a 0x88e18c84ac83cb 0x7b4251843d01e5) (w 0xd5c11187090692 0x164c2c68587047e 0x22f2079c3150b16 0x7140f241ed81c2))))) (q (q (q (q (w 0xb541c580f303da 0x85c070832a83cb 0xfbc41581e083db 0x7940f681f083c3) (w 0xbc1c582d501e6 0xe32079c2f3015e 0x27c04e41e58446 0x3ce0798000813b)) (q (w 0x384194832d05e9 0xd5c0e281e1042e 0x171c2a985cf0b9a 0xb5407985d50b0a) (w 0x3ce05782f3005e 0x70407680ab0cf1 0x1f2431a40ab8002 0xbc079830310ee))) (q (q (w 0x184418d838c83e3 0x1dcc248869b0d86 0x16342c5823f05aa 0x88e2c485870b26) (w 0x69a112c103001d 0xfa404684cf0802 0x8a61ab823f02d6 0xea4472872d038a)) (q (w 0x464364422b8dd6 0x8a40d5832f0b32 0x23941d0872d0752 0x1cd411582b10542) (w 0xbc111830311f6 0xbcc05780f303e2 0x8940d4411985aa 0x52c3af8203015a)))) (q (q (q (w 0x4640a68001015b 0xbc17980af0446 0x88c05580f30606 0x3cc05782f3005e) (w 0x1ec40a680ac8157 0x2ac2c285cb05e6 0x154c0798303005e 0x7dc43b40ab8156)) (q (w 0x18d2056c02f0156 0x1312057c0ab03ee 0x51a079c295053a 0x3cc177811984aa) (w 0x2b605680af0156 0x234400081050c81 0x2be01780ab03ee 0xbbc3db829d0dd5))) (q (q (w 0x2bc08c814791f6 0x7dc056802f11a2 0x183c00040af8156 0xf8c1d281690233) (w 0x9d41778295053a 0x6a413a87b68353 0x2be05780ab015a 0x51c12e82550331)) (q (w 0x2ac0fb80ad015e 0x2b60bd87708157 0x1bcc27f849b0356 0xac414c82c505f6) (w 0x1052057c58705aa 0x2bc21b83df01de 0x2be1d6857f0aca 0xbb43cc87b708e9)))))) (q (q (q (w 0x218c1d6882f015e 0x2be01785650156 0x2162077c02f10c5 0x161416a851b0e92) (w 0x1fbc2c6826d0b16 0x20ba0a3c02f0156 0xbb43cc87b708ea 0x2bc07783ad028e)) (q (w 0xbc2c385650156 0x3bc367882e815f 0x2ac0178565015e 0x18dc45882f0815f) (w 0x4dc35f8103096a 0x158427b80ef8aba 0x51e05780ab0782 0x21620ccc3c10ba5))) (w 0x20a40d4c7730cc6 0x66434988d910ca 0xa3c2d5028e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(14,6494042131851683963014),(17,129758144512204),(23,16309264443),(26,309515236545801054768156917789),(28,16913244355),(29,104581381609606656260014171),(30,4206154918270511505435),(31,282281160255261593010564563010),(33,127242468005662085500534803),(34,8117414157133615882380),(37,116010826260627),(39,1925291),(46,1094478076094898330),(48,828762948495417479),(61,190772851515484),(77,134156727820466),(78,1022419930287661190),(84,4612122917624391098390),(85,138554774364354),(86,1950094376806309913),(87,1094496218506543286),(89,990879889489084564),(94,13577366650333239771233),(97,104580717175522187203534930),(104,1094503917571121322),(108,1819509228529057826),(109,401447),(113,1094501715594895495),(118,103366643802266),(119,42041764588988574392466636523059773585),(121,1094496219781619895),(122,19999309867),(126,12550643851),(128,3579082731498519478331),(132,1589821252104175642),(140,166),(156,12953297041),(158,132506923630737),(162,36272091640008663909163026),(163,5030639291295390798572562318327863),(166,133605830877331),(169,1089974476467519658),(171,869298093920854161),(172,136901480038553),(174,3948040131521341423675),(176,10588723865274370416666),(181,37783212016547850265255962),(190,106115422945455),(191,9150449851754151936057),(194,13577884561541406924890),(200,1116998273120755879),(210,995398333932773533),(212,4169446099150976016413),(217,5132066197314351243353198116962454),(240,73449401725068867697614982),(242,37783101309056862776950875),(244,8965991420965225054342),(245,34458075586179676921987090),(246,127008761045127),(255,940939013525403965817992208413),(257,73449401725068868234485894),(264,12953444518),(265,179227241021511),(268,126457260597382),(271,856689267492560266759206354970),(275,571966081251154743316080975932),(278,128108541304966),(279,136903225057464),(281,139103993028765),(286,222655534088210),(288,132506923434129),(289,9335174018564219273410),(290,15705137290),(294,517249969260297448407461202620828797698114),(295,97025631923314147166126128),(297,114912589840528),(299,601709891823448838970495361158),(303,3579082731499056349243),(311,1085484072456175761),(313,15906709713),(315,16107839632),(316,15906234534),(318,36287776382994),(320,131947905630289),(323,133055135768722),(324,2515266406971510306941989988876316),(327,1080992561818869856),(328,12765583798204147130397),(329,133055471313042),(333,9298280542513844240568),(345,8966180598543021744322),(347,139104530219221),(356,1094503915020837047),(358,29319845736436971480891418),(369,123315045737123898500644930),(370,837770698042949747),(372,36271648864101102147403810),(373,11812552870),(378,508966138500882524),(385,15705358563),(387,14832705692),(388,16242229475),(389,16242262243),(390,124804368777350),(395,616566985867709923647262564411),(407,4612208489316584456252),(408,13282196222757367775272),(410,76473450479736244791681181),(415,1117025214175772872),(416,1117024664487215270),(417,8458074324795364698291946002014234),(419,1860046026913366058),(425,1058470170803527855),(428,74962367014719950362697903),(430,15571148995),(431,37480722275694266527842370),(432,133605831155925),(437,136905372786877),(442,106114617417881),(447,9335115465721481019580),(448,12766227891567956033595),(452,123616834470152191827386402),(454,13356005721448725102683),(469,56826413437437686773571754),(471,136905506963669),(474,1117027414004564156),(475,16912711773),(487,4612231007314788229180),(488,1116998822205300856),(489,111232981865750740874043440),(490,1121528813869990059),(494,121510599155912),(496,1139547611231748280),(503,846779546028187787),(505,136355885326525),(506,1139544862318362829),(511,213859441066002),(514,1085497268139327633),(515,1747451634491129890),(516,224854557343762),(517,76171182126824894981734459),(518,1842027226665910306),(519,4169432579004432842800),(521,3547451),(523,3350793),(524,4612208489316651565116),(525,238050374803478),(526,3449113),(527,3547417),(528,1139547611231649980),(529,3547421),(530,3383583),(535,3547423),(536,3187015),(538,11745443889),(540,74962256307204768249110587),(544,138555110088899),(545,3547447),(546,173179591688272),(547,3416379),(548,32342381569829139229523994),(549,1085494516071653521),(550,4612203982417885093917),(551,3350845),(552,126456924520550),(554,15503646887),(556,14020088509750865256508),(558,3547457),(561,1630397080533745738),(562,1089951383434608754),(563,1080944184179867760),(564,702641815480746012),(565,15052993570294320398402),(566,1053922586415644778),(569,4169450606598088638534),(571,3481935),(573,8929066404873044705419),(575,76473524266718038999974044),(576,75263602219314245438480520),(577,9150666051479267909830),(578,127558852591799),(582,127008761258150),(583,19194404886),(587,1099011914909311159),(588,1441187618846343197),(590,16980541660),(591,508963939007823920),(592,508966138500882520),(595,37783212016548400826384464),(596,3416427),(600,1116998822742319200),(601,1657421977235554384),(602,132505983885488),(604,1445688469694529562),(605,436897547735875654),(606,616559426170573551440616980560),(607,436899746758737942),(609,37782879880570133010530333),(610,1099011913835569335),(611,6936818042713121456274),(612,12550815898),(613,133605831123122),(614,70728875746898563090309179),(616,9335151506611986882726),(617,1558296054712582203),(618,76473708770192521587777689),(620,1589803657770450970),(621,9298276039463033012434),(637,1139516820879171737),(651,4612122915974116999197),(656,794833676403340906399672008730),(665,1116992773347090489),(677,37782510941179012280967216),(682,1441187618846318617),(684,3579078226249758760989),(686,132502896590993),(689,1058449279075868826),(697,9187527987483609186358),(736,9298276008122253246514),(738,1134987379708313724),(762,16242229369),(763,16644980966),(775,1433766),(777,121510599205058),(778,292766964819116057),(779,1117019161626460249),(780,3579082731499056414794),(782,157236270161942),(783,1094503917638443206),(784,436897547735482390),(785,3383611),(786,106115154460825),(787,72539681625894416395173928),(789,3481963),(790,584374197285134641396436189324),(791,133605830647955),(792,129205167055014),(793,1080949679992873053),(794,16644882614),(795,8965991420966902775942),(797,129207784259722),(798,132506990739631),(799,8560077448862814265434),(800,16174669994),(801,16175161519),(803,129207784136843),(804,4612208486566060294173),(805,1044962122311065775),(806,136904768422041),(808,1139543212648317130),(811,3514721),(812,176479200354396),(813,176478126571600),(814,1121528812595069073),(815,616566985867709923647262564412),(816,3383643),(817,2892123),(819,80273610948698),(821,837749804301860922),(822,139102986444960),(823,1040432131049119914),(826,819735405792379001),(827,11812593803),(830,1040432131183337622),(831,3416445),(832,136905573728409),(833,1414234198319259674),(834,9298280542513307295960),(835,14315123807345938333762),(836,106115422945458),(837,103366643826827),(838,1058448728581857446),(839,500184299868763656465291255862),(840,136352328237120),(841,16644489312),(842,1139547611231699122),(843,1094504467595583658),(844,127005875372207),(845,3383631),(846,139103993299101),(847,3416411),(848,9298280537558256320614),(849,85771571437661),(851,127005875364010),(852,1134992872366907451),(854,8929061886975671803965),(856,15503745190),(857,102816082608267),(858,8966135548799832473746),(859,102816149790859),(860,1040432681274695830),(862,3481969),(863,127005405601927),(864,15772238013),(865,3383659),(866,132506721845419),(867,842273746773524627),(868,4612208486566060326968),(869,2398346977998832795674),(870,2398346977999235465242),(872,3689646080907303731218),(873,1548463),(874,139102985756733),(876,139103993348283),(877,1139544860908855483),(878,14020088508102268911676),(880,8523413684433464967302),(883,9298280542513307254996),(884,874060931337305936670510252112),(885,9187577558973267247304),(886,116560246309013),(888,1094477526070542490),(889,1139544860371943580),(890,1657386792527921249),(893,106664910053514),(894,436899197539819542),(895,1094498968359362743),(896,414381199000559638),(897,1099011915513651410),(899,1441220604597829661),(901,1121528813870252208),(903,1558304301117038621),(905,9335174031210079281335),(906,8523269556600267137170),(907,1099011914909302966),(908,157234122432534),(909,13691871370),(910,12765709907790813421594),(915,193528073035868),(916,136354878455872),(917,15436529760),(918,131956831862896),(921,1585335794821431325),(923,1089968428347703360),(924,1558314197728321565),(926,12550799535),(927,1135043461848514738),(928,1508768004824694864),(929,16980222109),(931,9150666051479267770566),(933,1139543759182545066),(934,1121530463808970968),(935,1504261105521393734),(936,1139547611231781084),(938,129758143275051),(939,128654740152426),(941,9298276039462093471922),(943,100617260753031),(944,1032515441575152628765896966170),(946,9150449852305653301398),(947,136905372786896),(948,1139547611231781052),(949,1058470169796796554),(953,193521630584924),(954,1121528814205984944),(955,8486475166888049926291),(956,139104395854013),(957,1558304301117038618),(958,131951059804241),(959,1139543212648169648),(960,133605830836371),(962,136903694131257),(963,114857140314784724117061689),(964,1558314196654506013),(965,1121502422705299632),(966,139104060407965),(967,134704335896755),(968,139101174431919),(969,4169446099150908883014),(971,102816284008587),(972,1139532215182966941),(973,129204428857483),(974,193521630584920),(976,139100771729547),(977,1044962122311057582),(978,1472722712312168475),(979,8929061901822569136274),(981,96768768565387),(983,132506655146185),(985,136904701657289),(986,1094507216374653129),(987,136903761952962),(988,12323893270796965593160),(989,132506990485680),(990,1121502421899804825),(991,1558304301049856026),(992,76171514204273961841959128),(993,1630361895557619754),(994,129204428857510),(997,139104395952315),(998,1121523865061171353),(999,1441220604597854264),(1001,139104127246514),(1002,138554908754131),(1003,1842008533760188443),(1004,102815746990234),(1005,1094478076094898346),(1006,101167352135827),(1007,102816284008618),(1008,102816686727315),(1009,129207784317098),(1010,1040432681274720431),(1011,16242229430),(1012,10469466139),(1013,9187564043226314096814),(1015,139104932995265),(1016,7181434955),(1017,481935743770910742),(1018,1139516821147631786),(1019,15436529779),(1020,16644980918),(1021,837755298705260571),(1023,1441187618913443865),(1025,123617277192009961460531234),(1026,1630397080600928330),(1027,3763460089247011454994),(1028,126039482375448200147902523),(1030,129758144315567),(1031,15772238001),(1033,11745443985),(1034,12550791313),(1035,138548129570909),(1036,134702188167317),(1037,9298239962829606625341),(1038,15436529808),(1039,8486475166888049688710),(1041,16644489306),(1042,1135043457753817181),(1043,138555109589116),(1044,136351656935452),(1048,1121528813870317752),(1049,1139543212648169617),(1050,8117414157133615939729),(1051,10470252679),(1052,770203506942509192),(1053,12483518599),(1054,1139544312159625399),(1055,1139547611231772829),(1059,16644882528),(1060,132506654793873),(1063,1135035756072149085),(1064,129758144512189),(1065,1139543209896542384),(1066,1099011915446534354),(1067,76473524271219437389439146),(1068,1558304301452582941),(1070,1094493469995614355),(1071,950360687183601812),(1072,15938549891768062181424),(1074,136355549462640),(1075,9150422813660022513722),(1076,12987624804171660402780),(1077,9298275989428407902297),(1079,12987624852550708895836),(1080,8117436688325892325524),(1081,138550948364315),(1083,136354878406714),(1084,102264245805083),(1085,1117012018358452376),(1086,124806851911818),(1087,1090003058870198353),(1088,16644178035),(1090,131956831314032),(1092,157240632238102),(1093,126454038683672),(1094,114856808354456190638047292),(1095,136355147202666),(1098,134156727894211),(1099,9335146982121907085472),(1100,9150666051479267631279),(1101,129205167063215),(1102,9298276039463570030770),(1104,15772025007),(1105,106115490054319),(1107,1414163272303001629),(1108,4169446099150908645405),(1110,127006546518191),(1111,12322934006826255736902),(1113,12766200846878434131994),(1115,534848131166699065170480726152),(1116,15436030042),(1119,6862891425685662310458),(1120,12953444491),(1121,1117024664487215299),(1122,1053925882802397207),(1124,9187523502581048852632),(1125,75264524642104468194115736),(1126,133603750527158),(1127,12766281934764289785882),(1129,1032518163946133919180303859738),(1132,136355146809450),(1133,1558296054712647739),(1137,3948017612971301068825),(1138,128658296979562),(1144,940906974040006873023993561147),(1146,3948040131521341489211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1965736,get4 s1965736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1965736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3be27280ef0a91 0x15d407781a90aed 0x51c2b685190ade 0x18d405780ab05aa) (w 0x18d423f80aa81df 0x10d40ed40ef81de 0x3dc13c8856828f 0x7240f080e103da)) (q (w 0x2bc07786350002 0x131c3fa40ef8156 0xa141ce81998386 0x95412e834c8353) (w 0x48a0f8c2b705e2 0x3dc3b481f7822e 0x3bc0578001038e 0x27c05840af8156))) (q (q (w 0x2c60918000813f 0x112c2c640ef8222 0x1984248877310ee 0x162c273870f0002) (w 0x2bc16a85870a36 0x21da111c02f0b0a 0xb2a112c4e71092 0x19843dc877b0f4a)) (q (w 0x1dcc24883bf0d36 0x14dc112858d04da 0x162c11f85910b02 0x88c3cc821b0b0e) (w 0x2ac01782d50b0a 0x7c3ed4223815e 0x4c4000401f80ba 0x52c3d04225896a)))) (q (q (q (w 0x8ae0a587648453 0x7a411580670141 0x7a607184d50452 0xfcc02e801f0141) (w 0x7a4181814d092e 0x3cc05582f1044a 0x200fc0af0446 0x7c0e482030ebe)) (q (w 0x2bc05582230296 0x7a623f8876803f 0x80e017801f0156 0x1634433832d0941) (w 0x1ed426a861f06aa 0x2bc05582150566 0x1e6443b802f0b0e 0x7c055802f0406))) (q (q (w 0x2ac41e80ae8407 0x55a00fc01f0406 0x198442c851b039e 0x13ec43382fb0922) (w 0xb542c3800109ce 0x73c0f4858a839f 0x2bc00f80ab0b0a 0xd6443b41e9805e)) (q (w 0x162c00081e9066a 0x2ac0178585039e 0xaba0e7c0af003e 0xc0c19181e9858e) (w 0x19c0a686c7030e 0xc1c0cc81a90fc2 0x70c079814b0de6 0x3cc0d2889681e7))))) (q (q (q (q (w 0x73c0a580ab003e 0x7c0e782c9015e 0x4441c2401f815e 0x9942c681370aba) (w 0x198424882fd0ee6 0x3ce273870f0002 0x1da408e81170061 0xf7c0e882370462)) (q (w 0x146c17687990f6e 0x162c2c384e701e6 0x2ac00f83ad05aa 0x6ca079c02f0b0a) (w 0x1dfc3cd861310fa 0x7c400f80af026e 0x7c41f80010156 0x1b04379411d8156))) (q (q (w 0x474375829907ba 0x20fc183847f09ce 0x7c1d6802f01e6 0x8a418640f38156) (w 0x1314142871301c6 0x20f418140e3875a 0x7c079871301c6 0x19d200fc0ab015e)) (q (w 0x1c005800d0dfe 0xeb42e181f503e6 0x7cc2c180390742 0x2e017801f03ea) (w 0x361e083c50c11 0x1fea00fc1f51129 0xdf2017c0bf0c3a 0x24c2e8403985d2)))) (q (q (q (w 0x143c02d826d097e 0x31406385df0a5a 0x3409687bc8157 0x2bc06384f4815f) (w 0x29405f40af8002 0x58c22e842f03b2 0xdf424f840f0982 0xb742e840a584da)) (q (w 0x38e0dd83ea818f 0x2fc203808f07fd 0x47a047c16302f2 0x75c0d586ad01ee) (w 0xecc1068029011e 0xde41aa80e30c16 0x117421786bd0cfe 0x1dcc24d84950926))) (q (q (w 0x294094812b018e 0x30429685df04da 0x16f42f585bf09ea 0x180c05785a30a86) (w 0xcb41f183a91062 0x3416283e5066e 0x1b32047c15f0fce 0x58438c816502c6)) (q (w 0x163c29686ad0122 0x3ce07b8152814b 0x180a08ec0c109e9 0xdac2ef83b70ee6) (w 0x195c07b874b02a6 0x29407b814708b6 0x57c3f380af0b46 0x5dc08e811f801a)))))) (q (q (q (q (q (w 0xee2047c55f011e 0xb140428681053e 0x2ec013801a823b 0xa7c0d582170106) (w 0x1b2434282af0412 0xea41ec87d50772 0x57c3f3817707ce 0x163a041c00d058a)) (q (w 0xd5c3e785fd1136 0x126c374812908ba 0xcb41368773093e 0x20c3a683df0c06) (w 0xb6c08e8177023e 0xb143f380010ba2 0x23c05785a3001a 0x180a041c15f07ce))) (q (q (w 0x3432f81d70cb2 0x174208ec15f0fce 0x9404f411f85b6 0x6ec0d8852d0b1e) (w 0x1f408f811d0356 0x23c05785a302ee 0x20c031805f08ca 0x14b41f7858e80fb)) (q (w 0x23e0d581bb0362 0x1b74094879b0bf9 0x124c22e867f03b2 0x404787730936) (w 0x1f43f388310c06 0x20c031805f08ca 0x3416280af0b46 0x17e2ef811f02be)))) (q (q (q (w 0x8ec080864310fd 0x3ec11983510b1e 0xfc400085d1060e 0x1ecc19b830b07be) (w 0x182c2ef815f0fce 0xb5400682c500be 0x1f607b874a80c7 0x2bc2d18001014a)) (q (w 0x1e6402f860b02be 0x16fc02f860b00c6 0x7440e380a480c7 0x2bc2d1808387f6) (w 0x23e02f860b00c6 0x16fc04783730485 0x3402f860b00c6 0xc2c1b48082811f))) (q (q (w 0x2bc2d1808f0f66 0x1f9c02f860b00c6 0x232a02fc00d02be 0x1dd41c3825b0f6e) (w 0x342df8333026e 0x1f9c000805f03a6 0x14403b406382be 0x105c1c48409002e)) (q (w 0xbfc15a82b908d6 0x115c22d841d0cae 0x4ac136817b00b6 0xad415c846a8107) (w 0x56c01b86d0811f 0xbfc24d841f00f2 0x14b203cc05b0c42 0x200c0db860b0e86))))) (q (q (q (q (w 0x1ffc03c808f0712 0x16f42f5812b0106 0x17c287817b0a86 0x27e12385df04da) (w 0x10241f380970511 0xae404786e70fae 0x1dcc17f82b1056a 0xcb42128657017e)) (q (w 0x76c207845308b6 0x17ac1058247013e 0x16c00685430b7a 0x9b402f850f02f6) (w 0xcb4464409f8bbe 0x29613681d3081e 0x6ac0d680f30b1d 0x20c04787ff0712))) (q (q (w 0x1edc05280010a86 0x5ec2ef85bf013e 0x57c006805f0a1e 0x12f2041c5eb0b7a) (w 0x2be40182e306b6 0x1af43dc824b0de9 0x9b424884950d36 0x9443a087b881e7)) (q (w 0xcc407987730492 0x3ce1368471094a 0x182c0d6807d0b1d 0x9b400087ff015e) (w 0x150c09580f30712 0x180c2df87b7014a 0x17c287817b0bbe 0x57c1e3800d0782)))) (q (q (q (w 0x1da03ec5eb0b7a 0x2fc2048017006e 0x114c22b8425083a 0x20c079841700fa) (w 0x4ac02d85430572 0x16fc04f87b7014a 0x17c287817b0bbe 0x57c1e3800d0782)) (q (w 0x126a00bc6030b7a 0x5c17f8079015a 0x27c3db80a50256 0x16fc031860304da) (w 0x342a185bd0bd6 0x177c02f850f02f6 0x1faa00bc4f502be 0x4441b2830b0aba))) (q (q (w 0x3427a813f0eea 0x72006c15f0fce 0x439b80378d7e 0x31c296406389ea) (w 0x180c06280ab0bbe 0x18c00b85a3001a 0x57c00b805f0fce 0xf40b3400d89ea)) (q (w 0x76c05f81b901b6 0x10bc22187ff0f9e 0x5e0bd805b08ba 0xbf201ec28b03d5) (w 0x13d202fc26705b2 0x1e440004063825e 0x342bc81890536 0x342bc8001115a))))))) (q (q (q (q (q (q (w 0x1f1203bc5a306ee 0x37c1a0830b025a 0x41bb80770bee 0x1de00685790b46) (w 0x180c09a86990bed 0x342bc800100ee 0x4343c540798b46 0x403b8603026a)) (q (w 0x342bc85a300f2 0x1dc30181350246 0x182a03bc5a30002 0x2e41fe852d006a) (w 0x5043bb861307ae 0x1f74025804d008e 0xe141c1858f001e 0x43c08680f90f76))) (q (q (w 0x374091811101ee 0x177c2a185bd0bd6 0x16fc00685790d32 0x1f6033846480f3) (w 0x174203cc0790249 0x19dc23240838132 0x342bc806900ce 0x19c0aa817080cf)) (q (w 0x1adc004800d0af2 0x174416a815c813f 0x177c136829b07f6 0x3ec2fe858f0c06) (w 0x1f8409186d30222 0x37403c809f001e 0x16fc34c806702e6 0x1f2033c00d0af2)))) (q (q (q (w 0x18c033407980d2 0x19c0b4860e80cf 0x5d203ec00d0af2 0x27e006857900f2) (w 0x17f2052c13110a5 0x40411d823f069a 0xfec2e882d504da 0x180c184858f0bbe)) (q (w 0x342bc80df014a 0x44409140a58b7e 0x27c03180a50157 0x1dec2fe407d80fa) (w 0x18ec06385d10132 0x4342c780df0612 0x114c33081d10a5a 0x15e403e81ab03ae))) (q (q (w 0x177c0338177001a 0x44c086812100ee 0x93c0ed407d80fa 0x1904301826d086a) (w 0x5dc03e80f7038e 0x1f603b85df00ce 0x18e03e80630ced 0x1dca03ec0590811)) (q (w 0x18c30585df023e 0x180c0a3845b0cae 0x1dc03381770c82 0x188c041819e813f) (w 0x163c0d887cf08a6 0x182c04f80f101ee 0x1dc033817700c6 0x18c35385f680c7))))) (q (q (q (q (w 0x182a033c00d0af2 0x6c4041c0b90f32 0x11c026848d0d5a 0x163c3d3830b0336) (w 0x3dc07d810f021a 0x19c07880770b7e 0x17dc06f81750282 0x188c006857900c6)) (q (w 0x1234041409f88a6 0xc2c3e78047009a 0x43c2c787a70d5a 0x75c0d580f701f6) (w 0x19c03b85bf013e 0x37c0b9817502ee 0x342bc80630bee 0x226409b84f480ef))) (q (q (w 0x1e408381250616 0x17dc06f806700ee 0x36006857900c6 0x157a031c3b30e99) (w 0xd943ba400d801a 0x4c4362864080cf 0x1e6199835c80ef 0x1e32041c53302fd)) (q (w 0x1264292409f86de 0x1612052c5990b0e 0x1cf2017c889005e 0x3ec40940ad8262) (w 0x31616d82fa815f 0x31e0ec81ab01d9 0x76c0638163091d 0x48a063c45d085e)))) (q (q (q (w 0x226a06dc0f7025a 0xb7416840ed822e 0xc1431d40f3812a 0x148c269851a8203) (w 0x173c04c858c823b 0x2940d784b8823f 0x29629281970b32 0x4b407b81bf0755)) (q (w 0xf0c006413f82fa 0x6600c808682a7 0x52c0a986b108a1 0x1a40a4800f02da) (w 0x526056800080d3 0x1a4081816d024d 0x49e14b828680d3 0xcaa034c0690001))) (q (q (w 0x206c0ec4153855a 0x49c1f141558b42 0x4141a741278526 0x4fe09f8000820b) (w 0xfdc1fd800b0769 0x4b4055415b839a 0xe440a2415b82b6 0x156420c8041051a)) (q (w 0x17a0a2c1b505b6 0x182401e87610926 0xb6c2f68041089a 0xf60a08095036a) (w 0x29c0c380710a21 0x122c02b842302e2 0x10604a82910e02 0x189428882b90079)))))) (q (q (q (q (q (w 0xb6c2e081410082 0x1644297860d036a 0x51426c403d827e 0x6d40af803d0e66) (w 0x164429780950c1a 0x56c2e983d1027e 0x5a407d889c807b 0x4b4108812301be)) (q (w 0x8440ef80df0bea 0x4b40ad803d0da6 0xe143be403d8002 0x9b4303404184ca) (w 0x4b4369878a80bf 0x1c4258803d00e3 0x2054272403d8002 0x8841bc40718002))) (q (q (w 0x1a40b9413f843a 0x17408686f080d3 0x1a6034816e80bb 0x130a0a2c3ad0741) (w 0x3b4082415b85c2 0x416162848081db 0x720aec4cd0b8d 0xb6c113401d825e)) (q (w 0x22e065808a82bf 0x20e20b0c1c707f1 0xab40b941678182 0xb4c1cb87c282df) (w 0x4b436981e282eb 0x1d4408d842082f3 0x1c1c3c280e28237 0x126c249845d0cfe)))) (q (q (q (w 0x1bf4462857481c7 0x4cc39e417f8e1e 0xbc27580010b2e 0x14142b6805b002e) (w 0x126c217817f0b52 0x5e17d84910cc2 0x2234150865f10a9 0x19fc2cb81bb01c6)) (q (w 0x1bc05340e38926 0x167c0dd851700df 0x1c3c04986fd0a16 0xe2c00b803d01c6) (w 0x1244330849b0846 0x46c01d401785f6 0x612053c4910cc2 0xf843db832d07ea))) (q (q (w 0x6ac0eb817707c6 0x165c3a8842106aa 0x2c01e80a70baa 0x1af424d845d003e) (w 0x1b6c2cb40a7892a 0x16c0d5802f0ffe 0x1754282856d0842 0x2c00b80a702fe)) (q (w 0x198424d842f08ba 0x1f0a00bc2fb0922 0x9ec1d0830104fa 0x1dec2698619012e) (w 0x147c2948523047e 0x12443618661002e 0x7dc34b401785f6 0xa140f6800f020e))))) (q (q (q (q (w 0x29e00f8703060a 0x8c071c11701dd 0x16c2b640238416 0x3ac35940ef8a0a) (w 0x21bc132833e820f 0xebc31a413385fa 0x17e416d88f482ff 0x6161df88b90c2e)) (q (w 0x6c409983430925 0x174c30682db0132 0x1ca44478877030a 0x86400a860e8267) (w 0x4cc0008065055e 0x5fc01e814b108e 0x132c1d783610412 0x8c14183a10752))) (q (q (w 0x4c41a04133856e 0x41d780df024a 0x1aa445f417f8266 0x17043488827079e) (w 0x21400d80c1076e 0x1243078191010e 0x40f6817f0d6a 0x132c0a083610412)) (q (w 0xa0c1d0829f075e 0x21920c2c133056e 0x124434d88d9115e 0x2e20c3c82310de) (w 0x6ac4148189804e 0x1a4441386c90c92 0x20a20cbc8250106 0x2cc34888270c92)))) (q (q (q (w 0x18bc4128197019a 0xebc00586b50106 0xa0c1d0829f0752 0x233a041c185056e) (w 0x65435c419790e6 0xebc00080df02a6 0x20e04181850266 0x48c086819303bd)) (q (w 0xebc000812d007a 0x10e42b241538106 0x4441c188230782 0x170410881230642) (w 0xdd4000812d007a 0x12415781530002 0xd84041803d0d6a 0x132c0a083af056e))) (q (q (w 0x20e09980230506 0xebc041817f0d25 0x52c1d786928107 0x20a20a9c4cb0106) (w 0x133c330873901fa 0x1a420bfc8d908b2 0x78409688290376 0x209c0bf81ab0246)) (q (w 0x208c31b81030296 0xea41d7820503da 0x4cc01182830742 0xadc26580830296) (w 0xea011c00102a6 0x21bc24886610186 0x3f41db8823015a 0x9ec15486e1014e)))))))) (q (q (q (q (q (q (q (w 0x110426d83bb0c6e 0xfea01dc14b0046 0x20e07b81c703ee 0x83412b87cb030d) (w 0x1b8410781ef042a 0x52c011800b0106 0x120c15740a78076 0x1274106839d042a)) (q (w 0xf0427e40c38016 0x1e4c2bb41038a22 0xaec1e085750ada 0x14bc0e481e08267) (w 0x409985d305ba 0x81c3a3820f0206 0x53c0a5806b0186 0x8c00586d90f96))) (q (q (w 0x7a201dc0a70076 0xec10081f303de 0x53c0a5806b0046 0x29e1eb82ae8077) (w 0x7cc0f7835d003e 0x29e05383a08267 0x29c150839d07c5 0xc9437080db031e)) (q (w 0x54e0a7814b00d6 0x5fe19086b30001 0x5fc3d180db1191 0x4cc31b8153054a) (w 0x53c0a5806b0076 0x1ae00d88b68077 0xab407e8819102a 0xd7419287cd0c6e)))) (q (q (q (w 0x4ce16287b30002 0x205440c801b0115 0x6e000817d01fa 0xd5c13682db094d) (w 0x11b433385c508ce 0x4cc19683d90036 0x53c1d081450752 0x2b407682c50f66)) (q (w 0x1aa00dc03b0002 0x36c07e88150dda 0x6c0f982ab0c6e 0x401187b3058a) (w 0x20c26d401b8076 0x1bb4065819110be 0x3f4359881501b6 0x1ae00080230016))) (q (q (w 0x7bc22087cb0e8d 0x2c03586370402 0x13b200dc01b0076 0x6e00d8001102a) (w 0x6e00d81ed0001 0x205c01dc8150001 0x1ae350826d05fa 0xac132824504c1)) (q (w 0x206c1aa82cd0d16 0x11641f485a10356 0x133c03582db017a 0x8fc16986610922) (w 0x1ae264808d065a 0x1ac2ea80bd0b9d 0x1ec167406b865a 0x1ac2e6884f0bf6))))) (q (q (q (q (w 0x51a035c4c9011a 0x58c000807b81ee 0x198445980bf00e2 0x130425b845d085e) (w 0xf64106868900d6 0x2c3d986950666 0xe8c1d481f3062a 0xaa419284c9011a)) (q (w 0xfea035c3a704f6 0x402038c1c70fa6 0x68a041c64701fe 0x121c0e2862b100a) (w 0x8fc0b582d3076e 0x178c2ee828f0bb6 0x5c4035408b8b8e 0xccc1ec80830116))) (q (q (w 0x132404680710776 0xaac15483a9064a 0x6c1d383a304f6 0x13aa00dc0230016) (w 0x139c27484f90a96 0x4a4097806b8efa 0xc37088c10246 0x1a540f68715001e)) (q (w 0xaac1d183d902e2 0xaa419583250666 0x6c1d381f3050a 0x13c06840718002) (w 0xe34135803e809f 0x121c35e862b06f2 0x1fc40b582d305be 0x264027828f0bb6)))) (q (q (q (w 0x171c2c385e30bba 0x91c03885d70b5a 0x1ecc34a8333041a 0x6c18a80230716) (w 0xe8c1d4827b03e6 0xe9c1548325065a 0x13e33e8000807f 0xb32038c0990f7d)) (q (w 0xb74049877904ca 0x27c1b7882907f6 0x1c5425981228107 0xb2c24380010d7a) (w 0x25c13e408b847e 0x1b0c03882d30692 0x11cc25b81e70cc2 0x7441fd83550dea))) (q (q (w 0x9b404582dd1052 0x236411f808310ca 0x9ec0f986931046 0xc94195804f065a) (w 0xfea027c2ab0552 0x1cfc027836910a2 0x2c1d38285007e 0x54422a832a807f)) (q (w 0x6c01f82a9050a 0x5b446180c2809f 0x20e1b783730682 0x434089866f0001) (w 0x2c1d6808307f6 0xcac1ec816e8107 0xc841f2408b864e 0x29c19240d1854a)))))) (q (q (q (q (q (w 0x5b40b480d1014f 0xeea045c3a10116 0xfc011808b0106 0xbaa041c04f0742) (w 0xdcc1fd810d0226 0x2c466848d041a 0x22e00d80830046 0xdb41fd86d301c9)) (q (w 0xfea076c7af041a 0x30c1b981338da6 0xeb404580ed01ca 0x23341d080230016) (w 0x20c35a8049000a 0x22e01f801b009e 0x163428d809302d5 0x30e2c285930b16))) (q (q (w 0x1fa40ae84450341 0x2e413283b70186 0x48c078810f04c2 0x1b4c05582450016) (w 0x3b6072818f025a 0x1fa420586a90d99 0x2e20a2c3b70186 0x1f340a2802b0da6)) (q (w 0x5dc072800b01da 0x3b607d81008057 0x3b401583710c79 0xa94072832101a2) (w 0x1ecc10680a70232 0x11c024808b09b6 0x1ad400280090c5e 0xe841d48083119a)))) (q (q (q (w 0x6c01f8141009e 0x42c3f140098046 0x20643c080548037 0xfe06084ec8057) (w 0x6e000801b1141 0x18b2027c14b0c69 0x22e13b80838472 0x9406680a30165)) (q (w 0xaac1d34025804e 0x1aa429040a782da 0x4a420587e903b6 0x3e432081230186) (w 0x401e80dd001e 0x7cc13d83a902ee 0x5341d383a302e2 0x6c1db8119014e))) (q (q (w 0x5541e987288167 0x1df4094845d0d7a 0x1904091849b092a 0x3c00e80f910d2) (w 0x211c00085c101ba 0x7cc150878f07c6 0x50401e80c9076e 0x1aa4365401d82d2)) (q (w 0x30c094840b0fd2 0x19aa068c6410246 0x1714333846d02b6 0x34407880f908d2) (w 0xea4000803d01ba 0x2cc0a0801d0742 0x4640a6801b0012 0xe7440f401d876e))))) (q (q (q (q (w 0x564162864d046e 0x8c1dd818b020a 0x406e80a70012 0xb433b40b38232) (w 0xa8404280870196 0xe8c1d0800f02d2 0x406e80b3003e 0xf40118055003a)) (q (w 0x7608c80a7029a 0x4a4097864100d5 0x1a0407c88470246 0x7c1d1800f02d2) (w 0x37401e814d0012 0xaba00fc1190002 0xb14326839d045a 0x7c1dd818b02b2))) (q (q (w 0x24011800101ba 0x2ea00fc119014e 0x3e4051402d8da6 0x15636981230172) (w 0xb40668025025e 0x2c000803d004a 0x8c00f8053003a 0x374000401d829a)) (q (w 0x3a200fc0fd001e 0x7c05088370f2e 0x52c37f805d03e6 0x240a68119003a) (w 0x7e207872c803b 0x165c2d382db093d 0x13b43be801f0b42 0xe7419683e302ee)))) (q (q (q (w 0x9dc3db82af0472 0xcec1508238803f 0x984106801f09b6 0x45408b81a304ee) (w 0x3dc40a80ad0252 0x1b4c00580db0e7a 0x45c097808a803f 0x234c2494025822a)) (q (w 0x102c05286a905fa 0x59c1db80c30fd2 0x43c041826504ee 0x9409180f10222) (w 0xb61f281771192 0x198425f807101dd 0x30c47284910fd2 0x4e439583b705fa))) (q (q (w 0x99413b802d031a 0x48c088810f0106 0x2c1f28077004a 0x102c35488d2804b) (w 0xbf406184930fd2 0x1cac02a877d076e 0xf64451800b00a6 0x48c08780310da6)) (q (w 0xa84012833d0462 0xeec00286b504f6 0x4c00f87170752 0x1c00a8003048a) (w 0x44011801b01ce 0xb6004801d01d6 0x198435e80bd032d 0x1cb44728491092a))))))) (q (q (q (q (q (q (w 0x1df440b805585fa 0x64044802b007e 0x48c0878031005a 0xcf411883d9065a) (w 0x1ad413d82a1004a 0x1c5c1d483bb000a 0xc1228013003e 0x3ac0038011002a)) (q (w 0x2400d801d01ce 0x1ac01f402d8046 0xa8400c80890056 0x7438b80050d6a) (w 0xedc02a40198046 0x14c39580b90efa 0x4a408a812f0032 0x20ec005833d005a))) (q (q (w 0x941ec88a3065a 0x1435a827b0542 0x7c38b83bb0752 0x4400a8003048a) (w 0x8c00d80070026 0x7407380eb0da6 0x197440e40058012 0x7c38b83bb000a)) (q (w 0x4c0088015048a 0x39c0758003000e 0x7400d80090046 0x1608680b08007) (w 0xc08c40078226 0x48408681de8007 0x26000818d025a 0xfea008c0f70001)))) (q (q (q (w 0x4e005800701c6 0x20dc08340038006 0x33405d40158142 0xb6c0f2401980a6) (w 0x208c41388d90037 0x13b4182830110ca 0x439e80ad025e 0xe6c0b0814b009e)) (q (w 0xbf200ec00b0006 0x7e11f88170212 0x173c2cb80c710c1 0x1d5c00f85d50ada) (w 0x13b43be81290296 0xb1400c4023825e 0x1c6c103820b0dd6 0xc1440780150042))) (q (q (w 0x2b409781150046 0x52c0a7873d01b6 0x2c001839b02c2 0x400e81a7011a) (w 0x1f7a003c0070022 0x1e003800101ee 0xe0200ac3db0135 0x109434f84910ee6)) (q (w 0x30c02b802f084e 0xf7c14283a9055e 0xc7c191800f00ee 0x5410888c10d7e) (w 0x7d436988a30326 0xc0c0968007007a 0xf9200ac3b70006 0xb14004818d063e))))) (q (q (q (q (w 0x6636988a28013 0x2304007807f10b9 0x6400181f502f2 0xc181832301c2) (w 0xa8415f875a801f 0x4b400781248033 0xc0c00a80090032 0x238c273400f8006)) (q (w 0x205c27284dd09e2 0x72c0ab837509d6 0x3e01e8007001e 0x560e5815709d9) (w 0xedc0ae80090d25 0xc0c0078587002a 0xf4001812d1142 0x161a004c001000e))) (q (q (w 0x2040c9801702ba 0x228c19182af0562 0xc0c0bc86d30422 0xe7c1cd812d1142) (w 0x1c0a880490006 0x41db8009007a 0x77408780b0801f 0x72c05a80b910e2)) (q (w 0x5440268047001e 0xf4003800b0012 0x85403f82ae8013 0x77c10681930102) (w 0x45c1cc83b10606 0xfe4210836906e6 0x240e6866d07f6 0xc0fa800b007a)))) (q (q (q (w 0x3e05583fa8013 0x165c2cf8099003d 0x7c30040158afe 0x13b200bc5d510e6) (w 0x76097801980d6 0x7a010c1290262 0x20242c5401f90f2 0xbf42498015003e)) (q (w 0x10400b84eb05b6 0x3c4224401589da 0x8fc0d880990246 0x178c2c385db0b32) (w 0x30441a40178b8e 0x1dec11f811d011a 0x20242cf401f8e72 0x124c330801f0b16))) (q (q (w 0x7e16d82fd0922 0x124c3ba867f11e1 0xc32011c2fd1046 0x9c02280b70f56) (w 0x8c2c240258182 0x12443308197003e 0x59401a401f85fa 0x15042fd852b0fe6)) (q (w 0x16342bb85b90bd2 0xe14140805f04da 0x5400b801f04ca 0x1afc01283b70042) (w 0x841818301002a 0x236411f8344803f 0x2ac00f40239046 0x400980210016)))))) (q (q (q (q (q (w 0x1400180070012 0x2400380130042 0xfec00c40138002 0x4a409781170226) (w 0x400988a10c86 0x4e00480070016 0x8445080ab0029 0x5600480070002)) (q (w 0x114c2e6863f068d 0x5ec02d81d70152 0x57c28240198362 0x57c2ba401f8a16) (w 0x6c400f80190ada 0x6c2c5401984da 0x16c054401b8b0a 0x642b385970a02))) (q (q (w 0x12ba00cc26d0036 0x144c3e1805b0836 0x17542be85930c02 0x16c16d87f28037) (w 0x15dc28685cf0bf6 0x5c00d80190b1a 0x48c18f80f100ee 0x4c0048301024a)) (q (w 0x4bc4508303000e 0x560008003002a 0x5e005811b0c69 0xfec25483550045) (w 0x185430e81ab084e 0x16442bd809900b6 0x74400740199046 0xb742728829025e)))) (q (q (q (w 0xaec1e0856504be 0x2364348823f0032 0x5c18281031046 0xc08d80010602) (w 0x1c0048013002a 0x5408d86930016 0x4bc276400f8016 0x5606f860e8027)) (q (w 0x228418140178002 0xc0078001002e 0x64094801c8033 0x400b83030c86) (w 0xc0038009001e 0x1c1b48132800f 0x3c00080170606 0x17dc001c0030016))) (q (q (w 0x1dd412d870a800f 0xb2c13f88068013 0x8fc34d866104c6 0xe001800c8017) (w 0x1f0c29f400d878a 0x23a007c0cf01a6 0x384318401980fa 0xf400a854c8037)) (q (w 0x6c43c387ce803b 0xb5c16c8686803f 0x8e00e859c8043 0xc22012c38b0615) (w 0xe2c3e040278716 0xb61c5847a8057 0x49a017c38b0ff1 0xe2c3a540318716))))) (q (q (q (q (w 0xfe11f8174806b 0x1a6c00582210e9d 0xbf41ab849105ea 0x15b42bb85750afa) (w 0xf142b485350ade 0x9b425d40418786 0x11e162802e808b 0x15b201ac0f70069)) (q (w 0x12441c786610f12 0x6ec17387330832 0x146415880350afa 0x36c2b340498ade) (w 0x15b2024c0010092 0x1c62026c51905ba 0x108c0eb809100de 0xbec24d845d085e))) (q (q (w 0xbc16284fd009a 0x159428c81af0562 0xba026c56f0092 0x21ea027c56b0f6e) (w 0x4d43f54053840e 0x22a42b640558012 0x15d401280550aee 0x14642b780490aca)) (q (w 0x159c017856b0f6e 0x3ca026c7f7009a 0x104c33081a10eaa 0xe5417d849b0922) (w 0x15b404a855905ba 0x1242b282b106ce 0xbc3db85190ade 0x15b2026c04d0ad6)))) (q (q (q (w 0x104c330867f03fe 0x1ccc24d84910926 0x1464158804d0afa 0x1262b780490aca) (w 0x15dc11d868f0001 0x159c1c7865f0c32 0x6ac0e0832f07da 0x19fc01787f705b6)) (q (w 0x1012026c0c50926 0x27a02ac33904e2 0x1561b780550f32 0x1dac2b1801b0139) (w 0xcb405e85728037 0x6c2ba8025064a 0x13424a83ef0d7a 0x15b406283c30fee))) (q (q (w 0x6c01a857c8037 0x15bc02482b1054a 0x4dc004401b8a92 0x13c00d80528013) (w 0x1b540ce401b808e 0xb4c0228395027e 0x1244330849b0826 0xd63ce84950d7a)) (q (w 0xd9c1fd868306a1 0xd411d823f0aea 0xb5416d80210afa 0x104c2b285690ae2) (w 0x68201ac79d0936 0x236c3bd839501ea 0xffc11e843b006a 0x124402c84130cc2))))))))) (q (q (q (q (q (q (q (w 0x9b43ce86210936 0x14d427280090aee 0x13f43fb80990ad2 0x13c00d8565058a) (w 0x15b42a482b10ade 0xd944064009805e 0xd61e185b28037 0xa022c1af114d)) (q (w 0x15a42a78015006a 0xf0c0114015801a 0x3600680030ace 0xb2011c01500f9) (w 0x1f62016c76b0c8e 0x24c2c485270022 0x4604685cb0132 0x1f3a01ac63305f5))) (q (q (w 0x2fa023c2db0cb6 0x5411e40238046 0x13600a84088093 0xd7a027c01507fd) (w 0x541264053802a 0x16e00a808e80af 0x82005c0150015 0x5400c4021802a)) (q (w 0x660278020802b 0x17601287b30485 0xb6016831f0d19 0x17e0858113034d) (w 0x1bea035c0df09a1 0xc0b982e50d66 0x1c604b804e80df 0x1f63b3809f0a4d)))) (q (q (q (w 0xf0c03e809f0a5d 0x183203ec003077a 0xf0c03e85f90ece 0x17203ec003077a) (w 0x176001869d0e86 0x181444280350c0e 0x1f400183bd0b76 0xbec06282d505ba)) (q (w 0x16400c821e806b 0x14f40088019817e 0x1f203fc2690786 0x1f616a82db05ba) (w 0x1f62040c093043d 0x2342c8839308c6 0x8fc3bd825f0c32 0x14bc12083bd0bfe))) (q (q (w 0x151427b807d0102 0x1f600183bd0ece 0x62041c03b023d 0x1504279808304d2) (w 0x1984361807f00fa 0xd424d8491085e 0x66001826504d2 0x406f812f0249)) (q (w 0xc2798885006b 0xa7c1b5818880fb 0xaf43a680630056 0xc3b3807904de) (w 0xac01d85908057 0xf52015c099011a 0x220427387d900be 0x23404c80110056))))) (q (q (q (q (w 0xae00183bd0786 0x2204277833300ed 0x1c742fc403b8786 0x16d432180550be2) (w 0x401d8035000e 0x198400183c30056 0x162201dc2ff0922 0xe5411d8353008a)) (q (w 0xb3c16885f10002 0x4429382dd10b2 0xd4022c3c3004e 0x126c20984910cc2) (w 0xc01e800d05fe 0x94c00d8000806b 0x20442c821b09e2 0x138435184df0ece))) (q (q (w 0xec02280351102 0x1244209866100fa 0xc00c82ff0936 0x68200cc03d001a) (w 0x16242f880f1007e 0x4bc39e80af0162 0x5c27780110002 0x124420986610d86)) (q (w 0xf0c00c879d0936 0x14c1bd40198006 0x6e23c84c10e9e 0x604039861d0379) (w 0x117421781d903b6 0x10c422782130036 0xb7416c802100b6 0x9b415c82b505b6)))) (q (q (q (w 0xf942a280388037 0x76c0bb81810306 0x1254196845d0d7a 0x6c17e849f0936) (w 0x6e13682b90562 0xd617e8663043d 0x50c02880430851 0x13c20680bf04fe)) (q (w 0xb64010805b002a 0x37c29e8011006a 0x6c094812b024a 0xef41e1826d0002) (w 0x19442f8401b8572 0x9e01385f30bf2 0x1d43f281410085 0x49409481db02ee))) (q (q (w 0x1d3c11d802701be 0x1a7c23b845305a6 0x109c214842b084a 0x5402780bf04fe) (w 0x8416c82db0002 0x10c410980710572 0x6c1e182b90042 0x64001803d001a)) (q (w 0x145402a8544802b 0x14ec2a3854109c2 0xef416d82dd002a 0xf400680190036) (w 0x20c27940158006 0xd6199813c8043 0xac26f852f0a52 0x2c10f80810042)))))) (q (q (q (q (q (w 0x6c15c83bd0786 0xc01e800d0032 0x5417e84910cc2 0x151401a800e8017) (w 0xef4005854109c2 0xf400680190036 0xbf424886c30006 0x4410f400b802a)) (q (w 0x1244330800b0a7a 0xc1e1801505fa 0x9a005c0190572 0xb441c7823b00ae) (w 0x1a7c33f82cf0ef6 0xf0c0088023084e 0x17fc419886a801f 0xef4036876709ee))) (q (q (w 0x6842c640118006 0xda41a880f101fe 0x15c00885fb0c0e 0xb441c783950476) (w 0x1a7c33f82cf0ef6 0x9940118427088e 0xbdc133805b001e 0xf4006801b0016)) (q (w 0xc00c82b50572 0x3c04b804c801f 0x64005826700b6 0x14f43b38544801f) (w 0x2c132800f0a82 0xf400680190036 0x2e00183bd0786 0x1592007c5731191)))) (q (q (q (w 0xf9c3e780411136 0x460ed8129078a 0x187406c80590091 0x4ac39e85650aaa) (w 0x5dc0ed80010252 0xdfa00ac3c50a6a 0x16117856b000a 0x15f41f581d50021)) (q (w 0xdf40948001000a 0xf941d4832d04e6 0x1af433f801507c6 0x1254249845d085e) (w 0x2401782fd0936 0x161368377078a 0xb742be805d0a31 0x14008c2d505b6))) (q (q (w 0x240e9800f0ad6 0xf1400587f7005e 0x1603680030786 0x1b400581d3031d) (w 0x7c0168564802b 0x4a422e867f0002 0x127c020849b0926 0x1fdc2be82db05fa)) (q (w 0xddc1e28009005e 0xca00cc32d04da 0x127c27281290052 0x1d0c28c80c905ba) (w 0xcdc00c83b3041a 0x541f183e5065a 0x1b40e9800f000a 0x15ac01787f70786))))) (q (q (q (q (w 0xc1e2800b0012 0x13940578000800b 0xddc13680410013 0x3e1e2857d05b6) (w 0x44401281230f45 0x15cc09d877500ce 0xbc1e1800f0aee 0x5600183c50fee)) (q (w 0x22a428c879900b9 0x1ecc00080db0aca 0xc2b580250aea 0x5400487ef0aee) (w 0x1fdc0178005001a 0x1600183c50016 0x192c03583d900dd 0x5c2e5400981be))) (q (q (w 0xc1e2856d0786 0x1a41724005800a 0x4005c00301be 0x15c41e185e5001b) (w 0x560018005078a 0x19bc1368129081d 0x9432180fb0bd2 0x540bb80010012)) (q (w 0x17b400e85b1061e 0x15c41e185e5077a 0x260018005078a 0x189c32b87270ecd) (w 0xb6c1f482f509ae 0x17942f680090bde 0x35c0fc81fd0b92 0xc3c18881fb01aa)))) (q (q (q (w 0xf0c1de80050626 0x62c00540058006 0xcdc24240098002 0x140c02e8799042a) (w 0xda005c009000a 0x32400084dd025e 0x24002803d0016 0x13fc22e807a8017)) (q (w 0x1dcc023849b0002 0x13fa00ac2db04da 0x5428683170292 0x5dc005851305b6) (w 0x740048505001a 0x12c0184009800a 0x1934162822d055e 0x4032818b00c2))) (q (q (w 0x1400180091116 0x42002c017000e 0xf143fb856d0ad6 0x15d2003c003005e) (w 0x2642c84e5015e 0x9404c82330ac9 0x1e6410d87b3043e 0x4004851900ba)) (q (w 0x1fdc2b585710a6a 0x1a7c1e2802f0ada 0xc00382fd0926 0x15cc03b4007800a) (w 0xbc1e1800f0aee 0x400383c50ada 0x1fda003c003000a 0xbc2bb80030e16))))))) (q (q (w 0x13940018001026e 0x1c136857704ca 0x1600183c5000a 0x15bc1e186990bb1) (w 0x4c0028003078a 0x1000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h16 h39 h55 h59 h61 h84 h86 h95 h107 h111 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have good : Claims4 f s1965736 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u98 Z1730 98),Z3318,Z4161⟩,⟨Z610,(R Z2088 u43 43),Z3706,Z610⟩,⟨(R u86 Z1059 86),Z2488,Z3925,(R u86 Z1059 86)⟩,⟨Z1406,(R (R Z2906 u119 119) u128 128),Z4051,Z1406⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1802 34),Z3456,(R u65 Z238 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R u111 (R u107 Z2197 107) 111),Z3773,(R (R Z666 u79 79) u109 109)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2630,Z3948,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2959 u123 123) u125 125),Z4075,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z426 1),Z1888,Z3561,(R u1 Z426 1)⟩,⟨Z814,(R u107 Z2257 107),Z3832,Z814⟩,⟨Z1235,(R (R Z2699 u84 84) u114 114),Z4009,Z1235⟩,⟨Z1529,(R u63 (R u59 Z3025 59) 63),Z4099,Z1529⟩⟩,⟨⟨Z546,Z1955,Z3632,Z546⟩,⟨Z962,Z2339,(R Z3898 u8 8),Z962⟩,⟨(R u59 Z1345 59),(R Z2779 u22 22),(R Z4032 u23 23),(R u59 Z1345 59)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z3119 u123 123) u128 128),(R Z4139 u112 112),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1736 98),Z3325,Z4165⟩,⟨Z616,Z2117,Z3739,Z616⟩,⟨Z1069,(R (R Z2538 u81 81) u114 114),Z3934,Z1069⟩,⟨Z1427,(R Z2911 u128 128),Z4059,Z1427⟩⟩,⟨⟨(R u86 Z289 86),(R u98 Z1826 98),Z3463,(R u86 Z289 86)⟩,⟨(R Z695 u16 16),(R u111 (R u107 Z2207 107) 111),Z3803,(R Z695 u16 16)⟩,⟨Z1182,(R (R Z2645 u119 119) u123 123),Z3956,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),Z2965,(R Z4083 u109 109),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1910 34),Z3594,(R u65 Z446 65)⟩,⟨(R (R Z826 u79 79) u112 112),Z2294,Z3861,(R (R Z826 u79 79) u112 112)⟩,⟨Z1273,(R (R Z2724 u55 55) u61 61),(R Z4017 u23 23),Z1273⟩,⟨Z1536,Z3071,(R Z4125 u109 109),Z1536⟩⟩,⟨⟨(R u107 Z558 107),(R u39 Z2016 39),Z3639,(R u107 Z558 107)⟩,⟨(R (R Z966 u81 81) u84 84),Z2354,(R Z3903 u8 8),(R (R Z966 u81 81) u84 84)⟩,⟨Z1369,(R u86 Z2788 86),Z4036,Z1369⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z3198 u61 61) u64 64),Z4145,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u39 Z1752 39),Z3337,(R u65 Z117 65)⟩,⟨(R u15 Z621 15),(R u34 Z2137 34),Z3758,(R u15 Z621 15)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u34 (R u18 Z2560 18) 34),Z3938,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2922,Z4063,(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R Z402 u71 71),(R u98 Z1837 98),Z3488,(R Z402 u71 71)⟩,⟨Z718,Z2223,Z3813,Z718⟩,⟨(R u86 Z1212 86),Z2671,Z3960,(R u86 Z1212 86)⟩,⟨Z1504,Z2997,Z4089,Z1504⟩⟩,⟨⟨Z462,(R u34 Z1922 34),Z3613,Z462⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2300 u47 47) u61 61),Z3874,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2750 u119 119) u125 125),(R Z4021 u23 23),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u86 Z1546 86),(R u59 Z3079 59),(R Z4130 u109 109),(R u86 Z1546 86)⟩⟩,⟨⟨Z569,Z2056,Z3651,Z569⟩,⟨Z1023,(R (R Z2377 u109 109) u112 112),(R Z3913 u8 8),Z1023⟩,⟨(R (R Z1390 u95 95) u123 123),(R u86 Z2795 86),Z4042,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3220,Z4153,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨Z176,(R Z1795 u103 103),Z3405,Z176⟩,⟨(R u15 Z634 15),(R u98 Z2154 98),Z3763,(R u15 Z634 15)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u59 Z2602 59),Z3944,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1455,Z2946,(R Z4070 u112 112),Z1455⟩⟩,⟨⟨(R u1 Z420 1),Z1850,Z3521,(R u1 Z420 1)⟩,⟨Z722,Z2241,Z3827,Z722⟩,⟨(R u86 Z1222 86),Z2690,Z3987,(R u86 Z1222 86)⟩,⟨Z1513,(R (R Z3016 u90 90) u114 114),Z4095,Z1513⟩⟩,⟨⟨(R u15 Z513 15),(R u98 Z1942 98),Z3617,(R u15 Z513 15)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2331,Z3879,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R u18 Z1303 18),Z2761,(R Z4028 u23 23),(R u18 Z1303 18)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z3112,(R Z4135 u112 112),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z2062 u103 103) u112 112),Z3688,(R Z588 u16 16)⟩,⟨(R u86 Z1052 86),(R (R Z2456 u47 47) u64 64),(R Z3917 u8 8),(R u86 Z1052 86)⟩,⟨Z1395,(R (R Z2880 u55 55) u64 64),Z4047,Z1395⟩,⟨(R u34 Z1721 34),(R (R Z3226 u125 125) u128 128),Z4157,(R u34 Z1721 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1731 98),Z3319,Z4162⟩,⟨Z613,(R u107 Z2093 107),Z3733,Z613⟩,⟨Z1063,Z2512,Z3927,Z1063⟩,⟨Z1411,(R (R Z2907 u119 119) u128 128),Z4052,Z1411⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1803 34),Z3458,(R u65 Z239 65)⟩,⟨(R (R Z670 u79 79) u109 109),(R u107 Z2200 107),Z3774,(R (R Z670 u79 79) u109 109)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2636,(R Z3951 u109 109),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4076,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z429,(R (R Z1900 u103 103) u109 109),Z3579,Z429⟩,⟨Z815,(R u107 Z2258 107),Z3848,Z815⟩,⟨Z1245,Z2710,Z4011,Z1245⟩,⟨Z1530,(R u63 (R u59 Z3029 59) 63),Z4100,Z1530⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3633,(R u107 Z547 107)⟩,⟨Z963,Z2341,(R (R Z3900 u8 8) u23 23),Z963⟩,⟨(R u59 Z1351 59),Z2781,(R Z4033 u23 23),(R u59 Z1351 59)⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z3120 u123 123) u128 128),(R Z4140 u112 112),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1739 98),Z3327,Z4166⟩,⟨Z617,(R u34 Z2119 34),Z3741,Z617⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2539 u81 81) u114 114),Z3935,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1430,Z2912,Z4060,Z1430⟩⟩,⟨⟨(R u86 Z293 86),(R u98 Z1827 98),Z3464,(R u86 Z293 86)⟩,⟨Z701,(R u111 (R u107 Z2209 107) 111),Z3806,Z701⟩,⟨Z1200,(R (R Z2646 u119 119) u123 123),Z3957,Z1200⟩,⟨Z1500,Z2989,(R Z4084 u109 109),Z1500⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1911 34),Z3595,(R u65 Z447 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2297 u47 47) u61 61),Z3866,(R (R Z827 u79 79) u112 112)⟩,⟨Z1274,(R (R Z2726 u55 55) u61 61),(R Z4018 u23 23),Z1274⟩,⟨(R u86 Z1540 86),(R u59 Z3073 59),(R Z4127 u109 109),(R u86 Z1540 86)⟩⟩,⟨⟨(R Z559 u79 79),(R u39 Z2017 39),Z3641,(R Z559 u79 79)⟩,⟨(R (R Z967 u81 81) u84 84),Z2374,(R (R Z3908 u8 8) u109 109),(R (R Z967 u81 81) u84 84)⟩,⟨Z1370,(R u86 Z2789 86),Z4037,Z1370⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3200 u61 61) u64 64),Z4147,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1770 u3 3) u43 43),Z3339,(R u65 Z128 65)⟩,⟨(R u15 Z622 15),(R u98 Z2145 98),Z3759,(R u15 Z622 15)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u34 (R u18 Z2561 18) 34),Z3939,(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u59 Z2926 59),Z4064,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R Z403 u71 71),(R u98 Z1838 98),Z3493,(R Z403 u71 71)⟩,⟨Z719,Z2235,Z3816,Z719⟩,⟨Z1216,Z2678,(R Z3981 u23 23),Z1216⟩,⟨Z1507,Z3003,Z4091,Z1507⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u98 Z1932 98),Z3614,(R (R Z509 u66 66) u90 90)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2302 u47 47) u61 61),Z3875,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2752 u119 119) u125 125),(R (R Z4024 u23 23) u109 109),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1606,(R u59 Z3080 59),(R Z4131 u109 109),Z1606⟩⟩,⟨⟨Z575,(R (R Z2058 u103 103) u112 112),Z3680,Z575⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),(R (R Z2378 u109 109) u112 112),(R Z3914 u8 8),(R (R (R Z1044 u5 5) u22 22) u23 23)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u86 Z2799 86),Z4044,(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3222,Z4154,(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z1799,Z3427,(R (R Z190 u66 66) u84 84)⟩,⟨Z637,(R u98 Z2157 98),Z3764,Z637⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u59 Z2608 59),Z3945,(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2947,Z4071,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z421 1),Z1852,Z3524,(R u1 Z421 1)⟩,⟨Z723,Z2242,Z3829,Z723⟩,⟨(R u86 Z1223 86),(R (R Z2695 u84 84) u114 114),Z3990,(R u86 Z1223 86)⟩,⟨Z1516,(R (R Z3017 u90 90) u114 114),Z4096,Z1516⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1943 98),Z3618,(R u15 Z518 15)⟩,⟨Z917,Z2332,Z3881,Z917⟩,⟨(R u18 Z1305 18),Z2767,(R Z4029 u23 23),(R u18 Z1305 18)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z3113,(R Z4136 u112 112),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z2064,Z3697,(R Z590 u16 16)⟩,⟨(R u86 Z1053 86),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3922 u23 23),(R u86 Z1053 86)⟩,⟨Z1400,(R (R Z2883 u55 55) u64 64),Z4048,Z1400⟩,⟨(R u34 Z1724 34),(R (R Z3227 u125 125) u128 128),Z4158,(R u34 Z1724 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1732 98),Z3321,Z4163⟩,⟨Z614,(R u107 Z2106 107),Z3735,Z614⟩,⟨Z1064,Z2525,(R Z3930 u109 109),Z1064⟩,⟨Z1413,(R (R Z2909 u119 119) u128 128),(R Z4055 u109 109),Z1413⟩⟩,⟨⟨(R u86 Z281 86),(R u34 Z1810 34),Z3460,(R u86 Z281 86)⟩,⟨Z681,(R u111 (R u107 Z2201 107) 111),Z3800,Z681⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R Z3952 u112 112),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4077,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1904 u103 103) u109 109),Z3589,(R u65 Z437 65)⟩,⟨Z817,(R u107 Z2259 107),Z3849,Z817⟩,⟨Z1259,(R (R Z2721 u55 55) u61 61),Z4013,Z1259⟩,⟨(R u86 Z1534 86),(R u63 (R u59 Z3031 59) 63),Z4102,(R u86 Z1534 86)⟩⟩,⟨⟨(R u107 Z548 107),Z2011,Z3635,(R u107 Z548 107)⟩,⟨(R (R Z964 u81 81) u84 84),Z2343,(R Z3901 u8 8),(R (R Z964 u81 81) u84 84)⟩,⟨(R u59 Z1357 59),(R u86 Z2783 86),Z4034,(R u59 Z1357 59)⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),Z4141,(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3328,Z4167⟩,⟨Z618,(R u34 Z2125 34),Z3745,Z618⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u34 (R u18 Z2551 18) 34),Z3936,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1439,(R u59 Z2914 59),Z4061,Z1439⟩⟩,⟨⟨Z396,(R u98 Z1828 98),Z3465,Z396⟩,⟨Z707,(R u111 (R u107 Z2214 107) 111),Z3808,Z707⟩,⟨(R u86 Z1210 86),Z2647,Z3958,(R u86 Z1210 86)⟩,⟨Z1501,Z2992,(R Z4085 u112 112),Z1501⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1917 34),Z3596,(R u65 Z449 65)⟩,⟨(R (R Z828 u79 79) u112 112),(R Z2298 u47 47),Z3868,(R (R Z828 u79 79) u112 112)⟩,⟨Z1277,(R (R Z2747 u119 119) u125 125),(R Z4019 u23 23),Z1277⟩,⟨(R u86 Z1541 86),(R u59 Z3074 59),(R Z4128 u109 109),(R u86 Z1541 86)⟩⟩,⟨⟨Z565,(R u39 Z2019 39),Z3642,Z565⟩,⟨(R u18 Z981 18),Z2375,(R (R Z3909 u8 8) u112 112),(R u18 Z981 18)⟩,⟨Z1381,Z2793,(R Z4040 u109 109),Z1381⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3201 u61 61) u64 64),Z4149,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u107 Z1780 107),Z3341,(R u65 Z130 65)⟩,⟨Z628,(R u98 Z2148 98),Z3761,Z628⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2594,Z3941,(R u86 (R u82 Z1114 82) 86)⟩,⟨(R (R Z1446 u84 84) u90 90),(R u59 Z2928 59),Z4065,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z408 1),(R u98 Z1839 98),Z3495,(R u1 Z408 1)⟩,⟨Z720,Z2236,Z3823,Z720⟩,⟨Z1217,Z2679,Z3983,Z1217⟩,⟨Z1510,(R (R Z3013 u90 90) u114 114),Z4092,Z1510⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1936 98),Z3615,(R (R Z510 u66 66) u90 90)⟩,⟨(R u18 Z893 18),Z2329,Z3877,(R u18 Z893 18)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2753,(R (R Z4025 u23 23) u112 112),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1617,(R u59 Z3081 59),(R Z4132 u109 109),Z1617⟩⟩,⟨⟨Z581,(R (R Z2059 u103 103) u112 112),Z3682,Z581⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R (R Z2379 u109 109) u112 112),(R Z3915 u8 8),(R (R (R Z1046 u5 5) u22 22) u23 23)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2800 u114 114),Z4045,(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3224 u125 125) u128 128),Z4155,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R u34 Z1800 34),Z3434,(R (R Z191 u66 66) u84 84)⟩,⟨Z650,(R u98 Z2160 98),Z3765,Z650⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2623,Z3946,(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2948,Z4073,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z423 1),(R u39 Z1854 39),Z3525,(R u1 Z423 1)⟩,⟨(R u15 (R u7 Z735 7) 15),(R u107 Z2252 107),Z3830,(R u15 (R u7 Z735 7) 15)⟩,⟨(R u86 Z1224 86),(R (R Z2696 u84 84) u114 114),Z4005,(R u86 Z1224 86)⟩,⟨(R Z1525 u22 22),(R u63 (R u59 Z3019 59) 63),Z4097,(R Z1525 u22 22)⟩⟩,⟨⟨(R (R Z536 u3 3) u43 43),(R u98 Z1948 98),Z3619,(R (R Z536 u3 3) u43 43)⟩,⟨Z960,Z2333,(R Z3895 u8 8),Z960⟩,⟨(R u18 Z1306 18),(R Z2776 u22 22),(R Z4030 u23 23),(R u18 Z1306 18)⟩,⟨Z1649,Z3117,(R Z4137 u112 112),Z1649⟩⟩,⟨⟨Z594,Z2070,Z3703,Z594⟩,⟨(R u86 Z1057 86),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3923,(R u86 Z1057 86)⟩,⟨Z1401,(R (R Z2884 u55 55) u64 64),Z4049,Z1401⟩,⟨(R u34 Z1726 34),(R Z3229 u128 128),Z4159,(R u34 Z1726 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1735 98),Z3323,Z4164⟩,⟨Z615,(R Z2115 u109 109),Z3738,Z615⟩,⟨Z1065,(R (R Z2537 u81 81) u114 114),(R Z3931 u112 112),Z1065⟩,⟨Z1426,(R (R Z2910 u119 119) u128 128),(R Z4056 u112 112),Z1426⟩⟩,⟨⟨(R u86 Z287 86),(R u34 Z1813 34),Z3462,(R u86 Z287 86)⟩,⟨(R Z694 u16 16),(R u111 (R u107 Z2203 107) 111),Z3801,(R Z694 u16 16)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2642 u119 119) u123 123),Z3955,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z4078,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z440 65),Z1905,Z3591,(R u65 Z440 65)⟩,⟨Z820,(R Z2275 u112 112),Z3854,Z820⟩,⟨Z1260,(R (R Z2722 u55 55) u61 61),Z4015,Z1260⟩,⟨(R u86 Z1535 86),(R u63 (R u59 Z3036 59) 63),(R (R Z4124 u109 109) u112 112),(R u86 Z1535 86)⟩⟩,⟨⟨(R u107 Z554 107),(R u39 Z2013 39),Z3637,(R u107 Z554 107)⟩,⟨(R (R Z965 u81 81) u84 84),Z2345,(R Z3902 u8 8),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1362 u31 31),Z2787,Z4035,(R Z1362 u31 31)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3177,Z4143,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1746,Z3335,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u15 Z619 15),(R u34 Z2131 34),Z3756,(R u15 Z619 15)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u34 (R u18 Z2557 18) 34),Z3937,(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R u59 Z2915 59),Z4062,(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R Z400 u71 71),(R u98 Z1836 98),Z3467,(R Z400 u71 71)⟩,⟨Z713,(R (R u107 Z2220 107) u123 123),Z3809,Z713⟩,⟨(R u86 Z1211 86),Z2664,Z3959,(R u86 Z1211 86)⟩,⟨Z1503,Z2994,(R Z4086 u112 112),Z1503⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1918 34),Z3604,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2299 u47 47) u61 61),Z3873,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1280,(R (R Z2748 u119 119) u125 125),(R Z4020 u23 23),Z1280⟩,⟨Z1542,(R u59 Z3075 59),(R Z4129 u109 109),Z1542⟩⟩,⟨⟨Z568,Z2053,Z3644,Z568⟩,⟨(R u18 Z983 18),(R (R Z2376 u109 109) u112 112),(R Z3912 u8 8),(R u18 Z983 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u86 Z2794 86),(R Z4041 u112 112),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3202 u61 61),Z4151,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u107 Z1792 107),Z3359,(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u15 Z631 15),(R u98 Z2151 98),Z3762,(R u15 Z631 15)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u59 Z2596 59),(R Z3943 u23 23),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1447,Z2932,(R Z4069 u109 109),Z1447⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1841 98),Z3496,(R u1 Z411 1)⟩,⟨Z721,Z2240,Z3826,Z721⟩,⟨Z1218,Z2681,Z3985,Z1218⟩,⟨Z1512,(R (R Z3015 u90 90) u114 114),Z4094,Z1512⟩⟩,⟨⟨Z512,(R u98 Z1937 98),Z3616,Z512⟩,⟨(R u18 Z898 18),Z2330,Z3878,(R u18 Z898 18)⟩,⟨(R u18 Z1297 18),Z2755,(R Z4026 u23 23),(R u18 Z1297 18)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3111,(R Z4133 u112 112),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z2061 u103 103) u112 112),Z3684,(R Z586 u16 16)⟩,⟨(R u86 Z1051 86),Z2446,(R Z3916 u8 8),(R u86 Z1051 86)⟩,⟨Z1394,Z2859,Z4046,Z1394⟩,⟨(R u34 Z1720 34),(R (R Z3225 u125 125) u128 128),Z4156,(R u34 Z1720 34)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u34 Z1801 34),Z3439,(R u65 Z237 65)⟩,⟨Z652,(R u98 Z2163 98),Z3767,Z652⟩,⟨(R u86 Z1126 86),Z2624,Z3947,(R u86 Z1126 86)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2958,Z4074,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z424 1),(R u39 Z1866 39),Z3560,(R u1 Z424 1)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u107 Z2253 107),Z3831,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1228,(R (R Z2697 u84 84) u114 114),Z4007,Z1228⟩,⟨(R u86 Z1528 86),(R u63 (R u59 Z3023 59) 63),Z4098,(R u86 Z1528 86)⟩⟩,⟨⟨(R u107 Z542 107),(R u98 Z1949 98),Z3620,(R u107 Z542 107)⟩,⟨Z961,Z2335,(R Z3896 u8 8),Z961⟩,⟨Z1341,(R Z2778 u22 22),(R Z4031 u23 23),Z1341⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3118 u123 123) u128 128),(R Z4138 u112 112),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z597,Z2083,Z3704,Z597⟩,⟨(R u86 Z1058 86),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3924,(R u86 Z1058 86)⟩,⟨Z1404,Z2897,Z4050,Z1404⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3317,Z4160,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
