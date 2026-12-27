import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2524214 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416639155) (lf 68726792478797) (lf 141838208024582)) (node (lf 114359947870344) (lf 14228750536) (lf 3326211) (lf 114359947870344)) (node (lf 102814874558603) (lf 936862535504150670) (lf 3375457) (lf 102814874558603)) (node (lf 15637749897) (lf 139103053766869) (lf 128653464518686) (lf 15637749897))) (node (node (lf 11208417415) (lf 8120639541) (lf 134706483585203) (lf 11208417415)) (node (lf 99516339658901) (lf 15638012103) (lf 3490079) (lf 99516339658901)) (node (lf 121506572181645) (lf 16309199059) (lf 3342701) (lf 121506572181645)) (node (lf 352295) (lf 6375989279) (lf 1523770) (lf 352295))) (node (node (lf 13624254603) (lf 1414162721943142426) (lf 136905641320629) (lf 13624254603)) (node (lf 12282175639) (lf 120410282221707) (lf 3408183) (lf 12282175639)) (node (lf 10671546511) (lf 1098999269653364884) (lf 3416479) (lf 10671546511)) (node (lf 11289920815357093109778) (lf 1612345848116297798) (lf 138553901154406) (lf 11289920815357093109778))) (node (node (lf 2080497671) (lf 139100905971869) (lf 1711436585663037532) (lf 2080497671)) (node (lf 32437673631771) (lf 5436448781) (lf 3227973) (lf 32437673631771)) (node (lf 2392116) (lf 12765570287405265141786) (lf 136349643374616) (lf 2392116)) (node (lf 12416622771) (lf 136904835670185) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 9799024774) (lf 12416639127) (lf 139104127639725) (lf 9799024774)) (node (lf 3422740499) (lf 15503794375) (lf 3514795) (lf 3422740499)) (node (lf 120407194820747) (lf 1712209) (lf 3539297) (lf 120407194820747)) (node (lf 7181000715) (lf 139103053766813) (lf 102266795671606) (lf 7181000715))) (node (node (lf 11342651529) (lf 136901614297241) (lf 134156727763122) (lf 11342651529)) (node (lf 1237015) (lf 1663051) (lf 3260709) (lf 1237015)) (node (lf 8117414157133615939732) (lf 16309182611) (lf 3424627) (lf 8117414157133615939732)) (node (lf 166029074677774) (lf 1585318752055590944) (lf 126457662455886) (lf 166029074677774))) (node (node (lf 11476885643) (lf 4094124061) (lf 1135043461982617780) (lf 11476885643)) (node (lf 12282224791) (lf 129206509461643) (lf 3522871) (lf 12282224791)) (node (lf 2214846493) (lf 1720470) (lf 3441023) (lf 2214846493)) (node (lf 133602945163411) (lf 128108608643271) (lf 1982578) (lf 133602945163411))) (node (node (lf 13892706443) (lf 1532063) (lf 139104664527069) (lf 13892706443)) (node (lf 50029859659795) (lf 15906480331) (lf 3293515) (lf 50029859659795)) (node (lf 12081004712) (lf 120960977617098) (lf 102265050841116) (lf 12081004712)) (node (lf 12416622741) (lf 59930565173323) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 4764852231) (lf 12282290327) (lf 1990771) (lf 4764852231)) (node (lf 5570453523) (lf 15503777927) (lf 3162395) (lf 5570453523)) (node (lf 1286173) (lf 14027448525) (lf 3457383) (lf 1286173)) (node (lf 129204227498123) (lf 995415378645057692) (lf 128655075131446) (lf 129204227498123))) (node (node (lf 1812062219) (lf 1116994424628740264) (lf 66528306159701) (lf 1812062219)) (node (lf 30238650327059) (lf 50033081278475) (lf 3309867) (lf 30238650327059)) (node (lf 17044242358287) (lf 7852433491) (lf 3252619) (lf 17044242358287)) (node (lf 63225878454323) (lf 194620672491619) (lf 136353267253326) (lf 63225878454323))) (node (node (lf 10537246859) (lf 8389107765) (lf 1693419988130267192) (lf 10537246859)) (node (lf 101715631349911) (lf 1053955576194228362) (lf 3277117) (lf 101715631349911)) (node (lf 2214830105) (lf 5973385241) (lf 85772107743256) (lf 2214830105)) (node (lf 1089971177462849682) (lf 127558852591782) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 113810124955783) (lf 4094107681) (lf 139104060407996) (lf 113810124955783)) (node (lf 85231410240267290920763402) (lf 14027432077) (lf 3490127) (lf 85231410240267290920763402)) (node (lf 1324114369164140550) (lf 1810525) (lf 1277980) (lf 1324114369164140550)) (node (lf 16443154581) (lf 1630361895557480490) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 10134560903) (lf 3825655833) (lf 1666395641519685682) (lf 10134560903)) (node (lf 14161240211) (lf 7047028807) (lf 3359007) (lf 14161240211)) (node (lf 86322065875085) (lf 63227623530515) (lf 3457387) (lf 86322065875085)) (node (lf 12684992683) (lf 778319) (lf 113262180548666) (lf 12684992683))) (node (node (lf 5033385995) (lf 32439015923739) (lf 13724918087124272185396) (lf 5033385995)) (node (lf 10268893331) (lf 120410416455883) (lf 3277107) (lf 10268893331)) (node (lf 10551960965571011592206) (lf 16443416787) (lf 3187075) (lf 10551960965571011592206)) (node (lf 63225610002451) (lf 16242229475) (lf 136354072559706) (lf 63225610002451))) (node (node (lf 1171471) (lf 139100906021045) (lf 16712106168) (lf 1171471)) (node (lf 828746454143238280) (lf 6241755211) (lf 3506497) (lf 828746454143238280)) (node (lf 10805829789) (lf 1794139) (lf 113259898847256) (lf 10805829789)) (node (lf 7852171315) (lf 197919140266056) (lf 7852171315) (lf 7852171315))) (node (node (lf 87970460827784) (lf 178126521466952) (lf 3195139) (lf 87970460827784)) (node (lf 87421711769739) (lf 12322848423588720623686) (lf 3359067) (lf 87421711769739)) (node (lf 12416524455) (lf 6241869853) (lf 102265185058846) (lf 12416524455)) (node (lf 1396146674501828646) (lf 129758144512170) (lf 1396146674501828646) (lf 1396146674501828646))))) (node (node (node (node (lf 1138823) (lf 101717107957927) (lf 200118431989836) (lf 1138823)) (node (lf 114359947853960) (lf 1630279) (lf 3350935) (lf 114359947853960)) (node (lf 120407060603019) (lf 114363102478478) (lf 3440993) (lf 120407060603019)) (node (lf 1400875) (lf 121510733455517) (lf 1294366) (lf 1400875))) (node (node (lf 13355901063) (lf 8120639513) (lf 133605898215603) (lf 13355901063)) (node (lf 117108525703317) (lf 15638077641) (lf 3522847) (lf 117108525703317)) (node (lf 121508719730829) (lf 14295916691) (lf 3285391) (lf 121508719730829)) (node (lf 352271) (lf 6241853521) (lf 136351925076026) (lf 352271))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 139104664576213) (lf 10403045515)) (node (lf 10671546515) (lf 129206375243915) (lf 3424567) (lf 10671546515)) (node (lf 720663361889681550) (lf 14161600663) (lf 3359103) (lf 720663361889681550)) (node (lf 133602945179827) (lf 1612345848116297766) (lf 1917034) (lf 133602945179827))) (node (node (lf 5301723143) (lf 139100905906333) (lf 1711436585663037500) (lf 5301723143)) (node (lf 50029859676187) (lf 7315496973) (lf 3293509) (lf 50029859676187)) (node (lf 1417385) (lf 121510733439131) (lf 138548666662936) (lf 1417385)) (node (lf 12685058227) (lf 128108541313192) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 1105927) (lf 101717107859607) (lf 130307900154029) (lf 1105927)) (node (lf 5570224147) (lf 13490512007) (lf 3547567) (lf 5570224147)) (node (lf 120409073868947) (lf 5436465229) (lf 3309923) (lf 120409073868947)) (node (lf 1342130966965346314) (lf 139103053717661) (lf 113261912113206) (lf 1342130966965346314))) (node (node (lf 13490135177) (lf 136901614280857) (lf 133605831098546) (lf 13490135177)) (node (lf 17044108140563) (lf 50033081294923) (lf 3309861) (lf 17044108140563)) (node (lf 8117414157133615939724) (lf 133605361344659) (lf 3277173) (lf 8117414157133615939724)) (node (lf 1466419) (lf 1585318751787155488) (lf 128656685744206) (lf 1466419))) (node (node (lf 13624369291) (lf 8389107771) (lf 2039929) (lf 13624369291)) (node (lf 12282159239) (lf 129207314768011) (lf 3359035) (lf 12282159239)) (node (lf 2214846489) (lf 1622166) (lf 3473791) (lf 2214846489)) (node (lf 133603213598867) (lf 128108608413863) (lf 2031736) (lf 133603213598867))) (node (node (lf 10671480967) (lf 1499295) (lf 139104597410012) (lf 10671480967)) (node (lf 32437673615371) (lf 13758980237) (lf 3342667) (lf 32437673615371)) (node (lf 1368103) (lf 120960977617050) (lf 113260167282716) (lf 1368103)) (node (lf 16443187381) (lf 1630362445917470794) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 64329148424243) (lf 2617434119)) (node (lf 10403111059) (lf 1035941177416278150) (lf 3244315) (lf 10403111059)) (node (lf 85837127663781805736280084) (lf 14027448521) (lf 3539303) (lf 85837127663781805736280084)) (node (lf 129205167022219) (lf 1135028616763703452) (lf 1490998) (lf 129205167022219))) (node (node (lf 2885804043) (lf 1531963) (lf 66528306159669) (lf 2885804043)) (node (lf 30238650327047) (lf 58829174300683) (lf 3457327) (lf 30238650327047)) (node (lf 10551960966121102983190) (lf 7852466261) (lf 3375481) (lf 10551960966121102983190)) (node (lf 63225475784723) (lf 194621209395299) (lf 138552290541646) (lf 63225475784723))) (node (node (lf 13758472331) (lf 8389107741) (lf 1693419988130136120) (lf 13758472331)) (node (lf 101715094462601) (lf 1053962173263995018) (lf 3350935) (lf 101715094462601)) (node (lf 270365) (lf 8120901705) (lf 86871619387416) (lf 270365)) (node (lf 1089973376486105234) (lf 127008761233574) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 9597722761) (lf 499745) (lf 3129438) (lf 9597722761)) (node (lf 85232590831888008332066826) (lf 15906611405) (lf 3539279) (lf 85232590831888008332066826)) (node (lf 127005875314855) (lf 6241869909) (lf 136349911810076) (lf 127005875314855)) (node (lf 1499191) (lf 130307900334283) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13355786375) (lf 8120639543) (lf 1666395090623021106) (lf 13355786375)) (node (lf 14161436819) (lf 5973352521) (lf 3408159) (lf 14161436819)) (node (lf 103914386186389) (lf 63228026183699) (lf 3178861) (lf 103914386186389)) (node (lf 15906218155) (lf 778271) (lf 119859250413626) (lf 15906218155))) (node (node (lf 9597722763) (lf 1414163272303001642) (lf 13724936103172250435636) (lf 9597722763)) (node (lf 87421443301511) (lf 129206509478091) (lf 3309875) (lf 87421443301511)) (node (lf 10805829787) (lf 14295916693) (lf 3219847) (lf 10805829787)) (node (lf 63225878437907) (lf 16242262243) (lf 138553095848026) (lf 63225878437907))) (node (node (lf 2080497675) (lf 103916399599773) (lf 136905574121656) (lf 2080497675)) (node (lf 828750302635278472) (lf 7315497035) (lf 3522881) (lf 828750302635278472)) (node (lf 10805829785) (lf 12765570287955625001034) (lf 119856968712216) (lf 10805829785)) (node (lf 3825639445) (lf 197920146923592) (lf 3825639445) (lf 3825639445))) (node (node (lf 936836692953890952) (lf 1679561) (lf 3227907) (lf 936836692953890952)) (node (lf 120407194837147) (lf 12322848423588720623630) (lf 3391835) (lf 120407194837147)) (node (lf 15637749927) (lf 8389369941) (lf 113260301500446) (lf 15637749927)) (node (lf 1396146674501828630) (lf 129758144315562) (lf 1396146674501828630) (lf 1396146674501828630))))) (node (node (node (node (lf 1204359) (lf 101717107957911) (lf 200119438647372) (lf 1204359)) (node (lf 1204243) (lf 1468216364308684806) (lf 3449251) (lf 1204243)) (node (lf 120409073885339) (lf 114363102445710) (lf 3490145) (lf 120409073885339)) (node (lf 3959775243) (lf 139103053766861) (lf 136350046027806) (lf 3959775243))) (node (node (lf 13356032135) (lf 136901614297269) (lf 134156727894226) (lf 13356032135)) (node (lf 954862087250813074) (lf 14027399305) (lf 3178789) (lf 954862087250813074)) (node (lf 6936696433977169445004) (lf 16309248211) (lf 3482023) (lf 6936696433977169445004)) (node (lf 319503) (lf 1585318752055656528) (lf 138550948364346) (lf 319503))) (node (node (lf 11476787339) (lf 1548349) (lf 139104933028053) (lf 11476787339)) (node (lf 12282159251) (lf 129207314800843) (lf 3473719) (lf 12282159251)) (node (lf 1318945) (lf 1720518) (lf 3383707) (lf 1318945)) (node (lf 133603213615283) (lf 1612345848116068390) (lf 136355146301546) (lf 133603213615283))) (node (node (lf 5301854223) (lf 851282596235411612) (lf 1711436585662906428) (lf 5301854223)) (node (lf 50031738724379) (lf 14027432139) (lf 3342661) (lf 50031738724379)) (node (lf 1482921) (lf 121510733373595) (lf 86871887822876) (lf 1482921)) (node (lf 16443154611) (lf 136355079848104) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1543626759) (lf 12282388631) (lf 130307833036972) (lf 1543626759)) (node (lf 3422773267) (lf 15503843527) (lf 3383707) (lf 3422773267)) (node (lf 120409073868939) (lf 5436465225) (lf 3342691) (lf 120409073868939)) (node (lf 102815948431499) (lf 139103053652125) (lf 119858981978166) (lf 102815948431499))) (node (node (lf 900812294652502150) (lf 136901614182553) (lf 2007157) (lf 900812294652502150)) (node (lf 17044108140551) (lf 58829979623499) (lf 3326245) (lf 17044108140551)) (node (lf 8117414155484147122316) (lf 1089990970819895442) (lf 3309941) (lf 8117414155484147122316)) (node (lf 32439284441139) (lf 1859683) (lf 1687630) (lf 32439284441139))) (node (node (lf 13624500363) (lf 68723570860061) (lf 66528305946681) (lf 13624500363)) (node (lf 6715326495144419672198) (lf 1053962173398221003) (lf 3391803) (lf 6715326495144419672198)) (node (lf 2214846489) (lf 14094483606) (lf 3506559) (lf 2214846489)) (node (lf 837769598330101906) (lf 127558852821190) (lf 2064508) (lf 837769598330101906))) (node (node (lf 13892837519) (lf 12483739806) (lf 139104597409980) (lf 13892837519)) (node (lf 50029859659787) (lf 14832771277) (lf 3359055) (lf 50029859659787)) (node (lf 3691307015) (lf 120960977551514) (lf 119857237147676) (lf 3691307015)) (node (lf 12685058197) (lf 1630362445917470762) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 4764917767) (lf 1515577) (lf 1666395641519816786) (lf 4764917767)) (node (lf 12013723795) (lf 1646665) (lf 3375389) (lf 12013723795)) (node (lf 85837127663781805736280076) (lf 114912791199944) (lf 3342697) (lf 85837127663781805736280076)) (node (lf 102266125508746) (lf 1135028616763637916) (lf 136351656640566) (lf 102266125508746))) (node (node (lf 5033287691) (lf 33539064487979) (lf 68727329415221) (lf 5033287691)) (node (lf 10256632912558071889926) (lf 12175328513094859710474) (lf 3522863) (lf 10256632912558071889926)) (node (lf 10551960966121102983182) (lf 5973385237) (lf 3424633) (lf 10551960966121102983182)) (node (lf 32439284424723) (lf 133606435250403) (lf 126458467762266) (lf 32439284424723))) (node (node (lf 11611119757) (lf 11658900734477227950108) (lf 1693419987324829752) (lf 11611119757)) (node (lf 720660063086346376) (lf 1679437) (lf 3375425) (lf 720660063086346376)) (node (lf 270361) (lf 5973286937) (lf 100065759117336) (lf 270361)) (node (lf 3825639475) (lf 1908841) (lf 3825639475) (lf 3825639475))) (node (node (lf 14026924173) (lf 466977) (lf 3162371) (lf 14026924173)) (node (lf 85232590957988797898440714) (lf 14832738445) (lf 3260753) (lf 85232590957988797898440714)) (node (lf 127005875298439) (lf 6241869901) (lf 138548935098396) (lf 127005875298439)) (node (lf 31339772796967) (lf 130307900334251) (lf 31339772796967) (lf 31339772796967)))) (node (node (node (lf 10134610055) (lf 66524279136281) (lf 134706483716307) (lf 10134610055)) (node (lf 7748434236364146507923) (lf 7047159881) (lf 3440927) (lf 7748434236364146507923)) (node (lf 121506572230797) (lf 1522279351851835410) (lf 3244397) (lf 121506572230797)) (node (lf 15906349229) (lf 6376087631) (lf 126456320278586) (lf 15906349229))) (node (node (lf 10403029131) (lf 1414163272303001626) (lf 139104933028083) (lf 10403029131)) (node (lf 10671562903) (lf 113813212455051) (lf 3326259) (lf 10671562903)) (node (lf 10805829783) (lf 16443482325) (lf 3375485) (lf 10805829783)) (node (lf 11289668611578937106450) (lf 1892455) (lf 128658296356966) (lf 11289668611578937106450))) (node (node (lf 43432789794827) (lf 139100906021037) (lf 16712007864) (lf 43432789794827)) (node (lf 828750302635262088) (lf 6241787981) (lf 3547567) (lf 828750302635262088)) (node (lf 10805813401) (lf 12765570287955625000986) (lf 128653061865496) (lf 10805813401)) (node (lf 7852204085) (lf 136904835915977) (lf 7852204085) (lf 7852204085))) (node (node (lf 114358739894408) (lf 1745097) (lf 3285391) (lf 114358739894408)) (node (lf 102814874558611) (lf 12322848423038629232654) (lf 3490139) (lf 102814874558611)) (node (lf 12416524425) (lf 8389369933) (lf 119857371365406) (lf 12416524425)) (node (lf 1396146674501730326) (lf 129207784521898) (lf 1396146674501730326) (lf 1396146674501730326))))) (node (node (node (node (lf 1204363) (lf 12416639143) (lf 139104127639757) (lf 1204363)) (node (lf 1812127763) (lf 13893181639) (lf 3482023) (lf 1812127763)) (node (lf 120407194820755) (lf 113813011087502) (lf 3514795) (lf 120407194820755)) (node (lf 7181131819) (lf 121510733389981) (lf 138549069316126) (lf 7181131819))) (node (node (lf 10268778631) (lf 136901614297257) (lf 134156727894194) (lf 10268778631)) (node (lf 954862087519248530) (lf 15638012041) (lf 3227941) (lf 954862087519248530)) (node (lf 8117288054694580748428) (lf 14698569875) (lf 3391859) (lf 8117288054694580748428)) (node (lf 2886000655) (lf 1585318752055656480) (lf 119860592590926) (lf 2886000655))) (node (node (lf 13624270987) (lf 4094124085) (lf 139104933028021) (lf 13624270987)) (node (lf 10671546503) (lf 120410416439435) (lf 3506487) (lf 10671546503)) (node (lf 18144022470681) (lf 14094483606) (lf 3408255) (lf 18144022470681)) (node (lf 133602810945683) (lf 1612345298024710182) (lf 138554169589866) (lf 133602810945683))) (node (node (lf 10671480971) (lf 1532087) (lf 1711436585126035516) (lf 10671480971)) (node (lf 32437673615379) (lf 14832738507) (lf 3211591) (lf 32437673615379)) (node (lf 1482925) (lf 120410684874907) (lf 100066027552796) (lf 1482925)) (node (lf 12685090997) (lf 1925227) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 2617368583) (lf 100617327796375) (lf 138554371571884) (lf 2617368583)) (node (lf 5570256915) (lf 13893165191) (lf 3211543) (lf 5570256915)) (node (lf 6862900449933387776138) (lf 1513254010252525640) (lf 3424615) (lf 6862900449933387776138)) (node (lf 129205167038635) (lf 1135028616763703500) (lf 126456051843126) (lf 129205167038635))) (node (node (lf 1138699) (lf 833265998702641304) (lf 68727597867123) (lf 1138699)) (node (lf 30238650343447) (lf 58829979639883) (lf 3211559) (lf 30238650343447)) (node (lf 1302559) (lf 1744981) (lf 3342709) (lf 1302559)) (node (lf 63225610018867) (lf 63229100089443) (lf 133054732320846) (lf 63225610018867))) (node (node (lf 7453250302387237781643) (lf 4094074909) (lf 1693419988130267224) (lf 7453250302387237781643)) (node (lf 101715094462613) (lf 981897982156300426) (lf 3522875) (lf 101715094462613)) (node (lf 270367) (lf 8120901717) (lf 3539327) (lf 270367)) (node (lf 1089973376620331187) (lf 127558852821158) (lf 138555109113976) (lf 1089973376620331187))) (node (node (lf 113810124955787) (lf 499769) (lf 139104597278908) (lf 113810124955787)) (node (lf 50031738740763) (lf 15906513101) (lf 3457359) (lf 50031738740763)) (node (lf 6912663591) (lf 120410617757850) (lf 128653330300956) (lf 6912663591)) (node (lf 16443220149) (lf 1630362445917274154) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 9597689991) (lf 3825655861) (lf 1666395641519816754) (lf 9597689991)) (node (lf 14161207443) (lf 5973286983) (lf 3391773) (lf 14161207443)) (node (lf 121506840682651) (lf 1728595) (lf 3391851) (lf 121506840682651)) (node (lf 128654404575370) (lf 778331) (lf 138550679928886) (lf 128654404575370))) (node (node (lf 2885902347) (lf 33539064487963) (lf 68727597867061) (lf 2885902347)) (node (lf 87421443301523) (lf 12175328519691929477130) (lf 3162419) (lf 87421443301523)) (node (lf 10551960966121102950414) (lf 14832804051) (lf 3449251) (lf 10551960966121102950414)) (node (lf 63225878470707) (lf 15705358563) (lf 1785946) (lf 63225878470707))) (node (node (lf 13758603405) (lf 103916399665309) (lf 16712106216) (lf 13758603405)) (node (lf 828750302635278484) (lf 5436448843) (lf 3440961) (lf 828750302635278484)) (node (lf 88521357631641) (lf 8120901657) (lf 102264782405656) (lf 88521357631641)) (node (lf 4094074931) (lf 66527500755017) (lf 4094074931) (lf 4094074931))) (node (node (lf 10805698697) (lf 175925887434784) (lf 3187075) (lf 10805698697)) (node (lf 87421711769747) (lf 43435743043599) (lf 3162451) (lf 87421711769747)) (node (lf 100066833784966) (lf 8389369947) (lf 100066161770526) (lf 100066833784966)) (node (lf 31339772796951) (lf 129758144512202) (lf 31339772796951) (lf 31339772796951)))) (node (node (node (lf 13355835527) (lf 3825639449) (lf 134706483716275) (lf 13355835527)) (node (lf 86321931657363) (lf 14027399367) (lf 3473695) (lf 86321931657363)) (node (lf 121508719763613) (lf 14698586323) (lf 3309933) (lf 121508719763613)) (node (lf 15906218125) (lf 6376087583) (lf 128655343566906) (lf 15906218125))) (node (node (lf 11476770955) (lf 1414163272302936090) (lf 136905641320661) (lf 11476770955)) (node (lf 10268893319) (lf 129207314784459) (lf 3359031) (lf 10268893319)) (node (lf 10805829775) (lf 14832803989) (lf 3391869) (lf 10805829775)) (node (lf 11289920813158069854226) (lf 56631493189671) (lf 1884262) (lf 11289920813158069854226))) (node (node (lf 5301723147) (lf 139100906021021) (lf 2072701) (lf 5301723147)) (node (lf 1269787) (lf 7315529805) (lf 3178821) (lf 1269787)) (node (lf 88521290514584) (lf 12765570287955624935450) (lf 1245208) (lf 88521290514584)) (node (lf 7852236853) (lf 136904835915945) (lf 7852236853) (lf 7852236853))) (node (node (lf 114359947870348) (lf 1745101) (lf 3293443) (lf 114359947870348)) (node (lf 120407060603027) (lf 114363102478534) (lf 3318163) (lf 120407060603027)) (node (lf 15637881001) (lf 8389369885) (lf 126454441230366) (lf 15637881001)) (node (lf 1396146124410372118) (lf 1941613) (lf 1396146124410372118) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a2e8c3250689 0x12622e9c307053e 0xd5c2af45d58a8a 0x3bc09945d78b96) (w 0x176e18883028bb3 0x14d226dc48b09b5 0xf322eec4d70a6e 0x14dc28145df876a)) (q (w 0xe6c1d545358a6a 0x150c23945e1829e 0x15142a145e3891a 0x11cc2f2c5010a87) (w 0x132a2f4c3ab0bcf 0x13fc25544cb8a8a 0x9e42f5c16109c6 0x17be24385108bdb))) (q (q (w 0x150c29945f1878e 0xda22f9c4730a87 0x7418245f5864a 0xc4418982808bef) (w 0x17ee24584a28bf3 0x15c22fec41d07ed 0x11ca2ffc5b706f2 0x122c2a7454d8a9a)) (q (w 0x127a251c4a308e6 0x15c2300c4b30a4a 0x2fc1a546038492 0x181e07781348c0b) (w 0x72c0044609829e 0x129429c84b68c17 0x7e225bc161037e 0xa7c1a5460d8436)))) (q (q (q (w 0x18460f081cc8c1f 0x10a2309c4cb09a9 0x2f406a4615887a 0x1236246853c8c2f) (w 0x13ba282c5070a09 0x18662a584ef8a4a 0x130a278c50709e1 0x123424c4485890a)) (q (w 0x14042a284f8891b 0x130e2a084cc8933 0x133607b80f90011 0x12ca27cc54908e5) (w 0x151425f4549890e 0x8f230dc4d5097f 0x1224263461d8356 0x1272263c4a103fa))) (q (q (w 0x14942a5449d890a 0x12d2259c4730966 0xe1414044b58916 0x18862a0853e8c3f) (w 0x12e2244c4890941 0x11f625481c108fa 0x12b2250c4df04f1 0x17aa241c1610906)) (q (w 0x11620edc27903b6 0xc9c1a444ad887a 0x188e21e84268bd7 0x13b6280854509d9) (w 0xc1227dc54109f5 0x10f422b4545850e 0x127e277849e8c4b 0x15d2313c2c706d1))))) (q (q (q (q (w 0x1602314c24b0492 0x128c09b462b875e 0x6640ce83fa8c5b 0x18c6177840e8c5f) (w 0x18ce1268187047d 0x1302294c5370a51 0x8f2260c5270a82 0x11d231ac2770c26)) (q (w 0x58400084a50a72 0x149a31cc1890c6f 0x61c0d445278a82 0x11dc23a80008c77) (w 0x11de011830488eb 0x158610c821b0ac1 0x162a2d7c3990b5d 0xe642d3463d8732))) (q (q (w 0xa0c1a3463f872e 0x122e24584ce8c83 0x1312267c16f078d 0x12c1fe4487890e) (w 0x11c1fe44c58092 0x92431a4047808a 0xe0430f4635836e 0x7ea321c3690c3f)) (q (w 0xd1a30dc2770c36 0x149428c43478172 0x121e24385108a33 0x8f2288c3c703f2) (w 0x150428b4525836e 0x9141ff84708a2f 0x191e245823a8c8b 0x13da324c3990b51)))) (q (q (q (w 0x137e26f84f78a72 0xd2a325c2c506dd 0xc941b7464d850e 0x143e29b850e8c9f) (w 0xc0a29bc28d060d 0xb9c1b546518086 0x1956147834c8ca7 0xd2232bc3370501)) (q (w 0xcdc1a446598132 0xa1c1b682ed0502 0x19760f0822e8cb7 0x115c22c817f07c5) (w 0xfbe28c83ee8cbf 0x19860d681b50c6d 0xe520f7c1ef0891 0xc1a1c9c39304fe))) (q (q (w 0xc941a443958096 0xe1415f836c8cc7 0x199e19e84248ccb 0x115a334c2c505fd) (w 0x5fc22c43e187c2 0x11f40b0417f88ae 0xbb417a807c88fb 0x194e329836e8cd7)) (q (w 0x150e239854308a5 0x179c1d3466d885e 0x19c627d85468cdf 0xddc339c47306b6) (w 0xa7c1e84675872e 0x12c16846778546 0x9da33cc36b06d2 0x38c1af467b84a6)))))) (q (q (q (q (q (w 0x384099467d855e 0x1fc00b802c8cff 0xa341a640178106 0x194602586508d03) (w 0xad424084d309d5 0x101c1fb42b58002 0xc12341c2bb09d7 0xc341d5468580da)) (q (w 0x1a261ab83a68d0f 0x11ca345c4a30bb1 0xdfc337468d8a8e 0x1a461bb866e8d1f) (w 0x11cc29f85410a8d 0x9e22a3c4610a7f 0x128c09944e589ca 0x13f4283854c8947))) (q (q (w 0x152e2a584728d27 0x90434ac48b0a9d 0xa4c1a2469788e6 0x132626e84c88d33) (w 0x137623981fb0a9e 0x1a6e1a280230691 0xbfa34ec1550cdd 0xc1a34fc303003e)) (q (w 0x13240ff46a1803a 0x1a6634d86988d47 0x1172113c22708b9 0x1a961ef83cf02f2) (w 0xf3a100c201084d 0x109a353c3df02e6 0x9e2354c4410386 0x10f423544e189c2)))) (q (q (q (w 0x90607782408d57 0x9e2356c0ef06bd 0xe7c23944e389c6 0x10ac0f284488d5f) (w 0x17cc22a46b1884a 0x9e626f827888ab 0x11ca26fc50709f9 0x13416744fd8d2a)) (q (w 0x8f2283c3f907ee 0x17941d444fd89fa 0xd722f2c3770d5e 0xd122f9c4730ce2) (w 0x18642394671851a 0x17661cf85d88c33 0x1a42304c39b0c11 0xe6c2f24691872e))) (q (q (w 0x11fe23f80008bcb 0x2240c4810001 0x11ec000447988f2 0x11ee25281608003) (w 0x582252c4a702c1 0x12ac0b044a78952 0x11ce2a7847282c3 0x124224bc541092d)) (q (w 0x14ec23c44918a72 0x6298800088f3 0x1382252c5310949 0x148c27a44a98a62) (w 0x129e29184a68957 0x11fa270c4ff09d1 0x13fc271447f89fe 0x12f626984bc89c7))))) (q (q (q (q (w 0x1842240c4d30901 0x2541a44205840a 0x13a6124827689a7 0x135227ac3d70bd9) (w 0x11fc25d44ff8bc6 0x14c619b86668a47 0x14e621383390855 0x14ee237819d0819)) (q (w 0xd322a0c3170851 0x14fc232454f8522 0x13fe27f82768ccf 0x103a209c41308c9) (w 0xfdc1fe86958336 0x100c271851e8d5f 0x14ee29d846a8a3f 0x111423546b3888a))) (q (q (w 0x1ade16286ae8d6b 0x116235cc3170691 0xc5c1a246bb885a 0x9e613c831c8d7b) (w 0x19ca35fc2af06b5 0x2f41a44673855e 0xe2c1c682808d83 0x148624185208d87)) (q (w 0xcb2362c15504ed 0x1b1e1a58345012e 0x147420146c98512 0x1b2613e86c88807) (w 0xd2a365c2890799 0x2f41a546cd8512 0x1b4619083488d9f 0x1b4e148817507a5)))) (q (q (q (w 0x1ac236ac2910c09 0xed41fb46d7876a 0x110c19084248db3 0x1b7614483d08db7) (w 0x153a175c2eb00f5 0x120c28a454f8196 0x1b8614483448dbf 0x193a371c1990329)) (q (w 0xb2c1b646e58206 0xf3a374c10d0dcf 0x141a375c3d30542 0x1bb61da86d905ce) (w 0x7ea377c2910695 0x113423246f18356 0x1bd618b84188de7 0xa0237bc2a906d9))) (q (q (w 0x1a5237cc3870706 0x1a561fb83fd05e6 0xd2a37dc0c70ddd 0x179c1d446fd818e) (w 0xf3401281768bcf 0x11741038025879e 0x1b2a37fc3cf0d4a 0x32c37746cb87ba)) (q (w 0x102431784708e03 0x1c1612582768e07 0x13aa07fc0ff06d5 0x14a420a44eb857e) (w 0xf541e2470789f2 0x89e1ef822687ab 0xa02384c0af0265 0x714214470b85da))))))) (q (q (q (q (q (q (w 0x97c1c8470d8882 0x1c3e21e86ab08da 0xd2a388c19b0329 0x197a2fbc28f0bee) (w 0xc1a389c27d088a 0x1acc140471580d2 0x187c35a82808d67 0x1c5e37c836c8d6b)) (q (w 0x10d621a81af082d 0x1c6613e82870d8d 0xff4022c0450605 0x10bc232471b8592) (w 0x14d629a83a68e3b 0x12da38fc27d0721 0x14b421c41d583aa 0x1ae41ae443989c6))) (q (q (w 0x14b61998438896f 0xb24181472183be 0xc8421f84248e47 0x119c39084608e4b) (w 0x176e15d85da8e43 0x195a393c3290691 0x5d41e8465785ce 0x3fe19580fe82eb)) (q (w 0x8b61ef822d08b9 0x50a394c2ef0501 0xca41a2472b81ee 0x2e406a472d850e) (w 0x1c6620887188e5f 0xc94398c2870689 0x1cd622384588e67 0x8fa39bc3370d31)))) (q (q (q (w 0x3941ae47398916 0x1cf604b80088e77 0xa3c1a5473f8042 0xb8419a81da8e83) (w 0x1652089c1150226 0x2f42aa41db8446 0x119a170c59506ae 0xd9c1834335849a)) (q (w 0x1202147c655051e 0x9da32ac0e701d6 0x11923a1c22104a2 0x776128827703ba) (w 0x1d1607480ed08fd 0x1d1e123821f04ed 0x1d261b6809906d1 0xb3a3a5c2e505a5))) (q (q (w 0x5a3a6c3f905d2 0x1d3e0418181054e 0x109a3a8c0690011 0xdaa3a9c1c50882) (w 0x13040fe47558c3e 0x11742168215082a 0x121c1e3441588ae 0x13061cd8582890f)) (q (w 0x92430dc2190c35 0x1d6604a80088eaf 0xdbc1b683370e15 0x1d6e0f281cc8e17) (w 0xc123aec42b084a 0xc94215474b8e96 0x10940f2842a8ebf 0x7342154761864a))))) (q (q (q (q (w 0x223b0c3250ec2 0x18fc2608109020e 0x1d9606180088ec7 0x5ec0bb4767818e) (w 0xd2a1e6c3cd07a6 0x5542ad4769851a 0x1db61cb85b68ed7 0x11fa3b7c2890799)) (q (w 0x8fc3b8c161030a 0x144c0da81ad0916 0x14460b783c70a22 0xfda207c2f3081d) (w 0xd2a289c3fd0e22 0x19c0044711803e 0x13043b683270ee7 0x13040a083490e22))) (q (q (w 0x1dd614683d28e23 0xa0c14885110c91 0xc943b0834d075a 0x18f400586350b5e) (w 0x6c06d434d8492 0x85410c85590696 0x16642b58153069a 0xe64004828f0c7a)) (q (w 0x3ec06f826904d6 0x1c443b681430212 0xa7c385428f8982 0x4241a6c3070606) (w 0x14460638009058e 0x1442d983890255 0x186c2b582450496 0xa24140461b8eae)))) (q (q (q (w 0xb2c1db833d0c6b 0x10a41b58653068a 0x16bc192864f0ec2 0x55430d81ab036e) (w 0x18f42ac82690b32 0x31c28880090ec6 0xa3c05480c9017a 0x1c441cc876d0982)) (q (w 0x41c0618142851f 0x1db42608711051e 0xa3e14683cc820f 0x11bc23682f30721) (w 0x41c09d84c08a23 0x186e1ff83fa8277 0x1926083813d0981 0x196e181865b060d))) (q (q (w 0x1062385c13d020d 0x6dc0fc47118a4e 0xc7c32682808eaf 0xae432d464d8692) (w 0x4ec3b686490c9a 0xae6150834a8277 0x7e40d0c1a10475 0x9dc26a84bf0996)) (q (w 0x15642b582190492 0x6dc0a2815b02b2 0x18f413483990b32 0xd2419285af04d6) (w 0x4ec31f84c1020e 0x106a09dc4c10e16 0x4fc09d44bf8a4e 0x11b2083c1070982)))))) (q (q (q (q (q (w 0x7840b4840904ba 0x26c22c817f0c22 0x4ee21e8427084a 0x4fe1fc82e907f9) (w 0x15c2260c0650c59 0x132e2d0858301c2 0x63c09f87250501 0x11640f081690c22)) (q (w 0x109c212809b02fe 0x18f606880828b5f 0xa8c15382b9045e 0x63c1fc819f0b5e) (w 0x11640f081690c22 0x109404d845702fe 0x191c23945af884e 0xcb2323c24b0c7f))) (q (q (w 0x114a1b1c363066e 0x80c11844538a6a 0xf4a0bcc17903c2 0xed41e741e1876a) (w 0xdc4193836a8407 0xddc1bc85748463 0x16e41ab855a8a6b 0x19261bc85688aeb)) (q (w 0xb461b7865305a1 0x14d42b6837f0b75 0x193621e846c8a6b 0x103232dc3af0b1d) (w 0x10b42a0440d85e6 0x11b4206846e8a83 0xd2434d80cc881b 0xbbc151831488db)))) (q (q (q (w 0xb2c081836c8547 0x43e025810e8e17 0x1a72392c2d70bd9 0xabc1af4763820e) (w 0x416082836a8edb 0x8061da82010b5d 0x15f23bbc18707d9 0x26c269477986ee)) (q (w 0x1dee194800889a7 0xc0a3bec3290855 0x17c42a5477f858a 0x26c0e945f1875e) (w 0x1a620e9c1e50842 0x1d6a0f2c3450542 0xd242128095041a 0x1c22106c5390642))) (q (q (w 0xa8422e4147828e 0x28406e4421868a 0x2dc05d80088143 0x37604c83628177) (w 0x19f21b1c39f0d59 0xe7c303467d873a 0x181e1ce8672873f 0xd96025836505a5)) (q (w 0x112629c8449084d 0xd32339c3af0785 0xb9416746ad858a 0xf3c37583e48e13) (w 0xfdc0268194879f 0xa9c016475b87f2 0x173421785c8854f 0x134625384d08f03))))) (q (q (q (q (w 0x12023c1c3250d35 0x14fc38e4785815a 0xd742a084648a7f 0x178c26f853d0a83) (w 0x8bc22c47878a9a 0x1e2e070856c8f13 0x1e2a3c6c135073e 0x61c2c8478b81de)) (q (w 0x3bc2b2478f8b12 0x38c2b4479181ca 0x1e5615085d08f27 0x25400482c703c9) (w 0x1e0c2e884290792 0x1e54140833d0a62 0xdac32986630c9e 0x3840a34795864a))) (q (q (w 0x1e5e3ac8348828f 0x52e10c814b04ed 0x2e43ccc0bf0011 0x8ac11280cc8f37) (w 0x7323cec0070006 0xdec271479f800e 0x1b1611186c48f43 0x13923d1c2510905)) (q (w 0x1a1a3d2c37d06f6 0xdf43d0468786a6 0x1e9e04782788f43 0xfb23d4c1010011) (w 0xb143a447ab8a32 0x1a7e162869e8e93 0x100a3d6c0eb08e9 0x1ce42394403894a)))) (q (q (q (w 0xe6c0a784fe894b 0x1ce615d83fa8737 0x150631084fb0a81 0xd723d7c0b308e9) (w 0xcc421d47b184f2 0x10ee21686f48663 0x179a37ac43d08dd 0xa641ed47b386f2)) (q (w 0x1eb23dac3c3078e 0x1ede23d87ad81ce 0xe923d7c0b10f5d 0x76423243a586a6) (w 0x18fe0c3863e83b3 0xcc620b83310835 0x5841d88433082d 0x16c23f44338a16))) (q (q (w 0x3bc2a047b980c2 0x1241a6454186ee 0x5823ddc3fd008e 0x18742a047bd8f42) (w 0xabc1b1454181de 0x18760c3823a86c7 0x8fc11d808d03a9 0x148629084048477)) (q (w 0x1efe24185150f69 0x159a3e0c065073d 0x148c0e047c38436 0x424980f48383) (w 0x138c16f846681eb 0x702271c21702c2 0x134412a408d811a 0x4b601f812c8383)))))))) (q (q (q (q (q (q (q (w 0xfea12ac37708c9 0x85c23d440b8816 0x102e0c7840a89a3 0x1552291c3770ccd) (w 0x4da0edc56103b6 0x8ac22c413780ca 0x101c39c4561888e 0x1ce63bc85868ccf)) (q (w 0x1de62b882530b99 0xe7a3e2c1ab09f9 0x153425284890346 0x147a3e3c0ef0496) (w 0xd7a230c46105be 0x1a342f384fb05ae 0x154095435f86ea 0x147e3d187a480ab))) (q (q (w 0x1523d1c0ef0b11 0x28c093405584c6 0x2d624780b48147 0x98e20482630c99) (w 0x3c2247c1b709f9 0xf1a000c0010926 0xc341d240f1875a 0x124e02c81a8874b)) (q (w 0x15ca3e4c03308fd 0x86c2d847c38f86 0x54c2b547cb8b16 0x1f3e12e81688f9b) (w 0x19ca120c1870481 0x5dc1e747d182de 0x16840c385c28fa7 0x16941cf85868fab)))) (q (q (q (w 0xc7627b831c873f 0x154a27bc1550abd 0x16c22a9c14f02aa 0x16da1abc55906ae) (w 0x1cd23e0c5a10f82 0xdfc2b84225844a 0x175c1d347358b9a 0x4ac19f80a48faf)) (q (w 0xb14289433f824a 0xe7e1cf85ba8fb3 0x1f6e2d280ef0b75 0x1f762e6866d0b91) (w 0x4d238ac2c90e29 0x122425a81a9006e 0x1f7e02d854d08e6 0xff23eec7dd0b95))) (q (q (w 0x19242cd47e18326 0x15a4071859a8c93 0x1b9616586e48fc7 0x19fe33f85d90ad9) (w 0x1e403f82a50059 0xa961738364805b 0x1a1a153c181054d 0xe8426043658732)) (q (w 0x13061cb85408743 0x1db21ccc3990749 0xe5c291439d873a 0x66e0cd8168872f) (w 0x17aa1d2c6e10501 0x5542ab4523818a 0xdec21b84f48a83 0x150c22a85e905ba))))) (q (q (q (q (w 0x16fc2af82230d3a 0x92c36242dd8b9a 0x11562e685a10abe 0xb722a1c33d0851) (w 0xb762eb826b0aa6 0x160a2abc7bd0cdd 0x155c343c14f04d6 0x16fc3c0844f07ae)) (q (w 0x14cc3ee82210b9a 0x6c43de42218bc6 0x172412584190e3a 0xc5c2e685a10f02) (w 0x8841a980c10692 0x178c346853d0a4e 0x1c5a110c26705ba 0x1f5416584198206))) (q (q (w 0x155c11d8009052a 0xdc42b885b701fe 0x1a3c348874304ee 0x135412584110cde) (w 0x1684239848b0bc6 0x99c2e681f30d0e 0xb6c2f6423b8442 0xe5c29e843708ce)) (q (w 0xd4c1a786750bc6 0x16dc1bb85a10496 0xd2418b83250b9a 0x99c110823b0182) (w 0x1a4391422185ba 0x1b0c05182808477 0x1a403f83130622 0x3042f540a380a2)))) (q (q (q (w 0x4a4130816885bb 0xa401586c300aa 0x24c32c4029813e 0x75c044863680ab) (w 0x170c3ea8241047e 0x168407784730916 0x17fc0ae80a28253 0xc242f085e70bae)) (q (w 0x16b403081290476 0x16dc3e0868b0c12 0x178c280802f0b42 0xbf2051c54d0912) (w 0xfc403281a9077e 0xb1c2e187d50b5a 0x1292120c2a90596 0x15c409a82490346))) (q (q (w 0xdb41c484cb0623 0x9ac2c180a30482 0x122427884b50a2e 0x16842a684730d1a) (w 0x28e2df82670442 0xc4c1dc86d10501 0x4a411d85db07fa 0x1f0405480610b5a)) (q (w 0x9ac2c184a3026a 0x12c06f802f0b6e 0x153424480490086 0x40c18885828443) (w 0x153424482210212 0x99c05180df0b42 0xad435c83608147 0x16c1af812907ce)))))) (q (q (q (q (q (w 0x182407780a900c2 0x9ac2c187c10d16 0x122404285a10b6e 0x19ba094c54d09be) (w 0xb742eb42218462 0x15400481290442 0x1a1c13380a30012 0x4a619084288147)) (q (w 0x1592110c15d0249 0x15ea118c153029e 0xe241b5423b829e 0xad607e80088483) (w 0xb760b0800d0f91 0x12da051c0a30b95 0x128c054854d09be 0x11602680448623))) (q (q (w 0x1d0c33a82ad0bd9 0x179a156c5e309aa 0xddc3a186750e4a 0xd4c1a785e309aa) (w 0x7260e4877c8627 0x15ea1dfc1e704c9 0x15f439c8581073a 0x12de298838e886f)) (q (w 0x198a2abc0a90bd5 0x32c3a045e1818a 0x4a622181288c6f 0x352221c2c106d1) (w 0x1bc39146878676 0x110e221867880df 0x1bbc148802107a5 0x16fc0b7860c8cf3)))) (q (q (q (w 0x30c393468b8b26 0x1ae608486e68d1f 0x109a362c6350ba1 0x197622c817f0cba) (w 0x16442b386330b11 0x36c0f480a68acf 0xbbc1fb40a781aa 0xb3617382cc81b7)) (q (w 0x7e00f801d0695 0x15f42bd86070b01 0x41c077835c8c67 0x156c2ba87628dc3) (w 0x1b9e00f82928aeb 0x9e238ec14f0af9 0x5242b6472381d2 0x1c9e0aa855c8e4b))) (q (q (w 0x160a3b1c1070cdd 0x1e1a1b1c5b706c6 0x92c3b6c1070f8a 0x9ec13e838e8efb) (w 0x1a6418b86068f03 0xe6c31086f28f0f 0x1bce083868d0cde 0x41c0b784b30351)) (q (w 0xed417984b68967 0x77421c44b78dda 0x1884199830b061a 0xe5c34885e709b6) (w 0x10e608384730d1a 0x3bc3dec1070621 0xc5c36084f68f83 0x1b0422a47c58c0e))))) (q (q (q (q (w 0x181c18b85830b96 0x136c07785ad0b86 0x41c11984730efa 0x18ca3e4c5b706e2) (w 0x1b9c0a147dd8dc2 0x115405e81570696 0x37c07782330b06 0x41c23984db0eda)) (q (w 0x1e0425b85cb0496 0x16dc3e483710726 0x170c3e2843888ab 0x160221cc24b0822) (w 0x13ec2d6843906c6 0xdc43be868d01de 0xd8e08384550896 0x107434a4439896e))) (q (q (w 0xc5c1ad82a90cbe 0x1a3427d83710d32 0x115421c878106c6 0x2541024363820e) (w 0x126c26184c08873 0xbb417a874e88ab 0x115c1e484248983 0xd8c2db46e7868a)) (q (w 0x1afc2c043638b9a 0x181c39d856e8d7f 0x3243ae476d820e 0x1db23bec68f0692) (w 0x1db6083868d09f6 0x16041a480a90cfd 0x1e443b6839d062e 0x1534244868d09f6)))) (q (q (q (w 0xa2c30247c5820e 0x178e08385e28c0b 0x14142e286890ab9 0x1576083854d0c0e) (w 0xd5e1ab869d0ab1 0x1c9a2acc3710ab9 0xdc42ba85590c0e 0x15763b981428ab3)) (q (w 0xd7436180df0516 0x41c1b8868d09f6 0x153428287d68d13 0xc5c3b6469d820e) (w 0x16dc2d6869d0d82 0xe7407285708d3b 0x1dce083868d09f6 0x1dcc18b86c10e4d))) (q (q (w 0x54c2b6476d8eda 0x16b434e876d0ee7 0x1b3c1ab469d86e2 0x41c1b886c30512) (w 0xdc430385c286af 0xe341c583a5062e 0x1b3c2ba435786ae 0xdc41ab86c30512)) (q (w 0xd2a1abc3630d3a 0x15640ab80bd0d12 0x1a7434783630b5a 0xd5c1db877d062e) (w 0x1f121abc5b70466 0xdc42db85ad0462 0x254215455986ae 0x3042bac3490eba))))))) (q (q (q (q (q (q (w 0x15d2344c3170692 0xd241d280c1076e 0x14143eb87dd062e 0x8cc346854d09f6) (w 0x1b8435f469d820e 0xdc434e46bf820e 0x1a761b1838b071a 0xe9418b86930d7d)) (q (w 0x41c1c5838d06e2 0x1f743448552874b 0x41c119868d09f6 0x1a7411d83a5076e) (w 0x15641ab836306e2 0x27c39743578b6e 0xa04135876e874b 0xed437d82f30db6))) (q (q (w 0x1b6c1c845598dda 0x1a2637683b505e6 0x1a3427d873b0ae1 0x41c1b88699062e) (w 0x1a7613d871e8d27 0x1a2434e86930b6d 0x20a349c36306ae 0xac30b81218242)) (q (w 0xc2428287d702ae 0x41c1b885e70a9a 0x55e1b186930d86 0x185e2db87c10b05) (w 0x2820abc15706e2 0x5ec0bc81690056 0x11a421385530bbe 0x156414483d30812)))) (q (q (q (w 0x2860a286ed076a 0x50414f805100fd 0xd241a2869b0eca 0x124c0a14179828a) (w 0x1a2c05e816f0472 0x172c2df84f70b26 0x5e418b835d01be 0x12d42a684df06e2)) (q (w 0x51413584730992 0x55c34986c30142 0x286083835706c6 0x2840bcc14f0b05) (w 0x48406a40a182ae 0x1c7405e802b0c1e 0x1a4c36180a10ed6 0x2860ab814506c6))) (q (q (w 0xd2c0f380bd045d 0x188c09483c90a22 0x115c256826b0c22 0x486347843d02fe) (w 0xedc1358611084d 0x12b421e868f0242 0x4a60af84c08243 0xf241a580d30c79)) (q (w 0x4a411486110c46 0xcdc1c882ed05ea 0x115c25686e70652 0xd8c0508121087a) (w 0x57c00b40d38466 0x184417682f50452 0x1b6c21383290722 0x12b406983b70d32))))) (q (q (q (q (w 0x1a74090843d02fe 0x5e11983630142 0x79421383290409 0x1b0c1ee82b9076e) (w 0x115c2568233002e 0x5e1b180a1087a 0x992069c43d0401 0x144432b81e70c5e)) (q (w 0x12b421e82330d3a 0x1440924121866e 0x2413081e901f2 0x324063813d045e) (w 0x5a2094c3290d9e 0x185c2a9822b04c6 0x1b0c15082b90252 0x5c06981e50242))) (q (q (w 0x115c0bf84ad06e2 0x5e1b180a1087a 0x1bac1a580210799 0x13fa050c3b50512) (w 0x8642ad40d3820e 0x4a62fe865e8243 0x179a09ec3370a85 0xd3c3d34157820e)) (q (w 0x7a62c28633086e 0xab423d80e90639 0xd3c1a982510622 0x15ec3e5866f0736) (w 0x41c20885b10b56 0x1a3427d81e88403 0x55c185830d0cde 0xc5c32041e9820e)))) (q (q (q (w 0x41c157860705fa 0xbf40078000840b 0x2414181fd005e 0x1a6c1a280a90172) (w 0x23c08385530692 0x12142778317073a 0x13e42a5860709f6 0x15dc157821b0d1a)) (q (w 0x41c0a785810b0a 0x3e10085b28003 0x4d405880b301e9 0x1c7403287df0742) (w 0x153424482690afa 0x41c2cd811102de 0x3e11d800e811f 0x80620883a103d1))) (q (q (w 0x19427782050b85 0x8040f4854b0152 0xdc4134800f0002 0xe4c2d081110822) (w 0x16841338107002e 0x1a6c3054001802e 0x65c121400f8856 0x8b4236800701fa)) (q (w 0x1ea409240fd82d2 0x34406780b90223 0xbd407e8163045e 0x117419e841f071e) (w 0x99c1e482690dce 0x1c341a4869b068a 0x400b83930b42 0x49608082b481fb)))))) (q (q (q (q (q (w 0x41c17e82af0b85 0x5a43ce834a83d3 0x115c0bf84590792 0x241218269031a) (w 0x45c03d4201824a 0x11640b3822e840b 0x814121819702fe 0x1bbc00f80bf0032)) (q (w 0xbd410082670006 0x108c20e838f05da 0x168407e8329066e 0x6600b83930002) (w 0x5f41c782ed0105 0xf7c0bf845d067a 0x95c0b4811f0246 0xe4c2d0801904b6))) (q (q (w 0x3a00cc001002e 0x18640f4400f8ef6 0x5a40c6804f00b2 0x1a941418125001e) (w 0x16b43a982f5079a 0x99c33c81070b42 0x2bc09b400f8b42 0x41c2c985830abe)) (q (w 0x14c4007838e8107 0xe4c00b80010032 0x170a000c5b7059a 0x1e041b885ad0f0e) (w 0x144a000c5b70002 0xa4c1e38003075a 0x1a641a586570506 0x7f4054850f0f02)))) (q (q (q (w 0x121410d859d02de 0x168c00084b709f2 0x5c2c48107002e 0xd3c3918312801f) (w 0x179c33783110616 0xe641358579029e 0xdc42d2854d0a0a 0x3c08385a30b32)) (q (w 0x762007c0170822 0xe42e6808d04a2 0x2400585cb0d16 0xc5c194835b06ba) (w 0x188427d84110d32 0x41c27c84850d1a 0xb9c1b883fb0326 0x5c39b838f05e6))) (q (q (w 0x425b8781001e 0x1a62007c00f04ce 0x3c17382f30252 0x425b8737071e) (w 0x5bc2c9400f8f02 0x5fc3c440198b7e 0xe619b833d0e1a 0xe4c25b808f0b69)) (q (w 0x163400b85a70002 0x5c2cd8267001e 0x5c2d04001801e 0x5e08384f8801f) (w 0x23608384c7026d 0x10ac26480a90de1 0x181c18b84730692 0x1ec2047c10706e2))))) (q (q (q (q (w 0xa6c1a784fb0162 0x19bc34684a306be 0x15ec07181070bce 0x3f62d385b10ad6) (w 0x13ec2c1867d0ae1 0x47e2e181070d1a 0x162c3e6826901f9 0x16dc134811e81fb)) (q (w 0x48e1348230823f 0x1044007811f01f9 0x1a2400040fd86e2 0x93c1a785ec823f) (w 0x140c13b83a70732 0x19aa092c10709ae 0xd2c149801b003e 0x49424281fd0152))) (q (q (w 0x15c42df821b02de 0x16b416a83710b96 0x1cdc1c885930d3a 0x48c34e80fd023e) (w 0x1af430340fd801e 0xdc42d685b70b86 0x407e86c30512 0x16dc04785c2823f)) (q (w 0x16b42e583b70436 0x3a42bb408f823e 0xd3c170839d04f2 0x19bc1a484fb0616) (w 0x181c18b868d0bce 0x16342c585950b22 0xa542088371011e 0x41c00080fd0d86)))) (q (q (q (w 0xecc243868a811f 0x11fc121850b0356 0xa0c01781930202 0xca4302834b0012) (w 0x2cc05883490abe 0x5bc04680a9015e 0x104410d85bf0b06 0x9a42e5859307ce)) (q (w 0x1b0c04780a10b5a 0x407e800f04be 0x23e1348178811b 0x17ca046c00f011a) (w 0x10f40bf40a1820e 0x97412c816881fb 0xe428880fd023f 0x4046843d001e))) (q (q (w 0x48e3e785108073 0x23421e800f0e6e 0x48a092c69d0002 0x8ac09286e7066e) (w 0x3c01c84ad02fe 0xe6000808d087a 0x96412e817f02d1 0x33c06881108247)) (q (w 0x19740e582b90c0a 0x10341db819f0c46 0x97c22b83dd095a 0x4743a740cf887a) (w 0x7141158243022e 0x4ec20483f502d2 0xa8c25683e1019e 0x97c361843d08ae))))))))) (q (q (q (q (q (q (q (q (w 0xe41c6838b0e1e 0x6000800f011a 0x60008267001d 0x4ca007c10708a5) (w 0x41c1d54039820e 0x33e08383a6811b 0x4e2068c1070269 0x41c1ae4111820e)) (q (w 0x476083835a822f 0xd82092c1070751 0x41c17d4129820e 0x4d608382f88267) (w 0x18b209cc10705f9 0x41c336413b820e 0x5fe08384dc829f 0x1a320c6c10708e5))) (q (q (w 0x41c2a64197820e 0x716083854a833f 0x128a0ecc1070d2d 0x41c2f44201820e) (w 0x8ae0838646840b 0x1c1a11dc1070be1 0x41c2a34251820e 0x966083878c84af)) (q (w 0x13f212dc1070a7d 0x41c0a3425d820e 0x97e083863e828f 0xd7a130c1070f65) (w 0x41c2524265820e 0xa7e08387d684f3 0x123a150c1070f8d 0x41c33f42a3820e)))) (q (q (q (w 0x28e08380a2855b 0x1e4a083c107026d 0x49a09bc0390bb2 0xd5427242b580a2) (w 0x7ac11742cd86a2 0x8be034830483d7 0x1164109826703a5 0xc2c1ba812483a7)) (q (w 0xb8615c83e28427 0x120217ac0e101a1 0xc9c34042f98156 0xbf6276812485f7) (w 0x11740e9817b05c1 0x6320bdc2290692 0x18840cb42e18bf6 0x14407c81268623))) (q (q (w 0xc760b283e48627 0xb3a1a9c18703b1 0x17ec068435585ce 0x6dc2d0435789e6) (w 0xd760f2845686b7 0x11ba1abc3570265 0x4dc2cd435f8c3e 0xdc40924137855a)) (q (w 0xd863888196855b 0x49a1b1c3ef0389 0xf2422b438b813e 0x115c0f5845c871b) (w 0xe4e28c81c483d7 0x11f204dc09b03a1 0x111c20641d183ae 0x7d43da439982ce))))) (q (q (q (q (w 0xd8e15783628737 0x55a188c31108cd 0x92c188439d86fe 0x95e21782568623) (w 0x43e1b4810f06d5 0xfc20a4c14909d1 0x86c2d143938726 0x16dc07785a0874f)) (q (w 0xeae351818c8753 0xfe21d9c1b703b1 0x1da20ccc4710332 0xb8406843d38152) (w 0xf8e16287ba87c3 0x35a175c2e505d5 0x4e203bc0d900ee 0x8640fe40d780ca))) (q (q (w 0x4e619c832c81b3 0xb0c1fd433988b2 0x41c24f80d687cb 0x8c408082b487df) (w 0xb241dd4101828a 0x11721fac7750a6e 0xb9418243f98452 0x11141af42e5860e)) (q (w 0xc7c3aa435f84fa 0x10f4212427d84fa 0xc4e0ac8312881b 0x138a20ec6270885) (w 0x112c051441f84de 0x5ee060817a8847 0x109623782f30c99 0x17da21bc21b0aed)))) (q (q (q (w 0x1ca418144438bf2 0x10e421444478ba6 0x92c22a86088873 0x169c077859888a7) (w 0x1e7c0ca44558af6 0x9643f180d0832b 0xca40e5842a84b3 0x51409582308397)) (q (w 0xe9e1d3858888af 0x11a62c9821b0b95 0x67637a819d0d55 0x16e4236c21b0e09) (w 0x11ce0ae83a488df 0x160c23ec0650b59 0x27605c809c890f 0x18a42b482530b49))) (q (q (w 0x5c28783c684a7 0x164259448f875a 0xfdc1fe84470306 0xff2249c2bb04fe) (w 0x10620cdc3f70336 0x1b8c1fd43fd858e 0xed4352819a893f 0x110435485ae8947)) (q (w 0xdac04980088883 0xc9434d82cb0692 0x56c06a40938bea 0xc343d244a5804e) (w 0x44a046c0cf011a 0xf2c0e941138536 0x304114834b0692 0x38c3c8856883a7)))))) (q (q (q (q (q (w 0x9e2071c78b0b36 0x1e8c2c643cb830e 0x130607e8168896f 0x9dc0928113019d) (w 0x175424b84d50a02 0x2263c2490936 0x17c25944d78c9e 0xb7c1f544dd830a)) (q (w 0x10240cc42d785ae 0x3f40f381688333 0x14e207ec6f5095a 0x15420f3c3210f2e) (w 0x167216fc15502a6 0x16421f5c59f075e 0x12c40c544e38cb6 0x3f60ce80fc8317))) (q (q (w 0x14405281ed0255 0x10f421240a5800e 0x67600e84768257 0xaf40298045009d) (w 0xe5a027c0690ca2 0x7b60698763089a 0x109607c80670285 0xf361e683430eb9)) (q (w 0x1162226c2e50501 0xc8421f83490872 0x10fe0ac84248873 0x472146c28d0899) (w 0xc84146444d8932 0xe341a2428d8ce2 0xd141e48574871b 0x11dc1e481ca88ef)))) (q (q (q (w 0x1d1c3db43c9868a 0x12661f187d888ef 0x8141b9830d09c9 0x141410982cd0ec6) (w 0x22c0944213833e 0x67c26f80e90402 0xdc417e81328253 0xbf61b7836b0552)) (q (w 0xaa428082ad06d1 0x37c06883570baa 0x54c13042ad85fa 0xbe617c82cc84c3) (w 0x804069823702fd 0x6cc18c841a85fb 0x146c28e84750952 0xd400884050a42))) (q (q (w 0x12d433981a90532 0x149c0e285ef031a 0xebc1c982db032e 0x7860f085c88367) (w 0xc661b983750941 0x1722052c0a50625 0x15c03f412b8256 0xa0414386848627)) (q (w 0x6843ab43578bf2 0xe0c36241a1836e 0x1d7c2e44373870e 0x12a625685c8880b) (w 0x1722215c42b0b91 0x14f420944ad8c2a 0x2862f1825d0142 0xeaa1f0c06507c1))))) (q (q (q (q (w 0x69e1d981b7034e 0x17221d5c3d508b9 0x70c2e44325864a 0x71e0e385c88387) (w 0x17221eac4270b91 0xed42e444138852 0xeee20883ba876b 0x1722196c4110659)) (q (w 0xc842e44427887a 0xcae19585c88643 0x73a194c3290b91 0x193c2e441cf8822) (w 0xee620883b88853 0x172221ec6b10b91 0x104436344b18dae 0x13be36d85c889db))) (q (q (w 0x1b22279c6d90b91 0x17442e444f98822 0x13f639685c889f7 0x172227fc7330b91) (w 0x1d842e440ff81fe 0x37620880dc8a07 0x1722288c6230b91 0x1e0c2e444498892)) (q (w 0x83610685c88a37 0x172228ec75d0b91 0x198c2e445318f2a 0x14fe37a85c88a73) (w 0x17220e4c1c90b91 0x42e445438bc2 0x151e2fa85c88003 0x1722131c2630b91)))) (q (q (q (w 0x1a3c2e4454b8d8a 0x103620685c88a9b 0x17222a8c6250b91 0x104419c42038406) (w 0xfd620883f48673 0x172209cc4110271 0x24c2e444c18982 0x135e26b85c88127)) (q (w 0x1722251c4a30b91 0x1b942e444418882 0x72e0e585c88ab3 0x1722229c4530b91) (w 0xa342e443cd879a 0x3f607e85c8851b 0x172221cc4390b91 0x1b442e441e783ce))) (q (q (w 0x26e208809a8ab7 0x17221e4c3c90b91 0xdcc2e4413d827a 0x104630185a086e7) (w 0x8a40bd81d308b9 0x8a610c80d283a7 0x1eaa096c0490259 0x16722b5c1c5075e)) (q (w 0xd822bac59f0476 0x122c0d8861d03be 0x6dc0bf41df831a 0x157c2c983618432) (w 0x16160db83528af3 0x222d3c3710ec5 0x2f423984250c0a 0x14405d402b8056))))))) (q (q (q (q (q (q (w 0x1b0a212c14300f6 0xe2c004402b8056 0x19c03585ab899a 0x16be03c807580ea) (w 0x50c26681190949 0x1d42d780510176 0x46405d84a480eb 0x1ec2128051099a)) (q (w 0x27c06a407580ea 0x19c03580bb0012 0x16409d407580ea 0x3561bb81568177) (w 0xcc2212c1530ad1 0x120c29585150736 0xa8a1cdc217094e 0x177413b44a78492))) (q (q (w 0xd22295c21b08a2 0x9cc0d0432d865a 0x634264848b0343 0x9ac2c942738432) (w 0x157c134854104e6 0x25429c42738aa6 0xb32281c503080a 0xd4423045698902)) (q (w 0x140429e8125019e 0x73e0f181ce819f 0x9da1a8c4c90319 0x4840fe42778436) (w 0x3642b141218b1a 0x113409240d98b2e 0x1a42fc8300889b 0x2a42a980ba8603)))) (q (q (q (w 0x2ee18385830182 0x28c1fa86770519 0x17e419082110672 0x82431b8097060a) (w 0x2405d82c700d2 0x49a05dc0970c6e 0xad2020c0410096 0xd0c05d415d82ba)) (q (w 0xc24154844c8177 0x74011819d060e 0x110c11780088047 0xc841a180970bf2) (w 0x15f439c8022833b 0x8be04b87988423 0x17941ba85690ac5 0x8040948031040a))) (q (q (w 0x2a400580230276 0xc5c10885b70612 0x7418382a90bee 0x25c05d822f019a) (w 0xfcc23540238686 0x812108c7130eea 0xc1c01182110bae 0x3342fb801d0612)) (q (w 0x25c09c80bb045e 0xd0c0ce84ed066e 0x8bc2a940238e7e 0x8e1a187150046) (w 0x8c18f85f90cd1 0x7400440238686 0xd0c183819d812e 0x84618f83430602))))) (q (q (q (q (w 0xd0c2fc819d0609 0x67610882c7063e 0xc1a09bc15d026d 0xee09380410076) (w 0x44408b81a70c91 0x164c01d80e30e4a 0xe5201dc137028a 0x122426f803b0086)) (q (w 0x2a400180cd033e 0xcec04b8583062e 0x6741a184ed066e 0x1a84004403b8176) (w 0x25c01d804185a6 0x6741a184ed04fe 0x25c020403b8046 0x6741a184ed04fe))) (q (q (w 0x107c33d40418046 0x16342dd856d0536 0x14d408e81570ec6 0x137c2f1853d09aa) (w 0xc1c154853b033e 0x37c0ae813b00b2 0xc06681010402 0xcec19b803b0082)) (q (w 0x13b409c827f065e 0x2ec04b83170152 0x160c011819d0686 0xee213865e8047) (w 0xc842fc83430609 0x743a840238046 0x324011c0970046 0x8c063873c8083)))) (q (q (q (w 0x25c19c84a88177 0x8540ed867501b2 0xc5c05481fd0242 0x5c24285930032) (w 0xc841ab40978082 0x10404b828f0776 0xb2415e8023018e 0x2f415480bb058e)) (q (w 0x50418340418046 0x8e01180410686 0x106163810306dd 0x1da204bc35103f9) (w 0x14e205dc6710046 0x13fc32140c98152 0x65a066c325058a 0x70c01240d9897e))) (q (q (w 0x732012c3b502ca 0x80c012819b02e6 0x3b40684025876a 0x2ac3c2405d80ba) (w 0x40600080fc81c7 0x1adc16280db0d3d 0x44618f828081b7 0x10a208bc3290011)) (q (w 0x31417d4121858a 0x120a062c005051e 0x84c0bf80d303ae 0x13a2093c1550432) (w 0x1b34140413782a2 0xd2437781168273 0x1d8c1bc85b6822f 0x13cc16181168283)))))) (q (q (q (q (q (w 0xed42778139080e 0xca40f384b0822f 0x920a8c3b5000e 0x1f4a0aac1cd063a) (w 0xba40aa844902ca 0x1474190813904f6 0x5563778151076a 0x55209cc55b0271)) (q (w 0xed400482e90fc2 0x55637781510272 0x5a4012818100f9 0x961da80470892) (w 0x1940d4860104b1 0x7c422b812d0b5a 0xf3c1ea816b03de 0x160c01281650386))) (q (q (w 0xfc26b815504d6 0x64c27982ef0e36 0x24024804d0322 0x60c13f86ef02a2) (w 0x961da8139027e 0x4e416184410945 0x9608b8025076a 0x71c0bb81630329)) (q (w 0x7241e4842b0406 0x9400483290396 0xed409c813f0dde 0x11a406940258a72) (w 0x18c02f8474807f 0xf8401b87ae808f 0x1341348582809b 0x11c0d482350b42)))) (q (q (q (w 0x7e404481d708f6 0x164c00c846903fa 0x152400b84850b5a 0x1682026c03f038a) (w 0x18e11a805f84d2 0x2203ec2690821 0x5640a180f70e82 0x3423a802f00fa)) (q (w 0x16fc03680630966 0x11a40fe80a90112 0x1a2c0eb847b0032 0x164c01f8017090a) (w 0xdc06840638b96 0x160c3d787b90352 0x75c23d816100c6 0x122434581fd0112))) (q (q (w 0x67c01f84850a92 0x164c00c8017038a 0x4ea031c4690b96 0x75c23d407d87a6) (w 0x16c0fe81f90f5e 0xfc242807d034a 0x18c2348593002e 0x45e0ac872a80fb)) (q (w 0x113a096c4830425 0x4e61eb83c1052e 0x4d209fc3b70a05 0xc6208ec11d0746) (w 0x1224186805d0f5e 0x4d60cf82050ec6 0x5460fd849d0071 0x13a0aac2b90db9))))) (q (q (q (q (w 0x576000839105da 0x1bbc010829103c1 0x58e3a585368043 0x16b413385530105) (w 0x2fc063816305c2 0x841488003003a 0x1234233401d8dde 0x160c118877901a2)) (q (w 0xb8c20140838b9a 0x1de4041811503ba 0x173424d8621092e 0x3442ea84d50ae2) (w 0x43400440838b06 0x104406940bf8216 0x12240d182f48217 0x16842c1819f04f2))) (q (q (w 0x45611884110ae2 0x12240d882dd05e9 0x67c100825d04f2 0x10442b885a10b06) (w 0x175c00741638462 0x172c10e83710b96 0x5342c1400f8abe 0x178c06785cc829b)) (q (w 0xf9c0a6800f095a 0xa0414a84fd05a2 0x157c209842d067a 0x14e406180b9012a) (w 0xdac1b88653000e 0x150c2c9832b00aa 0x2561848124801f 0x3c32583bb0189)))) (q (q (q (w 0x132c0b140b980aa 0xebc3ea8392818b 0x15432585c30b7e 0xaa413380b9001e) (w 0x20a05cc05506de 0xc9c05c414d8996 0x90411585cc8173 0x97c2088055064e)) (q (w 0x1f5405c8593036e 0xc9c32585c3001e 0xdaa05cc5a100aa 0x52c2c141638df2) (w 0x13542c9824504d2 0xa0c1a3855f0bc6 0xa3c2df80190476 0x3c1dd800504ce))) (q (q (w 0x15405c864b0b86 0x1e5c121414b864e 0xebc1c981830296 0xdbc154828f0b7e) (w 0x170c1dd80b904ce 0x1c00283270c96 0xe8205cc00f00aa 0xc9c1a481790152)) (q (w 0x2e42d682690b06 0x52e1d785c28173 0x8742e5842102c5 0x51c0bf8571042a) (w 0x12242c1855f015e 0x51e2c981b7033e 0x51c04e809f0189 0x168402a80850a46)))))))) (q (q (q (q (q (q (q (w 0xc9c269800f0172 0x21613a81a080ab 0x15602a80b70bd5 0x15429185570af1) (w 0x3e00780b90b42 0x1560ad806d0285 0x3940a0811304c1 0x15c4208810b0bfe)) (q (w 0x173205cc5a10b6e 0x1dc01482150e0a 0x168405c809f08e6 0x2142a64077801e) (w 0x5c261848500ee 0x9a40a185a1032e 0x178c26a849502b6 0x1de1358593016e))) (q (q (w 0x1de03b80990d81 0x15c204cc0c30049 0x8640368137022e 0x9ac2c985e309aa) (w 0x2de06180770abe 0x13dc05cc7470259 0x1dc2af85e309aa 0x2dc2d6800f0b6e)) (q (w 0x109c091405f80be 0x1dc2d3853e80ef 0x25a03bc6910b9a 0xfba04bc5930032) (w 0x5e41a280b78506 0xb1c2d682690b06 0x241b780a90552 0xc9428d80bf0a72)))) (q (q (q (w 0xfa439040bf801e 0xa742e683770cea 0x18c22580770076 0xf141d684930b86) (w 0x18842878019078e 0x164c16a8197002e 0xa1c13385bf0502 0x23c05f85b70176)) (q (w 0x9a424340638506 0x940cf84f103d2 0xa0c05f85b70526 0xc5c19080630b5a) (w 0x132062c3490696 0x64c30d40e58146 0xaa415585c30e42 0x65c33a86070c42))) (q (q (w 0x17341bb844b062e 0xa24072807701fa 0x16dc00480c5052a 0x18c00085ad011e) (w 0xd2418b83290642 0xe82062c0bf0696 0x9a42c1847b0f5e 0x1734158837703ba)) (q (w 0x16dc03b803b023a 0x137c27885ad011e 0x136c0cb8621033e 0x164c02680bf031a) (w 0x31400e82670516 0xa0c18b832100c6 0x23c05f834b0692 0x10ac14180f0803b))))) (q (q (q (q (w 0x143c0ff81ab068a 0x16fc00c8017090a 0x164c00e80230152 0x160a01dc0bb04ce) (w 0x49c1d0855f017a 0x2a405f85b7011e 0xec2d68593003a 0x37c08a401d84ce)) (q (w 0xb1c1a6403b8212 0xee01d806380d2 0xff4143860f05fd 0xec16380410046) (w 0x1cc430f402384ce 0x11b42e2403b81ba 0x1062e385910b3e 0x4f40e681670c61))) (q (q (w 0xee422385470702 0x1c1f183fb0efe 0x10c0248023058e 0x161a034c063021a) (w 0x4fa03bc565073a 0x8c031810d00d2 0x91401d8470817f 0x1ddc11f859707fe)) (q (w 0x16443c785670b12 0x122c08180df09c6 0x4340cb8517031a 0x8e034802300c6) (w 0x15ba01dc5850b41 0x8c01d859f094e 0x1a408180df017e 0x10c29b8063021a)))) (q (q (q (w 0x22011c2c700c6 0xdaa01dc0230e92 0xa440ba4063864a 0x2fe265811480d3) (w 0x31612e81f70401 0x17aa06ec1b30ad5 0xd6c2c940c38186 0x874057815081cb)) (q (w 0x184c13b40f1836e 0xb640ab410d8a4a 0x67c278830b0266 0x4560f485b68227) (w 0x128205ac4790169 0x1743d78135069e 0x198202ec19f0912 0x122c11e8279030a))) (q (q (w 0x1ee40b0411d831a 0x49e23c84e68247 0x29e05386870691 0x1e2096c2c10e2d) (w 0x1425280a70232 0x31c00f80270286 0xbc403c4005828a 0x161439340818102)) (q (w 0x9ac2c980050a82 0x7c0a180df04d2 0xb3a053c145018e 0xb7c07d87090626) (w 0x9a43a080a70a26 0x5141dc801f0286 0x1bec00280c70006 0x5140408314803f)))))) (q (q (q (q (q (w 0x466190869a814f 0xa0402b80a700f5 0x1bf400d828b0232 0x514035874105be) (w 0x1600f8005018e 0x5e200fc3b70879 0x1ee0048005800a 0x10fa053c1790186)) (q (w 0x2a41b04119817a 0xeda099c55f087e 0x15641c183870a96 0x164c09980630a06) (w 0x29c08c854104d6 0x2f42ae40a782f2 0x30c00280a705be 0x22053c179028a))) (q (q (w 0x5e406180a70212 0x132404240a7800a 0x6342a680858916 0x1413585930012) (w 0xc6c20d40c3884a 0x13140b683ad0ee2 0x91c138856f0eae 0x5c264852902a6)) (q (w 0x6dc15183b3031a 0x9e2084c0df0b0a 0x11c412281198faa 0x4cc12981188267) (w 0x183c14082ef07f6 0x4242ad815d00fe 0x164c21280a70ee6 0xf402580df04d6)))) (q (q (q (w 0x30c03381430092 0x1260a282df017a 0x141a483230011 0x2f427b407f8ece) (w 0x1fe024807f087e 0x140a284cd0285 0x13c1ab406d80da 0x13e03687670bf2)) (q (w 0x2036c0f90149 0x2f43b3806d04e6 0x3dc1c5406d828a 0x140a285aa814b) (w 0x632061c057087e 0x181c2cf4085810a 0x127c04285990b36 0x8840e7809d062e))) (q (q (w 0xbcc00480f7013e 0x30c1b883550002 0x9ac2c9800509ee 0x1fc027806d087e) (w 0x15e0248057014e 0x51400480a50a81 0x9ac0428592813b 0x153421f807a810b)) (q (w 0x29c196407b810a 0x45c03983a4810b 0x1ec0048541013a 0x1b421f8005028a) (w 0x124053807f009e 0x3dc01483a4800b 0x41c78273010a 0x13c0368057000a))))) (q (q (q (q (w 0x1fc02480a7028a 0xa02002c08f02f2 0x135405c4029850e 0x11c23d40498bc6) (w 0x92c11a85b30966 0x13e0da81ad01a6 0x15e122853f0099 0x402783bd01a6)) (q (w 0x9ac002875703f2 0x564063814301f6 0x13e1a8816f00d6 0x37c005826f0239) (w 0x31c0a18741009e 0x13e004806b02b2 0x7b40ee830d0a59 0x35434882550142))) (q (q (w 0x1884132824b06ee 0x1b62f184d5032e 0x1554013802b00e9 0x162c03685970092) (w 0x9ac002804f0b1a 0x50c07d80df0e82 0x240358159018e 0x17040008644804f)) (q (w 0x16140c383630796 0x16a42da85bd00da 0x37c07d80050df6 0x1ac3a081590286) (w 0x15c08e402b818e 0x12600580050002 0xee40c1874d0a25 0x1b42e080490766)))) (q (q (q (w 0x1bbc00285a90b6a 0x3ec013826b0056 0x1d040ac814301be 0x9a400480c700d6) (w 0xac37d858e8057 0x9e004802704d6 0x56419080810501 0xae145801b00d6)) (q (w 0xa0c015848f0a39 0x1bec2ce816f0696 0xae1358589018e 0x15d428982eb059d) (w 0xd2c1dc82830036 0x1bec2ce816f0056 0x50c07d80270b12 0x2403580c70e82))) (q (q (w 0x17c134826b02b2 0x11740be81ea8037 0xfa013c079054e 0x144002833f048a) (w 0x2f40ac800701f2 0xb2003c26b087e 0x9c003402b82ca 0x10fc02880bd0056)) (q (w 0x9ac00d800300ce 0xd9c169400382b2 0xf7430f40078096 0x8a200dc0fd0aa2) (w 0x148c00440278496 0xfe3a1847a8057 0x10c4123852b02e1 0x139423d84af07b2))))))) (q (q (q (q (q (q (w 0x120423a84790a2a 0x5406b40498026 0x10cc270847f056e 0x173a027c1a90472) (w 0x11b42d9405188a6 0x15e2cc85b10b16 0x168c1d3814f0b49 0x1ae3dc84ba80cf)) (q (w 0x16b2036c7af08f5 0x1d61d4807387c2 0x13a03cc0050176 0x13c407580e70092) (w 0x63425a813b033e 0x13e1b2811307c2 0x1ee185837d0249 0x87c24182cd0119))) (q (q (w 0x87c0b0407f80f6 0x1ec17c808c8103 0x20438284d90a0a 0x20605680e308fe) (w 0x178c280804f0b65 0x118c1be8402809f 0x92c217874304b6 0x14f40c684db009e)) (q (w 0x1eb401f404f8bc6 0x13c03280610b66 0x9b201fc18d09b6 0x149c01f404f825e) (w 0x2201fc3e1032e 0x132c1c4870b0e02 0xf8403c800f025e 0x14341d880d880c3)))) (q (q (q (w 0xc5c004800b0caa 0x132c12083890e16 0x3c1f3812f01be 0x1c2c36a8008810b) (w 0x3c4301855f0712 0x3942c98085021a 0xef42e58079001e 0x1862d685a100c2)) (q (w 0xd641de803f0b95 0x1842d0807907ce 0x13bc2a5403f8b5a 0x18603c83b509d6) (w 0xed4192820d0961 0xfe01f807900c2 0x1d6410184c50a61 0x940108405041e))) (q (q (w 0x2ec01f4061876a 0x4b4088403f800a 0x1c12042c10306d6 0x1fe26a850100fe) (w 0x39c2e180490c75 0xe841b2811301d6 0x12d41de806507c2 0x16b42f18501031a)) (q (w 0x1401f85cb0b42 0x13941a7808c8093 0x122046c07b06ca 0x3140a440498176) (w 0x178c26a80e10492 0x3fc20e8008811f 0xbd41b884c6813b 0x3c2b884cb021e))))) (q (q (q (q (w 0x27e2d6812f00ca 0x14242fd81070b59 0xd2405480c1053e 0x153c04f809d06e2) (w 0x12403c803f064a 0x2ec02780050b42 0x1e63db80d08093 0x34204ec6370845)) (q (w 0x91c00987b7034a 0x86c13b860d05fa 0x172c04e8593036e 0x67c24485e309aa) (w 0x1d40248017090a 0x1d1c05a40138b42 0xf8403c80eb01ce 0x108c00583a1090e))) (q (q (w 0x178c26a812f03e6 0x1342d6819f0912 0x12642d085cb0092 0x1e602480130772) (w 0xda418b81df0a41 0xe4c1f682a905b6 0x2fc3ea83af0712 0x145c22f85bf0b86)) (q (w 0x12409785a1032e 0x16da009c01300f2 0x100418740a18542 0x1e84046825702ae) (w 0x12e425d84bd0956 0x13d416b8156814b 0x19c228851f069e 0x6f40f9821b04ee)))) (q (q (q (w 0x4e420b8091014a 0x143c29485170e86 0x65c26d85050a66 0x67c12885e3002e) (w 0x16741f5818d085e 0x19e2d1859f0b4a 0x16fc2f683af0271 0x1bcc1be837b0b86)) (q (w 0x92c2e5842f0e86 0x1354299850f0b9a 0x12403385e3002e 0x11fa009c0790026) (w 0x3441c9800d006a 0x6ec11b82350402 0x120c0b0852f0662 0x14a40cf8489048e))) (q (q (w 0x146c2114035802e 0xc94120857080cf 0xea406f85a101c2 0xa0203cc5cd0026) (w 0x28a048c5f90a8a 0x1e403940a38c6e 0x1242e5809d00e7 0x176c2ad809080f3)) (q (w 0x1e403e80728123 0x117c032805080e7 0x4c2d180730b72 0x165406280d280a3) (w 0x14405185b080f3 0x92c2dc80ef00f2 0x14602480730b46 0x108c046800b0901)))))) (q (q (q (q (q (w 0x3b4074800b8a02 0x2a03cc59b0bc6 0x1e407580e70bc6 0x2c04e84548017) (w 0x1441f0800b825e 0x166203cc04900e6 0x2240ea408d813a 0x7cc100825d01a6)) (q (w 0x1e4046824b0016 0x4c02880730092 0x12dc23685a08017 0xf8403cc5e309aa) (w 0x236039800b00a2 0xaec181830901a9 0xa1c2cd855b0502 0x2d204ec0a90696))) (q (q (w 0x9e411180890066 0x92c382846d04ba 0x340468057013a 0x1e410080d100b2) (w 0x178c0cf84d50912 0x4c039845f0016 0x1ac068400d80a2 0x7440fd4033837e)) (q (w 0x14607680e900da 0x9dc02883770f79 0x166c2c483a70e86 0x135400b84850b46) (w 0x4c00580730bc6 0x12dc077846e80a3 0x104028824b0796 0x1cc22f85e309aa)))) (q (q (q (w 0x168a005c00b001a 0x124009800b00ce 0xe0c165801e801b 0x32c03385730012) (w 0x150c29c842900c6 0x12407080df064a 0x34005801308be 0xdc4232401f80e6)) (q (w 0x104c1db842d0126 0x188411e81ab080a 0xe2020c3250986 0x92c020849b0192) (w 0x4c024800d003e 0x13ea006c00b00e6 0xaa40908599016e 0x14e421483b70152))) (q (q (w 0x4c00580490a06 0x32410080df001a 0x14e200fc00b0026 0xedc3e185590f36) (w 0x34c2c98503011e 0x92c06981db0496 0x1cc005800d003e 0xa2005c0490026)) (q (w 0x3618183050576 0x2a009c4c701a1 0x92c151400b800a 0xea42e685a10b26) (w 0x5a41658702803f 0x3c38082250012 0x8240aa861e8053 0x89c22e8029040e))))) (q (q (w 0xa201cc00b00ea 0xe41ee83df0c3e 0x1d3a014c00b00ea 0x24042805302be) (w 0xc24007861f0da6 0x187c35983bb03a6 0xe6005812f07ba 0x57c021803d0059)) (q (w 0x24160808506da 0x1acc35386d3025e 0x1d4193800b0c3e 0x74c1ee8039055a) (w 0xa41dd807500ca 0x2d8016 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,121510666289266),(1,1302685),(2,33),(3,1053958324973297819),(5,16644522015),(6,1058462474624950414),(7,1794195),(9,27807470711069401197789198),(11,420),(12,15436529703),(13,1139547610426335346),(14,1532018),(15,9298140900135176921119),(16,129208119517298),(17,14698537099),(18,129208119640178),(19,562982392705581081),(20,626468692793628384406884581407),(21,120408805294214),(22,42041561740126180012360535775790759967),(25,5801051413295752063833925782552594),(26,2515315931222800982374100112769055),(29,1058466873409659014),(31,1117021915707818015),(34,114363102224523),(35,213860313350159),(38,1117019165250994208),(39,12483739679),(42,932332544376119446),(46,2454396891008091227285190986686487),(47,1302675),(48,1058472920723415154),(52,127558852468871),(55,1058460275534192779),(58,981897980946939935),(59,9297870667658014490654),(61,1585335793613381664),(62,1117006519255433247),(63,15200680110124760825881),(64,2535496812815502463638672098082826),(65,623969538125568019539123453966),(66,990912327967809675),(72,1058459721953034354),(74,193528072994848),(75,126456051466262),(76,1058472916696588402),(77,950359589014364275),(79,542281213413422642102381314079),(80,981853442203189279),(93,1892559),(102,1139539913039536242),(103,1020100375583138360922072154137),(104,1288047087694594062),(105,4026990624),(106,68725584298016),(107,1504245711217672223),(109,9298217483321558556807),(110,37480943641132247355310118),(114,102266796138547),(122,27202970889757340920266758),(126,139104932823154),(128,1139547609553813618),(130,990912328639144093),(131,1288072926284996630),(133,102265050824736),(137,43435876941838),(138,12323479003402854776846),(143,139100906021032),(145,28589382844431),(147,179771359182854),(148,409868250168680467),(149,1139547608681250930),(157,17594266599438),(165,128650578813027),(166,623978000680317485920161103886),(176,3309620),(189,136904634196121),(197,1819512527466618890),(198,432),(203,416),(204,1139539913509404845),(207,428),(224,558479892791328796),(226,424),(236,32438948806682),(242,128108541395150),(256,17594266632214),(274,139104932520117),(277,68723436568618),(278,136904701190297),(285,517972787932479526),(303,58827899101234),(305,9335174026808475754610),(316,32989308600346),(318,139102919499930),(337,517946946456313882),(338,128657693171867),(370,113813212414094),(392,68726725247035),(402,14698569842),(404,14161174642),(410,14020088505352482938909),(425,58827831918618),(430,1121530463070601422),(431,1139547609620979900),(434,1585333594590093344),(441,1040453024655581298),(454,1121530463137849554),(459,68727262109756),(460,1139547610627408053),(461,7505377955900374533739094030622775),(463,708177872841491411418101317646),(464,43432857034774),(468,119859249930267),(469,13208990254245236752422),(474,129208120270962),(476,15436898419),(477,15705333875),(479,851282596570955932),(485,58827899101210),(486,571996609321662447126827810930),(496,43432857034778),(498,1062978718434410635),(508,136904768413849),(513,59930497876020),(517,1058458625931436205),(518,1139547610090717298),(519,138554371711148),(522,616564261504849560192244039702),(524,986399382491603083),(526,1053963273782313099),(527,940872212183331222551353827383),(531,139104933027954),(538,13651153627726985224245),(539,819742001720664094),(540,136903493369970),(541,1666466566462398514),(570,213856219643910),(571,96716242429103264021815302),(573,3178548),(574,13824679951),(575,222652312666118),(578,3449143),(579,13825720335),(580,3514655),(584,3186971),(588,1058470171944542394),(591,8707921659766699933834),(601,56628540162062),(602,3547439),(608,1139547607003398258),(609,3416379),(610,129207784136843),(612,3547447),(613,102265185861659),(615,1612345298024710199),(616,26038706231),(621,3547457),(622,463914196288331787),(625,8634112154473641828406),(629,1139539913509396685),(632,3514703),(636,127008224387187),(643,8707921672962785788108),(647,3449191),(648,1139547610090455154),(652,3481963),(659,3416435),(660,3449203),(668,14698070130),(679,127007687368839),(688,139104932503705),(746,3383583),(748,10551947470165694996502),(749,129206509478030),(753,413),(759,3481959),(765,3547423),(774,1396182408629731366),(783,139103053766856),(789,8633787858466026315806),(794,127007821758663),(795,13893034119),(796,481913750316793862),(812,10403102867),(818,1139539913039519898),(819,1139539912234213546),(829,1441220603993653277),(833,1139539913509298381),(840,68725584363552),(842,1135036313882042570),(854,1058466322848104590),(855,1135036313881903306),(858,9335174027361318961352),(860,1058466873409265803),(861,16711614581),(869,136904701657289),(870,15503794326),(873,127008761110663),(874,15503401095),(879,2957364),(884,1058466873409495179),(891,120960977158219),(892,121510733349021),(895,136904768807138),(896,15503646855),(898,1441220604195176480),(901,1058466873409249419),(905,139104932905173),(908,119860660609139),(922,16912711773),(928,13892763783),(930,1824007878944710662),(939,11437499272096421175334),(941,1062978719843827884),(983,1751930493697449994),(991,13208409245362749341734),(997,1117005969499996217),(1000,13208386729564038815799),(1002,15704997931),(1005,9298140900131283918875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2524214,get4 s2524214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2524214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x132c009c0130ae1 0xeec01686fe8073 0x532014c00b0052 0x20a016c3710df2) (w 0xaa01ec4cb0e6a 0xb401e80850e02 0x1941ee83e7025e 0x10b4067402d8016)) (q (w 0x82c083845b0baa 0xa2436683d10152 0xa541f383710df2 0x157c01e870b0832) (w 0x2416583f900ca 0xf9c097800f0b9a 0xa4016800b00d2 0x1be401c402d80ea))) (q (q (w 0x4a01cc12f06e2 0x4e09784cb0e6a 0x20201ec6d30055 0x21401e40418156) (w 0xf741dd80390026 0xa401680650016 0x1fa009c0750b42 0xbc02081070baa)) (q (w 0xeec2e6803d0abe 0xa4016801307f2 0x16b42d080750016 0xc941b9809e8027) (w 0xa420e802a8053 0x4c03083250a9e 0x11da009c0750b42 0xf841d0855f015a)))) (q (q (q (w 0x2c2f184d502f6 0x4e2d680130b42 0xa6192842706b9 0x1052016c013009d) (w 0xd14054816b062e 0xf7414486cd07a2 0x116408d83be805f 0x9f418f83410812)) (q (w 0xa0435a844506be 0x13ac36580398c3e 0x10b418b838c807b 0x1bda020c4170836) (w 0xa0c14480d70c3e 0xd2c18f86348087 0xca40e640498692 0xca027c40d0a22))) (q (q (w 0x804244808903ae 0xce0cf83530796 0x2cc05881270509 0xdc23f818a80a3) (w 0x2c405981310966 0x14e1bf8334806f 0xdfc12686bb08c9 0x160a02bc5e30a7a)) (q (w 0xc085400b8016 0x14005821b00c3 0x10ec0f240638b96 0x2033c45d08b2) (w 0x9b2000c0fd0052 0x1c4c140402983e6 0x1ae34180698e32 0x1b603183b90932))))) (q (q (q (q (w 0x1bc00680710011 0x10e41b8805f012a 0x1404014806d01fa 0x19a006c0630bc6) (w 0x640728757042a 0x63426481f30b42 0x3400080170a52 0xea000c00500c6)) (q (w 0x3616280db0d2a 0x7cc24c801f0b05 0x160a00fc3b90002 0x15200fc01f005a) (w 0xa8c2af80a901be 0x64125802703fe 0x6dc00081f30b9a 0xee0c684c90b42))) (q (q (w 0xc44029837701e5 0x85c2488403010e 0x7fc03d84dd0546 0x16b4125870509a2) (w 0xec2e685bf0032 0x14f4264801f025e 0x6340db84d50a02 0xf9c0f985a10bc6)) (q (w 0x24200fc0050002 0x2f429c403b8152 0x42e680270abe 0x7e2d08029003e) (w 0xddc199829b083d 0x16dc1cb80d50d22 0x13542e6824b0e0a 0x168400f85e30a7a)))) (q (q (q (w 0x2ec000c0050002 0xfc0308582803f 0x142e5821b0002 0x9404c83cc804f) (w 0xe2010c3b50042 0x960008027005e 0xafc23886b9093d 0x92017c407070a)) (q (w 0x4013803d075a 0x182012c029005e 0xa042228459042a 0xb9c0cc402f880e) (w 0xbc3ad83f70a0e 0x401484f90176 0x102012c025004e 0x5c29485a1036e))) (q (q (w 0x941d680270002 0x15c2b84025800a 0x34c2c182150006 0x16842e6824b005a) (w 0x140138025003e 0x160c00f802c804b 0x7cc00080250042 0x52c2df4001800a)) (q (w 0x9240018570803f 0x40db85c304be 0xe62001c5a10052 0x7cc288804f03c6) (w 0x402010c0030002 0xedc001801b0176 0xe03180010042 0xc423a80110755)))))) (q (q (q (q (q (w 0x9e42688215036a 0x92c38284b30456 0x16fc2e687d50032 0x178c00b84d50a1e) (w 0x18c00185a103e6 0x2ec2d640118002 0x7d40d4847b008e 0x34c25a81ad036a)) (q (w 0x1f54125818d0456 0xc2d080110b9a 0x702000c0050002 0x1b7c1ed4003835e) (w 0x34c00181f88023 0x164a001c18d0992 0x9ac005401b8002 0x1264035800b8036))) (q (q (w 0x2842e640218772 0x842c183b90932 0x98c26040218b42 0x127a012c0fd0722) (w 0xbb4203812b008a 0x10e401286670576 0x9b411280cd01fa 0xaa012c0210016)) (q (w 0xea013c6370046 0xe7c2dd85d900b2 0x160c0cf80a10912 0x1684012826d004e) (w 0x8600280bb0042 0x8c13686370055 0xea401a823e8047 0x130c3ea85c3003e)))) (q (q (q (w 0x84005844b032e 0x1682012c0230b42 0x8c2c180250142 0x1f541d481d88047) (w 0x16841db85110356 0x170a005c00b004e 0x28400587db0066 0x9b400080270b42)) (q (w 0x2ec2c180230042 0x9ac00d400b800a 0x15da005c00b0037 0x60058001005a) (w 0x400580130b05 0x8cc000c0050036 0x4e00e80008017 0x200dc18f0001))) (q (q (w 0x90c000401d8326 0x8e13380008043 0x2012c2690001 0x41400040278dd2) (w 0xae20580008053 0x2016c00b01e9 0x2c01b4001823e 0xe0058002805f)) (q (w 0x22404584e30835 0x1f4026400b8162 0xbc06840318b06 0x14018402f8276) (w 0x1a0c35680688063 0x12240178059090e 0x160c01883b9033e 0xce1f385bf0b26))))) (q (q (q (q (w 0x2c059824f0c71 0xe6c001809701a6 0x8ec29385ef01ba 0x7c2e18197038a) (w 0x164c2df80190066 0xc4225845f0b06 0x6bc10b81f88007 0xaa409481228017)) (q (w 0x342ed85b70d5e 0xf9c0178059090e 0x7c3df400d8b06 0x17bc242800b001a) (w 0x67c0e280170912 0xc2c985bf0032 0x14018844b0772 0x11ec3d781fc8007))) (q (q (w 0x5c24287cb0016 0x142006c05b00ca 0x196400440198532 0x80405484c50e82) (w 0xee4068848701be 0x67c244800301be 0x641e1402f8b06 0x7142f7801f099e)) (q (w 0x34402d85bf02de 0x6606f83e10402 0xbc0cf84890006 0x105c0dc8638803f) (w 0x10d42598011085e 0x8ec14c80170a52 0x7142f787d102de 0xb4c01480768063)))) (q (q (q (w 0xc2402582a5000e 0x10dc00a81fc800f 0x10d424280110062 0x8ec14c80170a52) (w 0x7142f787d102de 0xb9400383048053 0x68c1f84007860e 0x164003857b05ee)) (q (w 0x161c31585190052 0x160411d8283038a 0xc00f857f02de 0x37411d4007805e) (w 0x6342fd8018803f 0x6e400a847e8033 0x4410d860d03fa 0x634264800b02c2))) (q (q (w 0x1f4414c801f0312 0x5bc11d80170a1e 0x117c00c857f0b02 0x164c0178003000e) (w 0xc05d847c8007 0x2e0d2800c800f 0xd2c14180430229 0x2a40cf84f10b5a)) (q (w 0x6342fd80d101be 0xc003813b0176 0x199402440078b06 0x44c1b2805d0b6e) (w 0x2a41f080df0b96 0x178c09d85ad0a02 0x2c00180070b06 0x6c010400b8b06))))))) (q (q (q (w 0xd2404d800102d2 0x37c2af8561045a 0x17ec05480af01a2 0x160c003818d0276) (w 0x6243800b0006 0x164c00080bb0005 0x103c00e83e48003 0x2415f802b004e)) (q (w 0x3c2af86d50092 0x1e09d80a9015e 0x142c0b083b10869 0x3442e685b70e8a) (w 0x4ec2fd85290166 0xef4003818d002e 0x160c001800107ce 0x85c33d4007890e))) (q (q (w 0xabc3d7802d08f6 0xd2c14180d70566 0x2cc05880a90b86 0x173406884db09e2) (w 0x63409d819f0912 0x121c2d68001000e 0x164c00180bb0b06 0x4c01280050046)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h32 h55 h59 h61 h95 h96 h97 h107 h108 h112 h120
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3914 u8 8) u56 56) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have good : Claims4 f s2524214 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u95 Z1368 95),Z2761,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R u72 Z404 72) u88 88),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3327,(R (R u72 Z404 72) u88 88)⟩,⟨Z652,(R Z2006 u111 111),Z3758,Z652⟩,⟨(R u82 Z1012 82),Z2361,Z3976,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1407 32),Z2948,(R u65 Z128 65)⟩,⟨Z497,(R u98 Z1828 98),Z3465,Z497⟩,⟨Z715,(R u107 Z2093 107),Z3817,Z715⟩,⟨(R u24 (R u23 Z1130 23) 24),(R u63 Z2402 63),(R (R Z4061 u56 56) u120 120),(R u24 (R u23 Z1130 23) 24)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1473 u31 31) u61 61),Z2995,(R u65 Z227 65)⟩,⟨(R u107 Z548 107),Z1887,Z3574,(R u107 Z548 107)⟩,⟨(R u95 Z767 95),(R Z2166 u108 108),Z3875,(R u95 Z767 95)⟩,⟨(R Z1260 u17 17),(R (R Z2615 u55 55) u59 59),Z4157,(R Z1260 u17 17)⟩⟩,⟨⟨(R u23 Z317 23),Z1545,(R (R Z3198 u61 61) u64 64),(R u23 Z317 23)⟩,⟨Z621,(R u34 Z1918 34),Z3635,Z621⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R Z2302 u61 61),Z3938,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩,⟨(R u82 Z1316 82),Z2693,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u95 Z1373 95),Z2788,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z420 1),(R u107 Z1780 107),Z3337,(R u1 Z420 1)⟩,⟨Z659,Z2011,Z3764,Z659⟩,⟨(R u23 Z1039 23),Z2365,Z4034,(R u23 Z1039 23)⟩⟩,⟨⟨(R u72 Z184 72),Z1430,(R (R Z2961 u123 123) u125 125),(R u72 Z184 72)⟩,⟨Z512,Z1852,Z3493,Z512⟩,⟨Z720,(R u107 Z2106 107),Z3837,Z720⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R u48 Z2459 48) u64 64),Z4108,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1503 32),(R Z3017 u114 114),(R u65 Z237 65)⟩,⟨(R u107 Z557 107),Z1894,Z3579,(R u107 Z557 107)⟩,⟨(R u32 Z780 32),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3883,(R u32 Z780 32)⟩,⟨Z1277,Z2623,(R (R Z4162 u56 56) u120 120),Z1277⟩⟩,⟨⟨(R u72 Z330 72),(R u127 (R u95 Z1595 95) 127),Z3220,(R u72 Z330 72)⟩,⟨Z631,(R u98 Z1937 98),Z3668,Z631⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2323 u111 111) u125 125),Z3945,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1328 82),Z2706,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u95 Z1384 95),Z2912,(R u1 Z101 1)⟩,⟨(R u1 Z426 1),(R u107 Z1792 107),Z3441,(R u1 Z426 1)⟩,⟨Z671,(R u72 Z2041 72),Z3789,Z671⟩,⟨Z1059,(R Z2377 u112 112),Z4045,Z1059⟩⟩,⟨⟨(R u1 Z205 1),(R Z1442 u96 96),Z2968,(R u1 Z205 1)⟩,⟨Z524,Z1867,Z3524,Z524⟩,⟨Z735,(R u34 Z2125 34),Z3854,Z735⟩,⟨Z1242,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4112,Z1242⟩⟩,⟨⟨(R u72 Z275 72),(R u32 Z1513 32),(R (R Z3093 u59 59) u64 64),(R u72 Z275 72)⟩,⟨Z597,(R Z1901 u97 97),Z3602,Z597⟩,⟨(R u32 Z789 32),(R u48 Z2236 48),Z3918,(R u32 Z789 32)⟩,⟨(R Z1285 u81 81),(R (R Z2645 u119 119) u123 123),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z344,(R u32 Z1618 32),(R (R Z3227 u125 125) u128 128),Z344⟩,⟨Z639,(R u98 Z1944 98),Z3686,Z639⟩,⟨(R (R Z941 u17 17) u20 20),Z2329,(R (R Z3957 u56 56) u120 120),(R (R Z941 u17 17) u20 20)⟩,⟨(R u82 Z1334 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u32 Z1400 32),(R (R Z2935 u59 59) u61 61),(R u65 Z116 65)⟩,⟨(R u65 Z450 65),(R u34 Z1802 34),Z3460,(R u65 Z450 65)⟩,⟨Z702,Z2074,Z3806,Z702⟩,⟨(R u82 Z1107 82),(R u63 (R u48 Z2390 48) 63),Z4053,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1464,(R Z2989 u50 50),(R u1 Z212 1)⟩,⟨(R u107 Z542 107),Z1880,Z3559,(R u107 Z542 107)⟩,⟨(R Z750 u31 31),(R u98 Z2151 98),Z3866,(R Z750 u31 31)⟩,⟨Z1251,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4131,Z1251⟩⟩,⟨⟨Z300,Z1533,(R (R (R Z3120 u108 108) u123 123) u128 128),Z300⟩,⟨(R Z615 u108 108),(R u34 Z1910 34),Z3618,(R Z615 u108 108)⟩,⟨(R u72 Z805 72),Z2276,Z3928,(R u72 Z805 72)⟩,⟨(R u18 Z1297 18),(R (R (R Z2670 u20 20) u50 50) u56 56),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3319,(R (R u72 Z400 72) u88 88)⟩,⟨Z646,(R Z1979 u55 55),Z3733,Z646⟩,⟨(R u82 Z998 82),(R u48 Z2333 48),Z3965,(R u82 Z998 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1369,(R (R (R Z2776 u22 22) u50 50) u56 56),(R u65 Z24 65)⟩,⟨(R (R u72 Z405 72) u88 88),Z1746,Z3328,(R (R u72 Z405 72) u88 88)⟩,⟨Z653,(R (R Z2008 u111 111) u119 119),Z3760,Z653⟩,⟨Z1023,Z2362,(R (R Z3977 u56 56) u120 120),Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1413 32),Z2958,(R u65 Z129 65)⟩,⟨Z498,(R u98 Z1837 98),Z3467,Z498⟩,⟨Z717,(R u107 Z2094 107),Z3823,Z717⟩,⟨(R u24 (R u23 Z1132 23) 24),(R u48 Z2446 48),Z4063,(R u24 (R u23 Z1132 23) 24)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1498 u125 125),Z2997,(R u65 Z231 65)⟩,⟨(R u107 Z551 107),Z1888,Z3575,(R u107 Z551 107)⟩,⟨(R Z772 u111 111),(R u107 Z2211 107),Z3880,(R Z772 u111 111)⟩,⟨Z1265,(R (R Z2616 u55 55) u59 59),(R (R Z4158 u56 56) u120 120),Z1265⟩⟩,⟨⟨(R u23 Z319 23),Z1546,(R (R Z3199 u61 61) u64 64),(R u23 Z319 23)⟩,⟨Z622,(R u34 Z1924 34),Z3639,Z622⟩,⟨(R u82 Z906 82),Z2309,Z3939,(R u82 Z906 82)⟩,⟨(R u82 Z1319 82),(R (R Z2696 u114 114) u120 120),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z88,Z1375,Z2789,Z88⟩,⟨(R u1 Z421 1),(R u107 Z1781 107),Z3339,(R u1 Z421 1)⟩,⟨Z663,(R u48 Z2013 48),Z3773,Z663⟩,⟨(R (R Z1048 u17 17) u22 22),Z2374,Z4038,(R (R Z1048 u17 17) u22 22)⟩⟩,⟨⟨(R u72 Z185 72),Z1436,(R (R Z2964 u123 123) u125 125),(R u72 Z185 72)⟩,⟨Z513,Z1854,Z3495,Z513⟩,⟨Z721,Z2109,Z3847,Z721⟩,⟨Z1235,(R (R u48 Z2460 48) u64 64),Z4109,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1504 32),Z3071,(R u65 Z238 65)⟩,⟨(R u107 Z558 107),Z1898,Z3589,(R u107 Z558 107)⟩,⟨(R u32 Z783 32),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3884,(R u32 Z783 32)⟩,⟨Z1280,Z2630,(R (R Z4163 u56 56) u120 120),Z1280⟩⟩,⟨⟨(R u72 Z331 72),(R u127 (R u95 Z1598 95) 127),(R (R Z3224 u125 125) u128 128),(R u72 Z331 72)⟩,⟨Z632,(R u98 Z1938 98),Z3670,Z632⟩,⟨Z917,(R (R Z2325 u111 111) u125 125),Z3949,Z917⟩,⟨(R u82 Z1329 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1391 u123 123),Z2922,(R u1 Z102 1)⟩,⟨(R u65 Z443 65),(R Z1795 u97 97),Z3445,(R u65 Z443 65)⟩,⟨Z694,(R u72 Z2044 72),Z3792,Z694⟩,⟨Z1069,(R Z2378 u112 112),(R (R Z4046 u56 56) u120 120),Z1069⟩⟩,⟨⟨(R u1 Z206 1),Z1447,Z2969,(R u1 Z206 1)⟩,⟨Z529,Z1868,Z3540,Z529⟩,⟨(R Z747 u31 31),(R u34 Z2131 34),Z3858,(R Z747 u31 31)⟩,⟨Z1245,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4113,Z1245⟩⟩,⟨⟨(R u72 Z277 72),(R u32 Z1516 32),(R (R Z3094 u59 59) u64 64),(R u72 Z277 72)⟩,⟨Z599,(R Z1903 u97 97),Z3613,Z599⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2240 48),Z3919,(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1286 u81 81),(R (R Z2646 u119 119) u123 123),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u72 Z380 72),(R u32 (R u24 Z1620 24) 32),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u72 Z380 72)⟩,⟨Z640,(R u98 Z1948 98),Z3688,Z640⟩,⟨Z952,(R u48 Z2330 48),Z3959,Z952⟩,⟨Z1341,Z2732,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1401 32),(R (R Z2938 u59 59) u61 61),(R u65 Z118 65)⟩,⟨(R u65 Z452 65),(R u34 Z1810 34),Z3462,(R u65 Z452 65)⟩,⟨Z703,Z2083,Z3810,Z703⟩,⟨(R u82 Z1109 82),(R u63 (R u48 Z2392 48) 63),Z4055,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1469 u31 31) u61 61),(R Z2991 u50 50),(R u65 Z221 65)⟩,⟨Z543,Z1881,Z3560,Z543⟩,⟨(R u95 Z753 95),(R u98 Z2152 98),Z3868,(R u95 Z753 95)⟩,⟨Z1254,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4132,Z1254⟩⟩,⟨⟨(R u23 Z314 23),Z1534,(R (R Z3121 u108 108) u123 123),(R u23 Z314 23)⟩,⟨(R Z616 u108 108),(R u34 Z1911 34),Z3619,(R Z616 u108 108)⟩,⟨(R u72 Z808 72),(R Z2297 u61 61),Z3930,(R u72 Z808 72)⟩,⟨(R u18 Z1302 18),(R (R (R Z2673 u20 20) u50 50) u56 56),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R u72 Z401 72),(R u98 Z1735 98),Z3321,(R u72 Z401 72)⟩,⟨Z648,(R Z1982 u55 55),Z3735,Z648⟩,⟨(R u82 Z1000 82),(R u48 Z2341 48),Z3969,(R u82 Z1000 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2750 u119 119) u125 125),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1370,(R (R (R Z2779 u22 22) u50 50) u56 56),(R u65 Z25 65)⟩,⟨Z406,(R (R Z1768 u33 33) u43 43),Z3333,Z406⟩,⟨Z654,(R (R Z2009 u111 111) u119 119),Z3762,Z654⟩,⟨(R u23 Z1037 23),Z2363,Z3979,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z130 65),Z1424,(R (R Z2959 u123 123) u125 125),(R u65 Z130 65)⟩,⟨(R Z509 u66 66),(R u98 Z1838 98),Z3488,(R Z509 u66 66)⟩,⟨Z718,(R u107 Z2102 107),Z3830,Z718⟩,⟨(R u24 (R u23 Z1135 23) 24),(R (R u48 Z2456 48) u64 64),Z4064,(R u24 (R u23 Z1135 23) 24)⟩⟩,⟨⟨(R u65 Z232 65),Z1500,Z3003,(R u65 Z232 65)⟩,⟨(R u107 Z554 107),Z1892,Z3577,(R u107 Z554 107)⟩,⟨Z777,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3881,Z777⟩,⟨Z1268,(R (R Z2619 u55 55) u59 59),Z4160,Z1268⟩⟩,⟨⟨(R u23 Z320 23),(R Z1547 u96 96),(R (R Z3200 u61 61) u64 64),(R u23 Z320 23)⟩,⟨Z628,(R u98 Z1932 98),Z3641,Z628⟩,⟨(R u82 Z907 82),Z2311,Z3940,(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),(R (R Z2699 u114 114) u120 120),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 Z1379 95),(R (R Z2802 u114 114) u120 120),(R u1 Z99 1)⟩,⟨(R u1 Z423 1),(R u107 Z1789 107),Z3341,(R u1 Z423 1)⟩,⟨Z664,(R u48 Z2016 48),Z3774,Z664⟩,⟨Z1057,Z2375,Z4040,Z1057⟩⟩,⟨⟨(R Z191 u66 66),Z1440,Z2965,(R Z191 u66 66)⟩,⟨Z517,Z1860,Z3496,Z517⟩,⟨Z722,(R Z2115 u97 97),Z3848,Z722⟩,⟨Z1236,Z2488,(R (R Z4110 u56 56) u120 120),Z1236⟩⟩,⟨⟨(R u65 Z239 65),Z1510,Z3087,(R u65 Z239 65)⟩,⟨Z559,(R Z1899 u97 97),Z3591,Z559⟩,⟨(R u48 Z784 48),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3885,(R u48 Z784 48)⟩,⟨(R Z1282 u81 81),(R (R Z2641 u119 119) u123 123),(R (R Z4164 u56 56) u120 120),(R Z1282 u81 81)⟩⟩,⟨⟨(R u72 Z335 72),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z3225 u125 125) u128 128),(R u72 Z335 72)⟩,⟨Z633,(R u98 Z1942 98),Z3680,Z633⟩,⟨(R u23 Z934 23),(R (R Z2326 u111 111) u125 125),Z3951,(R u23 Z934 23)⟩,⟨(R u82 Z1331 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1394,(R (R Z2933 u59 59) u61 61),(R u1 Z103 1)⟩,⟨(R u65 Z446 65),Z1799,Z3451,(R u65 Z446 65)⟩,⟨Z695,(R (R Z2058 u112 112) u120 120),Z3800,Z695⟩,⟨(R (R Z1070 u81 81) u87 87),(R Z2379 u112 112),Z4048,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z207 1),Z1452,Z2972,(R u1 Z207 1)⟩,⟨(R Z536 u43 43),(R Z1875 u33 33),Z3543,(R Z536 u43 43)⟩,⟨(R Z748 u31 31),(R u34 Z2132 34),Z3860,(R Z748 u31 31)⟩,⟨Z1247,Z2525,Z4127,Z1247⟩⟩,⟨⟨(R u72 Z287 72),(R Z1525 u22 22),(R (R Z3096 u59 59) u64 64),(R u72 Z287 72)⟩,⟨(R Z613 u108 108),Z1905,Z3614,(R Z613 u108 108)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2241 48),Z3923,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u18 Z1290 18),Z2647,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u72 Z383 72),(R u32 (R u24 Z1623 24) 32),Z3317,(R u72 Z383 72)⟩,⟨Z643,(R u98 Z1949 98),Z3692,Z643⟩,⟨Z963,(R u48 Z2331 48),Z3960,Z963⟩,⟨Z1343,Z2733,Z1343,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1404,Z2946,(R u65 Z125 65)⟩,⟨Z455,(R u34 Z1813 34),Z3463,Z455⟩,⟨Z706,(R (R Z2088 u33 33) u43 43),Z3813,Z706⟩,⟨(R u82 Z1120 82),(R u63 Z2396 63),Z4059,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1470 u31 31) u61 61),Z2992,(R u65 Z225 65)⟩,⟨(R u107 Z545 107),Z1882,Z3561,(R u107 Z545 107)⟩,⟨(R u95 Z756 95),(R u98 Z2160 98),Z3873,(R u95 Z756 95)⟩,⟨(R Z1256 u17 17),Z2594,Z4153,(R Z1256 u17 17)⟩⟩,⟨⟨Z315,Z1535,(R (R (R Z3122 u108 108) u123 123) u128 128),Z315⟩,⟨(R Z617 u108 108),(R u34 Z1916 34),Z3620,(R Z617 u108 108)⟩,⟨(R u72 Z814 72),(R Z2299 u61 61),Z3935,(R u72 Z814 72)⟩,⟨(R u18 Z1303 18),Z2681,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R u98 Z1736 98),Z3324,(R (R u72 Z402 72) u88 88)⟩,⟨Z650,(R Z1984 u55 55),Z3739,Z650⟩,⟨(R u82 Z1010 82),(R u48 Z2343 48),Z3971,(R u82 Z1010 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u95 Z1372 95),Z2787,(R u65 Z28 65)⟩,⟨(R u1 Z417 1),(R u107 Z1777 107),Z3335,(R u1 Z417 1)⟩,⟨Z657,(R (R Z2010 u111 111) u119 119),Z3763,Z657⟩,⟨(R u23 Z1038 23),Z2364,Z3980,(R u23 Z1038 23)⟩⟩,⟨⟨(R u72 Z172 72),Z1429,(R (R Z2960 u123 123) u125 125),(R u72 Z172 72)⟩,⟨(R Z510 u66 66),(R u98 Z1841 98),Z3491,(R Z510 u66 66)⟩,⟨Z719,(R u107 Z2103 107),Z3835,Z719⟩,⟨(R u23 Z1141 23),(R (R u48 Z2458 48) u64 64),Z4104,(R u23 Z1141 23)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1501 32),Z3004,(R u65 Z233 65)⟩,⟨(R u107 Z556 107),Z1893,Z3578,(R u107 Z556 107)⟩,⟨Z778,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3882,Z778⟩,⟨Z1271,(R (R Z2620 u55 55) u59 59),Z4161,Z1271⟩⟩,⟨⟨(R u72 Z328 72),(R u127 (R u95 Z1592 95) 127),(R (R Z3201 u61 61) u64 64),(R u72 Z328 72)⟩,⟨Z630,(R u98 Z1936 98),Z3644,Z630⟩,⟨(R u82 Z910 82),Z2320,Z3944,(R u82 Z910 82)⟩,⟨(R u82 Z1325 82),Z2700,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1381,(R (R Z2805 u114 114) u120 120),(R u1 Z100 1)⟩,⟨(R u1 Z424 1),(R u107 Z1790 107),Z3424,(R u1 Z424 1)⟩,⟨Z665,(R (R Z2034 u8 8) u56 56),Z3787,Z665⟩,⟨Z1058,(R Z2376 u112 112),Z4044,Z1058⟩⟩,⟨⟨Z194,(R Z1441 u96 96),Z2966,Z194⟩,⟨Z518,Z1866,Z3500,Z518⟩,⟨Z724,Z2117,Z3849,Z724⟩,⟨Z1239,Z2499,Z4111,Z1239⟩⟩,⟨⟨Z244,(R u32 Z1512 32),(R (R Z3092 u59 59) u64 64),Z244⟩,⟨Z594,(R Z1900 u97 97),Z3596,Z594⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2235 48),Z3886,(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1283 u81 81),(R (R Z2642 u119 119) u123 123),Z4167,(R Z1283 u81 81)⟩⟩,⟨⟨Z341,(R u32 (R u24 Z1617 24) 32),(R (R Z3226 u125 125) u128 128),Z341⟩,⟨Z634,(R u98 Z1943 98),Z3684,Z634⟩,⟨(R u23 Z935 23),(R (R Z2328 u111 111) u125 125),Z3956,(R u23 Z935 23)⟩,⟨(R u82 Z1332 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1395 32),(R (R Z2934 u59 59) u61 61),(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R u34 Z1801 34),Z3452,(R u65 Z447 65)⟩,⟨Z701,Z2064,Z3803,Z701⟩,⟨(R (R Z1072 u81 81) u87 87),(R u63 (R u48 Z2385 48) 63),Z4049,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z211 1),Z1453,Z2978,(R u1 Z211 1)⟩,⟨Z539,(R Z1877 u33 33),Z3553,Z539⟩,⟨(R Z749 u31 31),(R u98 Z2148 98),Z3861,(R Z749 u31 31)⟩,⟨Z1248,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4129 u56 56) u120 120),Z1248⟩⟩,⟨⟨(R u72 Z288 72),Z1532,(R (R (R Z3118 u108 108) u123 123) u128 128),(R u72 Z288 72)⟩,⟨(R Z614 u108 108),(R u34 Z1906 34),Z3616,(R Z614 u108 108)⟩,⟨Z804,(R u48 Z2242 48),Z3924,Z804⟩,⟨(R u18 Z1293 18),Z2655,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u72 Z384 72),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3318,(R u72 Z384 72)⟩,⟨Z645,Z1971,Z3697,Z645⟩,⟨(R (R Z964 u81 81) u87 87),(R u48 Z2332 48),Z3964,(R (R Z964 u81 81) u87 87)⟩,⟨Z1344,(R (R Z2747 u119 119) u125 125),Z1344,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z1406 32),Z2947,(R u65 Z127 65)⟩,⟨Z486,(R u98 Z1826 98),Z3464,Z486⟩,⟨Z713,(R u107 Z2091 107),Z3816,Z713⟩,⟨(R u82 Z1121 82),(R u63 Z2398 63),Z4060,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1471 u31 31) u61 61),Z2994,(R u65 Z226 65)⟩,⟨(R u107 Z547 107),Z1886,Z3572,(R u107 Z547 107)⟩,⟨(R u95 Z758 95),(R u98 Z2161 98),Z3874,(R u95 Z758 95)⟩,⟨(R Z1259 u17 17),Z2610,(R (R Z4154 u56 56) u120 120),(R Z1259 u17 17)⟩⟩,⟨⟨(R u23 Z316 23),Z1536,Z3177,(R u23 Z316 23)⟩,⟨Z618,(R u34 Z1917 34),Z3632,Z618⟩,⟨(R (R Z826 u96 96) u112 112),(R Z2300 u61 61),(R (R Z3936 u56 56) u120 120),(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1306 18),Z2682,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R u98 Z1739 98),Z3325,(R (R u72 Z403 72) u88 88)⟩,⟨Z651,(R (R Z2005 u111 111) u119 119),Z3756,Z651⟩,⟨(R u82 Z1011 82),(R u48 Z2345 48),Z3975,(R u82 Z1011 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2753,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
