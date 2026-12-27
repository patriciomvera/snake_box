import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342629) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 14027399313) (lf 3440943)) (node (lf 1187857) (lf 12148170901) (lf 14564384981) (lf 3506535)) (node (lf 120409073868939) (lf 4094124061) (lf 1908965) (lf 10200834072)) (node (lf 56628540137479) (lf 1035937878814244998) (lf 1666395641519816754) (lf 11677769774))) (node (node (node (lf 4764917767) (lf 983152) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 133604958691475) (lf 3375425)) (node (lf 12013707411) (lf 101167352135846) (lf 121510733439179) (lf 3539313)) (node (lf 10738679950) (lf 4228341807) (lf 1908841) (lf 10469269532)) (node (lf 3825541159) (lf 14564270217) (lf 8121131093) (lf 12214730806))) (node (node (lf 2885902347) (lf 32439284441139) (lf 14832804051) (lf 3359055)) (node (lf 47832446984199) (lf 3825541145) (lf 14832853149) (lf 3187075)) (node (lf 1319065) (lf 581699) (lf 1630362445917470794) (lf 11677319203)) (node (lf 58827831877675) (lf 6241755211) (lf 208914994790492) (lf 14630469699))) (node (node (lf 112711552868493) (lf 133602945163411) (lf 12617996333166656798742) (lf 3359067)) (node (lf 50031738707979) (lf 11584834534455804051498) (lf 120960776274080) (lf 85771570872336)) (node (lf 1384611) (lf 1745101) (lf 7584194605) (lf 15435874339)) (node (lf 6862972516324592599178) (lf 6376005707) (lf 3547567) (lf 14362124374)))) (node (node (node (node (lf 1597575) (lf 16241279077) (lf 1597575) (lf 1597575)) (lf 25841409253391) (lf 63227757764691) (lf 3162419)) (node (lf 6493974569610265067656) (lf 16443187381) (lf 119311441666201) (lf 3359083)) (node (lf 51129505521691) (lf 4094124061) (lf 57731273482279) (lf 102264782405656)) (node (lf 127005338443943) (lf 7047028807) (lf 133605898215603) (lf 11677859886))) (node (node (lf 11208351879) (lf 3288719377) (lf 133605361344659) (lf 3506497)) (node (lf 14161436819) (lf 12349530278) (lf 120960977617050) (lf 3473779)) (node (lf 1310862) (lf 4228325425) (lf 66527500755017) (lf 102265050841116)) (node (lf 11879653543) (lf 7181393995) (lf 134705476960436) (lf 13087752250))) (node (node (lf 13624254603) (lf 63225878470707) (lf 16443449557) (lf 3490127)) (node (lf 119307280490633) (lf 101717107974297) (lf 6376087639) (lf 3416479)) (node (lf 10805780625) (lf 1630403) (lf 130307900334283) (lf 12482723875)) (node (lf 90067113590792198824411146) (lf 7315628109) (lf 1711431637323710524) (lf 1876163))) (node (node (lf 1140973575) (lf 8929061900174174208146) (lf 118761685926086) (lf 3490139)) (node (lf 14698127515) (lf 103916399648939) (lf 106994141352965631956762658) (lf 102264245534736)) (node (lf 1482921) (lf 1630279) (lf 130307430383788) (lf 917539)) (node (lf 1417261) (lf 1504253957957566534) (lf 3293473) (lf 14362214486)))) (node (node (node (node (lf 1335443) (lf 128658296356966) (lf 1335443) (lf 1335443)) (lf 11142112669538808283150) (lf 63228026183699) (lf 3424567)) (node (lf 7674638256168252833928) (lf 1499191) (lf 52233044189267) (lf 3539307)) (node (lf 121506572230805) (lf 103916399665309) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 127005875364007) (lf 14027399367) (lf 1099011914909499570) (lf 12214362166))) (node (node (lf 84122371432583) (lf 3288670225) (lf 1744981) (lf 3195205)) (node (lf 117108525670547) (lf 66524279136309) (lf 6241869909) (lf 3342709)) (node (lf 2214830105) (lf 4094042145) (lf 108807751456828358694338600) (lf 119857237147676)) (node (lf 12416589993) (lf 129207314784459) (lf 66527500640313) (lf 15369453626))) (node (node (lf 11476885643) (lf 92487031319405306755432466) (lf 16443416725) (lf 3277139)) (node (lf 972878685320454292) (lf 101717040857240) (lf 1810649) (lf 3359103)) (node (lf 417827) (lf 630857) (lf 129758144512170) (lf 1597603)) (node (lf 96218878664843) (lf 13758980237) (lf 3187075) (lf 15705071722))) (node (node (lf 9731956875) (lf 7852171315) (lf 1777753) (lf 3514795)) (node (lf 120407060603019) (lf 103366643826858) (lf 8929260084949279064226) (lf 119856431841296)) (node (lf 1876149) (lf 5839052807) (lf 1657386792527921232) (lf 983075)) (node (lf 7315267629) (lf 1712209) (lf 3309861) (lf 15369715802)))) (node (node (node (node (lf 1543626759) (lf 15704391786) (lf 1543626759) (lf 1543626759)) (lf 96768768688294) (lf 133605092925651) (lf 3391803)) (node (lf 5570224147) (lf 11437260579666835947542) (lf 12765570287955625001034) (lf 3408241)) (node (lf 8117414157133615939724) (lf 516155) (lf 127558852821158) (lf 128653061865496)) (node (lf 8486285992611741450374) (lf 14564335817) (lf 8121131123) (lf 12214640694))) (node (node (lf 1138699) (lf 97318524493969) (lf 6241853525) (lf 3342661)) (node (lf 30238247673875) (lf 66524279136297) (lf 6241755165) (lf 3424633)) (node (lf 10805813401) (lf 1441185969645944864) (lf 1925227) (lf 128653330300956)) (node (lf 15637881001) (lf 981896882577490058) (lf 1693419987324829752) (lf 133053390143546))) (node (node (lf 15944059559947) (lf 102816485367955) (lf 48934106488855) (lf 3424599)) (node (lf 50029725442067) (lf 33539064487979) (lf 1777873) (lf 3473791)) (node (lf 1466531) (lf 1745091) (lf 129207784521898) (lf 14631067738)) (node (lf 102816082649227) (lf 15906611405) (lf 3326211) (lf 16241942642))) (node (node (lf 11745239183) (lf 7852236853) (lf 66526426882073) (lf 3359079)) (node (lf 12550627467) (lf 102816283967642) (lf 860261) (lf 9664593936)) (node (lf 56628003282983) (lf 118210990497927) (lf 1990771) (lf 11677491246)) (node (lf 11611234445) (lf 7583965201) (lf 3244331) (lf 133055537627226))))) (node (node (node (node (node (lf 1138823) (lf 15705350250) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 114912656949392) (lf 3457327)) (node (lf 44532435656719) (lf 16443154611) (lf 119311441764505) (lf 3539303)) (node (lf 8043618171440365453450) (lf 499771) (lf 1941733) (lf 10939990040)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 1666395641519685682) (lf 15369355310))) (node (node (node (lf 9597689991) (lf 16241328242) (lf 9597689991) (lf 9597689991)) (lf 3288719405) (lf 133605361377491) (lf 3408193)) (node (lf 14161191059) (lf 101167352135846) (lf 121510733439131) (lf 3359091)) (node (lf 10738679950) (lf 4228309039) (lf 66528037642343) (lf 10940022812)) (node (lf 7046766631) (lf 15638012041) (lf 8121131061) (lf 133053121708086))) (node (node (lf 5033385995) (lf 63225610018867) (lf 16443416787) (lf 3408207)) (node (lf 1253401) (lf 8120639529) (lf 14832803997) (lf 3219847)) (node (lf 1319057) (lf 614467) (lf 1630362445917470762) (lf 11678277678)) (node (lf 32438747488267) (lf 7315497035) (lf 208914994790460) (lf 14631329882))) (node (node (lf 774704907479523466) (lf 133603213598867) (lf 12617996332616565440534) (lf 3391835)) (node (lf 10537361555) (lf 11584834534455804051482) (lf 1859683) (lf 10939924496)) (node (lf 1417379) (lf 1876173) (lf 110016382146554406048989228) (lf 15436374118)) (node (lf 8633859947400709554314) (lf 6376005703) (lf 3383707) (lf 15369683030)))) (node (node (node (node (lf 1204363) (lf 16242221170) (lf 1204363) (lf 1204363)) (lf 11142112670088899674150) (lf 63228026200147) (lf 3277107)) (node (lf 7674566190327676371080) (lf 12685058197) (lf 14564368537) (lf 3391851)) (node (lf 51131384602653) (lf 499765) (lf 1612345848116297798) (lf 10201096216)) (node (lf 100616656707719) (lf 5973352521) (lf 134156727894226) (lf 133052584837166))) (node (node (lf 13355835527) (lf 7583703087) (lf 8043744303020015894674) (lf 3522881)) (node (lf 945853788618653843) (lf 12282380454) (lf 120960977551514) (lf 3506547)) (node (lf 1261710) (lf 4228259873) (lf 66528037642313) (lf 10469531676)) (node (lf 12416524455) (lf 6107521035) (lf 66528306077785) (lf 117660227125306))) (node (node (lf 10403045515) (lf 63225878437907) (lf 14564368533) (lf 3539279)) (node (lf 119309428007049) (lf 101717107875993) (lf 778331) (lf 3441021)) (node (lf 1335331) (lf 1663171) (lf 130307900137643) (lf 12483584058)) (node (lf 90068884478223274941366282) (lf 14027432139) (lf 778303) (lf 15435874371))) (node (node (lf 3154255887) (lf 1482805) (lf 14497276114) (lf 3539291)) (node (lf 102814874558611) (lf 103916399648923) (lf 106994141370980030466244642) (lf 9664225296)) (node (lf 1876137) (lf 5839069255) (lf 62129722695761) (lf 1335408)) (node (lf 3288703019) (lf 1504253957957566478) (lf 3178789) (lf 133055269191766)))) (node (node (node (node (lf 1597587) (lf 15435956326) (lf 1597587) (lf 1597587)) (lf 97318524477583) (lf 102157552558725185994768402) (lf 3473719)) (node (lf 1204243) (lf 31339772796967) (lf 51133398278219) (lf 3309933)) (node (lf 121508719763613) (lf 103916399599773) (lf 128108608413863) (lf 10201374744)) (node (lf 127005338427527) (lf 14564270279) (lf 1099011914909499570) (lf 13087719478))) (node (node (lf 92919001391241) (lf 7583703081) (lf 5973385299) (lf 3227973)) (node (lf 954862087250813074) (lf 3825655849) (lf 6241869901) (lf 3252619)) (node (lf 2214830097) (lf 3825606689) (lf 108807751488355205353373736) (lf 10469810204)) (node (lf 11879653513) (lf 120410282221707) (lf 1693419988130267224) (lf 126456320278586))) (node (node (lf 13624369291) (lf 102816619602099) (lf 1761367) (lf 3342675)) (node (lf 972878684850651272) (lf 101717040758936) (lf 1810641) (lf 3383707)) (node (lf 811043) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 14362001443)) (node (lf 129204361732267) (lf 14832771277) (lf 3260675) (lf 917571))) (node (node (lf 96216999387275) (lf 4094107701) (lf 66526426882133) (lf 3162467)) (node (lf 120409073885339) (lf 103366643826842) (lf 8929278099347788546210) (lf 15369109520)) (node (lf 1026919682631073954) (lf 6912794631) (lf 1657386792527921200) (lf 1335416)) (node (lf 7315365933) (lf 7583965261) (lf 3326245) (lf 126458467762266)))) (node (node (node (node (lf 2617368583) (lf 133056611369066) (lf 2617368583) (lf 2617368583)) (lf 96768768688270) (lf 118211795902611) (lf 3473723)) (node (lf 5570256915) (lf 11437260579666835849238) (lf 12765570287955625000986) (lf 3441009)) (node (lf 8117414155484147122316) (lf 516151) (lf 1044962122311188646) (lf 10201464856)) (node (lf 8486322021408760414342) (lf 15638077641) (lf 66528306159669) (lf 15369420854))) (node (node (lf 1812062219) (lf 97318457409704) (lf 7852466261) (lf 3162439)) (node (lf 47830433718291) (lf 66524279136281) (lf 12839352759550854397980) (lf 3449251)) (node (lf 10805813393) (lf 1441185969377509408) (lf 59930565173291) (lf 10469900316)) (node (lf 15637749897) (lf 1053954476615417994) (lf 7852630109) (lf 12483231802))) (node (node (lf 24740957921293) (lf 133603213615283) (lf 47834326425623) (lf 3473751)) (node (lf 50029725442059) (lf 33539064487963) (lf 14564335777) (lf 3506559)) (node (lf 1859747) (lf 1679561) (lf 1941613) (lf 1876003)) (node (lf 129205167055019) (lf 15906480269) (lf 3350935) (lf 983107))) (node (node (lf 11745222795) (lf 93091568025198314593337364) (lf 66526426865689) (lf 3408231)) (node (lf 14698111115) (lf 1548349) (lf 893029) (lf 133050571571216)) (node (lf 56628540153895) (lf 127007083520135) (lf 64329148555315) (lf 13087653934)) (node (lf 15906218155) (lf 62127843418129) (lf 3326251) (lf 14630715482))))) (node (node (node (node (node (lf 1204359) (lf 917605) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1728595) (lf 3506479)) (node (lf 97316511015053) (lf 12685090997) (lf 14564384969) (lf 3309929)) (node (lf 1286173) (lf 4094124085) (lf 2007269) (lf 95667712540696)) (node (lf 88859811120682653817520134) (lf 5436416071) (lf 1666395090623021106) (lf 126455514972206))) (node (node (lf 11208302727) (lf 3288719401) (lf 120410953375891) (lf 3440961)) (node (lf 12013756563) (lf 12349530290) (lf 120410684874907) (lf 3391859)) (node (lf 1310874) (lf 4228358201) (lf 62129454243913) (lf 95667980976156)) (node (lf 3825606697) (lf 1663051) (lf 7852433461) (lf 12214796342))) (node (node (lf 5033517067) (lf 63225878454323) (lf 14295916693) (lf 3440975)) (node (lf 48929945346069) (lf 8120639513) (lf 14832738461) (lf 3375485)) (node (lf 10805813401) (lf 680003) (lf 1630362445917274154) (lf 12214255651)) (node (lf 58827831894059) (lf 6241787981) (lf 208914994659388) (lf 1876035))) (node (node (lf 918828892453707914) (lf 6863008549520194945170) (lf 119311441748167) (lf 3440987)) (node (lf 10537361547) (lf 11584834534455803985946) (lf 63229100089443) (lf 95667175669776)) (node (lf 1482915) (lf 1876181) (lf 130307900154029) (lf 15704342563)) (node (lf 8633913990596238000266) (lf 6376005647) (lf 3490077) (lf 126458199326806)))) (node (node (node (node (lf 1335435) (lf 983141) (lf 1335435) (lf 1335435)) (lf 11142112670088899674126) (lf 63228026216531) (lf 3391797)) (node (lf 7674638256168252850316) (lf 16443220149) (lf 14564270233) (lf 3457387)) (node (lf 85837127663781805736280084) (lf 499757) (lf 1612345848116297766) (lf 13087473688)) (node (lf 127005875314855) (lf 7047094345) (lf 134156727894194) (lf 11677925422))) (node (node (lf 13356032135) (lf 62125695688721) (lf 8929188018558074372242) (lf 3547567)) (node (lf 15944596496403) (lf 1515577) (lf 120410617757850) (lf 3539315)) (node (lf 1318945) (lf 4094107697) (lf 66528037642281) (lf 13087506460)) (node (lf 11342766217) (lf 7181262859) (lf 66528306077753) (lf 119859250413626))) (node (node (lf 11476787339) (lf 92484965266054652776169490) (lf 16443482325) (lf 3211601)) (node (lf 828750302635262088) (lf 833265998702641304) (lf 778327) (lf 3473789)) (node (lf 319523) (lf 1728707) (lf 129207851638955) (lf 1597475)) (node (lf 90068884532266470469812234) (lf 14832738507) (lf 25636356158) (lf 15436636262))) (node (node (lf 3154239499) (lf 3825639475) (lf 14497276102) (lf 3244381)) (node (lf 120407060603027) (lf 102816351084699) (lf 133606435250403) (lf 13087408144)) (node (lf 1482925) (lf 6912811079) (lf 62129722695729) (lf 16241279011)) (node (lf 4094009387) (lf 1504253957957533710) (lf 3227941) (lf 14362280022)))) (node (node (node (node (lf 873787397950750854) (lf 133056342933606) (lf 873787397950750854) (lf 873787397950750854)) (lf 96218744414351) (lf 102158438002440724053245970) (lf 3522871)) (node (lf 5570207763) (lf 31339772796951) (lf 52232909905995) (lf 3285391)) (node (lf 121508719730837) (lf 103916332548268) (lf 127008828350631) (lf 15369175064)) (node (lf 127005875298439) (lf 15638012103) (lf 133605831098546) (lf 117659958689846))) (node (node (lf 900812294115631238) (lf 7583703057) (lf 6241820755) (lf 3260741)) (node (lf 954862087519248530) (lf 3825655833) (lf 6241869853) (lf 3375481)) (node (lf 2214797329) (lf 1441185969646010416) (lf 1049465172316979368) (lf 15369207836)) (node (lf 15637815465) (lf 129206375243915) (lf 1693419988130267192) (lf 128655343566906))) (node (node (lf 13624500363) (lf 100617462112403) (lf 48934106587207) (lf 3359063)) (node (lf 972878685320454280) (lf 101716906541208) (lf 14832771233) (lf 3408255)) (node (lf 1368227) (lf 1646787) (lf 129758144315562) (lf 14362632278)) (node (lf 102815948431499) (lf 15906513101) (lf 3285391) (lf 1597552))) (node (node (lf 9731956871) (lf 3825639445) (lf 66526426882121) (lf 3309923)) (node (lf 12550627475) (lf 103366643761306) (lf 1876069) (lf 126453501706256)) (node (lf 1368103) (lf 98531217821732469624815622) (lf 1657386792527724592) (lf 100067235512366)) (node (lf 11879686315) (lf 7583965257) (lf 3162407) (lf 128657491050586)))) (node (node (node (node (lf 4764852231) (lf 15704457322) (lf 4764852231) (lf 4764852231)) (lf 96768768655502) (lf 133605361361107) (lf 3522875)) (node (lf 5570453523) (lf 11437260579116744491030) (lf 12765570287955624935450) (lf 3457393)) (node (lf 8117414157133615890572) (lf 516143) (lf 127558852591782) (lf 133051108442136)) (node (lf 1384489) (lf 14027399305) (lf 7852679253) (lf 126456051843126))) (node (node (lf 2885804043) (lf 97318323159184) (lf 7852499029) (lf 3293511)) (node (lf 47832447000599) (lf 3825639449) (lf 14832853205) (lf 3473785)) (node (lf 1319069) (lf 1441184869865881632) (lf 59930564976683) (lf 133051376877596)) (node (lf 1400875) (lf 1679437) (lf 7852630077) (lf 14362001475))) (node (node (lf 112709673787531) (lf 102816619585683) (lf 12617996333166656897094) (lf 3490135)) (node (lf 50031738724379) (lf 33539064422427) (lf 1777825) (lf 3539327)) (node (lf 434221) (lf 1745097) (lf 7584194667) (lf 1335397)) (node (lf 129204361715851) (lf 8707854109071898132620) (lf 3449251) (lf 1597560))) (node (node (lf 11745222791) (lf 12416622771) (lf 66526426767385) (lf 3424615)) (node (lf 14698373275) (lf 4094124085) (lf 958565) (lf 9664659472)) (node (lf 30239724199943) (lf 127008023044231) (lf 64329148424243) (lf 117659421818926)) (node (lf 12685025453) (lf 12396716465226405969936) (lf 3359023) (lf 15435874405))))) (node (node (node (node (node (lf 1335431) (lf 1876080) (lf 1335431) (lf 1335431)) (lf 26941189349415) (lf 50033618231379) (lf 3522863)) (node (lf 114908697059465) (lf 12416622741) (lf 14564384921) (lf 3342697)) (node (lf 33537319477275) (lf 4094124077) (lf 1892455) (lf 100065759117336)) (node (lf 100617059377319) (lf 5973286983) (lf 134706483585203) (lf 128654538260526))) (node (node (lf 13355786375) (lf 62125695688745) (lf 133605092909203) (lf 3473729)) (node (lf 14161240211) (lf 101167352135846) (lf 120960977617098) (lf 3424627)) (node (lf 10738679950) (lf 4228358193) (lf 62129454243881) (lf 100066027552796)) (node (lf 7046897705) (lf 6107537483) (lf 112434528969722038816768052) (lf 12482797626))) (node (node (lf 11476770955) (lf 32439284424723) (lf 14832836821) (lf 3457359)) (node (lf 48930482233367) (lf 66524279021593) (lf 995415378645057692) (lf 3391869)) (node (lf 10805813393) (lf 811075) (lf 1630361895557480490) (lf 12215148598)) (node (lf 58827831861259) (lf 7315529805) (lf 208914457788476) (lf 1597541))) (node (node (lf 1171471) (lf 8929043885775664726162) (lf 118761685926086) (lf 3473755)) (node (lf 12550643867) (lf 11584834533905444192282) (lf 106993846205060452603936802) (lf 100065222246416)) (node (lf 1417385) (lf 1026937276964864194) (lf 130307833233580) (lf 15704809578)) (node (lf 8633913991695749628042) (lf 6375956495) (lf 3522845) (lf 128657222615126)))) (node (node (node (node (lf 1597579) (lf 1876088) (lf 1597579) (lf 1597579)) (lf 11142112670088899641358) (lf 50033618214931) (lf 3359031)) (node (lf 7674638256168252850312) (lf 16443154581) (lf 1794139) (lf 3506539)) (node (lf 85837127663781805736280076) (lf 499741) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 100617059360903) (lf 7047159881) (lf 134156727763122) (lf 102266795671606))) (node (node (lf 891803995215036551) (lf 7583703085) (lf 8929206032956583854226) (lf 3178821)) (node (lf 29139004497941) (lf 3825655861) (lf 1810525) (lf 3309941)) (node (lf 18143888220177) (lf 4094107681) (lf 108807456308923179341512744) (lf 117658213859356)) (node (lf 15637749927) (lf 99740291233316286277107722) (lf 66528305946681) (lf 12483076154))) (node (node (lf 13624270987) (lf 92487031301390908245950482) (lf 14832803989) (lf 3162451)) (node (lf 972865490711117960) (lf 101717040857256) (lf 14832836817) (lf 3539325)) (node (lf 352291) (lf 1859779) (lf 129758144512202) (lf 1335363)) (node (lf 102816082665643) (lf 15906480331) (lf 3162371) (lf 15704342595))) (node (node (lf 3154239495) (lf 4094074931) (lf 14430126278) (lf 3318163)) (node (lf 102814874558603) (lf 846779546229620890) (lf 8634112179769926238370) (lf 117657408552976)) (node (lf 1876141) (lf 6912925767) (lf 62129454063665) (lf 16241680498)) (node (lf 4094042157) (lf 1504253957554880526) (lf 3260709) (lf 14630559834)))) (node (node (node (node (lf 1105927) (lf 15436021862) (lf 1105927) (lf 1105927)) (lf 792729753094504590) (lf 120410953392339) (lf 3359035)) (node (lf 3422740499) (lf 11437260579666835947558) (lf 50033349713947) (lf 3375473)) (node (lf 8117288054694580748428) (lf 103915929829532) (lf 127558852821190) (lf 126454038577176)) (node (lf 6715398561535624495238) (lf 13490512009) (lf 2007157) (lf 119858981978166))) (node (node (lf 900812294652502150) (lf 97318524526737) (lf 7852433491) (lf 3293509)) (node (lf 954862087519273109) (lf 8120639543) (lf 6241820701) (lf 3408249)) (node (lf 1297054836503805968) (lf 1441185969646010400) (lf 128108407095464) (lf 126454307012636)) (node (lf 12416524425) (lf 129207314768011) (lf 1693419988130136120) (lf 12483166266))) (node (node (lf 7453250302387237781643) (lf 133602945179827) (lf 48934106587159) (lf 3408215)) (node (lf 1269787) (lf 1531963) (lf 1810593) (lf 3441023)) (node (lf 1400995) (lf 1679555) (lf 1062978719843958954) (lf 14630469667)) (node (lf 129205167038635) (lf 14027432077) (lf 3293443) (lf 16241279043))) (node (node (lf 96216999387271) (lf 7852204085) (lf 48934106505241) (lf 3342691)) (node (lf 14698111123) (lf 846779546229620890) (lf 827491) (lf 128652524994576)) (node (lf 30239724216359) (lf 127008023060679) (lf 1657386792259289136) (lf 102266258800686)) (node (lf 12684992683) (lf 5436416017) (lf 3162411) (lf 14630649946)))) (node (node (node (node (lf 2617434119) (lf 16241279088) (lf 2617434119) (lf 2617434119)) (lf 96218677297294) (lf 120410819158163) (lf 3350935)) (node (lf 10403094675) (lf 101717107957927) (lf 12765570287405265141786) (lf 3482023)) (node (lf 10805797007) (lf 4228341815) (lf 127008761233574) (lf 10201530392)) (node (lf 3288670247) (lf 15638143177) (lf 7852679221) (lf 128655075131446))) (node (node (lf 5033287691) (lf 1466419) (lf 14564368595) (lf 3293515)) (node (lf 47832446984211) (lf 8120639541) (lf 14832853197) (lf 3539321)) (node (lf 10805780625) (lf 1597507) (lf 58830516477995) (lf 10469965852)) (node (lf 32438747504683) (lf 5436448843) (lf 7852499005) (lf 14362894422))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 12617996333166656897046) (lf 3342681)) (node (lf 50031738707987) (lf 32439015923739) (lf 1712289) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 1876169) (lf 7584194637) (lf 1876131)) (node (lf 129205167022219) (lf 5436432455) (lf 3482023) (lf 119861129461846))) (node (node (lf 783705509597364358) (lf 12685058227) (lf 12691760790363645214744) (lf 3457383)) (node (lf 120409073868947) (lf 4094124077) (lf 1876195) (lf 85772107743256)) (node (lf 56628540203047) (lf 963880284776317062) (lf 1666395641519816786) (lf 119858445107246)) (node (lf 15906250925) (lf 14027432081) (lf 3408175) (lf 15436914790))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b92412c42308cd 0x142a413c2350456 0x11aa414c341068e 0x14322c3c2a50b0e) (w 0xd9a415c14d02a6 0x209c2bb482d8732 0x20c63698678905f 0x18aa419c6d30c41)) (q (w 0x35c179462b8bc2 0x20de35d86b8906b 0x1aec34d48398c4a 0x8d419d483b8d72) (w 0x20fe2768516907b 0x17f2244c48906cd 0xc6c3ba48418da6 0x148c2d94843863a))) (q (q (w 0x178c36885cc908b 0x212636986b4908f 0x212e2ee86b90b6d 0x1ad2426c6d30da1) (w 0x2114285884f9062 0x1b4c30b48518a46 0x214e2ef867e8c2f 0x213435a48558a22)) (q (w 0x17f242bc5cd109b 0x212430745fd9066 0x216615682a49093 0x20b242dc1af0a6d) (w 0x1b4c34b482d8796 0xa9242fc6d110bb 0x1454155486184c2 0x87a431c2610b2a)))) (q (q (q (w 0x6f417a486583b6 0x21a612f82a490cf 0xbc2435c8410d2d 0x8ac19d486d84be) (w 0x21c636d85cc90df 0x1172439c3010e75 0x3d4179487586d2 0x5d4155487784c6)) (q (w 0xd2c1a7854e90f3 0xc6418d878e90f7 0x21fe07b84a890fb 0x20ba440c1b90545) (w 0x714106482f8a46 0xc7418c87769107 0x221e2d88576910b 0x52444c1930a39))) (q (q (w 0x4a2445c15904c6 0x1b04304488d8286 0x57c12785eb0c13 0x223e15b8296849f) (w 0x224623584490b15 0xc0c19a48938832 0x225e14485a8912b 0x8ac10585fd1129)) (q (w 0xc142e148998642 0x14b42b9489b8b46 0xe642364227844e 0x217433c489d8722) (w 0x16e441d8572913f 0x1552450c55d0a46 0x20d2451c21b009e 0x185c310483585f6))))) (q (q (q (q (w 0x19b43598632914b 0x146225dc4bb06a6 0x1d5400a46338322 0x121c067466d8f7e) (w 0x1d1c03d8014914f 0x1b12454c7750f26 0xc6419c48ab8bc6 0x22be34f8646915b)) (q (w 0x1814324c6710c91 0x18462ee86108c0b 0x22c636386c90c45 0x3c400a48b38672) (w 0x1b4c33048b581da 0x22e63648618916f 0x1ea43a588b50f59 0x1f0c3ac8014916b))) (q (q (w 0x3cc07580ef0eb3 0x22dc36248b5916a 0x1ea43a580149177 0xd4c2ed86388e97) (w 0x1b5c2e648bd8be6 0x120e2418488917f 0x122626584cd0fbd 0x83c460c5df0c05)) (q (w 0x50445348c38c4e 0x1e542648796914f 0x1d7e3af8014918b 0x3ec00a48c786ce) (w 0x1d543ef88c981ee 0x232e26584cd0f7e 0x23361a5834d094d 0x16da307c6d30c1d)))) (q (q (q (w 0x183c31048cf9072 0x234e35d865891a3 0x1ad446ac6d30ca9 0x1e4c3a3801491af) (w 0x236634f86d88e8f 0x83c301c5cd0c06 0x181e2f0860691b7 0x86a46ec8d30c89)) (q (w 0xadc3f641d183a2 0x64415548df8f2a 0x238e36486c691c3 0x17bc12885d50c15) (w 0x1f8c3aa817284a3 0x1d5631783528bab 0x176e0af85db0be5 0xa7c00a804b043d))) (q (q (w 0x73c17a82f1014a 0x239603d81268be7 0x1632473c0f50249 0x23ae27f88e98a0a) (w 0x23b6179805105e1 0x4aa477c04d05f1 0x109423548f181fa 0x5540ac82aa91e7)) (q (w 0x3e407a875891eb 0x1ec09548f781fa 0x11ba47dc0f911f3 0x1d1a47ec349069a) (w 0x23fe07c80f50636 0x240607c80f50029 0x52481c1db0aa9 0x13b42a84905814a)))))) (q (q (q (q (q (w 0x242607b8124920f 0x198a485c6d30c81 0x195e32b86638d92 0x64410f490d8936) (w 0x244620687f2921f 0x20cc3684913902a 0xc3c419c5cd0672 0x1ecc1808736922b)) (q (w 0x1cf418087b8922f 0x246e18787249233 0x147a48ec30f0e71 0x143a48fc349069e) (w 0x1dec00a49218a46 0x23d400a49238e86 0x2d2492c8fd11eb 0x44604f844f0222))) (q (q (w 0x162a493c2810169 0x86a494c4ff0a0a 0x106c235492b83b2 0x6660aa8198925b) (w 0xa9236dc6710db5 0x177c34e492f84ba 0x14c2aa84f29263 0x8042aa4933801e)) (q (w 0xf542b4493583ee 0x16642db49378a06 0x1a2636986889273 0x20ec2dc493b8d6a) (w 0x5a4168493d8ae2 0x8a419d42d185a6 0x8a4461833a85a7 0x21ac2b948c38b96)))) (q (q (q (w 0x1a9e35d86a6927f 0x18844a0c6d30d45 0x251609c81249287 0x251e1a4834d08d1) (w 0x1b124a4c8b1066d 0x105c1b3494b8d12 0x1a8e45586a2929b 0x16e2455c0e30249)) (q (w 0x1774365494f8d6a 0x24f22eec6b90b8a 0xbca49ec55d0a46 0x1ada4a8c27d050a) (w 0x16d42e086b791c6 0x255607e812692a7 0xcdc452c8a505c5 0x256636085ce92af))) (q (q (w 0x256e0af80010bd6 0x3f447b80750de1 0x257e17d82f292bb 0x1ad24b0c6c90d49) (w 0x1b2433d49639282 0x1a962c285110d4a 0xce24b2c2b71039 0xa822fec20d0bfa)) (q (w 0x173c0004967847e 0x238c34c45cf8ba2 0x25a62cc85828ba3 0x212614d88490b71) (w 0x17fa4b5c1f503c9 0x1c7a4b6c6190d92 0x1e324b7c2b5056e 0x1dd24b8c7bb038a))))) (q (q (q (q (w 0x3f42544973856e 0x172c12482e692eb 0x17862f0861c92ef 0x5fc288497792ee) (w 0x56c27f84f092f3 0x184e2ef861289e3 0x25ee02880530ab1 0x25f6026804f0ab1)) (q (w 0x16e24bfc2b70675 0x217432049818a46 0x177e2ef862690bb 0x255e2e5830112ad) (w 0xcec2efc5df0d39 0x9244ab49838aea 0x261e1248584930b 0x2626028804d024d))) (q (q (w 0xa6249fc93f0419 0x12a24c5c33711a2 0x1a7c346498d81fe 0x86a30dc61b131f) (w 0x86a4c8c1f703fa 0x184c33f49938352 0x265612482e28c27 0x186e2a2861b05c9)) (q (w 0xb82345c6c90d15 0x21ac10649978bc2 0xd2c1a684ac90d7 0x193e360864e9333) (w 0xd4c209899b8c5e 0x267e29085b8933b 0x1be241ec5cb1079 0x8ac4d0c7890452)))) (q (q (q (w 0x209c4d049a3840a 0x26962ae85c69343 0x2ac143844b016d 0x112e26e8128850f) (w 0x19f24d3c55d0ae9 0x12fc1b349a98d76 0x86c02881269357 0x26be016846e935b)) (q (w 0x12a24d8c44706cd 0x3dc09549b3879a 0x26de0b6823c936b 0x26e6240848506cd) (w 0xaaa4ddc0a70205 0x137409249bd847e 0x27060b382d4937f 0x16642db89630b05))) (q (q (w 0x270e220836692c7 0x4924e2c4bd1355 0x11e42db49c789ae 0x272e26b81269393) (w 0x184e28786130535 0x27362bb889f0a1d 0x6624e7c1dd043d 0xaac15289d18356)) (q (w 0x275609280a513a7 0x1c0e38687030029 0x1fc24ebc4cb0eb1 0x1b142e349d98996) (w 0x256431745e38bc6 0x256a4acc3530002 0x16a24edc241048e 0x132c3fd49dd851a))))))) (q (q (q (q (q (q (w 0x5860b0801493bf 0x49a4f0c0a713ad 0x132c3cb49e380e2 0x279e265871093cb) (w 0xaaa4f4c4e30b19 0xab415149eb84be 0x27be26687e293db 0xbe24f8c4cd0cd9)) (q (w 0x22f40af49f384be 0x27d62d185a1117b 0x1df24fbc4cd0ddd 0x13343f449f9899a) (w 0x1df4264877e93f7 0x27fe0a1812693fb 0x13fc2774a0180e2 0x280e211846a89df))) (q (q (w 0x11b2502c00500fd 0x11342c544838906 0x282620e84a9140f 0x239a452c8a51159) (w 0xdbc3c24a0b8282 0x9440af4a0d89da 0x88410d89a084a3 0x26ce4d984ac941f)) (q (w 0x13c2508c25f0b29 0x9541524a138a2a 0x173442685b684ab 0x1b5250bc599142b) (w 0x173424c8a198cc6 0xe9c1d589589437 0x129c02983ba943b 0xc3c19b4a1f8952)))) (q (q (q (w 0x233e46783369443 0x1732511c0fd05e5 0x178c3304a259086 0x153417c45e38932) (w 0x289e07e84ad0cc3 0xda514c55d0a81 0x2562515c027072e 0xd9a207c40f080e)) (q (w 0x199a516c48d0916 0x1264346c68d0d3e 0xa341784a2f8a8e 0x8c01b4a318506) (w 0x87a01bc091011a 0xb142dc49939326 0x4fc0944a338e0a 0x28de1198572946b))) (q (q (w 0x19bc2f8815f0a4e 0x9e418683530c6e 0x1b142e085c70876 0x97c2c64a398d2e) (w 0x28de2968a369477 0x486038813f0241 0x1c9251ec1df13e5 0x170c25a82fb0236)) (q (w 0x1b6c32e4a3f8b82 0x1b542e646db8b9a 0x62c16582a89483 0x1b1c36486d49487) (w 0x1704522c5cd0dab 0x18e631c8352948f 0x1462524c6c50b85 0x14dc28b8a4b805a))))) (q (q (q (q (w 0xd84276856902ce 0x293e2718558949b 0x142c2e688d90cfd 0x293a46cc7890a46) (w 0x1e242b4885103f6 0x213c2dc4a4f8f06 0x1e143c485230a16 0x294e45885c694a3)) (q (w 0x16d42e183250b99 0x4b409243258b2e 0x15c444f850a94ab 0x295e338865c913f) (w 0x29662e686d50b8d 0x1c9252dc12d0251 0x165c5274a5d896a 0xca42e64a4f86c2))) (q (q (w 0x1a5c36c85730653 0x19e433f86d30d3e 0x1e2452885230a16 0x162c2718a5f8f0a) (w 0xdbc265855b149e 0xe04237877d0f1a 0x293e3c2877f0ef6 0x1ad436286d90649)) (q (w 0x19e433f86d30d3e 0x7ec2ac84e30a16 0x1e0c3c485690a46 0x132c192c3610ab6) (w 0x13842578a3894c3 0xfe41f986e50292 0x1b4c34b857107e2 0x1de4291850b0cf2)))) (q (q (q (w 0x298e23887810e82 0x162c2718a658f12 0x11d423c870514c2 0x1e341b7855b149e) (w 0x1dec1c0846f0efa 0x1b72527c7850efe 0xb9e2e682e70bc2 0x2322533c38108cd)) (q (w 0x12b4464c7430ef6 0x210c4674a4f949e 0x25cc096813d1236 0x642074a69824e) (w 0x11741f785290966 0x191c2d985c108c2 0x1a7c35a86c50cb2 0x1b5c36c86d30d76))) (q (q (w 0x1732294c36f0da2 0x29a412f8529110a 0xee401c804f00a6 0x1dec3c087410ef2) (w 0x16541d283610ab6 0x1dfc3c2878d0b2e 0x138201cc5490b16 0x190c1f483f10282)) (q (w 0x14c51f86c70d92 0x1c141dc836f0092 0x1dfc4fe803908f2 0xe941b0855b0ef6) (w 0x113422884490b2e 0x1e142a4858b0f1a 0x241425440398efa 0x11345338039076e)))))) (q (q (q (q (q (w 0x1d0c2c585950892 0xe652785490ef6 0x1146422883b0ae1 0x1852294c12d024d) (w 0xa6436e86158c5a 0x13c09346598b9a 0x24164dc846a8d8f 0x28fe1b0877b0f06)) (q (w 0x1e143c6836f0649 0x1e341b78a5e864b 0x156c192858b09c6 0x1e1451f877d13fa) (w 0x1e341b78a60864b 0x11d45328704949f 0x138c1b7878d08f2 0x1df42ad8a4f0b16))) (q (q (w 0x1dfc1928785147e 0x289442685b4864b 0x1b542e1484d92e6 0xc9236ac3030b9a) (w 0xc1b0877b0772 0xc2417140398072 0xe425e84a6864b 0x1ddc44286d48073)) (q (w 0x1e24291884d04be 0x1124235878d13f2 0x15242c585950b2e 0xe63c2855b0072) (w 0x7822a4c1410249 0xbc43bb46d585da 0xe42768890947f 0x14dc1bf85169123)))) (q (q (q (w 0x22442b484ed02ce 0x1e0c52683610ef6 0xb415440398072 0x293614185a89123) (w 0x11ac3be4a4f8f06 0x142c238836f14bf 0x1aec35a867d0b72 0x289436886d70da6)) (q (w 0x46233ec52312e6 0x12d406b87250276 0x15cc2e382e3104e 0x18b434b86c50c3a) (w 0x173436886dd0da6 0x1ddc18a83190606 0x148c33e825704be 0x293c2c584e30f1a))) (q (q (w 0x1e143c483db047e 0xd9c1ec85650996 0x156c01c87830ef6 0x148c2cb884c87b7) (w 0x19f642b88448c3b 0x1e3444b82a50c39 0x1e2426583db0b1e 0xf6e3c180390f0a)) (q (w 0x1dfa30ec0510da9 0xf641e783db094e 0x1e0c3bd803906ce 0x162c526859487b7) (w 0xf6c426c4ed0dab 0x28fa01cc7830072 0x29521edc2fb0606 0xb41c0485781ae))))) (q (q (q (q (w 0x293612f8884947f 0x1c92527c36f08b9 0x217c2e64a6181d2 0x299603a890090bf) (w 0x22144138129137e 0x1b5c34d85cd0ae6 0xb142dc86b90d76 0x11c4243870509ba)) (q (w 0x1c1235cc77b0e86 0x209c16286bb8292 0x1ad42b985b90daf 0x28fc2364a678d2e) (w 0x2894442825f0556 0x2972512c77b0b9a 0xe2c4138a39028e 0x1a5c53385710ae6))) (q (q (w 0x138451286d10da6 0x108c3bf84cb0d72 0x148c3c087410ef2 0x1ae61de87850f12) (w 0xd4c33986c10c5d 0xfd42d084eb0c5f 0x1a042b888450a16 0x1b4c33886970d6a)) (q (w 0x148c22e86550cba 0x13ac44f465586de 0x1b9433783f90cea 0xd4c38281490c6e) (w 0x11d4239847909c2 0x27e41b7865508e2 0xf641ea86b90efa 0x1e043a08779077a)))) (q (q (q (w 0x10142ad85390af2 0x1e343c485230072 0x235453346558f0a 0xe942f1465d88ba) (w 0x1c9448d8559096a 0x1c14531814509c6 0xdbc32e847508f2 0x148c270856903f6)) (q (w 0x10644fe877d0f12 0x10fc220841d0efe 0x19543c1877b06ce 0xe420287850f1a) (w 0x11d4317465d8ab6 0x227c22e83a709d6 0x196c320836f07d2 0x1a7434b869f0da6))) (q (q (w 0x1df432e83f10ae2 0x107420c877f13fa 0x148c32a83670862 0x1e043a087790f12) (w 0x14e42bc877b0f06 0x1e3401c84050ab6 0x148c28546558f0a 0x19760a486e48cb7)) (q (w 0x156234ec1b10551 0x7842ac46b9874a 0x10ac1e785650016 0x63428c46d186ce) (w 0x156430e84aa913f 0xd9c1e783d90aca 0xdfa2b2c4ed083a 0x187628b8519005a)))))))) (q (q (q (q (q (q (q (w 0x1872512c1670a6e 0x216c28f4a398a42 0x1b24520485b8a2e 0x28fe17286198c32) (w 0x156402680510255 0xdf41b38015079e 0x1e0c3a18419084e 0x297627680390ef6)) (q (w 0x16a4531c28d05e5 0x1b4405380a90b1a 0xe43bd87430856 0x13b442d8a5d091e) (w 0x15a2368c6550f06 0x1dec3688361144a 0x1e0c276885b14ba 0x14dc52546d18caa))) (q (q (w 0x16a40288169002a 0xf642c685590956 0x10a41b38565079e 0x216c368877f083a) (w 0xe43bd87830e86 0x221201cc65509da 0x2994094456593d6 0x12fc2534655824a)) (q (w 0x6bc29a46d18762 0x297607e88848a6b 0x1c1231bc63706a5 0xb145284a65858a) (w 0x1e0c36a84e30f1a 0x29441b4846e94a3 0x11ac23884870e0a 0x163c44b82a494a3)))) (q (q (q (w 0x1734421888504be 0x142c33f869f0db2 0x1e3429184c906de 0x1b5427187850f12) (w 0x19fe528877d0f06 0xd9c33f86d10efd 0xcda33fc7830ef6 0x14ca528c2c50262)) (q (w 0x14ce28585110346 0x19a24cdc99b06a5 0x293442146698ce2 0x29a608084ac949b) (w 0x1e22535c6d90b99 0x23643c24a6d8cfa 0x29b6536878491b3 0x27e4537c48108d5))) (q (q (w 0x29ce52688d894e3 0x1df43c2878d06de 0x29d62c584e30b1e 0x15442a780550771) (w 0x195420184e094ef 0x11e444287050282 0x29dc271885111b2 0x1e143bd874306de)) (q (w 0x12cc2e046558f12 0xa448048518abe 0x50409282ab0252 0x1952480c8851086) (w 0x123c3c683610072 0x29d433f844d0b2e 0x186417146558efa 0x19542248a748c33))))) (q (q (q (q (w 0x138c53946558cfe 0x19fa539c58b0b1e 0x29ca32ac65514de 0x1382539c78506de) (w 0x19761f883f90cba 0x1b642bb83290b69 0x1b4c34f86970d6a 0x148c1f486410c8e)) (q (w 0x1b92194c7850f12 0xfc41fc84e10286 0x1e141b787890652 0x165c22684a7074a) (w 0x1dfc3c6867f14ea 0x29ca194c77d0caa 0x19fc3be83290892 0x29c433f8a6f0f1a))) (q (q (w 0x286424d43298cfe 0xdbc1f446418b9a 0x7842358a248c8f 0x1541dc84a905da) (w 0x162c1b08449089a 0x7dc0f046558b2a 0x1d0c32a42e985d2 0x1e0c36a877b0f06)) (q (w 0xca448384ed0a9e 0xda41f643298072 0x1dec2c48a768cab 0x143233fc3290072) (w 0x1ad4369867910f2 0x1c1423c82c50b72 0x1e2429188431202 0x19e63bd87430f1a)))) (q (q (q (w 0x1e1433f858d09c6 0x1e0c3bd83670886 0x23643c6469f8652 0x1df43c2836f0da7) (w 0x19fc2c684e313fa 0x1e0c1b384430d3e 0x19fe3be83290ef6 0x249a278c34f09e1)) (q (w 0xd24509469f8142 0x13be0ad84ee8db3 0x65a134c15904d1 0xd34215419782aa) (w 0x13ce0ad84f28857 0x99a1bfc34906fd 0xd34217426782b2 0x7860ab81e0885f))) (q (q (w 0x78a0f2c15703c9 0xd2c1dc41e382ae 0x10b61a6842c8773 0xe020cdc1550335) (w 0x56413243818692 0x1d0e282889684cb 0x79a2d4c5050b51 0xd2c1dd41e782ae)) (q (w 0x20b61a5882c8777 0x15a229bc5010a6d 0x140c2b345698a06 0x21e60ab896a8acf) (w 0xba244bc44d13b9 0x53c0e542e982b2 0x14be27c852e8397 0xeba1bac34106e9)))))) (q (q (q (q (q (w 0x53c0e643af8686 0x14c627c8530839b 0x9322d3c4fd0b4d 0x13ec2b1424d82a2) (w 0x104e1a284128ac7 0x72220ac3450829 0x5340c241c9829e 0x60e0a68182830b)) (q (w 0x139a274c15309d1 0x54c27544e782a6 0x240603d89ce89d7 0x223a44ac3191129) (w 0x544127488f8636 0x249e0ad8932849f 0x103a499c3431439 0x58c2f9440f868a))) (q (q (w 0x175e2eb80008be7 0x22ecc5d90001 0x17ac0af40018ba6 0x17ae2f6815e8ba7) (w 0x57a2f6c5ef02bd 0x183413d415f8be2 0x17be318835284f7 0x17321a9c63506a5)) (q (w 0x1b2413d45cd8dba 0x179633885e484f7 0x19ca2f3c62d0bcd 0x1b0431d45f18d82) (w 0x17d636085f48c1b 0x17ba2fbc6c10bed 0x1acc2f545ef8d86 0x634a80008bd7)))) (q (q (q (w 0xd4a2f6c6950bd9 0x19bc2f443538d2a 0x18b6337863c8bd3 0x175a318c66f0c7d) (w 0x19bc31b45d78cde 0x17ee30f85fa8c6b 0x522ecc61f0bb1 0x59400a415582aa)) (q (w 0x56e0ad801482cb 0x520a5c14b0029 0x56400a415782ae 0x58e0b1801482b3) (w 0x5230fc74f0029 0x1d8c00a46378eba 0x18f63b780148c77 0x5231fc76b0029))) (q (q (w 0x1dcc00a466f8e46 0x19ce3b380148ce3 0x5ca00ac6e30029 0x340b94007800e) (w 0x460088172801b 0x13a20b9c75102e5 0xd1c27344e9868e 0x13ae1a384ea89cf)) (q (w 0x139a274c4f709d1 0x13dc27544e789ee 0x1a563e4875e89d7 0x13ca359c34f09dd) (w 0x141444b44f389fe 0x56e1a7815a8d83 0x187a0a5c74d0295 0x1f1c31b461f867e))))) (q (q (q (q (w 0x5ce3e481728c6f 0x18f231dc7cd0c75 0x1f5431f463d8fb2 0x19be396866e8c7f) (w 0x19ca338c7dd0ce1 0x1bb400a46738fa2 0x1b0e0288926802b 0xd9c20c841d0cfd)) (q (w 0x19fe3c1877b0652 0x138c15287430b19 0x210c526877d0cf2 0xa4225846c8cf3) (w 0x6ac0cc86c9805a 0x210c33c82a50556 0xd8433cc785149a 0x11d423986348dbb))) (q (q (w 0x19d4376c45d0dc7 0x236445f84eb11a6 0x15e43bc87810f1a 0x1b741de84050a72) (w 0x1df41b783290cfe 0x20ba391c78513fa 0x2ca3a6c3f107fe 0x1c940a2811b0502)) (q (w 0xba427084b501ae 0xed41e68499093e 0x153c2a883a507a2 0x132c1b084050b12) (w 0x23641b4846c8237 0x198c08d858d09c6 0x29ac498874d1482 0x1e2421384cb0dba)))) (q (q (q (w 0x121c519411b8f0a 0x20dc08d82e988e2 0x1e143c48523117e 0x25ca08dc4cb0dba) (w 0x165c3a185b50b0e 0x22fc41b82e90236 0x1e143c4878d0a46 0x132c01c86dd06c2)) (q (w 0x1dfc391867f0652 0x153c27186d28237 0x153c50689f90762 0x46c21183b10efa) (w 0x19fc19480390dba 0xd9c20e83b88237 0xdf421542e980aa 0x5521dac0a902b2))) (q (q (w 0xbcc28c80a7005a 0x5b4146853703c2 0xed42c685a902d2 0xba41b083b110b6) (w 0x15419487830ef6 0xe4276854f120e 0x504382411b8236 0x161e1d4864685d3)) (q (w 0x161a323c6630c85 0x374192467f87e2 0x29ac457867e864b 0x170c19685b48cff) (w 0x24c447186b50ae6 0x1b4e5358a41108e 0x1574369889313f9 0x1e342cb8a4d0a46))))))) (q (q (q (q (q (q (w 0x13bc2ca858b0f12 0x1dec3c183670f0a 0x1e1a36ec11b0f0e 0x10643be811b0cfe) (w 0x1e143bd878306ce 0x11e435d88268cff 0x13844988a670ae6 0x148c33f8a6b108e)) (q (w 0x1e243c68a4d0aba 0x110c3be89fd0b1a 0x1b742208419087e 0x1e1c3c284ef0efe) (w 0x1dec3c183670236 0x107425e8a1e8cff 0x1dec3c183670cfe 0xa4155467f8236))) (q (q (w 0x3400381588dbb 0x1d3e265877e8e47 0xcda3a8c3a9093d 0x198c520475d8602) (w 0x1d8e1d48a1a8ebf 0xcea3b3c38b1179 0x1440f1476b858a 0xbcc178816d0edf)) (q (w 0x274a360c6c10b52 0x7dc0f14773800a 0x225e17c82f30f8f 0x1882493c00b014e) (w 0x20d424d496b908e 0x290436286630b8a 0x217c2ba4835908e 0x277616e8544939f)))) (q (q (q (w 0xaa24fec2a512e5 0xab44b98a1382ea 0xe2c1c285b90a1e 0x8bc11985db0c72) (w 0x168c2d085710ae6 0x1b4c34b86b510a6 0x1de43c0884714d6 0x19e426585230e82)) (q (w 0x1dfc3c4878d0aba 0xd8408d87870f0a 0x12aa33cc67f077a 0x235c22f4a198766) (w 0x297442348d78b6e 0x1d3425589f90d2e 0x1f1a50dc4bf0796 0x12ac17c82f30766))) (q (q (w 0x1f1e52e8a4d110a 0x1b8c117823302bd 0x1a5c53385a30ae6 0x1de43c088470da6) (w 0x11c422e4a1d8e82 0x21c450e8a5709c2 0x286c3e389f906de 0x101421185230efa)) (q (w 0x1b543c4878d0aba 0xd841de8679097e 0x1dec27787830cfe 0x19e608d87870f0a) (w 0x281a33fc8dd07dd 0x110c2ca48dd8882 0x195c24f44438b1a 0x28a44c78a6a8caf))))) (q (q (q (q (w 0x1dfa503c7870f12 0x27e42658419143e 0x252c5144a1b8ef6 0x246c27183a90b8e) (w 0x12f426188dd0efe 0xbca50ec55d095e 0x170c17d891b01ce 0x2214366858f0b2e)) (q (w 0x28a4503898f149a 0x28963c487870aba 0x29342cb85210da5 0x138c221858b0c3a) (w 0x15743c6877b144a 0x11ac512c7890f0e 0x287450f877f0752 0x1dec3c183670f12))) (q (q (w 0x28ce08d87870cf2 0x78c09e8047022d 0xbcc17c87250626 0x127c24c80d7096a) (w 0x281c34788850cd2 0x1e2427185891452 0x283a023c4050f0e 0x1a5c0f18573111a)) (q (w 0x14dc423800302ce 0x29341bf802b0a42 0x11c221885b0c3a 0x1064222877f0752) (w 0x15743c1877b083a 0x1e1c33c8789143a 0xea451240478236 0x287c519877f0902)))) (q (q (q (w 0x46c3c38a1d008e 0x1dec3c183670cf2 0x209c2ba40478f12 0x289618685da822f) (w 0x28ce413891b0671 0x11c3c38a1d1435 0x1e0c1b3811b0f12 0xda442d40478ef6)) (q (w 0x281c32484e307d2 0x256250dc78310e2 0x5521b8c37106d6 0x14ac45e4a1d832a) (w 0x217c2b84a678a5a 0x29ce498857494e3 0x246c2c784050bc5 0x46c25784c50d82))) (q (q (w 0x216a360c04706c2 0xfa42a0836909c6 0x15d434b890b0d12 0x29d61f883ff104e) (w 0xfe42ba85df0679 0x1b94413891b058a 0x5040a1813d0e0a 0x1b0453a84e1025a)) (q (w 0x1e3452687830752 0x11c3c4855d110a 0x1b0608d87870cf2 0x1b5434484e30a81) (w 0x178c2e384050d8a 0x1e0c25784c51236 0xfe44c14a7986c2 0x1c143728827058a)))))) (q (q (q (q (q (w 0x260e0968145028e 0x50c31588270671 0x246c25a85c70d9e 0x138409689830e4a) (w 0x1e342ae8a7514f2 0x19e43c183a90f12 0x1b0408d8787008e 0x260e2718a388d83)) (q (w 0xaa251cc0a90855 0x12c50e4a75832a 0x249c4df81290556 0x2876421888509ba) (w 0xa3451888ed03c5 0x28742c785a902da 0x46c3bd8885149a 0x1b0402383610cf2))) (q (q (w 0x28c62ec8676943b 0x170a53cc04d03c5 0x25ac19d4a7b8ba2 0x12d41878a5894fb) (w 0x216c202887494ff 0x28a443ac4e30daa 0x21c43458a570752 0x1e243c1877d1482)) (q (w 0x28a4346849e9503 0x216c23784e3080a 0x394071892306fa 0x1e243c189bf01ae) (w 0x46c3c386790752 0x19e453f87251502 0x1b04238804706c2 0x46c3c387890aba)))) (q (q (q (w 0x138c503468d943a 0xcec41c85b88d83 0x440038922943b 0x10142c74a7f801a) (w 0x2a0e1fc85749503 0x4a2542c0050205 0x70445e4a8780ce 0x27a611f89e89513)) (q (w 0x1e1c3c4855d14b1 0x286e1d48a1a94b3 0x1f1a545c23f10b1 0x273a3e3c4bf0236) (w 0x1e2441389cf8aba 0x46c3c383f107fe 0x11c346877f0f8e 0x176c1fa8638951b))) (q (q (w 0x12dc2d6822f0ae2 0x170c19c82c3057e 0x1c9448d8a210b8e 0x15743a087790f02) (w 0x8bc4fa85c2951f 0x6f42ba83db0466 0xdac2a0854307be 0xda442d84e30b12)) (q (w 0x1e0c253840508ba 0x1e343a087790f02 0x281a4fac7890aba 0x1e0c4fa83a510ea) (w 0x2904471868b0efa 0x21c452b88470d2e 0x51454748758f0e 0x11e42708705025a))))) (q (q (q (q (w 0x188434b887508e2 0x1df4520884711c6 0x12fc1de83610cf2 0x11c346877f0f8e) (w 0x1e1c3c48a8d0f1a 0x3cc3bb48758236 0x288419b87250606 0x27d40988a6093eb)) (q (w 0xe9436049f5858a 0x21d421184a70daa 0x12fc1b0811b0f06 0x11c346877f0f8e) (w 0x1a361e584a68237 0x248c3e3c37d08dd 0x26cc25383b301ee 0x1d3c25f89f90846))) (q (q (w 0x11e33c80470236 0xfb208dc55b14ed 0x24ca1b9c06906e6 0x132c24d849d0822) (w 0x191e32384988823 0x126a33cc62b066d 0x35c09248759176 0x1034546c49b14c3)) (q (w 0x1b1445b8a5f151f 0x12bc26b891b0b8a 0x11c3c5878d0b32 0x1dfc2618441088e) (w 0x1dec3c18367097a 0x1704271811a94bf 0x22dc35386c50afe 0x235a08dc49b0cca)))) (q (q (q (w 0x1d3c52f48d7817a 0x1dec3c18367097a 0x15741d485e294bf 0x1a0633486808bc7) (w 0x1712548c96b066d 0x21d618480dd10ea 0x2a3e36288b7151d 0xcf2549c8af07dd)) (q (w 0x2a5e3678a958c56 0x1714192857d0935 0x15c442e83e8864b 0x258411f85828afb) (w 0x15f241aca41106a 0x156c2b481fb0d72 0x13c4291836f14ee 0x15f63c4877b0f0a))) (q (q (w 0x216c33a83690dd9 0x295c2bf84e309ce 0x141c520887112c2 0xc3c54785c48d73) (w 0x1bb63c68599096a 0x2214547c0e70249 0x1ae436288509533 0x1bb43928a99108e)) (q (w 0x1de43c087830afa 0x103429c8789091e 0x1e34023878b0b32 0x156c2a7457d87e2) (w 0x15fc2e083a509c6 0x22dc4a088e30932 0x1382428c6210c46 0xba22beca5f0afa))))))))) (q (q (q (q (q (q (q (q (w 0x2144413833d058a 0x1c9448d84b50286 0x16642be812d027a 0x11c3c5878d081a) (w 0x22cc2e242e98f12 0x15f62cc84b5061e 0x49420280d70235 0x46e24784b508d6)) (q (w 0x15a40fd83db0b85 0x8fc2718a770ab6 0x123c3bd85830afe 0xf6c202846a87b7) (w 0x211c52086c512c2 0x1dec08d87251532 0x46e023878b0b32 0x15a2459c1330af9))) (q (q (w 0x2a762ac8a9b83f6 0x1e34174811b0ef9 0x12d4428833c8237 0x246c41382c5080a) (w 0x50c382846b0e4a 0x4b42cc8141027a 0xba43be811b0f12 0x46e023878b0f1a)) (q (w 0x1c92174c85b0f09 0x11c3c58a990dda 0x148c30e87848ddb 0x1bb4428c6d30a42) (w 0x16643c4877b0efa 0x1bb63c680470f16 0x106c03a80711245 0xd9c23581290806)))) (q (q (q (w 0x1384376877b0f06 0x11c3bd84f314be 0x46c3c387890aba 0x12d445885c88ddb) (w 0x1c9448d8827067a 0x1c1409e8143058a 0x1574376812d0282 0x1e3408d87870b32)) (q (w 0x46e3c480470f16 0x6622e4c02902a9 0x216c09481ab0052 0x138c3ba82a50556) (w 0x15fc05e8369047e 0x250422f845d0b06 0x16642db86b511aa 0x1c14238878d058a))) (q (q (w 0x12043be840d0916 0x1dec3c183670236 0x235a376c0470f16 0x17742db48b18576) (w 0x166425a830f0bbb 0x46c26e86ec91af 0x15fc4c185b28237 0x158c31a86928ddb)) (q (w 0x1a4e51884e68ac7 0x212a4c1ca5d0249 0xcf43be862508f2 0x1664254891b082e) (w 0x209c52e82c5027a 0x50c0a08705025a 0xd9c023878b1306 0x1e2452f877b0f06))))) (q (q (q (q (w 0x260e03a81289097 0x1394422893b1451 0x212c3c6493b8b32 0x12aa425c11b0efe) (w 0x25ac4fa4a3181fa 0x285c15689fc9533 0x15fc2c08455047e 0xdbc3c2885b09c6)) (q (w 0x129c1d283e906d2 0x22fc35385990f06 0x2a7e3c688710c92 0x3c44918031019d) (w 0x15742a787868063 0xc448d85c30ab6 0xdbc1744031894a 0x1c12078c78306d2))) (q (q (w 0xe9423c84ab0062 0x138c07883e908ba 0x1014222841f0afe 0x234c3538649153e) (w 0x211c45f88710d8a 0x1dec3c183670806 0xfc43c685990f12 0x1384023878b1096)) (q (w 0xc608d877f14be 0x2452078c41708d5 0x4f43928a210dae 0x1e243c688470c42) (w 0x3c43be8031025a 0x1dfc3bd878306ce 0x12a2018c84b0236 0x10fc24587051532)))) (q (q (q (w 0x46c3bf884b0062 0x297c3bd878306ce 0x50409440318f1a 0x1d3c07889f88237) (w 0x3c424089f881e3 0x1dec3c183670062 0x3c625a88748063 0xba62b0855f1179)) (q (w 0x107e1628303119d 0xc9625a80dd0649 0xcec36bc5df0aed 0x1b5e36b83389097) (w 0x1c123b9c0a90ee5 0x4b40a288270ed6 0x8fc179476b828e 0x46404f80b290eb))) (q (q (w 0xac23740b3823a 0x1a9c41b86ec94bf 0x1bb63bd8a6d117e 0x105253fc78314fd) (w 0x741ba499b9336 0x2a862028498953f 0x14b42bb81a50b69 0x2a962ae85c09547)) (q (w 0x12641b4840508cd 0xfac54f83e8954f 0x2aa61be846c953f 0xfa2555c4ed0a9d) (w 0x12aa556c3c50782 0x7bc2e14aaf876e 0x9b40af85610aea 0x18d433a84e70b02)))))) (q (q (q (q (q (w 0x285c55185b30a56 0x22fc41b86a70b32 0x29ac4988a4111c6 0xa5415287749563) (w 0x2ace1568583047e 0x16042bf809d0825 0xfa401f83ae956b 0xf042a0403f87da)) (q (w 0x2acc22f43af8792 0x1a1e2ed86869567 0xca255bc37708cd 0xca63c1884d06ba) (w 0x2a9255cc37708d9 0x3f40924aa58b32 0x7ec1ad85689577 0x13b455585590072))) (q (q (w 0x2af6290883e8073 0xedc25580510ab1 0x2af61b48abc957f 0x2b0628f83950a31) (w 0x29da561c28d0b51 0x2b162768aab079a 0xbd4563c27f04cd 0x11b2565c2f91593)) (q (w 0xde41b34acd86f2 0x2b4644582f8959f 0x2b4e0ef80ef05e9 0x10b256ac6210675) (w 0x1b4456bc4ab014e 0x2b661b084bf0762 0x248c56dc0a50549 0x148428e8973032a)))) (q (q (q (w 0x29b450a85b3055a 0x129c1db84a90b32 0x25ce3c688bf106e 0x176c2af83070b85) (w 0x91433a86770dc6 0x11542bf858309ce 0x19741f48aa306de 0x1e0423884790e0a)) (q (w 0xc1e2cc87410ef2 0xab449180a513f9 0x29b450a897306f6 0x238c3248931060e) (w 0x21c453586a7106e 0xedc3c488bf1482 0x1df425484a7074a 0xc429c878d0b32))) (q (q (w 0x25ce52285c486f7 0x12bc26087250612 0x28524fec78d0b32 0x192449883071566) (w 0x234c353883711c6 0x22fc520887114d6 0x29c25583a50f12 0x27f41bd8405085a)) (q (w 0x1df456c803106ba 0x14e43c6878b0b32 0x1e143a684e0860f 0x24c437686b908e2) (w 0xef43c4813d14d6 0x1de43c087830062 0x103429c878d0b32 0xf6a1bdc77d0efe))))) (q (q (q (q (w 0x22fc52086a711c6 0x10342cc837b06b6 0x1c943c6877d0efe 0x10342cc80f106f7) (w 0x1ae63c6877d0efe 0x160c24d82db0b89 0x2904353866311c6 0x103435c84af117e)) (q (w 0x16643be83070efe 0x170a16dc78d0f16 0x16643c4855d0606 0x2904471878d0f16) (w 0xb6e3bb82db0f0e 0x29b42d98abd08b9 0x157c25d8473086a 0x1de43c085c30b8a))) (q (q (w 0xc1e3c480470706 0xdbc29085170f09 0x15c41b48a0d0d73 0x16ec25d83f3155a) (w 0x11c1c187790f02 0xb0c44a46ed891e 0x15b42da49fd8466 0x176c15f8335141b)) (q (w 0x15842af84b70c72 0x1e042e185c5060e 0x11c1c187410ef2 0x16b42b943078f12) (w 0x18e42ed822f112a 0xba42e386ed0972 0x27f418385a30b42 0x238c32489310606)))) (q (q (q (w 0x29ac31588d3106e 0x173445f8a4110e2 0x1d043bc87810f12 0x11c1c1877d0f1a) (w 0xda435c4307891e 0xebc556857109c6 0x42445646b987e6 0x176c0e0822f05ca)) (q (w 0x10f435c84bb0c72 0xc0c4fe8a590b86 0x24c43c4855d1136 0x178434588e30c92) (w 0x29044388a6b0c56 0x1e0418387870b9a 0x1df43c687410ef2 0xb6c24780470706))) (q (q (w 0xdbc46c43078eee 0x25ac45644bb8f0a 0x101436a46b98606 0x29b61d28aa08ddb) (w 0x176a550c0390652 0x226c2b981e9033e 0x19dc53b855b0ad2 0x148c27184eb0a1e)) (q (w 0x2a843c284bb06de 0x1d043c0877b0a72 0x15e43bb877d0f1a 0x1dfc16d804706b6) (w 0x198c45f89a9060e 0x29ac4988a4111c6 0x277424e4ab38f12 0x1e1c52c83a90aba))))))) (q (q (q (q (q (q (w 0xc1c3bf87771566 0x1e24520868b0cc6 0xee4005842a93bb 0x13ac25d80390652) (w 0x15e43be878d0a72 0x18d433a835d06b6 0x12cc3bc87810962 0xe0c183877f13ba)) (q (w 0x57a01cc2db008e 0x157444d85450382 0x27f401c87870752 0x18ac3bb878d0e82) (w 0x2904471868b0b9a 0x1e0425886350f12 0x1dfc4ee84b30ef2 0xb6c0238383060e))) (q (q (w 0xb6e27186ec8073 0x2142183c0a9124d 0x1dec3c384f30aba 0xdea194c78b0b32) (w 0x103441a84af096a 0xc41948ad90efe 0x16643c480390efa 0x285a194c78d0f16)) (q (w 0x11c4246837b94ca 0xe9422a83e88ddb 0x101420484a71562 0x15742af84e30afe) (w 0x209c3c285750a2e 0x10041cd8391105e 0x1d043bc878107e2 0x192445f86a70efa)))) (q (q (q (w 0x1664535893110e2 0x209c48a44098f1a 0x4b40a281490e4a 0x11e41628a1688ab) (w 0x1bb420484e090a3 0x1df4428870508aa 0x246c2e244098f1a 0x238c20484af0982)) (q (w 0x1e2c2cc87891482 0x45a204c3290f1a 0x1974270855d0802 0x20d41ed84af0f0e) (w 0x1154204877f081a 0xd6c37688510e0a 0x1e343c585990652 0x22fc35380390efa))) (q (q (w 0x29ac4988a4111c6 0x246c52841178f12 0x4cc51943298e4a 0x1aea1edc6e50e4a) (w 0x13a2194c3db0652 0xea42e98a070be2 0x2a842e38787061a 0x168c2d0878505d2)) (q (w 0x16e450a85230a5a 0x11c42468705058a 0x1e343a087790f02 0x238c33188bf106e) (w 0xe0c2bc87891482 0x15743c343db808e 0x20fc36085168813 0x12ac29183a50f0a))))) (q (q (q (q (w 0x1c1416289f50b72 0x11c42468393073e 0x102222ac0470f12 0x209c3c28575107e) (w 0x10041cd8391105e 0x57a204c04707e2 0x168c31a8335045e 0x12cc25885bf0a5a)) (q (w 0xb141ed85b9142a 0x123422a87050efe 0x1de43c084e108e2 0x1734315878d0e82) (w 0xe0c3c488bf106e 0x8cc19a43db808e 0x168417482c308ab 0x16fe2e385c50b46))) (q (q (w 0xea43b182db1451 0x15a216dca410d16 0x156453b865d83ae 0x2b4c25d83b909c6) (w 0x1dfc16d87871542 0x16fc17d891b0982 0x1e043c1877b095e 0x1df43c687410ef2)) (q (w 0x238c33185cd0c56 0xd6c01c87891482 0x45c023838306ba 0xca63b583288073) (w 0x45c204803907b6 0x24c42e6862b0f1a 0x138201cc78914d6 0x153a08bc39f0736)))) (q (q (q (w 0x15c21edc5590cba 0x138225dc3f30abe 0x138c243854f07aa 0x101454c857f0e0a) (w 0x16641d886d10956 0x15fa32ec8bf0d4e 0x1e14202851709c6 0x10041c8882f08ce)) (q (w 0x26e408b84e107e2 0x24c4194865d0062 0x22fc535862b0d4e 0x1e0c3bd87890b9a) (w 0x1e343c585990072 0x11c4243837a822f 0x12ac1d28a9e86f7 0x1ddc0af80f30c5a))) (q (q (w 0x148c296852b07e2 0xc0c48d830d0616 0xca42e186d309c2 0x19241bd87890aba) (w 0x2904438862b11c6 0x1e0408b87870b9a 0x166401c84530e82 0x25ca08bc78d0f16)) (q (w 0x45c25784c11236 0x45e3c6878b0b32 0x102c24b84930821 0xfa4295857f00d2) (w 0xda42bb84e307da 0x11b437288270a9e 0x1e041ff83d50796 0xfc43bf878b0e82)))))) (q (q (q (q (q (w 0x10461c8846c80d3 0x1a43c28a1b0f0d 0xfc420880310e9a 0x1924498832909c2) (w 0xdec31586a70cc6 0x22fc520887114d6 0x166401c87890b9a 0x45c3bf878d0f16)) (q (w 0x2ae42788a7680d3 0x246c2ad84c50062 0x2a942e285c10f0e 0x1e24520837b11c6) (w 0x166408b8069095e 0xe43c6877b0f16 0x45e42f840880d3 0x45c270896b0651))) (q (q (w 0x11c242878d0f12 0x236208bc03900d2 0x1b541b4837709c6 0x1e343c18423104a) (w 0xca6023848506ba 0x11b421383791245 0xc0c3bb8ad308d6 0x238c3c385bf05f6)) (q (w 0x173452082db0c56 0x1d043bc87810f06 0xd7426384af0706 0x1e24194877f06b6) (w 0x45c02384850f1a 0x15fa01cc03900d2 0xeec255406989ce 0x10b400580a7022f)))) (q (q (q (w 0x97c15142db943e 0xde607481248653 0x153c2ac83d91535 0x17ac2fc81ca86f7) (w 0x2954251846a8813 0x119e09d81248823 0x146428b802d032d 0xaa413e8268892f)) (q (w 0x17e60ca85eb8556 0x4ac23680670ca9 0x195656b84a68c5b 0x12a232ec303066d) (w 0xc0c45646bb81da 0xbd405282668d83 0x17dc0e446ed85e2 0xeb42a181c98ba6))) (q (q (w 0x22fc353857e8e83 0x1dae12e82aa8e9b 0xc61ae83610061 0x293a3bbc25d1245) (w 0x1b6e36d8835881a 0x1652428c9490b89 0x18bc27448d98852 0x25ce12f82f2924f)) (q (w 0x1632317c62f09d5 0x174a4eec58b1472 0xc924fac4eb0be2 0x7ec0f043258612) (w 0x286e2cc85c4940f 0x28ce11782330bb5 0x1abe31a86af0b4d 0x28f251cc5210a39))))) (q (q (q (q (w 0x109c2354a4f8202 0x2966029812694a3 0x270a532c26305f1 0x182c12649c3879a) (w 0x29de11f858c8c17 0x10ba35dc4290d75 0xe7c42d4a99887e 0x103422f4a9b8a2e)) (q (w 0x2a7e206845c88bf 0x1a3a550c599119d 0x92c2e7468f8c92 0x17762cc85dc8497) (w 0x2ac61cf81b50a6d 0x2ace2d185a105d1 0xb1e29682c70b71 0x216a55ec0dd0935))) (q (q (w 0x64c2774ad789da 0x1e72277c1db043a 0xbd43c74ad98a3a 0x76417a4add85f6) (w 0x2b86071874695bf 0x156c2ae85550f3d 0xce43608adc95c7 0xfac1d28ae295bb)) (q (w 0x2b9649888af0aea 0x2b94573c1bd0419 0x11b2572ca6b1182 0x13345724ae9890e) (w 0x1b9c1fc8ae90f2a 0xac3ba8843104e 0x4a4033807d00ea 0xfe45724aeb8f42)))) (q (q (q (w 0x1dd43d089a31086 0x2b72572c4cd0dce 0x2b76315860715ce 0x19c03e807515c9) (w 0x8140338ae495cf 0x18843604ae58102 0x2314423878f0266 0x38c07b80f50e4e)) (q (w 0x6fc192824e918b 0x83c17181a1057e 0x1b143348335041a 0x21c431586070bc2) (w 0x1e643d285cd108e 0xc0406b84cd063a 0x2bb411587a095db 0x3d439387970f1e))) (q (q (w 0x2bb604980e301ee 0x2bbe2cb858f0f45 0x2bb4578c1430249 0x2b9437380710e8e) (w 0x29f2572cae700ce 0x1e8411a88c514aa 0x49411a88c495db 0x1c1a462c1410f42)) (q (w 0x1e9457688c5058a 0x1c9a462c4cd08a6 0x23144544aed861e 0x1dd403c86e715ce) (w 0x282c38348c595ca 0x2b9445487a508f2 0x2bce462887d15ce 0x16dc2ba836b1565)))))))) (q (q (q (q (q (q (q (w 0x20dc49883ed058e 0x188431286271216 0x4f409242c7899a 0xcf4187872706d7) (w 0xfe411a82c5058e 0x1e4450587a10e0e 0x3d452a87990e8a 0x19c57987a510fa)) (q (w 0x1b9c57388a9118a 0xb1e572877500f2 0x1fa462c2c50f49 0x22cc3cb4ae5840a) (w 0x1c9c21384250f46 0x50c09e846b0dce 0x2b9e3d28125137e 0x15f4577caef10a1))) (q (q (w 0x121c3838131058a 0x1e5c235830f096a 0x3dc05280a70e4e 0xc741158ae701c6) (w 0xb1c3ca87a50f42 0x20bc2908ad88afb 0xcec31389310aee 0x1b9c16283f9026a)) (q (w 0x1d4014802b0e0e 0x12c08f874715d6 0xc743d2857d040a 0x2a0a417c7a10456) (w 0x11b256cc04f15c6 0x2b72575c02b137e 0x13456c86a114aa 0x2bac3a38a010dce)))) (q (q (q (w 0x1e8418e822b105e 0x15f4163879500ce 0x20be0ed82f88afb 0xb1454aca950c95) (w 0x1c9c383862d061e 0x2b9c09e81410b96 0x22a409289bf14aa 0x1e94163879500fa)) (q (w 0x1b9c3d083f9046a 0x2b662be877500f2 0xda4310890b07d9 0x1e3c23781330d82) (w 0x3d4053872713ca 0xfe456c80e301ee 0x1b9c45487a1046a 0x15f43ba807900fa))) (q (q (w 0xb1e03382c70f2a 0x12722bec4ed0ab1 0x223437347758752 0x14b41744ad9858e) (w 0x2b8c2ba4add8a56 0x137423583f9094a 0x1e8411a82c70252 0x13343ca4ae795b2)) (q (w 0x6f4313893115ce 0x1b04310861705ca 0x21f456c87a1046a 0x3f43c7830101ae) (w 0x18ac2e680e90e4e 0x3f43c7887d0d82 0x2b9e56c87a1046a 0x165c57182ed0b1d))))) (q (q (q (q (w 0x17142e383a5080a 0x22dc471849d0936 0x22cc31086230f46 0x12d411a80d70672) (w 0x2544ad4af3861e 0x9d4161805900b6 0xcf4087810d0936 0x1b1431585e7116e)) (q (w 0x1a0428640958d9e 0x5d43ce84e3093a 0x87c4838551074a 0x2b743cf81db15c6) (w 0x168c2ad855d0f46 0x17142e385a10b32 0x40c5798843012a 0x1e4408284b5061e))) (q (q (w 0x35c16387990e8a 0x2b643d082350f4a 0x140018ae70f2e 0x21f435c4095802e) (w 0x25439380e70f1e 0x25656c87a1046a 0x1b0213ac0e515c1 0x14c3c78ae314a6)) (q (w 0x1e8411a80f900a2 0x2b9c3cb84b515b2 0xb145774681861e 0x50443e87071166) (w 0x4a405280f5014e 0x12d418786810e8e 0x1e9416382750e4e 0x1e5c56c87a1046a)))) (q (q (q (w 0x279404a427595ce 0xb1c52d8ae704ea 0xbe204ac2c70256 0x177c4d3427583be) (w 0xafc1858336858f 0xcdc13b85c48bbf 0x8942e946818616 0x130c1b347458446)) (q (w 0x3f42564799898a 0xbd413f82f89167 0x44006874695c3 0x13145764ae38f36) (w 0x2bb62cc857e95cf 0x2b8a577c0a50b1d 0x10fc2c54ae3800e 0x76c17a4af38892))) (q (q (w 0x2bce2768af295eb 0x243654f840d1219 0x87a127c09d049d 0x49a43cc21d10f2) (w 0x2bde0738a9f827a 0x26cc25681db0775 0xea42a34af985f2 0xdbc33f883495f7)) (q (w 0x103432b88348cff 0x3e407a87468caf 0x15441e783b8906b 0x1e6c5714afd8ab2) (w 0x2bfe13182f295c7 0x22c04681b31455 0x8ac2918a1c9457 0x213e427850e943b)))))) (q (q (q (q (q (w 0x2c0616285230b72 0x2c0e08c809f0239 0x2a7655584ed1539 0x4a4582c02b08d9) (w 0x2c260c48218960f 0x2c2e17a80a505e1 0x15d2586c2490b01 0x111c2544b0f8ab6)) (q (w 0x269c0e2886a888f 0x26cc223836690d7 0x172c15a898a888f 0x2c4613f83169317) (w 0x21424c5c3011315 0x2a642364b138606 0x2c5e0b381e4962b 0x16542c5828304c9))) (q (q (w 0x2c6e1c983809633 0x109458ec46f08d6 0x162c1418594963f 0x9942ca42838846) (w 0x2b2a590c4230506 0xb1c3604b2383b2 0x6441544b25846a 0xc0c17987aa964f)) (q (w 0x55410f4b2985f6 0x6bc0cb4b2b82ae 0x82a0cbc5170a3e 0x4cc4564b2d838a) (w 0x4d441e4b2f8602 0x2cce1ec85689663 0x281e2ac8a070a9d 0x5a40d582690549)))) (q (q (q (w 0x15fa59ac5eb0332 0x9242c14b3789ca 0x2cee4b085829673 0xa5a59ec6070415) (w 0x13dc4ad4b3f8492 0x1ac1074b41868e 0x7ec10180569687 0x11ac0158b1a80af)) (q (w 0x8042b44b1b88de 0x2cd401485ea968b 0xa4015851e968f 0x2d2e2cc85b49693) (w 0x111a5a6c23f12d1 0x23f4237846b06ee 0x2d46238846c969f 0x29a421684410955))) (q (q (w 0x259e0ba896694d3 0x181c2f0820b05c2 0x1ade35b85c296a7 0xb825aac4410859) (w 0xc1618f8241060a 0x262a18fc5990ff1 0x5d44de498b8492 0x16402d895a937b)) (q (w 0x364056810c80b3 0x256e272858080b7 0x2d5e2a883cf0ab1 0xfb249fc22b127d) (w 0xfe42bb4b5986de 0xec425f84aa96b7 0x15445a282f496bb 0x265c2e64b4596ae))))) (q (q (q (q (w 0x18f25afc303132f 0x2d86405800d000e 0x2d8e0088a0b0f61 0x1ec400680070e95) (w 0x2d9e07e82f896cb 0x8625b4c07d0251 0x34003815702aa 0x12c2e44b6b82e6)) (q (w 0xbd22e4c21b0432 0x2c2c2e44b6d81f2 0x2dae0088b6a96df 0x73c5b7cb6f05e9) (w 0x17ce0fe85f296e3 0x2dce2518441085d 0xaaa35bc6b70b69 0x148c35b4b75831e))) (q (q (w 0x110c3a14b778aba 0x1f44c84b798b1a 0x9f414f82ce96f7 0x2b041bf4b7d8356) (w 0xaac052812496ff 0xe8c1cb851c9703 0x2e16276851e9707 0xbc25c3c4ed0a31)) (q (w 0x6ac10c4b89850a 0x4fc4c14b8b8362 0x2e3e42a8666971b 0xeea5c8c4410855) (w 0x21e25c9c4ad1366 0x4aa5cac21f03a6 0x75c1834b9780fe 0x1f40954b9985f2)))) (q (q (q (w 0x73c4c882f49737 0x2e7e18d8094973b 0x85a5c4c27d1711 0x87a10bc1b10356) (w 0xfe44e64ba1831e 0xdbc3db8523046a 0x6443d98b1b0f56 0xc643dd82ab02ea)) (q (w 0x3d405280a70dd2 0x152408d8b9f00f2 0x11c446b49cd8632 0x19bc06787d91747) (w 0x39c01a8a11016a 0xd541a6835911ee 0x56c0b186710e96 0x1ec03c811f139a))) (q (q (w 0xc64156811b00fa 0x2e7c16582c90a92 0x2d45d180ce939b 0x1c943c682ad0062) (w 0x8c01489eb0f16 0x1dfc5cf82c9023e 0x3d407c892314ba 0xc742a4888501ce)) (q (w 0x424e6c11b139a 0x46a52ec0f50f62 0x23d418e8a7f00fa 0x5cc52e8b6501f2) (w 0xb242a48319139a 0x8724e6cb9f0596 0x108c0814a5d80fa 0xaac0c8838096cb))))))) (q (q (q (q (q (w 0x11bc2358393014a 0x2e8e4428925014e 0x2c6c5d2c19100fd 0x2ea611e85c8974f) (w 0x27340a182d502da 0x4a4028800b11fa 0x2e8c44281ab0096 0x2eac10f88849757)) (q (w 0x2e8e5d1804b00a2 0x12d411a8a971435 0x1ee43dd87b7061e 0x2c6c21284270f5a) (w 0x2494092812d055a 0x4ac03c86e900f6 0x24e254bc7291746 0xfe41f68645106e))) (q (q (w 0x11c43dc86e90b96 0x11bc1b487b70f76 0xaac13080a908d6 0x1e403382ad0322) (w 0x4f454b49398256 0x1ec49281251272 0x221418c8ba30256 0x2a5e13e82aa9273)) (q (w 0x273444282d5031e 0x6ac52e88849747 0x24e649c8ba30362 0x176c52ec67709d1) (w 0x2eae1d483e89747 0x5249cc93910f9 0x2eb603e807900f6 0x2ebe4d7802d1629)))) (q (q (q (w 0x87a56cc31b15b1 0x2ece1558bb185da 0x3e456c8925031e 0x2b6649c8bad0256) (w 0x974155821505f1 0xa1e143846a976b 0x1e45da831b0dcd 0x24e456c80f50256)) (q (w 0x55c2128b9295b3 0x76407e89991736 0x9741684bb583b6 0x2e6c0ab89cd050e) (w 0x199a5dbc93903b2 0x2a4e24c83691526 0x73c4a8831705e5 0x2e6c0ab8bb70152))) (q (q (w 0x1e4a5dbc93903b2 0x2edc009831b124a 0x2ede49c81d91736 0x23fe07a892511fd) (w 0x273447f8b7505a1 0x24e45db82ed03b2 0x55c3b58b9e976f 0x2e6c095821511fa)) (q (w 0x24e40ec8bb701ce 0x1f418d88a8976f 0x3e409248a9840a 0x85c5c482cc9773) (w 0x273449c8bb71152 0x249403e8ba0859b 0x24e45db88fb059a 0x22a608f82f4859b))))) (q (q (q (q (w 0x1daa5d0c31b0f2d 0x2041688005174e 0x3d409588fb15b2 0xb464e682cd1272) (w 0x3d416880a905f1 0xb3649c8bb7059a 0xb52168c31d14fd 0x273449c81ab1712)) (q (w 0x59c09e831694ff 0xbac092827d05aa 0x210c4e682ab1272 0x1d449242eb859a) (w 0x13742354ad980e2 0xac58a8a5e976f 0x22a25ddc925162b 0xbae49c8a7f05d6))) (q (q (w 0x49407c80fd1775 0x29fc3b589eb05d6 0xbae49c82cd1086 0x3f4217831d0061) (w 0x2edc42189eb0ed6 0x24e417581290256 0xbd2175ca7f059a 0xac49248a981fa)) (q (w 0x26bc1554a7f809a 0x4ac07c82ed124a 0x2e9a5dbc46f14fe 0x1dac143812b0276) (w 0x2c07a88e704ba 0xb42143cbb7000a 0x210c12e8b9912a2 0xa1c07a876b0356)))) (q (q (q (w 0x24e4166884305d6 0x273416a4b99939a 0x2eee4a08582976f 0x5ac0f18b5d1371) (w 0x10bc13e8bb702ce 0xa421f89eb0556 0x13453f892508da 0xbac14388fd0256)) (q (w 0x273449c82cd1086 0x1b2415542879732 0xa1c07c82ed124a 0x24e442182eb1732) (w 0x191c1f74287859a 0x166440d42cd8b96 0x191e2cc86fa85d7 0x3e4093804d05e9))) (w 0xd93 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(24,14295613486),(27,515043509127709532471063355532),(28,95663820357678),(31,827043686533885362014318592070),(35,133604085973038),(43,8744666513181148037259),(44,16616688715103144019930474951534026758),(45,703177750965524787600633831443),(52,111838699131638170830815314),(74,1490998),(89,544757697290793403921059741836),(120,4280068013498871275549),(136,121508115734677),(139,8634067138824306376842),(141,1253518),(144,84672664182923),(165,80273610948643),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(175,14905419600110310195234),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(185,107214464712872),(193,10847144907794660253702),(194,10847144912192706764806),(203,8523413684433464967302),(204,1035923583082487942),(205,1035927981128999046),(228,2028384577127457100133599765872650),(229,10994736874783114616842),(230,10994736881380184383498),(232,792729753295634571),(240,837765199746654346),(241,1053937981860438154),(242,1053944578930204810),(243,1053944579064422538),(267,833262149740863630),(275,13577348635934796931113),(293,963152109616575732607795412998),(294,11289668611578937106450),(295,282280555164959807612756787240),(296,2312442300355490579888528234397714),(298,101167352160403),(306,837769598330101906),(307,1089971177462849682),(308,1089973376486105234),(314,1058448728715903115),(317,126034796609696959604080660),(321,1094498968963571893),(323,14429921343),(355,1445717609974202416),(358,27808651527893742229381134),(360,810743601982406719),(361,11806195461140489961489),(365,599233709292125307270466207938),(371,3468267141473241481242),(372,2292182186367447838471540521107490),(373,1089999760805240938),(386,1414162722278776874),(387,1053958323832209555),(399,1089990964712218714),(402,7708172398799740258523926007078941),(404,1094477526137757862),(425,14794739153262386675778),(437,1286298),(440,2028456387322249135360833805762570),(441,12322888963682014994439),(442,12027736550504451858438),(444,14698152093),(445,129207784677578),(447,117661167575174),(448,126457260597382),(471,1630361895557636173),(474,571994192429384540482069487754),(476,119860459298954),(477,128656552321162),(493,1058470170937868475),(516,2150183021712667094620374800023562),(519,2028466291749516060052333485178886),(520,995415928669397025),(521,12470404365078758055954),(522,12470512451469814947858),(527,36574286084318489179586585),(533,981902380739747986),(534,1089988771796639890),(535,1089990970819895442),(545,133605831123122),(547,68916852369334729025536154),(549,1777806),(552,299616552525281457371286798416),(554,11806425148020893351977),(559,103367400751576146292432918),(563,10537353361),(577,8412683683694915371161),(580,14631485535),(587,8560329705972183711912),(605,202317723664461),(627,194620672491619),(628,194621209362531),(629,194621209395299),(631,562083417637688967639709368455),(632,16242229475),(633,133056612294850),(660,10335928353),(663,13282160193960348811304),(664,13282196222757367775272),(665,7302553858654636807934968194465862),(666,1049465172316979367),(667,15638003880),(676,1261721),(689,2271899778577775247328590166507564),(690,1094475326443274303),(691,15906717868),(692,15906472108),(702,1094503917571096746),(707,100949254004975754705297488),(723,13724918087124272185396),(724,16443408564),(735,517282369294109227816516188389196643663906),(740,7158129430352400441490),(742,28991799358),(743,14351864145614343323654),(744,3121521),(745,14315123789751604543522),(746,963869287847886934),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,4464630030378300047416),(751,1441218405373222944),(752,3547451),(753,34156102430733996644778044),(754,3514653),(755,3547421),(756,3318049),(757,1089973376687325330),(758,14794739135668052885538),(759,14499591248083033849922),(760,3187043),(761,480377259350914093897645138054),(762,3186983),(763,3186987),(764,8929264565456209068167),(765,3350827),(766,18740564029514220810010638),(769,20334755902),(770,2744623),(771,3547439),(772,3186995),(773,14757656497436332810258),(774,3187015),(775,3383607),(776,3449143),(777,257522660594037598166517596182),(778,3547447),(779,3383611),(780,3468267142023601340442),(781,267427389981714209783853432858),(782,8560329705974331408578),(783,80273610948675),(789,3547457),(790,12323397936965328027728),(791,282282369181081207639739269186),(792,3318091),(793,1044962122311065775),(794,14942313105852063088706),(795,80273610948709),(796,15052993570294320398402),(797,1035908187906162790),(798,1089951383434608754),(799,80273610948720),(800,3468402267056396288026),(803,1089950282781990928),(804,3514703),(807,3187027),(810,8929215044004330766538),(811,284757342343890301735884374042),(812,3468267139824309649430),(813,13208413754460270772294),(814,1441185969578901536),(816,8670992143371883397274),(817,3416411),(820,3514715),(822,963850593868234838),(823,702641815480746012),(824,80273610948728),(825,1053922586415644778),(828,1950092727538876448),(830,36574286196931022201487422),(831,284757342343890301735884374030),(832,14020966698481713848352),(835,13318999609771288756258),(836,3383659),(837,3416427),(838,990912328639324365),(839,2974031),(841,262474119589653374185372729350),(842,125903880405126),(846,100617193595046),(847,116560246309013),(849,3121523),(850,34760417784597621097512998),(851,3449203),(855,2434178864865468816033824912195636),(857,15705358563),(859,4464634542775094181944),(860,423372453793103904),(861,1094495670428213395),(864,175925820260384),(865,8929287106547042967691),(867,111611168899211),(868,103366643679371),(872,129207314825421),(873,36574286196933771651694654),(874,1094500068944937170),(875,34155991687202664849211424),(876,133056142303399),(877,34760417766588171598618686),(878,100617260490887),(881,122408203798455938494070850),(886,8929070911221921120426),(897,684627416971264024),(913,68915929865480813025755282),(928,4036581900697005561276713351419411312733913122),(929,16443408569),(930,14315123789751940145186),(931,819735405792378934),(933,837749804301860922),(934,4280162592940142247998),(935,119858445148206),(936,12765628835850292445210),(938,14315123807345938333762),(940,981864992377716826),(942,11806195462790361382941),(943,23287545918),(945,3948026620722459328574),(947,16617155289764583561958767352223170594),(949,102816619479187),(951,1053937981860438171),(953,1035943925054292115),(954,12765628835850359627802),(955,56524034381554891686461486),(972,1026942224498704541),(995,127008023134343),(1042,1094495120471548102),(1043,95667176218673),(1044,196819561537603),(1045,196819561537571),(1046,1026940026280878283),(1047,1058448728716075162),(1048,3383655),(1049,423372453860212768),(1050,842273196279382070),(1051,3449209),(1052,3088705),(1053,3088753),(1054,11806425166162566578193),(1055,1094503917638443206),(1056,3383599),(1057,12215238719),(1058,13872496542763753201752),(1059,27716730942),(1060,299612924825278217823925354518),(1061,34155991687202664580775968),(1062,8966176092744169717970),(1063,1697914241036107814),(1064,4280058990355221512224),(1065,3481959),(1066,1914086473058533414),(1067,270363),(1068,12282380345),(1069,1040456873416392902),(1070,3023183),(1071,24763940926),(1072,133603012305043),(1073,8966158066798841749651),(1074,1058448728514674830),(1075,103366643630123),(1076,133603213639863),(1077,279806790595928940866865324046),(1078,1094478076094898346),(1079,11806425148020624842784),(1080,28723363902),(1081,85769423659067),(1082,103366643630131),(1083,133603280773267),(1084,8633913992245169733770),(1085,15839617219),(1086,12483739711),(1087,120960977617043),(1088,1049439330438029478),(1089,91277847263391892245962766),(1090,12483674175),(1091,111225640025567413313937456),(1092,1044962120431952007),(1093,8965991420966902775942),(1094,1187982),(1095,1396182408629731366),(1096,109413756493959),(1097,133605831139541),(1098,175925820325936),(1099,8633918497494601515146),(1100,4169229903825853562918),(1101,1711434386102509621),(1102,14430118089),(1103,1044962122311065769),(1104,36574175489444981777039408),(1105,8707921645472109117579),(1106,18740564079055466381180954),(1107,118207768854664),(1108,120409141239978),(1109,10738704531),(1110,1441184870067208224),(1111,3481935),(1112,299616551824215101230518034457),(1113,120410617757883),(1114,707150362641645626),(1115,3383643),(1116,3416379),(1117,3121499),(1118,2028448957264014187371642338213922),(1119,28186492990),(1120,3481903),(1121,28714054462873773724016654),(1122,100059383775257),(1123,64080595611984007657504902),(1124,986383986308726830),(1125,117658147143775),(1126,14765744323),(1127,36574286084318489246892064),(1128,2629943),(1129,3449175),(1130,3383639),(1131,4464630029828544200733),(1132,1094498968963268755),(1133,3468267135425726169102),(1134,133605831188693),(1135,117659958689849),(1136,127005875388591),(1137,3416445),(1138,96218006110347),(1139,12550668435),(1140,133606032556210),(1141,16309330098),(1142,103366643826827),(1143,842270997189091467),(1144,14698373262),(1145,120411020517523),(1146,873798942822842502),(1147,102814740168794),(1148,11745312907),(1149,12550791307),(1150,1761475),(1151,7932942210046838751295),(1152,129204361674891),(1153,1062978718233223343),(1154,1026938926634991810),(1155,1094504467595583658),(1156,14698152083),(1157,3383631),(1158,284754622187009192525403045914),(1159,1040432130981970062),(1160,8486484121853924925523),(1161,8929260079443331440723),(1162,423372453054775325),(1163,1035930179346415677),(1164,1089973374874959933),(1165,95667981099054),(1166,128653330300989),(1167,15503745190),(1168,13208413754460270542886),(1169,783706608773414958),(1170,968374534997622918),(1171,282281160255261593010564563010),(1172,16309330130),(1173,842269899086741643),(1174,118761685950611),(1175,102816686727315),(1176,3481969),(1177,247615514018863101733507317766),(1178,129206173802669),(1179,15906513068),(1181,36574249303445074409619530),(1182,36574175489444981777236024),(1183,34156139369241644710051854),(1184,3383667),(1185,3039553),(1186,10537353369),(1187,14497276099),(1188,1715905546915610656),(1189,3121515),(1190,68916852360328079795093698),(1191,1855549573910167608),(1192,102816753819802),(1193,4464634542775094444088),(1194,120409073909902),(1195,28714165183877209697525786),(1196,2028448957264014187361744988487686),(1197,13651113095330943262770),(1198,842258352066740240),(1199,102816283836477),(1200,3416435),(1201,4464630028178874105906),(1202,128649974456375),(1203,101167351095335),(1204,1666398390298755122),(1205,21542715454),(1206,2580783),(1207,10201014327),(1208,837765196256469035),(1209,1094478076094898330),(1210,120960977617083),(1211,130870463152294965243363354),(1212,13208332681418425950255),(1213,129207784136843),(1214,129207784038539),(1215,11806461176817576706080),(1216,13872496541113814548536),(1217,10738606215),(1218,284754923200821343185275166746),(1219,13651108582383788974135),(1220,11476926603),(1221,284754923200816826941062717462),(1222,990912328639144083),(1223,3481963),(1224,103915594293390),(1225,96218677321870),(1226,94904919870141509616984090),(1227,3468267142023601340458),(1228,14698438810),(1229,2312442308819152052944432278290450),(1230,2028463815567242959403672777801746),(1231,1693481561116835896),(1232,11678122033),(1233,9664077871),(1234,1711429987989159996),(1235,1657386792460615728),(1236,3449191),(1237,8412710713539956375746),(1238,792729752423219339),(1239,118211594215559),(1240,8412710712439907877058),(1241,120410617782426),(1242,14698045582),(1243,99517681959056),(1244,1026940026482163906),(1245,8043730777923791315082),(1246,12281339943),(1247,1777818),(1248,101716906582168),(1249,8412710709141305884866),(1250,1026942225773822146),(1251,1810586),(1252,13872496542762007986201),(1253,14832320654),(1254,12416393279),(1255,4169446097500903030832),(1256,1035929630799093894),(1257,1035928531555958918),(1258,8486326528306452783238),(1259,981864992377716831),(1260,15369715807),(1261,16616688732438838669006218255830958086),(1262,9003105606939157643476),(1263,14630715487),(1264,8043730760880152952927),(1265,87971266175115),(1266,119858982019126),(1267,119856968753176),(1268,134156726853683),(1269,133603213631654),(1270,100617260679225),(1271,15369683039),(1272,963850593868234847),(1273,1094477526070542490),(1274,282282369181081190045405478946),(1275,117657408626704),(1276,117659421892654),(1277,14362214495),(1278,1441218408795824169),(1279,10335953038),(1280,10335953035),(1281,133605361385687),(1282,783707158931955850),(1283,8670987639222433071242),(1284,1094498968963555482),(1285,12550611091),(1286,113643491678320666631143473),(1287,93468153200689),(1288,1094498968359362743),(1289,12349530151),(1290,4464634535077439062072),(1291,4464630031477811691576),(1292,990912328303329419),(1293,1711434386572542012),(1294,299615645461891769839768690720),(1295,8634067138824709439682),(1296,1441185969377378333),(1297,120409141239986),(1298,15089887045795744907298),(1299,8670992152169519997106),(1300,1630365194696540234),(1301,62871485144761566481203340),(1302,1026940025743884441),(1303,264948790558054204299589271594),(1304,120960977551547),(1305,15089945614031377539106),(1306,10268844174),(1307,1657391190910009385),(1308,127006881923177),(1309,1099011914909311159),(1310,8966176068551893532811),(1311,3468267142023601274906),(1312,27918057534),(1313,100616656593031),(1314,25569247294),(1315,522476936711864382),(1316,226507180834876),(1317,1044962122311196807),(1318,133602676686911),(1319,8966176086144348250251),(1320,133605160050835),(1321,176478864769084),(1322,1261601),(1323,3514711),(1324,111611168800907),(1325,1163297),(1326,224308023312483),(1327,118211594018951),(1328,1310747),(1329,1103484725191131290),(1330,1094477525197996179),(1331,20106865608529699711243525526577840162),(1332,599229175598864247485581377675),(1333,28454928446),(1334,12766097270135124099163),(1335,14430150866),(1336,4169450606599028211774),(1337,1914091971287842864),(1338,127005942538375),(1339,134156727894067),(1340,1053937981860438159),(1341,202867680837692),(1342,423372453591777312),(1344,134156727500883),(1345,1657386792527462417),(1346,8043618171440365387911),(1347,1310735),(1348,145657470096019569166547312004427082432546),(1349,12281389107),(1350,12765867526630610264146),(1351,12550668445),(1352,423372453860278304),(1353,60147527928094857838018574),(1354,1508738864276439072),(1355,101717107974310),(1356,1089990971155439762),(1357,1040456873416532166),(1358,1094503917571113162),(1359,10537353358),(1360,36574249190830341827788832),(1361,113652604392412726822567977),(1362,14020070494803673833564),(1363,856719797112265680849350508615),(1364,127008090284167),(1365,1094504467595583690),(1366,1504253958830006342),(1367,1058466873409224843),(1368,15638143153),(1369,2454461274167221145002836253540386),(1370,916177787583101432530488442964),(1371,1040450275608510665),(1372,127008090284233),(1373,14698373280),(1374,104575551798932480008347677),(1375,1058470172011749515),(1376,127008761258150),(1377,16443408573),(1378,73450951463264434129682626),(1379,1089975025887764626),(1380,73146911988722182323912850),(1381,8929066404872709161106),(1382,118761685852295),(1383,68916704772860842610278535),(1384,73449401720555920811966598),(1385,1058449279075721355),(1386,1855517135095595040),(1387,8966176092744169619654),(1388,968374534997680271),(1389,101167351947411),(1390,2454451369437833468400015279292450),(1391,846779546028163211),(1392,102816485294234),(1393,819754099772031030),(1394,648596970684858415),(1395,995408229805039670),(1396,14430027929),(1397,118207835922567),(1398,1666398390298886226),(1399,1099011913835307155),(1400,1261713),(1401,1094503917571219669),(1402,1058449279075868826),(1403,12550643854),(1404,66196437098682903925309578),(1405,1630361895557619754),(1406,1058470171877130378),(1407,1094478076094660755),(1408,36574175471422335722242073),(1409,8117414157133615882380),(1410,118761685377159),(1411,118761685516423),(1412,1040428282691272873),(1413,103366643761299),(1414,13651113095330338922551),(1415,1657454962584191024),(1416,103915862720668),(1417,4280058990355154403360),(1418,8929206034601488801927),(1419,1053944578863079562),(1420,8966135548799832473746),(1421,126458267320463),(1422,126458267320454),(1423,1035948325248065670),(1424,73450582456316567458594962),(1425,73146911988719982226849931),(1426,4169446089802912104465),(1427,127005942538415),(1428,963868187127627837),(1429,7158124910807975280774),(1430,91277847263391892245962790),(1431,1441184319573041169),(1432,11806425166162566520849),(1433,15906611372),(1434,73148498426729119146459270),(1435,13651113095330943262802),(1436,13651113095329265180727),(1437,1878064824006098994),(1438,15975159617400802197542),(1439,93695994050526330485137446),(1440,245127845437653925773738852358),(1441,11142112670088899641361),(1442,1058470169796755610),(1443,73148498426729119146459279),(1444,127008760782983),(1445,1693419988063158328),(1446,1666430276538884178),(1447,8523422703179806687386),(1448,14430027865),(1449,8782738975626274227393163868626986),(1450,1089992620221554834),(1451,129207784546474),(1452,12322888963682485272590),(1453,1657386792259026961),(1454,129207314784410),(1455,423372453793120298),(1456,8929034874177625145458),(1457,6641602578040591900730),(1458,601703846640862854327546560650),(1459,120409074057386),(1460,11745362055),(1461,8412526042313250930856),(1462,103366643761291),(1463,7158183480145401471146),(1464,7158183480145401471149),(1465,1089992620019769490),(1466,100617260753031),(1467,36574286196933221828493368),(1468,133605830893746),(1469,103915594293383),(1470,12416606375),(1471,8523413693230698774662),(1472,100616455323795),(1473,127007083249801),(1474,1094503917571063974),(1475,1094503917638443174),(1476,102816753819818),(1477,101716571013289),(1478,10268844167),(1479,1562805702123634726),(1480,995415378779332754),(1481,1053962723422060682),(1482,6862977020473640075402),(1483,783711007222612102),(1485,11745312903),(1486,842269349196808334),(1487,1491007),(1488,119858981978175),(1489,282281160255261575416230772770),(1490,69822218343256124740944006),(1491,532377692250503797528197152902),(1492,480373632093781352349372137616),(1493,12322906978081263190086),(1494,96217066496016),(1495,8929206034602898112647),(1496,6899888524119080394894),(1497,6899906538517589876878),(1498,986406528444915883),(1500,12550668427),(1501,1860050425496617010)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22404783d700c9 0xeac1d3840e80cb 0x103e0ed8afc811f 0x2b8a49cc31b0f39) (w 0xc6c3934a7f8636 0x2e660ed855895fb 0x1e8a540c5971501 0xd742634bb78636)) (q (w 0x10041b34bbd86b6 0xf143b34bbf87fe 0x15c40f781a504e6 0x7be2b985c30b82) (w 0x1d9e2a880550a9d 0x2e2c10e804d03c9 0x2f060d881ab02ce 0x8ac5e1c5230ae5))) (q (q (w 0x21c432483ea978b 0x12a25e3c4cb0752 0x15745384bc981e6 0x6e41cf853694e3) (w 0x2f360e285429797 0xe7e1cf8393107d 0xaa25e7c537092d 0x142154bd18372)) (q (w 0x18141074bd386fe 0x2f565bc82a48c0b 0x992458c4791161 0x18242e94bd78552) (w 0x139442a8a6a8c13 0x2f664e680d090ab 0x2f6e3dd84790e11 0x2f763d284790e0d)))) (q (q (q (w 0x2f7e38184790ce1 0xbe03e818f005d 0x100a5f0c36f0a1d 0x5525f1c35d06c2) (w 0x19b25f2c0f701f6 0x29c2354be7924a 0x1a8e35185c297d3 0x11b25f5c04d0431)) (q (w 0x7744514bed8702 0x2fae5f5821c9147 0x2fbe0da81af0439 0x4ac07c80f517cd) (w 0x24ae03d892a97e3 0xea42728b8f093d 0x103c3e84b8f8b96 0x18ec206836f171e))) (q (q (w 0x20d450881910fb2 0x56c336831b069a 0x23dc07a88ff02aa 0x5d406b80fd01f2) (w 0x1e525c7c12b11ff 0xd3c2794bf38636 0x2fd6229848889e7 0x14d25b9c0a716e5)) (q (w 0xd344e145358a02 0x1c8e00887229387 0x1b0a22fc4c908bd 0xd341da46c389fe) (w 0x161e2658586876b 0x287a5a0c1531681 0x24a436a4bf7919a 0x266e1a2899a8dab))))) (q (q (q (q (w 0x1aba2fcc0050bf1 0x132c36d46af89fa 0x262e098898a8db7 0xba249fc31d127d) (w 0x132c32b42e989f6 0x2b7627c8adc8caf 0x17f2559c4fb1565 0xc6435c45fd863a)) (q (w 0x2d7e18c8b5e8d73 0x111a16dc8cd05b5 0xc7450e44479332 0x2e9e0148ba6943b) (w 0xee2190c32116a5 0x2d4e2a7855100aa 0x2c8a391c1730e45 0x132c3b14b238016))) (q (q (w 0x2436264890c8ec7 0x19fa277c00909dd 0xc04419467f899a 0x110c2d4858c97f3) (w 0x2ff60c785ea97f7 0x4aa5ffc30f10a1 0x292c1bf4c0180ce 0x2a12525c83f09da)) (q (w 0xee2542c12b0006 0x9841554c038796 0x14645608536980b 0x302656d8124980f) (w 0x302e03d80e5024d 0x24824d6c07b1359 0x1a1c2984c0d86de 0x1a1e1b4851c8a63)))) (q (q (q (w 0x552607c1990551 0x2232608c2a9031e 0x2d5c2b44c1380f2 0x148c4114c158aa2) (w 0x148c40e4c17902a 0x445954c199022 0x3400886709837 0x147a60ec80f000e)) (q (w 0x24c45874b7f96fe 0x2447e866c961f 0x30862cc87ea983f 0xfa2611c2870549) (w 0x97c5bc4aa7954e 0x309e206857e984b 0xa92614c4c51371 0x166440547778eee))) (q (q (w 0x16645b04c2b901e 0x1c00680110ce2 0x440ad4c2d9856 0x30be27f8007001a) (w 0x552618c2530e45 0xfe437d4c338022 0x30de2cc881e986b 0x30e639f84b50ff5)) (q (w 0x30ee39e84b50ff1 0xeea0f6c1ed0391 0x2f743ca4c3d8796 0x30fe29185b497bb) (w 0xf6a620c1db16dd 0xf6e1a7834b06ae 0x43405680af00b1 0x108c2c54059821e)))))) (q (q (q (q (q (w 0x43e18789a4815b 0x17464d285d1134d 0xbe417a83131861 0x311661882a49887) (w 0x28cc31c418b8316 0x23f41c989b0988f 0xaa21c9c46b08de 0x7f410c49b18052)) (q (w 0x30540ff85509893 0xaa40c68c309897 0x291450d4c4d854a 0x126c54085c4989f) (w 0x211c33486c51503 0x3fc2e44c5190e2 0x31561b7851098a7 0xba456e84750b65))) (q (q (w 0x11e405e884898af 0x92414c48498576 0x1a8e351858098b3 0x2e265c48b8b185d) (w 0x63428c81b91899 0x298e5318a3a98b7 0x3176438864907dd 0x4cc18782350dad)) (q (w 0x128c4e346d78b96 0x1c3c4dc846b13ce 0x1c544f384cd097e 0x18842df4c5f8e1a) (w 0x3186520884711c6 0x1c5400680110e05 0x163a631c715000e 0x1c3394c65860e)))) (q (q (q (w 0x319e4018011001a 0x31a6008800702ad 0x186a635c8850071 0x184a30dc319038a) (w 0xc6459f461382fe 0x2eae2658baa967f 0x523a8c4cb0ea1 0x1c31d4c6d801a)) (q (w 0x31be3ff800d0022 0x17325b0c01116c1 0x5fc40b4b3d967a 0xe4c2544c718f4a) (w 0x2092639c4231366 0x29aa1ccc3910732 0xc6430c48258632 0x14342cb89e88c33))) (q (q (w 0x18444d485b5111e 0x11243a149e9906e 0x31d60de820a8893 0xce2624cc491711) (w 0x62c1544c778456 0x91e123829c8317 0x165c2ed85610b85 0x138c275858d0cee)) (q (w 0xb8c02081ca98f3 0x57a0e5c31905c2 0x15842b94c7b84ee 0x2ce62068b3898fb) (w 0x31fe1ce80870069 0xfac1b783a91021 0x294c44a4c8187da 0x2f362ae8bcc94a7))))) (q (q (q (q (w 0x23404581b30475 0x29f615b8a7c9907 0xd3c1a683590da9 0x321612f858e86b3) (w 0x3042643c0a908d5 0x5b44e04c89925e 0x322e1fc89ce9383 0x82c0b38175180d)) (q (w 0x1bba646c1bd03c2 0x4b41f88083011a 0x323e5e287e88107 0x24fc18e83e7108d) (w 0x323a1f3c7e90a46 0xf9e29f83e70d2e 0x1eac49fc25f17a9 0x26b46048c109923))) (q (q (w 0x16642d189f49927 0x3256014866c93eb 0x3182512c30b1449 0xe2c09684e1095e) (w 0x18ac2bb833907e2 0x11c453585cd1262 0xe2c2af862e98c3 0x15dc2b985990b42)) (q (w 0x189c41b89310b6a 0xba2317c3350c4a 0x170c2bb84390716 0x189c47189310b8a) (w 0x2da44654c978c46 0xce409688cb824a 0xb0c2d782bf192e 0x1f843de8c610c5e)))) (q (q (q (w 0xcd22d7c7ed0ea6 0x27d241cc5b91072 0x24c442285730ac2 0x148c3128627106e) (w 0x27d44988c7c98c3 0x232c291867d14d6 0xb0c6308339025a 0x1d4c3f085af1072)) (q (w 0x16be3f487ed0a46 0x1eac0ed8c4b16dd 0x232e3df82fb0606 0x16be3f384e30b5e) (w 0x325a63ec0e50cd9 0x31844fa862f057e 0x15840de820b02f2 0x24c45e2855b0aa2))) (q (q (w 0x1ef431086271082 0x1f9c27187530fc2 0x1df43f687e90a46 0x26c43364c618b5e) (w 0x3024092811b0096 0x325e162870f025a 0xce419a82ad11be 0x82a630c7ed18c2)) (q (w 0xab446f8a139426 0x16f42a885b5037a 0x20dc4988bc50ab6 0x188431286271082) (w 0x2a3a64cc7ed0a46 0xc0c3d5833b025a 0x326464dc30f0e5e 0x3545ab8a2c9933))))))) (q (q (q (q (q (q (w 0xaa40c5802503ae 0x1c3c49781450cda 0x326415688df058a 0xc3c3d5872f15a6) (w 0x1f8c63082fb0606 0x1fa43f384e30f7e 0x62e2d7877d0fda 0x4a22d7c62f1071)) (q (w 0x24bc36482a9192a 0x19b45218c448c5f 0x1f8c2a8876703ae 0x5246494839925e) (w 0x8d460986ee8293 0x1fa4622c22b0efa 0x8045b7418b8316 0x76c2a88c151896))) (q (q (w 0x165c51d8c2098c3 0x325618e877c9927 0xc643d587bf18c2 0x62e27187e70316) (w 0xb8a64ccc9b0669 0x165c2c6823f14c2 0xc0c36085c3025a 0x327643487aa9937)) (q (w 0x326415688df1936 0x1a6431585e111c6 0x138264fc5730d42 0x4b4650c4af08e2) (w 0x20dc19b85c70b72 0x290445f862b11c6 0xfd431a4ca38b9a 0x168c2d0815f07e6)))) (q (q (q (w 0x1ef43d583030d6e 0x157429187530fc2 0x50c03c8954994b 0x18d24aacca30912) (w 0x15142dc83bf0716 0x1b4c4c788370b42 0x328e2ae8a6b117e 0x2dbc2c682ed0249)) (q (w 0xf842a24ca78f7e 0x165c2da86b50d12 0x6f40a38ca3194e 0xc3c5b7815f0e5e) (w 0x32944aa82fb0616 0x1d4c3f087bd07e2 0x25562ae85230f7e 0x6f4651c0790435))) (q (q (w 0x222a652c30305c2 0x5d45f5821d00ee 0x1eac6498795111e 0x165c2c6823f194a) (w 0x18542f088370b6a 0x25542b886a10d36 0x25562ae85230f7e 0x237c16281490e1d)) (q (w 0x8cc3778955055a 0x327c1108235045e 0x15743f685230f7e 0x237c0e28c908293) (w 0x18ac3448c990a8a 0x2f141f386a10d2e 0x138c0a4877d0456 0x15743f684e50fd6))))) (q (q (q (q (w 0x298417243e78316 0x32460278be692ab 0x10aa1f3c3e70fd1 0x21de43b82f301fa) (w 0x110c43b828d17f5 0x2fcc51d825f1422 0xf9c43bc3190f56 0x138c0c584e50fd6)) (q (w 0x73601e81cc8317 0x30521f3c2c30b69 0x72c17081e9037a 0xab459388de994b) (w 0x329e0c587e5112a 0x1f9412488e10f29 0xf9a654c23f0316 0x165c1358c790a5a))) (q (q (w 0x32a43f5858d17f6 0x238c41b8ca5047e 0x188431186250c2e 0x1d4c3f08205194e) (w 0x19dc2fd87e709c6 0x1fb43f4818b09ce 0x32321f3c7ab0606 0x18d263cc5510ece)) (q (w 0x15d42d0852b078a 0x156c2e185c70ae6 0x2104471893118f2 0x31e631086230c4e) (w 0x30544c4c98903c1 0xafc09685db03d2 0x31e444a86c113fa 0x1eac18183e70efa)))) (q (q (q (w 0x138c3a987e10f7a 0x19dc33a87e70fca 0x1fb43f4818b09ce 0x316c46f85b487cf) (w 0x5d428c8c070a42 0x15440de81d70416 0x62c3f284e30fc6 0x20dc31088410fda)) (q (w 0x28942e14c8d8c4a 0x1f84646855b044e 0x62c27386770ea6 0x31843be87ed0fd2) (w 0x1efc27187e707ce 0x189c498862311c6 0xc3429085ae991b 0x5dc0ba89f50a32))) (q (q (w 0x1e5446f823f052e 0x165c6108c930b1a 0x1f943a987e10f7a 0x31843be87ed0316) (w 0x1efc27187e707ce 0x183c64685af8fd2 0x7a46264c8d8c42 0xb0c46f82bf0bb6)) (q (w 0x1d4c3f187e1055a 0x62c27386770fca 0x7341074ca78fda 0x16bc2da41cd8416) (w 0x73430088370c22 0x6742968c0702ea 0xcd4185830d0bb6 0x31843be8c8d194e)))))) (q (q (q (q (q (w 0x1d4c3f083e705ae 0x1f9c3f284e30f7e 0x62c27386770bf6 0x4920cec7ed0fd2) (w 0x2dfa0e6c8ab18fa 0xf9e28f821d0056 0x9940de816d1829 0x162c11f80a905c2)) (q (w 0x5dc44745af8b1a 0x18062c68795047e 0x27d415f8a0d1135 0x1fb411782331466) (w 0x19dc3a987e10fd2 0x238c0ce818b09ce 0x283631288370c46 0x1fa4630822b0ef9))) (q (q (w 0x1f9c0ce8c7d8f7e 0x283650687ab09c6 0x146411f88810f29 0x17840c48ca5060a) (w 0x6f40e986bf0baa 0x156c2b685510b6a 0x17ec3f387e509c6 0x1df40c584e70cee)) (q (w 0x1e520e9c26b0fd2 0x17843198ca50482 0x226c35b86cf0a42 0x28cc4fa82bf03a6) (w 0x1f843f489fd045e 0x1f9c3f284e30ea6 0x28343f683030bf6 0x62c2738677033a)))) (q (q (q (w 0x8ac3f441d38efa 0x1eaa0e9c19d03a6 0x1f9c27181d318fa 0x1664493419d833a) (w 0x15cc1c683c5087a 0x15744d389a50b86 0x28cc2cc8a5c83a7 0x15740e9889b0b86)) (q (w 0x1f843de83030fd2 0x188c471818b0ea6 0x6743f686271262 0x1ef40e987e88bf7) (w 0x188c471818b0fc2 0x6743f686271262 0x16642d18ba28d6f 0x8bc11985c31103))) (q (q (w 0x1adc3f489278aba 0x238c0c587530fc2 0x1ade0ce87ed0c46 0x10d445a88750b05) (w 0x16641e286390962 0xb433b84e9154a 0x14b428c85170bb6 0x269c2b985210a56)) (q (w 0x18e22c1c4e30aba 0x16d41e084390a56 0x2a942cc85450b6e 0x19dc5b784e9037a) (w 0xcb41158a330efa 0x1fa42ae85830442 0xc2c187830d0e5e 0x17ec3d586b705f6))))) (q (q (q (q (w 0x238c41b89310fda 0x189431386891282 0x1f843de86210c46 0x62c3f287bf0ea6) (w 0x178464d43c1833a 0x170c0e98c210d42 0x62c27187e10f7a 0x6743f6855d0606)) (q (w 0x2cb43be41d38782 0x148428c863302ea 0x1b3430389310ae6 0x225446f81d30d9e) (w 0xf040c587e509c6 0x2c5a0e9c19d0aba 0x17ee603821917d6 0x13a41208a330ced))) (q (q (w 0x1e5446f8b3f111e 0x18542fd81750322 0x1df43f689270d9e 0x1fa40e982210456) (w 0x1f9427187530fc2 0xc0c0ce85390316 0xf9410741d38f56 0x146431981750efa)) (q (w 0x24c44d385730a42 0x1b143668607108e 0x237c64985c30d9e 0x62c3f284e3066a) (w 0x15741e081d30fda 0x59c62d43e5833a 0xf922fdc191180e 0x327a1f2c7e9188a)))) (q (q (q (w 0x1f8461088810a5a 0xc343f684e30ea6 0x6742ae818b07ca 0xa6c063847e8d6f) (w 0x176c0ba87950cbe 0x14ac29685190c66 0x16dc2da84390a42 0x138c3a987e1065e)) (q (w 0x1a6c41b818b0fca 0x1f843de85830b82 0x15743f682d70ea6 0x237c19d87e90d6e) (w 0x1f8c27187e50bf6 0xc2c186830f0e5e 0x6740e983e505f6 0x250430783c10316))) (q (q (w 0x13842608488818f 0x269c2db83f108e2 0x1b343658931106e 0x1adc3f68847018e) (w 0x237c19d812d0fd2 0x1f8c27187e50bf6 0x74c1f2830f0e5e 0x31e1e0818b033a)) (q (w 0x16dc2e083f11941 0x1a5c35a86c5134e 0x237c19d812d018e 0x138c3f186b70bf6) (w 0xf040e987ed0fca 0x6743f4855d0316 0x324c3008880818f 0x1d4c3f085971842)))))))) (q (q (q (q (q (q (q (w 0x187223fc18b09c6 0x148427085170722 0xcbc2db85b508e2 0x12bc27187bf025a) (w 0x1df4307847f0b82 0x1a6c41b855d018e 0x1fb416b87e90b06 0xc2c186830f0e5e)) (q (w 0x25040e983e505f6 0x1d4c0c587e5033a 0x18ba23fc7bd0fc2 0x237c162870f028a) (w 0x1fb423f833b055a 0xf0417d830f0e5e 0x2bda1e0c1d307ca 0x14640ba820f00ce))) (q (q (w 0x1b3449885730a42 0x1f9427188410782 0x74c1f2830f0e5e 0x6743f4855d0316) (w 0xbd21e0c0c70efa 0x18e40de84b1116a 0x5d401683c50416 0x146428b85c10c0e)) (q (w 0x14ac44085db0d5a 0x15cc11385830a42 0xf0434b86c5134e 0x1fa42ae80c70efa) (w 0x138c3a987e10f7a 0x1cbc3f682d70fca 0xbec185830d061e 0x62c0ce81d307ca)))) (q (q (q (w 0x83400d8184818f 0x1e457b401b8416 0x8d43be86ef030b 0xc3c39787e90456) (w 0x31e1f280c703a6 0x301a0c1c01f0305 0x19b20cec51917de 0x2f4460341d380a6)) (q (w 0x17ec3be43c18a32 0x138c3f18bf3063a 0xc643d5818b0fca 0x6e459340c7818e) (w 0x62e3198191180e 0x20c417089bd0a19 0x15440de80c70c2e 0xcd41568c9687cb))) (q (q (w 0x148c1f286210d82 0x232c3f6818b0fca 0xf963df8c610f56 0x327c2b98c2114f5) (w 0x148c46583e50ab6 0xf963f6818b0fca 0xe9425784a70fbd 0x28a45528405092a)) (q (w 0x1a244a088e3166e 0x308434b86990da6 0x15740a485730fd6 0x148c06383e50fce) (w 0x5263f6818b0fca 0x1eac2cb85af1841 0x15440de830487cb 0x14b42ad843905d2))))) (q (q (q (q (w 0x170c2e285b70a56 0x238c41b83e50b6a 0x188431186250c2e 0x318446587ab066a) (w 0x1e543df87530f7a 0x168453343e58fda 0x170c44d85730382 0x238c4988543075e)) (q (w 0x188431186270d12 0x1574181889514a6 0x12561f089a688ff 0x1a2442389311452) (w 0x160e19a86210c4e 0x150c0de80e705e9 0x1d0451445af8d12 0x3ac33645fb8aba))) (q (q (w 0xa5c11f88ed05e6 0x64c2fd86910c2a 0x14b43f2851902ea 0x1a5c2b985210a46) (w 0xc3c186872f0b5e 0x1eac2c182fb0616 0xf943f3855d08fe 0x31c3a987e10f7a)) (q (w 0x237c3f68795040a 0xe1c55941498292 0x196c0bc85b50b72 0x20dc1e087e50a46) (w 0x1d4c3de83350c4a 0x5e60ba87ed018e 0x5e41f2c2ad0551 0x15440de820b02ea)))) (q (q (q (w 0x5e641888410ab6 0xb5c44d8c7902bd 0x24c4113862311c6 0x2c2c0e945fb8c4e) (w 0x8042fd87ab168a 0x15642a88c1503d2 0x5d40ca820b037a 0x24c464787e50782)) (q (w 0x1d4c3f087bd0c4e 0x20a0e9c7ed0efa 0xf040ba820f00ce 0x1fb464785750fca) (w 0x170c64d8c208107 0x305410180828bf7 0x24c40de8c4b0aa2 0x17ec36786cd0642))) (q (q (w 0x5e430b88410fda 0x20e19a82ad0672 0x1fac2c0823f0549 0x20c3d58c93127e) (w 0x5e40e98335055a 0x1df406388411282 0x284c3be40838fda 0x25520bcc551037a)) (q (w 0x1eac0bc85ff1172 0x4b42a88839037a 0x74e2d685c282f3 0x5e42ad82038ae6) (w 0xcd415682c50e1e 0x188434b86c50672 0xdaa041c7ed0106 0x16b6397817981ce)))))) (q (q (q (q (q (w 0xc0c2fdc30f0f56 0x20e0a480830bff 0x59c0ba8c751829 0x2aca300c4970a32) (w 0x16d42dc85770716 0x5dc3f286010a42 0x15440de820b02fe 0x1df43a987bd0ab6)) (q (w 0x24c431288370f2a 0x148430046178c4e 0x185c64785730fca 0x32643be86271262) (w 0x16f42b946019082 0x188464c46178b6a 0x20c3f688df0c02 0x1252041c1490fce))) (q (q (w 0x15742e186cd1262 0xc3c2d7872e892b 0x324c24a85af85f6 0x211c5148bcd0f56) (w 0x15743f680c70d12 0x15740e98582892b 0x97c12e842c83a7 0x1f7c45a8b291792)) (q (w 0xf1431a84310962 0x1cbc64985c1095e 0xc3c186815f0f56 0x6540e9830b0606) (w 0x148429587e50a32 0x269c2b98c8f044e 0x1fb424a86970d8a 0x31c3a987e10f7a)))) (q (q (q (w 0x20c2ae81490efa 0x10c618785ac8293 0x237c23f85fb0b05 0x1d4c3f087bd0fda) (w 0x20e0a48083018e 0x6e2e985f50035 0x1f94291817f0a19 0x16d421a8adc8293)) (q (w 0x20dc50d84958b86 0xcd4311862511c6 0x8fc12282a3055a 0x1fac610857f0b02) (w 0x1d4c3de84ed0322 0xcd22d6c303018e 0x15dc350862b07ca 0x196c286817507c6))) (q (q (w 0x16b42fdc7e50a46 0x20c40638303108e 0x289a2d6c7ed1282 0x16042448405047e) (w 0x13b43f58c210afe 0x5d44f54601818e 0x1f9427885230a1a 0x20c406388470c02)) (q (w 0x16b43d587ed1282 0x2c322d6c77d0fce 0x15da300c7eb1842 0x148c32d862f87c6) (w 0x24c430084ed0fca 0x1fb446f88950c4e 0x20c404180c7108e 0x171232fc7951282))))) (q (q (q (q (w 0x18944718837092a 0xbc417d83350c46 0x15fc2c0823f0486 0x1d4c3de87eb1842) (w 0x10c419a4495818e 0x15dc350862b0d23 0x1f94291865b07c6 0x31c423849509da)) (q (w 0x1fb40ed89411062 0x20c32f87ab11be 0x20c3be85ad0f2a 0xfd41a943e38fce) (w 0x104c56e86510aee 0x17142af8491086a 0x189c47189310b86 0x1d4c3f087bd0c46))) (q (q (w 0x125642c833486a7 0x27411f824506a6 0x1fac610857f0b02 0x211c3f68941018e) (w 0x24c431745ad8606 0x18be3f685230c4e 0xc0c2d684ed0bf5 0x211c3f68831018e)) (q (w 0x124421a899c8b5b 0xc2c304824c886b 0x157c2b084351436 0x15dc2ba8aa30a56) (w 0x20dc31188e3013a 0x93631389310c4a 0xe2c15f82c305d1 0x16cc2da85730866)))) (q (q (q (w 0x17041e284348923 0x934248852b0ad6 0x189c47188371262 0x125404e86230c4a) (w 0x30842bf8581047e 0x1d4c3f087bd0fd6 0x10c43f68291018e 0xab419a424d8f56)) (q (w 0x14340ba83290c5e 0x13b43f285230cb6 0x16b43d58431049a 0x20c406388470fda) (w 0xd4c19a424d9282 0x1eac04e82430862 0x3084300857f0b02 0xca63f680c70fd6))) (q (q (w 0x237c19484ed0291 0x20c406388470fda 0x20c12687951282 0x21a20a4c7e707c6) (w 0x1eaa126c33b055a 0x1ef423f85830b5e 0x157406387530fc2 0x2f3464e43298fda)) (q (w 0xab446f8b270efa 0x13cc34480c70652 0x20c0a485390d66 0x12dc0e6872e8293) (w 0x15dc1c585b2839b 0x176c0e68add0c72 0x286c2e183c90ac2 0x13b453a87eb1842))))))) (q (q (q (q (q (q (w 0x7363a987e10f7a 0x2acc17484391089 0x15dc2b983f50b7e 0xafc0e687e50a46) (w 0x1ef43f688df13fa 0x1a5c04187530fc2 0x4b418186c50d6a 0x188444a82ad0d82)) (q (w 0xcbc0e643298292 0xb0c15f82ad025a 0xc3c569872e839b 0x56c0e6833905f6) (w 0x237c1568a75125e 0x188404187ed0d22 0x52436286b50d2e 0x7363f383290f56))) (q (q (w 0xcd4156886911bd 0x524041862109e2 0xd4c197861686a7 0x1a5c3f685230d6a) (w 0x237a1a9c7e50292 0x13c41a9833b049a 0x20c19487ab039a 0x20e3f381490c42)) (q (w 0x15742b985ff03a5 0x5243628697018e 0x49a041c0830fda 0x77410d414980f2) (w 0x147c5a4837e839b 0x311404141d39582 0x74603981d08107 0x278a126c98f0a85)))) (q (q (q (w 0x20c3f4432981ca 0x20c42c8bf28107 0x19b40c789ea86a7 0x97c41780f501f2) (w 0x1df45f983190f56 0x19b21f1c083063a 0x243c480807d0ed6 0x1eac0ed8bf30322)) (q (w 0x20c18e877d0632 0x10c42788c608863 0xc643d587bf07c6 0xf8e041831d0efa) (w 0x21dc359819113d5 0x1df45f983190f56 0xa92218c083063a 0xa44f5447f939a))) (q (q (w 0x8fc1a98b768923 0x30840c586a30fca 0x10c42ae87eb09e6 0xf8c3f387e90fda) (w 0x31c18e8bf30efa 0x8545c740c78106 0xf8e5cd866c86a7 0x2e2c10f807b1821)) (q (w 0x27344e04431830e 0x160e5f98082892b 0xbcc0ec825d07c5 0xc3c39780e705ea) (w 0xbec04183190f56 0x20c64a8583018e 0x157412688248107 0xf8e35885a6818f))))) (q (q (q (q (w 0x2d6a2c1c0d70255 0x110c21545ad846a 0x14f424e45af8b2a 0x198c54045fb8b8e) (w 0x17d42e945ff91c6 0x180618c89948beb 0x2252304c22b0d71 0x5dc4ed462f8456)) (q (w 0x197e0df81c302fa 0x1a4618c81c5132d 0xcd234cc4eb0a21 0x166c2c0469b8c42) (w 0x1a8e33a815f09ce 0x2dfa356c1bf0415 0x7fc2aa46b789da 0x1241dd41ff83ea))) (q (q (w 0x1b2e27285848093 0xa9a3a0c1b9113d 0x2a1c441475382ea 0x211a3cac6070632) (w 0x98446c47e38632 0x21d60c382a89073 0x714441896d05c9 0x220e2cc873c90ef)) (q (w 0x25fa44dc2b70e4d 0x7dc18b489f8452 0x118a465c2f305f2 0x25e246cc341068a) (w 0x231438348df86de 0x5d434348c592de 0x249e18e87048d0f 0x20ca4aac2c102bd)))) (q (q (q (w 0x34634496d8456 0x5fc46d499582e6 0x265e494880a91b7 0x1bea4cec80b16c1) (w 0x1ac2fe49bd80d6 0xadc37349e38452 0xcdc11489f58dfa 0xedc2aa4a0d8672)) (q (w 0xa8e0aa82a29427 0x248a513c37f0a39 0xc3c39d4a53863a 0x5fc3028b5894bb) (w 0x299e11f86188c0b 0x83c19d817507c9 0x2a0605a80d094f7 0x2a8e1a783490a2d))) (q (q (w 0x2b4e19b886f14b9 0x2c36003801118d9 0xa8a58bc30f0e7d 0x25c440e42a382b2) (w 0x2ca61a4819692e3 0xa92301c6030421 0x1aba596c2c904ae 0x8ac53e46af871a)) (q (w 0x2d861dc8554966f 0x196a5bbc2490c31 0x6540ad4ba386de 0x5fc5f04bcd8d66) (w 0x226e44d873e97a3 0x2b8e57182b71839 0x3400380110cdd 0x486072812097c3)))))) (q (q (q (q (q (w 0x3400380110c7d 0x924206858497df 0x1d5c3e088bc97e7 0x3842eb48bd8fde) (w 0x31162768b529843 0x1a961b784e50d49 0x308262dc2010aa1 0x7d44ca4c2181be)) (q (w 0x1edc61f87ba83eb 0x1c8c2d74c618f66 0x1edc0e2881898d3 0x446178c6898db) (w 0x2fbe4038bee8023 0x2c32634c36f1025 0x267c28b4b0d8de6 0x15f40fd8aaa98eb))) (q (q (w 0x31f614f8c0698f3 0xaa4237802d1639 0x323e50b881e991b 0x324e2f5819517cd) (w 0x1dcc2f5802d1669 0x325628085168ee7 0x30ca647cc8f1041 0x30ce0068173000e)) (q (w 0x148c4a7c847129d 0x31f663e8b78992f 0x217e116885f16b5 0x1be464cc55d1785) (w 0x30dc4ad4c9b8dee 0xbaa4adc81f1032 0x157452342eb8aba 0x2f8639a8be0993b)))) (q (q (q (w 0x1fda64fc0030205 0x14c63c4ca1934a 0x25f4281812b0e46 0x6540c682a30ece) (w 0x218415282a904ae 0x3ec0934ca589da 0x29d41514ca780e2 0x29660388a589953)) (q (w 0x31f2655cad90251 0x24a46394c7d89da 0x146a656c42301f6 0x12c03f451b8b12) (w 0x32c60258102995f 0x253a659c42314bd 0x1d2c31f85230632 0x2e5a65ac63b0ce2))) (q (q (w 0x114c2fc8c93014e 0x3940924b9788d6 0x49465781289927 0x32de03586fc995f) (w 0x74263fc02318fd 0xc6417141d1846e 0xb8e18c82e4846f 0x307a170c31905c1)) (q (w 0x114c5f842e5801e 0x2d662668b5897e3 0x298a194c13b0651 0xc6443b4a6384a6) (w 0xb4e18e82d290ef 0x722298c4f90a61 0x53c0f641c9829e 0x21ae18c886a83db))))) (q (q (q (q (w 0x22022b1c4fb0ac5 0xc6419a488182a6 0x31961318c64983f 0x197a21ac3450869) (w 0xc7444f465f82a2 0x236e19188da913f 0xb9a59bc323166d 0xc8c30942e78632)) (q (w 0x13262648c808c27 0x276a53ec31b14f9 0xc6451f49db82a2 0xc9618c8324947f) (w 0x31725fcc31917f1 0x4bc02c4c5d8996 0x4be00982e480b3 0x21ba172c31918b1))) (q (q (w 0x132c3ba486f863a 0x220627e88808eeb 0x29a2302c3230c09 0x256c4094c59809e) (w 0xd8408b495b9042 0x45e5c9842d0882 0x2ebc5f84c8198b2 0x26525d7c11f01fa)) (q (w 0x2a1458e41fb83f6 0x26c44924a859636 0x494094804b1812 0x32ee1fc86e89973) (w 0x1eaa65ecc091951 0x12d439447ab97b6 0xfe45ac4bdb8f5a 0x1bf440b8cb7197f)))) (q (q (q (w 0x33061fc886a996f 0x305246cc8d90f79 0x35c3ba4cc38402 0x331e12e8158998b) (w 0xf6e0ed83db16dd 0x305a000c0010c15 0x1c5a305c94f142e 0x220a664c7e508f2)) (q (w 0xc7c2e385c3096a 0x182c6474ccb8b86 0x63c03d8bf08c17 0xa1c12e82a91822) (w 0x323e229812f1846 0x30b42da852318dd 0x7141904ccd97de 0x108c36889048643))) (q (q (w 0x7be17481ee920b 0x129a660c22d1981 0x2d9452f4ccf8846 0x16425b2c04b000a) (w 0x98423785150892 0x2f9c2138b8114a2 0x494094804b16ca 0x146c155444988a6)) (q (w 0x6541be85159796 0x4a45f38a5f1552 0x32e4455812501ca 0x2adc1b3451b88a6) (w 0x32e428d84488b23 0x146e2728ba28893 0x32e255bc0af04f5 0x73c4ca4cd1850e))))))))) (q (q (q (q (q (q (q (q (w 0x73603981cc99a7 0x1c0a66ac1571829 0x8ac1054cd7858a 0x1acc5318bfa99b3) (w 0x298e07c825f147a 0x1e2266dc25d13a5 0x4fc4734cdd863a 0x1d943e782e899bf)) (q (w 0x28d603c8a3499c3 0x338e15580a90bd5 0x17f60de82fb0bf9 0xbd4179825d02ad) (w 0x3d4073866e99cb 0x33a607b892499cf 0xbe2675c13f0e35 0x8f2676c1db04ba))) (q (q (w 0x3e433841ff83fe 0x25f40954cef81ea 0xc744b582d299e3 0xd7421f8bec85a7) (w 0x54c2c2496b885e 0x312c10d415182a2 0x10343654bed92fa 0x33ce36d87368d97)) (q (w 0x2fb24b5c96b1639 0x5645fd4bed83ba 0x29a267ac15b02ca 0x22a467280550016) (w 0x2b7c6724cf79332 0x2c1db8a6895bf 0x33e6026812a99cb 0xa921cbc3970701)))) (q (q (q (w 0x11343a14cfb8152 0x113613088610b1e 0x1652674c0fb19d1 0x2bea67ec0a5014e) (w 0xab43a94cff89ca 0x33e667c88a88ea7 0x2292680c4cd0105 0x50c4c148a58b96)) (q (w 0x341609e81289a07 0x341e00280030206 0xa0c05684810b51 0x2b3a141cd011406) (w 0x26e4235846d082e 0x6c46694d098012 0x17aa669c21d043e 0x140c7807d11e2))) (q (q (w 0x145a3844a9a17 0x2bac095444b9a16 0xb42364d0d81fa 0x1468685eb0896) (w 0xa0e35982831a02 0x1cf2225c30f1541 0x255e4b187b912ae 0x2a824b1c30f0e51)) (q (w 0x147a687c78b1236 0x1f1c1be842309e6 0xa0e6808283032a 0x108c36889291a11) (w 0xab417d83349a23 0x6f42f582a91152 0x181c107820d02ea 0x1ac2d686a10c56))))) (q (q (q (q (w 0x1ffc40386f30a46 0x142e5880f0f06 0xa0c6888d0b1342 0x2292689cd031a02) (w 0xb144ab4d158606 0x255e68a87bb0e12 0x16dc107806b0c8d 0x20dc31088411a1e)) (q (w 0x26842e5833b0c4a 0x1e3403588c29a1f 0xa941568d0f0dfa 0x11c40968957047e) (w 0x2ba423681750252 0x10143b985eb168e 0x1b4406b80fd01d2 0x26846898d0916ba))) (q (q (w 0x34440028d031a16 0x9a23b9cd010506 0x5a40b382a7189a 0x121428085371796) (w 0x654554837d0a3a 0x34041418d110ee6 0xa9e2448283800a 0x11ac2368419159d)) (q (w 0x4aa3b9c0091372 0x255e14188c39a0e 0x132c3fb88a10fe9 0x2b3e26587f29143) (w 0x279c23882c51141 0x22860158ae908da 0x268c450893f1185 0x340c35982a7008e)))) (q (q (q (w 0x22861418acf13be 0x63c03e89eb1185 0xa0c3b9835b1142 0x2d1c4ab48a1854e) (w 0x148c2d648c3800a 0x24c44ad8c9b168f 0x8fc31086271282 0x4b415582c50676)) (q (w 0x46c0948baf13ce 0x277c00285cb0256 0x268414182a7159e 0x2c52461c8c31a06) (w 0x85c0034b15800a 0x2dd44e0825305da 0x46c4ab88c31822 0xc4508b150256))) (q (q (w 0xa9c1418009000a 0x1fda450c28313b2 0xb45a848c38996 0x4b44f582c5143a) (w 0x46c094895713ce 0x287614189df054e 0x16244e081e11829 0x297c4f582ab15d2)) (q (w 0x28744d880290056 0x230c1ad8003008e 0x287614182a70ee6 0x63c03e89eb12ad) (w 0x22841418acf143a 0x10ba50ec28313b2 0x156c2358b6106c2 0x24c44c08bc308e2)))))) (q (q (q (q (q (w 0xcec3128627106e 0xaac4d082ad05da 0x2ebc096840f0552 0x4ac0948d0312ae) (w 0x2c544ef8acf1186 0x172c4508a1d09e2 0xa9c14180050006 0x255e26586f09143)) (q (w 0x25a218fc4cb063d 0x145465449439286 0xdf40ca80090006 0xa0c5548481085e) (w 0xa9c45087c7000a 0x172c5ff87288507 0x1456099866e854f 0x2c723e3c1d905f1))) (q (q (w 0xa9a450c4230506 0x228468042a79626 0x1ad430b83349143 0x1a0c418862b0d2e) (w 0x148c162884a8d07 0x12043a1484b8b96 0x109c52888610b1e 0x32ec425474384c2)) (q (w 0x4b44f38a0f1a2a 0x46c44680d700a2 0x277c461812b0252 0x24c45ad8c9a943b) (w 0x279c162833b0c4e 0x2684092812d0282 0x287456c807b0096 0x298c4ef823f0a46)))) (q (q (q (w 0x230c56785cb17aa 0x122458e842717ce 0x2876450828317ea 0x25f64be897b0255) (w 0x2c742138be7143a 0x22841418bf50912 0x86c02981fe943b 0x304c47c81dd0862)) (q (w 0x1acc2c489d300f6 0x109c5f388fd143a 0xa0c5fa8489163a 0x40453441ff9142) (w 0xecc25344318016 0x172c16282a6894f 0x30ac2ae8450854f 0x1952228c5231006))) (q (q (w 0x1fb21e7c361079e 0x13c49248a1899a 0x2c7409584ab084a 0x27046074a1d99d2) (w 0x274c67c8b1102ce 0x4f447a88f9166a 0x2c7409284250282 0x34042298ce9025e)) (q (w 0x16d252fc1ff0506 0xc7c2918369109e 0x122426e89df08da 0xaac156812502ea) (w 0x25ac0548cfb014e 0x122456788c3163a 0x7fe14181ff14be 0x2862427c2c511ad))))) (q (q (q (q (w 0xc3c4674a1981f6 0xecc08084aa94bf 0x2c4e26587ac94d3 0x12aa54dcc951535) (w 0x27c4363c0fb0d8e 0x27c624482831212 0x216a59ac4251319 0x2fda5a8c46509e6)) (q (w 0x23cc64844a7894e 0x4ac22989bf0956 0x135c680828319d2 0x23ce1418ce9024a) (w 0xfe43784b619a02 0x2f2e2ba8b758996 0xfe43fa8b250f59 0xc1c5cb4be78996))) (q (q (w 0xc25cbc46b0016 0x5d45cb842f1686 0x172c279818b0a32 0x8d40ff84dd08d6) (w 0x16d429086211082 0x255c41e8625106e 0xb1409688c30286 0x277c18f814113ce)) (q (w 0xaaa018cb611a02 0x29c643812b174a 0x80418b4b438016 0xbe417a855504a6) (w 0x2fc40ef80f9009e 0x338c36c897c972f 0xc45a189d7172e 0x50c26e846b08da)))) (q (q (q (w 0x2d840ff8283027a 0x71444c40319a02 0x132c3fa87ad0efe 0x64436c81e116ae) (w 0x2e04473846f02ea 0x12c4e08925014e 0x4a415684871372 0xc465c84e1024a)) (q (w 0x4bc4ec88c30506 0x2d8468081ff08a6 0x97c07c88ee8063 0x2f9c46148ef97e2) (w 0x32943a08c7c92fb 0x2d0e229812f09da 0x4b40a1897d12ad 0x275c4778b430892))) (q (q (w 0x7fc14180310e86 0x275a018cb611a02 0x4a4224c0a70096 0x135c2358743824a) (w 0xa0c5b0803109a2 0x132c39840319a02 0x107e2e5841e92fb 0x12c0c88b8113ad)) (q (w 0x2efc0928129195e 0xc4141848109b6 0x27640ff8453025e 0xa0e141874283ff) (w 0x11ac14184df0061 0x27c20ffc8f303fe 0x134c0ff803109be 0x32ac65740318062))))))) (q (q (q (q (q (q (w 0x172c4a485c283ff 0x1ad42028bba8507 0x11c44dc85b70da2 0x250420289688e87) (w 0x4b419b862108d6 0x924181874309c2 0x1d0e15b85990b96 0x2252346c68d143d)) (q (w 0x23ce15b82491286 0x11463ff8451100d 0xd9a4a1c23511e5 0x2526242880f0fba) (w 0x237436a89c306f5 0x8ac341850c93e3 0xadc29185cb02fe 0x20542258736943f))) (q (q (w 0x1e3c1fc8b248897 0x2d0e3d0879f0dce 0x172c61b8a5d119d 0x33025b0c13d025a) (w 0x19cc00a8b9780d6 0x3f4464874b0c7e 0x2e5c41048c981ee 0x207437e878d0f76)) (q (w 0x8d41fc884a972f 0x172c18f8a5e9097 0x3c00989d694bf 0x12d445e4ba58012) (w 0x156c2b385c703d2 0x2f2c2ae8ce08acf 0x255c11a85a10b46 0x29740988aa09777)))) (q (q (q (w 0x29ca5f3c81f0e36 0x191c31383f9046a 0x29ce2e588cf066e 0x4c4607c1330dbd) (w 0x2f9c1878a7318fb 0x2c943944c918b96 0x1ce41fc8d0d026a 0x1cec370866f0dfe)) (q (w 0x326e1be8516992b 0x32545f382eb119d 0x31f42e58471090e 0x11c464a830f1922) (w 0x28641bc8909090e 0xfe454d845098fb 0x2fdc40386f308ca 0x23342388c7d1372))) (q (q (w 0xdf40aa445189e6 0x112c29085170a32 0x189441b89810b72 0x1c0a225c5cb066e) (w 0x4c42254bf79306 0x11c42e58be7061e 0xf8449d4c7d890e 0x5946038c6f127a)) (q (w 0x18fc0aa867302c6 0x329c4c1863d02c2 0x2424466847108a2 0x1f45cb43e189e6) (w 0x19c468689830252 0x242424089491432 0x3a45b2812888a3 0x129c223815b01fa))))) (q (q (q (q (w 0xf8421189290daa 0xf86240890908a2 0x275a228c13114bd 0x25f419484a79156) (w 0x255c4c184511277 0x16dc35f862b1662 0x121c4f38471063e 0x4a4014851c927b)) (q (w 0x14ac5dd4b6586fa 0x24c42dc85b70a5a 0x2cc43128627106e 0x121c4f3847112ae) (w 0x1741ee4b979186 0x2bbc4df4bbb94b2 0x159c5dd89d7084e 0x20dc2dc852d0a56))) (q (q (w 0x168c311862511c6 0x233c19b85970b42 0x11c42e5830f0262 0x26e41de848713ce) (w 0x230c49e8ba513b2 0x24ec26e8b971306 0xf844ef8b971306 0xc404a84dd12de)) (q (w 0x7e403143e1890e 0x1ca2031c55507ba 0x107e44186ff083e 0x56c41b899f16c9) (w 0xcdc225862509e2 0x172c20f830f17ce 0x107e484848708e2 0x324437081350dfd)))) (q (q (q (w 0x28641d880630ab6 0x19ba225cb5d01d2 0x260c5fb815b18fa 0x3f4074841f0896) (w 0x1b445ae8a190846 0x2424466848708e2 0x35c4bb87b0883f 0x16dc0928d0d0d7e)) (q (w 0x26743b381bd02ae 0x140c0568c15185a 0x13fc0b5850502de 0x11c420f89b902e2) (w 0x25424388c5119a 0x107e26e89090062 0x1eec39f81311309 0x35c07e80e91046))) (q (q (w 0x1c7c3688b5d0846 0x231404a841f1292 0xf8424084870062 0x2134232883e883f) (w 0x2764240847114be 0x279424389e70576 0x148456789df0062 0x189441b85b91302)) (q (w 0x11c42e581311442 0x279424389e70576 0x275a225c9df0062 0x2b3c5b2884d084e) (w 0x11c42dc89810a42 0x279c15d89d90902 0x277c01889e5090e 0x255c4c184a68acf)))))) (q (q (q (q (q (w 0x159c35f862b1662 0x24f4225897d1926 0x279c15d84dd1186 0xf8420f89e513be) (w 0x1fd21f0c4870062 0x230c2ae841f8996 0xf8626883e08897 0x129e01882b70129)) (q (w 0xc3c46782eb14e5 0x159e0a1812d0b96 0x2ed417c45b796c2 0x2cfc5f2823f0f6e) (w 0x68c3c4837d111e 0x14bc4f1885b0a32 0x2ad4272853b1026 0x1d5431a864f0d0a))) (q (q (w 0x16d414183c90a42 0x206437c8c371436 0x201c40f87d3100a 0x68e279848f08a6) (w 0x15742738ab51035 0x1d5414185f10c9e 0xf2627c85ab0a46 0xbac2cc8c350ae1)) (q (w 0x1f3c1e442eb8b6a 0xa0c2ae855f0793 0x24c40d182eb0b56 0x183c4a088e3106e) (w 0x188431186250c4e 0x114c2e58a21061e 0x16dc23d847d091e 0xa0a0d1c143025a)))) (q (q (q (w 0x1c742ae830f0b32 0x4b40d187190e36 0xfe416341a38282 0x14be11a8b3109f3) (w 0x1cec37086ff0e72 0x14ec50181a28a77 0x25409e81410286 0x251c253803109c2)) (q (w 0x128c09241a387c2 0x104442845b788d6 0x1cd4056830f1856 0x13041b384ff0a0a) (w 0x68c25784bf097a 0xf844a384a70b96 0x138422789aa815b 0xab4462814101a2))) (q (q (w 0x68e3ee880f0062 0x1bf4510823509f1 0x4f40a188210e7e 0x27142e584e1025a) (w 0x203c3ee881d0346 0x12a2056c3e1015a 0x1edc07e8b5d129a 0x2334403881f0e86)) (q (w 0x16ac2d686468823 0x50c0968a730506 0x28641d8806289f3 0x333464d869480c7) (w 0x5ac0b785010ece 0x18c1b3817109fe 0x20dc49884f90ab6 0xc3c51086250c4e))))) (q (q (q (q (w 0x4b446684a70b96 0x105c2128143027a 0x25420884e108d6 0x10461f080ad0062) (w 0x1d0c5ae80fd0e51 0x104439a873d06ce 0x4f40188095119a 0x2b4270846b082e)) (q (w 0xf84235842307c2 0x16ae48486948823 0x1c543798767171a 0x214409681310266) (w 0x140c39a8c2b061e 0xd9a307c5cb09fe 0x1304501860f128e 0x104425784bf097a))) (q (q (w 0x10461f084a7015a 0xd9c3138b0f00c5 0x105c510823507f2 0x11ac410873f0dfa) (w 0x1384096813d0286 0x68c3ee880f0b96 0x104440787dd138a 0x2ada031c3e1015a)) (q (w 0x1d5c3fc82e90486 0x11f425a852d0f82 0x297c2e285b508f6 0x188c471830f063e) (w 0x172c5108625106e 0x2b601889e5056e 0x16a413d84ed14ed 0x148c13580af159e)))) (q (q (q (w 0x1f043ab85b515ba 0x277c25a84b70b76 0x1f043ab8adc815f 0x16842d184cb0b5a) (w 0x2b3a0d1c8c313be 0x2bc2918361188a 0x2b40d185c50b6a 0x24c45e5855b0896)) (q (w 0x189431388e3106e 0xc3c51082350c46 0x230c4be89e712ae 0x4b409e81410286) (w 0x279415b85cb09c2 0x18c1f089df0062 0x255c51a8046815b 0x4c4099822b13ce))) (q (q (w 0x1b3c3158a21066a 0x2be2e5830f134a 0x255c1158a350e9d 0x4c4099833513ce) (w 0xc7c36788510c56 0x107c46180af134a 0xc44f282b70b96 0x25f418784af13be)) (q (w 0x27645d280ad0f32 0x40c09241a380c6 0xf64481855503ba 0x270c50f8367008e) (w 0x11ac56784270832 0x27c446184e309da 0x277c01889e509ae 0x2e94056879907c2)))))))) (q (q (q (q (q (q (w 0x68e0d1806313b2 0x4b42358b730249 0xc3c0d1831f10a2 0x2b4257879912fa) (w 0x27644ef8ba5056e 0x172c1f0806313ca 0x1b82031cd010062 0x2882056c131026a)) (q (w 0x172c0968141118a 0x303c37f41a38062 0x1be409a871a8487 0x191c5ff86e084d7) (w 0x294467a427b8b96 0x10460b18cd487c3 0x55423dc161180d 0x16a6214887e897f))) (q (q (w 0x2ae2265c4cb0ff1 0x183e0318489090a 0x191e1af835b0ee5 0x193e26b8c931779) (w 0x25f44ab8b750dad 0x1a56291813d0286 0x12141aa864707c1 0x254c1bd844a8c8f)) (q (w 0xee4323831f09e2 0x1a5427084af0c9e 0x230c3078acf0a46 0x12144ef84a706b6) (w 0x1742307c0630912 0x9ec37e45d1846a 0xc3c2cc885084f7 0x47c59588c88c8f)))) (q (q (q (w 0x13c1dd411f81f6 0x342408f84ab0256 0x50c1af835b06aa 0x121426b846b084a) (w 0x10460ad8410823f 0x1044327c0fb155d 0x11ac212811f1a12 0xd7c1ad835509ae)) (q (w 0x47e03184850c1e 0x121408f85b709c1 0x27e2031c60f00c6 0x1334397411f93c6) (w 0x18e0318d008b6f 0x2a0a307c4cd0fd5 0x13343f24695846a 0x1d0e18782828daf))) (q (q (w 0x1c3a3a7c1350029 0x16b437b44cd899a 0x1ed408787b68ee7 0x172c5ff48518e52) (w 0x3440db8c7e90ff 0x133c26a811b114e 0x134c03141b780c6 0x8d41638b3089a7)) (q (w 0x50c4f3895712de 0x279403183f10282 0x14ac45e42c78062 0x269c2b88233045e) (w 0x12e425b85a31262 0x2bc1418627096a 0x172c098830f1442 0x279415d806307e2))))) (q (q (q (q (w 0xca44eb40af8062 0x2944057897d1306 0xaec29789570912 0x2efc240803113ca) (w 0x1224031852f12ae 0x279415d8ba513b2 0xb1c22589df0062 0xf82057c41f1186)) (q (w 0x46c092802b0096 0x2bc4f3848715d2 0x230c1638ba50912 0x4c43a140af883e) (w 0xca449689d68507 0x2efc4c1828312fa 0x1224031852f12ae 0xaec26c8ba513b2))) (q (q (w 0x1d0e01889e500c6 0x46c0928b150891 0x1d0c4f3848708d6 0x112c16380af063e) (w 0x107c46189df0912 0x255c29788c2815f 0x279415d80630802 0x120c4f389df0062)) (q (w 0x2e944ec841f0912 0x18c057839106b6 0x3d407c863e815f 0xad418786fe858f) (w 0x1a84315883d0672 0x18c1f885cb134e 0x137c0314401846a 0xd644e2868c883f)))) (q (q (q (w 0x2bc03183990846 0x1be4099887e8733 0x12f42608bbf0e76 0x18fa224c063095e) (w 0x112e48486c7160e 0xbec52e80e90231 0x2efc1eb826b1542 0x11c424384811372)) (q (w 0xadc61b84490896 0x172c3d08821103e 0x23321ebc0630062 0xf5c224c947099e) (w 0x107c05780630732 0x2c943dc43d7900e 0xf2220fc6fb1036 0x14ac2af855d096e))) (q (q (w 0xbac2b384f91436 0xc3c09680af091e 0x50c0a0813d0a76 0x207420086fc85d7) (w 0xfc45a1841f05d6 0x18844a0812d00c6 0x189441b862311c6 0x14ec0d186271262)) (q (w 0x50409e8031118a 0x2b1c17c42eb8286 0x10941dd80551152 0x3f425584a90796) (w 0x18c01884d505d6 0xbae1eb8453015e 0x1bec40d852f0e39 0x14bc2cc881c8777)))))) (q (q (q (q (q (w 0x14ec1dd827b10fe 0x120c62f88c5015a 0x13044e28bbf0722 0xc425783d3097a) (w 0xe641eb80af00c6 0x46c015863c84f7 0xadc1dd8ae90d8e 0x2bc01887a31046)) (q (w 0x14bc47987088777 0x3a437043c9846a 0xf2436f8283024a 0xc404a855d0b32) (w 0x2f9423d83808793 0x46c44e81250056 0x18c36383c915d2 0x1bdc4a187b48793))) (q (q (w 0x2bc1e480310f3e 0x1b1c61e43c9894e 0xf4e05780630956 0x1eec39f81331649) (w 0x3a41e4881d0dfa 0x2efc1dd83d301fa 0x1a342028417084a 0x2bc03183f104f6)) (q (w 0xf5c1cc82eb09e6 0x9ee05780630892 0x50c65389830b55 0x9ec1af83630806) (w 0x1742057c0af00c6 0x2bc680427b861e 0xd340098b18815f 0x212c56742eb869e)))) (q (q (q (w 0x1d9c1f04399826a 0x2aa427683bb8ab6 0x212c11a8acf1796 0x24c40578ba512ae) (w 0xaec2e58a210c4e 0x4c401889e513be 0x230c03184d90912 0x2efc20c846a8793)) (q (w 0x18c4be84d90792 0xf262448ba513b2 0xf544ab8aab0731 0x12044dc882d177e) (w 0x2e944ec80af00c6 0xeec2ba43998912 0x2b3c4988aa909da 0x20f442582350c4e))) (q (q (w 0x2e9403183f1026a 0x2bc01889e50576 0xeee4ef83990912 0x255c4c1832907c1) (w 0x4f446183990776 0x277c5d284890792 0x250421a89688733 0x2e423e84fb0972)) (q (w 0x114414182a70c42 0x25f40988a211316 0xc7c15d8bf50b96 0xc44f284cb0492) (w 0x4d44ab40b99626 0x11c42408aa1177e 0x276424480630b96 0xc44f282bb174a))))) (q (q (q (w 0x8d453088a48507 0x230c4f38957026a 0x2c405542a7827a 0x104420d80e3190e) (w 0xa9c5df89830652 0xc0c05c813d0506 0x276424480af00c6 0x132c12489df174a)) (q (w 0xc44f289e70732 0x26e450140b19626 0x333c21183b11252 0x104205cc0af119a) (w 0x137c3638909160e 0x2bc466806309b2 0x134c0588d010507 0xa9e07c8a008163))) (w 0xeec4ab898307c2 0x2e9426c84df1186 0x2c403189e70912 0x63f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,73450656238788712510881960),(10,657604719695413264),(13,3367551376800435427685103380448792050972033058),(23,891813343278465159),(24,1499231),(27,515043509127709532471063355532),(28,95663820357678),(31,827043686533885362014318592070),(35,133604085973038),(36,128656552321165),(43,8744666513181148037259),(44,3166841946425577600608726120151796729356886022),(45,703177750965524787600633831443),(49,1704031),(50,435806883542358030672054009992),(52,111838699131638170830815314),(65,1753174),(71,247615514129579596624601300998),(74,1490998),(86,85771570913305),(87,1917023),(88,12483493983),(89,544757697290793403921059741836),(92,1094495670428688479),(99,4169446099700865785898),(120,4280068013498871275549),(135,1711429987989159965),(136,121508115734677),(139,73148646149317537614151818),(141,1253518),(143,64683951244195264538607633),(144,86321931624587),(151,1597526),(164,96218006110353),(165,80273610948643),(168,203417369329699),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(175,14905419600110310195234),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(185,107214464712872),(188,1532061),(193,10847144907794660253719),(194,102816082534545),(197,127008761110703),(203,8523413684433464967302),(204,1035923583082487942),(205,1035927981128999046),(206,1040455770481934478),(209,175932665749533),(219,995413725417734239),(228,247605539200129040543652315146),(229,777516413555760094553181634604),(230,1058442681200550027),(232,96218878451851),(233,1040455773099180175),(240,837765199746654346),(241,1053937981860438154),(242,1053944578930204810),(243,1053944579064422538),(246,247606446115881703097323814922),(247,284383374390356128959444418741978210379772631227629602),(250,1026919682966642856),(253,1067478468093370536),(255,7932924206095166226566),(257,940945655496914586780666634288),(267,833262149740863630),(275,13577348635934796931113),(283,1414163272303001626),(289,702645114417455128),(291,93694038682141518159069203),(293,963152109616575732607795412998),(294,1914089222441812010),(295,282280555164959807612756787240),(296,2312442300355490579888528234397714),(298,101167352160403),(306,837769598330101906),(307,1089971177462849682),(308,1089973376486105234),(309,83572548304929),(314,1058448728715903115),(317,4169446096401391132689),(321,120960977657951),(323,14429921343),(337,7158165463545855164550),(339,12550545547),(355,102814740168816),(358,27808651527893742229381134),(360,810743601982406719),(361,423369154452783121),(365,73148646153823890047664332),(368,1414163272303001642),(369,1414163272302936090),(370,11437499272096421175318),(371,423370803921633306),(372,279807395206457740615961870370),(373,133603750527158),(386,1414162722278776874),(387,1053958323832209555),(399,133605293752415),(400,1072111691360831840131811246127),(402,940939013525358918276846411805),(404,10537279627),(425,6899870507521614594111),(428,1990851),(437,1286298),(440,2028456387322249135360833805762570),(441,12322888963682014994439),(442,12027736550504451858438),(444,14698152093),(445,129207784677578),(447,117661167575174),(448,126457260597382),(457,1026942225505468620),(459,126457192980614),(463,1094503917571219657),(471,1630361895557636173),(474,69823509818040105039192202),(476,119860459298954),(480,127008761110694),(487,8929291605748087439565),(493,1058449279075877039),(497,15053083660431359901748),(498,12282282041),(499,8523413693229155344550),(516,2150183021712667094620374800023562),(519,8670987648018593210506),(520,1058452574858985606),(521,12470404365078758055954),(522,12470512451469814947858),(533,981902380739747986),(534,1089988771796639890),(535,1089990970819895442),(536,8929210537655118815371),(545,133605831123122),(547,8412701705241055789210),(550,1094496219580260499),(554,11806425148020893351977),(559,12618090910408166268950),(563,10537353361),(575,100617260572735),(580,14631485535),(584,1094477526070321287),(586,12416557119),(587,8560329705972183711912),(605,202317723664461),(607,8523413682232025497734),(612,100953940049925980071526414),(614,117657945497624),(617,1810527),(627,194620672491619),(628,194621209362531),(629,194621209395299),(631,68613440138143526198296711),(632,16242229475),(633,16242262243),(650,5756041752418271371281),(653,108203325485551235583762519),(660,10335928353),(664,297137347494716228791800496162),(665,7302553858654636807934968194465862),(666,128108541313191),(667,15638003880),(676,1261721),(689,277331515939597768003812868140),(690,1094475326443274303),(692,15906472108),(702,1094503917571096746),(705,1163291),(707,12322906983029065572432),(712,571997214891525551191091675330),(723,13724918087124272185396),(724,133605428519059),(726,202317723664401),(727,8966135553199758000274),(731,117658213933084),(735,517282369294109227816516188389196643663906),(740,7158129430352400441490),(742,28991799358),(743,14351864145614343323654),(745,14315123789751604543522),(746,963869287847886934),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,4464630030378300047416),(751,1441218405373222944),(752,3547451),(753,34156102430733996644778044),(754,3514653),(755,3547421),(756,3318049),(757,1089973376687325330),(758,14794739135668052885538),(759,14499591248083033849922),(760,3187043),(761,480377259350914093897645138054),(762,10884029392041627942946),(763,3186987),(764,1089998115900416135),(765,7708172336237054321208571025776666),(766,6973639401789924311054),(767,1032515441575013017177448480794),(768,11585073225236054728730),(769,3468267134875634810894),(770,255044061059643067450268180494),(771,3547439),(772,508958438899179552),(773,73148498133946209327890488),(774,3187015),(775,133055269191775),(776,3449143),(777,31435871654542306642878486),(778,3547447),(779,931042135182631542382517485616),(780,423371354281492506),(781,32644945066126123295170586),(782,8560329705974331408578),(783,80273610948675),(789,3547457),(790,12323397936965328027728),(791,1441214007125409839),(792,3318091),(793,1044962122311065775),(794,14942313105852063088706),(795,80273610948709),(796,15052993570294320398402),(797,1035908187906162790),(798,1089951383434608754),(799,80273610948720),(800,3468402267056396288026),(803,36574249208844740068638749),(804,3514703),(807,129207382007947),(810,8929215044004330766538),(811,34760417753075723381850138),(812,3468267139824309649430),(813,13208413754460270772294),(814,1441185969578901536),(815,247607957310063223079140941863),(816,8670992143371883397274),(817,3416411),(820,3514715),(822,963850593868234838),(823,702641815480746012),(824,80273610948728),(825,1053922586415644778),(828,1950092727538876448),(830,36574286196931022201487422),(831,34760417753075723381850126),(832,14020966698481713848352),(833,108505556931442742800089136),(835,127558851551271),(836,3383659),(837,3416427),(839,2974031),(840,3948026603128125538351),(841,262474119589653374185372729350),(842,202317723697169),(844,108211921663782136048042022),(845,1855517135364096048),(846,100617193595046),(847,116560246309013),(849,549957784193497929607120731413282958934050),(850,34760565381070958495154214),(851,3449203),(854,91276187042908412123127846),(855,2434178864865653283477311055216692),(857,15705358563),(859,8966176092743229816966),(860,51681006321696),(861,1094495670428213395),(864,175925820260384),(865,1090000867430719627),(868,103366643679371),(869,111829881547431942942285874),(872,129207314825421),(873,36574286196933771651694654),(874,133605831114962),(875,126458199326815),(876,133056142303399),(877,4243215057748501389374),(878,100617260490887),(881,122408203798455938494070850),(886,8929070911221921120426),(897,684627416971264024),(913,1026919683100868776),(928,1040455771153162409),(930,14315123789751940145186),(931,819735405792378934),(933,837749804301860922),(934,4280162592940142247998),(935,5387097863744825597977),(936,1558304301049856026),(937,100617259786279),(938,14315123807345938333762),(940,981864992377716826),(942,11806195462790361382941),(943,23287545918),(945,481935743771099198),(949,102816619479187),(951,1053937981860438171),(953,13577857559735456055400),(954,1558304301117038618),(955,56524071293057437615046702),(970,15975601002600682881071),(972,1026942224498704541),(981,963872585039945786),(995,842270998598467723),(1009,27716730939),(1042,28454928443),(1043,95667176218673),(1044,196819561537603),(1045,196819561537571),(1047,1058448728716075162),(1048,3383655),(1049,423372453860212768),(1050,842273196279382070),(1051,3449209),(1052,1094498968963309715),(1053,3088753),(1055,1094503917638443206),(1056,3383599),(1057,12215238719),(1058,13872496542763753201752),(1059,27716730942),(1060,36573843357957120254591001),(1061,36574175471426181462695953),(1062,8966176092744169717970),(1063,4464630029828543979545),(1064,14020579440597115043898),(1065,3481959),(1066,34760565381074805980643366),(1067,270363),(1068,12282380345),(1069,1040456873416392902),(1070,3023183),(1071,4169432586700812836881),(1072,133603012305043),(1073,8966158066798841749651),(1074,1058448728514674830),(1075,103366643630123),(1076,133603213639863),(1077,34156102367665457033764878),(1078,1094478076094898346),(1079,1441214006924009504),(1080,28723363902),(1081,85769423659067),(1082,101167352111273),(1083,32340979549718945017839630),(1084,8633913992245169733770),(1085,15839617219),(1086,12483739711),(1088,4464639043075850993704),(1089,1089956879851757596),(1090,12483674175),(1091,111225640025567413313937456),(1092,1044962120431952007),(1093,8965991420966902775942),(1094,1187982),(1095,1396182408629731366),(1096,109413756493959),(1097,133605831139541),(1098,175925820325936),(1099,8633918497494601515146),(1100,4169229903825853562918),(1101,100066027577372),(1102,14430118089),(1103,11806461172968749006865),(1104,14362280031),(1105,1062978716488294539),(1108,120409141239978),(1109,10738704531),(1110,1441184870067208224),(1111,3481935),(1112,36574286111353832382849049),(1113,120410617757883),(1114,707150362641645626),(1115,3383643),(1116,3416379),(1117,3121499),(1119,28186492990),(1120,3481903),(1121,14630649951),(1122,12215058489),(1123,64080595611984007657504902),(1125,842272098311438490),(1127,36574286084318489246892064),(1128,2629943),(1129,3449175),(1130,3383639),(1131,4464630029828544200733),(1132,1540348726613663766),(1133,3800452647788931833870),(1134,133605831188693),(1135,13208332681419566800943),(1136,127005875388591),(1137,3416445),(1138,96218006110347),(1139,12550668435),(1140,133606032556210),(1141,16309330098),(1142,103366643826827),(1143,8966085996559346000006),(1144,14698373262),(1146,873798942822842502),(1147,102814740168794),(1148,11745312907),(1149,12550791307),(1150,1761475),(1151,6899870505321786032191),(1152,129204361674891),(1153,1062978718233223343),(1154,8966176091094298321090),(1155,1094504467595583658),(1156,14698152083),(1157,3383631),(1158,34760011924706101771681818),(1159,1040432130981970062),(1160,8486484121853924925523),(1161,8929260079443331440723),(1162,423372453054775325),(1163,1035930179346415677),(1164,1089973374874959933),(1165,95667981099054),(1166,128653330300989),(1167,15503745190),(1168,13208413754460270542886),(1169,783706608773414958),(1170,968374534997622918),(1171,95667712679960),(1172,16309330130),(1173,102816149790859),(1174,118761685950611),(1175,102816686727315),(1176,3481969),(1177,247615514018863101733507317766),(1178,129206173802669),(1179,15906513068),(1180,126456051843135),(1182,4908882931532991203082887081222200),(1183,133605830910135),(1184,3383667),(1186,10537353369),(1187,14497276099),(1189,3121515),(1191,4464580491881910616120),(1192,102816753819802),(1194,122105197386626057571155993),(1196,2028448957264014187361744988487686),(1197,13651680614313188261938),(1198,842258352066740240),(1199,102816283836477),(1200,3416435),(1201,102265050865722),(1202,128649974456375),(1203,101167351095335),(1204,1666398390298755122),(1205,8929260079450915225734),(1206,4169387533112218869792),(1207,10201014327),(1208,1053944579064004651),(1209,1094478076094898330),(1210,120960977617083),(1212,13208332681418425950255),(1213,129207784136843),(1215,11806461176817576706080),(1216,13872496541113814548536),(1217,10738606215),(1219,13651108582383788974135),(1220,837765199746654368),(1222,990912328639144083),(1223,3481963),(1224,103915594293390),(1225,96218677321870),(1226,1026919682631098536),(1227,15369650290),(1228,14698438810),(1229,282280555275775397087943393298),(1231,1693481561116835896),(1232,11678122033),(1233,9664077871),(1234,1711429987989159996),(1235,1657386792460615728),(1236,3449191),(1238,96768768606347),(1239,118211594215559),(1240,101167351849095),(1241,120410617782426),(1242,14698045582),(1243,99517681959056),(1244,1026940026482163906),(1245,8043730777923791315082),(1246,1089950282311655439),(1247,1777818),(1248,12416557208),(1251,1810586),(1252,13872496542762007986201),(1253,14832320654),(1254,12416393279),(1255,4169446097500903030832),(1256,1035929630799093894),(1257,1035928531555958918),(1258,8486326528306452783238),(1259,981864992377716831),(1260,15369715807),(1261,2028404386284037923462673126735878),(1262,9003105606939157643476),(1263,14630715487),(1264,8043730760880152952927),(1266,119858982019126),(1267,119856968753176),(1268,1042418959786412277014991396902),(1269,133603213631654),(1270,100617260679225),(1271,15369683039),(1273,1094477526070542490),(1274,100065222270992),(1275,117657408626704),(1277,14362214495),(1278,1441218408795824169),(1279,10335953038),(1280,10335953035),(1282,783707158931955850),(1283,8670987639222433071242),(1284,1094498968963555482),(1285,12550611091),(1286,96720780832565599482011680),(1287,93468153200689),(1288,1094498968359362743),(1289,1062978719373934731),(1290,4464634535077439062072),(1291,4464630031477811691576),(1293,1711434386572542012),(1294,8486493186235368398982),(1296,1441185969377378333),(1297,120409141239986),(1298,1842027227269890082),(1299,8560329699376321839238),(1300,1630365194696540234),(1301,62871485144761566481203340),(1302,1026940025743884441),(1303,264948790558054204299589271594),(1304,120960977551547),(1305,15089945614031377539106),(1306,11745304721),(1307,1657391190910009385),(1308,127006881923177),(1309,1099011914909311159),(1310,8966176068551893532811),(1311,423371354281426970),(1312,27918057534),(1313,100616656593031),(1314,25569247294),(1315,522476936711864382),(1316,226507180834876),(1317,8966176093294126874824),(1318,133602676686911),(1319,8966176086144348250251),(1320,133605160050835),(1321,783706608773414975),(1322,1261601),(1323,3514711),(1324,111611168825483),(1325,1163297),(1326,10469900349),(1328,1310747),(1329,1094501165839081611),(1330,1094477525197996179),(1331,806196014372839450),(1332,990912328303599755),(1333,28454928446),(1334,12766097270135124099163),(1335,14430150866),(1336,4169446102999400841278),(1338,127005942538375),(1340,1053937981860438159),(1341,792372905793811860984156127246),(1342,544987235649716256),(1343,819754099772031039),(1344,534854176828936409132123234450),(1346,8486484176836754882716),(1347,1310735),(1348,145657470096019569166547312004427082432546),(1349,12281389107),(1350,12765867526630610264146),(1351,12550668445),(1352,423372453860278304),(1353,60147527928094857838018574),(1354,1508738864276439072),(1355,101717107974310),(1356,1089990971155439762),(1357,127008761389254),(1358,1094503917571113162),(1359,10537353358),(1361,15571148995),(1362,14020070494803673833564),(1363,7018540732099647383240000716537930),(1364,127008090284167),(1365,1094504467595583690),(1366,1504253958830006342),(1368,15638143153),(1369,299616854756740847033538379810),(1372,127008090284233),(1373,14698373280),(1374,104575551798932480008347677),(1375,1058470172011749515),(1376,127008761258150),(1377,16443408573),(1378,73450951463264434129682626),(1380,73146911988722182323912850),(1381,8929066404872709161106),(1382,118761685852295),(1384,73449401720555920811966598),(1385,11806618802804601774112),(1386,1855517135095595040),(1387,8966176092744169619654),(1388,968374534997680271),(1389,101167351947411),(1390,299615645683329272013247643682),(1391,58639839069354977142194310),(1392,102816485294234),(1393,819754099772031033),(1394,648596970684858415),(1395,995408229805039670),(1396,14430027929),(1397,118207835922567),(1398,1666398390298886226),(1400,1261713),(1401,1094503917571219669),(1402,1058449279075868826),(1403,12550643854),(1404,66196437098682903925309578),(1405,1630361895557619754),(1406,100066027626524),(1407,1094478076094660755),(1408,36574175471422335722242073),(1409,8117414157133615882380),(1410,118761685377159),(1411,118761685516423),(1412,1040428282691272873),(1413,103366643761299),(1414,810742502202146832),(1416,103915862720668),(1418,1089990971020664967),(1419,10469965885),(1420,8966135548799832473746),(1421,126458267320463),(1422,126458267320454),(1423,1035948325248065670),(1424,73450582456316567458594962),(1425,8929066404873044705419),(1427,127005942538415),(1428,8523413682784197525638),(1430,133602945179801),(1431,1441184319573041169),(1433,15906611372),(1434,990912328974688403),(1435,4464621024276342235168),(1436,111829918476942290041921591),(1437,1878064824006098994),(1438,3468267135425726201894),(1439,11437499272096421175334),(1440,29922832695026112912244742),(1442,1058470169796755610),(1443,1657391190909968401),(1444,127008760782983),(1445,1693419988063158328),(1446,1666430276538884178),(1447,8523422703179806687386),(1448,599233709697994210938191503560),(1449,1062978719844090060),(1450,1089992620221554834),(1451,129207784546474),(1452,1504258906229702670),(1453,1657386792259026961),(1454,129207314784410),(1455,51681006338090),(1457,6641602578040591900730),(1459,120409074057386),(1460,11745362055),(1461,8412526042313250930856),(1462,103366643761291),(1463,7158183480145401471146),(1464,7158183480145401471149),(1465,133055739748507),(1467,4243174508307478405146),(1468,133605830893746),(1469,103915594293383),(1470,12416606375),(1471,1040455773099180166),(1472,100616455323795),(1473,127007083249801),(1474,1094503917571063974),(1475,1094503917638443174),(1476,8375664084311025746090),(1477,101716571013289),(1478,10268844167),(1479,6899870505320913616959),(1480,995415378779332754),(1481,1053962723422060682),(1482,6862977020473640075402),(1484,1058470170803527855),(1485,11745312903),(1486,842269349196808334),(1487,1491007),(1488,119858981978175),(1489,13208413754460270772311),(1490,14631329887),(1491,64987511261047826846703754),(1492,480373632093781352349372137616),(1493,1504261105521393734),(1494,96217066496016),(1495,599227965676834873488524402834),(1496,6899888524119080394894),(1497,6899906538517589876878),(1499,133053121708095),(1500,12550668427),(1502,121510666248348),(1503,1026937277300359313),(1504,1053944579802652841),(1505,13577348635934797389872),(1506,13577348635934797389871),(1507,481935193276923918),(1508,990912328639144093),(1510,8634098644228005576842),(1511,8523413685532976595112),(1512,13208337187767973240879),(1513,8043744303020015943879),(1514,133605830877362),(1515,6863017556719449718930),(1516,972865490711117887),(1517,981886983817895994),(1518,963870386016690230),(1519,5608467799828595417175),(1520,810742502202245148),(1521,14295900304),(1524,118761685475475),(1525,96768768655499),(1526,129207784300683),(1527,98967590600816),(1528,968376736503939206),(1529,111829881506892948957519927),(1532,423370803787333661),(1533,133605830852786),(1534,8929061901823173083271),(1536,1261583),(1537,119860794843274),(1538,133602945056915),(1539,127008760987814),(1540,101167351988371),(1541,96218006134923),(1542,13208413754460270682150),(1544,7158165463547801387146),(1545,1433745),(1547,1089997561312190569),(1548,1053968764226060393),(1549,4624869764775942602002249773301894),(1550,98967590600824),(1551,1441184870067273776),(1552,122407096840672632358789126),(1553,118209782366271),(1554,1094498966815842487),(1555,13651113095330339184727),(1556,8412710712440646025373),(1557,16242221173),(1558,1089970077414260853),(1559,124806650757288),(1560,8412557571359201657000),(1561,1026919682631073959),(1562,1089950282312196177),(1564,119857237393501),(1565,1089990967061004381),(1567,13872496542763753201720),(1568,8670843516337842946223),(1569,68915671624569631903293594),(1571,2292159898610742275262896285294626),(1572,68613513974664914764382374),(1573,129207784317098),(1574,8523422685585540047020),(1575,4464630031478080127036),(1576,601692659760069931654302892058),(1577,66195846802871445708161179),(1578,1612345298024849446),(1579,511804786775567017320404041085301027045410),(1580,599229175598796675348692066443),(1581,1058470169930997930),(1582,409868252719071246),(1584,13872987473606244515896),(1585,810742502202212376),(1586,9003105611335123452051),(1587,1053941280395296874),(1588,126451354099783),(1589,102266259095598),(1590,1053944574902657067),(1591,1035926881885814886),(1592,1035927977906790439),(1593,1094500068475199642),(1594,113647550457459571793002552),(1595,11806425148020893278240),(1596,1094503917571096749),(1597,122105824769582096451960866),(1599,114910240563337),(1600,599233709255209286277610487951),(1601,62870562861605474578579596),(1602,1099011913835569335),(1603,118761685672083),(1604,7158178974896976421002),(1605,4169446097499694956561),(1606,1035946125889568951),(1607,968376736504209471),(1609,10738704523),(1611,36574175471425635465281592),(1612,13577348635934730281008),(1614,4280153590688689913918),(1615,8043618171440365453447),(1616,14020507339568072835132),(1617,96768768688273),(1619,120407261847691),(1620,8523269561548874596490),(1621,968374535937212561),(1622,133605361377419),(1624,8043618171440365453455),(1625,1094495120403849351),(1626,569508638508957846655575195704),(1627,100953792088679767104741423),(1628,118209849516192),(1630,8523269561548874711178),(1631,12322934004626560786446),(1633,1067482319471222954),(1634,1558330690402746459),(1635,7158178974346951868550),(1636,8486466127797655748697),(1637,114856882069391935814860860),(1639,1094495670428688586),(1640,118209782218815),(1641,68915671633582329186009230),(1643,5608467799828595679289),(1644,11142342361366476963878),(1645,8486344547653704114310),(1646,11677859903),(1647,102814606057617),(1650,73148683042805687247913099),(1651,842258351731556380),(1652,986406528176316550),(1653,88520417738776),(1654,8670811988390866796691),(1655,102814740168824),(1656,129207784128651),(1657,569499570421400909895048871964),(1658,1094481371877949574),(1659,599229175598801197092744413318),(1660,986391685037768843),(1661,116010826260627),(1662,133605830647955),(1663,13355960682153648021546),(1664,1753183),(1666,1286286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d441f884b0dad 0x27ec4fb839b0722 0x228420e8bbf06ce 0x2e425489ef099a) (w 0x3f44cc8b5d09a6 0x2bc0588063063e 0x136c49e88c28173 0x11aa18fc48900c6)) (q (w 0x275a1c8c489085e 0xe445f18983054e 0xaec18f84df11ce 0xc44f389e513be) (w 0xc605c80b100c6 0xaee03184d51575 0xbe40de81db023d 0x18844a08969047e))) (q (q (w 0x16dc4fb830f0346 0x2bc096813d0286 0xa0c3078abb1142 0x3f415d84a9080a) (w 0xc605880b90062 0x2aac1c0802b0235 0x10641b383cb07aa 0x18c2358ae9113a)) (q (w 0x121c5d289d9015e 0x2c544f040638912 0x12c031848708d6 0x50424481250236) (w 0xac0b240638062 0x128c0db84690222 0x242408d81250096 0xa0c24389470282)))) (q (q (q (w 0xc60318d010062 0x90a031c3470d25 0x4c439440af815a 0xc442340b18e12) (w 0x44665087f48173 0xc447186630936 0x19440d285ec823f 0x1b0434081eb09fa)) (q (w 0xcdc2e28437082a 0x47c11b814f013a 0x238c45c830305c6 0x11b45828380813b) (w 0xc6432e411f8256 0x6de018875e8347 0x4c439842438eea 0xb744d242838e22))) (q (q (w 0x19a436285450eea 0x20944388847131e 0xea4018855d0632 0xc7e18181108577) (w 0xc418c8a6718a1 0xf6446e84c68723 0x1ae21cccac509da 0x2c1403f439b8062)) (q (w 0xc40bf86028777 0xab4593889a8793 0x2740d189a101ba 0x18ac52084530d72) (w 0x27601883190b9a 0x2721e5c3030721 0x1c4463409d86d6 0x2ba40918aa906ee))))) (q (q (q (q (w 0x231444d84c3098a 0x68c04e81431956 0x35c2e6862b0af2 0x12bc18c83cb01ba) (w 0x1ce204ec03114a2 0x1bda15dc73b0576 0x295404e43d3846a 0x27625783cb01ae)) (q (w 0x178a1eac9290b21 0xe0c2df43d78062 0x206440e83030f32 0xea440187651002) (w 0x37424c82bb0686 0xf2c315866311c6 0xc6425785cd1482 0x327c1c042bb8062))) (q (q (w 0x47e2368bbd023e 0x49458280e511e9 0x47e08f813d0252 0x237436a84050575) (w 0xc7a04ec09d0d66 0xc64257809d148a 0x3741c8409d8062 0xf1c55342bb8612)) (q (w 0x22540f885630786 0x294408f87a1056e 0xe0c2ad85a1158a 0xc0c3cc85c70b8a) (w 0x14e440387d30e76 0x18ac25782bb013a 0x290447186630b9a 0xc6416b88710c92)))) (q (q (q (w 0x6045a041f18062 0x47c285850f0e4e 0x37c2b085a306da 0x16fc213852301c2) (w 0x1cdc1c885c70b8a 0x1cac18189fd08d6 0x2741cc87330e42 0x173431584af0576)) (q (w 0x22fc4d48a4111c6 0xc40f8831905ae 0x1e641c182e8863f 0xe063ff87cb0ec2) (w 0xdb433b84eb0cb5 0x20ac41485bf0bb6 0x12bc4fe83810a46 0x2b142b084fb0632))) (q (q (w 0x17142ad85a30b42 0x14e42bc84af0b8e 0x290447185cd0c56 0xc418c88bf1352) (w 0x21345368a9c8703 0xc0c1c043c38062 0x7c618f81f1013a 0x272c57583290821)) (q (w 0x69c6108c7a863f 0xfe42d68373183e 0x294418f86fd046a 0xf0c06b8561102e) (w 0x13141c885c70b8a 0x208439f83030986 0x203c3b887db101a 0x238c324869703e2)))))) (q (q (q (q (q (w 0x211c15d862b0cc6 0x12bc2e68a4110e2 0x7c6018809d0632 0xc7e15c817b0535) (w 0x1fcc318836d007d 0x15842d18ac502be 0x17141a883f50ab6 0x19244fe85bf0b8e)) (q (w 0x2904438862b11c6 0x14e418c84af0b9a 0xc0c3ab87ef0f82 0x2743fd87f70062) (w 0x22ec3ba403f83e2 0x134401f409d934a 0x7c62c482aa807f 0x28a21b6c06b0029))) (q (q (w 0x7c40c543818752 0x29440ff846b0322 0x4cc37841f19552 0xe46115833483ff) (w 0xfa1e5c8c50675 0xc4419403f86b2 0x1006271838087c3 0x1014201c6890daa)) (q (w 0xc3c42883d70d8a 0x10563da87290f6e 0x105e01888c51521 0x29745738b37162d) (w 0xa9c36f441f8062 0xa9e09881330e06 0x19bc07c8a010159 0x2ba153c2a70dfe)))) (q (q (q (w 0xa9c21ac12900ea 0xc3c67342a791ce 0x105c17d81250d92 0x10540f88aa9173e) (w 0x134426b84af007e 0x29043318a8c83e3 0x32e220bc031173e 0x10143598417184a)) (q (w 0xfc20a81f108d6 0xa9c26884d7095e 0x12bc01f841509ae 0x19cc187809c83e3) (w 0x35c07c82c719ce 0x282c08d8125160a 0x10540f884870282 0x29ba04ec03f095e))) (q (q (w 0x27604e81f18882 0x2a1409284271961 0x2741cc84d70252 0x107c4628336882b) (w 0x77c5838156882f 0x105a20fc8e70aaa 0xc45cf85cd0c56 0x4a424888f4882f)) (q (w 0x107c243841714c6 0xf34481804711ce 0x10545de84c707b2 0x135c04e839903e2) (w 0x107c24382a68733 0xf3420a84d70732 0x2740f884c707b2 0xe6618e8c76813b))))) (q (q (q (q (w 0x1c4408d895d0249 0x2e7a20ac1310266 0xe640238a41191e 0x238c31584d7082a) (w 0x12bc3fb81110d9e 0xc3c01f87ad177a 0x446018809d0e62 0xc418e812d12d9)) (q (w 0x105c20a896c882f 0xf344818047063a 0x7c43fb84c707b2 0x1eb4398830f0222) (w 0xc45de803f013a 0x2761fc827a808f 0x44637a817f0dcd 0xbcc12d81cf0e45))) (q (q (w 0x222c44b41f185ea 0x11b42028a9284f7 0x22021e6c03108d6 0x1b141c085c1146e) (w 0x199c45b8931131e 0xea41eb8499061a 0x1e621ecc0310aba 0x203a20ac4d11572)) (q (w 0x1054401880707b2 0x12bc26883d5080a 0x11c26284c30a0e 0xf664a589a487ab) (w 0x105220bc37d1111 0xf5602383d50fe2 0x199c49883271785 0x15741eb87630932)))) (q (q (q (w 0x1edc3dd87b30752 0x5e401884af0f6a 0x1acc46e86d5080a 0xc9e023803f07aa) (w 0x1eb21eac0e71735 0x11c01f832702f2 0x10560ec8156864f 0x2f0c51984bb0c71)) (q (w 0x9e42d085bd0a46 0xf0c2df8c610f66 0x238c31086970d6a 0xadc52088470cc6) (w 0x1d243d8878f10fa 0x1edc3dd87a70f5e 0x131426184af0062 0xf0e3d887990706))) (q (q (w 0xf0c5288ab9023d 0xc9c0238c290f32 0x2b4208fc03f0f62 0xf0e07383d511ca) (w 0xcdc11082fb16dd 0x11c26b83c287ab 0x2a3a1e1c32703b6 0x47e023811f09ae)) (q (w 0x1e8220fc2b713d1 0x22fa224c81302fe 0x1fcc0bf8523083e 0xf0c55c877f0fee) (w 0x1fc40238c290f32 0x1e5c5d0803f0f5a 0xf0e018811f0ff6 0x2b3445a8a3d0eb1))))))) (q (q (q (q (q (q (w 0x1fc4614879914a2 0xfc1e180470f5a 0xcea01fc11f064e 0xc4320404787aa) (w 0x25cc028886c823f 0xfe1ac803e864f 0x12721acc03108b9 0xc424d43c38062)) (q (w 0x112e018849887ab 0x118a228c03108c1 0xc424f445d8062 0xfae01883ea88c3) (w 0xfa21f6c03107d9 0xc41f743e98062 0x118e018891487df 0x1962234c031142d))) (q (q (w 0xc4078447b8062 0x11f60188a1481e3 0x1732241c0310da5 0xc445f44898062) (w 0x126e0188a408933 0x29aa24ec03110e1 0xc4458449f8062 0xb9e01882e68947)) (q (w 0xdca192c0310649 0xc455643738062 0x12ee018862c894f 0xe2265c0310fc5) (w 0xc451740398062 0x133e0188b5e899b 0x29c2269c0311579 0xc442a44d58062)))) (q (q (q (w 0x136e018874c89af 0x19f226fc03117f1 0xc452344f98062 0x14ee0188c6a8a5f) (w 0x18622b1c031189d 0xc453e45678062 0x16460188c8a8b13 0x31a2d5c0311049)) (q (w 0xc42fd40c78062 0x172e01886908b6f 0x18222e6c031139d 0xc42ff45d18062) (w 0x178e0188b3c8bb7 0x18122f6c03111b5 0xc451f45fb8062 0x180e0188b368bff))) (q (q (w 0x2dda302c03112d9 0xc430546098062 0x183e0188c968c17 0x217a30cc0311939) (w 0xc465a46278062 0x18c6018894e8c5b 0xb4a320c03111b1 0x35c23040318062)) (q (w 0x194610d803885a7 0x21da32cc06700d6 0x1cf43dc891901ba 0x19f652b84508cbb) (w 0x1f9a340c21d0071 0x112a264c3a90992 0xda41f64689874a 0xab459380388d1b))))) (q (q (q (q (w 0x310a348c399066e 0x684105469381e6 0x82e15e89548343 0x6a35cc1a70a61) (w 0x181c53d401b8342 0x38c31e41a18c56 0x4845c686c7824a 0xabc17e83348243)) (q (w 0x6fc0e185d702be 0x83c106817702fa 0x5de18d862b0c0e 0xf0a043c087019d) (w 0x197c10746d381b6 0x12242b385ff0c0e 0x197e3eb8809137a 0x16fa13ac0f904e9))) (q (q (w 0x122405c862b0d8a 0x1ee236bc3190606 0x1f5c40486d7151e 0x207c1c184af0eda) (w 0x202c099873d0f32 0x1bec411812d0fb2 0x1c8e03881288dcf 0x1e8a3a1c12d0dce)) (q (w 0x5dc19a820f0ea6 0x8ac244862b0c0e 0x19c3c588850f72 0x28d404980f5014a) (w 0x1d0c31e8129024a 0x2e343b687d71012 0x1b9c090873d061e 0x1882373c81f025a)))) (q (q (q (w 0x147440a47438172 0x18f430780290056 0x46406480530116 0xc3c39e811d1606) (w 0x208c3a1833505f6 0x32f2045c471103e 0x1e8c156812d14b2 0x3263ec8823056e)) (q (w 0x15dc2b983f51565 0x1f5c27c80b90d2e 0x11c404582c30eda 0x476411881f0a46) (w 0x2e3452c8c0911e9 0x1f6409689cd173e 0x47406488148e9b 0x28b41ee874d0116))) (q (q (w 0x1b9c09684e11562 0x4a2064c7d91016 0x21609680c9010a 0x19744c485551035) (w 0x28d466f80670f16 0x1fe45c6863d0252 0x17c03083d10caa 0x121c373812d00ba)) (q (w 0x122c3ec880b145a 0x205465e87a280bb 0x14dc045811d056e 0x1d3402780330196) (w 0x1741ee808d0122 0x28b42468823010a 0x202c373812d09c2 0x238c24d405d8fb2)))))) (q (q (q (q (q (w 0xc3c4428ccb00c3 0x28d439e863d01ea 0x208c0908b8d024a 0x28b402e83cf0ab6) (w 0x138424387d91016 0x4b4391812d0dce 0x1e2c18e80b880bb 0x15a42ba81d10d2e)) (q (w 0x1ee2042c81f0ab6 0x206c2e6831901f2 0x14c36180510ab2 0xffc1f880851402) (w 0x21a042c81f00ba 0x18f40948125013e 0xc0c2ff4087971a 0x136404280868117))) (q (q (w 0xe202ec12d00ba 0xcac40f822b146a 0x2e434d405d80ba 0x4cc4a2873c810b) (w 0x1e8a043c05d0df6 0xa418185eb0cbe 0xc643c582290252 0x38c31e87b916d2)) (q (w 0x21c06b80e501ce 0x17437d81330e7a 0x5e43dc405d825a 0x1e2a043c743112a) (w 0xc6418e87b9030a 0x8ac6098038811b 0x208c40f82c5010e 0x1bec098873d011a)))) (q (q (q (w 0x17602e871d026a 0x1812043c1db1325 0x284134408d863a 0xc3c1cc409f8502) (w 0x24bc47d8c108143 0x1b744e940c9939a 0x4762028c848197 0x32090c4c1062d)) (q (w 0x6160ec8b9d1326 0xbe412e8c5902b1 0x74607e8cf703ee 0x2e3a134c1910a3d) (w 0x63c5c742818326 0xf3e1d482cc8657 0xaa21e8c5991391 0xf7607a8869175e))) (q (q (w 0x47a1ffccd1173d 0x1034230448d881a 0x195610780388c0b 0x1e00680071835) (w 0x160a006c2490f6d 0x195e33f865700ce 0x5230ecaa30c39 0x2b5232ec00f0026)) (q (w 0x10341ea465f8172 0x1a6e206845c8cff 0x17aa361c8430071 0x1a9c24c46dd800a) (w 0x11e0ed80468dcf 0x221a37dc931093d 0x1d3624f865f1262 0x162215dc4b50575))))) (q (q (q (q (w 0x12d42ed4753846a 0x1d5e115865e8bb7 0x126a264c4c907d5 0x19e4244475f9676) (w 0x1d9e03089a48cf3 0x1e660b4816d0475 0x29223f1c98f093d 0x14723f3c55d0172)) (q (w 0x87c0da80670d1a 0x99a346c1891612 0x25c12848258152 0xcdc14b829b0616) (w 0x8cc117862b0c2a 0x1272128c65f0912 0x1dbc17848298c92 0x3d42e4476f85e6))) (q (q (w 0xc4c1888b6a905b 0x1d4620687508623 0x171a3cbc7970f3e 0x26043ce483380c2) (w 0x20a42c3483d8f4a 0xfd41f986388b0f 0x87c4c9819a9087 0xcf416080588337)) (q (w 0xf82160c4b5061e 0x3c2423c1330602 0x19f424e40f18b32 0x8d41cd467d86de) (w 0x20ce18188329097 0xa92428c5990a5d 0x201c6188bef050a 0x63c1634855830e)))) (q (q (q (w 0xa9411f895a90bf 0x1a9c3158337055a 0x21b617d84990912 0x1cec0998c130df1) (w 0x12d420683ce90e3 0x19c0e887f706de 0x21b4647812b0fd2 0x13c42a8881910e2)) (q (w 0x1cec42f89f3103e 0x215410081f70626 0x644409818f0faa 0x63c3ea8ade879f) (w 0xf3e0c782c7079e 0x7f45f748558552 0xf3c14282191716 0x2b7a42fc85503b2))) (q (q (w 0xc3ea821f0096 0x217e1e781d910be 0x334a32bc3a90cad 0x215412983cf00fa) (w 0x217c12e863f100e 0x217e5a4890e90ab 0xf3e1e788550555 0x1eea3f1c7e30a8d)) (q (w 0x2942564855856e 0x9d40ef8ac890db 0x21fe0de84ce90e3 0x1f3a173c24905cd) (w 0x22061a183470a82 0x20cc2e1843d0b4d 0x169e05c86c50606 0x2c07f83071725)))))))) (q (q (q (q (q (q (q (w 0x2c24278840e81ff 0x21c0ed823900e6 0xc1e0ef8b6c8473 0xa92309c5230c25) (w 0x1a02443c2c904a6 0xf82340c2210456 0x8ac4d3488985f6 0x1a6e1b7869a913b)) (q (w 0x1b82450c31d0939 0x76c2a848a5861e 0x22c60a18caa914f 0x1ae245ac3f907d9) (w 0x265235cc573071a 0x114245dc1ab12a2 0xcac43248bd817a 0x22fe46984988657))) (q (q (w 0x27aa289c5130a69 0x30bc4744535805a 0x97c4f981f71176 0x2842461c2850356) (w 0x23260ab815b069a 0xa9415588c312e5 0x4fc09248c384be 0x3f45cd413f81fa)) (q (w 0x7ee28181fa919b 0x95246cc0f919cd 0x1466d42558592 0x119e07184668593) (w 0x23ba46dc005163d 0x3f467248dd8006 0x1d7618c875c91d3 0x2752477c31d19b1)))) (q (q (q (w 0x4b415348f3800a 0x1e0b98006854f 0x211a0b9c14f0811 0xc6441944098632) (w 0x211e07c8cf89067 0x28320c2c0f90309 0x2c4384903863a 0x245618e8ad290e3)) (q (w 0xb020d0c31d0341 0x76c10d42c18262 0xf2619183c89253 0x2eba1eec3dd1971) (w 0x1ec0c2493b81ea 0x24f60ed8b44830b 0x223a080c1010f8d 0xe5428947c791a2))) (q (q (w 0x144e03586f8872b 0x19e24a1c829197d 0xb143dd4945856a 0x6a434e49498e12) (w 0x1d3611a874c8d3b 0x208242ac8550f1d 0xfba4a5c7a1056e 0x258a347cafb0d1e)) (q (w 0xdbc1ac494d8606 0x12ac5aa84ac929f 0x153c0fd855892a7 0x161411f88e083f7) (w 0x153e2bc84e309e2 0xf824aac06707dd 0x7ac0b949579342 0x5ce11b82e10082))))) (q (q (q (q (w 0x17ea41ecbdd1079 0x2072116c06b045a 0xfaa2fdc79f12fe 0x7142ff495b8752) (w 0x258e28d863a92bb 0x25b624f898f0a81 0x1fdc40c86cb1025 0x15d24bbc7e9103e)) (q (w 0x146c3f9497d8456 0x1f7e3fd87f50fbe 0x4ac0a089c11361 0x21a439447f5824a) (w 0x17fa4bfc319050e 0x261606e89818602 0x15624c4c2c50dfd 0x76c4c5c34f0696))) (q (q (w 0x1d1435685d2932b 0x91a356c2af0566 0xf1c2a04247817e 0x13b467e43c7877e) (w 0x18841498894933b 0x71405c85cb0bc6 0x13943d942938606 0x19241f749ab8f6a)) (q (w 0xbe40eb88ba937b 0x2c4410085569387 0x22fe45f845c8aaf 0x127a4e2c88b105d) (w 0x23ec31d49c990a6 0x272e0a08b691416 0x4a407a807d0c75 0x235a4e7c8fb024a)))) (q (q (q (w 0x1cdc4e58c8f1992 0x24bc15689cf027a 0x1e1407a88c3102a 0xc643d98939063a) (w 0xa1418b48d7902e 0x235c3f981d11446 0x3d412e812b1186 0x323c3e6863b125e)) (q (w 0x273c09e88fb1272 0xc643d9831d0f0a 0xb04118805883a3 0x179c02cc4b5061e) (w 0xea4230866b0c56 0x1fcc489881101ae 0x23344f5832b0256 0x74400b818f00fa))) (q (q (w 0x273c37a813d0e6e 0x1d843e587fd1826 0x272c38b8c8f0fca 0xc643d9831d0f0a) (w 0xe7c1b341d19272 0x1bec2bb423195e6 0x33e21f80ce850b 0x1fbc4048c270fc1)) (q (w 0x2160c4fd09ee 0x118c398439f812e 0x326440d443f8c0a 0x1bda3f0c8151046) (w 0x30c23f2c6f50d96 0x140415482ab0372 0x2ff23f7c2a91382 0x8d420448d7800a)))))) (q (q (q (q (q (w 0x33e22280ce9227 0x28442d780a71185 0x27f462b493984be 0x8845b849cb8b86) (w 0xcec17d894d0072 0x2bd24e7c337122a 0x19424eac82f1622 0x19e2328c2210456)) (q (w 0x296c19c49d7929a 0xe24efc74313b3 0xcd4110822b135a 0x122433c862b025a) (w 0xf7c2a249ad9136 0x24840de855d0ae2 0x1cdc32887390a46 0x5d40c88073039a))) (q (q (w 0x88411a8beb0dc2 0x1a2c05c86970e7e 0x1ce24f88530936 0x18ac039807b13b1) (w 0x1742039c9ad0912 0xf7e039803914aa 0x144025865113bd 0x4b45dc43df87be)) (q (w 0xf7c394808d0a8b 0xf7c039803887bf 0x28040b489b680e7 0x1c9446c81851256) (w 0x1cc18c831d0e52 0x612039c0030e6a 0xc46c83df95c2 0x1a5c4be49ad83b2)))) (q (q (q (w 0x14c2aa80b90ab6 0x173439c81df05ea 0xc7403982fb129a 0x3e4433497d8456) (w 0xa4423488450036 0x2e435a84890c0e 0x14b416186168037 0x6c2198843144a)) (q (w 0x1d7c05c86970d6a 0x1ccc193873d1106 0xc7439f872b0e42 0x8fc185830d0456) (w 0xbec4be894d11da 0x4b4364401b80e6 0x6c393873f0b12 0x1cc17d822b129a))) (q (q (w 0x1c944d6894c8037 0x6e39a80730036 0x1ce17d83271299 0x1b5200dc01b0e75) (w 0x10ce67e84291412 0x185e1568cfb1135 0x233c238814101a1 0x128c4a686ff14aa)) (q (w 0x2b0c3938afd05e6 0x33f439f8b7917aa 0x1cbc21080a3080a 0x2a42c68597084e) (w 0x226c33c40a38c2e 0x98467e8a55129a 0x165413187290632 0x25fc57e40a38146))))) (q (q (q (q (w 0x143442985aa8843 0x174c2f884eb0947 0xe45f085cb03d2 0xc64291823f04ae) (w 0x1cdc1528175031e 0x29d452182a90e52 0xafc161889b10d2 0x1c8439982ad1312)) (q (w 0x28c33785790e7e 0x1bfa2e5c73b0036 0x2aa439784790236 0x19bc5a4873f08e2) (w 0x31d230bc01b0146 0x1462364c73f005a 0x20dc30b86c9133e 0x28c337873f0c4a))) (q (q (w 0x7e403246178036 0x8d432886e10112 0xcdc19a812d0442 0xa401287430036) (w 0x172c00d80a30cde 0x1dc39240898e76 0x1a0411a822b0dc2 0x19bc0448743066a)) (q (w 0x172c39d801b0146 0x1c94466893880ef 0xc7457e897f0e52 0x6c051866f0632) (w 0x1dc49f894c8113 0x107c24c41f98112 0x2d240c9819c8b97 0x157437d8bc2833b)))) (q (q (q (w 0x1cfc34088650e72 0x126420f817500fa 0x25340ce87370a46 0x19bc39f81f90e4e) (w 0x1dc39d801b0146 0x5fc2e541f98112 0x1dc4a6893f0e4e 0x148c04481f90072)) (q (w 0xf0203bc73f0e76 0x6e460343c1832a 0x2df45bc441f8a32 0xa3c2c645cb883e) (w 0x1bfc06980b50d3e 0x2aa4290872f1092 0x216c54d851706ba 0x1cd40ba8025005a))) (q (q (w 0x172c39380890e7e 0x19bc03b87370782 0x1b8205ac01b0146 0x21bc2d6812d00ca) (w 0x1afc35e862b1262 0x354096886e80cb 0x11c423c86ff0c2e 0x6d439780650b72)) (q (w 0x9c1be852102ce 0x2d428f8519180e 0x2d241e0889b0b96 0x7e401c80770e6e) (w 0x28c337873f0112 0xe5a032c73b0036 0x6ec29b4077804e 0x2d3c39840898746))))))) (q (q (q (q (q (q (w 0x263c2c78381014a 0x226c23e849f0b2e 0x1ce4235886308e2 0x138c39f873509da) (w 0x109c39d842100ca 0x19bc213846f00ee 0x262430740778036 0x11b4574873708e2)) (q (w 0x1dc01380250a3a 0x1cfc210873b0112 0x1a043418ba280ef 0x148c011889b15fa) (w 0x94044851d0e6e 0x28e39f873b004e 0x159c05ac8570cf1 0x1ca44a6823f0632))) (q (q (w 0xaa44f582ab055a 0x1cbc03284e30146 0x226a012c02500ee 0x19e2051c2ad0552) (w 0x34e394894d0632 0x6d639289c911bd 0x2c2c2cb82fb0fcd 0x6f40e2872918ca)) (q (w 0x1ce400d80250cde 0x22451341bb8e4a 0x1c9a044c02500ee 0xc6418d872913d6) (w 0x1cbc4a1873a83f3 0x7e4044873700ee 0x6d2147c6e100ce 0x194271828f00f2)))) (q (q (q (w 0x22439b80770e5e 0x19bc602872703f2 0x1c92044c01b004a 0xd401881b3043a) (w 0x4a4096888d0dc2 0x1cea044c0250112 0x13820d9c73f187e 0x1b5c33c84af025a)) (q (w 0x1c843998729129a 0x6d639d873f0e56 0x183c23c8a0b0dfd 0xe8439d81b50e7e) (w 0x2e0c39b8383073a 0x1dc39781f90112 0x22600d80250cde 0x20bc42988ff093d))) (q (q (w 0x148c35981990a1a 0x194271873f0a0e 0x98c39d81ad02ea 0x6d600d80250cde) (w 0x150c0de80f505f1 0x98c271849f131e 0x157400d80250cde 0x6d439b84ed0e72)) (q (w 0x7e639d80650112 0x2bf418e81910e49 0x2240da873703f2 0x226427681ba836b) (w 0x9403287250332 0x1cec04481ad02ea 0x6b60da87290632 0xa5c14d80c113b5))))) (q (q (q (q (w 0x71c310861113fa 0x31c05c84990382 0x13b40c887390e4e 0x138c39f872b0e66) (w 0xc640ba872f00ca 0x1cdc29184a28377 0x6d439481ad0376 0x194271873f0e76)) (q (w 0x1de044817500ee 0x1dc15688611135 0x9600d80250cde 0x8d432880790dc1) (w 0x6f444e85cd0e4a 0x11f421c85c080ef 0xcd451286390b42 0x22605c86c50c42))) (q (q (w 0x226c53a88610cdd 0x2220d6c01b055a 0x2e434b85730a56 0x168c1c58c468113) (w 0x15bc24186310b42 0x1ccc03b83c70112 0x1a5c39f872b0e42 0x127c4c785430172)) (q (w 0x1a5c0d68a370aba 0x14e42ae86b30172 0x1de03284e30e7e 0x15cc2b88a331085) (w 0x148c39587210e66 0x16f422a41ad8e7e 0xe1c2d181ad05d2 0x1c843078c3f0876)))) (q (q (q (w 0x1a5c310873f0e56 0x5d405180b90d6a 0x12644d4865b0a1a 0x1ce427687370a46) (w 0x194271873f00ee 0x1de582866e80cb 0x230a017c535005d 0xc74392802f11b2)) (q (w 0x9418c872915fa 0x257c4eb402580ca 0x9439d402f8cf2 0x1966118afc804b) (w 0xb405186810cbd 0x6b6582873b08da 0x2bf4143889108d9 0x29c01741ad835a))) (q (q (w 0xa94156802f88d6 0x226c01741b5990e 0x19bc6438065036a 0x275a017c01b035a) (w 0x11e437f889b1416 0x1cfc238802f0e5e 0x27f417485c280cb 0x1cac3908729129a)) (q (w 0x6b6012873f1106 0x6ac15689cf17c1 0x177c0d6876b125e 0x95405c86210d8a) (w 0x11d439d872d00ca 0x1cbc23c86ff08e6 0x19639f8471005e 0x19418c8a0b0e51)))))) (q (q (q (q (q (w 0xbc39784790dfe 0x1c92032c73f08e2 0xc7439480c98192 0x6ae396831915fa) (w 0x2e3437083f90e99 0x6c032866f0e76 0x1cbc23c86ff0356 0xbe39f8471005e)) (q (w 0x2b7439388590b69 0x8fc12482450872 0x25344b485630b86 0x1c8423584051106) (w 0x1b1435a84710e56 0x1cfc24c86a70172 0x1cec012873d0e52 0x6cc31a86a280cb))) (q (q (w 0x57415f82450abe 0x6b44fe87e70b86 0x11d42398883129a 0x1a9c39d80650e5e) (w 0x126431086b50d8a 0x1cac39087330172 0x9439e87290e7e 0x576153802e80cb)) (q (w 0x6c08d8a0b00ed 0x196032815d08e2 0x170a03bc9511195 0x7ba0d5c3350ada) (w 0x6b615f82c30b62 0x18e442883c50ae9 0xc2c1988a2505d2 0x6b42da852d0356)))) (q (q (q (w 0x194397847508e6 0x188434b86b50d8a 0x1ccc441873b0172 0x9439e872b0e42) (w 0x322017c02f0e7e 0x1ca40ae8b9f063a 0xbe396802f0632 0x1f40c78bb30255)) (q (w 0x1dac45d82f880cb 0x19433788d904ba 0xc743928c891382 0x6c396873515fa) (w 0x2bf2064c3190e52 0xc744e687251912 0x1cb418c87290192 0x73c17c40c98036))) (q (q (w 0x19bc46c8be104ba 0x1cb464480650596 0x225a0aec01b110e 0x974497876b1386) (w 0x4b432f41ad81ea 0xab437082290192 0x18c451c87368367 0x2c54014872f0db6)) (q (w 0xab40d981290056 0x324017873f0e7a 0x2f843fa80fd0e62 0x19bc5c688871486) (w 0x1c9400d8735035a 0x1cba0d9c02502ba 0x6cc1ee8ca919e6 0x2f843fa80fd0e62))))) (q (q (q (q (w 0x5740d6866f1486 0x1cf43968735110e 0x6c064802f004a 0x1cf4234873e82bb) (w 0x96064802f004a 0xbe39f815d1312 0x4b406981411311 0x46a064c73f024a)) (q (w 0x28c56d866f0052 0x6c39f82ad1312 0x6e012802f0192 0x6e00d889b0049) (w 0x1bfa012c26d0d45 0x1542017c98907a2 0x116449040a39986 0xae418f817b0c62))) (q (q (w 0x32624486150a46 0x34e07280e30ce1 0x1c94382884f0f19 0x6b61eb878882bb) (w 0x6445bf80650bf1 0x2f0412b82d48367 0x2c9c47089eb139a 0x2e220dac19109e6)) (q (w 0x76c03e82190be6 0x13b43dc82a910ca 0x2e7c18c8191036a 0x47426641b5869e) (w 0x27cc46581bd051a 0xea412f832701f2 0x248c07a827a823b 0x1e1c2b28195023a)))) (q (q (q (w 0x22143c584b509da 0xd3c27181b50e4a 0x24e208ecb9f063a 0x22143c5825f1846) (w 0xa1c59341b5863a 0x7e613e81f48377 0xac3a0821d11c2 0x6ec5bf889110be)) (q (w 0x64413486330a02 0x123c5cf811d036a 0x9560dd81b2823b 0x95444287ef0a31) (w 0xa364e6811d0af2 0x1df420681ad0f0d 0x6b648d8725096a 0x9d449180f500ed))) (q (q (w 0x65414f81ad00ef 0x15e412a8885051a 0x30c2146c31d023a 0x9d418381df18b6) (w 0x1e0c0c681950eee 0x147c4488b7e851f 0xae414781ac8573 0x15e412a8885051a)) (q (w 0x5720d6c31d023a 0xea41e68471090e 0x57618e8725096a 0x19c0ae828f0f0d) (w 0xa1c154819517e2 0xc7412a8885035a 0x11ba0aec11d0af2 0xaa436c846d1532))))))))) (q (q (q (q (q (q (q (q (w 0x1a220d6c287125e 0xc1c35589350cd2 0x65411f87770b0a 0xa3615482a5189a) (w 0xc740ca829f00ed 0xf443c64077910a 0x8fc2c289410d6a 0x273438280770556)) (q (w 0x13fc271828d055a 0x10342798725096a 0x57444281ad0efa 0x47418e848f0af2) (w 0x1ad41e887ba80ef 0x1c24206854f1282 0x273415683190106 0x1dac03e815a835b))) (q (q (w 0x240415481ad10ca 0x13cc03b81910376 0x25408e857902ba 0x13cc12a40778636) (w 0x219403e8158823b 0x5764178ced1202 0x39c0ae89eb0239 0x22120d6c191123e)) (q (w 0x1f43a541bb82f2 0x1d2a12ac12711ca 0x2e0412a80e516d2 0x6ec0c881ad027a) (w 0x1de18c8077173e 0x3044155869d03f1 0x1ea43d8821f043a 0x3943a5807d031e)))) (q (q (q (w 0x4ac0fcc0e30632 0xa3609e88aa84ab 0xc6412a807d0e96 0x21f40fc88f910fa) (w 0xd4c17c41f982f2 0xa3e12e876b04ab 0x52215ccc010599 0xe0429942cd8286)) (q (w 0x1914342868b1352 0x11e41f786350c86 0x4ac32b806708ee 0xae425884b309ca) (w 0xc7e1d4836f081a 0xc9e155818f11fd 0xea435586690895 0x18f433986cb081a))) (q (q (w 0x8fc12e863b0cda 0xe0e10a812a86a7 0xbe446589510542 0x230c278840f06a6) (w 0xc9a1c3cc8f091e 0x56c4f5840f06a6 0x123c1c380f511fe 0x12d464781f900ee)) (q (w 0x63c5d8832686a7 0x1f4095835300fa 0x152437f435386a6 0x1ce43958733063e) (w 0x230c278873d081e 0x323c39788fb091e 0x167c1cf43878e6e 0x11742bf8585007a))))) (q (q (q (q (w 0x234c35383ef15f6 0x199c33288af131e 0x10341d484e508c2 0x27ac195873d0e72) (w 0x236400b818f00fa 0x1cbc1b7838701ae 0xd4c39b87210e56 0xc6c18c8c8f11f6)) (q (w 0xc6c04a81f900ee 0xd4e0a186e88657 0xaf40af80db0bad 0xcf4293856100b2) (w 0x2d6c34a805b06e6 0x1ba438483f9046a 0x242c49881430282 0x1b14366862b0bce))) (q (q (w 0x1e9c3d787490d9e 0x57a02cc12d0632 0x149429386390b4a 0x18ac105833c81b7) (w 0x176406d85ad0d42 0x1b4a06dc2350bae 0x16c1b980db0756 0xfe42f286490cd2)) (q (w 0x18a44a4833c80b7 0x1ba4384823500b6 0x1ebc3a481430282 0x157c09683190f4e) (w 0x1642e285c70ac2 0x2f6c39480770f66 0xcac0fc894d091e 0x5043d540598632)))) (q (q (q (w 0xc6402c87b680b7 0x1ec08140598656 0x5d40928129180a 0x17743dc87b71602) (w 0x2f6c3dd87ab1292 0xdbc0fc894d091e 0x21f402c8cd10106 0xc6438480770f66)) (q (w 0x31422e40db8656 0x19942f388d3021a 0x103448683d50cd6 0x304403d8128818b) (w 0x273418c87a910c2 0x27c23f410390fa 0x20c486847117b2 0x298418c87b919a2))) (q (q (w 0x20c1b780db0206 0x21f45ed805919a2 0x123c0fc832b0f66 0x248a02cc0770632) (w 0x49409480f91362 0x22144e686c311ce 0x1df204fc059063a 0x36e202840d191a)) (q (w 0x1e1a04fc141013d 0x1df418b86a5060e 0x664491896b02ce 0x26c411f825302ea) (w 0x36c15282a90592 0x1e14361848f0256 0x36e2bc8885063a 0x40e0268557060d)))))) (q (q (q (q (q (w 0x1e244d08a951169 0x40c49180750dca 0xae418f83a50f0e 0xa1c3be836f081a) (w 0x36c03380cb055a 0x15e427882c90256 0x221403b87850d86 0x12d448d87790f02)) (q (w 0x1c9404f87050262 0x1e2a06dc059063a 0x221418e86c31186 0x36e02c80db0207) (w 0x5d43be867b18a9 0x27ac2718c230bb6 0x123c3c581b5149a 0x246c39280770f0a))) (q (q (w 0x1b0c44280db01ae 0x312086c31d00b2 0xa1c1ee40c586de 0x35c08680c50efa) (w 0x27c382813101b6 0x1b0c392891b096a 0x221403b831d0f0a 0x2c54095407780b2)) (q (w 0x1b0c3be82c912d6 0x40c2bc8885063a 0x1dc02c81ba813f 0x1de42e8b5a80b3) (w 0x15ec062c6b10b4d 0xc142a184cf1466 0x17842d5898f0aba 0xc6418187e70912)))) (q (q (q (w 0xc6451980c481b7 0x15ec3578572818b 0xc142a184cf01b6 0x17842d5898f1262) (w 0xc0c3f3843d0912 0x157441983c50632 0x40c1c68a888207 0x17342b982b3078a)) (q (w 0x18ac2d58931112a 0xc0c3f3843d0912 0x40e2ae88330632 0x436324853f07d1) (w 0x175c1f6801908a1 0x28a4249809b0826 0xe241c7810d0b0a 0x20343ed87710c72))) (q (q (w 0x263c24e8a570c92 0x10f424d89610b56 0x20cc18c83030fce 0x194c3dd81c70aba) (w 0xebc27285308137 0x263c2b7809b06a2 0x31451988330b56 0x8bc0af87bb0aba)) (q (w 0x26e40682330ee2 0x180404d884309a9 0x36c51980c50492 0x20343ed87710206) (w 0x1f9c21e84890bc2 0x157441983190606 0x159a04dc7bb103a 0x9040d180c590ae))))) (q (q (q (q (w 0x1224315809b055e 0x26e3dd83030632 0x2e9c26b836f0105 0x216443080a91046) (w 0x205c3388679055a 0x5d40c8818f00f6 0xc6465182190436 0x8843dd82dd103a)) (q (w 0x231206dc971037a 0x8640ba82970a92 0x18543d2822101ae 0x40e3dd83190912) (w 0xc64086ca5507c1 0x40c52a80da836b 0x35c4b881bd036a 0x36e3dd82dd05be))) (q (q (w 0x40e3fc8c3b0485 0x5d415b81a304a1 0x1e2c31985190f46 0x13541158521182e) (w 0x13cc404876d0b9a 0x122431588230a72 0x120c2d08842836b 0x1f5c3b6856f1466)) (q (w 0x1b1a0ddc55d1012 0x266a0fcc9830652 0x1d8c30c80d9086e 0x7e439e8c3b0206) (w 0x164247880908a6 0x101c3b140d98286 0xfba081c0590962 0x19d4274836f150e)))) (q (q (q (w 0x3643f581030c6a 0xfcc1fa8c350286 0x20243eb83a90702 0x127c4c7849d0c92) (w 0x312c1ed40d980b2 0x87a081c1db0146 0x76c0fcc19300fa 0x82c07c815a8417)) (q (w 0x76c17a8b0b09e2 0x90607a863c8417 0x94603e807b0c79 0x18f2129c25d0256) (w 0x1e2c3d182b980ca 0x29418e831b01f2 0x45a15ec3190f72 0x1fe408088cd051e))) (q (q (w 0xc6c3d18c8f00b2 0x1ee418e878b105e 0x3d415c41018632 0x1e2c3d1810101f2) (w 0xc643dc831d0636 0x1ee208bc2bd0203 0x45c080831904a6 0xc743c54101976e)) (q (w 0x1d5c40f41018202 0x45e02e81010f16 0x1c7408b82c51045 0x1e2c115881e822f) (w 0x1cf40a28a8e84a7 0xf84360830f0f72 0x2e4310811704a6 0x19e208bc05d0202))))))) (q (q (q (q (q (q (w 0x302c363414585f6 0x94e08b813916d2 0x1e8a147c05d0735 0xab415cc2b7164e) (w 0xc0c08b81010cf2 0x11e445e42bd8f72 0xc7e13e88e085bb 0x28943f382770cf1)) (q (w 0x68c3dc432b9466 0x45c08087d9008e 0x1daa023c2b700ba 0xae408b433d8322) (w 0x88414742b9855a 0xae435c428f8f72 0x157434b830b061a 0x2e41f0865f0b9a))) (q (q (w 0x174080876d1036 0x222410543518a0e 0x45c08083510206 0xa3c40f822100ba) (w 0x76c36c8218851f 0xaf41a8c46d0206 0x17426883739046 0xe1e14787eb022e)) (q (w 0x6d415c81bb0675 0x2e4310805d1046 0x126c47189a504f2 0x207c1c3881b0c32) (w 0xdca13cc4af0202 0xa3c3f5811700ba 0x12dc13b83e286e7 0x1f9c15c82330656)))) (q (q (q (w 0xc3c33c83e1021e 0xdcc40d849b11c6 0x404404876d0e7a 0x1382195c81f00ba) (w 0x6d41f88c35028e 0x9e440f805d0202 0xd4408b432b8656 0xdce15e882286a3)) (q (w 0x174195881b06a2 0xdca195c28f0fd6 0x29a431e435180ba 0x332c20b8351166a) (w 0x168c2dc852115ba 0x233c47188370b42 0x288418786230c4a 0x4043eb876d0e7a))) (q (q (w 0x9e440f805d022e 0x202c3ec89b908e2 0x1fac19588230572 0x2f245ae8b508573) (w 0x6d21b9c48501e6 0x174080881b01b2 0x2c2418840d9903e 0x1fe406c81db1882)) (q (w 0x9e4147811706e6 0x1f643f5832b1372 0x208c15e82b91016 0x40433c40d980ba) (w 0x208c3d182b700ba 0x3124593427985f6 0x40c0ed82790322 0x40c105811706a2))))) (q (q (q (q (w 0x208a105c11706a2 0x9040954279856e 0x22a120c11711f6 0x1ee4095808b81ae) (w 0x64c0de82150482 0x94c48c4241822e 0x19e405e871d1416 0x94424486150536)) (q (w 0x4040ba82410436 0x9e406c811700ba 0x364229811707ce 0x1e8a120c20b09e6) (w 0x114c08b82410366 0xa3c10584f301b2 0x4040da881e81b3 0x168c0dd420b80ba))) (q (q (w 0x6d415b8589187e 0x207c05c88230d6a 0x36440a805d0202 0x188402341b59036) (w 0x208c0da81010172 0x6d60dd820a808f 0xa942fb823f0396 0x27f411782ad0ba6)) (q (w 0x1db4181839b0346 0x178408b82051012 0x17441185df0912 0x1e8c40f80b90c42) (w 0x1f82023c101008e 0x1ee4081881b036a 0x45c41185df008e 0x1a5c31084f100ba)))) (q (q (q (w 0x40406c881f0172 0x17603b88b4808f 0x1de08481071435 0x1c2438880fd16b9) (w 0x166427c831900b2 0x231206cc71f008e 0x16430782ad1972 0x364482871109ba)) (q (w 0x1c5438689b908e2 0x36638d871f0e2e 0x174c20585f100d1 0x1a62cc81f315ba) (w 0x21442588a250c71 0x1c2c380827300d2 0x69c24c86a70e26 0x18d401240698a56))) (q (q (w 0x170c258856115ba 0x1c2c38080690b8a 0x2e436285990e26 0x14ac0d384990d4e) (w 0x15fc2718a9a804b 0x1c44368840508ca 0x1ad435385b3004a 0x166423480b90932)) (q (w 0x26e41de8471008e 0x141c29c87150e1a 0x9638d871f01b2 0x9456b84651099) (w 0x36424084850e2a 0x1a626e83fe804b 0x22bc5d54025804a 0xfe442d849f06d2)))))) (q (q (q (q (q (w 0x406184856281b3 0x127c06c898f0801 0xda44aa8a2a81b3 0x263c1c084e31536) (w 0x17c24f83a9115e 0x100c02341078e36 0xf5c42886c5080a 0x157425a830f021e)) (q (w 0x41c06c86de821f 0x26e4242810f0dfe 0x1c7c24087150e1a 0x1c6c26e84d900d2) (w 0xdca06cc0250e32 0xe2083cbc90846 0x26bc659861b10f2 0xecc223870301ae))) (q (q (w 0x333c21186bb074a 0x43e38487190e2a 0x11c08bc5990fcd 0x41c3848303021e) (w 0x1c5438689b9090a 0x157426880690e3e 0x1c4401287190e36 0x138c4b6410781b2)) (q (w 0x333c21183a50daa 0x6c1878117008e 0x157406c8711020e 0x120403484d10e36) (w 0x36601287190e3e 0x168431c8a331785 0x13e41fa869704ee 0x157426a80b90c62)))) (q (q (q (w 0x11c4389870b0e02 0x1c5438689b9077a 0x1c7c29180250e32 0x1a438d80d90e2e) (w 0x1c1c6478926804b 0x1a618c831b0e12 0x36619e8aa90e05 0x2fc4291806700b9)) (q (w 0x36438b80650e3e 0x304c1b486df046a 0x94383846d11f6 0xfec044405d8e36) (w 0x40c38c855d0b9a 0x143c32d817b09c6 0x11b460983690dbe 0x94389870b0e02))) (q (q (w 0x1744b780690d06 0x17638d871f0a46 0x3d42c8882f0e31 0x1c5c55487030152) (w 0x304c36f823500ba 0x1c6c012846b11f6 0x192425d405d80d2 0x1ac2f640d9893a)) (q (w 0x1c5c38d87070456 0x1d5a083c0251552 0x1c6c08383dd055a 0xa9c02e870500d2) (w 0x41e07a870301ce 0x2040838a050255 0x2c14381405d80ba 0x94083812b00ba))))) (q (q (q (q (w 0x260c473870280bb 0x17602e86df0286 0x1b7c07c83f901b1 0x9402e80f91402) (w 0x1c6a02ec0690e36 0x20602e87090ba2 0x2a7c36f89130dfd 0x1c6c0408039059a)) (q (w 0x20602e870900d2 0x20206cc23509bd 0xaec02340818a52 0x1bfc1808609020f) (w 0x35c07d80e50e22 0x17438487070102 0x22dc25a84d28103 0x1bfc11a8b2f0c42))) (q (q (w 0x39436f84050e22 0x4ac458846b01f6 0x2c02e87090102 0x192a040c0250e36) (w 0x49425d812d0342 0x83c34388b4821f 0xa1446088af0a42 0x1c1c2f68717093e)) (q (w 0x1c144d083f9021e 0x1c403d804b0dbe 0x1c6c012808100ce 0x50c03f408180d2) (w 0x2040128b05024a 0x102437f410f840a 0x49436f817b827a 0x1a40878039059a)))) (q (q (q (w 0x4ac034c05d0e12 0x1a2087c71b046a 0x50c38281230456 0x1c6c08786df1826) (w 0x43e5f4870280d3 0x940a1812900ea 0x4a20d3c0690102 0x8d402e870902f6)) (q (w 0x17638d81a70dbe 0x1a402e8b05021d 0x1b7a02ec0250102 0x2e140234069846a) (w 0x39407181568103 0x5ee0718702821f 0x69e2ff83310bc5 0xb820dac12d1305))) (q (q (w 0x6ee1248b3f040e 0x1e820e5c55b1065 0xd20f9c71b017a 0x16540234027804e) (w 0x71c1d68546806b 0x81e07d88e4838f 0xf7a105c3f90459 0x2f1c3fd422d901e)) (q (w 0x264c60e4241903a 0x8b4445807d16f6 0x1f7417c8ae105ea 0x2e6c5858670845b) (w 0x1b2c58e87ec84a3 0x205c5cd86710152 0x1264353822d008e 0x2e4c3fd4253847e)))))))) (q (q (q (q (q (q (w 0x19c4054881d04a6 0x12bc2e342539736 0xfbc1b787ed166a 0x80460e808700ce) (w 0x103c45383a50ab6 0x192436282531732 0x13c440b849d0172 0x2e6c3388259045a)) (q (w 0x1e9418d825105f6 0xf7c5cd867104ba 0x16ec26d422d901e 0x127c4c785410ec6) (w 0xbe2128c3a900b2 0x30e42e2422d845a 0xbd460e82fb0626 0xe1431a425395c2))) (q (q (w 0x16741f783eb077a 0x228c02383a50772 0x8040fe8907126a 0xe14010837484e7) (w 0xea43b183ef08b6 0x1834139881d0482 0x9dc15985d302be 0x1b1414e829704a6)) (q (w 0x122405c86490c2a 0x1dc440687db093a 0x1fec02c81e90a0e 0x2e7403382f9047e) (w 0x1e940ba83131872 0xbd40fe82190322 0x1a32010c22d183a 0x20841fc849d0c92)))) (q (q (q (w 0x16411c86fd03d3 0x8b457087fb0042 0x7a4116402183b6 0x271c4ba41e983b6) (w 0x7f410c8191104a 0x2b8417c82f5183a 0x76c11684ed0042 0xc6c0d687a48043)) (q (w 0x840b381e91622 0x8b417c82f50dfa 0x2e7460e402183b6 0x6b60ed8ae1010e) (w 0x6b449e80790041 0x6b603e8cee8043 0x8543b541e98042 0x1e9412e88e1045a))) (q (q (w 0x1ec0d686710636 0xfe4410422d80fa 0xbcc0548b930482 0x43411a88208473) (w 0x8b4033823905f6 0x1f433881e9035a 0x43603c86fd00f6 0x2bfa0d6ca65008d)) (q (w 0x33f42c684431586 0xccc31841e984c6 0x1a5c29583f50aee 0xba4101422d8172) (w 0x28cc19a82bf0586 0x306440c42398c72 0x94e2cc84da8483 0x157c2974263881a))))) (q (q (q (q (w 0xabc0b942738966 0x11a0b9c1a50492 0x108c0234277920e 0x95e12b804684f3) (w 0x11a12dc25b008d 0x162c02342858b1a 0xae62c78046851f 0x11a15dc593008d)) (q (w 0x222c02342bd89da 0xcae2bc84f285d3 0x10ba133c57904cd 0x106402343358af2) (w 0xd4620e8046867b 0x11a1b9c5790859 0x109c02343758852 0x97e12f80468703))) (q (q (w 0x13c2130c261008d 0x284402343858af2 0xe265048046870f 0x11a1c5ca4d008d) (w 0x2134023438d93d6 0xe5e41f8046871f 0x11a1cec861008d 0x15e416d439f9556)) (q (w 0xe862bc85f885b7 0x11a1d1c9dd008d 0x2b5c02343ad94a2 0xece5908046875f) (w 0x11a1dec5790bd5 0x15e459143c1953a 0xf362bc8b72878f 0x11a1eacaff008d)))) (q (q (q (w 0x2fec02343d796f2 0xf7e525804687bb 0x11a1f1c5791855 0x15e461643e790d2) (w 0xfee51d804687eb 0x11a1ffcb19008d 0x3094023440198e6 0x102e2d780468807)) (q (w 0x11a209c57d008d 0x2cb4023441797aa 0x107663c80468833 0x11a210c5790c15) (w 0x32b40234423920a 0x10a62bc893a884f 0x11a216c44d008d 0x15e458a442f9072))) (q (q (w 0x10e667a8046886f 0x11a21dc57912d5 0x15e4218444391ba 0x111e67e80468863) (w 0x11a01fc03f008d 0xbac02341f183e2 0x9ee13d804685d7 0x23a2226c5a9008d)) (q (w 0x15e436e44518af2 0x11664f9804688ab 0x1bb2008c011008d 0x2e1c023445b8af2) (w 0x11de4b9804688cb 0x11a23ec57910e1 0x230c023447f9192 0x12162bc8aca8903)))))) (q (q (q (q (q (w 0x11a247c5791531 0x23ac02344918922 0x128e29a80468927 0x25da25bc57912a5) (w 0x1cc02344bb8af2 0x13364ce804680e7 0x472118c231008d 0x15e4160411d8af2)) (q (w 0x13462bc88d68583 0x11a0d9c5790365 0x224c02344d3938a 0x137e527804689b7) (w 0x11a276c5791049 0x10cc02344f19272 0x13ce60280468867 0x3202286c6b7008d))) (q (q (w 0x7a4023450f8af2 0x7a64138654808f 0x19e228bc8730f6d 0x1645d045258606) (w 0xb426e846c8a4f 0xf2a016c07d0252 0x88405c86210236 0x25418d802d043a)) (q (w 0x19403e8129025a 0xf5420a82f4805b 0x16425a824287ab 0x59407383168487) (w 0x3d407c802d02c6 0x3d420a815905e2 0x137647e80f9005a 0x137424288fd02ad)))) (q (q (q (w 0x562294c02d0522 0xd340ab452b91fa 0x14a429582f9006a 0x14a6016815b09ba) (w 0x432295c2b70c8d 0xbcc17d8679056e 0x11aa296c31b0152 0x239c096852d137e)) (q (w 0x14a626e85290256 0xbba296c9250e8d 0x1dac1568215028a 0x2544978c8f04ba) (w 0x14b4473812b025a 0x23ec26e802d0a52 0xc242db82e2805b 0x66a0a2c0dd096a))) (q (q (w 0x66e001807b03ba 0x6a072c0e511f1 0x5845d442e38262 0x4b4455810f02c6) (w 0x137603e807b00f2 0x11ac05385151759 0x1374056805d090e 0x4a403c807b00fa)) (q (w 0x2b609688fd024a 0x2e6c47e88f902a9 0x1456124847a89bb 0x93624f84e50499) (w 0x1dfa294c1750bc5 0x1eb2297c03900b2 0x15d2298c31900b2 0x37424645338d72))))) (q (q (q (q (w 0x14d60a088c4891b 0x150605380a50571 0x2147c405051d 0xaf4081400184e2) (w 0x36e06d82e084e3 0xa5a2a1c3010c11 0x6ea0c1c2990306 0x4c439a45478662)) (q (w 0x4cc5f045578e2a 0x4cc39f4565961a 0x2e34677456d8dfa 0x49407382b70ada) (w 0x111c2004571825a 0x140430e43b38766 0xbb4487444786be 0x3e41e3457391c2))) (q (q (w 0x15e6432832a8aeb 0x111a2bdc15b16fd 0xb14018444789fe 0x162e03581a08afb) (w 0x15ee0ed81f90af5 0xe0e07a83831615 0x23dc30283a90ce5 0x6dc2c6c0d701ea)) (q (w 0x163e15b8336836f 0xa0614081b70255 0x16642c9c40d0ebd 0x16560db850f0eb2) (w 0x56c07a836b13a9 0x1ec03e8b7f0656 0x8fc12c85948b3b 0xf6c08681b705de)))) (w 0x1ec03e88a90a4e 0x6440418213042a 0x265441689d485df 0x7b7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2373205349243847972272472651284486),(3,8412526041763293757582),(6,837732760126152755),(8,68916815462319288170643570),(10,657604719695413264),(13,1277980),(16,1058448728514576504),(18,119311441264664),(19,900829338156531849),(22,14429937839),(23,113644783112539811334512668),(24,30789479956497),(26,124258908258418),(27,515043509127709532471063355532),(28,11677450286),(31,121510666362994),(35,124257364500594),(36,128656552321165),(43,8744666513181148037259),(44,745535),(45,963872585643925562),(46,14429650968),(48,3121214),(49,32040297801453765893636102),(50,102816619552903),(52,684626315781218328),(57,824244503044833341),(59,14020070494798304485403),(64,1058472919313989746),(65,1753174),(66,34088887451696),(67,1058448728514699406),(68,164715443125922526427241380262635662278690),(69,10402357290),(70,62126433886240),(71,247615514129579596624601300998),(74,1490998),(77,1053944575440068663),(78,508965587939205137),(79,8486484154293007597631),(80,1441214006319906845),(81,129207784415402),(86,14429839393),(87,85772108693537),(88,837755302798901281),(89,544757697290793403921059741836),(90,34088887451675),(92,3383358),(98,32989308665889),(99,508965588342104106),(100,886401642303803698613202640937),(101,1035928531555958927),(103,959382729845317768),(105,86322065752184),(108,508939195633606673),(109,777497073694395528807916650523),(114,11745337483),(120,4464630029828141572125),(127,1053962721878720659),(128,4464630030376555208733),(129,129207784399023),(131,62678270173213),(134,102816082419832),(135,873792346491412614),(136,8486322008206566809616),(139,4464630041924447223868),(141,1253518),(142,8634116658627051675711),(143,414381199000584218),(144,995415926857171116),(151,1597526),(159,120409073852561),(162,114860719424477891580616733),(164,96218006110353),(165,80273610948643),(168,203417369329699),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,71031550081333810697650330),(175,14905419600110310195234),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(185,52174531574135881641439197620817240110),(187,71946493676244855658828510660783128590),(188,1532061),(189,5792975780659187466264),(193,6288274916705013683695291581448232),(194,1026923531458699403),(197,127008761110703),(203,8523413684433464967302),(204,1035923583082487942),(205,1058472368484507787),(206,127008761045127),(208,15975704552955713945614),(209,175925820325920),(211,18740527131519724716040218),(213,940931148202611768844341444664),(214,842266599142613106),(217,8523413693229625106547),(218,9731891233),(219,579412461386737185840243073086),(221,6369444173129812637842476311650351),(227,1630361895557357579),(228,247605539200129040543652315146),(229,15905554491),(230,1058442681200550027),(232,15435874367),(233,1040455773099180175),(240,837765199746654346),(241,1053937981860438154),(242,1053944578930204810),(243,1053944579064422538),(244,91280319496422626523660302),(246,247606446115881703097323814922),(247,284383374390356128959444418741978210379772631227629602),(248,68915708536074926610923634),(249,819738702582046743),(250,1026919682966642856),(252,127005338452103),(253,1058470170803470504),(255,981863889644036125),(257,940945655496914586780666634288),(259,120408268603531),(261,4169428079252425007121),(267,833262149740863630),(275,13577348635934796931113),(278,4464621020979015434273),(280,71032915325061543570718834),(283,1414163272303001626),(284,284383376665043029740690932085664414701097006211170338),(288,128658296356969),(289,58829979230234),(291,93694961032858202682998803),(293,963152109616575732607795412998),(294,4243237584543737692202),(295,282280555164959807612756787240),(296,517972787597107282),(297,544998783407767614),(298,56523849896095908864507967),(299,100617462112370),(301,102816485367922),(303,102816619585650),(304,100617327632498),(305,4464630033677036478526),(306,837769598330101906),(307,819754100241612915),(308,1040455772025577647),(309,83572548304929),(312,1058472918575865970),(313,522479685289484350),(314,129205167079563),(315,1062978720179241074),(316,120410953375858),(317,579414578187675272741955616882),(320,38884604576369704177496758808285700183),(321,981870490875019297),(322,134155586650226),(323,14429921343),(326,1286291),(327,134155586125907),(329,3947882487390025416751),(337,7158165463545855164550),(339,102814807425057),(348,134154512908402),(349,1099002567986659442),(350,129208120270962),(352,1666451723256750181),(355,102814740168816),(356,1035930730914758803),(358,11745312913),(360,810743601982406719),(361,1558330689328922698),(365,70730278001254219290083443),(366,12618117929805699014681),(368,1414163272303001642),(369,10469253145),(370,11437499272096421175318),(371,517946396431958042),(372,7158178972145177116786),(373,107214867447922),(375,4685766513606763430108361485574259),(386,1414162722278776874),(387,129205234262155),(392,68915745429563624255717533),(399,1040433231030558895),(400,1072111691360831840131811246127),(402,114860719424482289627127837),(403,6899906540167461298239),(404,10537279627),(405,15705333875),(410,981901281160478835),(414,118211795902578),(424,120410819158130),(425,102265386385424),(428,1540279456911474758),(437,1286298),(438,5387097863744825712655),(440,2028456387322249135360833805762570),(441,963886882650996851),(442,120410684416114),(444,14698152093),(445,129207784677578),(447,117661167575174),(448,118211661160562),(449,846779546028269715),(450,15436898419),(451,1017928977057505394),(452,1017933926604423282),(453,98417968562239),(454,102816619479154),(455,8671010171515966210162),(456,11806425148020893351983),(457,1026942225505468620),(458,15637995687),(459,1058473471284658290),(460,1441214007192444960),(461,3959816224),(462,101167351881842),(463,1062978720179503218),(464,1040433780785995891),(465,9003029041347177382002),(470,118761685409906),(471,8671010171515160805490),(473,68917110632761708053446770),(474,69823509818040105039192202),(476,119860459298954),(477,7969961809429587419274),(478,837770147146121331),(480,1058472919716937842),(481,1558296054712582170),(483,6899902034917157068915),(484,463901001343385614),(485,11806735945873339318304),(486,121510196109427),(487,102816619552880),(488,13872496542212252172313),(489,1053921485226065969),(490,58639839069350577686233202),(491,124257230536818),(492,1634868794323861564),(493,71031291777372784615047324),(494,124256894992498),(495,8671014676764995158130),(496,34088887386144),(497,15368888435),(498,12282282041),(499,102816686727282),(500,183623811153990),(501,183623811153934),(502,183623811121166),(503,183623408467982),(506,810742502201925747),(509,1099002566443196530),(511,8338874179505261527154),(512,1026941125993382002),(513,1017916332539568242),(516,32438814482449),(517,8338910223695174844530),(519,8670987648018593210506),(520,1058452574858985606),(521,1058472919582457970),(522,7158178969948368552070),(523,124257096319090),(524,100617461899378),(526,1058472919582482546),(527,127008761127078),(528,8486047272689130258488),(529,8670996655769482969202),(531,120410952786034),(532,64986662710820437348278387),(533,981902380739747986),(534,995410978651922546),(535,1017933924591100018),(536,8080637785668265795699),(537,124259511984242),(538,720661712487899169),(539,981902925864427635),(540,873778601320824946),(541,8486484176832459489395),(543,57493532769263259651661411501174161434),(545,968376736503914610),(547,15504023766),(548,1035927977369919527),(549,1558296054712647754),(550,120960977100914),(552,8670956120622178066547),(554,837770147146031219),(556,842273747041992818),(557,6936818044912748806259),(558,1540278906820018198),(559,12618090910408166268950),(560,1558295504352788506),(561,34088081948701),(562,1058473471284396146),(563,10537296017),(564,544998782736515128),(571,846779546565034098),(573,279253966913945622),(574,8670811987839701573747),(575,56524034345510701504708722),(576,102816619380850),(577,4464634545524142047294),(578,6899902032168378056819),(580,3539006),(582,34760011924705550338056221),(583,981904029939548275),(584,842273745229897842),(585,15369388146),(586,12416557119),(587,8560329705972183711912),(588,3440702),(589,3407934),(590,3506238),(591,3473470),(593,896319142465953906),(595,183624683593798),(603,8080637785666051260531),(605,916146359718113035512695357490),(607,8523413682232025497734),(612,100953940049993600305070094),(613,3383355),(614,1058472916428152946),(615,3959832618),(616,837770147750010995),(617,581890458266250536891381235826),(618,508965588744929342),(619,4243233078742872473638),(621,124259244089458),(622,968370138360529042),(623,8670956105778502656114),(627,194620672491619),(628,194621209362531),(629,194621209395299),(630,950359589014364275),(631,68613440138143526198296711),(632,8338910223695779127410),(633,100616455217266),(636,4464634545523806371902),(646,8671010163816297185394),(647,579422134970230590950306078835),(649,79172353777679),(650,4243030392569445408790),(651,102265051283517),(653,108203325485551235583762519),(658,34088820342816),(659,14631223359),(660,752135225852944426),(661,36574249208844740001529885),(662,968354193495605302),(663,14631157806),(664,14631256127),(665,61146921975065661993044060364001869858),(666,12215132217),(667,15638003880),(669,12483674158),(672,134150821666930),(673,517946396431851546),(674,12550496289),(675,6369444173129775730842979851952161),(676,1261721),(679,13651613032277540233298),(683,125904551608353),(689,544998783004950588),(690,6641602578040793202721),(691,32989308665882),(692,15906472108),(694,85771571626017),(696,842257246783463457),(697,8523238035801190391950),(698,842273197621600371),(700,8375664078812863381619),(701,581901641826260206933842739338),(702,544961395582771217),(705,1163291),(707,3948067152569081397310),(708,66524144861216),(709,15975704552955713945617),(710,856725236245711023421824852055),(711,11806461176817912307744),(712,508965585926094865),(713,4280162589091381624882),(718,571992982581065577735545544819),(725,3473467),(726,202317723664401),(735,517282369294109227816516188389196643663906),(740,7158129430352400441490),(742,508965587134169136),(743,14351864145614343323654),(744,62126366777376),(745,14315123789751604543522),(746,963869287847886934),(748,15089733908562725388294),(751,1441218405373222944),(752,3547451),(753,279249568330498086),(756,3318049),(758,463901001410535438),(759,14499591248083033849922),(760,3187043),(762,10884029392041627942946),(765,96722699465110240505495584),(766,6973639401789924311054),(767,32989308600346),(769,544997681010171936),(770,12765664862997775466522),(771,3547439),(772,517946946456313882),(775,4464621029226359275576),(776,3449143),(777,299615645461810701747874029590),(778,3547447),(783,80273610948675),(787,508963936658645009),(789,3547457),(790,69520097474238018390523960),(791,1441214007125409839),(792,544992735422562360),(793,1044962122311065775),(794,14942313105852063088706),(795,80273610948709),(797,1035908187906162790),(799,80273610948720),(800,188030850195478),(804,3514703),(807,129207382007947),(812,792726997066457103),(813,13208413754460270772294),(814,107212048482320),(815,34088618950688),(816,8670992143371883397274),(817,3416411),(820,3514715),(822,963850593868234838),(823,702641815480746012),(824,80273610948728),(825,1053922586415644778),(828,34088887451680),(830,463919145969762326),(831,12765664863547799822362),(832,747675611052884017),(837,3416427),(839,32342381646398030214414350),(840,96722588789153246166351904),(841,68916852234211894783967389),(842,202317723697169),(844,108211921663782136048042022),(845,12618090917005437362198),(847,116560246309013),(850,34760565381070958495154214),(851,3449203),(854,64473683330875471024555292341729280034),(857,15705358563),(865,12215238702),(869,111829881547431942942285874),(877,4243215057748501389374),(881,122408203798455938494070850),(883,3039294),(897,684627416971264024),(913,10738606219),(928,1040455771153162409),(929,2629694),(930,14315123789751940145186),(931,819735405792378934),(933,837749804301860922),(935,5387097863744825597977),(936,12765664871794137030682),(937,544997681010049041),(938,14315123807345938333762),(939,508940846511808544),(940,981864992377716826),(942,1441184320109936669),(943,522480784197009458),(947,508965587939475516),(949,102816619479187),(951,8633923006042299809964),(953,13577857559735456055400),(954,1558304301117038618),(970,15975601002600682881071),(971,856725237389530740534217719834),(972,12148154542),(981,963872585039945786),(995,1445722004530806822),(1007,886435798775263908915116384346),(1009,481939041164967978),(1010,7505070978808051422927532427984912),(1011,522479686363103292),(1044,2744382),(1045,196819561537571),(1047,1058448728716075162),(1048,3383655),(1049,7248511035),(1050,842273196279382070),(1051,3449209),(1053,3088753),(1054,931000430673260010152024014902),(1056,3383599),(1058,13872496542763753201752),(1059,120409141239947),(1061,62126366654481),(1065,3481959),(1066,102266795671609),(1067,270363),(1069,1040456873416392902),(1074,1058448728514674830),(1077,34156102367665457033764878),(1078,986403780672512147),(1079,1441214006924009504),(1082,101167352111273),(1083,32340979549718945017839630),(1085,15839617219),(1087,11476099122),(1088,199027308986435),(1090,12483674175),(1094,1187982),(1095,1396182408629731366),(1098,175925820325936),(1099,8633918497494601515146),(1101,100066027577372),(1102,1657386792460615727),(1103,11806461172968749006865),(1104,3506223),(1106,85771571142672),(1107,1062978719843836079),(1108,120409141239978),(1109,10738704531),(1110,1441184870067208224),(1111,3481935),(1113,120410617757883),(1114,1504264402646474766),(1116,3416379),(1117,68915671633577930871070874),(1119,391858252256100374),(1120,3481903),(1122,12215058489),(1123,64080595611984007657504902),(1125,842272098311438490),(1126,120409074032775),(1128,2629943),(1129,3449175),(1130,3383639),(1132,102814740168732),(1133,126458535796883),(1135,13208332681419566800943),(1136,127005875388591),(1137,3416445),(1138,96218006110347),(1139,12550668435),(1143,1360149213027319846),(1144,14698373262),(1145,1035928531287408787),(1146,873798942822842502),(1147,102814740168794),(1148,11745312907),(1149,12550791307),(1150,1761475),(1151,6899870505321786032191),(1152,129204361674891),(1153,11806735941475158581280),(1156,14698152083),(1157,3383631),(1159,1040432130981970062),(1160,8486484121853924925523),(1162,1441237646424006688),(1163,1035930179346415677),(1166,128653330300989),(1167,15503745190),(1168,13208413754460270542886),(1169,783706608773414958),(1170,968374534997622918),(1171,95667712679960),(1172,1058448728581857422),(1173,102816149790859),(1174,118761685950611),(1175,102816686727315),(1176,3481969),(1177,247615514018863101733507317766),(1179,15906513068),(1185,4169428079252894523406),(1186,279256165937053721),(1187,14497276099),(1188,102264782405689),(1189,12214730809),(1190,12483526717),(1191,1540287703315832914),(1192,102816753819802),(1195,783705504160907296),(1196,2028448957264014187361744988487686),(1197,1504261105521393678),(1198,481918149437284378),(1200,3416435),(1201,59487618127104029553023029330987278423),(1202,128649974456375),(1203,101167351095335),(1204,1666398390298755122),(1207,10201014327),(1210,120960977617083),(1212,13208332681418425950255),(1213,129207784136843),(1216,32438411829274),(1217,10738606215),(1218,50031738830877),(1219,13651108582383788974135),(1221,15772180650),(1222,990912328639144083),(1223,3481963),(1224,103915594293390),(1226,129205704024239),(1227,15369650290),(1228,14698438810),(1232,11678122033),(1233,9664077871),(1235,1657386792460615728),(1236,3449191),(1237,8634112156672665083962),(1240,101167351849095),(1241,120410617782426),(1242,14698045582),(1244,1026940026482163906),(1245,8043730777923791315082),(1246,235850210787342),(1247,1777818),(1248,12416557208),(1253,34714856862287804649764918347452339216382394007586),(1254,12416393279),(1256,1035929630799093894),(1257,1035928531555958918),(1261,2028404386284037923462673126735878),(1270,100617260679225),(1274,100065222270992),(1278,1441218408795824169),(1279,10335953038),(1280,10335953035),(1283,8670987639222433071242),(1285,12550611091),(1287,93468153200689),(1289,1062978719373934731),(1294,8486493186235368398982),(1296,1441185969377378333),(1297,120409141239986),(1300,1630365194696540234),(1304,120960977551547),(1306,11745304721),(1321,783706608773414975),(1322,1261601),(1323,3514711),(1325,1163297),(1326,10469900349),(1340,1053937981860438159),(1343,819754099772031039),(1344,534854176828936409132123234450),(1347,1310735),(1349,12281389107),(1355,101717107974310),(1357,127008761389254),(1359,10537353358),(1361,15571148995),(1362,14020070494803673833564),(1364,127008090284167),(1372,127008090284233),(1373,14698373280),(1375,1058470172011749515),(1376,127008761258150),(1388,968374534997680271),(1391,58639839069354977142194310),(1392,102816485294234),(1393,819754099772031033),(1394,648596970684858415),(1396,14430027929),(1398,1666398390298886226),(1400,1261713),(1402,1058449279075868826),(1403,12550643854),(1404,66196437098682903925309578),(1405,1630361895557619754),(1410,118761685377159),(1414,810742502202146832),(1416,103915862720668),(1421,126458267320463),(1422,126458267320454),(1427,127005942538415),(1428,8523413682784197525638),(1433,15906611372),(1436,111829918476942290041921591),(1439,11437499272096421175334),(1440,29922832695026112912244742),(1442,1058470169796755610),(1443,1657391190909968401),(1444,127008760782983),(1445,1693419988063158328),(1446,1666430276538884178),(1449,1062978719844090060),(1451,129207784546474),(1452,1504258906229702670),(1454,129207314784410),(1457,6641602578040591900730),(1459,120409074057386),(1460,11745362055),(1471,1040455773099180166),(1472,100616455323795),(1477,101716571013289),(1478,10268844167),(1480,995415378779332754),(1481,1053962723422060682),(1482,6862977020473640075402),(1485,11745312903),(1486,842269349196808334),(1487,1491007),(1494,96217066496016),(1503,1026937277300359313),(1504,1053944579802652841),(1506,13577348635934797389871),(1508,990912328639144093),(1510,8634098644228005576842),(1511,8523413685532976595112),(1512,13208337187767973240879),(1513,8043744303020015943879),(1515,6863017556719449718930),(1517,981886983817895994),(1519,5608467799828595417175),(1525,96768768655499),(1526,129207784300683),(1529,111829881506892948957519927),(1537,119860794843274),(1541,96218006134923),(1542,13208413754460270682150),(1544,7158165463547801387146),(1545,1433745),(1553,118209782366271),(1561,1026919682631073959),(1567,13872496542763753201720),(1573,129207784317098),(1574,8523422685585540047020),(1577,66195846802871445708161179),(1579,511804786775567017320404041085301027045410),(1582,409868252719071246),(1584,13872987473606244515896),(1585,810742502202212376),(1587,1053941280395296874),(1588,126451354099783),(1590,1053944574902657067),(1591,1035926881885814886),(1592,1035927977906790439),(1599,114910240563337),(1601,62870562861605474578579596),(1604,7158178974896976421002),(1606,1035946125889568951),(1607,968376736504209471),(1609,10738704523),(1619,120407261847691),(1620,8523269561548874596490),(1621,968374535937212561),(1627,100953792088679767104741423),(1628,118209849516192),(1630,8523269561548874711178),(1634,1558330690402746459),(1635,7158178974346951868550),(1640,118209782218815),(1641,68915671633582329186009230),(1643,5608467799828595679289),(1646,11677859903),(1647,102814606057617),(1652,986406528176316550),(1653,88520417738776),(1655,102814740168824),(1656,129207784128651),(1661,116010826260627),(1663,13355960682153648021546),(1666,1286286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c1ed81b715c1 0xbbc188827f16ce 0x84c04184471866 0x16740c48191042a) (w 0xa020c4c07d00f6 0x87449589290326 0x23142b88094836f 0x6dc110808507c2)) (q (w 0x6de0418b9f05f6 0xc1c1c181f902a9 0x84e0ed899510ca 0x64c10982810105) (w 0xea43fd419391f6 0x1e5c2fd8589087e 0x35c07e80e7025a 0x126c331812b0252))) (q (q (w 0x2e7c04184890c56 0x64c10e82210426 0x6ca0c9c189036e 0x6240c981910af2) (w 0x84e287812a836f 0x6dc29780fd01fe 0x1dac015815a81ff 0x6343a081b90a3a)) (q (w 0x3134095895105a2 0x114436187830072 0x6dc29780fd01fe 0x3dc07d874a81ff) (w 0x9fe25a867e836f 0x7ba140c3a111e9 0x30fc23984750562 0x1f143ad84f509f2)))) (q (q (q (w 0x126c47188370a46 0x26a4064849f1262 0xb401c40c98932 0x48456f41ef8f62) (w 0x932090c8cd05b6 0x1643f8424d8aba 0xd8c07e81208563 0x14141fd87c906ca)) (q (w 0x140c27f88a7191e 0x29fc16883190f62 0xac40b7817102d6 0x139420682508243) (w 0x18cc40185d518de 0x5ac0b888a7005a 0x1fc4281850102de 0x94627f850507f6))) (q (q (w 0x15440de85290555 0x45a158c50309fe 0xac4401876f05f6 0x201c115875f047e) (w 0x1754206880f07ea 0x13fc28283fb0fe2 0x5ac09082510072 0x6a158c17102de)) (q (w 0x32e2168c30f02f2 0xf841c8812d055a 0x2e431082d105b7 0xb4609088070456) (w 0xac216dc22b05b5 0x484128803905a2 0x141427f83a284a3 0x9144e542b186ca))))) (q (q (q (q (w 0x20dc47186210962 0x126c05c85630ebe 0x4843e2875b0932 0xac41fa8807081a) (w 0xc0c3f885d5101e 0x5c40b582510f62 0x1d0c16d424582de 0x22ac0728c1085a3)) (q (w 0xf8439a82ad025a 0x1bcc11a8409010a 0x1f2416880391826 0x1ec440383030242) (w 0x916128824501cb 0x2b8a128c22b100d 0xb460b7816b02e2 0xb4418180b50c11))) (q (q (w 0x2d609082450f36 0x5045b181791501 0x11a41e884710e2a 0xd940b7816b02e2) (w 0x20dc16782d105ae 0x484122880f0932 0x5c40b785d50562 0x7ac5a042db82d6)) (q (w 0x67c17080c10b36 0x2fcc04280df01c2 0x2cfc12482e51672 0xb6c3d883030c12) (w 0xb443f885d50562 0x18540b7817102d6 0x126435384890bc2 0x484122879b101e)))) (q (q (q (w 0x2d605a87b081bf 0x231a070c48708d5 0x2bdc5868a01086e 0x1c54153813501ce) (w 0x4b4473833501c2 0xb401c82510b12 0xd941b1835f016a 0x5bc0b8816b0f92)) (q (w 0x914407879b0242 0x43c10d40b581be 0xe403c82cd1306 0xc0c042822104a2) (w 0x4843e481790f62 0x43e09e824505a2 0x121c574802701a9 0x201a013c16b06be))) (q (q (w 0x1c5409a865f046a 0x4f408786f3004e 0x5ac16782d10242 0x9e06f824502e2) (w 0x159444f875d03dd 0x5bc0b8816b0de6 0x2882087c7350242 0x914244862b05a2)) (q (w 0x7ae01387350242 0x155c24383ad1501 0x9c087814303d6 0x122431580df016a) (w 0xb3c168812106ca 0x1e6c407817102d6 0x14943d84027848a 0x2d640782b70242)))))) (q (q (q (q (q (w 0xb401c82510b11 0x37e4078121016a 0x22a44d8804d0545 0x232c18b82d504ba) (w 0x3f40bc812b0a92 0x1f240b7816b02e2 0x37c3cd80e5004e 0x396090867881bf)) (q (w 0x39418781790e69 0xa4416880b501cb 0xd9467d8372816b 0x7ae2608bc8821f) (w 0x14141fd810f12e9 0x94423141ef89fe 0x43c0f587350242 0x14141fd80e5055a))) (q (q (w 0x37c05a879b09fe 0x1d9c4034245804e 0x91401c88a71006 0x1cd418781ef095e) (w 0x394156810f03d6 0x140c28284ff07f6 0x1e6c06f80270242 0x303440740e5816a)) (q (w 0x26a4154880702ea 0x31bc33c8499055a 0x48428084ff0c66 0x1ec418180b50f36) (w 0x5c40b780df0baa 0xf8205ac0e502d6 0x48405a803904a2 0x2d607287b10606)))) (q (q (q (w 0x12ac39a80490231 0x4b41b184af0212 0xc0c419856701ae 0x124c3d88315047e) (w 0x2d428284ff07f6 0x5c40b788030aba 0x315a024c027100e 0x120c16182bf08e6)) (q (w 0x1f143ad85b509f2 0x148c0908499106e 0x8fc43f855081bf 0xfec24980490f62) (w 0x201c40780df07c6 0x1754281850509fe 0x1260b5817102de 0x265c1ba8abb04c9))) (q (q (w 0x201a06fc1710926 0x203c06f83f50192 0x4b409080490f36 0x5bc2ea8027016a) (w 0x1ec2024c16b02e2 0x37c0ba8b3f0326 0x18cc3cd82d10a32 0x140427f80490ffe)) (q (w 0x2d4096802702de 0x12609084990c22 0x12602480ad0169 0x1ec2056c3f109c1) (w 0xb4404283031576 0x94401380b5025a 0x32609080490072 0x242406fc98311e9))))) (q (q (q (q (w 0x42652a80b481cb 0x6fc2e9824b0509 0x9b4161823f0386 0x22542b385ff002e) (w 0x3b43d888c70606 0x14141af84ff01e6 0x1d6c27a836506c6 0x35c12887c90f8a)) (q (w 0x5c0728564802f 0x5c40b587c9101e 0x2d4096802702de 0x188406480490072) (w 0x42407d81210172 0x268419c4017804e 0x1263348460804f 0x25a205ac4a11721))) (q (q (w 0x4e460540c98492 0x3b619a803e81cb 0x26e2084c01706cd 0x5c42d410f802e) (w 0x48600b838e8233 0x2efa0b5c017075d 0x5c1c9416f802e 0x7ae00b8c4c82e3)) (q (w 0x108a0f7c0170801 0x5c6694245802e 0x7c600b81f08497 0x42003c017000d) (w 0x5c0c24011802e 0x94600b8692830b 0x7d2136c0170621 0x5c61941f5802e)))) (q (q (q (w 0xa8e00b88ba850b 0xeca118c0170461 0x165c15c4017802e 0xd141a38aec8563) (w 0x14ec0e287e285a3 0x1e9c18c83470686 0xbbe181858e85b7 0xc461a28347130d)) (q (w 0x94e1a2834704a5 0xcd624f898f1451 0xce63ed82b70109 0x1baa188c6e70621) (w 0xfbc033806b111a 0xd0c1a0849f115e 0xc42191c7790646 0x196c3ed43118632))) (q (q (w 0xd1c1a084991352 0x1e9c3e987cb0632 0x15ac432888086bf 0xfbc1f4817500ce) (w 0x22bc4c7850b0a22 0xd0424c849f1352 0x1f2c19183470686 0xd7e18d835f0fa6)) (q (w 0x1f3a1b1c31b0939 0x127c4c783471452 0xd961a187d30636 0xbc411082fb0671) (w 0x8fc1b281db1252 0x19c35387a70b0a 0xd041f784990622 0xc6c1a283470686))))))) (q (q (q (q (q (q (w 0xc461b186490646 0x35c06e8a9f0e55 0xce61a2834308c2 0x190405e811b0e15) (w 0xce43e080170f7a 0xaf41b1866914ae 0xd7c18882710f4e 0xfbc03382910646)) (q (w 0xd8c32483430682 0x9c419a87ce84e3 0xc6c3e983470686 0x35c181856684e3) (w 0xd425487a7047e 0x9c43c882bd070e 0x4241d88a068623 0x6540408ac10946))) (q (q (w 0xaf4217833f0c3e 0x2afc191c2710f22 0xc4615e831106a2 0xedc3d381cb073d) (w 0x12bc25e832309be 0x72e13887910622 0x1cc3e983d91451 0xd1c1a184af0982)) (q (w 0x1ce3e782710f22 0x12ac02a845905b5 0x9c43c8807301f6 0xb6a039c1cb0f9e) (w 0x3f444b42db85ae 0x1e4416d87a704be 0x1cc0e587cf04e2 0x16ac1c687a680e7)))) (q (q (q (w 0xaf43e78a29131e 0x1cc0c887d30316 0x9c43c883470686 0x19ec3458a2880e7) (w 0xd1c1a183410cb6 0x1f2c3e787db0fa6 0x97c5b3418b80e6 0x214c2d587a703b6)) (q (w 0x1f4c0c587db0cb6 0x9c43c883470682 0x187a0c5c0730f96 0x50c4c18ca711e6) (w 0x1a5c2bb83f90dd6 0xd0432d85231062 0x1e4411587cb068e 0x62c3ed877904e2))) (q (q (w 0x1202039c7d300e6 0xd0c24d866305a6 0x1641388791068a 0x4aa0c5c0730f82) (w 0xd0c24d866305a6 0x62c3d38319068a 0x20a2039c0730f82 0x1cc03383ef0632)) (q (w 0x62c3d383430682 0x4ee09d814880e7 0x1cc3bc831d04a5 0x11e4385418b8fb6) (w 0x3f452b854906b2 0x16416887c10d56 0x1ef403983450682 0x62c18c87a7191e))))) (q (q (q (q (w 0x1f6c12982710f22 0x10ac090407380e6 0x5ac236835d0317 0x1415e8a9b02d7) (w 0xd6c1dc83c08397 0xe5c0d78bed0a6e 0x72c15e81970102 0x2d5c118816a8397)) (q (w 0x5ae005800f057a 0x14dc129c35b0781 0xe5c0d7816b00aa 0xee4503416b8102) (w 0x14dc236835b09e2 0xe5c0d782bd1536 0x5ac04081cb0322 0xee4005818a82d7))) (q (q (w 0x2d5c209810906ee 0x62e0b58349057a 0x15a40b3853707bd 0xee4001837e8397) (w 0x5ac5ab8413067a 0x9c615e818b06ba 0x8c413b846b0395 0xd740b5834916ae)) (q (w 0x62e13882bd0316 0xf741be838102c9 0xd6c09083b517a6 0x5ac1a482bd16a6) (w 0x1560c5839f00aa 0xaf402a836116a5 0x152c1b083c080ab 0x125a0e5c18b00aa)))) (q (q (q (w 0x95e15e816904ae 0x95c0fd818d04c9 0x2f5a0c6c2bd08ca 0xe5429b841f02d2) (w 0x2f3a0c6c2bd031a 0x6341ee841702d2 0xe040ab8bed03be 0xaf40908bd306fa)) (q (w 0x1542a5816b0692 0x94a0b5c1cb0316 0x5ac0c580550a96 0xdc0fe823a80ab) (w 0x2314110808482d7 0x10dc01184910122 0x3ac07980ef02c2 0x5a40b383151906))) (q (q (w 0xc7410282fb02d6 0xd5c0a3805f06b6 0x5a43cc80368123 0x8140a380910166) (w 0xde02f836106b6 0x4aa02fc3cf0f6d 0x2b84003409180ea 0x2ce0ed8087173a)) (q (w 0x2ae2075c1310eb9 0x3be47e81090462 0xdf4237827900a9 0xe0426d812081e7) (w 0xbbc3db4147857a 0x11aa0b5c7a11042 0x23f411880ef067a 0x55c0288cf081df)))))) (q (q (q (q (q (w 0x2d5c07988fd028e 0x19e2028c2bd01de 0x2e431083991296 0x162404a40ef863a) (w 0x127c460820f18e2 0x2bdc44d40f38456 0x180c2e880a10f76 0x1d5c0798067012a)) (q (w 0x173a050c0b90c42 0x1b6039806f00da 0x6f416c82f10f6d 0x9bc3a2806d0422) (w 0xa5c2c4823f012e 0x1124410894b0536 0x28440287690f42 0x127c46084990c22))) (q (q (w 0x3372036c0ef05f6 0x6da037c31900be 0x221418c812516d2 0x9f416a40978a62) (w 0x20ec2d640a1939a 0x1eec4a485230b72 0xc6402d40f38632 0x50454b82d480b7)) (q (w 0xc6c18c878f012e 0xc6418d878f0552 0x11b41b48920828f 0x11c402d86971062) (w 0x5d429180f30b5a 0x5043d987bb028e 0x1bc04b81430dd2 0x16e18d83190f1e)))) (q (q (q (w 0x64415480a111c1 0xc6c18c878f00b6 0x2f04154405b910a 0x221418d878f030e) (w 0x1eb2050c31900b6 0x103414088e110da 0x2e2c15e80830a9a 0x24041548741050e)) (q (w 0x16c0c387a90142 0xc6c18c878f110a 0x1e3c43a805a8143 0x51e18c88850636) (w 0x25c18c80f306a5 0xb2c14387ab00de 0x16c05087b3028e 0x25e18d83190f1e))) (q (q (w 0xab427984650c59 0xa1c16587ab0372 0x87403e8beb1782 0x1e3c02d81870362) (w 0x286442831b0632 0xda435488af1169 0x1ecc5bf851d0a9e 0x1e405086e901e6)) (q (w 0x1eac10e806700fa 0xb2c14381b10372 0x1bc442805b030e 0x51c18d83190f1e) (w 0x16a04bc09700b7 0x23c202dc097080a 0x14bc04bc431009e 0x1dec02d825d1952))))) (q (q (q (q (w 0x15ea050c2a5063a 0x24bc0c8811d1202 0x16c1f3805b0142 0x1e1c04e806e8143) (w 0x80439284af0aaa 0x211c1288a310dca 0x4ac297804f15b2 0x32a40b381d50852)) (q (w 0x4bc0f582a90716 0x3344611802d125e 0x16c18e80a108a6 0x59c0898b10809f) (w 0x248c0cc8a1d108e 0x10a4095809f0052 0xb449782a907ce 0xc742298cd11846))) (q (q (w 0x16a037c04f00b6 0x33c43c34097812e 0x25c3bf840d0d4a 0xc743c2806f0efa) (w 0x8fc02d80f9070a 0x5d4001804f13a6 0x14bc478805a812f 0xc7404b8a531362)) (q (w 0xf9c02d40978552 0x16c07e8212813b 0xb2404b809c813f 0x1f0a04bc04f00b6) (w 0x23fc5c986a5081a 0x5d411f825f0ce6 0xd343df87cd132a 0x322415482a50012)))) (q (q (q (w 0x24bc037804f11f6 0x2027c05b012e 0x15fc00c803d0176 0xfbc57d845d0d96) (w 0x22bc4c788d30d4e 0xea427286670cca 0x1c0c339858d081a 0xc6c18c88f70296)) (q (w 0xdbc02d80f501f2 0x19402d400180e6 0xe1420780010033 0x3f407c804f139a) (w 0xc9a000c50700b6 0x14bc02d800104be 0x602d80fd063a 0x3f401ec31d0a5d))) (q (q (w 0x15cc0e8406580b6 0x18ea037c05b00fa 0x13c143815b0366 0x1bc02d80f501f2) (w 0x1e12032c00100ca 0x56c1c68327032a 0x4032825f09e2 0x3e40278287063a)) (q (w 0x20c02d80f501fa 0x20a000c04f050e 0x11fa032c04f050e 0x16c0ec801909e6) (w 0x1d641d4868e80df 0xd34272836f1726 0x40ab86730c76 0x6243b581bd00ca)))))))) (q (q (q (q (q (q (q (w 0x64027828700ce 0x16c0ed81d9039e 0x254402d406f80de 0x1bc1258001009e) (w 0x4aa037c04f00b6 0x101445940978002 0x23541f7894f074a 0xf41e886b51216)) (q (w 0x273449382ad0f1a 0x402d8481009e 0x19418e878506de 0xf423c878c807b) (w 0x13c4e6892700ca 0xf618e809700ce 0x125407f406580de 0x1204027828700df))) (q (q (w 0x194000805b063a 0x25e17c805a80cb 0xa1c18e806f0079 0x13c000806508b2) (w 0x57404f403d80b6 0xa1c5b3899904ba 0x16c0328459009e 0x1d62037c03d0002)) (q (w 0xbe412e88fb00b2 0x64000805b00ca 0x95201ec06f007a 0x13c01e829f0032) (w 0xa8a00cc00100b6 0x25c2978a2303ee 0x401e829f0032 0x25402d831d009e)))) (q (q (q (w 0x129c4ac40018636 0x317422584610076 0x103423a84731266 0x127200cc00100e6) (w 0x4244403b8002 0x13e0398370807b 0x116a02cc14103e5 0x83202dc31303ae)) (q (w 0x401c85131342 0xaf40298b4480cb 0x19e2029c1df0826 0x2422037c0010a2e) (w 0x252c1818679025a 0x25e00082910f6e 0xc0c2cb80610b89 0x41ba82610572))) (q (q (w 0x25e04b87a080c3 0x12a425780610f6d 0x1861ba809701ee 0x1417486610069) (w 0xdd425680610026 0x2c5c9800b01ee 0x1522030c37501ee 0x404410409781ee)) (q (w 0x12a425784c10e76 0x2a407b80010f6e 0x5c44c6409d80c2 0x27407b80a91366) (w 0x1cec2958820813f 0x28600087a1095e 0xe14050805b0311 0x16e52a80b30206))))) (q (q (q (q (w 0x19e415a8ceb0249 0x3dc22d82fb004e 0x2e431087a100c2 0x2634030805b0002) (w 0x29545c9825d04b2 0x2c054809d013e 0x2bc4032405b81ee 0x6f40ed849f1182)) (q (w 0x2a40058b9300b6 0x16e000809d01ee 0x2da032c0f705e6 0x113c08a807f19be) (w 0x1405588f10516 0x251204ec9750016 0x274032409f8002 0xe204ec20501ee))) (q (q (w 0x3dc005809d15f2 0x16445f409d8002 0x1fc1e7818918d2 0x1014030800b000a) (w 0x3dc09284250fd2 0x2d9c0fb809d136a 0x4940a1800100ca 0x151a02cc05b01ee)) (q (w 0xb14410405b8666 0x25c38d805900de 0x242409e8909025a 0x18600080b880b3) (w 0x1416380e300dd 0x19605282a5055a 0x69c246805518d9 0x1be451a803913a2)))) (q (q (q (w 0x5d43f480650266 0x1fdc15282ab01c2 0x38c052873b0f6e 0x152406b80a7058e) (w 0x12d4000800500b2 0x38c39d80590fee 0x12d43fb40658a92 0x1524071873b00b2)) (q (w 0x138c2cb82ba812f 0xe446f83090b8a 0x1a6204ec001146a 0x1d5404785f10302) (w 0x1be45438b5907ee 0x13c2668813013a 0x1dd41d583a71032 0x192433488530786))) (q (q (w 0x127424f84070d8a 0x1fa4246811f0172 0x20143b4809301c2 0x29c05280d70fee) (w 0x16400282c70f6e 0x1e842a480e30e76 0x1cc0a0809700ca 0x2a2c2b3404f8002)) (q (w 0x1cec28b80dd01d6 0x405c862105ae 0x23e15a80ea80cb 0xa3402780650e35) (w 0x23a02cc0590fee 0x13c38d80b90c42 0x1643d0828d0e76 0x50c01340598002)))))) (q (q (q (q (q (w 0x18843d0805f024a 0x1c6c52e80b9013e 0x1643db80f5009e 0x13c38d81310002) (w 0x1643db81790e76 0x13e05382b0804f 0x83202cc001041d 0x419d405f8002)) (q (w 0x23e000829880cb 0xcda04bc0010535 0x414b409d8002 0x286000829c813f) (w 0x2882052c00108c5 0x423440a98002 0x2de000847a8157 0x126205cc0010905))) (q (q (w 0x424d40bb8002 0x3de000849e81e7 0x1762080c0730dc5 0x1cc31a410380e6) (w 0x45603985ee8227 0x16fa08ec0730b9d 0x1b6a08fc00100e6 0x401c41478002)) (q (w 0x52e00085de8073 0x135a0aec00109a9 0x427c41718002 0x6260008562830f) (w 0x31720c5c0010b21 0x42e6418d8002 0x6ce00083e08333 0x178a0dcc07313b5)))) (q (q (q (w 0x421041cb8002 0x756000860e83a3 0x18c20ebc0010c4d 0x41e541d98002) (w 0x7ae000865883bf 0x197a0fdc0010d21 0x1cc0bb42018002 0x836000867c82ef)) (q (w 0x1f8a107c0010fcd 0x42c342118002 0x8c600089428427 0x19e211dc00112ad) (w 0x4123424b8002 0x94600085fa848f 0x1d5a129c0010d59 0x40d542558002))) (q (q (w 0x1cc00080888357 0x95e00082928113 0x9ca12cc0010d01 0x40d3425d8002) (w 0x1cc0008238834f 0x8e6000826280e7 0x45a0f4c00103d1 0x41c841178002)) (q (w 0x8b6000822c84c7 0x932132c0010b1d 0x428a424d8002 0x9c6000876684df) (w 0x60a042c0010109 0x40b541838002 0x1b6000806c82d7 0x25a000c0010b25))))) (q (q (q (q (w 0xe4224803d0c2a 0x18431042738f42 0xa06099873a84ef 0x64a076c0ed1721) (w 0x8d44fa4193805a 0x17a143c1b3013a 0x3da145c22900d6 0xbec125429390a6)) (q (w 0xaa40d88006852f 0xc5ca8a97043a 0x1f443282a9031e 0x165c1474299831e) (w 0x8da147c845129e 0x174a14dc2e10082 0xd2408c429d823a 0xaf41ff411986aa))) (q (q (w 0xa8e1758156853f 0x1d2c0de858305cd 0x55c1a4851f042a 0x185401e42b182b6) (w 0xaee50381e6856b 0x55c1a5815b0562 0x1e4c13482ba8563 0xd2c1a4815b0562)) (q (w 0x10740f042b182ae 0xac4151826903ce 0x55c1a5834902b6 0x72e11581ca83c3) (w 0x5d401c81bd0c7e 0x56c1a482690a3e 0x6bc14241e782ae 0x65c551851f039e)))) (q (q (q (w 0x96c01a41af8692 0x3fa12dc34d035e 0x65c0b68205005a 0xd240ad825b035e) (w 0x6be0f381e102ae 0xe40bf81cb0071 0x18ec0de87470c7e 0x19341fe41cb835e)) (q (w 0x17c1df822b022a 0x11d40c683ed0516 0x51c32488c108e6 0xec07b87dd06de) (w 0x22cc29687590cda 0xa441a5834d0c6e 0x56c1a582bb0396 0x55c0d7863b0072))) (q (q (w 0x22341b6405f837a 0xe402f811580ce 0x49c176803480bf 0x19c1b68143006b) (w 0x56c1a582bb069a 0xf240ab803900be 0xd2c15d847f0e8e 0x18ec01c805f02b6)) (q (w 0x17e0de8157035e 0xb7438681410069 0x1d1c3ee866d06de 0xd340ad847f005a) (w 0x55c02f803b14ae 0x2a7a01ac1af0c76 0x22e4c2866f0116 0x19c0de80350e96))))))) (q (q (q (q (q (q (w 0x19c04540358eb2 0x33fc3e881db0e96 0x6f401a80f7131e 0x17c3ac81af0c76) (w 0x2604337403582ae 0x6f44cc80d701d2 0xd2c1a688b30e96 0xd60ab80350117)) (q (w 0xea045c08b02ad 0x19b20c6c36f137a 0x18ec1d4818d005a 0x26543398035035e) (w 0x22c3ac805f02ae 0x17fc06b836a806b 0x1d2c4c2866f0606 0x6f40458759006a))) (q (q (w 0x17e0ee8a12806b 0x3ec03d80571665 0x15e327805f076e 0xd2006c00d0f41) (w 0x14242c0405f8026 0x6be18f8b268117 0x72e144827d0571 0x17fc0df81c30371)) (q (w 0x6fe01e85e1046e 0x7860c484b50035 0x79e11f82b5013d 0x8de0ad815907b9) (w 0x11ba12dc02b15d1 0x4a213ec46d091e 0x1bf212dc12d04b6 0x148446281d9026a)))) (q (q (q (w 0x1d4014851d00ba 0x2aa4238825b14b6 0x2aec1d0407586fa 0x14096827d00ea) (w 0x39c153407586fa 0x76612d812d024a 0x1ba437b830310ed 0x17401c89a3026a)) (q (w 0x260c094806700fa 0x35c0ec825b025a 0x4b4092807500a2 0x7661e6812480eb) (w 0x1bd437e82c503a9 0x2c14238813504d6 0x6d402e80750252 0x7d203ac12d04b6))) (q (q (w 0x6c610e821f0362 0x19bc04a8543002d 0x3a467481b702b6 0x1d452a80d701f6) (w 0x182200bc12d1212 0x22ac49241b5929a 0x2ba0eac075025a 0x7d6263844101c2)) (q (w 0xfa12dc1350dd1 0x4d437e83030312 0x38212dc25b095e 0x130c12d805d01da) (w 0x43c27081f51156 0x324c3a740ed825a 0x22ac2708487004a 0x9603a812d098a))))) (q (q (q (q (w 0x46c092804b1375 0x4b40fac0af01c2 0x96c01280ec84b7 0xb3c06a402591fa) (w 0x174243811b18fe 0x540b28161026a 0x22ac47e807503aa 0x940968c93025a)) (q (w 0x9600b812d03ea 0xcc6558165059d 0x1114067841b01a2 0x4b403a816f08d6) (w 0x382019c487128e 0xcc270803f03b2 0x11aa019c12d090e 0x4b4270803f03b2))) (q (q (w 0x26fc01b82e2819f 0x17401f88fd021e 0xcc0678c130072 0x4b445582e2806f) (w 0x19c446280aa807f 0x11c401b803f1956 0x17403a812d019e 0x154c63340378066)) (q (w 0x18fc115893710d6 0x1d2c0b2816302c2 0xe4496815b006a 0x5bc52d806700f2) (w 0x13644a383f100ea 0x9400b80371806 0xde038888c802f 0x9ba00bc025002e)))) (q (q (q (w 0x16d2012c609065e 0x151400b403f8356 0x4d408d8c6280e3 0x1fc0b2816102c6) (w 0x239c01688fd002a 0x1fe03a812d002e 0xce00b813f0065 0x239c067c15b097d)) (q (w 0x2ca403a812d002e 0x24940ad85ed0c76 0x18fc01680390456 0xa9c57b80670a5a) (w 0x1d409688e70066 0x5e038807f002e 0x842019c3a90091 0xe2020c0410086))) (q (q (w 0x2e7401c4043839e 0x1c604380388093 0xe203ac19d0071 0x2f4106407f8166) (w 0x2ce1968172810f 0x3cc4b0800d0975 0xe6c05981a2801b 0x3cc45c80610c42)) (q (w 0x9fa068c5d10167 0x17a409b407780ee 0x3c620680f081db 0x60a09bc1b1164d) (w 0x40c33b413f8bea 0x86c01c410389d6 0x6440d7813682df 0x5ce16280ea826f)))))) (q (q (q (q (q (w 0x60e3dd88550155 0x208209bc1370071 0x67640687a501a2 0xbfc17e8233027d) (w 0xdec05a81208357 0xa7a05ac2bd097a 0xaf41c48351099a 0x6c61348038835f)) (q (w 0x1da20d5c1ab04c9 0x80a0e7c14d11de 0x89c1f98089065e 0x1edc2ae822b113a) (w 0x1a5c3d787bb0f6a 0x1eda0eac0610d8a 0x7663dd87b5022e 0x7d64a582b70135))) (q (q (w 0x162415b86030355 0x1ff43b0879d0492 0x184403086211026 0x259c4b441ab8176) (w 0x11ac1b484051242 0x57c080808308da 0x2154161855f0ac2 0x16d405c814b055a)) (q (w 0x188435a89a90d4e 0x18405d852308e2 0x1d243d987b7030e 0x170a05cc5990f5e) (w 0x8b20a5c4fd09f6 0x61e00b808308ea 0xfe15f85a3007d 0x7ea032c23300c9)))) (q (q (q (w 0xacc03241fb84ee 0x2ce40080b280cb 0x53c0a980c70ec9 0x4661a78118818f) (w 0x1eb2081c1530205 0x2fca0a9c7b30d36 0x19c2031c0c100c6 0xedc25b420396d2)) (q (w 0x80a106c00b01f6 0x2d2409442038336 0x3c01a898a8423 0x1cfa10dc0130012) (w 0x514378402f805e 0x22c2da41458dc2 0x22e1248599167e 0x1eec116c52317a1))) (q (q (w 0x1042119c7b70f66 0x242401c820716d2 0x2ec4d4822c84b7 0x1eec19287fa845b) (w 0x2fc060801884d3 0x1eb40a9814706de 0xec3348a570c92 0x9ae033823082a7)) (q (w 0x1ecc40b89110191 0x1ba41fc815c8193 0x2ac14a845e82bb 0x427386750202) (w 0x1eb42cc823904ba 0xec52b87b70f76 0x2ae0ee80388003 0xe2080c1db0071))))) (q (q (q (q (w 0x1f401c418f831e 0x76e10c803880fb 0x78a0eec21d0071 0x87c01c41e3840a) (w 0x6460c880388433 0xe203dc07b0071 0x85401c407980f2 0x8764c88038842b)) (q (w 0xe210fc9010071 0x814503423989de 0x9be1e3803884bb 0xe20cbc205032d) (w 0x172401c427796d2 0xa16207803884ff 0xe2144c8650071 0x2eb401c4217842e))) (q (q (w 0xa7e5f58038852b 0xe2151cc110071 0x304c01c42a7921e 0xace62980388563) (w 0x23ca15ac20514f1 0x239401c42b9840a 0xb0e47c80388577 0xe2164cbed0071)) (q (w 0x23ec01c41cd839a 0x7c60f880388597 0x9ea167c205112d 0x52401c427b840a) (w 0x32e10280ca8293 0xe2003c0070071 0x20bc01c42d195ea 0x6160c2803885a7)))) (q (q (q (w 0xe2136c26d0071 0xf3c01c42d791c2 0xb6e51a803885b3 0x8ea16ecb9b0071) (w 0x134c01c423b840a 0xb8e605803885c3 0xe2166c2cd0071 0x43401c40218042)) (q (w 0xbbe4ca8038821b 0x7a2184c2050775 0x105401c41e9840a 0x39607280388623) (w 0xe218ac4dd0071 0x66c01c431987aa 0x7e60fc80388337 0xe2016c02d0071))) (q (q (w 0x15d401c41938326 0x4ee09d80388637 0xe2102c20504e5 0xa6401c405780ae) (w 0x80e101803884e7 0xe214cc4d10071 0x3c02f4039840e 0x5c041405f8012)) (q (w 0xc7606b8750840f 0x26a4123810311bd 0x40e01e80bb0c2a 0xb7c09180670791) (w 0x3040df812381ae 0x18540bf888f012e 0xadc0428225007a 0xb7e0ba8218837f))))))))) (q (q (q (q (q (q (q (q (w 0x1ba218fc14104b5 0x8d40d183238562 0xa440b582b70b12 0x5ac30180610c42) (w 0xc9614880610c42 0x96a193c2770c7d 0x54a12dc325025a 0x18435a808b0e92)) (q (w 0x2ec353803d0c2a 0x2ec35382c10192 0xc94103801704b6 0x165c2a0408b856e) (w 0x10440138c3f024a 0x66c192812d04ee 0x1ad404582b70522 0x12cc089408b80c2))) (q (q (w 0x8bc08f815f0962 0x27f444a803f030e 0x1ff440987f30606 0x1b1404587b30ec2) (w 0x96c03086210d6a 0x22e10d82b7064a 0x25a2064c59918c1 0x32412482e508ae)) (q (w 0x185403086b503a2 0x44e05d86a7007a 0x48c0d381c30205 0x27c04b80c10466) (w 0xf430a812d02fe 0xadc08980bb1352 0xc94103808b0a72 0x1ecc3178812813f)))) (q (q (q (w 0x18431082b7013e 0xac4143408b8116 0x18431088210522 0xac437e409f8606) (w 0x38c2b64103846a 0x4b410182b1024a 0x13aa04fc291013e 0x7405089790492)) (q (w 0x91c2f8811d0182 0x1640e1820704a6 0x8ac47785d104c6 0x26a4181809f18e2) (w 0x2ec31086070c2a 0x14e41488061007a 0x205c40687710f76 0x160200ec08b1042))) (q (q (w 0x1822045c4fd09ee 0x47204fc30310ae 0x28412380c10536 0x22ac31d40a184a6) (w 0x33a071c13904ee 0x8d410041139156 0x162411a8322823b 0x44a08fc7bb0f6e)) (q (w 0x46409e827705c6 0x92c15b819c8227 0x47c089894d0522 0xde2089c01d0a72) (w 0x53409f4123827a 0x2cfc17f82fd033e 0xf430a824b0402 0x92405d86a70116))))) (q (q (q (q (w 0x54e0918000827f 0x1ebc10385070a72 0x20cec01d0226 0x4cc37482cd036e) (w 0x1ebc0ce872904ee 0x4b410385070a72 0x44a000c01d0226 0x492000c001013e)) (q (w 0x27e09c827701a6 0x2f4092827702f5 0x7fc398411385c6 0x1eec30187b68273) (w 0x1744410417b8002 0x132c310816a833b 0x5ec00082910c06 0x5ee000817b033a))) (q (q (w 0xb9c198820902ed 0x53452a80d70ace 0x1a9c05f8b3f0116 0xf405d80b70c2a) (w 0x253205bc249040e 0x141c29c808502a6 0xadc0bd8207003a 0x43db822b0f5e)) (q (w 0x17840dd889482a7 0x5de181862b0c2a 0x415b80b702a5 0xcbc062415382f6) (w 0x54c3dd8249016e 0x152000c00102f6 0xb2403a80cf0866 0x2d2409540b7857a)))) (q (q (q (w 0x193c12e8439094a 0x6bc0908375016a 0xaf405b805100aa 0x4148801d05d6) (w 0x760d588168003 0x26411782fd0539 0x804125814d0302 0xf430a8b3f05ca)) (q (w 0x2ec35382490116 0x71c030862100ca 0x35c07481b480a3 0x2d618581ec8133) (w 0x6cc157822f0391 0x28a402280b50496 0x1ed43db8065049a 0x18843d787b31356))) (q (q (w 0x4079868b00c2 0x2d642586f480cb 0x1a2c14881f500a1 0x1a9c272858501e6) (w 0x14612480010176 0x188413280db0c11 0x401e85e100c2 0x14400e40b78492)) (q (w 0x19400080b30522 0x184310829102d6 0x13241fc87e4803b 0x1f7c52d806700f2) (w 0x81c4d4803b0c92 0x405d86a7002e 0x215406440518492 0x18435a82910f76)))))) (q (q (q (q (q (w 0x26604c8a5480cb 0x1bda059c01d00ca 0x192062c8110462 0x5c148800d00a2) (w 0x36000801d0166 0x3400085d11031 0x714267401d80ca 0x81a059c24900a3)) (q (w 0x5dc181817f0142 0x2cc3b28811003a 0x3403282490116 0x181c30a85e10d4e) (w 0x36000803d0176 0x25bc180809f0e7d 0x141c09f82b7016e 0x4e44558758803b))) (q (q (w 0x14fc0314065825a 0x943028045017e 0x2fcc01d866905ce 0x1a9c103840d02a2) (w 0x9603288570176 0x76006801d023d 0x11c425780ad0331 0x7640c18aa50662)) (q (w 0x1b1409682910f76 0x43da801d00c2 0x26401240458f6e 0x1ec03c800d0a0e) (w 0x11400e8a5b00fa 0x960a781ce803b 0xabc2ae830d0a65 0x8ac437808d0c06)))) (q (q (q (w 0x141c3a487b50f6e 0x18434b8621001a 0x942006c001003a 0x2062022c8190456) (w 0x1a9c124808b01a2 0x3412480510176 0x222006c001003a 0x21545528227078a)) (q (w 0x8ac44e855d0f76 0xa443d787b50f6e 0x9403086c50d2e 0x74000803d0c0e) (w 0xa440fa889480a3 0x14400080610c42 0x1784006805100b6 0x3600e803d0c2a))) (q (q (w 0x1edc08f86030f75 0x157434a8322803b 0x18434b80010f6a 0x14f41f540518f6e) (w 0xa2c34a806b07f2 0x740ea805080b7 0xc9a00ec0010e92 0x68a028c02705c6)) (q (w 0xa44030862103ea 0x25a031c01d0002 0x180c3ee406582fa 0x4cc39c40798faa) (w 0xac41e940898dee 0x22e0308621112a 0x8bc11a80ed02bd 0x52c44a89fd007e))))) (q (q (q (q (w 0x1ad431081050606 0x1ca046c0c30d8a 0x8d437081870972 0xfc042814b087a) (w 0x2344a68271041e 0xa440fa808b0562 0x188404d801d018e 0x18436286b50d2e)) (q (w 0xa5201fc00100c6 0x225411a82591156 0x2bc089809702ea 0x7d4096803f0562) (w 0x184310801d0522 0x18c103803d0c2a 0x144140403f8002 0xac4028c12d0df2))) (q (q (w 0x1b8201fc063007e 0x4c439d407380b6 0x18bc00e408b8e36 0x23601f80610c42) (w 0x1040dc80c100c9 0x8943a285f109d2 0x133c0df895d0446 0x20841818257060a)) (q (w 0x234402881918da 0x74006829103ea 0x942f08615025a 0x18c103803d0c0e) (w 0x38a000c03f0002 0x4d438c400d81ca 0xf4c1cd401d8dee 0x1ba44a4811c804b)))) (q (q (q (w 0x10b4226403f8f6e 0x3c437f404186ea 0x2f6c0c440638e22 0x17443d04065929a) (w 0x252046c0010f1e 0x33a418a40998002 0xef40c8843b11b6 0x79410b409b8532)) (q (w 0x56204fc9c105aa 0x4dc16b807d00f6 0x144c0d0803c8143 0x2b600087a11346) (w 0x1eea059c8db0135 0x102439f40b78172 0x1a205cc1030dfa 0x253400d81b302e6))) (q (q (w 0x86c2658621063e 0x1a605b81230172 0x2e607b88530a35 0x9405c884b0df9) (w 0x20c05b8069016a 0x1a615880990166 0x80407582350dc1 0xab42a4805d007e)) (q (w 0x10ec67d80a7051a 0x26414c8b1d0562 0xfe034803d0c56 0x1eec3d98b470dd1) (w 0x87c049801480bb 0x248400f81750032 0x1bc41b7869b028e 0x22bc139839b046a))))))) (q (q (q (q (q (q (w 0x20ac01d866914ae 0x5607b88530a46 0x148c00a851b0ee5 0x5607b88531262) (w 0x10240338d050e7d 0x5437e82350462 0x3438b40158562 0x8040d982c5122e)) (q (w 0x5440b86f5046a 0x3dc49882b100ba 0x1a9c01f80830582 0x3604c80690176) (w 0x9c10682730c7d 0x77403e863e802b 0x80200cc027053e 0x6600c822107ca))) (q (q (w 0x5440c817102ea 0x264059808318d2 0x46a00ac00d1026 0x1c6c0c7815500f6) (w 0x20c0a384790032 0x208400a87f70136 0x343ea80271026 0x245c0d9400d8132)) (q (w 0x72c04f4015846a 0x323458d8245084e 0x25413c812f01c2 0x10e200cc00108a6) (w 0x86c13980570082 0x1ed4291815c803f 0x26400f82b10f76 0x36439f403f801a)))) (q (q (q (w 0x46c36f40418dfa 0xa3c2d68479052a 0x1ad452b80410a46 0x3dc030803b1262) (w 0xac4041803f0d66 0x7c359842f0246 0x6600680190132 0x48c00c80150de9)) (q (w 0x3ec16140158562 0x48c03782ad0546 0x543d087d5004e 0xb8c20840158002) (w 0x66139813d051a 0x734055807b141d 0x884156839d0546 0x644a681b30496))) (q (q (w 0x9dc47a40198436 0xfe09e828d05c6 0x512020c2b100b9 0x253401288ad046a) (w 0x1b1401e85e10c56 0xac401d866900c2 0x6407b89310082 0x264006803f002a)) (q (w 0x159c0e0824e804b 0x3744c282bf08c2 0x206445681a50752 0x20143db87f71042) (w 0x9428b873b00de 0xf43158001007e 0x26400c803b0cd2 0xb7a012c00d002a))))) (q (q (q (q (w 0xea41f7892100ce 0x1f343e187d106de 0x17c09787d50fba 0x3dc4578853004a) (w 0x3404c80150032 0x37a00ac08d001b 0x660a18909194e 0x174374858b0d41)) (q (w 0x344d180150f6e 0x23d2012c9a30736 0x1064c182b90e46 0x9400680150286) (w 0x17443ea4015801a 0x3600680150f52 0x3401f894d03f5 0x9c05040158132))) (q (q (w 0x560068099002a 0x1ba43da82350315 0x15e0468014804b 0x1524094804b1979) (w 0x17444a4405f8282 0x3412a82ad00be 0x18fa02bc01500ae 0x50c01bc983006e)) (q (w 0x5402b8027015a 0x102a006c00d0232 0x4b40204015847e 0xac4000800d012a) (w 0x1c6416288948083 0x7842b64057903a 0xc0c18f803f0272 0x1a401f80ae80d3)))) (q (q (q (w 0x10407b893100ba 0x1a6000800d012a 0x4e409981070dd1 0x1a400f803f0036) (w 0x1040068001012a 0x45c069856c803f 0x15240948067018a 0x19c2034c207025a)) (q (w 0x2bc08b828d05c6 0x1741818069003a 0x4b413b80f71262 0x984027401d801a) (w 0x1ec4a688f5041e 0x2bc04485490252 0x9dc00f801d007e 0x340008095025a))) (q (q (w 0x5d422a401d8082 0x19c02581e915ca 0x25409685490252 0x75a00fc001001a) (w 0xb1438b86df0a46 0x32dc00f8895007f 0x2304457862100ba 0x81c07b80611262)) (q (w 0x7402089a3001a 0x188444a805c803f 0x13e07b80611262 0x12c11b89b1055a) (w 0xae42a481290832 0x1760008095025a 0x13c457803f196d 0x81c00f805d01ee)))))) (q (q (q (q (q (w 0x7402089a3001a 0x119c19488f4803b 0x18c156805e803f 0x4c4134826300ca) (w 0x238c310801b129a 0x3cc03086691172 0x7c10380550076 0xac400c812d1306)) (q (w 0x40068095003a 0xab44a68084807f 0x7144c2404180be 0x2c414180570036) (w 0x184310822b0082 0xac40968983003e 0x25400e8019007e 0x15a00cc001001a))) (q (q (w 0x21431082ad0642 0x28200fc061007a 0xfe09681911702 0x20404283030049) (w 0xab41d081950056 0x4a402f804b15ca 0xfc4d1812d0a92 0x340008095003a)) (q (w 0x324c47a40418032 0x4b41d080af051a 0x340008095003a 0x152027c0410032) (w 0xc0c00f40578246 0x13c0578057004a 0x6401f89a30082 0x40068095003a)))) (q (q (q (w 0x9c09680368033 0xab444a401d801a 0xa403082a90c42 0x494094804b0c7e) (w 0x4b400e80511346 0x3404a80270f6e 0x1f3200cc0190002 0xef4286855b178a)) (q (w 0x1643e8817510f6 0xf449888c10f2a 0x4a4115806701ee 0x1ea400b812d05b6) (w 0x6400480130faa 0x760068001012a 0xc0c31082630361 0x2f7c66b80610c5a))) (q (q (w 0x1f541a4834f003a 0x1f740048013001e 0x25400c87a9040e 0x1f3200ec00d0002) (w 0x19c57282310362 0x81c096865d0252 0x3c1a48009069e 0x404a87d5003a)) (q (w 0x6a000c019001a 0x93440b400d814a 0x9044b28b4a8033 0x18435a879f103a) (w 0x6600c8820803b 0xbe413784ed1725 0x200fc00115c2 0xba400040258202))))) (q (q (q (q (w 0xde07e8000804f 0x201fc0f90001 0x39c000404185da 0x13e07a80008097) (w 0x2028c2f10001 0xbdc000405785ea 0x17e179800080bb 0x2031c2f90001)) (q (w 0x10c000406584be 0x1a618980008087 0x2037c8e70001 0xe1c000408191ee) (w 0x24e5058000811b 0x204cc38d0001 0x8e4000409b906a 0x2860d68000813f))) (q (q (w 0x2053c26f0001 0xa1400040ab8ed6 0x2c61448000815b 0x2024c0490001) (w 0xacc00040b38806 0x2de1658000816b 0x205cccef0001 0x5e400040bf91b2)) (q (w 0x30e0f880008183 0x2062c2c70001 0x9ec00040c7859e 0x34622c80008193) (w 0x2069c45b0001 0x9d400040d985a2 0x376169800081b7 0x206fc1850001)))) (q (q (q (w 0x9b400040e19576 0x39616c800081c7 0x2073c4770001 0x11f4000407180e2) (w 0x3ae183800081d3 0x2076c8b30001 0x121400040f18902 0x3d6248800081e7)) (q (w 0x207cc2e10001 0x110c00040fb89e2 0x86010800081fb 0x2023c0470001) (w 0x434000410195c2 0x41617780008207 0x2083cb670001 0xc64000410d8622))) (q (q (w 0xb601680008227 0x208cc1930001 0x3fc000411d8636 0x47e663800081ff) (w 0x2090c8f10001 0x14c000407f80fe 0x61f3800080a7 0x48e08b82650f41)) (q (w 0x1fda097c97b0159 0x29c05641358fbe 0x1fa053c385025e 0x3e60cd80f900fa) (w 0x35c05f82430101 0x1f403d811e826f 0x47a03dc07f01ba 0x2d3402f407f816e)))))))) (q (q (q (q (q (q (w 0x7400c812305f6 0x2ec35380610c42 0xd442544019880a 0x6a400340b7897a) (w 0x404024816f0432 0xe1462580b4800f 0x1e7c08b87a08093 0xc3c12540b58f4a)) (q (w 0x12405180d88203 0x62024c025070a 0x47400f8b93037a 0x19ca00cc0370092) (w 0x2a4017401f92c6 0x4940a0813d0a6a 0x19a44298135063a 0xec07b86210d6a))) (q (q (w 0x64053801d00c2 0x18fa00cc02d0106 0x1f414a863b0462 0xe4093890900ce) (w 0x1d4c36f401d806e 0xe60f980bd0e3e 0x1ad404181f3107a 0x40400d404980c2)) (q (w 0x20c00e813d0a6a 0x79c028401d805a 0x1c4012823d043a 0x46c46280b102ea) (w 0x56c13f807d0562 0x25407c80ad009e 0x7400c80250336 0x18ec135863e804b)))) (q (q (q (w 0x9dc15d8127052a 0x1e82038c1410126 0xbec04e40a3907a 0x28c047823f00be) (w 0x1ad403888c50092 0xf4030862b0c2a 0x126166802d0106 0x58c0b281610021)) (q (w 0xb40a082770023 0x18ea038c04f007e 0x21e3818bdf010e 0x20c01c8015011d) (w 0x2314051803d0c2a 0x1c415880610d6a 0x1acc00e8019005a 0x56024804f004a))) (q (q (w 0x9dc0ad401994aa 0x1034019401d815a 0x9dc04086730076 0x35c016808300e2) (w 0xdc01f804f003a 0x7600a812d0032 0x13c04a8277010d 0x6400a812d007e)) (q (w 0x560168083003a 0x8f200cc037025d 0x55200ec0e300d2 0x8540554025831e) (w 0x5416e810d0256 0x5416e807f00c6 0x9402082aa8067 0x54019803f009e))))) (q (q (q (q (w 0x2e400f866c8073 0x86200fc04f007e 0x3dc429801f00fa 0x39401683850032) (w 0x13c01280390132 0x5600a8033007e 0x663d082651041 0xbec08182650169)) (q (w 0x992003c057000e 0x30418b401f8f8e 0x10c08c82dd0226 0x7402b4025802a) (w 0x7a00ec1670276 0x7f411f81db02ea 0x34c06e809505f6 0x9401680ff0042))) (q (q (w 0x1884003401f802a 0x1e012801f00c2 0xaec0b18093015d 0x74003812d0292) (w 0x940fc802d01fe 0x37c0674007802a 0x940fc80070142 0xa1c00c4007802a)) (q (w 0xb34030862114aa 0x5b408c80c305f6 0x1e00a800702d2 0x5402181f902c5) (w 0x77a00cc04f007e 0x88413b812d0236 0x188403a807d013e 0x13c06781f900c2)))) (q (q (q (w 0x1e00a8007007e 0xa9c03d832b03a5 0xb407f80430032 0x26400a80070322) (w 0x1e00a80070322 0x2b94095401580da 0x17a00ec0070033 0x78a00fc1070bfa)) (q (w 0x31c079826702da 0x26c30180c48043 0x78c02b40258172 0x8402680f28067) (w 0x3a457880188043 0x55c0314039800e 0x8ea021c11f0083 0x1c02180eb05f6))) (q (q (w 0x2c00c404395e2 0x1c01c8af10086 0xc4452824a8073 0xf431589148063) (w 0x3412021c007118a 0x1c01c80430042 0x1bc0a180188043 0x2bc400e40198016)) (q (w 0x172005c0210016 0x55c0aa89ed052e 0x1c3a005c00b023e 0x763f686ef0afa) (w 0x268c05280c10035 0xb1437e40219402 0xc405282290dbe 0xbe03086b5005e)))))) (q (q (q (q (q (w 0x6400380210015 0x2314018400b800e 0x2440038125027a 0x2d7408740198016) (w 0x4ac003830904fa 0x84017801c8043 0x30404880050006 0x1c005812b0056)) (q (w 0x27045888032800b 0x30400182a90556 0x64002812b0052 0xe2a480070016) (w 0xa002c05b1295 0xc5c028400394aa 0x5640b1815702ca 0xc027804b007e))) (q (q (w 0x6652e80ee8017 0x760a189830015 0xfc05f81310e05 0x268c0064021809e) (w 0x1c00e804b015e 0x4dc339400d8006 0x226a00ec04f007e 0x18ac0188903061e)) (q (w 0x1dc00d402b807a 0xbe103856d0272 0x18401586690d8a 0x122c34f402b9142) (w 0xce06a80cd0542 0xcc156802f0061 0x228403086690d8a 0x46c01180290056)))) (q (q (q (w 0x12c003800b171a 0x340a08003006e 0x80400289f48007 0x228432489a3008a) (w 0x1a5c01e86070c56 0x2cc000400580c2 0x2952000c003057a 0xdc078400b8096)) (q (w 0xdc0f7400d8006 0x444035801e8047 0x1c0478097047e 0x82c36f401f806e) (w 0xae0f980bd0e2e 0x2b0406780290241 0x42415e8053008e 0xc01b80b716ba))) (q (q (w 0x77c468801e8053 0x1c46289a30056 0x7c0a180e0803f 0xa400180230106) (w 0x1c02a806c803f 0x38200fc01f0006 0xdbc3094023825a 0x81c09880bd0e6e)) (q (w 0x185404b8c710182 0x81c05e803d040a 0x8b438b4029800e 0x2314014871f0e36) (w 0x8c02a8007040e 0x7e04a8003003e 0xdc5788a550009 0x492011c007003e))))) (q (q (q (w 0x2bc2014c91d198a 0x95400280190096 0x66462801f000e 0xa2005c00b0115) (w 0x304141801b0216 0x1884334800b04c6 0x6409680610076 0x23140118007003e)) (q (w 0x13c5e683d68017 0x3f40638099054a 0x660018065000e 0x210402c82550a25) (w 0x24540a186211346 0x32c0ba82ad0252 0x404c80c1054a 0x6e001800700ca))) (w 0x31c17d8a010475 0x1c001806501ce 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,129208120000695),(1,1589363),(2,1053942378026885152),(3,1589294),(5,13020610712),(6,14698430647),(8,65894353249239439030403186),(10,126456857804832),(11,1761313),(12,128657290444983),(13,129205636882464),(14,15704744070),(15,1053948977714774048),(16,85222352797729),(18,819740353325555744),(19,873796743262683250),(22,1761326),(26,94018043199622),(27,1794203),(29,428),(30,432),(31,1269899),(32,7158138426005172338822),(37,1286299),(39,1269907),(41,129208119550066),(44,1360113478899384334),(50,12282388594),(55,1310867),(57,7464753769369712763672197088010268),(60,107206075080736),(66,4026990640),(68,1053928084376207393),(70,124258908299378),(73,1253523),(74,1490998),(76,12282282098),(93,420),(96,157),(100,70729318477786623937232943),(104,100616723710066),(109,15772041355),(115,103366375194738),(118,14698561738),(120,12282183794),(122,100614911615090),(123,424),(125,1017933376915955826),(130,15772180526),(136,8486322008206566809616),(138,657601420891381775),(141,1253518),(173,124804368777350),(198,56630687907854),(203,8523413684433464639535),(245,96768431890447),(259,704545),(261,4169428079252425007121),(264,127008760922247),(265,481941791085092944),(269,1925315),(329,359),(344,1187886),(346,1053936882281472047),(348,1035928530347778095),(350,129208120270962),(358,10335952942),(438,5387097863744825712655),(520,1058452574858985606),(538,720661712487899169),(540,873778601320824946),(662,968354193495605302),(694,85771571626017),(758,463901001410535438),(770,12765664862997775466522),(771,3547439),(799,80273610948720),(804,3514703),(814,107212048482320),(820,3514715),(1111,3481935),(1120,3481903),(1146,873798942822842502),(1167,15503745190),(1176,3481969),(1197,1504261105521393678),(1233,9664077871),(1235,1657386792460615728),(1236,3449191),(1279,10335953038),(1280,10335953035),(1326,10469900349),(1347,1310735),(1452,1504258906229702670),(1478,10268844167),(1510,8634098644228005576842),(1512,13208337187767973240879),(1542,13208413754460270682150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576113 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xfc0278bcd0131 0x6400680fb003e 0x6600580030036 0x3ec0ad80f50251) (w 0x36c000800d0572 0x60018065000e 0x39c09381f70569 0x36001800701a2)) (q (w 0x3402584350041 0x6409680170002 0x84420840018016 0xc02982bd00de) (w 0x7450080c88017 0x40018007171a 0xfc01b8010801b 0x9c02040118006))) (q (q (w 0x40a0800a8033 0x280200ac0150017 0x1c5c68439004a 0x1400080930006) (w 0x1bd2002c015000e 0x5637c8111181a 0x4cc39d820b0e6d 0xc3c039401b840e)) (q (w 0x22415b808514ba 0x24c445788c10ada 0x344d180c101ee 0x1c00280950016) (w 0x4450080188017 0x40498003171a 0xa4c00a400d802e 0x254103856d0036)))) (q (q (q (w 0x34003800b0182 0x3d408d4005800a 0x3c401f804f11ea 0x60008003000a) (w 0x240004003869e 0x1e1a68000800b 0x2004c3490001 0x4c000400b801e)) (q (w 0x3e1a58000801b 0x2c002800d0069 0x4e10d80008023 0x240028291032d) (w 0x5d448f40098006 0xf4115860700b2 0x3400280010c7e 0x35c4ff40158016))) (q (q (w 0x23401d86690c0a 0x2429687930f7e 0xea400a806706da 0x3b43e180130fa2) (w 0x1400080070006 0x26007800b001a 0x269a00ac01d0599 0xfe44ad81eb0442)) (q (w 0x192449882b10cba 0x1f44004803b01ee 0x18fc07687c30026 0x3c00280110002) (w 0x26006800b000e 0x4e000820700f1 0x2a1c5ac856f0bd9 0x2f44105865d0286))))) (q (q (w 0xec324863f0026 0x243e680bb1352 0x4002800b001a 0xea42ac87d08027) (w 0x3c07687c3031a 0x1c00080030022 0x4c29687bf022a 0x1400580090f9a)) (q (w 0x1972001c001001a 0x1efc10983f9002a 0xc082802d0fa2 0x243e680ed0f86) (w 0x3400080050c7e 0x3800f0016 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  intro h32 h39 h55 h59 h61 h62 h75 h79 h95 h96 h112 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4143,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R u112 Z2055 112),Z3539⟩,⟨Z353,(R u82 Z1322 82),(R u112 Z2250 112),Z3791⟩,⟨Z664,(R u32 Z1503 32),(R u98 (R u82 Z2583 82) 98),Z3920⟩,⟨Z937,(R Z1795 u103 103),(R (R Z2934 u59 59) u61 61),Z4026⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4163 u120 120) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2100,Z3614⟩,⟨(R u65 Z440 65),(R (R Z1388 u75 75) u95 95),Z2307,Z3832⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u63 Z1568 63),Z2647,Z3941⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),(R u62 Z2977 62),(R Z4046 u120 120)⟩⟩,⟨⟨(R u1 Z211 1),Z1236,(R u98 Z2148 98),Z3680⟩,⟨Z532,(R u32 Z1411 32),(R u112 Z2359 112),Z3866⟩,⟨(R u112 (R u79 Z810 79) 112),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3981⟩,⟨Z1032,(R u34 Z1910 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4083⟩⟩,⟨⟨Z289,Z1277,(R Z2195 u59 59),Z3733⟩,⟨Z638,(R Z1469 u61 61),(R u112 (R Z2483 u111 111) 112),Z3896⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),(R u62 Z2768 62),Z4005⟩,⟨Z1070,(R u39 Z1960 39),Z3339,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4147,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1141,Z2067,Z3553⟩,⟨Z400,(R u82 Z1329 82),Z2258,Z3801⟩,⟨Z675,(R u62 Z1510 62),Z2598,Z3924⟩,⟨Z950,(R u34 Z1802 34),Z2958,(R Z4030 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1190 32),Z2109,Z3618⟩,⟨(R u65 Z452 65),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3839⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u32 Z1611 32),Z2655,Z3945⟩,⟨(R u82 Z997 82),(R u39 Z1866 39),(R (R Z3017 u124 124) u126 126),Z4052⟩⟩,⟨⟨(R u65 Z227 65),Z1248,(R u98 Z2157 98),Z3686⟩,⟨Z606,Z1423,(R u63 Z2394 63),Z3875⟩,⟨(R u112 Z821 112),(R u98 (R u65 Z1689 65) 98),Z2732,Z3985⟩,⟨Z1044,(R u34 Z1922 34),(R (R u62 Z3203 62) u64 64),Z4090⟩⟩,⟨⟨(R u39 Z307 39),Z1286,(R (R Z2218 u75 75) u111 111),Z3739⟩,⟨(R u79 Z648 79),Z1478,Z2512,Z3902⟩,⟨(R u82 Z907 82),Z1746,(R (R Z2805 u120 120) u126 126),(R Z4009 u120 120)⟩,⟨Z1076,(R (R u39 Z1979 39) u55 55),Z3473,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1155 u55 55),Z2083,Z3575⟩,⟨Z405,Z1341,Z2277,Z3809⟩,⟨Z704,Z1532,(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨Z961,(R u98 Z1826 98),(R Z2962 u123 123),Z4036⟩⟩,⟨⟨Z172,(R u32 Z1199 32),Z2117,Z3633⟩,⟨Z492,Z1398,(R u62 Z2335 62),Z3849⟩,⟨(R u32 Z789 32),(R u32 Z1620 32),Z2671,Z3951⟩,⟨(R u82 Z1007 82),Z1886,Z3091,Z4058⟩⟩,⟨⟨(R u65 Z237 65),Z1260,(R u98 Z2163 98),Z3703⟩,⟨(R Z614 u75 75),(R (R Z1443 u96 96) u124 124),(R u128 (R u112 Z2473 112) 128),Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),Z3992⟩,⟨Z1052,(R u98 Z1938 98),Z3318,Z4094⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1297 18),Z2223,Z3763⟩,⟨Z653,(R (R Z1495 u95 95) u125 125),Z2538,Z3908⟩,⟨(R u82 Z914 82),(R u39 Z1764 39),(R (R Z2880 u55 55) u64 64),(R Z4013 u124 124)⟩,⟨(R u18 Z1089 18),Z2011,Z3495,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4158 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1177 u95 95) u119 119),Z2093,Z3591⟩,⟨(R u1 Z421 1),(R Z1364 u59 59),(R Z2297 u61 61),Z3827⟩,⟨Z721,(R u63 (R u32 Z1557 32) 63),(R (R Z2642 u119 119) u123 123),Z3935⟩,⟨Z966,(R u98 Z1836 98),(R u62 Z2966 62),Z4042⟩⟩,⟨⟨Z194,Z1214,(R u34 Z2128 34),Z3641⟩,⟨Z515,Z1403,(R u62 Z2349 62),Z3860⟩,⟨(R u79 Z804 79),(R (R u32 Z1630 32) u64 64),Z2700,Z3956⟩,⟨(R u82 Z1011 82),(R Z1900 u103 103),(R (R Z3096 u59 59) u64 64),Z4062⟩⟩,⟨⟨Z249,Z1267,Z2179,Z3719⟩,⟨Z625,Z1452,(R u128 (R u112 Z2478 112) 128),Z3884⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1732 98),(R (R Z2752 u119 119) u125 125),Z3998⟩,⟨Z1063,(R u98 Z1948 98),Z3327,Z4098⟩⟩,⟨⟨(R u79 Z334 79),(R u18 Z1306 18),Z2233,Z3784⟩,⟨(R u79 Z658 79),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),(R Z3914 u120 120)⟩,⟨Z924,Z1781,Z2912,Z4020⟩,⟨(R u82 Z1108 82),(R u39 Z2021 39),Z3521,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4144,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),(R (R Z2060 u103 103) u120 120),Z3540⟩,⟨Z362,(R u82 Z1323 82),Z2253,Z3792⟩,⟨Z669,(R u62 (R u32 Z1504 32) 62),(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨Z940,Z1799,(R (R Z2935 u59 59) u61 61),Z4027⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4165 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1184 32),Z2102,Z3615⟩,⟨(R u65 Z441 65),(R (R Z1389 u95 95) u123 123),Z2309,Z3833⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u63 Z1571 63),Z2652,Z3942⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),(R u62 Z2978 62),Z4047⟩⟩,⟨⟨(R u1 Z212 1),Z1239,(R u98 Z2151 98),Z3682⟩,⟨Z565,(R u32 Z1412 32),(R u112 Z2368 112),Z3868⟩,⟨(R u112 (R u79 Z812 79) 112),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3982⟩,⟨Z1037,(R u34 Z1911 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4084⟩⟩,⟨⟨(R Z294 u66 66),Z1280,(R Z2196 u59 59),Z3735⟩,⟨(R u79 Z645 79),(R Z1470 u61 61),Z2488,Z3899⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),Z2776,Z4006⟩,⟨Z1072,(R u39 Z1963 39),Z3341,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1151 u55 55),Z2070,Z3559⟩,⟨Z401,(R u82 Z1331 82),(R u112 Z2262 112),Z3803⟩,⟨Z687,(R u62 (R u32 Z1513 32) 62),(R (R Z2615 u55 55) u59 59),Z3926⟩,⟨Z951,(R u34 Z1810 34),(R (R Z2959 u123 123) u125 125),Z4031⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1191 32),Z2112,Z3619⟩,⟨(R Z455 u75 75),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3840⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u32 Z1614 32),Z2664,Z3947⟩,⟨(R u82 Z998 82),(R u39 Z1867 39),Z3085,Z4054⟩⟩,⟨⟨(R u65 Z231 65),Z1254,(R u98 Z2158 98),Z3688⟩,⟨Z611,Z1428,(R u63 (R u39 Z2396 39) 63),Z3876⟩,⟨Z830,(R u98 (R u65 Z1692 65) 98),Z2736,Z3986⟩,⟨Z1046,(R u98 Z1932 98),(R u63 Z3246 63),Z4091⟩⟩,⟨⟨(R u39 Z310 39),Z1288,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3741⟩,⟨Z650,Z1479,Z2513,Z3904⟩,⟨(R u82 Z909 82),(R u39 Z1751 39),Z2871,(R Z4010 u120 120)⟩,⟨(R u18 Z1077 18),(R (R u39 Z1982 39) u55 55),Z3488,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4154 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1161,Z2086,Z3577⟩,⟨Z406,Z1343,Z2281,Z3816⟩,⟨Z713,Z1534,Z2630,Z3932⟩,⟨Z962,(R u98 Z1827 98),(R Z2963 u125 125),Z4037⟩⟩,⟨⟨Z184,(R u32 Z1200 32),(R u34 Z2119 34),Z3635⟩,⟨(R Z509 u66 66),(R u32 Z1399 32),(R u62 Z2337 62),Z3854⟩,⟨(R u32 Z791 32),(R u32 Z1623 32),Z2673,Z3953⟩,⟨(R u82 Z1008 82),Z1887,(R (R Z3092 u59 59) u64 64),Z4059⟩⟩,⟨⟨(R u65 Z238 65),Z1262,Z2170,Z3706⟩,⟨(R Z615 u75 75),(R (R Z1445 u96 96) u124 124),(R u128 (R u112 Z2475 112) 128),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),Z3995⟩,⟨Z1053,(R u98 Z1942 98),Z3323,(R Z4095 u120 120)⟩⟩,⟨⟨Z329,(R u18 Z1299 18),Z2226,Z3765⟩,⟨Z654,(R (R Z1496 u95 95) u125 125),Z2539,Z3911⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1765 39),(R (R Z2881 u55 55) u64 64),(R Z4014 u124 124)⟩,⟨(R u18 Z1094 18),(R u39 Z2014 39),Z3496,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4159,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1179 u95 95) u119 119),Z2094,Z3594⟩,⟨(R u1 Z424 1),(R Z1366 u59 59),(R Z2299 u61 61),Z3828⟩,⟨Z722,(R u63 (R u32 Z1560 32) 63),(R Z2644 u123 123),(R Z3936 u120 120)⟩,⟨Z967,(R u98 Z1837 98),Z2969,Z4043⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1230 u96 96) u120 120),(R u34 Z2131 34),Z3642⟩,⟨Z516,Z1404,(R Z2351 u48 48),Z3861⟩,⟨(R u79 Z805 79),(R (R u32 Z1631 32) u64 64),Z2707,(R Z3957 u120 120)⟩,⟨(R u82 Z1012 82),(R Z1901 u103 103),(R u62 Z3194 62),(R Z4063 u124 124)⟩⟩,⟨⟨Z261,Z1268,Z2185,Z3721⟩,⟨Z627,Z1453,(R u112 Z2479 112),Z3885⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),Z2753,Z4002⟩,⟨Z1064,(R u98 Z1950 98),Z3328,(R Z4099 u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z1311,Z2239,Z3786⟩,⟨(R u79 Z659 79),Z1500,(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨Z926,Z1782,Z2921,Z4021⟩,⟨(R u82 Z1109 82),Z2027,Z3525,(R Z4131 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4145 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2064,Z3542⟩,⟨Z382,(R u82 Z1325 82),(R u112 Z2254 112),Z3799⟩,⟨Z671,(R u62 Z1507 62),(R u98 (R u82 Z2587 82) 98),Z3922⟩,⟨Z941,(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z4028⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1187 32),Z2103,Z3616⟩,⟨(R u65 Z449 65),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2320,Z3835⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R u32 Z1607 32),Z2653,Z3943⟩,⟨(R u18 Z981 18),Z1852,(R u62 Z2984 62),(R Z4048 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z1242,(R u98 Z2152 98),Z3683⟩,⟨Z569,(R u32 Z1413 32),(R u112 Z2370 112),Z3873⟩,⟨(R u112 Z816 112),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3983⟩,⟨Z1038,(R u34 Z1916 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4088⟩⟩,⟨⟨(R Z298 u66 66),Z1282,Z2198,Z3737⟩,⟨(R u79 Z646 79),(R Z1471 u61 61),Z2499,Z3900⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z2789,Z4007⟩,⟨Z1074,(R u39 Z1967 39),Z3456,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4149 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1153 u55 55),Z2076,Z3564⟩,⟨Z403,(R u82 Z1332 82),(R u112 Z2267 112),Z3806⟩,⟨Z694,(R u62 (R u32 Z1515 32) 62),(R (R Z2616 u55 55) u59 59),Z3927⟩,⟨Z952,(R u34 Z1811 34),(R (R Z2960 u123 123) u125 125),(R Z4032 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1192,Z2114,Z3620⟩,⟨Z460,Z1394,(R (R Z2328 u111 111) u125 125),Z3841⟩,⟨Z777,(R u32 Z1617 32),Z2665,Z3948⟩,⟨(R u82 Z999 82),(R u39 Z1868 39),Z3086,Z4055⟩⟩,⟨⟨(R u65 Z232 65),Z1256,(R u98 Z2160 98),Z3690⟩,⟨(R Z612 u75 75),(R Z1441 u96 96),(R u63 (R u39 Z2399 39) 63),Z3877⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1694 65) 98),Z2745,Z3990⟩,⟨Z1048,(R u98 Z1936 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4092⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1290 18),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3745⟩,⟨Z651,Z1490,Z2525,Z3905⟩,⟨(R u82 Z910 82),(R u39 Z1752 39),Z2872,Z4011⟩,⟨(R u18 Z1081 18),(R (R u39 Z1983 39) u55 55),Z3491,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4155,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1167,Z2088,Z3579⟩,⟨(R u1 Z415 1),Z1344,Z2287,Z3823⟩,⟨Z716,(R (R Z1548 u96 96) u126 126),Z2636,Z3933⟩,⟨Z963,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1202 32),(R u34 Z2122 34),Z3637⟩,⟨(R Z510 u66 66),(R u32 Z1400 32),(R u62 Z2339 62),Z3858⟩,⟨(R u32 Z794 32),(R (R u32 Z1628 32) u64 64),(R Z2696 u120 120),Z3954⟩,⟨(R u82 Z1009 82),Z1888,(R (R Z3093 u59 59) u64 64),Z4060⟩⟩,⟨⟨(R u65 Z239 65),Z1264,Z2172,Z3716⟩,⟨(R Z616 u75 75),(R (R Z1446 u96 96) u124 124),(R u112 Z2476 112),Z3882⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1730 98),(R (R Z2750 u119 119) u125 125),Z3996⟩,⟨Z1057,(R u98 Z1943 98),Z3324,(R Z4096 u120 120)⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1302 18),Z2231,Z3773⟩,⟨(R u79 Z656 79),(R (R Z1497 u95 95) u125 125),Z2541,Z3912⟩,⟨Z917,Z1770,(R (R Z2883 u55 55) u64 64),Z4017⟩,⟨(R u82 Z1103 82),(R u39 Z2017 39),Z3498,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4160 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1180 u95 95) u119 119),Z2096,Z3596⟩,⟨(R u1 Z426 1),(R Z1367 u59 59),(R Z2300 u61 61),Z3829⟩,⟨Z723,(R u63 (R u32 Z1562 32) 63),(R (R Z2645 u119 119) u123 123),Z3937⟩,⟨Z970,(R u98 Z1838 98),(R u62 Z2971 62),Z4044⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1234 u96 96) u120 120),(R u34 Z2134 34),Z3649⟩,⟨Z522,(R u32 Z1406 32),(R u112 Z2356 112),Z3862⟩,⟨(R u112 (R u79 Z807 79) 112),(R (R u32 Z1632 32) u64 64),Z2710,Z3958⟩,⟨Z1023,Z1905,(R u62 Z3195 62),Z4081⟩⟩,⟨⟨Z277,Z1273,(R Z2191 u59 59),Z3722⟩,⟨Z628,Z1455,(R u128 (R u112 Z2480 112) 128),Z3886⟩,⟨(R u18 Z894 18),(R u98 Z1736 98),(R u62 Z2755 62),Z4003⟩,⟨Z1065,Z1955,Z3333,(R Z4100 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1316 82),Z2243,Z3787⟩,⟨(R u79 Z660 79),(R u32 Z1501 32),(R u34 (R u18 Z2561 18) 34),(R Z3916 u124 124)⟩,⟨Z934,Z1792,Z2922,Z4023⟩,⟨(R u82 Z1113 82),(R Z2037 u48 48),Z3536,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4146 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1130,Z2065,Z3543⟩,⟨Z386,(R u82 Z1328 82),(R u112 Z2256 112),Z3800⟩,⟨Z674,(R u62 Z1509 62),Z2594,Z3923⟩,⟨Z948,(R u34 Z1801 34),Z2948,Z4029⟩⟩,⟨⟨(R u65 Z118 65),Z1189,Z2106,Z3617⟩,⟨(R u65 Z450 65),(R (R Z1391 u75 75) u123 123),(R (R Z2323 u111 111) u125 125),Z3837⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u32 Z1608 32),Z2654,Z3944⟩,⟨(R u18 Z985 18),(R u39 Z1854 39),Z2989,Z4051⟩⟩,⟨⟨(R u65 Z226 65),Z1247,(R u98 Z2154 98),Z3684⟩,⟨Z572,Z1414,(R Z2380 u126 126),Z3874⟩,⟨(R u112 Z818 112),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3984⟩,⟨Z1043,(R u34 Z1917 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4089⟩⟩,⟨⟨Z300,Z1285,(R (R Z2217 u111 111) u123 123),Z3738⟩,⟨(R u79 Z647 79),(R Z1473 u61 61),Z2511,Z3901⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2801 u120 120) u126 126),Z4008⟩,⟨Z1075,(R u39 Z1973 39),Z3458,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4150 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1154 u55 55),Z2077,Z3572⟩,⟨Z404,(R u82 Z1334 82),Z2276,Z3808⟩,⟨Z695,(R u62 (R u32 Z1516 32) 62),(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨Z960,(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R Z139 u75 75),(R u32 Z1197 32),Z2115,Z3632⟩,⟨Z471,(R u32 Z1395 32),Z2329,Z3848⟩,⟨Z788,(R u32 Z1618 32),Z2670,Z3950⟩,⟨(R u82 Z1000 82),Z1877,Z3087,Z4057⟩⟩,⟨⟨(R u65 Z233 65),Z1259,(R u98 Z2161 98),Z3697⟩,⟨(R Z613 u75 75),(R (R Z1442 u96 96) u124 124),(R u112 Z2472 112),Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1695 65) 98),(R (R Z2747 u119 119) u125 125),Z3991⟩,⟨Z1051,(R u98 Z1937 98),Z3317,Z4093⟩⟩,⟨⟨(R u39 Z319 39),(R u18 Z1293 18),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3756⟩,⟨Z652,(R Z1494 u95 95),Z2537,Z3907⟩,⟨(R u82 Z912 82),(R u39 Z1763 39),Z2878,Z4012⟩,⟨(R u18 Z1087 18),(R (R u39 Z1984 39) u55 55),Z3493,Z4125⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4156 u124 124),Z88,Z88⟩,(R Z1176 u95 95),Z2091,Z3589⟩,⟨(R u1 Z420 1),(R Z1363 u59 59),Z2294,Z3826⟩,⟨Z719,(R (R Z1552 u96 96) u126 126),(R (R Z2641 u119 119) u123 123),Z3934⟩,⟨Z964,(R u98 Z1829 98),Z2965,Z4040⟩⟩,⟨⟨(R Z191 u66 66),Z1211,(R u34 Z2125 34),Z3639⟩,⟨(R Z511 u66 66),(R u32 Z1401 32),(R u62 Z2348 62),Z3859⟩,⟨(R (R Z799 u15 15) u48 48),(R (R u32 Z1629 32) u64 64),(R (R Z2699 u120 120) u124 124),Z3955⟩,⟨(R u82 Z1010 82),Z1898,(R (R Z3094 u59 59) u64 64),(R Z4061 u120 120)⟩⟩,⟨⟨Z244,Z1265,Z2174,Z3718⟩,⟨Z618,Z1447,(R u128 (R u112 Z2477 112) 128),Z3883⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1731 98),(R Z2751 u125 125),Z3997⟩,⟨Z1058,(R u98 Z1944 98),Z3325,Z4097⟩⟩,⟨⟨Z332,(R u18 Z1303 18),Z2232,Z3774⟩,⟨(R u79 Z657 79),(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨Z922,Z1780,(R (R Z2884 u55 55) u64 64),Z4018⟩,⟨(R u82 Z1107 82),(R u39 Z2018 39),Z3517,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4162 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1181 u95 95) u119 119),Z2097,Z3613⟩,⟨(R u65 Z437 65),Z1369,(R Z2302 u61 61),Z3830⟩,⟨(R u79 Z752 79),(R u63 Z1566 63),(R (R Z2646 u119 119) u123 123),(R Z3938 u124 124)⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),(R u62 Z2972 62),Z4045⟩⟩,⟨⟨(R u1 Z207 1),Z1235,(R u98 Z2145 98),Z3668⟩,⟨Z528,(R u32 Z1407 32),(R u112 Z2357 112),Z3864⟩,⟨(R u79 Z808 79),Z1659,Z2719,(R Z3959 u124 124)⟩,⟨Z1025,(R u34 Z1906 34),(R u62 Z3196 62),Z4082⟩⟩,⟨⟨Z288,Z1274,(R Z2193 u59 59),Z3732⟩,⟨Z637,Z1464,(R u128 (R u112 Z2481 112) 128),Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),(R u62 Z2767 62),Z4004⟩,⟨Z1069,(R u39 Z1959 39),Z3335,Z4114⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1319 82),(R Z2245 u48 48),Z3789⟩,⟨Z663,(R u32 Z1502 32),(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨Z935,(R Z1794 u103 103),(R (R Z2933 u59 59) u61 61),Z4024⟩,⟨(R u82 Z1115 82),(R u112 Z2052 112),Z3538,Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
