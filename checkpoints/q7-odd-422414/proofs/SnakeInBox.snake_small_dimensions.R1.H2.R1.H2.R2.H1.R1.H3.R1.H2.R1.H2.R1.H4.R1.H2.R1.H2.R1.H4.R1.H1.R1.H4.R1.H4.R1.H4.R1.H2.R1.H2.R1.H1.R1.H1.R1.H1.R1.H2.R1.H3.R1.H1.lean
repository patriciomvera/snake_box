import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2202714 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7315365933) (lf 136354006204616) (lf 3178813)) (node (lf 5301723147) (lf 31339772796951) (lf 66527500755017) (lf 3441009)) (node (lf 84122774184073) (lf 56630687883271) (lf 1990771) (lf 119857237147676)) (node (lf 10805780625) (lf 13893157006) (lf 139104060407996) (lf 15435874362))) (node (node (lf 10134560903) (lf 1360113478899384334) (lf 120960977617050) (lf 3244363)) (node (lf 720655664502898824) (lf 16711622825) (lf 1080992019110232232) (lf 3375485)) (node (lf 32437539397651) (lf 15638143177) (lf 68727329415221) (lf 13825761358)) (node (lf 1482925) (lf 63228026216531) (lf 3449251) (lf 131955220676686))) (node (node (lf 1138699) (lf 1466419) (lf 121510733389981) (lf 3440987)) (node (lf 12013723795) (lf 68723570860061) (lf 62129722712141) (lf 9664151568)) (node (lf 85837127663781805736280084) (lf 113813212455051) (lf 1135043461982863572) (lf 16912449571)) (node (lf 3288670247) (lf 5973385237) (lf 3227941) (lf 133055537627226))) (node (node (lf 13624500363) (lf 3825639475) (lf 893029) (lf 3457383)) (node (lf 30238247673875) (lf 103366442483872) (lf 132507057627309) (lf 10201022488)) (node (lf 2214780943) (lf 893005) (lf 136905573990584) (lf 548918)) (node (lf 1400875) (lf 47834326425623) (lf 3309875) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 15906218155) (lf 1117012018828214424) (lf 3547567)) (node (lf 43433863536647) (lf 1396146674501730326) (lf 108807456308923179341512744) (lf 3424627)) (node (lf 101715094446217) (lf 113812943986823) (lf 1666395641519685682) (lf 131951865233436)) (node (lf 811043) (lf 925775) (lf 1056893) (lf 16643981370))) (node (node (lf 11208351879) (lf 62125695688749) (lf 1810525) (lf 3162451)) (node (lf 792721505079361672) (lf 33539064487963) (lf 58830516477995) (lf 3383707)) (node (lf 6107127827) (lf 1663051) (lf 112434676543674628493180980) (lf 14631067738)) (node (lf 56628003282983) (lf 102158438020455122562727954) (lf 3383707) (lf 14630469718))) (node (node (lf 5033287691) (lf 63225475784723) (lf 1135028616360984732) (lf 3375457)) (node (lf 14161436819) (lf 12684992669) (lf 68727060930605) (lf 119856431841296)) (node (lf 103914386186381) (lf 129207314800843) (lf 1135043461982617780) (lf 548910)) (node (lf 7046832169) (lf 16443416787) (lf 3162407) (lf 15704342629))) (node (node (lf 112710479093899) (lf 7852204085) (lf 1612345848116297798) (lf 3309929)) (node (lf 47832447000599) (lf 811075) (lf 1135039063399170220) (lf 126454038577176)) (node (lf 157232310435854) (lf 13758980237) (lf 68727329366109) (lf 827446)) (node (lf 32438747488267) (lf 1540278906820018198) (lf 3506487) (lf 138555109113976)))) (node (node (node (lf 1105927) (lf 15906349229) (lf 1558296054712647706) (lf 3260741)) (node (lf 79174434898054) (lf 66524279136297) (lf 132506789404873) (lf 3309941)) (node (lf 7969714099905612644488) (lf 1646665) (lf 134156727763122) (lf 376867)) (node (lf 368681) (lf 925769) (lf 3162371) (lf 14630469699))) (node (node (lf 13356032135) (lf 11879686289) (lf 6241869853) (lf 3359063)) (node (lf 3422773267) (lf 1414163272303001626) (lf 1630361895557480490) (lf 3506559)) (node (lf 50031738707987) (lf 58829979639883) (lf 136905641320629) (lf 15704342563)) (node (lf 56628003266567) (lf 133605361344659) (lf 3359007) (lf 16107044950))) (node (node (lf 9597722763) (lf 63225878437907) (lf 729121) (lf 3514795)) (node (lf 99516339626131) (lf 139100905906333) (lf 139104396091627) (lf 131951059927056)) (node (lf 121508719730829) (lf 981897982156300426) (lf 13872528070710125199416) (lf 827438)) (node (lf 11342766217) (lf 14564368533) (lf 3408175) (lf 131956831289446))) (node (node (lf 918828891648401546) (lf 12148170901) (lf 15571148998) (lf 3457387)) (node (lf 3691175943) (lf 1745097) (lf 62129722695729) (lf 136349643374616)) (node (lf 2214830097) (lf 1695823) (lf 14020102025498287898684) (lf 16241279030)) (node (lf 90068884532266470469812234) (lf 8120901719) (lf 3277113) (lf 90068884532266470469812234)))) (node (node (node (lf 2617434119) (lf 26941189349391) (lf 121510733439131) (lf 3211591)) (node (lf 97316511015053) (lf 12416622745) (lf 136905372803273) (lf 3424633)) (node (lf 7969822190145161560200) (lf 860233) (lf 68727597867123) (lf 475171)) (node (lf 1384611) (lf 50033618231379) (lf 3260675) (lf 119860592590926))) (node (node (lf 110511187435657) (lf 16174686377) (lf 105181121517887267174711324) (lf 3490135)) (node (lf 10403094675) (lf 33539064504349) (lf 129758144315562) (lf 9663963152)) (node (lf 85772310036618) (lf 99739700883462732043010058) (lf 139104933028053) (lf 16241279011)) (node (lf 88859811120682653817520134) (lf 5973385299) (lf 3490079) (lf 14630559834))) (node (node (lf 11476787339) (lf 98968060313746) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 954862087250813074) (lf 1548449) (lf 139104127639725) (lf 85772107743256)) (node (lf 8117414157133615939724) (lf 630859) (lf 136905641238713) (lf 16241279022)) (node (lf 15637815465) (lf 9003002018649834406036) (lf 3178801) (lf 131957099724906))) (node (node (lf 25839664226315) (lf 16443220149) (lf 15503769766) (lf 3244397)) (node (lf 84023517546404981246148614) (lf 47834058006599) (lf 132506990739632) (lf 10469425180)) (node (lf 2214830105) (lf 113813078204559) (lf 139104127525053) (lf 13825065018)) (node (lf 4094009387) (lf 5973286937) (lf 3440955) (lf 4094009387))))) (node (node (node (node (lf 1138823) (lf 11879686315) (lf 119311240331416) (lf 3277117)) (node (lf 43433863536651) (lf 30239992635415) (lf 66527500754985) (lf 3482023)) (node (lf 101715094462613) (lf 98530627489893313900199942) (lf 64329148555347) (lf 10469810204)) (node (lf 319523) (lf 113813011087502) (lf 3129472) (lf 15704342586))) (node (node (lf 11208302727) (lf 1360112928808026126) (lf 120960977551514) (lf 3342667)) (node (lf 792713258540826760) (lf 16711622809) (lf 1117020816129196200) (lf 3391869)) (node (lf 32437539397643) (lf 14564270217) (lf 68727597867093) (lf 704547)) (node (lf 98967590600866) (lf 50033618214931) (lf 3482023) (lf 133054732320846))) (node (node (lf 1006739467) (lf 32439284441139) (lf 139103053766813) (lf 3490139)) (node (lf 14161207443) (lf 11658900734476825231388) (lf 62129722712109) (lf 9664225296)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 1135043461982863540) (lf 16912769148)) (node (lf 3825541159) (lf 7852499029) (lf 3260709) (lf 136354072559706))) (node (node (lf 7453250302387237781643) (lf 4094074931) (lf 958565) (lf 3539303)) (node (lf 1677910023) (lf 581699) (lf 139104127393965) (lf 113259898847256)) (node (lf 1812127759) (lf 630797) (lf 136904768684216) (lf 13825065014)) (node (lf 32438747504683) (lf 1540279456911474758) (lf 3408183) (lf 138554572243056)))) (node (node (node (lf 1335435) (lf 12685025453) (lf 1794139) (lf 3178821)) (node (lf 5301985295) (lf 1396146124410372118) (lf 108807751456828358694338600) (lf 3506547)) (node (lf 119309428007061) (lf 127007486173319) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 1368227) (lf 647185) (lf 8658034801) (lf 16912449594))) (node (node (lf 13355835527) (lf 62125695688745) (lf 6241869909) (lf 3277139)) (node (lf 1812127763) (lf 33539064422427) (lf 1630362445917470794) (lf 3408255)) (node (lf 3959644171) (lf 50033081294923) (lf 112434676557187076642734132) (lf 1335397)) (node (lf 56628540153895) (lf 133605361361107) (lf 3211543) (lf 827478))) (node (node (lf 2885902347) (lf 32439284424723) (lf 761945) (lf 3408225)) (node (lf 1220629) (lf 16980091053) (lf 68726792233005) (lf 9664503824)) (node (lf 121506572230797) (lf 120410416439435) (lf 2039929) (lf 13825065006)) (node (lf 7046897705) (lf 14295916693) (lf 3211559) (lf 16241279077))) (node (node (lf 95118293082253) (lf 7852236853) (lf 1612345848116297766) (lf 3342697)) (node (lf 3691175955) (lf 630857) (lf 1974385) (lf 128653061865496)) (node (lf 157231907782670) (lf 15906611405) (lf 14020102025498824900700) (lf 15435874358)) (node (lf 58827831894059) (lf 1777753) (lf 3522871) (lf 58827831894059)))) (node (node (node (lf 1543626759) (lf 15906218125) (lf 1558296054712582170) (lf 3293509)) (node (lf 113259295359110) (lf 66524279136281) (lf 132506789404841) (lf 3342709)) (node (lf 7969822190145161576596) (lf 598087) (lf 134156727763122) (lf 1335342)) (node (lf 434217) (lf 598033) (lf 3187075) (lf 15704342595))) (node (node (lf 84122371432583) (lf 16174686381) (lf 8389369941) (lf 3408215)) (node (lf 5570256915) (lf 1414163272302936090) (lf 15839617226) (lf 3539327)) (node (lf 50031738707979) (lf 50033081278475) (lf 139104664576213) (lf 15704809578)) (node (lf 56628540137479) (lf 119860996235410) (lf 3408159) (lf 16241279062))) (node (node (lf 10403029131) (lf 92484965266054652776169490) (lf 1585337443753328672) (lf 3539297)) (node (lf 99516339658901) (lf 1135011022027194524) (lf 132507057873101) (lf 133050571571216)) (node (lf 6936696433977169445004) (lf 1053955576194228362) (lf 13872528070710125068344) (lf 15435874350)) (node (lf 15637749927) (lf 16443482325) (lf 3440943) (lf 133056342933606))) (node (node (lf 918828892453707914) (lf 16443154611) (lf 15571148966) (lf 3506539)) (node (lf 5838659591) (lf 1745101) (lf 13577380161132188991536) (lf 138548666662936)) (node (lf 270365) (lf 5302214727) (lf 139104664527069) (lf 16643981366)) (node (lf 94569476931722) (lf 5973401625) (lf 3309881) (lf 94569476931722)))) (node (node (node (lf 4764917767) (lf 25841409253391) (lf 120410684874907) (lf 3293511)) (node (lf 97316511015049) (lf 16711622837) (lf 136905372803241) (lf 3449251)) (node (lf 1269787) (lf 14564270279) (lf 66528306159701) (lf 1335354)) (node (lf 1482915) (lf 63227757764691) (lf 3293443) (lf 13825253454))) (node (node (lf 110512261177481) (lf 132503030800529) (lf 139103053766869) (lf 3539287)) (node (lf 12013707411) (lf 68723570860085) (lf 15772237994) (lf 10939924496)) (node (lf 119857170497674) (lf 99740291179273090748661770) (lf 139104933028021) (lf 16241680498)) (node (lf 127004935774343) (lf 6241820755) (lf 3522847) (lf 126458467762266))) (node (node (lf 13624270987) (lf 133052988022946) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 954862087519248530) (lf 1515697) (lf 130307900154029) (lf 10939990040)) (node (lf 8117414157133615890572) (lf 6241755211) (lf 136905641107641) (lf 16643981358)) (node (lf 15637881001) (lf 48934106587207) (lf 3211569) (lf 136355146301546))) (node (node (lf 3154255887) (lf 16443154581) (lf 1908841) (lf 3342701)) (node (lf 10134634630) (lf 56630687899719) (lf 16175169712) (lf 10469457948)) (node (lf 88521223381137) (lf 13893189830) (lf 139104597410012) (lf 704570)) (node (lf 7315234859) (lf 8120901657) (lf 3473723) (lf 7315234859))))) (node (node (node (node (lf 1204359) (lf 12684992683) (lf 136354006204568) (lf 3309885)) (node (lf 3154239495) (lf 1396146674501828646) (lf 66528037642313) (lf 3359091)) (node (lf 101715094462601) (lf 98531217785703672605851654) (lf 1666395641519816786) (lf 126454307012636)) (node (lf 352291) (lf 647245) (lf 8658067577) (lf 16107044922))) (node (node (lf 13355786375) (lf 1450033) (lf 990912328639266970) (lf 3457359)) (node (lf 792721505079378060) (lf 136901614182553) (lf 1117024664621220008) (lf 3416479)) (node (lf 50031738724379) (lf 15638012041) (lf 68727597867061) (lf 1335382)) (node (lf 1368103) (lf 63227757748243) (lf 3514795) (lf 136353267253326))) (node (node (lf 1812062219) (lf 63225610018867) (lf 139103053717661) (lf 3244381)) (node (lf 12013756563) (lf 12685058205) (lf 68726792478765) (lf 113259361976336)) (node (lf 86322065875085) (lf 120410282221707) (lf 1117027414004367540) (lf 442414)) (node (lf 7046766631) (lf 14564368595) (lf 3309861) (lf 138553095848026))) (node (node (lf 86321394720907) (lf 7852171315) (lf 1892455) (lf 3178857)) (node (lf 3691192343) (lf 614467) (lf 1080994218401956012) (lf 10201251864)) (node (lf 157232310468630) (lf 14832738507) (lf 1121530463204868280) (lf 704566)) (node (lf 58827026571307) (lf 1540279456911474710) (lf 3424567) (lf 136355683172466)))) (node (node (node (lf 1335443) (lf 11879686285) (lf 51133398278171) (lf 3195205)) (node (lf 113809185431691) (lf 1515577) (lf 108807751488355205353373736) (lf 3539315)) (node (lf 119309428007049) (lf 113263121064070) (lf 16376553682) (lf 136349911810076)) (node (lf 1400995) (lf 925773) (lf 1056889) (lf 13825065027))) (node (node (lf 11208417415) (lf 62125695688721) (lf 6241869901) (lf 3293523)) (node (lf 3422740499) (lf 32439015923739) (lf 1630362445917470762) (lf 3441023)) (node (lf 6107127819) (lf 58829174317131) (lf 139104933028083) (lf 15435874339)) (node (lf 30239724199943) (lf 120410819158163) (lf 3391773) (lf 15435874390))) (node (node (lf 5033385995) (lf 63225878470707) (lf 6241853473) (lf 3440993)) (node (lf 86321931657363) (lf 16980091037) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 103914654638221) (lf 129206509461643) (lf 66528306077753) (lf 704558)) (node (lf 11879653543) (lf 14832836821) (lf 3309863) (lf 16912449637))) (node (node (lf 112710479126669) (lf 12416622771) (lf 1612345848116068390) (lf 3391851)) (node (lf 5838659603) (lf 11953940565911115726914) (lf 70926084186217) (lf 131951596797976)) (node (lf 1318945) (lf 15906480269) (lf 14020102025498824900668) (lf 15704342582)) (node (lf 58827026554891) (lf 5973401685) (lf 3178809) (lf 58827026554891)))) (node (node (node (lf 2617368583) (lf 8707709976289488486540) (lf 1558295504352788506) (lf 3342661)) (node (lf 1187857) (lf 11511025036863824265240) (lf 136904835915977) (lf 3252619)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 16309174450) (lf 442403)) (node (lf 434221) (lf 925713) (lf 3195139) (lf 16241279043))) (node (node (lf 110511187370119) (lf 132503030833297) (lf 8389369933) (lf 3424599)) (node (lf 5570453523) (lf 1414162721943142426) (lf 15839617194) (lf 83572547584016)) (node (lf 120407060603027) (lf 58829174300683) (lf 139104664576181) (lf 16107044899)) (node (lf 88858040197222780681601030) (lf 133055135768722) (lf 3440927) (lf 16643981398))) (node (node (lf 13624254603) (lf 92487031301390908245950482) (lf 63229100089443) (lf 3162467)) (node (lf 117108525703317) (lf 1548473) (lf 132507057873069) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 1053962173263995018) (lf 13872528070709319761976) (lf 15704342574)) (node (lf 12416589993) (lf 14832803989) (lf 3457327) (lf 136354877866086))) (node (node (lf 1171471) (lf 12685090997) (lf 127558852591782) (lf 3539307)) (node (lf 5838921751) (lf 14228750536) (lf 132507057856689) (lf 10940022812)) (node (lf 270361) (lf 5302181903) (lf 139104664527037) (lf 16912449590)) (node (lf 1417261) (lf 8120901717) (lf 3359035) (lf 1417261)))) (node (node (node (lf 4765048839) (lf 1360113478899417126) (lf 120960977617098) (lf 3342663)) (node (lf 97316510998665) (lf 136901614280857) (lf 132506789159081) (lf 3187075)) (node (lf 3959660571) (lf 15638012103) (lf 66528306159669) (lf 1335363)) (node (lf 1417385) (lf 63228026200147) (lf 3326211) (lf 126457662455886))) (node (node (lf 900812294115631238) (lf 16174686353) (lf 121510733455517) (lf 3359067)) (node (lf 14161191059) (lf 33539064438813) (lf 1941613) (lf 9664053264)) (node (lf 1286173) (lf 120410416455883) (lf 136905641074869) (lf 16643981347)) (node (lf 92370185240710) (lf 7852433491) (lf 3178789) (lf 128657491050586))) (node (node (lf 11476885643) (lf 133052920774802) (lf 827491) (lf 3408231)) (node (lf 1237015) (lf 1515681) (lf 139104396091597) (lf 10200924184)) (node (lf 2214813719) (lf 7315497035) (lf 136905574121688) (lf 16912449582)) (node (lf 15637749897) (lf 48934106587159) (lf 3244337) (lf 138554169589866))) (node (node (lf 43433863553039) (lf 9002857885867424759956) (lf 66528037642343) (lf 3285391)) (node (lf 1253401) (lf 56630687948871) (lf 16175136944) (lf 113260167282716)) (node (lf 10805813401) (lf 113813011087502) (lf 139104597409980) (lf 14630469690)) (node (lf 4094042157) (lf 136903762026649) (lf 3506491) (lf 4094042157))))) (node (node (node (node (lf 1335431) (lf 11611234445) (lf 136354006106264) (lf 3350935)) (node (lf 5301723143) (lf 1396146674501828630) (lf 66528037642281) (lf 3391859)) (node (lf 119307280507017) (lf 127007486189767) (lf 1666395641519816754) (lf 128653330300956)) (node (lf 417827) (lf 647241) (lf 8658067569) (lf 16241279034))) (node (node (lf 10134610055) (lf 26941189365777) (lf 120410617757850) (lf 3490127)) (node (lf 792721505079378056) (lf 33539064487979) (lf 1925227) (lf 3359103)) (node (lf 3959644179) (lf 1044953874296258696) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 30239724216359) (lf 102157552558725185994768402) (lf 3547567) (lf 138552290541646))) (node (node (lf 2885804043) (lf 63225878454323) (lf 139103053652125) (lf 3318163)) (node (lf 14161240211) (lf 16980091061) (lf 68727060930637) (lf 9664380944)) (node (lf 103914386186389) (lf 129206375243915) (lf 1135041812513849524) (lf 475182)) (node (lf 3825606697) (lf 14832804051) (lf 3326245) (lf 15435874405))) (node (node (lf 112709673787531) (lf 4094107701) (lf 57731273482279) (lf 3211625)) (node (lf 5838675991) (lf 680003) (lf 1135037413930401964) (lf 119856968712216)) (node (lf 157232310468622) (lf 15906480331) (lf 2072701) (lf 14630469686)) (node (lf 58827831877675) (lf 1540279456911376406) (lf 3473719) (lf 138554706460786)))) (node (node (node (lf 89070240874630) (lf 15906250925) (lf 1558296054712647754) (lf 3227973)) (node (lf 113809185431687) (lf 66524279136309) (lf 136905372803303) (lf 3277173)) (node (lf 6789122479188201341064) (lf 126457260597382) (lf 16376553650) (lf 138548935098396)) (node (lf 1466531) (lf 630801) (lf 1056881) (lf 704579))) (node (node (lf 13355901063) (lf 11216124826914660876304) (lf 8389369947) (lf 3342675)) (node (lf 5570224147) (lf 1414163272303001642) (lf 1630362445917274154) (lf 3473791)) (node (lf 6107389979) (lf 58829979623499) (lf 136905641320661) (lf 15436374118)) (node (lf 56628540203047) (lf 133604958691475) (lf 3490077) (lf 15704342614))) (node (node (lf 5033517067) (lf 63225610002451) (lf 761889) (lf 3490145)) (node (lf 117108257235091) (lf 139100905971869) (lf 110016824881924623227781164) (lf 128652524994576)) (node (lf 103914386137229) (lf 129207314768011) (lf 13872528070710125199448) (lf 14630469678)) (node (lf 12416524455) (lf 16443449557) (lf 3309867) (lf 128658296356966))) (node (node (lf 112711552966797) (lf 12685058227) (lf 1612345298024710182) (lf 3441003)) (node (lf 47832446984211) (lf 1679561) (lf 7584194665) (lf 133051108442136)) (node (lf 2214830105) (lf 1062970472097464460) (lf 14020102025498824769596) (lf 16107044918)) (node (lf 58827831861259) (lf 5973401673) (lf 3211577) (lf 58827831861259)))) (node (node (node (lf 4764852231) (lf 26941189349415) (lf 121510733439179) (lf 3162439)) (node (lf 79724190736521) (lf 11511308765289616048152) (lf 136904835915945) (lf 3375481)) (node (lf 7969822190145161576584) (lf 729161) (lf 2007157) (lf 1335350)) (node (lf 10773348927599370633250) (lf 1728595) (lf 3227907) (lf 13825130574))) (node (node (lf 92919001391241) (lf 11879653521) (lf 8389369885) (lf 3473751)) (node (lf 10134659219) (lf 1548349) (lf 129758144315562) (lf 85771570872336)) (node (lf 120407060603019) (lf 58829979607051) (lf 134706483601589) (lf 16107462768)) (node (lf 88859811084653856798556166) (lf 1744981) (lf 3473695) (lf 16912449622))) (node (node (lf 10403045515) (lf 92487031319405306755432466) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 117110136348821) (lf 1548465) (lf 139104127639757) (lf 138548129792016)) (node (lf 8117414157133615939732) (lf 1679437) (lf 136905641238745) (lf 16107044910)) (node (lf 11879653513) (lf 16443416725) (lf 3522863) (lf 138553901154406))) (node (node (lf 1140973579) (lf 16443187381) (lf 127558852591782) (lf 3178861)) (node (lf 47832446984199) (lf 1630279) (lf 16175169768) (lf 10469359644)) (node (lf 270353) (lf 1504245711217672206) (lf 139104664395965) (lf 548922)) (node (lf 3288703019) (lf 5973385241) (lf 3391803) (lf 3288703019)))) (node (node (node (lf 9597689991) (lf 1360113478899417102) (lf 990912328639266970) (lf 3162443)) (node (lf 6493974569610265067656) (lf 12416524441) (lf 136904835670185) (lf 3219847)) (node (lf 6107144219) (lf 13490512009) (lf 68727329415253) (lf 13825064995)) (node (lf 1482921) (lf 63227623530515) (lf 3350935) (lf 128656685744206))) (node (node (lf 900812294652502150) (lf 1080961228892078224) (lf 139103053766861) (lf 3391835)) (node (lf 10403111059) (lf 68723570860077) (lf 68727060930667) (lf 9664118800)) (node (lf 33537319477275) (lf 129206509478091) (lf 139104664330421) (lf 16644333688)) (node (lf 126455045701766) (lf 7852466261) (lf 3195173) (lf 131956025983066))) (node (node (lf 13624369291) (lf 1482805) (lf 860261) (lf 3424615)) (node (lf 1677910035) (lf 1450145) (lf 139104396091565) (lf 10200989720)) (node (lf 2214813711) (lf 761933) (lf 136905574121656) (lf 475190)) (node (lf 8560118009301034123400) (lf 48934106488855) (lf 3162419) (lf 133057014022256))) (node (node (lf 3154239499) (lf 31339772796967) (lf 62129454243881) (lf 3375473)) (node (lf 48932092911641) (lf 47834057990151) (lf 132506990739632) (lf 10469687324)) (node (lf 10805813393) (lf 13893189774) (lf 139104597278908) (lf 827450)) (node (lf 7315267629) (lf 136903761928345) (lf 3522875) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87a266c4610999 0x1aa432d47eb80f6 0x16c635485b08cb7 0x197c3f6c69b0ba5) (w 0x1fc602c837e8fdf 0x1a623f9c12f02c9 0x1a6c34047f58d36 0x11f42a746818d32)) (q (w 0x1eec09787808fef 0x1fee2d886488ff3 0x1ff62d486a70b05 0x1924353c6a90d4d) (w 0x196c34b47ff8b06 0x11f43fb84690cb7 0x17d635485f49003 0x65c30986470b89))) (q (q (w 0x168c330480385da 0x1a5a402c46f0cc3 0x201e2c186a78d4e 0xd2420e48098fee) (w 0x203617b837a9017 0xdfa407c05706fd 0x169c2dd4811867e 0x20560d7821c9027)) (q (w 0x160a40bc0290701 0x169c35948198d62 0x16da2ddc5bb0b06 0xe0240dc5d50d06) (w 0xbdc1f1481d85ee 0x208603a881c903f 0x87a411c12f02cd 0x1a742ef482583d6)))) (q (q (q (w 0x209e13b85488bbf 0x5a2414c81b02cd 0x962415c17501ca 0x134427b482d84da) (w 0x20c61668158905f 0x1e2a419c52d0a21 0x1c940074835859a 0x20e62d486a0906f)) (q (w 0x1892327c6510c9d 0x194431346258d06 0x20ee2d085e48c4f 0x20f609a8137001d) (w 0x17da41fc6a90c79 0x210e2d988418d4a 0x211638d883d0ef9 0x3a394c729001d))) (q (q (w 0x1ab42c1471b8e36 0x10fc19e8422908f 0x168e2d185d49093 0x17a2425c2410561) (w 0x1a6c31a484d8b4a 0xf9c428c5b5109f 0x2156354863090a7 0x3ea42bc83b0b69)) (q (w 0x1c5c0074859817e 0x175434186ae8e2f 0x216e11085d58b06 0xbd22ebc5a70bad) (w 0xfc43b9485d887e 0x1a94351485f8eca 0x16962d285b890c3 0x65c2f7869f0b7d))))) (q (q (q (q (w 0x1c9639281a290c7 0x68a432c60b05d9 0x167c2e347438e86 0x14b42b0459f832e) (w 0x219e062800e8b8f 0xa2c15888410bc5 0x21ae296850e90d3 0x18fa436c05d001d)) (q (w 0x21c6319886f8d4a 0x16862d0865f08d9 0x21ce3d8848f0f59 0x1dca43ac4dd09f5) (w 0x1fb42f248778b1a 0x1fb642981688bcb 0x1c4c00748798e9a 0x1c86390800e90f7))) (q (q (w 0x1f5243ec27101b5 0x206c0b4487f8b1a 0x74c27e48818442 0x4743824883839a) (w 0x194435848858f02 0x5a22dcc5b90d63 0x16343f048878b76 0xc8427e47e18b1e)) (q (w 0x1d341f8875a9113 0x81410884b89117 0x223e1858380911b 0xaca448c47b09f9) (w 0x1a22449c2c103d6 0x12f427d48958d36 0x226625e84f8912f 0x226e3b381af0f75)))) (q (q (q (w 0x1a1244ec6a50bc5 0xbc1c046859072 0x17962f282229073 0x16f444fc69d0b21) (w 0x7b4450c1970002 0x11ec2a841ed83ca 0x22961fd85529147 0x88a453c6a50d0d)) (q (w 0x12f427b48a983d6 0x22b604d810e9157 0x16462c985910001 0x15b22c9c34b06fd) (w 0x1a942e848af8a2e 0x1d6a2fbc5f71163 0x17fa459c78903d6 0xa4c45245a78b4e))) (q (q (w 0x17d62fa86a08bff 0x12d2452c34906fd 0x145c2bd48b589a2 0x22e6268857a916f) (w 0x1a1a42ec43b10b9 0x12f445b46879162 0x145c2bf48b78a0a 0x19c634186709177)) (q (w 0x1a0e2c082790af5 0x19b245ec24d0561 0x23062f188bf8d4a 0xe02461c237013d) (w 0x12f42c048c5860e 0x1a2434d866e918f 0x23262d382ae8d13 0x19b2465c49109ed)))))) (q (q (q (q (q (w 0xf4c2c0466d9162 0x18a634e86289163 0x1a7430f48cd8c16 0xbb419c860b0c3f) (w 0x23461a48426919f 0xa22469c5390afd 0x1a6c32f48d5834a 0x23661e682f491af)) (q (w 0x128a46dc33d05e9 0x128e27b84fb03b2 0x23761e7832305e9 0x18fa46fc31b05e9) (w 0xd94210489d913a 0x158c13b854691c3 0x22dc25542778aba 0x15840ed84a0916f))) (q (q (w 0x1b6c00748e38aba 0x16a435085708db7 0x444f860a8b53 0x92c450460b85da) (w 0x664007489f8486 0x239623d855e8333 0x1072473c3cf0af5 0xec17a48e9878a)) (q (w 0x23ae18d830c8077 0x1084476c3d30a19 0xd241bd48ef8756 0x15740ed856091e3) (w 0x1d1403d86be91e7 0x1fee3fd845291eb 0x592470c8e1084d 0x1a942d948f781ce)))) (q (q (q (w 0x160c353855291f3 0x114a47dc5190d4f 0x21bc35548fd8ffe 0x24062c1840f11ff) (w 0xa1a481c589085e 0xe841268411113a 0xcac199860a913b 0x107402f8352920b)) (q (w 0x215c0b449078842 0x8440d14909850e 0x1584479857b04ea 0x24361b584e69217) (w 0x16a620785a90c79 0x243e23d85170a9d 0x12aa488c23909f1 0xc7c01f4913897e))) (q (q (w 0x123c27e4025804a 0x23e647c863e922b 0x245e09784130fe6 0x3b448cc3990c15) (w 0x246248dc3e707c6 0x89444849198746 0x13dc107890c9123 0x4740b2491d89fa)) (q (w 0x39c1f98852923f 0x7c01f48f791ee 0x104a00fc0a9014a 0x17c407403f885e) (w 0x160c2dc8166901f 0x167430386228b73 0x12ca490c0010676 0x249619f892389ae))))) (q (q (q (q (w 0xdfa493c3950d79 0x213431c4929867a 0x215e42b8286909b 0x68a495c4d10eb9) (w 0x238c136892d89aa 0x1d5a497c56111e6 0x24ae2c585851256 0x1344498c3890ead)) (q (w 0x214c0b249338eba 0x24ce217893290a7 0x18e249ac1730ded 0xf9c358c5830d62) (w 0x24e62dd87f2926f 0x23f249dc6ab0b05 0x10bc47e493d886e 0x1a8c35286aa927f))) (q (q (w 0x15ac4a1c5831283 0x14cc3ae842f128b 0x185417649478a2e 0x24ce49984528c2b) (w 0x238a4a4c6a10ad9 0x251a496c8f3125a 0x196c2aa4947897a 0x1d4c3ab847d08d2)) (q (w 0x1d3c4a3850c8cb7 0x252e297850c928f 0x24da31cc6510c71 0x25042b8494d81ea) (w 0x1abc2c149418b06 0x253e2d386b28d5f 0x15c24a8c583056a 0x1d1c16082b10bea)))) (q (q (q (w 0x20f437b811b0482 0xf4c3ae85110e26 0x109c20e84290876 0x1d5a2fac4bd128e) (w 0x219c210483d9012 0x14541e98947069e 0x17d62fa87130a1a 0x17aa433c3890e95)) (q (w 0xa1c35985eb8c12 0x5d447e46098b06 0xdfc015837a928f 0x14dc38982588057) (w 0x17d4002850d0a2a 0x17d62f5828a8a6f 0x1d724a9c58f0ead 0x254c26889558b12))) (q (q (w 0x145c4a245378a6e 0x254e3ae85870a1a 0x255e1bd802b061d 0x234493495990ce) (w 0x1c4c1bf802b001e 0x1d5c25e8952924f 0x135c3ae842f09a6 0x7ca4a9c53705ea)) (q (w 0x1740f9495b80b2 0x254c20e874e92bb 0x14dc17a836b06ce 0x254e4ac87568a6f) (w 0x1c4c2b0829b1259 0x4fc0ab86f6925b 0x10440b682b70236 0x1a8432089330ae2))))))) (q (q (q (q (q (q (w 0x18d4354869b0c92 0x1d2c17e83e30c62 0x1d34496888b12ae 0xf2c1e283c9078e) (w 0x1d7417a8589085e 0x12f44a984d109a6 0x4fe3a98537072e 0x14dc1e483c511c5)) (q (w 0x196c13485288c63 0x1a4417b845b1002 0x23c32383810cae 0xe3417686bd0c26) (w 0x1c443a48391072a 0x1d5c2c787530ea2 0x1d2c1a6800f1206 0x18c43ad888b0712))) (q (q (w 0x129c28087130eae 0xebc1db8329072e 0x18c629b836705ea 0x3c04781770d79) (w 0xbf43a5834d0702 0x222c22983e305ee 0x1a943248633125e 0x103c31e863f0d52)) (q (w 0x13443ae8589085e 0xf243a6850f0c62 0xd9c17a83af078a 0xe5c389813f0652) (w 0x59209fc7530a6e 0x134c4a9463181ea 0x1d3c1d582f506ce 0xf8a09fc537027e)))) (q (q (q (w 0x55437b46418d62 0x1a420aac16d02e6 0x73c2b1465b8c8e 0x68a358c49708e6) (w 0xf2429882f509b6 0x24b635885611003 0x15fa497c1f30975 0xbd41e283c71216)) (q (w 0x1af2485c4d70a5a 0x114c1ca816d0152 0x15ac35186a50c96 0x21b42114933885e) (w 0x734499874f0762 0x11cc25d81bb03a2 0x125c1b3836b06da 0x14b440082f50eba))) (q (q (w 0x12f438985170792 0xeca0e8c13f0a6e 0x744436c50f0192 0x196c30d41d18a6e) (w 0x9ac00d83050a4e 0xf8c1f283890722 0x1a9435086330ad6 0x16a431e863f0d52)) (q (w 0x82425d8329081e 0xbcc1db84e90e9a 0x1d24205842f03a2 0xe5c25e85010ea2) (w 0x1d5c09f84650a6e 0x108a0e8c5670a96 0xdac26d84bb12ba 0x1d3c1d582f506ce))))) (q (q (q (q (w 0x242c3ae81d109b7 0xbb20e8c7130a6e 0xe3417645a98c1e 0x149c347867d0c22) (w 0x183e350856b04d6 0x200428780c91059 0x14dc09f86b1125a 0x7460e883eb0e26)) (q (w 0x114c208811b02a9 0x1a94354864b0c7a 0x9ec2b586a30d42 0x1d7421785170a92) (w 0x222c205839710da 0xbd426b836b06da 0x186e0e88537097a 0x11c4239830b0379))) (q (q (w 0x249c3ab463d894a 0x11cc018830c8cb7 0xc2c23c46a388e2 0x196c1a6800f0376) (w 0xebc3ab88670c7a 0x4fc0e885370c36 0x256c1bf41d18e26 0x1c4c0e884da8c37)) (q (w 0x123c2ae41d18a6e 0xd3430d84ba89b7 0x205c23c461b801e 0x24ba30dc61b0616) (w 0x6f423c463d86a2 0x124c31e8003061a 0x1c4c30d463d8d46 0xebc1d5863d09aa)))) (q (q (q (w 0x74426a84d305ea 0x4fe09f85370e26 0x24ac3ad890b12a9 0x4fe29b8713027e) (w 0x4fc259833f10cd 0x14b42bd41d18eae 0x7460e882f48a6f 0x1d1c30dc12f0569)) (q (w 0x196e19f89568c7b 0x246c482812d0825 0xf9c1d1839901e6 0x1aac352863f07c6) (w 0x18d6356869b0c6a 0x104a31fc5170ad5 0xcfc25946a9825e 0x200630982ec8d57))) (q (q (w 0x152240bc5170a19 0x219e286851504e6 0x256a403c8070aa9 0x12e41bf84fb0406) (w 0xe1c31a490b867e 0x10bc3a887110e92 0x11bc0e2848c8c6b 0x19a422d891b88d2)) (q (w 0xbb430986470cae 0x197c31a83ef07da 0xbf42c186ad0d36 0x1c443a485890e9a) (w 0xd5c25385010ea2 0x1d2c3a9854b09d6 0x4fc17a81d11216 0x4fc25146138e26)))))) (q (q (q (q (q (w 0x68a309c61303a2 0x9bc44684f70936 0x14dc288857d06ca 0x184c3ae84a30a5a) (w 0x74417a813f0e26 0x18d609787468c27 0x7cc32fc20309f5 0x12e438988e100ba)) (q (w 0x233417646ad8686 0x184c356874e919b 0x74609f82f503a2 0x5dc309c23d0d79) (w 0x23861fe85608d5b 0x160a485c6510c85 0x252c0e84927929e 0x24ae07a828683a3))) (q (q (w 0x7cc10184fb1079 0x1c4c25984b5069a 0x1d5a496c7530eb6 0x24b43a583890946) (w 0x145c0e8813f1116 0x20f641e8752925b 0x18f612081e10c79 0xac2496c92d0a19)) (q (w 0x10ec2bd4927924e 0x12cc03083508877 0xd244ab492f896a 0x253e07a87449267) (w 0x24b24a9c6ad09f5 0x7460e8875b0b1a 0x23fe2c188ff0821 0x1d1a496c20503e5)))) (q (q (q (w 0x784477811b056a 0x11ec2a749558482 0x25663ad86a31116 0x1a6434d85f912a9) (w 0x14bc28a851712b2 0xbcc03083510a1a 0x1a66097803e86a3 0x1d1c2fe86510c86)) (q (w 0xd243a7863d8c7a 0x12d4299875d06a2 0x12cc194850d0a2a 0x1d720e8c1d1027e) (w 0xd943a785810c7a 0xca40e882f50686 0x14542598061125a 0x746389813f096a))) (q (q (w 0x1d721a8c48f09ed 0x16342c4875b0a5a 0x21f20e8c50d03a2 0x62c0de463d8176) (w 0x6fe0c581be837b 0x9720f9c18d03e5 0x63c12d425d831e 0x9660c7825884b7)) (q (w 0x1fda321c18f1059 0x117c244469b8b16 0x14a623185288913 0xce219dc2e50675) (w 0x6140f8433985ca 0x122e22f848a83e3 0x14aa246c45f0919 0x118c293452b88c6))))) (q (q (q (q (w 0x95e0c382568a4f 0x94a12ac18704a9 0x60c0da4253830e 0x133e23084ce836b) (w 0xe9a1d4c2e70751 0x60c0dc43a785ce 0x6de0c181b68373 0xc0a182c2e30609)) (q (w 0x62422c430385c6 0x115e0c4845688b3 0x17fa22dc18908b5 0xb9449045ff8b1a) (w 0x7b60c281ec8e27 0x24623fbc2e51209 0x166c000482d85ce 0x16762ce80008b37))) (q (q (w 0x22cac5950001 0x166400045978b2e 0x16662de81968003 0x65a2dec5bf032d) (w 0x170c0cb45bf8b82 0x65e2e281968b83 0xbb22e1c60d05d9 0x1acc2c142ed8c22)) (q (w 0x16b635285ac8b07 0x19522d7c6510b5d 0x1a7430b45c58d3a 0x172634e85c88c1b) (w 0x16f22cac69f0b29 0x1a7c2e145bd8d3e 0x165e34a85968b87 0x16a22dfc6950b7d)))) (q (q (q (w 0x19f400045a98d2a 0x170633e85c08003 0x18b2176c67d05d9 0x191c2cd46118c8e) (w 0x185e32388008b37 0x3a2cec6070b39 0x66c007418b8316 0x6360c6800e8337)) (q (w 0x3a0c7c18f001d 0x1cac00746078e3a 0x191e397800e8c5b 0x3a328c73b001d) (w 0x1bd400746558e6e 0x1a5639f800e8cfb 0x3a34ec733001d 0x1c0d1400f8d76))) (q (q (w 0x2e00581a2800f 0x1162006c00d0345 0xba422b41a385d2 0x1166174845a88af) (w 0x115a0d1c45d0345 0x117422c445788ba 0x116e2c4893e88b3 0x63a34fc17511ed)) (q (w 0x13ea352c00b000e 0x137425146b386d6 0x120424188028d77 0x1c762cd85e08deb) (w 0x23b2395c33d12ad 0xf2428a472f878e 0x16c1aa47338a1e 0x139a39bc38106f6)))))))) (q (q (q (q (q (q (q (w 0x1cee27b84fd041e 0x1d5c48986710d5d 0x844272473f8eaa 0x3b42ce48018afe) (w 0x23b60b4887d81e6 0x182a47bc32906fd 0x1432482c2ff05f2 0x167432c4913872e)) (q (w 0xe5c40f49198346 0x24862dd8164903f 0x21ea496c59d0c5d 0x24fe005800d000e) (w 0x13da4aac3970a21 0x12fc4a0490f921e 0x24724a0c7550eae 0x12fc3ab491d891e))) (q (q (w 0x257627b875692b7 0x12b44afc04f0671 0x258e1cb842092c3 0x259614d82a1127d) (w 0x16c001830f0701 0x259e26a84fa80b7 0x12ec4b4c20909d1 0x185c334496b8966)) (q (w 0x16f4333848892db 0x25c61a4842292df 0x21ea4b9c24d0e89 0x106e20d880f0056) (w 0x25d6073816f1241 0x131e26484c71005 0x1364401c275127d 0x23cc2b0857b0afe)))) (q (q (q (w 0x187418249778a72 0x20042bd49798b3a 0x1d124bdc5391003 0x14e42bd497d8c62) (w 0x2606194841c92ff 0x15124c1c34912d5 0x2e406c498584f2 0x160206cc15b02b2)) (q (w 0x12ca4c2c57b130a 0x244c207498786ca 0x12ac0fd84ce9313 0x124c27b498b8962) (w 0x263e166857e931b 0x82c4c8c2c7127d 0x15f427b84fb0926 0x2ac2ce499389ba))) (q (q (w 0xcc425784150096 0x24061988900932b 0x21bc1f18373081d 0x265e423893b109e) (w 0x182a4ccc2cd0b01 0x72c244499b810e 0x267e353899d8a9e 0x211c3fa84550a06)) (q (w 0x16a433386791316 0xcc4480839d0b86 0x265a281c93b117e 0x111c17a498b8742) (w 0xb342c089a1888a 0x13ea4d1c1730dee 0x103a309c38b0c26 0x167c33d49a58652))))) (q (q (q (q (w 0x26a611e84fa934f 0x114a473c3cd11cd 0xf1428649ab82ea 0x26be11a893e935b) (w 0x140a4d8c8e71309 0x2512281c387070a 0x134430949b38a32 0x26de2488470936b)) (q (w 0x22aa4dac9b50eb9 0x14642a7856b08f6 0x218442387f5136a 0x13140cb48ab9276) (w 0x15ac2b782670396 0x146447d86170a9e 0x1d544808503073a 0x222c1c383851156))) (q (q (w 0x211c49d87f510c2 0x1d6c38887490ea2 0x141a1cec3890eae 0x112c1ce450388ae) (w 0x13444ca87549157 0x184c3888749097a 0xf8c17f82f90c2a 0x22fc3a683a107ca)) (q (w 0x206449d86391216 0x10ac21687490ea2 0x1d5c1ce842f0eba 0x13f21cec8ab0712) (w 0x265623d88ab847a 0x134409f82f110cd 0xe243ab839d0eb2 0x222c3a68997072e)))) (q (q (q (w 0xf9c0098376936b 0xe1441689b985fe 0x104c257804b070e 0x213c43788bf0c4e) (w 0xcc4423893b1032 0x1d4425e89b50eaa 0x222c3a689970e22 0x744177892e936b)) (q (w 0xe5c3ac840b06e2 0xbf40d149bb932e 0x11402583770962 0x219432b89b90b22) (w 0x104c1c383850c2e 0x213c43788bf0c4e 0xcc4423893b1032 0xe644da89bb0eaa))) (q (q (w 0x1d443a689970746 0x222c1ce87110e92 0x14a24cbc44b073b 0x26d62a7855504d2) (w 0x1d743538517131d 0x8f416682e0931f 0x1af44c7828d02fe 0x10c437b84290716)) (q (w 0x1d6c498842f0eba 0x143a1cec997073a 0x253c1f3498f8a6a 0xbf4423884f132f) (w 0x1d6c487857a9377 0x222c4dd874c921f 0x72c29486a69377 0x1a444da84890326)))))) (q (q (q (q (q (w 0x1fd42e186170cce 0xbdc2384193908e 0xb1c2bf44898922 0x124c2a7893f0a2e) (w 0x10a411e84fd08f6 0x1fd43a984df0d7a 0x207c23849bd908e 0x207e178849110ce)) (q (w 0xf8c1f380af0751 0x1d542558373137f 0x1d640d1881f027e 0x23ea40fc4bd0ea6) (w 0x18a440f8519133a 0x185c43286670cae 0x26f43ae84330b86 0x1d441c383850716))) (q (q (w 0x1d341ce875b0e92 0x213c4dd84eb1116 0x24ec45f88470fea 0x26764db813e903f) (w 0xdcc4ce84ab0ea9 0x18a40d189bf05ee 0xe1c30b88650cae 0x12f43a987490ea2)) (q (w 0x1fd44cf49bb8eb2 0x207c30949bd908e 0x207e46689be8c27 0x18ac0e8831105d9) (w 0x1d441f189bf072e 0x742466c7590e92 0x267a4e0c2f50756 0x10e2333c5c30cce)))) (q (q (q (w 0x24c221cc5a90c8a 0x2d41d346138c26 0x12ca322c5070a0a 0x1af24e1c4d30686) (w 0x13fa4e2c38b1156 0x124c4d749c7847a 0x272e11e82e09393 0x27362b7828d056e)) (q (w 0x1d1a4e7c8fb0a32 0x1d4430a859d03de 0xbd24e8c7110e92 0x3b44e883b7136e) (w 0xbfc1b98753095e 0xf8c1f282f705fa 0x13743aa8907072e 0x1d7448784bd09a2))) (q (q (w 0xe141c586bd139e 0x22fc430816d070e 0x24ec47e884f0fea 0x1d3c3ad8371108e) (w 0xe243ab874d073a 0x1244417490f8c26 0x27462218934936f 0xe2c35e89cf0eba)) (q (w 0x24ec47e886102da 0xe743a7875b121e 0x243e30983890eae 0x99c0e5831112dd) (w 0x153c2a989590402 0x1c443a8856b0ade 0x27024acc7530eb6 0x267424884b30686))))) (q (q (q (q (w 0x148c466496f88e2 0x1d6c4b7895905ee 0x1d4c3ac874d0e9e 0x99c2cf49598eae) (w 0x153c0e5866b098a 0x1a9c4de856b0ade 0x24ec43088470fea 0x148c4dd89a892df)) (q (w 0x1d444ac875512de 0xe743ad83710e22 0x243c1c487570e9a 0x22fc42387f5109e) (w 0xe141c3893b10c2 0x2566309838b0d7a 0x24ec43089cd0d4d 0x148c40f496f82da))) (q (q (w 0x1d444ac82fd12de 0x1d341ce875b0e92 0x23f448783890eae 0xe141c38847109e) (w 0x2566309838b0d7a 0x211c3fa89950a9d 0xf8c24482f492df 0x25bc28b83bd1326)) (q (w 0x1d443a98193076e 0xe1c423884f0e92 0x1d741c586bd070a 0xdda0c9c3890eae) (w 0xf9c1cb81611302 0x23f40c982fd07c6 0x20643138847109e 0x23f44ac875d13a2)))) (q (q (q (w 0x1d3c3ad874d121e 0x26a20c9c613073a 0xbc40e8439d89a2 0x222c0c9448990ce) (w 0x82417784e88327 0x184e25984bb027e 0x11ca487c5170a1d 0x182a4acc479063a)) (q (w 0xc84417496f8102 0x108c06383b4905f 0x267607987f69303 0xf8a4dec2fd07c5) (w 0x4a44ce49c1872e 0x267620883e9081e 0x22624e6c62f0751 0x124439d489988f6))) (q (q (w 0xe5c28449cf85de 0xca421149d18842 0x275626e898493a7 0x2406383530845) (w 0x36a1a9c907076a 0x2de08b8119016e 0xed6220843d05e9 0x12cc25d836b12d1)) (q (w 0x25a62b484aa887b 0x22da4ebc0310379 0x108421183970652 0x11cc4eb8470916f) (w 0xe2448e875693af 0x15cc4e3491d8326 0x1d5c35e84990aba 0x23f41c4838b07d6))))))) (q (q (q (q (q (q (w 0x275a4e3c1930852 0xc447589d98d62 0xdc4247847108e6 0x23ae49880318326) (w 0x276e1d280ed07d1 0x1d3417e894f07d1 0x12ca4eec3970ea6 0x126417a49df89a6)) (q (w 0x25ba4f1c27713c3 0xddc1cd8387070a 0xbf44dc89db07c6 0x17602e81f292df) (w 0x1a8a4dcc49508e1 0xbd24f2c4710636 0x266a4f3c3ff07fa 0x25bc1bb83ed0102))) (q (q (w 0xe141c382fd13b6 0x109c26a805c92df 0x25bc19484b30976 0x1d243a8874d13ba) (w 0x266e3a987590e22 0x2776178849904ed 0x1894423884f1335 0x1d3c49880310d5e)) (q (w 0x26064c0841c8063 0x223626c888d0b01 0x176446805d0975 0x2762446c2a30ac5) (w 0x4d4210499b891e 0x27ae24789e493d3 0x157417983c9120d 0xbf43a649ed84ee)))) (q (q (q (w 0x27b423d89ef88d2 0x235c22a819306e2 0x1d644758753108e 0x25a432249ed8eaa) (w 0x191648d82fd06e6 0xfac3a682fd132d 0x1d4c40c863913da 0x25a6018874f11d6)) (q (w 0x25be31c862712dd 0xca4212811b12f9 0x145c282839712de 0xbf4234847b0aba) (w 0x169438887490ea2 0x235c40c81930e9a 0x109622a8847112a 0x1b7416682a305c1))) (q (q (w 0x5cc0ba86ad0dee 0x266c3a9842502da 0x1d543ac89310326 0x10963a789690062) (w 0x64c1b889eb1261 0x6d42cd85cc92d3 0xf9c19a81c50032 0x11a423789db129a)) (q (w 0x1d243a882fd12de 0x71631c84550e22 0x206442388d70e9a 0x10941f589690ea6) (w 0xcd601887550eb2 0xfb430b86691235 0x25bc0e2832d07de 0x1c443a4875105fa))))) (q (q (q (q (w 0x13ac46b874d08aa 0x1d4c4988819108e 0x1d640c9854b123a 0x5cc4e341c58eaa) (w 0x71442e84430dee 0xc63a78031066a 0x108a0e2c3431245 0x1d4051405d80ba)) (q (w 0x211c44a8504866b 0x247623d8470884b 0x104417f81290fed 0x240c31c890b133a) (w 0xe8438887511032 0x10bc4c583ed07de 0x1fde3ac80310eba 0x135449f81d509f9))) (q (q (w 0x1fdc3a6492389ee 0x25a6358893e8fef 0x126c27c81d50ac5 0x14ec49f496f89a2) (w 0x13ec45c820312fb 0x12cc49784b506ca 0x1fdc49884d112de 0xc4205819306e2)) (q (w 0x25be24789309173 0x64a4c5c4f71261 0x11544f7496f92de 0x211c46b896f0ea6) (w 0x11ec45c87550eb2 0x24c426f896892df 0x24c62ae853b1316 0x157428b89730a0d)))) (q (q (q (w 0x24c43a984550e8e 0x1d543ac8847112a 0x25bc0c987f71172 0x138e27185808fef) (w 0x26f245cc4d31351 0x18e43a689318742 0xfac47587531032 0xc63fb87590062)) (q (w 0x1af23fbc95308a5 0x23ae1c584fb046a 0x24fa4a9c4e1127d 0x59213ac2750596) (w 0x2704286496981ca 0x1d5c247875305fa 0x155c40c86390712 0x1d3401883eb0326))) (q (q (w 0xe244e2875692df 0x244c480496f92de 0x244e4b2855e9203 0xc409f88eb12c9) (w 0x24043aa49738326 0xc42b089731203 0x10bc1c4875712de 0x12f447549738326)) (q (w 0x145c298856b127e 0x126c24c89731317 0xc40c983890eae 0x1d743fe86a1085e) (w 0x1af40ea89ae92e7 0xe243ab838b09fe 0x145c298856b097a 0x25cc4cec55d0ac6)))))) (q (q (q (q (q (w 0x64c01887fd0d42 0x25ce3ae842f12de 0xfcc4d7c2a30db9 0x14341cb83e3138b) (w 0xc44b781930ac2 0x126c3a9898b05fa 0x64c1c48757091e 0x1ff4350875d0062)) (q (w 0x26743a688190c72 0x64c01887fd0d42 0x207a4c5c75d12de 0x1d4c17e83870896) (w 0x1d441c48757091e 0x206431c85010e92 0x1d343ae84350866 0xc44b981931316))) (q (q (w 0xbf44dd84f6903f 0x112c176862b137e 0x207c1c48757070e 0x22fc21984350e9a) (w 0x206449d898b0c72 0x1d7428087490ea2 0x27a40fc03112e6 0x14c4491497380d6)) (q (w 0x15f2491c55d0ac6 0x259413a898b89be 0xc4296890084eb 0x200a480c193103e) (w 0x23ae268857d11d6 0x217417a84dd0a6d 0x24043a7499d8756 0x1264475850d133a)))) (q (q (q (w 0x157447983890eae 0x25bc40f852d0ac2 0x200a475c1930062 0x10a429b857f0422) (w 0x14b4479856111d6 0x64c018896f103e 0x64e436850c8063 0xf8c29bc3291019)) (q (w 0x103a401c3a11206 0x2602406c3e30a6e 0x123c4c1843d05e6 0x200a40fc34912ae) (w 0x200e3a688190c72 0x157a436c4411269 0x46c0b348eb8a2e 0x24061f18397084e))) (q (q (w 0x194c324881310aa 0x26024b7c07508a6 0x1b741fe82f510da 0xbdc18d896f02ea) (w 0xc43a5837b06fe 0x1d2a436c74d07d6 0x200e1f580311006 0x21b436e833d13cd)) (q (w 0x23f4018874b02ea 0x1d643ae88030e9e 0x13c467480387d6 0xdec18d895690db) (w 0x260e1e2880a919f 0x251e36e83eb128d 0x206431c890b1019 0xe84406c0310e96))))) (q (q (q (q (w 0xfac3ac874d133b 0x271e03a81669377 0xbd44edc33d1301 0x251c1ff83fd10ba) (w 0xc43a589bb0e9e 0xbac18248039006 0xbdc03a890085d7 0x7ca480c37b06fe)) (q (w 0x12cc02c89478412 0x15824ddc37f0976 0x259449f89ed8a7a 0x14e447149ef8466) (w 0xf2417a48e385e2 0x23c046887a93e3 0x219430f833a93e7 0xbdc0ae83e88677))) (q (q (w 0xd6419d49f586f6 0x1343a48751094e 0x27d403a88ec8677 0x1d2c388874906fe) (w 0x99429549f58062 0xbd24fbc5050a16 0x27d430a49f98a72 0x1d4419d8755065e)) (q (w 0xfb41f780310e92 0xca44ce86390b4a 0x242c2078411009a 0xcee3ac83a11032) (w 0x26aa4cec2a30ac1 0x13642be49ab87e6 0xcee19d874c93eb 0x26024fdc34b06f5)))) (q (q (q (w 0x202a4bbc85d12ee 0x157413b83d30792 0xdec1838977103e 0x1d3c018874b0692) (w 0x267240fc8030676 0x1d5c25f856b0a2e 0x25de36e89d9091e 0x1d543fe86a107e6)) (q (w 0x23f40ba897693fb 0x1d543fe86a113fa 0x10741d689f292ef 0xbd24fec37f1302) (w 0xbcc4ed497b92f6 0x123c42e897b13ff 0x1d72500c9d9092a 0x1d3440f8a0112ee))) (q (q (w 0x1d3c40180310e96 0xd244dd481f8676 0x15ac39d895a92ef 0x157413b851705e6) (w 0x9da4adc75d0eaa 0xc744c0855d0ae6 0x12cc4ab837b05e2 0x27bc27d42778692)) (q (w 0x126c25e855d85ea 0xcf439f84ab13ba 0x11a417b837b0652 0x1d2c3ae895b08f6) (w 0x1ff435084550062 0x24ec45f884711ae 0xbd24adc7590eaa 0x5aa4bfc85d12fe))))))))) (q (q (q (q (q (q (q (q (w 0xf8430a859d0096 0x145c282839b074a 0x12643ab84c1133a 0x12ac25884bd12fe) (w 0xe04194833d00ea 0xbdc18082fb06f6 0x1d243a8847b08d2 0x1154018874b0e22)) (q (w 0x225446b88190b4a 0x1b7449d88bf108e 0x22343fe86491356 0x19244ad89ab0dba) (w 0x9dc3ac87550ffa 0x1d2c3a787530e9a 0x200c19d881f0062 0x13061da842284ef))) (q (q (w 0xf941f1801b0609 0xcee19d874e9007 0x207e1a687f10975 0x134441788e70801) (w 0x25fe1e6898292b7 0x24d24c1c30706f5 0x5dc35e89fd076a 0xdfc17b830712de)) (q (w 0x1d34018874b06f6 0x24d63ac8519107a 0xdfc17b817312dd 0x17422186f706f6) (w 0x1d3444589350eba 0xcec1a482770eb6 0x1d7249ac0310e96 0x12cc25e84d11366)))) (q (q (q (w 0xd243ac82770eb6 0x24d4018874b0676 0x24d619f89de8677 0x108c20dc0c70835) (w 0x6f24b7c3491016 0x11c40e983810052 0xbdc4cb499d88f2 0x1d2c40c8639133a)) (q (w 0x12f43fb49978062 0x265e4cb874c9367 0x265a4eec5190add 0x13f24cbc2771116) (w 0x7dc25646ad8d5a 0x70c0cb84c309e6 0x14742aa846b0c2e 0x11f41c8838d0a36))) (q (q (w 0x1d243a88757107a 0x1a5c33f84550e22 0x22fc42388d70ffa 0x12aa4efc7531276) (w 0x1d541bd83291366 0xd64027860a9367 0x13dc25e84ab095a 0xe9400c847b0902)) (q (w 0xf8c1f384690736 0x277c4d982f708de 0x1d243a8874d1116 0x1154018874b0e22) (w 0x206431c87fd0c92 0x24ec45f884711ae 0x1d643aa875b0ea6 0x13e2e186188033))))) (q (q (q (q (w 0x9dc19d89970031 0x9de16589908033 0x6ae24181ab08d5 0x15fa19dc0f502d1) (w 0xebc17a448184ee 0xc1c43d85c383a2 0x170c4f949918616 0x26442388381092a)) (q (w 0x170e309881f067e 0x1bdc06689f30701 0x22340b98119063a 0xe41ff816d0546) (w 0x1af44d589978dba 0x20341cb81d1072a 0x26ae22980310e96 0xd240ba899712ad))) (q (q (w 0x114c3a689ab0e9e 0x1d5c1ca86bd0b86 0xc43a580190ffe 0x185c34885268b87) (w 0x265e07a83e48a4f 0x15ac1358527077a 0x1ff440c86a10c72 0x1d243a887451282)) (q (w 0x1d343ab8755097e 0x1d742e1838d0722 0x1d6c3ab80190a02 0x26ae03a83808b87) (w 0x20861f3882102d1 0x2362182c0170609 0xbdc32049b386ca 0x27cc018874b0702)))) (q (q (q (w 0x143428783970192 0x14b43a683950d7a 0xc43a5875b0b86 0x20322e1c7570032) (w 0x12263a68489072e 0x190617b80f307cd 0xca419b837b0b3a 0xe4428b86151312)) (q (w 0x18e4485856b071a 0x20641cc83a30d42 0x1d5425f880d0ffa 0x1c443a487510912) (w 0xc43a5875d0eae 0xd2430944898e9a 0x68c4b0873e9313 0x148c43285c50c3e))) (q (q (w 0x22fc2b5838d0722 0x12fc3fe893b0d42 0x12243a789890eaa 0x1d2c3a4875108ca) (w 0x152c3ab85010062 0x122600c85c30eba 0x258628685171079 0x203441e8397102d)) (q (w 0xdec17b88cc93bf 0x20642918639071a 0x1d3c1a48757107a 0x27ca466c0310e96) (w 0x140446649ef8762 0x7f40e3859e919b 0xe4430a84f30aaa 0x148c33f8697071a)))))) (q (q (q (q (q (w 0x20f43fe89410a4a 0x277c4668755097e 0x12243a9847d0e9a 0x1c443a487510eba) (w 0x12262e187570032 0xc1c4c8813f0d55 0xc43a5881f133a 0xdec320882c8d57)) (q (w 0x13bc2558329066e 0x171434781a3136a 0xe341c8886505da 0xe6434b8639117e) (w 0x20343fe88191276 0x1d243a886ab0eaa 0x159c3ab85010e22 0x1d34018874b08ca))) (q (q (w 0x1bdc22189e8866f 0x19064f983b102e6 0xeac28880c50841 0x217417a887b0a66) (w 0xc2c183834b067a 0x1af4320838106fe 0x1d3c3ff8453072a 0x1d5c018874b066e)) (q (w 0xcde00c84890b86 0x19343fa88170d35 0x1d32347c7530eae 0x27cc35e46ab93be) (w 0xf8c17b83950702 0x1a3c42a83970762 0x1d5c018874b0c92 0x258431c89c08d1f)))) (q (q (q (w 0x19041c082f71032 0x1a3c22983950d7a 0x1d343ab80310e96 0x122419b86ab0e9e) (w 0x240a19bc0190b86 0x11c424a81d1072e 0xcfc1a6874f1322 0x1d7430989890652)) (q (w 0x25043fe860e8913 0x1d442448755097e 0xfbc3ab85010e92 0x1d6c3ae874d07da) (w 0x149a244c0310e96 0xe34293c26b077e 0x170e1c885710ad6 0x15aa307c34d06fd))) (q (q (w 0x1d3a293c5710a4e 0xdec19483491206 0x116423482f707b6 0x149c30b84ef0cae) (w 0x129c3a48751071a 0x1a8446b83ed07de 0x1d5c28087fd108e 0x1d34018874b0ea6)) (q (w 0x6419b875d0912 0x1ff435085c28913 0x1d742448755097e 0x6428087490ea2) (w 0x1582244c3370eae 0xcdc3a683eb138a 0x1d6c00c84890a5a 0x12242a5888a8913))))) (q (q (q (q (w 0x235423b4337866e 0xf9c2af82f7051a 0x1b7420180e90a5e 0xf140e844898e9a) (w 0x11c449a830705ea 0x17ac24487448a4f 0x122632488550ca6 0xdfc03a833b0e89)) (q (w 0xff417a84f706ce 0x114c32988130912 0x123c3a680310e96 0x273c35683370032) (w 0x64018874b0a4e 0x64a244c337091e 0xd9c39584f70aae 0xff41ff82f5119e))) (q (q (w 0x1d2c47e81750dba 0xcdc00c84890062 0xbd424c873a8913 0x15ae3fd88228a4f) (w 0x15722e1c2ef0cb5 0x248c24c849b027e 0xc43a5899b0b86 0x14c40ea89528abb)) (q (w 0x158c27b84fd0e76 0x1fda0eac48f09b6 0x184e177895706ce 0x16c1aa83ab0a19) (w 0x149c178852f12ae 0x1ff4324861300b7 0xc43a5855d03aa 0x122619b80190912)))) (q (q (q (w 0x1d1409681b30b39 0xe8c1ed847b08da 0xd9c207841309ee 0x255c30a874f0652) (w 0x1d4417783570e56 0xfb41f787110e92 0x235c02d87530e9a 0x75440c88471216)) (q (w 0x1d2c3ad83eb0aba 0x2c42c8405b8062 0x6402d84888367 0x64a02dc3370eb6) (w 0xbbc17989930e56 0x20bc47382f483ab 0xb6c2af448989a2 0xbd22aec4991112))) (q (q (w 0x157429681d5135a 0x1576018874b0a5a 0x14b42b088f304e9 0x643ad805b0aba) (w 0xa423c405b866e 0xbcc200427590f6 0x3d43f9455d85de 0x196e1e789ac8c27)) (q (w 0x26441d782750701 0x74449a881f05ea 0x1d2c09f81d18946 0x96209fc54b0062) (w 0x84c0aa427584de 0x1cdc27383b5026a 0x13ec37b8367019a 0xdec4f9823d02e6))))))) (q (q (q (q (q (q (w 0x3d41f341558702 0x139e17b864910aa 0x18cc28688610c7d 0x253c3fb83e7097a) (w 0x1d143ae84e705ee 0xa3415b82e089cf 0x11ec25e85550ae2 0x1a5c455823d0fee)) (q (w 0x213c42a88610c9a 0x139c1cb83e30c66 0x1af436e815505ee 0x23f40b6817702ea) (w 0x222c3a680310e96 0x4fe3ae813f0a96 0x20820aac3290705 0x222c47e44e7929e))) (q (q (w 0x23e40b5463f8a96 0x1d1c347c12f0826 0xca41a4874f129e 0x1aae1c0837b00ea) (w 0x1aae355831d0d59 0x219c1c089ef0e6d 0x1af4355873b063a 0x18fc17882ef02ee)) (q (w 0xcdc00c874d027e 0x16c2a580310e96 0x18d631a89c6827f 0x268a0e8c4d103a1) (w 0xe04320873709ba 0x128c29a89c88d57 0x13740ea84f709f6 0xdfc43789a483ab)))) (q (q (q (w 0xf8c4f9874f0c66 0x14341cb83af0756 0xbdc0ea82f50a66 0x7443a6888b0d56) (w 0x152c31f81770d7a 0x13ea0e8c0310e96 0xe7439b41d589a2 0xebe17783810c82)) (q (w 0x1af41d7831d1155 0x4fc0e8863f02ee 0xc43a5833700b6 0x185c34840198032) (w 0x12b41c8886c80b7 0x115449d873f117e 0x12fc01887490ea2 0x221a09fc7550eae))) (q (q (w 0x211c42783e7060a 0x12bc024816683a3 0x742182c1ef0256 0x1854432860d10fa) (w 0x10d4219844b0722 0x1d4494873a83a3 0x10a44b7433790f2 0x64217874f075f)) (q (w 0x1d1a319c0310e96 0x1d243a881d1060a 0x12fc01880190e22 0x24ec45f88190b4a) (w 0x1d344b78755027e 0x10a4018874b0eae 0x10bc3a784350866 0x4fe3ae87590032))))) (q (q (q (q (w 0xc43a583af0031 0x279c1fe89da83a3 0xbdc19b80e70dba 0xc16247847113b2) (w 0x1a5c2a783190ccd 0x46c1d68420866f 0xa417a816710f6 0xe0423c849100ea)) (q (w 0xe5c4f443af88e2 0xbdc18583e310f6 0x24041a5833d075e 0x1d3c21b86f70852) (w 0x16c4018874b085e 0x119428c833710aa 0x64219843509d6 0xc143ad87510e92))) (q (q (w 0x64217874f0852 0x18cc3a680310e96 0xc163ac813f0eba 0x11a42c8831910c9) (w 0x59c07983e1008e 0xe5c210811b1242 0x15a42838505016a 0x240419484b10956)) (q (w 0x18e445f88a711ae 0x206449d88470b4a 0x1d44182875308aa 0x10cc21487110e92) (w 0x64217874f086a 0x1d343aa80310e96 0x2d63ac875d0c66 0x221c49080450365)))) (q (q (q (w 0xf6c1ef83010a16 0x211c45388d71236 0x266c3a984551276 0xfbc43286170cd2) (w 0x2d41f583f11116 0x13ac31987550e9a 0x1c443a48751027e 0x1d6400c84350866)) (q (w 0xec44f440b58eba 0x6ce4a783e4827f 0x4120804712a1 0x26fc17a862b0e66) (w 0x59c17b8309015e 0x271c3a3838102ca 0x6cc1cb84210236 0xd2c19e887b0022))) (q (q (w 0x20642d286391202 0x140421987110e92 0x1d2c05a813f0e9a 0x1d3c21b86f70062) (w 0x64214875d085e 0x7ca05ac0190896 0x6ce25984b5069a 0xe02182c6390d15)) (q (w 0x18e41f182f70c6a 0xc43a588190b4a 0x1d3c3ac874d0742 0xd360e681bc866f) (w 0x158a1d7c2f313a9 0xcda1edc497054a 0x74419bc0190896 0xf7e18389b883a3)))))) (q (q (q (q (q (w 0x20642d2863909cd 0xf86018874b0e9a 0x124c1fec88308e5 0x139e08d89c68897) (w 0xf841f58a011115 0x1d2c19b80b503a2 0x13bc4ae41d18062 0x12f417b846908f6)) (q (w 0x235c27384ab0702 0x24ec42385a5117e 0xca43aa84551032 0x10a420e84211016) (w 0xcdc018874b0032 0x139e3ac81d10ea6 0x22da02ec34900b9 0x24ec45f88a70836))) (q (q (w 0x10a402e875508aa 0x1d2c19b80b50032 0x1d640e887530062 0xc241c0403189ce) (w 0x14b44d7856080bb 0x1d341f5888b07e6 0x113c05a803107c2 0xe841f240198032)) (q (w 0x2d61d083e28063 0x15820e8c2c502a5 0x155c24043378a76 0x14ec2bf43e18936) (w 0x137c11c893f04ee 0xf861f084f709fa 0xbd413b836b0af9 0xf34190849b0aae)))) (q (q (q (w 0x15cc26f89128837 0x1d6c1f0841b09ee 0x1d742c787570b1a 0x13744fc43e18b12) (w 0x126c13b85810afe 0x14ec2b2441b8932 0x137c11c8965127e 0x25f2240c4f709fa)) (q (w 0x9dc27d857d0466 0x137c4b2856084ef 0x126c20d82770ae6 0x16343ad83e10902) (w 0x16243ae858f0eae 0xf8629d857c84ef 0x15fa00cc2770031 0x14d42be42778a6a))) (q (q (w 0x12062d382b28837 0xdac273c351119d 0x13dc2ab857a89df 0xa842b1456589ba) (w 0x18ce107857c8ad3 0x151e2af83cf0a8d 0x18d619081d90949 0x14962928523098d)) (q (w 0x104231fc36900e1 0x30c0c54641824a 0xe2c3b14667805a 0x1aae1ca86be8d17) (w 0x1dba356c3890ec5 0xe243b746bd872a 0x1bde28887708dbb 0x1d8a345c68b0d7d))))) (q (q (q (q (w 0x1ab43b747118702 0x121424384c68e57 0x145c28c86f6890f 0x1bde355876e898f) (w 0x1cfe093812b0b39 0x1c5a3a3c44511a5 0xd323a5c00d0016 0x1c3a5434d8052)) (q (w 0x1d3e02487128e97 0x107621180c70839 0x101a3a8c0e70fd9 0x26d2202c40505e2) (w 0x203c38b405b80b6 0x2940eb8024880f 0xb143a541d78142 0x2e40ad47538592))) (q (q (w 0xc9400f40b982b2 0x160200fc0a903ba 0x1c5a3aac20b041e 0xbd23abc08f011a) (w 0x196c4f287598642 0x101e05f84068eb7 0x1d7614c829f0e95 0x21243f6c30705e9)) (q (w 0x246048837e8fef 0x141a3fdc85d0841 0x9cc12c480d849a 0x15b240bc5150a1a) (w 0x7e44504821898a 0x11e40e981bc83f3 0x17dc15741d388e2 0x12ec4a384b28bef)))) (q (q (q (w 0x21b61908476907b 0x21e60d881a91141 0x142243dc22d0d81 0x13c181487d849a) (w 0x229c284404f85c6 0x22de2eb821c9117 0x2282466c24d0509 0x115a469c2e908ba)) (q (w 0x22fc32e48d5835e 0x17de2fb82228cbb 0x1fee17a83ab0ff5 0x1cec473c31d0701) (w 0x23e624784728e77 0x27640e783cf0abd 0xaba480c47313ae 0x21b2481c2430576))) (q (q (w 0xc74187486d860e 0x246e18d830e9227 0x1582491c49909ed 0x1d642af49418c86) (w 0x3244a087598c86 0x251e296850f0a1a 0x254e26b82750af9 0x254c4a0865b128d)) (q (w 0x14b4287850d0192 0x14340648758928f 0x12ea3acc65b0a1e 0x74a4a9c4b506ce) (w 0x7cc001881f061a 0x67c17784d30942 0x3244a982590342 0x12cc1a381f292af)))))))) (q (q (q (q (q (q (q (w 0x190c0d0855f12ae 0x3243ac895304b2 0x1b123acc50f0a1a 0x221a362c08b00f6) (w 0x1b405449578116 0x25861c487d092bb 0x25963bc811d0df9 0x25be3c2811d0e11)) (q (w 0x12d24bec43708a5 0x3d4484498989aa 0x3243ac89409213 0x160a3acc50f0a1a) (w 0x1c32848c99192 0x1c38d49418016 0x1de24c8c00d0016 0x1ccc41349938712))) (q (q (w 0x256418648278a1e 0x266e17b8478861b 0x150e2a188b10a89 0x22c63cc83890f7d) (w 0x68a4d1c4d109f1 0xa8400349a58cb2 0x156427f49ad8536 0x26e61ca86d2935f)) (q (w 0x1daa4e0c52d0af9 0xcac41649c588aa 0xdac272432b8666 0x271e01b80a68667) (w 0x15fa4aac51712a9 0x13ca199c57d0666 0x12741fe49c988fa 0x275601c811087fb)))) (q (q (q (w 0x276e0e781cd05c1 0x158227cc48f09f1 0x126c2b449df8536 0x27960f584ac8ad3) (w 0x27be190831b08e1 0x275a4f9c06103e5 0x32412c49f9839a 0x177e2ef859893fb)) (q (w 0x4ea500c00503a5 0x16343f4405f80be 0x20143574a038b12 0xfcc378480588aa) (w 0xfec3724a0587e2 0x1e5a502ca050f6a 0x1baa503c6e307e6 0xfcc3774a0987e6))) (q (q (w 0xa3c12186089417 0x1cee177873a941b 0x25a2507c49b09f9 0x3434e496982de) (w 0xa8414d89ad0016 0x284642f8452935b 0xbc4d9885902ad 0x1d8c1c0837f0636)) (q (w 0x1dbc08c810f0712 0x284e11e8099013a 0x43c050802710b1 0x56c1e684010646) (w 0x28561708a1302a6 0x44c08c8021080d 0xdfc05f88ac880f 0x279c22083650276))))) (q (q (q (q (w 0x56c2038a15101e 0x101e1708a1302a6 0x1d2c06988ad8d5a 0x8f411882370ede) (w 0x285616b82db05be 0x139e1b4836d09cd 0x139c0ad89b309dd 0xe541c5876f0ec6)) (q (w 0x1d2a273c9e707fe 0x1af4277c2390466 0x285435f84e701a6 0x23f2273c2d705be) (w 0xdfa35ec1730862 0x23d4050876306d2 0x28563a280750116 0x1dd450bc4d70b01))) (q (q (w 0x7ac21484370eda 0x168c324821f08a6 0xfac0b385b70b62 0x1d8a50cc173023a) (w 0x286403a808b1252 0x1af61f586bd0ece 0x1dbc26e83e109dd 0x1af42c4858f0eea)) (q (w 0x8944f384e70df2 0xf863af874505ae 0x15943b3803f0ee9 0x12e419483650686) (w 0x7840f5876d09a6 0x16dc43785a3043e 0x8f447a81670b66 0x1d7c08e8745044a)))) (q (q (q (w 0x5be1f086df02de 0x1d8c11b80250701 0x1d404588f5142a 0x2862012c74505be) (w 0x8940b7876f0b1e 0x943af874505ae 0x16242b5416f87c2 0x26841da87750ece)) (q (w 0x254c3b643658852 0x168c10f81e103d6 0xda40ac44e78b6e 0x208c08d87670846) (w 0x5d41b284e702ce 0xbbc012816f0df2 0x1d1416b82df044a 0xf8436f83eb0ebe))) (q (q (w 0x162408d892082df 0x1d1c1e8877502ae 0xd9616b82df05ea 0x4bc416842d0825) (w 0x202c46787670652 0xf9417e83970ec6 0x11dc3b581b10ea2 0xd9418883210636)) (q (w 0x87c0f481eb0eda 0x694437884f0b46 0x22042d985b50b6e 0x8943b4871502d2) (w 0x39c1f5875f0e8a 0x1b7c0b781750eca 0x223c0c7436587c2 0x55c13e84a1018a)))))) (q (q (q (q (q (w 0xbd41e783d10abe 0x1d2c18d81d700aa 0x8c411b838106fe 0x22c47a8763047a) (w 0xb6c16f836500ea 0x5bc1f0874505ae 0x1d4045871086cb 0x20bc3b744a18e8a)) (q (w 0x16242c7876d0eea 0x192410f845303d6 0x5a42db85b10b46 0xf3417a831b0942) (w 0xfac3af87450852 0xca421884128943 0x1d8c40588cf0ece 0x1d441f282fd072e))) (q (q (w 0x21bc08e83eb0ed6 0x247c2da884f0b66 0x1d9407381750ebe 0x1dd42c7897c89cf) (w 0x155c247857f0ede 0xf3c46f456b87d6 0x139c2b5855f08ee 0x87c0d281eb0eda)) (q (w 0x168c25087451102 0x247c2d886490b6e 0x1d9407381750ebe 0x15ae02a807289cf) (w 0x8c41c0837f03ae 0x1d404588f50ec6 0x12841b286f909ce 0x5bc3b280e702ea)))) (q (q (q (w 0xb5c16d82df044a 0x5be1f086df0e8a 0x1db20ebc11d0df1 0xe2425f87630366) (w 0x13a43fe867f09e6 0x163c3a5853b0eea 0x8c437b41b38ede 0x158411281b306cb)) (q (w 0xb6c2b181d908f6 0x14f417a41b382de 0x15840d984ef0932 0x6ce16d816f0ac6) (w 0x7a40f1812710f1 0x169410f822102ce 0x162435788190b46 0x14ec3b581770eea))) (q (q (w 0x123c47a86bf04be 0x1c543b0823d09de 0xf863a282250ed2 0x1d9c37c83b502ad) (w 0x59c411811b023a 0x37448f86f88943 0x943b18113080e 0x1d1416b84a10116)) (q (w 0x8fc13d81b305de 0xb7c1f081d90342 0xb6c0b785610ac6 0x163c2dd44e78ebe) (w 0x1af6045816a8a7b 0x54c06e87630236 0x1b7c0368113080e 0x139c0b981750df2))))) (q (q (q (q (w 0x68413d823f0a7a 0x1dbc0ec81b305ae 0x15842b182df07c2 0x1d143af82db02de) (w 0x8fe1b2874a8367 0x158c0ec83e10366 0x1d7c16d816f0ac2 0x6ce277823e82df)) (q (w 0x1dbc0d982370d55 0x8dc3a541b389de 0x25d436f423f8462 0x8401e43658eca) (w 0x101e069811887c3 0x1d8a273c08b0ec5 0x1d1403a808b06fe 0x1dbc11e86be89df))) (q (q (w 0x9f229ec3890716 0x15bc06582410a2e 0x210443081410562 0x2842065c2c10b5a) (w 0x28422d6c0cb0c96 0x1ffc0b788770852 0x1dba355c16f10ee 0x1be411e80d3115a)) (q (w 0x5d40b986bf0dbe 0xb5c16d86ab02ee 0xf82355c2df0366 0x101c0ad81131426) (w 0x2421f0c19f01a6 0x236c02f40918056 0x18fc0ad80b901ae 0xe2c3b1880f0122)))) (q (q (q (w 0x16e202fc1a10d7e 0x5d406b82f5004a 0x5bc43b86df0236 0x1fc2ce40258366) (w 0x37c07181670c2a 0x2484409835f0722 0xedc0ba858311fa 0x56c03682f501c7)) (q (w 0x17c11e876f004a 0x1da438a87610236 0x1b7c1fd88770e8a 0xb6c16b81b307c2) (w 0x5bc3b982df0d56 0x1a4048868a804b 0x35c17a836900da 0xb5c012815702b2))) (q (q (w 0x9616f86ab0366 0x1a61e880d30811 0x1b7c20480e30edd 0x46c02f8a13047a) (w 0xfac034815702b6 0x1da438a8761004a 0x6cc3a282d705b6 0x5bc16f86ab10ee)) (q (w 0x17e0898364804b 0x15fc3ba84370b59 0x6cc16b82db04f6 0x1d7c08e816f10ee) (w 0x1b7a034c6ab02e6 0x3741f583fb0226 0x16cc325816508a6 0x5cc08e84370196))))))) (q (q (q (q (q (w 0x20642d284a08197 0x14fc17a836709de 0x32c3ba85810afe 0x9437c817300d2) (w 0x1dcc3af82d705b6 0xb7c35588770366 0xc6c02f402582de 0x1d404587630702)) (q (w 0x1d140b2816701ba 0x21dc0b9811d004a 0x1d7c16f82db02de 0x17e0b788770b76) (w 0xe0417b869f0ec9 0x1dbc36f86ad0197 0x1c411e80991426 0x55c0ad811b00a6))) (q (q (w 0xb5c16d805f0df2 0xb7c35581b30342 0x16e2029c02505de 0x14f43b180cb00ea) (w 0x1b7c0ba816f10ee 0x6cc03486f901a6 0x174356405f80a6 0x1c411e80990ede)) (q (w 0x1d9c21180550336 0x17c08d812f02b2 0x14c03486f901a2 0x1d7c16b802505de) (w 0x1aac16f81b30342 0x14e29f82f4804b 0x17e4f3829d080d 0x1a92034c5330875)))) (q (q (q (w 0x16144ee4071801a 0x3460c488d28197 0x23ea06bc58b1011 0x117c24340e38b0a) (w 0x66e230852482df 0x1bd20d9c18310f1 0x1524287429d88be 0x10a421042db8e66)) (q (w 0xf4622a846a86cb 0x11621f0c2fd08d9 0x256425243fb8cb2 0x17bc14a440988e6) (w 0x27cc259443b8b7a 0x80c0f94487896a 0x128625a84b300c2 0x1a52277c2fb1059))) (q (q (w 0x1496003800b001a 0x1eda186c30d08f1 0x12c229ec7b30a32 0xd2401545ad8662) (w 0x17be1b680728b7b 0x262a282c3a10a09 0x62a2a1c4df0a86 0x14643b9418b801a)) (q (w 0x192e07380308c7f 0x1a2e29c83cd0ac1 0x1422184c30906f9 0x138427d4305860a) (w 0xd961cb83648d2b 0x32a342c6850195 0x15ba2c2c5851286 0x13ea34fc41112aa))))) (q (q (q (w 0x124c27e46a58472 0x1bd612682868d57 0x123c4ec890111bd 0x206431383768e23) (w 0x2c00686da8ea3 0x1c34e46db800e 0x6323ffc00d0016 0x1c82404c00d000e)) (q (w 0x20be006800b000e 0x21e63ce81af0ec5 0x283a456c3bd009d 0x21d417a48d38472) (w 0x1a2c17a48db8a72 0x236c2be857f09ba 0x157a345c4fd0932 0x1c0246dc57d09ea))) (q (q (w 0x236c34548fb823a 0x2794344850691b7 0x275a344c24d08aa 0x1a1c10e4901891e) (w 0x11540d786878a0e 0x9412689010c8e 0x8cc49f81eb044a 0x63445a87ff0e36)) (w 0x3400580071282 0x236c28b852d0a76 0x1a2e345823311a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,46),(15,8596975459854200217740),(18,1450038),(21,13893189767),(24,12618090910408166268950),(29,954875282531164297),(31,1558314196654440474),(39,247614002861602096447494873094),(41,1139545409590984885),(45,4192714342501109059612010883309064809450373186),(46,113812943519879),(47,75263159357832243644145800),(52,1139544312226996437),(56,98968060395688),(72,113813010645130),(90,12618090910408166268998),(91,534854176828936409132123234440),(92,8117414157133615882380),(101,14020088512500852293692),(104,29922832695026112912244742),(107,544999334170386520),(108,544757697290793403921059741836),(113,563016481593032760),(159,1094495670428213395),(170,113812742193227),(183,2535600816102142132265419658395682),(197,6641602578041531351174),(198,94018043199622),(199,98416089710726),(201,134156727828692),(203,14905419600110310195234),(204,92918531571846),(205,2535600817311215543840439949131810),(209,194621209362531),(213,13208413748962376736809),(217,2089335797133173826439968242941962),(218,10846928735012546469894),(219,10847144907794660253702),(220,10847144912192706764806),(222,11275657350),(223,15436406918),(226,139103993290957),(232,6678442016945235722380),(233,15503769734),(234,139104396075184),(235,85765866831899),(246,2170465435547780508135207559380998),(248,10994736881380184383498),(249,11544125578),(252,16616688737389691836617105506075492358),(287,98967925956662),(297,11289668611578937106450),(298,11289920813158069854226),(299,11289920815357093109778),(300,12081062034),(301,16241819827),(302,16241811602),(314,12685041810),(315,1139544311153000629),(334,2454431560583041301546289728946210),(365,1135043461848137906),(373,12027736546106740891654),(374,14794739153262386675778),(385,12027664488512367419398),(386,1544798451580682290),(388,932356187030143111),(390,127007418794118),(405,2028466291749516073564784185065478),(409,9335151511563211866284),(410,792713258406576143),(411,1139547609419415733),(412,12175256455500821782538),(413,1288077325875019790),(422,11879637135),(424,136905372827879),(425,73148646153823889913397452),(434,120406858768467),(462,139104396075153),(467,12470404365078758055954),(468,12470512453668838203410),(471,9335169527061703000269),(474,121510733349021),(488,13208386729564038815782),(493,1121523315305160857),(495,136904701501641),(496,13208337187767973437478),(509,224308023345251),(510,132506654941353),(514,16644776088),(515,65288783476248604570755208),(516,1117024664486740134),(525,1139544312226742453),(526,120960977551507),(530,576524531696156754),(540,2515266406971510306941989988876316),(541,247605237042488134778759692312),(542,1135039063265091786),(549,16175128745),(555,194620672491619),(556,194621209395299),(557,68725584363552),(576,1950091627960025114),(579,15839617196),(580,1139543212648243404),(581,13282196222757367775272),(582,13282196226605859799080),(592,15839617201),(593,1117025214578606280),(608,986399382491603098),(611,7748434220419281494070),(614,13429788191944845393964),(615,13429788193594314162220),(621,1121530463808970968),(625,1139531665762648237),(627,113253321924623),(631,17115838912022541379696567684838801414),(636,1121528814205984944),(641,111838699131638170830815282),(642,13651113095330339184727),(658,1116991675178483832),(659,9298280541963685626060),(660,13724936101522781667380),(661,13724936103172250435636),(667,13892149319),(670,1135040155125456982),(673,76473708765689468830515373),(675,76171514204269013099806900),(686,16644776141),(690,9335174030110165246157),(692,136905372663977),(693,918845935957803149),(705,3539072),(706,563016481593065532),(712,14351864145614343323654),(713,120410415939723),(714,14499438098204019736582),(715,14647012050793696149510),(716,14315123789751604543522),(717,14942159955973048975366),(718,15089733908562725388294),(719,15089887040847405711394),(720,1896072624640409638),(721,3481903),(722,3514655),(723,3547451),(724,14647165200672710262850),(726,13355924648408021327914),(727,3514653),(728,3383583),(732,70370891874318),(733,2351232),(734,129207314800775),(735,14647165183078376472610),(736,14794739135668052885538),(737,129208052998349),(738,3187043),(739,1139547611231617208),(740,3186983),(746,2482304),(747,3547439),(751,11326751249810657181730),(754,1400645325454360590),(757,3547447),(759,1067447680156934282),(762,1950088878576943126),(763,18136064235225958058344462),(767,1693419988129865753),(771,80273610948675),(772,576491542320398358),(773,2028448957264014187361744988487686),(774,3187015),(775,129206508961931),(776,3318099),(777,10551947485560669921312),(778,15052993570294320398402),(779,14942313105852063088706),(781,1414180314733232170),(783,3187019),(786,3481935),(787,3514703),(788,3187027),(790,80273610948709),(792,1288077325875019802),(793,1139544858761240749),(794,1117024664621359281),(796,3514711),(798,116560246309013),(799,1116961434917298230),(800,12765561280206010277917),(801,12416606354),(802,1247046469598402444111371694857565554346160134192789567782743683227720),(803,1035908187906162790),(805,12618090910408166268953),(807,3514721),(808,1089951383434608754),(810,1080944184179867760),(813,16309231829),(814,2974055),(815,132506990256299),(816,3481959),(819,116009685147786),(822,2973999),(824,3481963),(830,702641815480746012),(832,3088753),(833,139104060407989),(834,13688047119174080364604),(835,287236849347309189185243791398),(836,287236849716500806075570118703),(837,1139547611097170104),(839,3394610777814538043406),(842,132504909906093),(844,1558314196654440507),(845,13872496542763753201752),(846,1053922586415644778),(847,63145348115199028455494669118218928154),(849,127558852657352),(850,16175169705),(851,576527280542253112),(852,1558296054712582203),(853,132506654736553),(854,13825351734),(855,3473536),(856,136904701575337),(857,132505983885488),(861,9335169526511208865992),(862,1288072927291588630),(866,113259361722383),(877,810742502202212376),(878,16106774582),(890,11437499272096421175318),(891,16107307062),(904,1121528813870219463),(905,262466865186225991416331452422),(907,80273610948662),(909,80273610948666),(910,11326598117525976858630),(912,927821796849270862),(914,98967590600790),(916,981864992377716826),(917,16107814966),(919,16309264597),(921,16309199026),(923,1053962173465329862),(925,9298244509316563935374),(927,15089733922307694616582),(929,1135006073687965820),(931,1139547609218121885),(933,98967590600758),(935,262466865186225991416331493382),(936,576504187979350030),(937,103915124400182),(938,139102986313901),(939,932325396946477110),(940,136905574211819),(941,1094501717608349900),(942,101716369547318),(1008,16644964481),(1013,1360113478899417105),(1014,1040448076048335047),(1015,2941231),(1016,113813010866315),(1017,1288079525166710806),(1018,3449209),(1019,76473081472792229632860314),(1020,126458467762203),(1021,9335146996416699236506),(1022,3383424),(1023,1053941280395296874),(1024,9335151511563212128460),(1025,846849518089030855946956030024),(1026,4722884455657577693222),(1027,576527279736946744),(1028,810742502403670154),(1029,1058466873409683663),(1030,13651113095330338922551),(1031,13892804747),(1032,129206509478030),(1033,3547423),(1034,11142297321521979711530),(1035,16309174418),(1036,3506304),(1037,2482463),(1038,13892698183),(1039,15772278923),(1040,114852675792886373519163437),(1041,1288079525166710798),(1042,11142315338119512449038),(1043,1135043461848178866),(1044,166578159304718),(1045,157233853964302),(1046,2028466291749516060052333485178886),(1047,927840490828922958),(1048,9335043381186522202252),(1049,1139547611231568050),(1050,103914385932346),(1051,80273610948694),(1052,113809588076679),(1053,3449143),(1054,15772237962),(1055,3383643),(1056,3416379),(1057,2580767),(1058,707150362641645626),(1059,3440768),(1060,1139531116141191322),(1061,1414228693312036890),(1062,2810167),(1063,3449175),(1064,2810143),(1065,3247018808625516986390),(1066,3383639),(1067,1292563883072307222),(1068,10403111046),(1069,576487143736918030),(1070,139103053766856),(1071,16643727414),(1072,3416445),(1073,11548112178695171801122),(1074,14315123807345938333762),(1075,1135043461848400082),(1076,18136064257745605194104854),(1077,139104933011634),(1078,1040450824827379878),(1079,3416411),(1080,2842967),(1081,1121524407836917846),(1082,139104395829424),(1083,16644055094),(1084,1035941169227751463),(1085,648580472641036335),(1086,13651113095329265180727),(1087,136354877939814),(1088,1771099121151471960078),(1089,16174620839),(1090,126454307012635),(1091,70370891841550),(1092,132505715417264),(1093,1878064824006098994),(1094,136904768684185),(1095,127007485706375),(1096,16174096433),(1097,94905289007684416478355482),(1098,3449203),(1099,16174678125),(1100,132502963200105),(1101,1035947767102824487),(1102,2332704912893443004169322554933270),(1103,16616688732438838669006218255830958086),(1104,2028404384168011861222355525255174),(1105,13873000952519625441336),(1106,129207314800782),(1107,3416435),(1108,11142315338119445266446),(1109,16175136913),(1110,2373289537630070148210128476233734),(1111,14020628948305098670140),(1112,131956026753114),(1113,136347495784491),(1114,139104396075178),(1115,1950085030084952102),(1116,132506923409553),(1117,139102986403957),(1118,11585073225236054728730),(1119,3416427),(1120,2974007),(1121,6235720152578331345032),(1122,127007486189710),(1123,139102986403949),(1124,576493741612089386),(1125,132506990731465),(1126,11437499272096421175334),(1127,126458401513674),(1128,1058466323049865370),(1130,13060772240176380764199),(1131,3449191),(1132,121510599164104),(1134,134704738697353),(1135,119311240364231),(1136,1121530461929537689),(1137,9335174029561080512725),(1138,136905573728361),(1139,128106997817486),(1140,990912329109119178),(1141,136904768422005),(1142,1012721393541574235948188811274),(1143,133605361361050),(1144,129207314800838),(1145,136905573990569),(1146,9664118799),(1147,13892698187),(1148,136905372786854),(1149,981870486714015771),(1150,70374918914080),(1151,576511335945879578),(1152,136905372786856),(1153,11585118260682304167978),(1154,16617114724944771795730637837180223498),(1155,8634067138824709456076),(1156,3209985700644520198158),(1157,3514715),(1158,1135037413930541228),(1159,16308912245),(1160,132506990739625),(1161,128108541304966),(1162,136905372786864),(1163,3394610777814538125334),(1164,282281160218219458583758716934),(1165,126458401448070),(1166,15503769705),(1167,1288061931168702486),(1168,70370891874326),(1169,136905372827849),(1170,139103993192653),(1171,576493741612089370),(1173,1396163716999209010),(1174,12507189738243388162054),(1175,1062978719307120844),(1176,103367400792108542938767439),(1177,1058472370967797960),(1178,132506923425997),(1179,576509136654090262),(1180,576510784042172438),(1181,3408000),(1182,576529477686001693),(1183,98967590600750),(1184,8929034874177625145458),(1186,576529479565672540),(1187,139104933011691),(1188,15200693646216236204092),(1189,136905506857170),(1190,576509136654090295),(1191,5838848023),(1192,576493191252230170),(1193,15772262570),(1195,576504186167099414),(1196,15503794342),(1197,1139547061341741273),(1198,7563957791726800871560),(1199,12175256455500821782571),(1200,131956831207503),(1201,120960977158227),(1202,113260167282715),(1203,132506923172013),(1204,1288059731944095769),(1205,1135039063264952522),(1206,13318999627365622546498),(1207,131951865233435),(1208,1058466873409659034),(1209,53199119357155448965939336),(1211,15772377295),(1212,2068998919981883390543564107759622),(1213,76473745650166570851860680),(1214,12987084357369210339357),(1215,1058466323519676623),(1216,1089992070801293514),(1217,127007486197961),(1218,9335169527061367455956),(1219,129758144471245),(1220,132506923147434),(1222,132506990731433),(1223,139104529850546),(1224,98967590600762),(1225,13825351738),(1226,16174424169),(1227,1540279456911474743),(1228,139104060407965),(1229,15503507527),(1230,15503843526),(1231,7627077366491404415415201427030088),(1232,139103053611165),(1233,1139543212648366256),(1234,224308023312483),(1235,13466573562360965169186),(1236,16175169681),(1237,13893156879),(1238,1121524962492252266),(1239,9187582063123052830896),(1240,9335169527061367455961),(1241,121510599155912),(1242,7627107077052457967525339046019156),(1243,1139543212648358089),(1244,133050571571313),(1245,15772278986),(1246,12618036865563303231567),(1247,846853145309220565352855535686),(1248,1139547611231781052),(1249,132506923524301),(1250,1035891143395270710),(1251,6494015110253986848910),(1252,111225898316026438285582384),(1253,1085470876638642321),(1254,15053056623988175429650),(1255,1135039612953878729),(1256,111833755868118619438080050),(1257,120960977158219),(1258,65289410570967669760229521),(1259,15571148968),(1260,136904768807128),(1261,103365435777184),(1263,136905573990581),(1264,1121528814004502732),(1265,76171514204273960835252428),(1266,13355929156955920621615),(1267,136903761952921),(1268,990912328638898323),(1269,1121528813870325966),(1270,1121515068766748853),(1271,15503925449),(1272,134704336044232),(1274,1139544861915447469),(1275,921139219441970303187357958226),(1276,127558852419751),(1277,120410416398475),(1278,14161445043),(1279,1089992070801252557),(1280,15503769747),(1281,16913465473),(1282,16644243545),(1283,113259898937422),(1284,1053925882802675799),(1285,1089954680358510679),(1286,4722911450863841484822),(1287,136905372336297),(1291,1139539913106628796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2202714,get4 s2202714 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2202714 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234e283847b11d5 0x6bc330889508d6 0x191c2fd85f908aa 0x9340f58901055e) (w 0xadc45a87ff127e 0x21ac4a0818d1322 0x34005800700e2 0x1d2c34582c70596)) (q (w 0x236e34582c70596 0x126c2af857509fd 0x1a2e46d82390d16 0x15f246dc12f11f5) (w 0x230414248eb8ab2 0x1a2a460c1af13ca 0x15642bf48fb85aa 0x245a2acc8fb0d16))) (q (q (w 0x20bc39280f50662 0x1d2c151801f0122 0x5e416e829b0542 0x1ca41aa80730cfa) (w 0x1564214885d1342 0x137427a84991322 0x13443ff82a30db6 0x137c005800d000e)) (q (w 0x7e345829b0542 0xa8414d84df127d 0x115446040918d16 0x191c4c88179849a) (w 0x194400f809113ae 0x3400387ff10d6 0x137c3a5800b00e2 0xa6c14684bd09a2)))) (q (q (q (w 0x25b200fc68b0542 0x724246835d077a 0x12c42858507062a 0x5e410e846b08de) (w 0x19842d1845503d6 0x178c45385e70ce2 0x2460d7824d050a 0x264404888b51359)) (q (w 0x181c323886b1282 0x13ac0c7818d0c5a 0xa843a5828d0a96 0xa6c003868b0536) (w 0xa84005868b0542 0xa6c006868b0536 0xa84480868b0542 0xa8414d893f0d16))) (q (q (w 0x8cc27d41798d16 0x3d407286e4831f 0x1a2c4d7857c85bb 0x7c0bc82cb0466) (w 0x1d7c0f5876c803f 0x123608f86fa82f3 0xb7436f80e70ec9 0x34003864685bb)) (q (w 0x344a045598016 0x12f419484ae8c0f 0x191e45b85828c5b 0x1aba33ec72f05e9) (w 0x3d4144468b8b0e 0x87402381f88db7 0xa3417040478442 0x20ec0b6828503f3))))) (q (q (q (q (w 0xadc155884702ce 0x230608e8968916f 0x2ac47dc24b0515 0x70c1348196922f) (w 0x69c110492988c6 0x21f61d0887c927f 0x17ac2a884671199 0x25063fe85830d2e)) (q (w 0x20943b681af0f9d 0x12fc4f249438442 0x25b603d816692ab 0xd243cb4975825e) (w 0x26b621986169317 0x26be21a84330c29 0x262a4d6c4351359 0x7ec26649dd8712))) (q (q (w 0x167a266c4f3071a 0x20da4f9c291051e 0x1d44524837869e 0x1ecc29e880c9423) (w 0x284e047888e901b 0xe9a50ac07511ed 0x19c42564a19825e 0x28761a4841c9437)) (q (w 0x157a50fc12b0b21 0x21cc27e4a21891e 0x286c34548738f62 0x12042c1468b897e) (w 0x225e44b87b08903 0xca41a486990f51 0x134c1a184b88d33 0x1ea409789269447)))) (q (q (q (w 0x145439983b2944b 0x2184437869e944f 0x277e29889de8d3f 0x1642514c49109f9) (w 0x145c4514a2b81e2 0x28b624e84fc9147 0x1822517c0cd01f5 0x28b417a4a318552)) (q (w 0x4bc21187a89467 0x7242a84a358236 0x28e62188640946f 0x274251dc3bd0a55) (w 0x24ec49388a70236 0x9cc2bf49d1944a 0x10c2c84a3d84de 0x247c0b380eb01e2))) (q (q (w 0x4cc4a84043823a 0x2906296857e947f 0x2192521c2cb0e49 0xf040218363062e) (w 0x193c0a0814308a6 0x10e08e85af0b4a 0x12d43ac84bd115d 0x11c449a87108283)) (q (w 0x92c48b89268287 0x6aa1b1c5830bd6 0x166c2cc865708b2 0xdac17a43c18b22) (w 0x141a2d7c4fb1112 0x19640cb84570a42 0x69c055859d0b36 0x93446686f5035a)))))) (q (q (q (q (q (w 0xacc02185fc8a43 0x1bfc2c4811d086e 0x1eac3c7816d02fa 0x13d44eb40438e46) (w 0x1c4614888a089eb 0x6b40d381ff1141 0x10a410f82230ae2 0x1ea41bf842300ea)) (q (w 0x92c08d812f0256 0x1e3c15789030566 0x12ea457c7230f56 0x162434c88af03c2) (w 0xb6c13c82e0922f 0x904112850f104e 0x1edc157821f0086 0x5ac07883c08087))) (q (q (w 0x1c4213cc243055a 0xa2c14280f1051e 0x16940d7836304f2 0x235c2c185eb1032) (w 0x9e60f181e9108e 0x74c0b380110e7d 0xc4c17b844f135e 0xca425e83770ae2)) (q (w 0x9e43d684bb096a 0x20ac372804303c2 0x1e3c48b87970116 0x1d343b287230f56) (w 0x242c31385a50f6a 0x160c2d385d71032 0x1edc2c487fd0d42 0x26ea021c4a70a02)))) (q (q (q (w 0x1dec3db82798d32 0xb6c00286428783 0xb843d68299061a 0x88c11281a5035e) (w 0x5f43a68765043e 0xa440d38284861b 0x3c42c885990e23 0xaac153816b01d6)) (q (w 0x20ac372830d03d2 0x1bfc1e087970116 0xadc16082bf0576 0x1c8c3d5878f0086) (w 0x16943da874d0eca 0x17ac2eb88191216 0x1dec3db85890b06 0xb8416282da8087))) (q (q (w 0x1b1c144817f051a 0x88c112807b02c6 0xc363d681af043a 0x1ec439989cf05e9) (w 0xca419e84af097e 0x1edc1578241115e 0x7ac159812f0f52 0x7fc4f243c18f5e)) (q (w 0x164432c85990346 0x88c0d681a70e7e 0xf043cb808b104a 0x90437f830d08ca) (w 0xabc093811d0256 0x1c8c3d5878f0566 0x1ebc0f589030a02 0x904413430d8f6e))))) (q (q (q (q (w 0x209e170828d050a 0x89403d86c702fe 0x1eb40d7821d0446 0x255444b89e4915f) (w 0x69c2cf86590346 0x1eac4128223044a 0x24ec45f85d70e46 0x160c2d381eb1206)) (q (w 0x209a44bc2bf0b12 0xadc0f5821d044a 0x49c1258950904f 0x5fc0d38826922f) (w 0x1ec2c886c70b32 0x245c44b807f010a 0xafc37f88af08ca 0x240c18682b70582))) (q (q (w 0x140402187af03d6 0x1d9439187ab0f1e 0x169c2f585d70e9a 0x22fc3fe86a10b06) (w 0x1dec3db85891276 0x88c0b1828a8087 0x6b40d380d0861b 0xabc09582bf061a)) (q (w 0x175c481891712a2 0x209e2c185a70bd6 0x161444bc42913a1 0x3ac07880d0915f) (w 0x6bc4a0828b0522 0x250612685830bd6 0x27cc2cf81a71199 0xaec4a084570cb2)))) (q (q (q (w 0x1c8c3d584a7115e 0x78c0f485830bd6 0x1eba457c24d104e 0x93441388af03d6) (w 0x10c3d9853d101a 0x1d943da8847112a 0x1edc2c4877b0e9a 0x1e5c34c837e8087)) (q (w 0x21ca29ec0750116 0x69c2c885990452 0x8940d7880d835a 0x4ac29e821f0446) (w 0x1edc39187ab0f1e 0x9e613c877a904f 0x88c439c28302d5 0x254413c87970116))) (q (q (w 0x169448b874d104e 0x240c2eb88191216 0x1d942c485830b4e 0x8ba13cc77b0f6e) (w 0x176c0e384bf098a 0x145c2ca82890ada 0x143c042807b02c6 0x176e0d7821d0446)) (q (w 0x209411182251019 0x1eb41e087970116 0xabc09582410bb6 0x1c8c3d5878f0566) (w 0x1ebc3db89030b12 0xa2415182dc8783 0x16640bf81c705c2 0x21403d85910d8e))))))) (q (q (q (q (q (q (w 0x874111822500fe 0x1d9439187ab0f1e 0x1fc43989508bb7 0x69c2cc85910256) (w 0xafc37f85db035a 0x9e41e082b70582 0x169c35088bf1206 0x245c2d285d70bd6)) (q (w 0x20642c187fd1276 0x1d9439187ab0f1e 0x1edc2c4877b0e9a 0xf060938a1e84f3) (w 0x7ac3d781e10281 0x5062c487fd0d42 0xb842cc8225127d 0x3c40b682a30b22))) (q (q (w 0x5ac0b386e501d6 0x1c8c3d5878f1056 0x1e5c34c84ba8bb7 0xaec15585db0116) (w 0x242c2eb8141056e 0x1d9440c85830b4a 0x7a40f087b70b12 0x9e40f587af03c6)) (q (w 0x16620a0c74d0ef6 0xafc0d681a70782 0x25441578903061a 0x160c2d385eb0bae) (w 0x9a444b856e84f3 0x71c07883c10b32 0x175c466828b0442 0x78c3fe86a10bd6)))) (q (q (q (w 0x1eac391824d04f2 0x160c2d388bd0f1e 0x19644948502901b 0x6b4290873f0b36) (w 0x49c29e880d035e 0x17ac40c890b117a 0x211c44a85830b4e 0x7ac3d781e303d2)) (q (w 0x1c8c2c4824d04f2 0x12e2281c78f0f56 0x8f4118881109d2 0x1a640bf828d05c2) (w 0x86c3cb86c7119a 0x176c03a808b00f6 0xb0415d82ab0dfe 0x78c3d78503056e))) (q (q (w 0x9e40f081eb03d2 0x169448585d70bd6 0x1ecc12688190b06 0x1e3c2c480430282) (w 0x1d343b287230f56 0x28aa021c77b0f6e 0x1164235414181d6 0x140e119896689d3)) (q (w 0x6aa290c1eb1191 0x92c44f859d07f6 0xfee0ea87b08357 0x21ac3d782410a41) (w 0x268c3d8453d928e 0x141c51d850a8bb7 0x1ede34984570d33 0x20362cc859f0b8a))))) (q (q (q (q (w 0x209e28788a308e5 0xe9c2cd81e9147d 0x141c285851b015e 0x21ce308893b114e) (w 0x1ea42578443118d 0x1bfa099c133009a 0x228e1668897823a 0x225e170817d112d)) (q (w 0xa3414986e51146 0x88c11281630512 0x6bc457c2b3043a 0x11ec23e85da918f) (w 0x6c110846d044a 0x8944d145db8026 0x11f400b87b10442 0x1164235846f08f6))) (q (q (w 0x176c14489f30cb2 0x231c0f481e30356 0x1c8c3d5878f0f5e 0x7ac45741ab835e) (w 0xa3c2ed88a0915f 0xa1414581e903c6 0x1eac3c782af0e22 0x6aa2edc1af0e46)) (q (w 0x22bc3d785db049a 0x21042eb85eb11ae 0x24ec2c1884706c6 0xb1c52141ab835e) (w 0x228c146889686c7 0x8740b182250512 0x20da2edc2b30446 0x25643d481bb0762)))) (q (q (q (w 0xca417a8725082a 0x12d425d895309b2 0x1b942ed81e1055a 0x1ccc1cb85170bfe) (w 0x9044c785150a1e 0x211c3fa88191216 0x21042eb88af0f5e 0x1eb42c185eb1276)) (q (w 0x16620ddc58d0356 0x78c2edc28f0282 0x1c44142828b03d2 0x1eac3c781bb055e) (w 0x17ac49d88410e46 0x209a0ddc58d0b06 0x6943d6824104fe 0x11ec27987b084ff))) (q (q (w 0x12d423988b5097a 0x1ebc0f082170bff 0x69413f8521055e 0x21040d587ad0376) (w 0x19fc42387f51276 0xa2a0ddc58d0ffa 0x1eac3c788cd0bb6 0x176e12687110e46)) (q (w 0x65c22b851d0a0d 0x49c2cd46e58cae 0x78c2ed81ad0dca 0x1484157871103d2) (w 0x6ec3d9824d117a 0x160c42088a70bd6 0x1eac3c781ab1276 0x1d343b2877b0e46)))))) (q (q (q (q (q (w 0x6ae3da858d0086 0x6ee112822907f5 0x11f43d882391345 0x134420d43fb88f6) (w 0xfec3d883630e4a 0x8cc4d1436388fa 0x11ec23e83630f62 0x74c183879686c7)) (q (w 0x2263a680110112 0x104041898b1079 0x8740dd8089113e 0x1c8c3d5878f0446) (w 0xbd43a687650ef6 0x10c0e282410e66 0x28944ee84ba8083 0x148415787af03c2))) (q (q (w 0x210429e87b3049a 0x1ec42c787651276 0x1dec3a68043003e 0x1fc2cd40838356) (w 0x6ae0cb8089810a 0x6ee0fe81e30439 0x1ed42c6890f0aa1 0x177403c822e87f7)) (q (w 0x11f424185bf113e 0x1e3c144801307f6 0x1ed40d787230f56 0x6aa03cc2430482) (w 0x1c8c3d5878f0522 0x88c10e80790357 0x1ed4121824b054e 0x1e60d781bb0fea)))) (q (q (q (w 0x1404253836309d1 0x25440b1822286c7 0xd8c3d781eb07f7 0xa1414589f30cb2) (w 0x17ac46b81bb00f2 0x16342c188470bae 0x6bc39187ab0f6a 0x14340d089fc80f3)) (q (w 0xdac4a384e510d6 0xd8e29689c11482 0x10c3bd8079003e 0x1d343b28083056e) (w 0x160c2eb83fa80f3 0xfec0f4814087f7 0xa2c388828f0b32 0x17ac0dd88cd0837))) (q (q (w 0x1ed42c685830bae 0x93439187ab0f1e 0x19dc306830289d3 0x11b426683890722) (w 0x38414b453d8b1e 0x11fc2e080470be2 0x6bc11080130a7a 0x86445b40e184ce)) (q (w 0xfec0f580e1044a 0x19fc0dd88cd0516 0x16942eb85eb11ae 0x20642c188470ffa) (w 0x152c00f87b10b1e 0x1e43d9824d09d2 0x1c8c3d5878f035e 0x159c3a687650ef6))))) (q (q (q (q (w 0x105203cc0830086 0x10444f87a90092 0x145c1cb85510392 0x1eac3c7850f0a2a) (w 0x1fd440c890b0e46 0x4c10e8241108e 0x88c3b285eb0512 0x1dec2c185d70e9a)) (q (w 0x227c28b8a368083 0x12c425e80490afa 0x22432b40e193ca 0x1ebc07082198346) (w 0x6ac14480130082 0xaa41538223043a 0x1eac3c782430496 0x24ec45f82b70e46))) (q (q (w 0x6ec42387f50bd6 0x1ed42c685830bae 0x1e43d684e90f66 0x1dec3b2874d0106) (w 0x106c14240418086 0x1eac3c781bb0082 0x20c3a687650e46 0x16342c185eb0bae)) (q (w 0x2462020c77b0f6a 0x209425789e50092 0x15fa070c1fd0402 0x217417a81ab8a66) (w 0x256409787a9038a 0x154427884ce854f 0x15f42ce85170cf6 0x12c425e835d009a)))) (q (q (q (w 0x1bfa20dc56713ca 0x106a091c1230266 0x2094070859d134a 0x1e3c14381630156) (w 0x4ce15b81230e46 0x1c8c3c7812701c1 0x180c09082c281c3 0x16642e08591050f)) (q (w 0x4cc14780e10837 0x254415387af0246 0x159c39187ab0f1e 0x24ec45f87ad056e) (w 0x1fd42c185eb0bae 0x1eba070c501108e 0x7840f582170bfe 0x1fd43d6827f01c2))) (q (q (w 0x6943fe867f108e 0x166a070c1a7035a 0x87c0fe86e50256 0x1eac3c781630156) (w 0x175c49d88a70e46 0x163412689510b06 0x1e5c22189708267 0x1bfc097808b0f52)) (q (w 0x46c0fe82bd043e 0x48428d83a684ff 0xb0c283850b024a 0x184432c860308ae) (w 0x9fc37289f30b82 0x129c0998a31141a 0x229c2b387230f56 0x25442c185d71276)))))))) (q (q (q (q (q (q (q (w 0x2862090c58d049a 0x9ac353850907ea 0x16440fe862f0b32 0x58c05588250b3a) (w 0x1c8c3d5878f0dea 0x17ac2eb893b114e 0x2ae126858d0b06 0xca44ac89a11469)) (q (w 0x80415e84af0dfe 0x48c055828f0836 0x1e3c4a881210f5e 0xadc2b387230f56) (w 0x163449d88bf0f5a 0x167a055c7b3049a 0x115c28486590a3a 0x229c3728873015e))) (q (q (w 0x1b942cd816b1276 0x7a40f182ab0436 0x1ecc12680ab03d6 0x6940d681a701c2) (w 0x24ec2d288a70082 0x1e3c3da858d1032 0x1d943bd87230f56 0x1e404180430e9a)) (q (w 0x93443587b28083 0xd8a055c7650482 0x10c00f8083056e 0x19643db40e18082) (w 0x13340a086768243 0x4842cf81c70396 0x99c1fd81eb03d2 0x1e3c0dd82850516)))) (q (q (q (w 0x24ec45387230f56 0x19fc2c185eb0bae 0xb82092c58f0ffa 0x1b1c16e82a30302) (w 0x58c10f8225045a 0x1c8c3c7873e8267 0x13cc18c848a8377 0x34213fc1fd0402)) (q (w 0x48c13f85c1050e 0x19ac34981210d32 0x4cc51882670376 0x1d9439187ab12a2) (w 0x1ec42a582b70ace 0x160c2eb88a7003e 0x22fc05587fd0cfe 0x2bc37a40d19276))) (q (q (w 0x115c32c859d04ce 0x203413585070a12 0x3440f581e903c6 0x1ecc09281ad034e) (w 0x229c2f580ab01c2 0x1eac3c7893b0b06 0x159c3b2877b0e46 0x1d3403c854b0106)) (q (w 0x10400f87b10b1e 0xf342d740418086 0x1e640d821e8087 0x212c217812f0d3d) (w 0x83c25c4083825e 0x13844f040ab8406 0xaba068c4fb09fa 0x1ac05240e183d6))))) (q (q (q (q (w 0x15541df85288243 0x269c26741238aa2 0x4ce29d8332824b 0x6ee49d88bf0961) (w 0x2854257428588aa 0xa9e1ef897a850f 0x56a083c1070141 0x1c7412b436380d6)) (q (w 0x5a440d8222877f 0xb8c17383e887eb 0x61c05883be87f7 0x3d442b8630877f) (w 0x122e11d8a0e8837 0x1336108820b09f1 0x1c22270c07b0d6d 0xc8420144e9872a))) (q (q (w 0x100e2b0855f079a 0x50a27cc08b02d1 0x2c4044143891e 0x242c1ee84108a37) (w 0x14760d7885a87bb 0x23f440c83dd1241 0x18e420683e487bb 0x103640c88fd1242)) (q (w 0x14a617a849f105d 0x14f636b842f0d91 0xf722a8c3d70c79 0xaac10f43dd825e) (w 0x16be24785628aab 0x16fe3d480f50ecd 0x104a090c2350241 0x10b449d886f06b2)))) (q (q (q (w 0x1706035815886b3 0x2a22edc037013d 0x9cc03845dd8212 0x180e097875e8bff) (w 0x55a2e0c2d10b81 0x1c82308c0d3059e 0x1f6a31ec137026a 0x16ac07c467b9166)) (q (w 0x16ae1c389ae81f3 0x45a349c23b0d55 0x17941454699805a 0x1a7e12689268bcb) (w 0x1e12363c037021d 0x6bc1f046ff8712 0x1e7c25f87a087c3 0x1bfe37f87788e23))) (q (q (w 0x2c003800d0ca9 0x9341d0850a8cab 0x1f7421787bc8e3b 0x1c961c487a28e47) (w 0x182a3a6c863052d 0x13bc1f347658736 0x7ac30d44ef87ca 0xc40ae84108c37)) (q (w 0x80c28d47978742 0x1bea3d6c1d90f53 0x6bc1e847b782e6 0x203616585429013) (w 0x1f743ec801f0fb5 0x1c40068a269037 0x5cc0bb86b6904f 0x68416383328d6f)))))) (q (q (q (q (q (w 0x1c3408e8892906f 0x1f8a3f4c7890fd2 0x1f62425c58f0b12 0x1de242dc78503d6) (w 0x7ac2fb48638116 0x21ce43d87848bef 0x103243dc173123d 0x1ca2073c3f301ce)) (q (w 0x1036006800b000e 0x1b660ba81730db1 0x1e22394c9651241 0x1b02449c7c3025e) (w 0x5d435a489780f6 0x7040dc46b582ee 0x5fc11882e08373 0x228e16286069143))) (q (q (w 0x22be16482c50819 0x1ca2459c9610f39 0xf0c02d472992ae 0x20360d0880c80b7) (w 0x228245bc4d1090d 0x4bc3e248a18592 0x4bc36048c78f16 0x5a40b2807b0d92)) (q (w 0x1fa63f487da9193 0x1f7220fc137083d 0x13fa487c78b03d6 0x62a27fc4df0466) (w 0x1e620c5c00b000e 0x5940458863025e 0x18cc199491782d2 0x18ce16589f48667)))) (q (q (q (w 0x1cda48cc17f02ad 0x16a49fc4fb06ce 0x35c34b838d0722 0x16e23e87fd11fa) (w 0x47e37d811f0ef9 0x1c024a0c3890f3d 0x25124b0c91f0fe6 0x8c40524971897e)) (q (w 0x6360c684ba92f7 0x2602414c829043d 0x262e1798343087a 0x1ec637683f30f61) (w 0x1dea4d1ca090f5d 0x17ba4d3c6e107e6 0x60c49445ef8426 0x203600f880c9253))) (q (q (w 0x150a2c5c58b1391 0x118409245438342 0x6460c8827e824b 0x262a13fc187113d) (w 0x1624041489f9386 0x826104851a8107 0x21742bf83af00a5 0x216c11686ce80a7)) (q (w 0xb14170498b83d6 0xfee1fd878e9377 0x162e2c586810d35 0x13a340c3f10ef5) (w 0x1e2200ec46b003a 0x8dc170404f8d02 0x29c0a680a28d03 0x183e046860e829b))))) (q (q (q (q (w 0x54a34dc1370981 0x110c210477b82f6 0x61c0c4850a9393 0x27460bd80a4939f) (w 0xbd2030c0610fe1 0xd9c25146bb8d76 0x1fc639b837b05de 0x277606280c70a29)) (q (w 0x6f23b2c3a50ec9 0x11dc19388830046 0x8cc28d40238922 0xbcc1d58906864f) (w 0xd5600183549107 0x284053820d00e5 0x11cc0e68a0e80e7 0x10420e6c901091e))) (q (q (w 0x8dc054420d825e 0x14c426d4411806e 0x6bc2ea822289b7 0x20e42080828bab) (w 0xad2007c07d001d 0x16343d2407d9086 0x14962c685249087 0x1f0a33dc58d0cf5)) (q (w 0x6bc35f49018b1a 0x16243d349e18d9a 0x1e7c38884ac93e7 0x6bc3b747118f4e) (w 0x5d437049f58fa2 0x27f608181528dc3 0x1f9a193c239064d 0x163c2c487df003e)))) (q (q (q (w 0x27b614d89ec9413 0x126c15085470ad1 0x198a2a3c01f033e 0xe043624a0d8bea) (w 0x6bc2f24a1580ea 0x34611980d09433 0x123250fc85107d1 0x18520b2c1650fe6)) (q (w 0xbd21fbc3f707f2 0x12644f8436786ce 0x59a1fcc5630ac2 0x37c2ce448d823a) (w 0x1ec03c816881bf 0xeec059860a80f3 0x8760e1821c8fe7 0x83e1a8820f1229))) (q (q (w 0xb140a488c30c0d 0x8dc30348c38592 0x40c069809f1142 0xc42c41018202) (w 0x216614c86068207 0x1f4a4f8c3810e49 0x26c425e84770b16 0x9f428b83cf0a82)) (q (w 0x1f941f5863504ba 0x181c14c805f0232 0x89411e82370fbe 0x52c036806b1186) (w 0x21620a5c70b028a 0x52c1708541853e 0xbc46180a100d6 0x1944013802d0042))))))) (q (q (q (q (q (q (w 0x1b4c37780bf0206 0x271c30340218e16 0x1ac2a082e1058a 0xbd418d89f0805f) (w 0xb142038919079a 0x2743ef860701a6 0x1504017823d046e 0xbe385806b00da)) (q (w 0xb1430382370bb5 0xbc08081530592 0x16ec0b5402f8e16 0x10843e0812f0143) (w 0x1440a886510186 0x1f9c01b85890152 0x1e1c16282cd0c0e 0x9c03a80dd05c2))) (q (q (w 0x34c0e840518a82 0x14404c82370c0e 0xb244fe88a080a3 0x84017805100d6) (w 0x5cc37786d30e16 0x860b6817502ee 0xb2445085dd02a5 0x181a017c23100d6)) (q (w 0x14601780d30822 0x43c0a980371145 0x146017854100a2 0x34c0a786810c0d) (w 0x26ec30341018a82 0x4040878037013a 0xbe017854100a2 0x5dc0b986d30e16)))) (q (q (q (w 0x43a028c02102da 0x5240a282e1013a 0x26cc1bf87248203 0xbdc1f341038136) (w 0x16d4194884f06f6 0x15c0b5868f0126 0xfc408d80a500ea 0xed43e087b301ea)) (q (w 0x10a405480330072 0xa8c3f285dd02b6 0x8c403582c91142 0x181a049c7870ee2) (w 0x150416281470d8e 0x56c01c8102828f 0x181c069810f0226 0xb8411e82370fbe))) (q (q (w 0x24c2a08101028e 0x5dc0b986d30e16 0x86028802102da 0x8601081750ddd) (w 0x23c2028c1eb12a1 0x8b43f540938636 0x163450487e48203 0x51e1d088fe8207)) (q (w 0x52e126811d0835 0x17ba0b5c3a10829 0x1561bf80a300aa 0x248c17a83510b85) (w 0x8b642883e483a3 0x1cdc48d8355119d 0x6bc126868686ab 0x8040fd82b28a83))))) (q (q (q (q (w 0x806126828a83f7 0x1502159c52d0a19 0x123c351458b88aa 0x45c0168a2e8b87) (w 0xa9401b81df0232 0x1d7a016c49b0476 0x8ee4a187810a3a 0x5964b081650ef9)) (q (w 0x11a224dc0cf0231 0x18e41f442fb85f6 0x181e445893a8bb7 0x18d60c281890961) (w 0x29c0a280270221 0x2522088c0330152 0x51625f85870ffa 0x1fb2014c029037d))) (q (q (w 0x6fe1bf8381067a 0xe02099c1a10265 0xeca1a6c475069a 0x10661e38419018e) (w 0x884111898b10e5 0xee4024860a88eb 0xd6432086a9015e 0x16940b380131216)) (q (w 0xc5c08e89211032 0xfbc30a40af91fa 0xbf449b431787da 0xe3c1c988648c17) (w 0x2d42df83e6871f 0x1dc4010833a8ca3 0x1efc09787848d03 0x8442bc890c8d0f)))) (q (q (q (w 0x1a3e2fa85828af3 0x1bd2369c24d12a1 0x2732392c3e7109a 0x49c1f4859d0772) (w 0x184c07a808500fe 0x643408631129a 0x160c42788130ee2 0x8439c8795108e)) (q (w 0x1ecc1c082f70f0e 0xfa41dc83a88c27 0x1684423468187ce 0x16bc23d87d3035e) (w 0xfac50582a3111a 0x1f922d0c0190ee2 0x168608185a107e2 0x7520e8c4d303a1))) (q (q (w 0x75645a88b70406 0x12d201dc03b0145 0x1602101c581040a 0x16ec41142058426) (w 0x1ce607a87b28e6f 0x1dc4081802112ae 0xbc4dc47958032 0x474377870b02fa)) (q (w 0x59c41580dd0236 0x204c3b88021110e 0x184a017c1030b06 0x1e8c3ef802f00ea) (w 0xbe08187870f2a 0x1ecc17b85a11299 0x1e8c3b880750702 0xbe01781030f2a)))))) (q (q (q (q (q (w 0xbc0108739110d 0x2752010c7710206 0x1ec414402f82f6 0x44c19188d88207) (w 0x237c2b145a1821e 0xdda309c55f0a72 0x60405446ef8116 0x3d450f833a8e17)) (q (w 0xc1618283e48e73 0xf923b8c1750dd1 0x211c42788fd06ca 0x13be1c684ee86cb) (w 0x2da2b5c3690ad5 0x7c4f940b783ba 0x10bc1ee47879086 0x1e8e29683328f2b))) (q (q (w 0x40a3d9c58d0da9 0x10fc4ff4103823a 0x1f4e21f83ae8f83 0x14423efc3f108a5) (w 0xb823f3c5330756 0x1fae0c08237053e 0x227a3f6c58912f9 0x5ec0884829838a)) (q (w 0x39e0ba80e68223 0x24f22c3c58712e1 0x5ec01648438b12 0x1fce17387f2805b) (w 0x1a3b2c2e70ec9 0x270242cc29f0532 0x2082439c57f06d6 0x19b41114821857e)))) (q (q (q (w 0xb1c13b488b895e 0x1c651e807084ef 0x134c27d87ad09ed 0x60401e47ad92a6) (w 0x8ba01ec1150226 0x4bc3bc41158716 0x10c4057489f8f32 0x228e1e78548815f)) (q (w 0x1e8245ac42f0f4d 0x22d43cc48b78116 0x200c3068664916b 0x12cc10484ba9187) (w 0x12ce1a5869a8413 0x1a6e145884d07d1 0x2aa426c9e71119 0x3a437440ab9366))) (q (q (w 0x1ba64de83e50ed6 0x114a46fc5310eb1 0x30412e45ab8b56 0x243614c82e091e3) (w 0x120208fc8db023d 0x180c3b348db83d6 0x1054254871c8c07 0x210443788a7056a)) (q (w 0x47c0b283a10b66 0x1bec12687070e02 0x7600e84688953 0xe8401888710c81) (w 0x3be07788fa88d3 0x19060e581c308d5 0x742101c4d90405 0x16ec24641d185e6))))) (q (q (q (q (w 0x25435b84e900f6 0x11140d544e99096 0x11162c489448357 0x16ee3c184550f01) (w 0x205237dc9c50ed9 0x24c17a471d83d6 0x173c0f8409392fe 0x173e28c887c83e3)) (q (w 0x196e32d89ef05e9 0x21be1d0812f0829 0x1ee43e585050f55 0x1b42282c46308ba) (w 0x9c41c47ab80f6 0x1f0c32586f08f97 0x21ca325c7b50fca 0xcfc41e47b58a5a))) (q (q (w 0x8541b581588fcb 0x162440d421580de 0x184031481b8b1a 0x234407834100ce) (w 0xc940ee84a480c3 0x19e30b86e480c7 0x7ac41288150431 0x2242ea81a28433)) (q (w 0x8ac2cc81970b8a 0x7ac4aa82190452 0xd064fc84728433 0x8d611a806b13a1) (w 0x171616282c90019 0x215a372c3f10fd9 0xa4e07289690526 0xa1a3f6c3bd0751)))) (q (q (q (w 0xa1e35788870ce2 0xfda407c329007d 0xe7c28540df81be 0x19e42c885a90492) (w 0x13c426781250cee 0x12400b81ff0392 0xf441118647062a 0x1abc33085830bae)) (q (w 0x6ec1ae893b114e 0x14640a2412588aa 0x92634889f6828b 0x21921cfc9c30eb5) (w 0x821fbc42b085a 0x110c41844cf928e 0x9e60f5827889e3 0x934121824b0431))) (q (q (w 0x1abc13c85d70ce2 0x7c37642198b06 0x1bcc2c6858f0de2 0x99c2cc45a98b12) (w 0x20e04180208cef 0x1eac3b789f50bc9 0x1dba33cc0190b1e 0x5dc36a46ed8b1e)) (q (w 0x1bce14d827c8de3 0x225a418c58f0f7d 0x13844908887023a 0x163c42d44e1910e) (w 0x19ee00c867b003e 0x243a40dc58f1035 0x1d0a33dc67b0b12 0x16243eb47438b12))))))))) (q (q (q (q (q (q (q (q (w 0x215e2c486d69073 0x1fbe40a87ef1011 0x1fba42dc5890ee9 0x3d442d487391ca) (w 0x20ec145804110fb 0x216c40a81af0ba6 0xa6c1398a211072 0x8941208a030e86)) (q (w 0x16a244bc2330472 0x15f426e80e50b42 0x8cc11c82df00e2 0x9cc06e801f10ee) (w 0x1c633d889704e2 0x1c2472c0f510ed 0x225c00f852504da 0x1c611c82330cf6))) (q (q (w 0x19ec36a86f100f1 0x225c038858d003e 0x1c6112823d0cf6 0x5c408140799096) (w 0x96c3d187e08207 0x1c403c833304e6 0x1e6064850c80e3 0x96c12c81718a5a)) (q (w 0x962199c7e10266 0x28b42ff407980f2 0x14cc17a84fb09be 0x1e6199807100f2) (w 0x105c17e837b0f0d 0x1040c980f50d36 0x21fc28681af072e 0xbc427e8491063a)))) (q (q (q (w 0x1e41398a3d0cfa 0x21dc038824110ea 0x202203cc333003e 0x21fc23d81af141a) (w 0x9ce43b895909fa 0x16d4149884f0c95 0x12a408f85a9140a 0x21744d0803d02ca)) (q (w 0x5b402080f504e6 0x141708043037a 0x67c1368271147a 0x8412d825d11e2) (w 0xccc00f887700f2 0x10e03882411036 0x1e623d881d08d9 0x28640b2c0f50081))) (q (q (w 0x90433d81cd1072 0x10c42d8a031096 0x11b432e84ae84bb 0x20e417b8329035e) (w 0xe041bf84bd08f6 0x215c27d88ab122a 0x1d4045807b13e6 0x206c501885b04ba)) (q (w 0x10c038867b1096 0x1c611c800c8087 0x28c1ec891b1429 0x15e42ba85ef0d76) (w 0x13f427d849d03ba 0x32405d80710d56 0x9d429280050012 0x9bc16682cb003e))))) (q (q (q (q (w 0x1d0a038c0750086 0x8f424584fb0422 0x28e501807b10ae 0x1c6021826f00e2) (w 0x102064c58d0f11 0xabc2fe85a50676 0x90402182b70cf6 0x1adc14f86c68423)) (q (w 0x324108816d0db2 0x149443b80c10176 0xb34165801f04ea 0x2ee038804304de) (w 0xb4c0d784cd1071 0x216c50182b70bee 0x9762c4878a8423 0xb2441c844b0e85))) (q (q (w 0x9742fb8211035e 0x90403880bb10b6 0x206c021826f056e 0x9d40b8825a80e3) (w 0x1c413787e11096 0xc3415a40438086 0x1c62eb85eb0b4e 0x19d41e888990959)) (q (w 0x97412680710cc6 0x206c33d802108aa 0x1d0a05dc85b035e 0x283c298817181a2) (w 0x280c021850f0e66 0x1c3a05dc0bb0423 0x394440425b8b12 0x82136c5a90d6a)))) (q (q (q (w 0x1bcc28b85310b16 0x40c12d826d01a6 0x215c3a1807b04ba 0x89411c823d0466) (w 0x10c33d81af0176 0x2ee42d8a031036 0x21a412682110041 0x96c020811d01ea)) (q (w 0xadc0d782c504ba 0x73441c80bb05ae 0xf42081ca0310b6 0x84427e802108f6) (w 0x88c2e988d705ae 0x6bc05d81030146 0x206c50181cd1072 0x12b2051c67b10b6))) (q (q (w 0x16b420640bb934a 0x14540104103905e 0xb1c29f857e8423 0x137c26e852505ea) (w 0x82c292426d803e 0x7c2c084fb0d06 0xc1c1a684fc8417 0x82c136826f8922)) (q (w 0x115401042718896 0x149425e8277095a 0x7c11c82330416 0x11b429b888a8417) (w 0x13f427d847b097a 0x174c45f88d70416 0x21fc0d782230ba2 0x21dc40d867b04e2)))))) (q (q (q (q (q (w 0x82e3c380a3003e 0x7c4c686830a49 0x1ecc03d820a84e7 0x9ca13ac0a3003e) (w 0x9c443f426d84da 0x15fc01085170d12 0x12f443b881b04ee 0x1e1c11e84fb0192)) (q (w 0x9d405182c7003e 0x29c0bf805484e3 0x14940ee820b00ea 0x22ac27d84df04e2) (w 0x28c00f8275047a 0x265440440558f0e 0x1c403d86630f66 0x21dc12681af1432))) (q (q (w 0xe84485820c83bb 0x240430d80410bfa 0x82c137885c8417 0x7c43b824d0852) (w 0xc541ae88ac8417 0x12c4283850b08be 0x1a34404846f095a 0x3d407886630cea)) (q (w 0x6bc22a81dd00e2 0x21dc126820b10fe 0x19ec0648787003e 0x28c00f80551036) (w 0x15cc0c7852480e3 0x8400f850f131e 0x154051804300e2 0x143c2b984fa80e3)))) (q (q (q (w 0x1ec3d940c98472 0x88c404847b1156 0x19d433785d711ae 0x21fc0d78455095a) (w 0x21dc40d84bd0896 0x1c40648021003e 0x19ec02180a300aa 0x28ca02ac0710d4a)) (q (w 0x137411c80430e66 0x21fa038c0a30d4a 0x19b425640c98d56 0x7760d784550446) (w 0x1c4010808b0192 0x19ec11c86a5097a 0x7c43b881b00aa 0x23941f440718146))) (q (q (w 0x149429a8513072e 0xbf41f0847b09fe 0x174c42788d70082 0x6bc0ee82230042) (w 0x154021867b10fe 0x7c03888771036 0x12444eb40c98146 0xdda0eec0c900e2)) (q (w 0x19cc0d286271336 0x82e19884af1116 0x240442e880d04d9 0x15433d85010416) (w 0x1c4051801f1036 0x21d2064c0c903ba 0x263c17a85250466 0x324010801f0e66))))) (q (q (q (q (w 0x28c038804303ba 0x8f41c587b280e3 0x13ec0518055003e 0x1540458071097a) (w 0x1c62c7878480ab 0xaba051c58f0e11 0x163c32a40c984fe 0x4ce163813283bb)) (q (w 0x772105c58f0f55 0x21ca11cc231046e 0x2442a0828d0a2e 0x12c425682e509da) (w 0x1fbc2e8845f117e 0x2462a5881508aa 0x1e82136c58f0fa1 0x138c0ee426f8b1e))) (q (q (w 0x256424b89a105ea 0x19e41fa81a508e6 0x19ec3a3817f0416 0x9c60b680550266) (w 0x28c460811d00f9 0x93433d80e504e2 0x9c602a80710042 0x82c08e807d0919)) (q (w 0x16a40be81810146 0x93433d816d04e2 0x1f602a80710042 0x47441884430145) (w 0x77415a861b0eaa 0xd042e884971082 0x244105826d043e 0x4cc33d82250472)))) (q (q (q (w 0x1540388021049a 0x110c10284f08123 0x186c051811b1062 0x169442088c1056a) (w 0x39437a85e90bc6 0xa8415181dd0b52 0x1f404882e1051a 0x4cc33d8021049a)) (q (w 0x10c435805500e2 0x154376407d9036 0x194203ec07d0123 0x1a8c02082f70f82) (w 0xfac1ff89e708e2 0x4ce01086b1092e 0x9b422a88d31011 0x225446085a90266))) (q (q (w 0x17e433085a50c72 0x93415785fb0bfa 0x28c150886b0042 0x19ec40d807103ba) (w 0xb2c15b80550086 0x24403e82cd058e 0x1f643580208087 0x1f82048c535106d)) (q (w 0x15442580550086 0xae412382b08087 0x88444883e080ab 0x18ec31b85d70cc2) (w 0x1ea425a4133835e 0x15cc2bb82e103b2 0x1584021884b0a76 0x8e62698986840b))))))) (q (q (q (q (q (q (w 0xf4c102849905ea 0x121a102c5610086 0x63c3a142718342 0x15a4021801f04e2) (w 0x1d0c4f682f484e7 0x9cc26a84d304eb 0x10c00f85690932 0x7740ec82e084e7)) (q (w 0x212c02184d90aea 0xb3405b81dc84ef 0x14e413b85810596 0x814139884b0a76) (w 0x2de151888d0ac2 0x10c4f384d7090d 0x2ac17042059096 0x135c10282cb0b02))) (q (q (w 0xa8c021884b13ce 0xf9a055c0b707fe 0x20e2099c2fd0266 0x27cc045813306a2) (w 0x279c07a84d303a2 0x104055801f10b6 0x2ae02180b707d6 0x214c4f982fd1071)) (q (w 0x279c08e81d1122a 0x7c12e825b10fa 0x5f416f816d0086 0x2de02083eb0156) (w 0x217401084691061 0x3d450b87b50852 0x212c03880a313ce 0xffc02080b70dda)))) (q (q (q (w 0x5f416c804307d6 0x127c0ee40b78156 0x12d44a984d905ea 0x93442082b503c2) (w 0x47424680210b66 0x28c19b85c70a72 0x1bb442580710416 0x5f40c0816d0086)) (q (w 0x2dc2b0888d0156 0x262413a41338546 0x168c11181e112a6 0x1ec24681af0b6e) (w 0x97442b825b1072 0x15a42d7849910b6 0x2dc4468133003e 0x2ac0b6818102fa))) (q (q (w 0x278a055c0430546 0x2de00f89df13da 0x10c05b85030e85 0x5c2099c01f0ad2) (w 0xbcc00f856904e2 0x4ce021813309a6 0x285a0b8c2d511d5 0xcdc0ee82cb130e)) (q (w 0x276435884d702e2 0x5c6099884b0086 0x14e44f6863303b9 0x27640b8849505ea) (w 0x4cc42580430d62 0x23cc14d81dc82e3 0x212c02186330ac2 0x202c101852883a3))))) (q (q (q (q (w 0xf8441884431052 0x14241cb80410742 0x230405189470042 0x178c33085a5114e) (w 0x10c14585e70bd2 0x2ac2d480e500e2 0x5c413681af11c6 0x74429d85170dda)) (q (w 0x81623d81331096 0x10a422186a91061 0x77405183290406 0x242c15088c10412) (w 0x8142f485630b4a 0x14b4010824d0516 0x9b40d781d10a76 0x212c03880e502e2))) (q (q (w 0x16a402181330dda 0xcd433c41338156 0x1ea410383231432 0x82425a89b303c2) (w 0x16a437680e508ca 0xb2c02184d90b02 0x9b20b8c84b03ba 0x84126817113ae)) (q (w 0x77431985570a5a 0x1c442581330086 0x23620b8c0ab0dda 0x15f42bf832109ae) (w 0xa6c163853b0abe 0x100c2b9848683a3 0x5c4150819d0156 0x10c099884b03a2)))) (q (q (q (w 0x786243804283bb 0xbf41cb880b04dd 0xc41f389971062 0x6bc14585e90c72) (w 0x184c020847104da 0x8412681e109ae 0x1c41f585570a5a 0x2ac2d486ed01ca)) (q (w 0x7440b882a1033a 0x77402181331096 0x934419802083c3 0x4741e288690482) (w 0x9b405182f5035e 0x125c15b82cd09ae 0x157c2bf857b0642 0x5c415081dd03c2))) (q (q (w 0x212c03880e503a2 0x2ac2d480430dda 0x16243e240718266 0xf8401887871266) (w 0x179c2f486610c72 0x11ec19081af0516 0xa6c510855f1072 0x842a3824d0e86)) (q (w 0x216c072825d07d6 0x135405585a9003e 0x10c03881330082 0x1ad2051c0430eb2) (w 0x121a0b8c16d1396 0x10c05184b50cbe 0x11dc41c40a380e2 0x285444081a5035e)))))) (q (q (q (q (q (w 0xb5c11e831b02e2 0x134c27e82f5044a 0x156c1e7855709ee 0x7c42d80e50146) (w 0x2ac2d4813300e2 0x7543f040718086 0x6402180711406 0x12940ed81188087)) (q (w 0x22c2dc407180c6 0x10c4ab40a38086 0x61c0c185e48157 0xed420f40e5830a) (w 0x3c39041338696 0x93410d868e801f 0xaba0b8c0430da6 0x86c33585990322))) (q (q (w 0x1cfc1e081c3035e 0x5940b886f50516 0x1e343cd871f0f42 0x152c12f808b010a) (w 0x1ff433f84e7049a 0x169c423883b10c6 0x8411e80430b06 0x14c401041918d8a)) (q (w 0x76e287802083a3 0x820eec50d0041 0x14042a241e18a22 0x81602184528407) (w 0x153a103c0430aa5 0xeac01042098086 0x96e1d880208417 0x13ca12ec0430ae1)))) (q (q (q (w 0x10c2b6425f8086 0x9be021856e84db 0x221a139c52f0041 0x10c47e42758086) (w 0xa4e477802084ef 0x182214dc8670041 0x10c4a642b58086 0xb1e28089848573)) (q (w 0x1a9a165c0430ff9 0x10c4cf42d78086 0xb7e021858285b3 0x24ea18dc043108d) (w 0x10c40c43238086 0xcce02186ae8663 0x8219ac0431369 0x1ccc01043378e5e))) (q (q (w 0x1a603480208683 0xd4a1a6c0431241 0x14044c043538a02 0x64e0c9802086ef) (w 0xeba1d5c5011361 0x4fc01043af8a02 0xec63fd8020827f 0x20121f0c75b0041)) (q (w 0x10c21243e98086 0xb6e16d802087eb 0x821ffc5010a85 0x10c4934403902e) (w 0x107e0218750882f 0x82212c0430a41 0x171c010444b9482 0x48e021812288a7))))) (q (q (q (q (w 0x191a142c0430509 0x10c1ee44698086 0x11b6021851c87bb 0x12021acc04306b1) (w 0x10c073446f8086 0x1206021869e81cf 0x14a02dc04300b5 0x140440640538a02)) (q (w 0x12760218806892b 0x24e224fc0430e51 0x14043e944a58086 0x12d64ee80208953) (w 0x82266c0430ba9 0x136c01044d79106 0x136e02188fe89b3 0x51a26ec5010a8d))) (q (q (w 0x209c01041478086 0x8ee021823a89c7 0x82159c2b30041 0x10c36944ed93be) (w 0x13ce021860a89e3 0x2ba0ddc0430375 0x14044ff40af8086 0x13fe02187de89ef)) (q (w 0x2821b2c04306c9 0x10c49b40a18086 0x143602187948a07 0x181a287c5010f81) (w 0x1f9c01045118086 0x145602188208a27 0x8228ec94b0041 0x10c028452191be)))) (q (q (q (w 0x1496021873680a3 0x82294c0430b55 0x10c46d41ab8356 0x14be32d80208a5b) (w 0xa1a282c5010a09 0x10c09242878086 0xe7e1cf8020824b 0x86213cc04304f1)) (q (w 0x10c27042198086 0x8604880208087 0x286a048c5010321 0x1f0a0c8c33308aa) (w 0xfa43c0445587e2 0x4ec0ac44e18f06 0x28e4386413b8172 0x1e04404875e8a03))) (q (q (w 0x5cc38345318f06 0x14d612680508a67 0xd8e16683630eb9 0x14de0f0851705ad) (w 0x9da29dc17304ed 0xa401d453f87d6 0x156c3a5823f03be 0x15ac163868307be)) (q (w 0xbd419088dd09ca 0xd32014c801079e 0x80c4f3811d05ba 0xf3c1bb80290342) (w 0x1afc27b80931002 0x13ac1c483950ec6 0x1be421887670852 0x5e400c40298ebe)))))))) (q (q (q (q (q (q (w 0x12f43b68329095e 0xec47483768077 0x7c1d583330ce2 0xa43b7801f12b6) (w 0x1be421887670852 0x14ea014c6f902e6 0xa601486f907d6 0xbcc1a1843f06ed)) (q (w 0xfac0b988428077 0xa601487750df2 0xc6a0d0c02505c1 0xc601881df909e) (w 0x682024c04902d5 0x5ae0ba86df0546 0x1c2a163c4290a7d 0xb143a9823f006e))) (q (q (w 0x5ac36f86bf02a2 0xa4163817502ee 0xb340658774858f 0xaec21d4321856e) (w 0x161410481cb057e 0x1c543b4863f01c6 0x1021d5c77307d6 0x1dd422187670f2e)) (q (w 0x18e448581750756 0xb2c19882770d2e 0xa41f58429058e 0x42c1b142c78ebe) (w 0xeac35f87750342 0xc840ba81770dbe 0x1dcc01483eb04ee 0x42e16586a10d2e)))) (q (q (q (w 0x68414688bb05ad 0x19a190c3eb059a 0x51424284c9048e 0x24443b7816f01ae) (w 0xadc3a9826d097a 0x1d8438a87690342 0x82414681cb08f6 0x18fc07184350866)) (q (w 0xfac08583210eea 0x1a8434b87730052 0x1d7c18d88950596 0x1b43854067858e) (w 0xb843a9803713ce 0x53c385410b8546 0x1d4c01b810b0232 0xa8c17081730df2))) (q (q (w 0x5d436f410b82da 0xb1e035870a82df 0x68414c875d047e 0x5dc35f8039059a) (w 0x5bc0b986f91342 0x42416343ab82da 0xa641b1875d047e 0xeac0b682cd0342)) (q (w 0xd8e0b986f8858f 0x1afa163c16f058e 0xb1e16383ab82ee 0x1682218c23f0151) (w 0x8fa1eac2f307aa 0x94053443b81a6 0x53c17044c982da 0x8fa27bc36302da))))) (q (q (q (q (w 0x5b4054877b058a 0x20c191453b86c6 0xb1c3ba816d00ce 0x1d7c21087670216) (w 0x26417082b702a2 0x1c5c06180bf0a76 0x43c013811906c6 0x3ea041c4c902da)) (q (w 0x43c01380830012 0x2a2041c4c902da 0x1326041816d09ee 0x20c264843b06c5) (w 0x5b414c84308107 0x20c1b1875d00d6 0x1c5c02c82148107 0x54c06a80cd05ea))) (q (q (w 0xd8c3a9836302da 0x34c162877a80b3 0x1661b180590e96 0x1e5c0f083d30a91) (w 0x81c34b8855107e 0x10a4263804110be 0x56c3b3828d0532 0x4d4062875305c2)) (q (w 0x15c38b80cd018e 0x1dd40b6877300b2 0xcc01c8363058e 0x20c04b809b006e) (w 0x166041809b0216 0x20c01b875306c5 0x5b408281a0812f 0x1d72063c083012e)))) (q (q (q (w 0x1002082c16d12f6 0x5b4082803d07aa 0x5ac02c80370066 0x20c01c809702da) (w 0x1d742d0403d818e 0x5b401e806d00d6 0xb8201ec0c706c6 0x5b40698109047e)) (q (w 0x1d74170405986c6 0xf40ad806b013a 0x5b4041809700b2 0x78201ec3ab06c6) (w 0xf40b740598482 0x20e40982de807b 0x63a04bc2cd0895 0xb441ff40c789be))) (q (q (w 0x11ac3308332820b 0x42e28087c28213 0x1d9a0a9c4cb04b9 0x4620adc75f0a4a) (w 0x6f20b5c8590066 0x5c4050416f93b6 0x63e2f582de82e3 0x88210ac1730e01)) (q (w 0x5042cc81a70456 0x7f410f416182c2 0x88615582670586 0x8fe22b89290a0d) (w 0x884157842503c6 0x6b42cd86570c0a 0x4ac0af8127035e 0x9340b882b50516)))))) (q (q (q (q (q (w 0xb7c2d385eb0bae 0x141a110c31b112a 0x99c13588cd11aa 0x7a42cd81610cae) (w 0x14424084f103c6 0x88407880eb02ba 0xc6c2eb85eb112a 0x5a20aec24d05be)) (q (w 0x2f41084161845a 0xf5c13d855101b6 0x16628b8058817b 0x83c2d781cf0e95) (w 0x59a06dc4d911f2 0x18a404089bf10a2 0x1854432873f0b3a 0x1dd20b4c0ed01e6))) (q (q (w 0xedc21982f5136e 0x13fc1c3835f02d2 0xf43b087150ed2 0x73e4e180410816) (w 0x134403488cb05e9 0xbc435140699386 0x1a4104829b08f6 0xf8c1cb81dd0a2e)) (q (w 0x192432688550fea 0x36c3b9885f039e 0x1a61b88041073e 0x217c1c3838502d1) (w 0xf43b087150ed2 0x147406dc0410816 0x26f20b4c3b70416 0x217c06d84ff0776)))) (q (q (q (w 0x18e4020803d0ee6 0x213206dc3310c9e 0x270c17a80db0932 0x1a43b582dd02d2) (w 0x1a63af83890ede 0xbd41058a010805 0x11c436e89c30922 0x1a417b82fd0ed6)) (q (w 0x107438b40698082 0x1104177802b0966 0xa12015c33d0052 0x1dac467832902f2) (w 0x36e01580930eda 0x185c0b4c66905b1 0x10cc3fa82090632 0x18fc13b831b06be))) (q (q (w 0x1da423281cd0ee6 0x1dbc1f5803d0ec2 0x1c5a06dc0db039b 0xe5435f8a1313d2) (w 0xa417a83c50266 0xf41f582770852 0x12ac0f783388267 0x4cc3b586fb0322)) (q (w 0x1db425f840b0ebe 0x187c19188bf0126 0xd7c219839110ca 0xdc41f5803d04ee) (w 0x12aa099c7610ed2 0x1dac37d819112be 0x1dbc30f84bf0eda 0xc441ef852710ca))))) (q (q (q (q (w 0x159c3b0876905e2 0x1d120e7c76d0ec6 0x24c0e7813301b6 0xc8c45f835f0ec6) (w 0x116c3b382770866 0x13ca099c03d07d6 0xfac020876b05ba 0x73c11e8914839f)) (q (w 0x1afc1c4876f13ce 0x10e2099c1330716 0x1dac37489310736 0x1dbc4f587610ed2) (w 0xfac1b88389070e 0x279c1af8029027a 0x7c3ba41cf8082 0x39c3b341ef8266))) (q (q (w 0x7bc153820f8126 0x279c36f80410852 0x4cc0e787630eea 0xfac13b831b109e) (w 0x83c02041ef807a 0x73c3b189e70dbe 0x9dc18d884f0266 0xd52107c03d07d6)) (q (w 0xf0c1fa42218816 0xe84124422d8736 0x1bec11684390c2e 0x1d843b48391041e) (w 0x9dc1af8029027a 0xc6c44a83eb007a 0x7bc09980410a96 0x92618c82fa841f)))) (q (q (w 0x88437d822d0872 0x1dac107876f0912 0x1dd40e7876303de 0x1d843b480410266) (w 0x9dc1af8029027a 0x235c42783eb007a 0x145412941338636 0x82413083a5053a)) (q (w 0x38c2f083f50a0e 0x92421c86170c7e 0x1da43b586fb045a 0xa409e87610e2a) (w 0xfac01e827706be 0xc6c44a88d70fea 0x1db43b9832310c2 0x39f))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,62265066808017147323080719),(12,46),(14,59485062437019639940397353020015870024),(15,16980582641),(16,1139542662825025650),(17,1085494518286459078),(18,1450038),(20,119307481538614),(21,8080651299217134739510),(22,75264524574524632911257745),(23,65289410557456870878118033),(24,517963990832963606),(29,1139539913039519859),(30,442401),(31,1558314196654440474),(32,86),(33,702640709861376022),(35,3367548648892260790728930442054176270729756678),(36,104576326557677773400432651),(39,16643727418),(40,481917599077490714),(41,626472622171535567917967384691),(42,11585073224685896048666),(44,115456573587507),(45,2515318406800869481699317691990048),(46,113812943519879),(47,75263159357832243644145800),(48,113813211979915),(49,136355549880457),(51,1117012015337857078),(52,8670956065639348224023),(56,614090803631881119930512515220),(57,61661120461090940959932552),(60,13208918209298200059942),(62,139104932479090),(65,287),(68,14942159963120948363279),(72,75263233144817881511747599),(73,1058466323519627468),(75,1139547609687629938),(80,1745010702),(81,43433863675930),(85,43433863675926),(87,30226503095057157787484189),(90,12618090910408166268998),(91,1121528812863586485),(92,8117414157133615882380),(93,123323789556871279865020458),(94,134700644606066),(99,16980517037),(100,427411269541433626037819477481425268195334),(101,14020088512500852293692),(104,136905372631213),(107,544999334170386520),(108,544757697290793403921059741836),(109,542283329070225713737155133487),(111,2028461336664185536115473922473990),(112,11585037196439035723823),(113,563016481593032760),(114,247723820377620494),(115,6107619353),(119,11437373171306787553299),(124,118477903405421912725274630),(128,1360149213027319825),(129,7342772080645354432000200985559082),(130,9335169526507383267443),(131,65590129361330985631858828),(132,57181517660198),(133,104581233963596472277155899),(136,65288488220254285113467015),(138,11216124843407670870056),(143,14631010331),(144,8892109854235006476430),(145,931043344219167655751412285492),(146,1382802750310584181911351040286974821047517218),(153,1121515617918017590),(157,66498963705985443386458250),(159,990912325082046578),(160,14351864157160289263626),(161,1121528814138876111),(162,4612231017211802509372),(163,517964540790104090),(165,34759827313132582266470429),(166,6973661979718022447240),(169,14020088496555383291949),(170,113812742193227),(173,119850391568398),(174,168799163937384779213455618639567203344412),(176,3247018815222586720270),(178,450583),(180,1000369195234265582234898202696),(181,65288340659811394471993479),(183,103365301502086),(184,4243016879570935824406),(188,128646484713515),(197,98967590600871),(198,1058456972905496710),(199,311),(200,517973337956999210),(201,134155050057842),(203,14905419600110310195234),(204,92918531571846),(205,2535600817311215543840439949131810),(208,103366442352694),(209,194621209362531),(213,1139527816330846322),(217,2089335797133173826439968242941962),(218,10846928735012546469894),(219,10847144907794660253702),(220,10847144912193310744582),(221,58830449360938),(222,11275657350),(223,1040451924674601102),(226,139103993290957),(230,8523373111900147417142),(231,614088990132475690410178175030),(232,136905640812658),(233,15503769734),(234,16980517099),(235,85765866831899),(237,16376021106),(238,16376283250),(239,343),(240,134154512908402),(246,2170465435547780508135207559380998),(248,14905446625006609326090),(249,11544125578),(252,103365905481785),(253,1414190210337841178),(256,11437499272096353927190),(257,1117027411990839411),(258,193520221224992),(259,1693419988130136120),(260,1693419988130267224),(261,120410819158130),(262,1558296054712647739),(264,14094319730),(266,119857237147681),(268,2535581007247792619711620637384738),(270,11142090152090762821673),(282,8892109852585470599310),(284,132506923540685),(285,11142887389280432676878),(287,67133519155187911042231414372339908647),(298,11289920813158069854226),(299,11289920815357093109778),(300,12081062034),(301,120410684416114),(302,1711436585126035516),(303,1657386792527921200),(310,1711436585663037500),(311,1711436585662906428),(312,15839617205),(313,136905641074802),(314,2147663886),(315,6174736416),(316,2535566149850446600698311792255010),(319,2028404386284037923462673126735878),(322,517972787932512298),(323,7637438494102201303062),(329,120410818691186),(345,139104932741234),(346,30790016974870),(348,48384350666807),(357,413),(363,66528238829624),(364,931039717331005828323848421448),(365,1135043457620263026),(366,1245207),(367,432),(373,12027736546106740891654),(374,14794739153262386675778),(385,12027664488512367419398),(386,35063091916325800731099158),(388,932356187030143111),(390,767614100285683728870908674075),(395,15052993573043837698114),(397,420),(400,76472675635386818109579318),(401,416),(403,132503232192683),(405,2028466291749516073564784185065478),(408,428),(409,424),(410,931043344219167655751412547668),(411,14832803954),(412,12175256455500821782538),(413,1288077325875019790),(416,14295646322),(422,2147696662),(424,136905372827879),(425,70730278001253119375802483),(428,6107537434),(434,8080367507011749019670),(435,130306356633800),(443,990912328773484659),(455,1747451636638826513),(462,139104396075153),(467,12470404365078758055954),(468,12470512453668838203410),(471,9335169526510537777267),(472,9335038901779036323954),(474,121510733349021),(479,282270278373146871828672757766),(480,14351864159359312551942),(488,13208386729564038815782),(493,1121523315305160857),(494,414381199336103968),(495,136904701501641),(496,1040450824760295538),(500,517972787932479526),(507,14315123812294747291714),(508,9187564034978970435768),(509,22951780374),(510,132506654941353),(513,14094057586),(514,16644776088),(515,65288783476248604570755208),(516,1117024664486740134),(518,981883686357368922),(520,761196308224680076),(523,32989308665882),(524,14832787611),(525,3209985700644520198170),(526,120960977551507),(527,43435675926542),(530,481918149437308975),(540,2515266406971510306941989988876316),(542,1135039063265091786),(546,68727262249052),(549,1139547609687883890),(553,1139547609419415666),(554,1117012560395837527),(555,194620672491619),(556,194621209395299),(557,68725584363552),(564,26391433527334),(566,463901001410535438),(567,32989308600346),(570,91282754871981364071415822),(576,517946946456313882),(579,15839617196),(580,1139543212648243404),(581,136905372278929),(582,1288061931168702478),(586,139104395567219),(589,65289853400915678338375816),(590,66527433523256),(591,927827288299667478),(592,15839617201),(593,1117025214578606280),(594,50031738748950),(596,9335169526510470668403),(601,986402131270672523),(602,10403078258),(608,986399382491603098),(614,463901001343385614),(615,139104932946034),(619,8634067138824910782578),(621,50583642456090),(622,136905372278899),(624,8634112117636982063142),(625,981883686357368946),(627,113253321924623),(628,9298239962826049708049),(630,136903694655602),(631,465525055382620084644889773984579441475590),(633,463919145969901590),(634,1085497817827778728),(636,1288072927291637782),(639,1585333595462623264),(641,48384350666774),(642,203424281813093),(646,562999987039330336),(647,1139531116141191283),(648,63779392602162),(649,1139531116543623282),(653,98967590625448),(656,136904969724018),(658,50031738748942),(660,1010265462141132818458998226976),(661,13724936103172250435636),(662,481918149437284378),(663,127008157302898),(664,108207494967626950399967279),(665,128653330300961),(666,4243233054552609906714),(667,7748434218219788238904),(670,1135026962529230864),(682,91276150149420264703877134),(684,1035926881885814886),(686,16644776141),(690,9335174030110165246157),(692,136905372663977),(707,563013732679901276),(712,14351864145614343323654),(713,120410415939723),(714,14499438098204019736582),(715,14647012050793696149510),(716,14315123789751604543522),(717,14942159955973048975366),(718,15089733908562725388294),(719,15089887040847405711394),(720,66800678634040638034854036),(722,3514655),(723,3547451),(727,1121528813870317752),(728,3383583),(733,1053968764360220730),(734,129207314800775),(735,14630469655),(736,76472675437228434505547921),(737,1121528813870235848),(738,103915124400275),(740,3186983),(743,916113412467674390415538610231),(747,3547439),(749,1932092074401251350),(750,55919313131750608111542412),(751,11326751249810657181730),(757,3547447),(762,1950088878576943126),(769,14630174747),(774,3187015),(775,129206508986507),(776,76472675473257231524511897),(779,14942313105852063088706),(781,11585037213481465954351),(786,3481935),(790,1630433370859986986),(792,1288077325875019802),(794,199018785882147),(796,3514711),(798,8080601732130087682126),(799,1116961434917298230),(800,1612345298024603689),(801,12416606354),(802,1247046469598402444111371694857565554346160134192789567782743683227720),(807,3514721),(819,116009685147786),(827,117269494126184688160931874),(832,846853145309220564801958363154),(834,13688047119174080364604),(835,131956025983003),(837,563012083009732650),(841,132506654679185),(842,132504909906093),(844,65288783413198209518993543),(846,1053922586415644778),(849,127558852657352),(854,13825351734),(856,136904701575337),(857,132505983885488),(858,10201727009),(859,10470162465),(862,1288072927291588630),(866,113259361722383),(876,10470228001),(877,1396163716999208998),(880,10201022497),(882,12987070844371237863453),(887,1504245711217672239),(888,136349106503713),(890,11437499272096421175318),(891,16107307062),(893,1053968764360220726),(895,16107814970),(901,792717656788664456),(904,896344759624742151614636867626),(905,262466865186225991416331452422),(907,80273610948662),(909,80273610948666),(910,91277847448039477437923375),(913,1135035763588415581),(914,284752808613717738307371589654),(917,16107814966),(924,3210102802481504583694),(925,9298244509316563935374),(927,15089733922307694616582),(933,98967590600758),(934,297135834677144667480610062360),(935,262466865186225991416331493382),(937,103915124400182),(939,932325396946477110),(942,101716369547318),(946,2332724718724998253256490438705158),(952,126454038577185),(957,56825306493165181198278796),(982,132506923409588),(984,131951596798041),(987,10469457953),(997,13892771975),(1010,129206509478026),(1012,94909975115782900746747951),(1013,103365435662481),(1014,12470525977662262501394),(1016,74962293200719308108980422),(1017,2028471242300489109506482273075206),(1018,3449209),(1019,76473081472792229632860314),(1020,126458467762203),(1023,1053941280395296874),(1025,846849518089030855946956030024),(1031,1558357079889764378),(1032,129206509478030),(1033,3547423),(1034,11142297321521979711530),(1039,15772278923),(1041,1288079525166710798),(1042,11142315338119512449038),(1045,157233853964302),(1046,2028466291749516060052333485178886),(1047,927840490828922958),(1050,103914385932346),(1053,3449143),(1054,15772237962),(1056,3416379),(1058,707150362641645626),(1060,1139531116141191322),(1062,136904768585881),(1063,3449175),(1068,101716369547399),(1070,139103053766856),(1071,16643727414),(1072,3416445),(1073,113253590360079),(1074,14315123807345938333762),(1078,1040450824827379878),(1079,12765664862997775466555),(1080,2842967),(1084,1035941169227751463),(1085,157234122432534),(1090,126454307012635),(1092,132505715417264),(1095,127007485706375),(1097,136354072559643),(1098,3449203),(1101,1035947767102824487),(1102,2332704912893443004169322554933270),(1103,119860592492571),(1104,101166680875153),(1105,1135043461982658740),(1106,129207314800782),(1107,3416435),(1108,11142315338119445266446),(1109,16175136913),(1111,981888633891168346),(1112,131956026753114),(1113,131956832059494),(1114,1135026966689980494),(1115,1080977167783157775),(1116,132506923409553),(1118,11585073225236054728730),(1119,3416427),(1121,893896075285153764909821575240),(1122,127007486189710),(1123,138553095847963),(1124,10552519474048621871126),(1126,11437499272096421175334),(1128,1058466323049865370),(1131,3449191),(1136,1121530461929537689),(1139,128106997817486),(1142,1012721393541574235948188811274),(1146,9664118799),(1147,13892698187),(1153,11585118260682304167978),(1154,16617114724944771795730637837180223498),(1155,8634067138824709456076),(1156,3209985700644520198158),(1157,3514715),(1158,846776247560437913),(1161,128108541304966),(1163,10552519508133482332182),(1165,126458401448070),(1166,15503769705),(1167,1288061931168702486),(1170,139103993192653),(1173,1396163716999209010),(1174,12507189738243388162054),(1175,1062978719307120844),(1178,132506923425997),(1183,72846414689906435691167920),(1184,128656685801578),(1191,5838848023),(1194,109412398870107956040917039),(1196,15503794342),(1198,7563957791726800871560),(1201,120960977158227),(1202,113260167282715),(1203,132506923172013),(1205,1135039063264952522),(1206,1288055334098911249),(1207,131951865233435),(1209,53199119357155448965939336),(1210,10551947470166701637649),(1211,15772377295),(1212,2068998919981883390543564107759622),(1217,127007486197961),(1222,132506990731433),(1224,98967590600762),(1225,13825351738),(1226,16174424169),(1227,1540279456911474743),(1228,139104060407965),(1230,15503843526),(1232,139103053611165),(1233,128653061865561),(1234,224308023312483),(1235,10201276474),(1236,16175169681),(1237,13893156879),(1238,14942425704639981224002),(1239,15053106169082238533698),(1246,12618036865563303231567),(1249,132506923524301),(1252,1139531116342124698),(1255,203417369329699),(1257,120960977158219),(1259,15571148968),(1264,1035907082286850064),(1266,13355929156955920621615),(1267,136903761952921),(1274,1080990361922691111),(1277,120410416398475),(1282,16644243545),(1283,113259898937422),(1287,136905372336297),(1288,129207314800655),(1289,127007485730951),(1294,1058466873409659027),(1297,1085496717511073962),(1300,132506654941360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2202714 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb640a282670529 0x72c30b85f30cd2 0x18fc07182090632 0xfac3b087690866) (w 0x200a071c77306be 0x119402081458742 0x7be2b284a88397 0x10a40f781cd0ee9)) (q (w 0xf41c4876f04ee 0x18fc0b441ef87d6 0x1dcc3b08769135a 0xeec46182d882d3) (w 0x18340e5420f8786 0x104107843910ca 0xc6c3fa884f06be 0x11941f5856704ee))) (q (q (w 0x4f401e87610ed2 0x5a20e5c4eb0052 0x1dd413b831b0fea 0x11941f584eb0396) (w 0x10120e5c773007a 0x24c3b680e301fa 0x1d8c232845b0ece 0x1fd41f5803d04ee)) (q (w 0xc82071c1330636 0xe5435f840502f6 0x9dc21487750052 0xfac01e876f0ee6) (w 0x1d9a107c13301c6 0x1d2c05a82cf00a6 0x41435f86930082 0x72c18883930626)))) (q (q (q (w 0x38c107884f0eea 0xa41f5831b0266 0x25d400a81b480a7 0x1d7c0ad848307d2) (w 0x1db43f8801d05ee 0x1724244876b0df6 0xe3c3b7876300a6 0x39c1ca838b0726)) (q (w 0x5f40bf86df0d7e 0xa43b087690642 0x9dc216842b0852 0xcc42d2831b11ae) (w 0x116c3ba81330ee6 0x7601e83eb0ece 0x73a033c13300cd 0xe2c3b180530126))) (q (q (w 0x1014033817b0d7e 0x7420580290082 0x9ac295401d8266 0x9440988509082e) (w 0x164403f882280a7 0x185c432869100a6 0x2d4215801b0626 0x213c13b80310742)) (q (w 0xcc42d2831b112a 0xa140f7876a8037 0x1d8c3b681790652 0x1d9c287803b06ee) (w 0x15742a5875f0036 0x1c543b483eb0082 0xd5c179803d0ec2 0xa43ba84470e8a))))) (q (q (q (q (w 0x157400e401b803a 0x7401586ac8077 0xf400d845b0ece 0x73437d402b87d6) (w 0x116c3b3801d1386 0x1dbc01e83eb0036 0x19143b540538056 0xec2a5876d039a)) (q (w 0x22fc18d889511ae 0x26b433480530646 0x1d8c1c382ed0c56 0x1d9c3a2802b01b6) (w 0x9dc219876908b6 0xd5c00d803d07d6 0xdba01dc761003a 0x1b401d834309a6))) (q (q (w 0x36c3b1838b0d7e 0x1d9c214802b0ede 0xf41f5845b04ee 0x6c3a2801d0052) (w 0x4d409b87168037 0xa605e8112803b 0xc8a015c6850b9d 0x12fc0c8403b90c2)) (q (w 0x19e312833280a7 0xcc2049c9ab04e9 0x1f2c07d40bd8bb6 0x5dc36440db8186) (w 0x39e0ba86e681c7 0x1ae436782190dad 0x41636086c30d96 0x4c6360820d0d91)))) (q (q (q (w 0x4ce179833d0765 0x402085c10b0f11 0x2820bdc9f5042e 0xa220dac0190d8a) (w 0x8f44ae41cb831e 0x8cc34a41cd82fe 0xb8415180d8839f 0xc9c28d82c900de)) (q (w 0x1be26982f304e2 0x1564003800f08d9 0x4ea06cc74b001a 0x8f400c80d9058a) (w 0xcfc27d80d1044a 0x288c25c8369068e 0x134c179856900de 0x134c17784a30472))) (q (q (w 0x64007841e80df 0xcfc41784fb047a 0x11e425b82f70652 0x2c0c5800d000e) (w 0x73c269898d0a36 0x1e269827100de 0xee4059892d0751 0x21c17e84f3017a)) (q (w 0x2e13a834d008a 0xcac1b980f707cd 0x113c1c384db0826 0x36198890b0c72) (w 0x6ea007c6b709fd 0xba4172801903d6 0x4d40ab406f8eee 0x24d42974087876a)))))) (q (q (q (q (q (w 0x105443883fa8167 0x1e443c7812f01ea 0x1e4c17382e512ee 0x19c377406f80de) (w 0xb94171806f0f1a 0x19e3b087770e92 0x11da037c1df07c5 0x107409c40d18922)) (q (w 0x1fcc1f240d98846 0xbdc15c804081ef 0x28c02581408273 0x554209413b80ce) (w 0x4a400b89788283 0xd3405e83ef008a 0x19c1d0803104ea 0x73e033890482ab))) (q (q (w 0x6fa0efc1730e11 0xdd428141ef80ea 0x83e1da8420841b 0x62110c2b7055d) (w 0x22dc050422d8146 0xf4c4d085488467 0x7b603381ec8473 0x2124c0670b2d)) (q (w 0x19c2cd400180ce 0x94e033859c84a3 0xbb2135c06711d9 0x19c30b427180ce) (w 0xa16033886484f7 0x165214ac0670b21 0x19c0cd429b80ce 0xa76033873e8337)))) (q (q (q (w 0x11a0d9c0670365 0x19c4d7404780ce 0x2260338088854f 0xf0213fc06704fd) (w 0x19c1df42ab80ce 0x16e033805a858f 0xe3a167c067062d 0x19c05742d180ce)) (q (w 0xb8e0338528815f 0x49210cc0670431 0x19c064412580ce 0xb9603383f68193) (w 0x9e206fc06701bd 0x19c0ae427980ce 0x2e033800a82bb 0x1dbc00c89f50395))) (q (q (w 0x72e08d834c80cf 0x16616b80590569 0x164a057c173015d 0x23423a42d780ae) (w 0x41436842e780ea 0x1bc41f8806e820b 0x5b435a81170546 0x246c17b80fb0082)) (q (w 0xc3c0048397063e 0x109c2c9808d0006 0x12ca037c9fb0696 0xd2c03786b71306) (w 0x2782037c593011a 0x5ee04682e702f6 0x193c2d3800f0fd1 0x3e020833105be))))) (q (q (q (q (w 0x1ce435f84e90ebd 0xbd41b5800f06a2 0xdec17b83070966 0x164c04680750032) (w 0x10a41cb804100de 0xd2c2138423078e 0xdec48984fc801f 0x175c11d822502f6)) (q (w 0x1d400c800305be 0x3a001c34b0b26 0xf1c001837b0fee 0x207c1a584270846) (w 0x14d4360400385ae 0x59c4b688f50d9e 0x3e00c83310b4a 0x1d7c3ba82c108dd))) (q (q (w 0x1be00c81790df2 0x2360018a1d0319 0x1fca0bdc1770dad 0x5c0c6c31306be) (w 0x20ac3188277008a 0x3a41f285a502ea 0x9d2074c3310c72 0x119c12f420d841a)) (q (w 0xb0616584690cfe 0xb5e157804b0561 0xb9e15f81fb04b9 0x2362de83490119) (w 0x8a174c4f50941 0x279c08c4023860e 0x4940c842a5854a 0xbb617e841e824b)))) (q (q (q (w 0xbd207cc29b01f1 0x35417a42f389a6 0x8dc15082e085f7 0xa5423185988543) (w 0x9340f181e90a0e 0x7a413f42fd830a 0x169c158846f03c6 0x145c13641e985be)) (q (w 0xac624381db097a 0x186218bc5f505bd 0x218c05043218536 0x14f4098432782e2) (w 0xcae1a284c08263 0x412098c1770261 0x70c3a6410582ee 0x113c0fe825c8667))) (q (q (w 0x66c13d825f032e 0x8241c88523071a 0x19fc34b8291051e 0xc8c165849d10c2) (w 0x9c07d419b87e2 0xb1420887fe804f 0xaa13dc16d0592 0x10840f087bd0e46)) (q (w 0x8dc013814c8057 0x53616482c50ffe 0x53406080c30055 0x43c15287db1146) (w 0x53c0a4806d0232 0xa7c01b827b02a2 0xb243c187dd0ffe 0x5b415b82cd058a))))))) (q (q (q (q (q (q (w 0x1e7a015c76d0082 0xbd41c487cf10da 0x9f428b83cf01ae 0x1f6400280c1037a) (w 0xfac069810f047a 0x27402f87db080e 0x1ffc0b6829905c2 0x1b401587eb00d6)) (q (w 0xbd402e879e800b 0x1e7a01bc3cd0712 0x46c35e805d8702 0x1434e803702ae) (w 0x169431c83e705ee 0x43c19883eb01ba 0x27400c87d9080e 0x34c170823d0132))) (q (q (w 0x1b403587ff0532 0x1fac020816d00ca 0x9c08340058056 0x26c09c8380804f) (w 0x9e3b68027021e 0x22840b580fb0225 0xfac0138940806f 0x8f406987d9006e)) (q (w 0x5b445082e10ffe 0x9e002802b0fd6 0x1a7201bc10d0e15 0xdc052811100ae) (w 0x8c4002816d0ef6 0x1fac01382990ffe 0x1ffc11885dd0056 0x1fac0b680270532)))) (q (q (q (w 0x8e2013c0050056 0x8c401b81e1005e 0xa8c14c889d0ffe 0x10a43f5876d051a) (w 0xbe3bd811b0832 0x157413e803103a1 0x168408987ff07d6 0x1ef407a802f1142)) (q (w 0x1e0c09a80c5017e 0x9c06680b90ef6 0x5b401587eb000a 0x1baa002c76d0082) (w 0x1b3a002c00502ea 0x16299800502ee 0x1e0a013c2a30b5d 0x1ebc07a8005094a))) (q (q (w 0x62015c7bd0eda 0x141a6402f8156 0xde3b687af01ea 0xdb4101801f09c9) (w 0x16042bf80d50426 0xb34308815702b2 0x46c08e870702fa 0xcca00fc783006e)) (q (w 0x15414584ff057a 0x210441d8649117a 0x52c2d985b50b62 0x110c383811d10f6) (w 0x1f24398801f0852 0x1ebc07a80fd000a 0x1db43c1824d0056 0x13fc15d8332803f))))) (q (q (q (q (w 0x192445e82e70516 0x16c442088611076 0x18c420d85b30b6a 0x9c202ac24d01ea) (w 0x1d342f882bf02a6 0x9a41374057852e 0xfbc02bc05704ce 0x13fc10281c307da)) (q (w 0x20ec32486f50516 0x16cc2da85b110c2 0xfb4182405f849a 0x9da032c39b0a3e) (w 0x1b63d7800507de 0x1b402b81c3062d 0x1f7403280fd0076 0x3d43c1824d003e))) (q (q (w 0x1cc43e4876d0f5e 0xa2c00a825080cb 0x194c15f85eb032e 0x13fc148828f0196) (w 0x17c19d803b00ca 0x3f402a81270256 0x1e0c126801f0fba 0x143b687af01ea)) (q (w 0x93415a87310f92 0x1ebc3b680f50f06 0xa7404280188077 0x1ebc3e48731059e) (w 0xc4c00b87f280ab 0x3d4392899700bf 0x18e420d8909008a 0x154126892b0bd2)))) (q (q (q (w 0x1f2439889090836 0x1db43c1824d000a 0x1f7401d84350f5e 0x1543184065803e) (w 0x1563d7876d000a 0xec21a87830106 0x172036c01f0fba 0x213c1f382f706ea)) (q (w 0xf9a02ec0750b6a 0xcc431c899700be 0x1b402e86310256 0x1cc43d780f5000a) (w 0x10d43b687830f92 0x17e00f87dd0076 0xa9c167831307cd 0x6b400c406d886a))) (q (q (w 0xaec2cf40998eda 0x26414e88bd057e 0x213c14581c300da 0x16cc2da88411076) (w 0xec032805f0676 0x1e0c126801f0fba 0x3d400287c90e62 0xd3200fc76d0f5e)) (q (w 0x4418882a7053a 0xd2c099869d05ea 0x2ac21084230f3e 0x55c06a80cd0032) (w 0x3d400287c90e62 0x1e0c0be876d0f5e 0xac21484370e0e 0x58402e86308077)))))) (q (q (q (q (q (w 0x45c15383eb053a 0xbd400880350622 0x36c1a581330d3a 0x108c3cf83970416) (w 0x64055813f0842 0x3d400287c90e62 0x10dc38384290f5e 0xb2416287ff053e)) (q (w 0x1e0c0be876d0076 0xac00f84370e0e 0x1ebc07a80050396 0x46c1b240118eda) (w 0x3d40028037006b 0x1f6c1f8802b0eda 0x1f7400f82cd0896 0x463d784290022))) (q (q (w 0x44383811d006d 0xd8402a40118f06 0xcc413a84450b4a 0x1db407a80050f06) (w 0x158428b87dd0022 0x1ebc1f887db0546 0xd4318403787d6 0x1410286531026)) (q (w 0xac3b687af01ea 0x114c01b40118022 0x1ebc1f887db0546 0x4600883eb003e) (w 0x1f2439880e90571 0x268c3d786eb0eda 0x4a41a640118022 0x12c02681ba803f)))) (q (q (q (w 0xde0e3821c8057 0x5c022835f01ed 0x9d413b86390626 0x1ee41988503069a) (w 0x63201dc0310e4e 0x83413b879b0e3e 0xd3413a8045002e 0x140c198863907ca)) (q (w 0x51430682e4802f 0x9dc31c80b50626 0x13417640558662 0x26f43b2808102ce) (w 0x204c427835f070e 0xb7c18d827701e6 0x9442e6404d89e6 0x3d4100405d836e))) (q (q (w 0x3b4079825280bf 0x1540aa8359059e 0x6140c1822280ab 0x1b623d820880cb) (w 0x180c02a80490a49 0x273c198890b0ebe 0x1261d08323114e 0x273c02480f502a9)) (q (w 0xe8419188a70a0a 0x2bc37c40498082 0x16fc3b487150ebe 0x47c020834d01ea) (w 0x2061f8805a80ab 0x1dac3b4805b0ee5 0x3d4034876280b7 0x1f5400587a48133))))) (q (q (q (q (w 0x2e00b83f10e7a 0x5e22c82530cb1 0x1ef204dc12d1059 0x2bc3b3409d8432) (w 0x1da438a875f0df2 0xcc06180fa814b 0x1782057c1190226 0x2b405ac2550112)) (q (w 0xbdc34040b984c6 0x30e407837e817f 0x32e09c89ab0141 0x11cc4ac82fb00e1) (w 0x1843f240d38a5e 0x35e09c89aa80c3 0x100a046c4290119 0x3a6149820b096a))) (q (q (w 0x3de02f81a508f1 0xd3207dc44313a5 0x3f61f88035806a 0x32a083c2ad0515) (w 0x35c13a40cb8236 0x3b41ad874e81af 0x4e009814710de 0x12b2086ca1102cd)) (q (w 0x12b2087c1e7098a 0xb3a088c1e703fe 0x23427f4119871a 0x118c230826c811b) (w 0x1ac426a818a8267 0x11cc3d6852f125e 0x6ca09ac48f0a42 0x108a0a2c12b024e)))) (q (q (q (w 0x4dc1954147887a 0x136167804c826f 0x624398868b0e81 0x245c00c414b830a) (w 0x10407a83310b4a 0x70c0c1805c829b 0x1d8c301822c80bb 0x594017414d829a)) (q (w 0x123c45586be829f 0x5463b1872b0716 0x53c3d280fd0081 0xa2a0a9c14d02ca) (w 0x93437a812700ba 0xa84048882e80bb 0x5fc15782b705c2 0x174362821b1142))) (q (q (w 0x1144b2828d002a 0x9d41a686f50516 0x53c3bc824d02ca 0xc6c16f883b0b4e) (w 0x9d202ec15308ca 0x2284417409182ca 0x1b1427683db0546 0x9d424f83eb140e)) (q (w 0x53c0b28041006a 0x5340a9805d0032 0x1d741e580ae80bb 0xe740c08353120e) (w 0x1dd435f83af092a 0x13ac0b4838b0852 0x1cac42f82dd09fe 0x6c0a684650082)))))))) (q (q (q (q (q (q (q (w 0xb2c32483870d2e 0xbc02e87730ec6 0x1740a8805d0ec6 0x12f414e80ba805f) (w 0x9427d80a302f2 0x1cac19188bf129e 0x119403480f30eda 0x10438a875f0ec6)) (q (w 0x8340a6805d005e 0x174020876310be 0xea012c05d02a2 0xd34449804107e2) (w 0x17cc14b402f82ca 0x109401b808904ce 0x1bd409381eb0e7a 0x13c1f883f3049a))) (q (q (w 0x229400880d70082 0xd3441d85d700ea 0x9418d82df04ea 0xbe00c8165005e) (w 0x16bc14e81190f7d 0x1bd402f828d002a 0xec3be872707d6 0xd3402085050092)) (q (w 0xdc4232816504ea 0xc6c44a883b004a 0x17b414b4015805e 0x60c0e18267052a) (w 0x1bd4093805f084a 0xf24210403b849a 0xa8c0df856107a6 0x64042803b134e)))) (q (q (q (w 0x4406b83eb07e6 0x11408d88a50082 0x59413a834d00ea 0x152c18d883b002a) (w 0x1d9a00ac025005e 0x1dc35f402f8092 0xc6408987650302 0x145c1038209051a)) (q (w 0xf8c1d680cf07b2 0xcf417b830705ea 0x223c1bf83810e2e 0x6c38a876900ea) (w 0x6e445440498006 0x172c4a7805d904a 0x1240b3812b0536 0x13fc3b6842906be))) (q (q (w 0xb74017885f011a 0x119406e80f301da 0x1a5c324871506e2 0x18e42d2875f0596) (w 0x10416f85d70662 0x12600a8773004a 0x1de28182f70125 0x94020804910be)) (q (w 0x5f40d04049802a 0x14e40df408d8ea6 0x1d7c37c811d00de 0x1be4246897700ea) (w 0xa8c0178561011a 0x1d7c1b8846505ba 0x1ac401283310b4a 0xbe00a801b0092))))) (q (q (q (q (w 0x1da046c2a30119 0x1be404686df07e6 0x124358802f123e 0x6c02083310b4a) (w 0x5601280150ebe 0x82c401831105e9 0x108430e833d072e 0xdc408d829d0846)) (q (w 0x1b9428987748037 0xbd421086f9018a 0xcf4183825b027e 0x223c1bf83810e2e) (w 0x10a400d816700ea 0x1c5423283f109fe 0x18e42d282cb0c92 0xd9a00dc0030662))) (q (q (w 0xb342c081ab060e 0x10a43ba837f0702 0x9405284ff0a1a 0x1d41658649002a) (w 0x6c3af87670a4a 0x1dcc3af8015004a 0x180a00dc04101e6 0x1dcc020834d01fa)) (q (w 0x1262528766805f 0x12ea00dc01b005d 0x7cc4268011067a 0x172c0ce849700ba) (w 0x4ac37c829b011a 0x1d7c2328167091a 0x169401280030e2a 0x6c16f85d70662)))) (q (q (q (w 0x1de13988e080bb 0xa8c03b81ef00b9 0x253c01280150036 0xb7402080ed01e6) (w 0x1dd416681a080bb 0x1d7c052850d02fa 0xa8c02e808d8ece 0x6e00d804105ba)) (q (w 0xbc4105820f0df1 0xd340f7811b023a 0x1d7c00a802504ea 0x6c3af80490036) (w 0x46c14981be8037 0x9419d863100ea 0x20c02080150036 0x941f880d68093))) (q (q (w 0x1f0c00d805d81ea 0x10407a8049094a 0x17402040838036 0x17604187890036) (w 0x18d40dd82531349 0x20e19188bf03d6 0xa8c45088c90031 0x2be373840d0127)) (q (w 0x4bc4d380931321 0xfcc27686b1015e 0x47c2d280d707d6 0x10407a834d0662) (w 0x17400d8015004a 0xff44eb40158092 0xbbc09b401b8922 0x1262ae852e804b)))))) (q (q (q (q (q (w 0xb5432184b502ad 0x36c060840280bb 0x35402e81128127 0x17619b834102fa) (w 0xd02057c93f06f5 0x1c202ec05d0126 0xfac50282d3019a 0xc2c09c82e10332)) (q (w 0x11e40cf819d03b2 0x5b44ac84730812 0x12038c015007a 0xa3403840bb904a) (w 0x3d402f86f5034a 0xf4020831b1076 0x24740cd4071802a 0x13c3c2878b0272))) (q (q (w 0x1c43bf87190f12 0x1c600a803d0082 0x6641f5849b1409 0xc2c09c82f500c6) (w 0x11e44ac84730812 0x17c37a81a5051a 0xc6c41d80f502da 0x2722062c03d0082)) (q (w 0x265c3db83970196 0x1c428780c5009e 0x104198863901ea 0x1c60018015007a) (w 0x4e405e83a108a9 0xc2062c0f505ee 0x31407b877d009e 0x10418d883b01ea)))) (q (q (q (w 0x1c60388015007a 0x10418d883b01ed 0xea062c015007a 0x14d409c812b01fe) (w 0x1bd42a5801108f2 0x17c0d681a501ea 0xf4020831b1076 0xee00c801512ee)) (q (w 0x33435885c502ad 0xc2c09c871b07d6 0x211400a803d02da 0xf7c1da899d0616) (w 0x1b843db80030816 0xee03880150076 0x11341f7805702b9 0x3fc1d087bf02e6))) (q (q (w 0x60c0d380bd0772 0x17c37a82f70272 0x152c00c80f5018a 0x141441d82cb0d42) (w 0xec038831b112a 0x15e00a803d0082 0x15c3be84510061 0x54020803d01ea)) (q (w 0x115c17e403b8076 0xc6c44a821f104a 0xb8202bc2df0bae 0x1c611282170442) (w 0x15c22b82690a0d 0xa7432c8071104a 0x39402f81ad034e 0x22542eb85a7051a))))) (q (q (q (q (w 0xad40af81271076 0x934193831b05be 0xf407a816d08ca 0x1bfc01d80150082) (w 0x8fa01dc0190076 0xa740f182510cb2 0x38416b82af024e 0xc6c44a824d0902)) (q (w 0x6b40c182df0b4e 0x5c40af855480af 0x6402bc07100ae 0x175c2d3828d00be) (w 0xc6c16f82b51076 0x93402080f502da 0x31600a8465007a 0x1034457890d01cd))) (q (q (w 0x21a065c16d025e 0x284c38d80cd0b8a 0x8f451480030d26 0x13c4b18996810f) (w 0x28a41da86390b86 0x1de435e811b047a 0x5b40bb86c1010e 0x10419885a501ea)) (q (w 0x1edc3708019007a 0x33e00a803b018a 0x9e1f58027009d 0x3d406780310ef9) (w 0x1b840138041007a 0xee00a803b018a 0x169c2eb816d00ad 0x3d415a828d05be)))) (q (q (q (w 0xc6c41d805f049a 0x74a02bc03d0082 0x6fc17b80c5811e 0x10841cb820b017a) (w 0xc1c06288c4819f 0x216417040c5876a 0xcc04f89730292 0x1d407481be813f)) (q (w 0x314067811b0142 0x54020803d01ea 0x19dc49540d58076 0x6b413f80c90556) (w 0x22a438181c10452 0x47409580e5043e 0xc6c41d80f502be 0x10416f85a70bae))) (q (q (w 0xd040df40c983d6 0x28402880750482 0x3540ef85330192 0xec4bb801901ea) (w 0x35600a803d0082 0x1408280fb0105 0x4ac0938475035a 0x175c00c811b02be)) (q (w 0x20a06bc6b705be 0x36e125837f0652 0x1fc03d86cf00a2 0x35c0508075010a) (w 0x119400c897701aa 0x54020803d01ea 0x1ee404e40d58076 0x4bc34388c701ca))))))) (q (q (q (q (q (q (w 0x27602080f502be 0xb8413f828d1255 0x8941158229035a 0x2ec45487b9059a) (w 0x4bc0958687013a 0xc6c41d816d02be 0xf402082df0bae 0x1fc06d40d7800a)) (q (w 0x14406dc075010a 0x119406b80dd8142 0x354020803d01ea 0x54002803b0032) (w 0x186c06d80a081c3 0x140708215023e 0x6406a80f508ca 0x10416f85a70076))) (q (q (w 0x74a06dc015007a 0x20f4462808f06f2 0x386030860f05ea 0x121c25e825f0f61) (w 0x772073c05d1142 0x39c1cb86d90052 0x11ec17b8139017a 0x694038847308f2)) (q (w 0x24c495828b051a 0x14bc07083410482 0x20ec2d380db00c2 0xb2c18d82df0cfe) (w 0x10401e80f502da 0xa601d8019002a 0x25aa038c12f01c5 0xe8c194871306ae)))) (q (q (q (w 0x1040bd8131007e 0x223c0b74093894e 0x133c49282cd01a6 0x1ec36486b90126) (w 0x28403a808500fe 0x3d40b683311216 0x641b88041007a 0xec00a86b70d6a)) (q (w 0x5401480db00e2 0xfb4142402981aa 0xbe44cb832d08c2 0x1a041cb871113ca) (w 0x196431784270346 0x20c155829d0652 0x49c07288a9035a 0x3d408d815f0256))) (q (q (w 0xcc431c800503d6 0xc8c45f82df0bae 0x1e9a049c40b0082 0x1af40a5879b0432) (w 0x3d404980d38466 0x10419885a5000a 0x110c06481de8127 0x6b404183290846)) (q (w 0x57c09581271152 0x32616f85d70236 0x1fac16181f5105d 0x5d414a86e30c02) (w 0xadc121824b02e6 0x144042807f0e3e 0x6d405086bd0a5a 0x24c2b380210192))))) (q (q (q (q (w 0xa401d80f508ca 0xcc42d280050032 0x24e00a803d0082 0x169407a809d01a5) (w 0x47a04ec0410662 0x7d408140d381ae 0x19643f582c30346 0xa5412986e30c02)) (q (w 0x90c125817302ea 0x21403f871f056e 0x28435e852d00a2 0x159c01080d3036a) (w 0x169445f8093013a 0x14198832303d6 0x10401e80f508ca 0x64014803b002a))) (q (q (w 0xa2c15682228127 0xd0c17a8959034a 0x3d408d815f028e 0xb7c2eb831b1076) (w 0x199c08b409d8082 0xa24120828d0422 0x256401c81a50516 0xd3c1a183e105ea)) (q (w 0x25ac012883c8073 0x5d437e86e30072 0x28435e86c502e6 0x6407a816d013a) (w 0xc6c41d83310b4a 0xc9434c40258082 0xbdc502847103a6 0x8441cb80bd132e)))) (q (q (q (w 0xa2c1448241051a 0x12417a8959034a 0x20ec01284cf038a 0x5b4198831b0c72) (w 0x3a4020803d01ea 0xec0498029002a 0xe609788b0804b 0xe5c41e80090805)) (q (w 0x22d401f84db0652 0x1e64198890b0f4e 0x275c28b806c8013 0x1e943f5819307e2) (w 0x2426782cd0356 0x5cc0ba86fd0dc6 0xe405086bd0d8a 0xb2c19886970b4a))) (q (q (w 0x54020803d01ea 0xec04980190052 0x1acc2244025804a 0x109c21184c10416) (w 0x6b404183291306 0x49c05d88a9044a 0x119408d815f0256 0xa616f85d7000a)) (q (w 0xca431580bf0705 0x61c12580830002 0x14403a808500fe 0xcc431c80f50142) (w 0x89444480228073 0xa442480bb0762 0x102c01c811b02be 0x9401d801908ca)))))) (q (q (q (q (q (w 0x10416f85d7000a 0x9fa011c015007a 0x7040d680cb03ea 0x22a43dc823d04f2) (w 0x1c446380e50176 0x57c097812b023e 0xb7c2eb800501ea 0x372014c03d0082)) (q (w 0xa201cc0f508ca 0x8f434980cb018e 0x8c01c811f00e2 0x9401d803d0082) (w 0x8e00a80050032 0x1acc17b80d105e9 0x109c21186810416 0x20c14e83290c5e))) (q (q (w 0x22a411281a5035a 0x4ac09380e50176 0x3d4232811b02be 0x175c1988639000a) (w 0xa6205804105be 0xca4260809f0c79 0x28a404186fd0dc6 0x92c0b98175047a)) (q (w 0x1d4362808500fe 0xa405080510d7a 0x6407a816d08ca 0x169400280250076) (w 0x5401e80410662 0x68c08840298046 0xa742ec8659045e 0x5dc0e081ad0556)))) (q (q (q (w 0x57c07280bb1152 0xb7c2eb800501ea 0xe60208323117e 0x1e944cb83970a6d) (w 0xcbc14682a3059e 0x20c12982e10dc6 0x1e6c3cc8175047a 0xadc0c382410496)) (q (w 0x1af4362808500fe 0xe4050852d00a2 0x169431c80230052 0x5b423280050662) (w 0x54020803d01ea 0x6401284eb0076 0x3a44e182f4800b 0x4bc15b84168047))) (q (q (w 0x4e4174845505c2 0x69423984790926 0x90415a828b051a 0x50c49a82f50682) (w 0xc6c41d80f502da 0x9401d801b0046 0x5401e8041000a 0x1c26a892e8053)) (q (w 0xe60b6811f0196 0xba401c86bd0011 0x4d435180490926 0x8c19885a50052) (w 0x6400281d50036 0x54020803d01ea 0x33a002c0250076 0x284c4224009818a))))) (q (q (q (q (w 0x3d44c9840b0012 0x1edc01d8041007a 0x5400281770d82 0x15341cb80588013) (w 0x1e24027819b132e 0x18e438c877f01ea 0x97a00dc0410662 0x157c170847b044a)) (q (w 0x145c15b801b0546 0x12fc217844504ba 0x14370803b02da 0xf416586a10cfe) (w 0x4e423b401b802a 0x284c054816f00c6 0x1ac151804f0dfe 0x1fac27188a10462))) (q (q (w 0x6c3c588350042 0x5b43c280090efa 0x5dc360803b007a 0x143c187b70dc2) (w 0xcc38d4009802a 0x4fc17a8137039a 0x28a404383b509ae 0x26c35e401b847a)) (q (w 0x1de41c282f905fe 0x18e417b8997015e 0x1df419882b90b4a 0x24013823d0036) (w 0x10401e80f502da 0x1edc38c877f0076 0x540bb86c10dc2 0xad2004c019000a)))) (q (q (q (w 0x3041208113051a 0x6e2018211019a 0xe5c05e82f71339 0xf407a816d0036) (w 0x1b04030852f0082 0x543db86e102ee 0x1bfc01d8009000a 0x174070401b800a)) (q (w 0xedc0e740258166 0xae40968129070a 0x1de445c800d05ea 0x28a4011877d004a) (w 0x2400d8027047a 0x1dfc01d803d0082 0x1b840bb86c10e32 0x1600280150f6e))) (q (q (w 0x1dbc0bc868b0ee9 0x1f5a004c6fb0eda 0x60c0d787c704f2 0x241268535061a) (w 0x175c18d883b03d6 0x110c4cc400985be 0x1cc18f837c801b 0x123442e843f00ea)) (q (w 0x1afc00686f901b2 0x12c408084bd0652 0x1dac37d876f0322 0x175c19885a503d6) (w 0x2419188bf05be 0x139200ac003000a 0x110c00686cd0b82 0x6bc42487050202))))))))) (q (q (q (q (q (q (q (w 0xc3408d811d13ea 0x7ac00a824d0a6a 0xb7c2eb831b1076 0x21ea00ac0050012) (w 0x340c086f905ba 0x64408084bd0d7e 0x16940f5876b0ede 0x2416f85d70662)) (q (w 0x6e0088015000a 0x1c14080817f0d99 0xc3408e89f5035e 0x5400d824d0a6a) (w 0xc6c41d801103d6 0x5600282df0bae 0x123425e800d0df1 0x7ac3b584e70322))) (q (q (w 0xc340d788b28037 0x5400d824d0a6a 0x20ec19885a503d6 0x2416f85d70636) (w 0x17a00ac0050022 0x10401e8057035e 0xb0c12886048037 0x21403f80ad048e)) (q (w 0x129430d852d03f6 0x180c0ad8191027a 0x1dac38a80a50ece 0x6c16f85a703d6) (w 0x8e002831b1076 0x14d430d889b0619 0x6c00a8023049a 0x175c2d380090ace)))) (q (q (q (w 0x1418d82df1076 0xc22004c01103d6 0x130412d87170eae 0xb72001c003084e) (w 0x741a6808f013e 0x560bf80030236 0x89400a81d700dd 0x255425782c10652)) (q (w 0x243958775097e 0x1afc3b58323117e 0x440f5876f0202 0x1416f85d70032) (w 0x1f412d8258802b 0x8404087730566 0x1da43b780150ace 0x6400480410ed6))) (q (q (w 0x8643eb4015800a 0x4cc3e6401d8f8e 0x8a414582a904fe 0x7438e81af0456) (w 0xa5a011c12b0296 0x240c2f9802587e6 0x2241b280fd006e 0x8c39a80670fc6)) (q (w 0xb2c350801103d6 0x169c2eb831b1076 0x49c08d80f505be 0x169419d80850c62) (w 0x108a011c0190662 0x36221800d0c5a 0x9e115822904fd 0x1c740d7828b12de))))) (q (q (q (q (w 0x8c00687050e06 0x247c08d812b010a 0x5407a86310676 0x64020801103d6) (w 0xc6c41d83310b4a 0xc8c45f82df0bae 0x743e84015800a 0x7ac26680e5003b)) (q (w 0x8940fc82888047 0x74014c71d035e 0x1442968187056e 0xc6c41d802302be) (w 0xf40b682df0bae 0x57c26680c8803b 0xbac19c402383d6 0x188430c80830d02))) (q (q (w 0x92414d80290c56 0x61c12582b70002 0x144296808500fe 0x7401186bd0142) (w 0x540b6803d01ea 0x169431c883b0bae 0x104198831b05be 0x2400880050816)) (q (w 0x2e429640018032 0x1c540ad84a500a2 0x2400886030ece 0x86200ac0010032) (w 0x1a1c46387270f72 0x18c40204023825e 0xcc42d28023006f 0xc3404280268047)))) (q (q (q (w 0x1c740d784cd0f72 0x1fe4097812b0d0e 0x175c18d883b03d6 0x72413f403985be) (w 0x4f4085812308be 0x1a441cb81fd0586 0x1f410884690c0a 0xa0c140807f0112)) (q (w 0x3c40c382410486 0x144296816701d6 0x8c2b38039069a 0xcc434b85a51216) (w 0x7ac00280150596 0x400c80090022 0x279426182c2802b 0x18143e881a302e6))) (q (q (w 0x159c04480290cae 0xadc41d85d7117e 0x2840c382430496 0xc6c16f8323003a) (w 0x34c07a80510a5a 0x540b68041007a 0x1400c80090002 0xef41d340018022)) (q (w 0x16a004c50b0a0e 0x43200ac76f10be 0x21e4145401d8b4a 0x9c40a40238156) (w 0x1e6c3d08027855a 0x21445280230f3a 0x59413a80ab00ea 0x175c18d883b0256)))))) (q (q (q (q (q (w 0xcc42d2803705be 0xee09785be8073 0x9d41458085004d 0x1a1c44d87b90076) (w 0x20ec097812b0ff2 0x1416f85d70636 0x5e0c48016804f 0x401c8027006d)) (q (w 0x1419885a50032 0x180c4bb86ac804f 0x1d9c00980408073 0xd340b3876312ee) (w 0x169448580390146 0x1c5400c84a70662 0xc37b40138ede 0x26405540038692))) (q (q (w 0x1be402080030ec6 0xe08d811d0c06 0x1a43b1801d0661 0x1dd404b8014803b) (w 0x1541ee850d0852 0xc00e87670082 0x400c80270026 0x4c001834d000a)) (q (w 0xe00c8001004e 0x4e00c818f0035 0x133200ac0051165 0x5200dc1af020e) (w 0x3d40af801b12ee 0x64000803d0082 0x56001831b1076 0x11ac320847d052d)))) (q (q (q (w 0x90c04480170be6 0x21e4145828901de 0x20ec119879d0e3e 0x169435e831b11ae) (w 0x28403f80850662 0x1d4452802781ea 0x4c00c80150142 0x1400084a702ea)) (q (w 0xc01e804101ea 0x3d40af801a802b 0x4c00140398082 0x1fe400d80188077) (w 0xf402080f502be 0xc18d883b002a 0x239c17a401b800a 0x1261518077109a))) (q (q (w 0x1a4417284850669 0x5040448295085e 0xf9417b83a30732 0x1243ea83f10572) (w 0x1f443b887bb1022 0xb2c34b87c70e5a 0x1d4198890b0c72 0x3d4050807f010a)) (q (w 0x11a02ac03d0082 0x7a413f804783fa 0x5c084864108be 0xa2407781870486) (w 0x1fc02a81af0516 0x28400c8027010a 0x235c2eb803b0036 0x129c18d82df1076))))) (q (q (q (q (w 0x10407a80050002 0xc0ba8015007a 0xe36280908003 0xfac210828d07f1) (w 0xed419e82890daa 0x2784020803501fa 0x1d403d873b06fe 0x10c13a88c9001a)) (q (w 0x7ac08d800302ca 0xc6c41d83310b4a 0x640028323117e 0xe19885a5006e) (w 0xd407e85ed0049 0xa2415581c70082 0x21e438f871d0486 0x20ec3ce889f0046))) (q (q (w 0x13e416f85d70636 0x9d404283310b4a 0xa1a00ac00502ca 0x59400a84fb097a) (w 0xc01b823d03d6 0xe00c83310b4a 0x22a41e8899511e9 0x37c07c40158032)) (q (w 0x1dd405582e3009a 0x1be4311800d0672 0x4ac0938603053a 0x1da408d811d025e) (w 0xd7416586490e2a 0x22fc0f5876b0322 0x3a00dc0050646 0x540d8801b1352)))) (q (q (q (w 0x6ec25e88d70bae 0x1bec0c8831b05be 0xc3b5801903d6 0x10cc1684015800a) (w 0xaec212826504de 0x89c07981450556 0x23d411d82751152 0x1da43b580190d7e)) (q (w 0x175c16586a10e2a 0x954212401b85be 0x17841178195057e 0xaac12881a90bb2) (w 0x58c079823b1152 0x49c09587150ed6 0x1dd416f85d70082 0x1419188bf001a))) (q (q (w 0x7ac08d811d0df2 0x13b43a540258c06 0x1d424583eb0242 0x9413a802f006a) (w 0x1dd400d809502fe 0x10419188bf001a 0x46c08e86030df2 0x640f5800509d6)) (q (w 0x59a00dc0150006 0x16940568263016a 0xcc4028852d069a 0xc38a80150036) (w 0xe00080110032 0xe9c1dc83bb04ed 0x71c0cb82690a22 0x133423688cd03c6))))))) (q (q (q (q (q (q (w 0x2422e8457035e 0xa7412886590c5e 0x934078816300ca 0x20ec093812b025e) (w 0xb7c2eb831b112a 0xa2c4bb889a8013 0x2200ac0190046 0xc6c41d801501ea)) (q (w 0x93400c84a7025e 0x240b2834c8013 0x11aa004c0050006 0x1fe444d86c9132a) (w 0x2dc11a882e802b 0x281c0bf802d000e 0x1b1424f800b07d6 0x2ac00288a506ca))) (q (q (w 0x1e13a80750082 0x21403d8017002a 0x1418d827511ae 0x4ac093811b094e) (w 0x240b28019025e 0x5941a680010006 0x104135804c8013 0x25dc3b184e7070a)) (q (w 0x1c543b4812b0c06 0x643b583310b4a 0x25dc06187668017 0x28c0b3876300ea) (w 0x1dd42d2890b0016 0x2e00c81d50662 0x10400389770131 0x6408d812f0c06)))) (q (q (q (w 0x1400080090016 0x8f44b340078006 0x25b404686bf0eba 0xd342d282dd003a) (w 0x2c00380410662 0x1400180190012 0x1e00980038002 0x196411781a3021d)) (q (w 0xaac14e87d70bb2 0x1fe40d381ad001a 0x39410f88a9110a 0x3d408d815f0072) (w 0x20ec0f5803d0082 0x22fc16f85d70636 0x1e72004c0050646 0x1fc014808311ee))) (q (q (w 0x92c15b8075010a 0x14429680a10d7a 0x169441d85d70012 0x64198831b05be) (w 0x5b400084eb0022 0xf402080f5000a 0x26003800302ee 0x13f427d849905e5)) (q (w 0x2e11e82a300ee 0x199431787ed05b1 0xbfc17c82ab053a 0x1e72006c127025e) (w 0xf941cb800d11a2 0x2c3ea83f10572 0xe43b887f90d9a 0x39434b86391076))))) (q (q (q (q (w 0x13ac16583310636 0x5dc01e804101ea 0x1c00480050032 0xc0af811b0002) (w 0xb8415b81e88017 0xa2400b828d0c82 0x1e6c43c823d01de 0x235c41d86c50f3a)) (q (w 0xcc187400d8636 0x22ac1c080a7063a 0x5b43b886cd047a 0x65c02381e88023) (w 0x1904084808908be 0xa2400b81870486 0x440d780ef0516 0x22c042807f001a))) (q (q (w 0x20ec46b85d700ea 0x5b418d82df0142 0x2c01e804101ea 0x1c00484a70032) (w 0xc000800502ee 0x3ac19083028003 0x492001c0f501e2 0x9140f6400780a6)) (q (w 0x9d41458085049e 0x1c0b2831b1076 0x1dfc29884e108fe 0xc6c46b87830e32) (w 0x143c0875f035e 0x40b2875e8013 0x1fc13082c68017 0x9d41458289010a)))) (q (q (q (w 0x24006c00b069a 0x1d7c3c08019035e 0x1e14002831b1076 0x1fac4c840098002) (w 0x463c588350042 0x145c4cb844d0b0d 0x4410881db072e 0xa2c14682411142)) (q (w 0xcc431c87830db6 0x3d43c2831b1076 0x1b843db875f0082 0x400481770d82) (w 0x240d780188013 0x4002875f0f02 0x1c18081ec8013 0x138423f824f048a))) (q (q (w 0x1dfc0d785310516 0x1e0c3af87810e32 0x6418d88d71076 0x1e1402080f50012) (w 0x1e00280010ebe 0x1d7c3c081af0019 0x14000831b1076 0xac00740098032)) (q (w 0x1c641b888ab0006 0xc5423d85bb0f06 0x1e043af81af09c2 0x1418d88d70a62) (w 0x7242ec81148007 0x133423681e50276 0x14c4001877910c6 0x235c3c187810e32)))))) (q (q (q (q (q (w 0x2400384eb0636 0x64000875f000a 0x11ec45586c08007 0x64002853100f6) (w 0x235c004800304ea 0xe00380010636 0x283c23d853105b5 0xb14166899109fa)) (q (w 0x90414688a105c2 0x8f40d7828b0512 0x1edc07a86c10032 0xc0b6804102ee) (w 0xc6c41d88d7000e 0x43af80050f02 0x7dc11585de8007 0x2c4266846d04ae))) (q (q (w 0x13bc3be400782be 0x204402488a5009e 0x1d403f808510c6 0xa2413080070142) (w 0x1c643bf81af0516 0x3d437080030f02 0x1e14004875f0082 0xc6c41d83310c72)) (q (w 0x1e00c80050002 0xb8415b82b11069 0xa24120828d1142 0xc6c350883b0516) (w 0x8f400c81af0596 0x1edc07a86c1000e 0x240b6804102ee 0x43af80050f02)))) (q (q (q (w 0x9440f840078006 0x1334236804b03ee 0x2607580f102c6 0x9dc1c682cf0081) (w 0x1e143bf839105ca 0x64042829504a6 0x1c64452877d003e 0x9d402280750006)) (q (w 0x1bfc000800b069a 0x1134207400b8002 0x1df419480310742 0xc40f8977107a) (w 0x3d4198890b000e 0x4005875f0082 0x2e00087851326 0xd6401f807f0e25))) (q (q (w 0x243be878b02ce 0xdc400c897703aa 0xc25387810e32 0xcc448585a50016) (w 0x1d7c07580f1000a 0x24051400d8002 0x1c6400687790032 0x43af80050f02)) (q (w 0x22aa004c003094e 0x218c03d86c100f2 0x9d403a8019035e 0x1e0418d88d70012) (w 0x2c000875f000a 0x146426e87888013 0xb1425e826d1322 0x22841708487056e))))) (q (q (w 0x1a8441d8289051a 0x6bc3c582cb0636 0x1b0400c81d5047a 0x1040bb87b701ea) (w 0x1c005800902da 0x1d7c00287810006 0x2 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h32 h40 h48 h55 h59 h61 h95 h96 h97 h107 h112 h113 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2202714 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1094 18),(R (R Z2270 u107 107) u112 112),Z3598⟩,⟨(R u15 Z315 15),Z1344,Z2655,Z3828⟩,⟨Z593,Z1766,Z2912,Z3951⟩,⟨(R u96 Z820 96),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1154 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3665⟩,⟨(R Z401 u104 104),(R u96 Z1438 96),(R Z2696 u114 114),Z3873⟩,⟨Z624,(R u98 Z1839 98),Z2972,Z3994⟩,⟨(R u82 Z910 82),Z2076,Z3333,Z4110⟩⟩,⟨⟨Z194,Z1235,Z2364,Z3737⟩,⟨(R u65 Z446 65),Z1510,Z2756,(R Z3902 u93 93)⟩,⟨Z694,Z1882,(R Z3012 u114 114),Z4015⟩,⟨(R u18 Z971 18),(R u34 Z2132 34),Z3491,Z4130⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨Z515,(R (R u96 Z1658 96) u128 128),Z2795,(R Z3924 u93 93)⟩,⟨(R u15 Z729 15),(R u40 (R u34 Z1917 34) 40),(R (R Z3120 u123 123) u128 128),(R Z4036 u91 91)⟩,⟨Z1023,Z2185,Z3560,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),(R Z2275 u112 112),Z3620⟩,⟨Z319,(R (R Z1366 u31 31) u59 59),Z2670,Z3837⟩,⟨Z605,Z1779,(R (R Z2935 u59 59) u61 61),Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 (R u40 Z2019 40) 48),(R u63 (R u48 Z3267 48) 63),(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),Z1186,Z2329,Z3697⟩,⟨(R Z405 u104 104),Z1453,Z2719,Z3881⟩,⟨(R u15 Z631 15),Z1852,Z2990,Z3998⟩,⟨Z924,Z2089,Z3341,(R Z4114 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),Z1245,(R Z2381 u112 112),Z3758⟩,⟨(R u65 Z452 65),(R u96 Z1540 96),Z2768,Z3908⟩,⟨Z705,Z1892,(R Z3017 u114 114),(R Z4020 u87 87)⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),Z3498,Z4143⟩⟩,⟨⟨Z282,(R u18 Z1303 18),(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),(R Z2805 u114 114),Z3934⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1938 98),Z3194,(R Z4042 u91 91)⟩,⟨Z1037,(R (R Z2196 u47 47) u59 59),Z3578,Z4167⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1120 82),(R (R Z2299 u47 47) u61 61),Z3637⟩,⟨(R (R Z347 u79 79) u87 87),Z1403,Z2679,Z3848⟩,⟨Z613,Z1799,(R (R Z2961 u123 123) u125 125),(R Z3981 u87 87)⟩,⟨(R u18 Z890 18),(R u48 (R u40 Z2028 40) 48),Z3317,Z4083⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1222 96),(R u48 Z2333 48),Z3716⟩,⟨(R u1 Z423 1),(R (R Z1470 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨Z637,Z1866,Z2995,Z4007⟩,⟨Z936,Z2109,Z3460,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z221 65),Z1254,(R u48 (R u40 Z2453 40) 48),Z3763⟩,⟨Z491,Z1546,Z2781,Z3914⟩,⟨Z717,(R Z1900 u97 97),(R Z3093 u59 59),(R Z4026 u87 87)⟩,⟨(R u82 Z999 82),(R u98 Z2158 98),Z3538,Z4154⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1322 82),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3806⟩,⟨(R u15 Z529 15),(R u98 Z1736 98),Z2872,Z3938⟩,⟨(R u15 Z779 15),Z1958,(R Z3201 u61 61),(R Z4047 u91 91)⟩,⟨Z1048,(R u48 Z2229 48),Z3585,Z1048⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1132,Z2309,Z3644⟩,⟨Z382,(R u96 Z1432 96),Z2690,Z3860⟩,⟨Z617,(R u40 (R u34 Z1811 34) 40),Z2966,(R Z3985 u93 93)⟩,⟨(R u82 Z901 82),Z2065,Z3323,Z4104⟩⟩,⟨⟨Z185,(R u96 Z1226 96),Z2354,Z3722⟩,⟨(R u65 Z437 65),Z1506,(R (R Z2750 u119 119) u125 125),Z3898⟩,⟨(R (R Z665 u79 79) u93 93),Z1874,Z3003,Z4011⟩,⟨Z941,(R u34 Z2119 34),Z3465,Z4125⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1282 u91 91) u93 93),Z2512,Z3774⟩,⟨(R Z509 u66 66),(R u96 (R u95 Z1635 95) 96),Z2788,Z3918⟩,⟨Z721,(R u40 (R u34 Z1906 34) 40),Z3112,(R Z4031 u87 87)⟩,⟨(R u82 Z1009 82),Z2166,Z3545,Z4158⟩⟩,⟨⟨Z303,(R u82 Z1332 82),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3813⟩,⟨Z536,Z1751,(R (R Z2907 u119 119) u128 128),(R Z3944 u91 91)⟩,⟨(R u48 Z790 48),Z1997,Z3223,(R Z4053 u93 93)⟩,⟨(R u18 Z1081 18),(R u48 Z2241 48),Z3593,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1103 82),(R (R Z2271 u107 107) u112 112),Z3602⟩,⟨Z316,Z1355,Z2656,Z3830⟩,⟨Z594,Z1768,Z2920,Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4060 u93 93)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1155 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨(R Z402 u104 104),(R u96 Z1439 96),(R Z2697 u114 114),Z3874⟩,⟨Z626,(R u98 Z1840 98),Z2977,(R Z3995 u107 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2077,Z3335,Z4111⟩⟩,⟨⟨(R u1 Z195 1),Z1236,Z2365,Z3739⟩,⟨(R u65 Z447 65),(R Z1526 u32 32),Z2757,Z3904⟩,⟨Z695,Z1886,(R Z3013 u114 114),Z4016⟩,⟨(R u18 Z972 18),(R u34 Z2134 34),Z3493,Z4131⟩⟩,⟨⟨Z244,(R u18 Z1293 18),(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨(R u15 Z517 15),(R u34 (R u1 Z1663 1) 34),Z2799,Z3928⟩,⟨(R u15 Z735 15),(R u40 (R u34 Z1918 34) 40),(R (R Z3122 u123 123) u128 128),(R Z4038 u91 91)⟩,⟨Z1025,(R (R Z2191 u47 47) u59 59),Z3574,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1113 82),Z2276,Z3632⟩,⟨(R u15 Z320 15),(R (R Z1367 u31 31) u59 59),Z2671,Z3840⟩,⟨Z607,Z1791,(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 (R u40 Z2020 40) 48),(R u63 Z3269 63),(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z127 65),Z1189,(R u48 Z2330 48),Z3703⟩,⟨(R u1 Z417 1),Z1455,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R u15 Z632 15),Z1854,Z2991,Z4003⟩,⟨Z926,Z2096,Z3424,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),Z1247,(R u48 (R u40 Z2446 40) 48),Z3759⟩,⟨Z459,(R u96 Z1541 96),Z2773,Z3910⟩,⟨Z706,Z1893,Z3071,(R Z4022 u87 87)⟩,⟨(R u18 Z985 18),(R u98 Z2152 98),Z3500,Z4147⟩⟩,⟨⟨Z287,(R u18 Z1306 18),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨(R u15 Z524 15),(R u34 Z1719 34),Z2859,Z3935⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1948 98),(R Z3198 u61 61),(R Z4044 u91 91)⟩,⟨Z1038,Z2223,Z3579,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1121 82),(R (R Z2300 u47 47) u61 61),Z3639⟩,⟨(R (R Z352 u79 79) u87 87),Z1404,Z2680,Z3849⟩,⟨Z614,(R u40 (R u34 Z1800 34) 40),(R (R Z2963 u113 113) u125 125),(R Z3982 u87 87)⟩,⟨(R u18 Z891 18),(R u48 (R u40 Z2029 40) 48),Z3318,Z4093⟩⟩,⟨⟨Z172,(R u96 Z1223 96),(R u48 Z2341 48),Z3718⟩,⟨(R u1 Z424 1),(R (R Z1471 u31 31) u61 61),(R (R (R Z2747 u113 113) u119 119) u125 125),Z3886⟩,⟨Z638,Z1867,Z2997,Z4008⟩,⟨Z937,(R (R Z2112 u97 97) u107 107),Z3462,(R Z4121 u107 107)⟩⟩,⟨⟨(R u65 Z225 65),Z1256,(R u48 (R Z2458 u47 47) 48),Z3764⟩,⟨Z497,(R Z1551 u93 93),Z2782,Z3915⟩,⟨Z718,(R Z1901 u97 97),(R Z3094 u59 59),(R Z4028 u87 87)⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3539,Z4155⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1323 82),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3808⟩,⟨(R u15 Z530 15),(R u98 Z1739 98),(R Z2881 u55 55),Z3939⟩,⟨(R u48 (R u15 Z781 15) 48),(R u40 Z1959 40),Z3220,(R Z4048 u91 91)⟩,⟨(R (R Z1070 u87 87) u93 93),(R u48 Z2230 48),Z3586,(R (R Z1070 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1141,Z2320,Z3649⟩,⟨Z385,(R u96 Z1433 96),Z2691,Z3861⟩,⟨Z618,(R u98 Z1827 98),Z2968,(R Z3986 u93 93)⟩,⟨(R u82 Z903 82),Z2067,Z3325,Z4106⟩⟩,⟨⟨Z186,Z1227,Z2361,Z3724⟩,⟨(R u65 Z440 65),Z1507,(R (R (R Z2752 u113 113) u119 119) u125 125),Z3899⟩,⟨(R (R Z670 u79 79) u93 93),Z1875,Z3004,Z4012⟩,⟨Z953,(R u34 Z2122 34),Z3467,Z4127⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1283 u91 91) u93 93),Z2513,Z3784⟩,⟨(R Z510 u66 66),(R u96 (R u95 Z1637 95) 96),Z2789,Z3921⟩,⟨Z723,(R u34 Z1910 34),Z3113,(R Z4032 u87 87)⟩,⟨(R u82 Z1011 82),Z2172,Z3546,Z4160⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1334 82),Z2647,Z3817⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z1754,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3945 u93 93)⟩,⟨Z814,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3224 u125 125) u128 128),(R (R Z4054 u93 93) u107 107)⟩,⟨(R u18 Z1083 18),(R u48 Z2242 48),Z3594,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1107 82),(R (R Z2272 u107 107) u112 112),Z3603⟩,⟨(R u15 Z317 15),(R (R Z1363 u31 31) u59 59),Z2664,Z3833⟩,⟨Z599,Z1769,(R (R Z2933 u59 59) u61 61),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 (R u40 Z2013 40) 48),(R u63 Z3265 63),(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R Z2327 u125 125),Z3684⟩,⟨(R Z403 u104 104),Z1440,(R Z2699 u114 114),Z3875⟩,⟨Z628,(R u98 Z1841 98),Z2978,(R Z3996 u107 107)⟩,⟨Z917,Z2080,Z3337,Z4112⟩⟩,⟨⟨(R u1 Z205 1),Z1239,Z2374,Z3745⟩,⟨(R u65 Z449 65),(R u96 Z1538 96),Z2762,Z3906⟩,⟨Z702,Z1887,(R Z3015 u114 114),(R (R Z4017 u87 87) u91 91)⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),Z3495,Z4132⟩⟩,⟨⟨Z275,(R u18 Z1297 18),Z2594,Z3793⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1666 1) 34),(R Z2802 u114 114),(R Z3929 u107 107)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1936 98),(R Z3123 u128 128),(R (R Z4039 u91 91) u107 107)⟩,⟨Z1027,(R (R Z2193 u47 47) u59 59),Z3575,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1114 82),Z2283,Z3633⟩,⟨Z330,Z1394,Z2673,Z3841⟩,⟨Z611,(R (R Z1794 u97 97) u107 107),(R (R (R Z2959 u113 113) u123 123) u125 125),Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 (R u40 Z2025 40) 48),(R u63 (R u48 Z3270 48) 63),Z4079⟩⟩,⟨⟨(R u65 Z128 65),Z1192,(R u48 Z2331 48),Z3704⟩,⟨(R u1 Z420 1),Z1464,(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R u15 Z633 15),Z1855,Z2992,Z4005⟩,⟨Z934,Z2097,Z3452,(R Z4118 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1248,(R u48 Z2448 48),Z3760⟩,⟨Z486,(R u96 Z1542 96),Z2778,Z3912⟩,⟨Z711,Z1894,Z3086,(R (R Z4023 u87 87) u107 107)⟩,⟨(R u82 Z997 82),(R u98 Z2154 98),Z3505,Z4151⟩⟩,⟨⟨Z288,(R u82 Z1316 82),(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨(R u15 Z525 15),(R u34 (R Z1729 u2 2) 34),Z2870,Z3936⟩,⟨Z777,(R u98 Z1950 98),(R Z3199 u61 61),(R Z4045 u91 91)⟩,⟨Z1039,(R u48 Z2224 48),Z3581,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1126,(R (R Z2302 u47 47) u61 61),Z3641⟩,⟨Z353,(R Z1415 u32 32),Z2681,Z3854⟩,⟨Z615,(R u34 Z1802 34),(R (R (R Z2964 u113 113) u123 123) u125 125),(R Z3983 u91 91)⟩,⟨(R u18 Z894 18),(R u48 (R u40 Z2031 40) 48),Z3319,Z4097⟩⟩,⟨⟨Z176,Z1224,(R u48 Z2343 48),Z3719⟩,⟨(R u1 Z426 1),(R (R Z1473 u31 31) u61 61),(R (R (R Z2748 u113 113) u119 119) u125 125),Z3895⟩,⟨Z651,Z1868,Z2998,Z4009⟩,⟨Z938,(R (R Z2114 u97 97) u107 107),Z3463,(R Z4122 u107 107)⟩⟩,⟨⟨(R u65 Z227 65),Z1259,Z2499,Z3765⟩,⟨Z498,(R u96 (R u95 Z1633 95) 96),Z2783,Z3916⟩,⟨Z719,(R Z1903 u97 97),(R Z3096 u59 59),(R Z4029 u87 87)⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),Z3540,Z4156⟩⟩,⟨⟨Z300,(R u82 Z1325 82),(R (R Z2643 u113 113) u119 119),Z3809⟩,⟨(R u15 Z531 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2898,Z3942⟩,⟨(R u48 (R u15 Z784 15) 48),(R u40 Z1965 40),Z3221,(R Z4049 u91 91)⟩,⟨Z1076,(R u48 Z2235 48),Z3589,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1151 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨Z391,Z1436,Z2692,Z3866⟩,⟨(R u15 Z621 15),(R u98 Z1828 98),Z2969,Z3991⟩,⟨(R u82 Z906 82),Z2070,Z3327,Z4108⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1228 96),Z2362,Z3733⟩,⟨(R u65 Z441 65),Z1508,Z2753,(R Z3900 u87 87)⟩,⟨Z671,Z1880,Z3007,Z4013⟩,⟨(R (R Z964 u87 87) u91 91),(R u34 Z2125 34),Z3488,Z4128⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1287 u91 91) u93 93),(R u34 (R u18 Z2551 18) 34),Z3786⟩,⟨Z512,(R u96 (R u95 Z1638 95) 96),Z2793,(R Z3922 u87 87)⟩,⟨(R u15 Z725 15),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),(R Z4033 u87 87)⟩,⟨(R u82 Z1012 82),Z2174,Z3547,Z4161⟩⟩,⟨⟨Z310,Z1337,Z2652,Z3823⟩,⟨Z565,Z1763,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3949⟩,⟨(R u96 Z815 96),(R (R Z2006 u104 104) u111 111),(R (R Z3225 u125 125) u128 128),(R Z4055 u93 93)⟩,⟨(R u18 Z1087 18),Z2265,Z3595,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1108 82),(R (R Z2274 u107 107) u112 112),Z3613⟩,⟨(R u15 Z318 15),(R (R Z1364 u31 31) u59 59),Z2665,Z3835⟩,⟨Z600,Z1778,(R (R Z2934 u59 59) u61 61),Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 (R u40 Z2016 40) 48),(R u63 Z3266 63),(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z125 65),Z1185,(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨(R Z404 u104 104),Z1452,Z2700,Z3880⟩,⟨(R u15 Z630 15),(R Z1850 u104 104),Z2989,Z3997⟩,⟨Z922,Z2086,Z3339,Z4113⟩⟩,⟨⟨(R u1 Z206 1),Z1242,Z2375,Z3756⟩,⟨(R u65 Z450 65),(R u96 Z1539 96),Z2767,(R Z3907 u107 107)⟩,⟨Z703,Z1888,(R Z3016 u114 114),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3496,Z4141⟩⟩,⟨⟨Z277,(R u18 Z1299 18),Z2598,Z3794⟩,⟨(R u15 Z519 15),(R u34 (R u1 Z1668 1) 34),(R Z2804 u114 114),Z3930⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1937 98),Z3177,(R Z4040 u91 91)⟩,⟨Z1032,(R (R Z2195 u47 47) u59 59),Z3577,Z4166⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1115 82),(R (R Z2297 u47 47) u61 61),Z3635⟩,⟨Z333,Z1398,Z2678,Z3847⟩,⟨Z612,(R (R Z1796 u97 97) u107 107),(R (R (R Z2960 u113 113) u123 123) u125 125),Z3960⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 (R u40 Z2026 40) 48),(R u63 (R u48 Z3272 48) 63),(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1208 u32 32),(R u48 Z2332 48),Z3706⟩,⟨(R u1 Z421 1),(R (R Z1469 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R u15 Z634 15),Z1860,Z2994,Z4006⟩,⟨Z935,Z2100,Z3456,(R Z4119 u107 107)⟩⟩,⟨⟨(R u1 Z213 1),Z1251,(R u48 (R u40 Z2450 40) 48),Z3762⟩,⟨Z489,Z1545,Z2779,Z3913⟩,⟨Z714,Z1898,(R Z3092 u59 59),(R Z4024 u87 87)⟩,⟨(R u82 Z998 82),(R u98 Z2157 98),Z3524,Z4153⟩⟩,⟨⟨Z293,(R u82 Z1319 82),(R (R Z2620 u55 55) u59 59),Z3805⟩,⟨Z528,(R u98 Z1735 98),(R u40 Z2871 40),Z3937⟩,⟨(R u15 Z778 15),(R Z1955 u104 104),(R Z3200 u61 61),(R Z4046 u91 91)⟩,⟨Z1043,(R u48 Z2228 48),Z3582,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1130,Z2307,Z3642⟩,⟨Z380,(R Z1420 u32 32),Z2682,Z3858⟩,⟨Z616,(R u40 (R u34 Z1810 34) 40),Z2965,(R Z3984 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,Z3321,(R Z4103 u107 107)⟩⟩,⟨⟨Z184,(R u96 Z1225 96),(R u48 Z2345 48),Z3721⟩,⟨(R u65 Z434 65),Z1500,(R (R Z2749 u113 113) u119 119),Z3896⟩,⟨Z653,Z1872,Z3001,Z4010⟩,⟨Z940,Z2117,Z3464,(R Z4123 u107 107)⟩⟩,⟨⟨(R u65 Z231 65),Z1260,Z2511,Z3773⟩,⟨Z504,(R u96 (R u95 Z1634 95) 96),Z2787,Z3917⟩,⟨Z720,Z1905,Z3111,(R Z4030 u87 87)⟩,⟨(R u82 Z1008 82),(R u98 Z2163 98),Z3543,Z4157⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1329 82),(R (R Z2645 u119 119) u123 123),Z3810⟩,⟨Z532,Z1746,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3943 u87 87)⟩,⟨(R u48 (R u15 Z786 15) 48),(R (R Z1984 u47 47) u55 55),Z3222,(R Z4051 u93 93)⟩,⟨(R u18 Z1077 18),(R u48 Z2236 48),Z3591,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1153 u31 31) u55 55),(R Z2324 u111 111),Z3661⟩,⟨Z400,(R u96 Z1437 96),Z2693,Z3868⟩,⟨(R u15 Z622 15),(R u98 Z1829 98),Z2971,Z3993⟩,⟨(R u82 Z907 82),Z2074,Z3328,Z4109⟩⟩,⟨⟨(R Z191 u66 66),(R Z1231 u87 87),Z2363,Z3735⟩,⟨(R u65 Z443 65),Z1509,Z2755,(R Z3901 u91 91)⟩,⟨Z674,Z1881,Z3010,Z4014⟩,⟨(R (R Z969 u87 87) u91 91),(R u34 Z2131 34),Z3489,Z4129⟩⟩,⟨⟨(R u65 Z238 65),Z1288,(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨(R u15 Z513 15),(R u96 (R u95 Z1640 95) 96),Z2794,(R Z3923 u91 91)⟩,⟨(R u15 Z726 15),(R u40 (R u34 Z1916 34) 40),(R (R Z3119 u123 123) u128 128),(R (R Z4034 u91 91) u93 93)⟩,⟨Z1021,Z2179,Z3553,Z4162⟩⟩,⟨⟨(R u15 Z314 15),Z1343,Z2654,Z3826⟩,⟨Z584,Z1764,(R (R Z2911 u104 104) u128 128),(R Z3950 u107 107)⟩,⟨(R u96 Z817 96),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3226 u125 125) u128 128),(R Z4057 u93 93)⟩,⟨(R u18 Z1089 18),Z2269,Z3596,(R u18 Z1089 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
